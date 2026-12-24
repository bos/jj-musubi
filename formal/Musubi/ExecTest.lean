/-
Smoke test of the executable model, checked at build time: a two-node run (user op, upload,
push, casAccept, a notification learned by the other node, fetch, realize, advance), rejected
actions, the hub going back, and a hive made again. `test/smoke.jsonl` replays the same run
through the oracle.
-/
import Musubi.Async
import Musubi.Worker

namespace Musubi.Exec.Test

open Musubi

/-- Node 0 writes op 1 (requiring object 10) and pushes it before uploading. -/
def pre : List Action := [.userOp 0 root [10], .push 0 root 1]

/-- Upload, store, accept; node 0 learns `Accepted`, node 1 learns the notification, then
fetches, realizes, and advances. -/
def rest : List Action :=
  [.uploadOps 0 [1], .uploadObjs 0 [10], .hubPutOps 0 [1], .hubPutObjs 0 [10],
   .casAccept 0 root 1, .learn 0 .accepted 1 1, .learn 1 .notify 1 1,
   .fetchOps 1 [1], .hubGetOps 1 [1], .recvOps 1 [1],
   .fetchObjs 1 [10], .hubGetObjs 1 [10], .recvObjs 1 [10],
   .realize 1 1, .advance 1]

def errorOf : Except String EState → String
  | .error e => e
  | .ok _ => "(accepted)"

-- Accepting the Cas before the upload is rejected, naming the failed guard.
#guard errorOf (run 2 initE pre >>= fun es => execStep 2 es (.casAccept 0 root 1)) ==
  "casAccept: closure of 1 not stored at hub (missing op 1)"

-- The full run is accepted and ends with both nodes at the hub head.
#guard match run 2 initE (pre ++ rest) with
  | .ok es => es.hub.head == 1 && es.hub.seq == 1 && (es.nodeOf 0).heads == [1] &&
      (es.nodeOf 1).heads == [1] && (es.nodeOf 1).known == ⟨1, 1⟩
  | .error _ => false

-- A stale notification is not learned twice.
#guard errorOf (run 2 initE (pre ++ rest ++ [.learn 1 .notify 1 1])) ==
  "learn: seq 1 not greater than known.seq 1"

-- Node 1 cannot fetch an operation outside anc*(known.head) (here before learning).
#guard errorOf (run 2 initE (pre ++ [.fetchOps 1 [1]])) ==
  "fetchOps: [1] not all in anc*(known.head = 0)"

/-- The same run with the merged requests: node 0's `push` uploads and is accepted at once,
and node 1's `fetch` brings the head with the operation and its object. -/
def merged : List Action :=
  [.userOp 0 root [10], .pushAll 0 [1] [10] root 1, .hubPushAccept 0 [1] [10] root 1,
   .learn 0 .accepted 1 1, .fetchAll 1 root [], .hubFetch 1 root [], .learn 1 .head 1 1,
   .recvOps 1 [1], .recvObjs 1 [10], .realize 1 1, .advance 1]

#guard match run 2 initE merged with
  | .ok es => es.hub.head == 1 && es.hub.seq == 1 && (es.nodeOf 1).heads == [1] &&
      (es.nodeOf 1).known == ⟨1, 1⟩
  | .error _ => false

-- The offered message must exist in full. A matching retained prefix alone is insufficient.
#guard errorOf (run 2 initE (merged ++ [.stageOps 1 [1, 2] 1])) ==
  "stageOps: ops reply [1, 2] for node 1 not in net"
#guard errorOf (run 2 initE (merged ++ [.stageObjs 1 [10] 2])) ==
  "stageObjs: prefix exceeds reply"
#guard errorOf (run 2 initE (merged ++ [.hubPushFailed 0 [1] [10] root 1 0 1])) ==
  "hubPushFailed: objects stored before operations"
#guard errorOf (run 2 initE (merged ++ [.hubPushFailed 0 [1] [10] root 1 1 2])) ==
  "hubPushFailed: prefix exceeds upload"
#guard errorOf (run 2 initE (merged ++ [.hubPushFailed 0 [1] [10, 11] root 1 1 1])) ==
  "hubPushFailed: push(0, 1) from node 0 not in net"

-- A missing base stops the second batch, but object import still succeeds.
-- A repeated push can use what was retained. A later replay needs no new operations.
private def twoBatches : List Action :=
  [.userOp 0 root [10], .userOp 0 1 [11], .pushAll 0 [1, 2] [10, 11] root 2]

#guard match run 1 initE (twoBatches ++ [.replyPush 0 [1, 2] [10, 11] root 2 1 .incomplete]) with
  | .ok es => es.hub.ops.contains 1 && !es.hub.ops.contains 2 &&
      seteq es.hub.objs [10, 11] && es.hub.head == root && es.hub.seq == 0 &&
      es.inNet (.head 0 .incomplete 0 root)
  | _ => false
#guard errorOf (run 1 initE (twoBatches ++ [.replyPush 0 [1, 2] [10, 11] root 2 1 .accept])) ==
  "hubPushAccept: closure of 2 not stored at hub (missing op 2)"
#guard errorOf (run 1 initE (twoBatches ++ [.replyPush 0 [1, 2] [10, 11] root 2 3 .accept])) ==
  "replyPush: prefix exceeds upload"
#guard match run 1 initE (twoBatches ++ [
    .replyPush 0 [1, 2] [10, 11] root 2 1 .incomplete,
    .pushAll 0 [2] [] root 2, .hubPushAccept 0 [2] [] root 2,
    .replyPush 0 [1, 2] [10, 11] root 2 0 .idem]) with
  | .ok es => es.hub.head == 2 && es.hub.seq == 1
  | _ => false

-- A missing suffix need not prevent the hub from closing the proposed head.
#guard match run 1 initE [.userOp 0 root [10], .userOp 0 1 [11],
    .pushAll 0 [1, 2] [10, 11] root 1, .replyPush 0 [1, 2] [10, 11] root 1 1 .accept] with
  | .ok es => es.hub.head == 1 && es.hub.seq == 1 && !es.hub.ops.contains 2
  | _ => false

/-- A fair execution with real work. One node polls, pushes, learns the result,
then keeps polling. Repeating a poll stutters in the set network. -/
private def sends : List Action :=
  [.userOp 0 root [], .fetchAll 0 root [], .hubFetch 0 root [],
   .pushAll 0 [1] [] root 1, .hubPushAccept 0 [1] [] root 1,
   .learn 0 .accepted 1 1, .fetchAll 0 1 [], .hubFetch 0 1 []]

private def sent (i : Nat) : EState :=
  (run 1 initE (match i with | _ + 7 => sends | _ => sends.take (i + 1))).toOption.getD initE

private def call (i : Nat) : Action :=
  if i < 7 then sends[i+1]?.getD (.hubFetch 0 1 [])
  else if i % 2 = 1 then .fetchAll 0 1 [] else .hubFetch 0 1 []

-- The safety model allows a push missing an operation. The first policy decision
-- must instead upload the delta. Idle is impossible here too.
#guard Async.first (sent 2) 0 (some (.pushAll 0 [1] [] root 1))
#guard !Async.first (sent 2) 0 (some (.pushAll 0 [] [] root 1))
#guard !Async.first (sent 2) 0 none

-- A trigger and a successful sync alternate. The first sync pushes. After
-- its acknowledgement, each remaining sync is just a fetch and its answer.
private def worker (i : Nat) : Async.Worker.Observation :=
  if i % 2 = 0 then ⟨.wait, .trigger, .sync, .none⟩ else ⟨.sync, .success, .wait, .fetch⟩

private def position (i : Nat) := if i = 1 then 0 else i+2

private theorem service : Async.Serviced 1 sent call := by
  refine Async.Worker.serviced (rows := fun _ => worker) (pos := fun _ => position)
    ?_ ?_ ?_ ?_
  · intro _ _
    constructor
    · intro i
      unfold worker
      split <;> rfl
    · intro i
      unfold worker
      split <;> split <;> first | rfl | omega
    · intro k
      exact ⟨k, Nat.le_refl _, by unfold worker; split <;> simp⟩
  · intro _ _
    exact ⟨0, fun i _ => by unfold worker; split <;> simp⟩
  · intro _ _ i j lt sentI sentJ
    have odd : i % 2 ≠ 0 := by intro h; simp [worker, h] at sentI
    unfold position
    split <;> split <;> omega
  · intro n hn i ok _
    have : n = 0 := by omega
    subst n
    have odd : i % 2 ≠ 0 := by intro h; simp [worker, h] at ok
    by_cases start : i = 1
    · subst i
      exact ⟨1, 2, root, [], by decide, by decide, rfl, rfl,
        of_decide_eq_true rfl, .inr ⟨rfl, 3, by decide, .accept, rfl⟩⟩
    by_cases second : i = 3
    · subst i
      exact ⟨6, 7, 1, [], by decide, by decide, rfl, rfl, of_decide_eq_true rfl, .inl rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 5 := ⟨i - 5, by omega⟩
    refine ⟨k+8, k+9, 1, [], ?_, by omega, ?_, ?_, of_decide_eq_true rfl, .inl rfl⟩
    · simp [position, start]
    all_goals
      simp only [position, ite_eq_right start, call]
      split <;> first | omega | (split <;> first | rfl | omega)

set_option maxRecDepth 4096 in
theorem fair_push :
    Async.Run 1 (fun i => abs (sent i)) ∧ Async.Fair 1 (fun i => abs (sent i)) ∧
    (sent 4).hub.seq = (sent 0).hub.seq + 1 := by
  have steps : ∀ i, execStep 1 (sent i) (call i) = .ok (sent (i+1)) := by
    rintro (_ | _ | _ | _ | _ | _ | _ | i)
    all_goals try rfl
    unfold call
    split
    · omega
    split <;> rfl
  have run : Async.Run 1 (fun i => abs (sent i)) := by
    refine Async.of_exec (.step (.userOp 0 root []) .init rfl) steps ?_ ?_
    · rintro (_ | _ | _ | _ | _ | _ | _ | i)
      all_goals try rfl
      unfold call
      split
      · omega
      split <;> rfl
    · rintro (_ | _ | _ | _ | _ | _ | _ | i) <;> rfl
  exact ⟨run, service.fair run steps, rfl⟩

-- One node, two acceptances after edits stop. The first push is still in flight
-- when the user moves on. Counting nodes is only sound after those calls drain.
#guard match run 1 initE [.userOp 0 root [], .pushAll 0 [1] [] root 1, .userOp 0 1 []] with
  | .error _ => false
  | .ok start =>
    match execStep 1 start (.hubPushAccept 0 [1] [] root 1) with
    | .error _ => false
    | .ok mid =>
      match run 1 mid [.learn 0 .accepted 1 1, .pushAll 0 [2] [] 1 2,
          .hubPushAccept 0 [2] [] 1 2] with
      | .ok done => !Async.follows 1 start mid && done.hub.seq == start.hub.seq + 2
      | .error _ => false

-- A push from the head whose upload leaves the closure incomplete is incomplete, not
-- rejected, and stores what it carried.
#guard errorOf (run 2 initE [.userOp 0 root [10], .pushAll 0 [1] [] root 1,
    .hubPushAccept 0 [1] [] root 1]) ==
  "hubPushAccept: closure of 1 not stored at hub (missing object 10 of op 1)"
#guard errorOf (run 2 initE [.userOp 0 root [10], .pushAll 0 [1] [] root 1,
    .hubPushReject 0 [1] [] root 1]) ==
  "hubPushReject: push(0, 1) is acceptable or incomplete"
#guard match run 2 initE [.userOp 0 root [10], .pushAll 0 [1] [] root 1,
    .hubPushIncomplete 0 [1] [] root 1] with
  | .ok es => es.hub.ops.contains 1 && es.hub.head == root
  | .error _ => false

-- A fetch returns nothing below its base, and leaves out the haves.
#guard match run 2 initE (merged ++ [.userOp 1 1 [11], .pushAll 1 [2] [11] 1 2,
    .hubPushAccept 1 [2] [11] 1 2, .fetchAll 0 1 [11], .hubFetch 0 1 [11]]) with
  | .ok es => es.inNet (.ops 0 [2]) && es.inNet (.objs 0 [])
  | .error _ => false

-- The hub goes back only to a head it accepted, and keeps what it stores.
#guard errorOf (run 2 initE (merged ++ [.hubRegress 2])) ==
  "hubRegress: seq 2 is above the hub's seq 1"
#guard match run 2 initE (merged ++ [.hubRegress 0]) with
  | .ok es => es.hub.head == root && es.hub.seq == 0 && es.hub.ops.contains 1 &&
      (es.nodeOf 1).known == ⟨1, 1⟩
  | .error _ => false

-- The hub forgets only what it stores, and keeps `closure(head)`. Made again, it holds the
-- root alone, and nodes keep what they knew.
#guard errorOf (run 2 initE (merged ++ [.hubForget [root, 2] []])) ==
  "hubForget: ops [0, 2] not all stored at hub"
#guard errorOf (run 2 initE (merged ++ [.hubForget [root] [10]])) ==
  "hubForget: closure of head 1 not kept (missing op 1)"
#guard match run 2 initE (merged ++ remakeActions) with
  | .ok es => es.hub.head == root && es.hub.seq == 0 && es.hub.ops == [root] &&
      es.hub.objs.isEmpty && (es.nodeOf 1).known == ⟨1, 1⟩ && (es.nodeOf 1).lops.contains 1
  | .error _ => false

-- A node that knew the head the hub forgot restarts, and learns the head the hub accepts
-- next at the same sequence number.
#guard match run 2 initE (merged ++ [.hubRegress 0, .userOp 0 root [], .pushAll 0 [2] [] root 2,
    .hubPushAccept 0 [2] [] root 2, .loseKnown 1, .fetchAll 1 root [], .hubFetch 1 root [],
    .learn 1 .head 1 2]) with
  | .ok es => es.hub.head == 2 && es.hub.seq == 1 && (es.nodeOf 1).known == ⟨1, 2⟩
  | .error _ => false

-- The merged run: the push uploads `upOps` and `upObjs`, and the measure falls along it to
-- convergence. Only node 0's op is dirty; then node 1 is a sequence number behind and lacks
-- op 1; then it has yet to advance.
#guard match run 2 initE [.userOp 0 root [10]] with
  | .ok es => es.upOpsL 0 1 == [1] && es.upObjsL 0 1 == [10] &&
      es.measureE 2 == (1, 0, 0, 0, 0) && !es.convergedE 2
  | .error _ => false
#guard match run 2 initE (merged.take 4) with
  | .ok es => es.measureE 2 == (0, 1, 1, 0, 0) && es.rmeasureE 2 == (0, 0, 1, 1, 0, 0)
  | .error _ => false
#guard match run 2 initE (merged.take 10) with
  | .ok es => es.measureE 2 == (0, 0, 0, 1, 0) && !es.convergedE 2
  | .error _ => false
#guard match run 2 initE merged with
  | .ok es => es.measureE 2 == (0, 0, 0, 0, 0) && es.rmeasureE 2 == (0, 0, 0, 0, 0, 0) &&
      es.convergedE 2
  | .error _ => false

end Musubi.Exec.Test
