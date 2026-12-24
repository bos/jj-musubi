/-
One move of nonempty op heads. The observed trace begins when musubi takes the lock
(possibly in the caller) and ends when it lets go. A successful store update contributes
one add followed by its removals, in jj's order. Reads report the actual heads found.

The second result concerns the interval after the check. It admits lockless adds and
removals separately, including an interrupted move, without relying on the race model's
atomic landing or on a lockless writer's operation being fresh.
-/
import Musubi.OpHeadsRace
import Musubi.Dag

namespace Musubi.OpHeads.Race

inductive Event where
  | lock
  | read (heads : List Nat)
  | write (a : Act)
  | release

/-- The check and the writes a store observer should see, in order. -/
def Plan.events (p : Plan) (heads : List Nat) : List Event :=
  [.lock, .read heads] ++
    (if same heads p.read then p.todo.map Event.write else []) ++ [.release]

/-- A finite run of the race model, observing the move's store calls. The transition from
the last write to releasing has no store call. -/
private def observe (s : S) : List Event :=
  match s.mv with
  | .planned _ => [.lock]
  | .held _ => [.read s.heads]
  | .writing _ (a :: _) => [.write a]
  | .releasing => [.release]
  | _ => []

inductive Observed : S → List Event → S → Prop where
  | stop (s) : Observed s [] s
  | next {s t u es} (h : Step s t) (move : s.mv ≠ t.mv) (hs : Observed t es u) :
      Observed s (observe s ++ es) u

private theorem drain {s : S} {p : Plan} (todo : List Act) (hm : s.mv = .writing p todo)
    (valid : ∀ a ∈ todo, a.ok s.next s.pend) :
    Observed s (todo.map Event.write ++ [.release])
      { s with heads := todo.foldl Act.apply s.heads, lock := false, mv := .idle } := by
  induction todo generalizing s with
  | nil =>
    simpa [observe, hm] using Observed.next (Step.written hm) (by simp [hm])
      (.next (.release rfl) (by simp) (.stop _))
  | cons a todo ih =>
    have hw := Step.write hm (valid a (by simp))
    simpa [observe, hm] using Observed.next hw (by simp [hm])
      (ih rfl (fun b hb => valid b (List.mem_cons_of_mem _ hb)))

/-- With no intervening writer, the complete expected trace is a run from the planned
state. Availability of each new operation is the caller's obligation. -/
theorem events_sound {s : S} {p : Plan} (hm : s.mv = .planned p) (hl : s.lock = false)
    (valid : ∀ a ∈ p.todo, a.ok s.next s.pend) :
    Observed s (p.events s.heads)
      { s with heads := if same s.heads p.read then p.todo.foldl Act.apply s.heads else s.heads,
               lock := false, mv := .idle } := by
  have lock := Step.lock hm hl
  have check := Step.check (s := { s with lock := true, mv := .held p }) (p := p) rfl
  by_cases eq : same s.heads p.read = true
  · simp only [eq, ↓reduceIte] at check
    simpa [Plan.events, observe, hm, eq] using Observed.next lock (by simp [hm])
      (.next check (by simp) (drain (p := p) p.todo rfl valid))
  · simp only [eq] at check
    simpa [Plan.events, observe, hm, eq] using Observed.next lock (by simp [hm])
      (.next check (by simp) (.next (.release rfl) (by simp) (.stop _)))

/-! ## Retention during a move -/

/-- Any prefix of musubi's writes, interleaved with individual lockless file operations.
The last two lists record heads external writers added and tried to remove. -/
inductive During : List Act → List Nat → List Nat → List Nat → List Nat → Prop where
  | stop (todo hs) : During todo hs hs [] []
  | write {a : Act} {todo hs after added gone}
      (rest : During todo (a.apply hs) after added gone) :
      During (a :: todo) hs after added gone
  | add {todo hs after added gone} (n : Nat)
      (rest : During todo (Act.apply hs (.add n)) after added gone) :
      During todo hs after (n :: added) gone
  | del {todo hs after added gone} (n : Nat)
      (rest : During todo (Act.apply hs (.del n)) after added gone) :
      During todo hs after added (n :: gone)

private theorem add_mem {n : Nat} {hs : List Nat} : n ∈ Act.apply hs (.add n) := by
  simp only [Act.apply]
  split <;> simp_all

private theorem add_keeps {x n : Nat} {hs : List Nat} (hx : x ∈ hs) :
    x ∈ Act.apply hs (.add n) := by
  simp only [Act.apply]
  split <;> simp [hx]

private theorem del_keeps {x n : Nat} {hs : List Nat} (hx : x ∈ hs) (hne : x ≠ n) :
    x ∈ Act.apply hs (.del n) := by
  simp [Act.apply, hx, hne]

private theorem stays {todo hs after added gone} (run : During todo hs after added gone)
    {x : Nat} (hx : x ∈ hs ∨ x ∈ added) (own : Act.del x ∉ todo) (other : x ∉ gone) :
    x ∈ after := by
  induction run with
  | stop => simpa using hx
  | @write a todo _ _ _ _ _ ih =>
    simp only [List.mem_cons, not_or] at own
    apply ih _ own.2 other
    refine hx.imp_left fun h => ?_
    cases a with
    | add => exact add_keeps h
    | del n => exact del_keeps h (by simpa using own.1)
  | add _ _ ih =>
    apply ih _ own other
    simp only [List.mem_cons] at hx
    rcases hx with h | rfl | h
    · exact .inl (add_keeps h)
    · exact .inl add_mem
    · exact .inr h
  | del n _ ih =>
    simp only [List.mem_cons, not_or] at other
    exact ih (hx.imp_left fun h => del_keeps h other.1) own other.2

/-- A lockless addition that was not a head in the plan survives the move, even if
the writer stops before removing the old head, unless another write targets it. -/
theorem landing_retained {p : Plan} {hs after added gone}
    (run : During p.todo hs after added gone) {x : Nat}
    (landed : x ∈ added) (fresh : x ∉ p.read) (other : x ∉ gone) : x ∈ after := by
  refine stays run (.inr landed) ?_ other
  unfold Plan.todo
  split <;> simp [oldOf, fresh]

/-- Until the replacement is added the old head stays. Afterwards the replacement stays. -/
private theorem handoff {x y : Nat} {before : List Nat} {tail hs after added gone}
    (run : During (before.map Act.add ++ .add y :: tail) hs after added gone)
    (hx : x ∈ hs) (own : Act.del y ∉ tail) (other : x ∉ gone ∧ y ∉ gone) :
    x ∈ after ∨ y ∈ after := by
  generalize eq : before.map Act.add ++ .add y :: tail = todo at run
  induction run generalizing before with
  | stop => exact .inl hx
  | @write a todo hs after added gone rest ih =>
    cases before with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      right
      exact stays rest (.inl add_mem) own other.2
    | cons n ns =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact ih (before := ns) (add_keeps hx) other rfl
  | add _ _ ih => exact ih (add_keeps hx) other eq
  | del n _ ih =>
    simp only [List.mem_cons, not_or] at other
    exact ih (del_keeps hx other.1.1) ⟨other.1.2, other.2.2⟩ eq

/-- A realization that replaces each removed head by a descendant keeps every operation
that was reachable when the move started, unless a lockless writer targets a head reaching
that operation. Includes every prefix, even if either writer crashes. The graph names all
operations involved in the move. Pruning need not satisfy the descendant premise. -/
theorem move_retains {par : Nat → List Nat} {p : Plan} {hs after added gone : List Nat}
    (covers : ∀ x ∈ oldOf p.read p.new, ∃ y ∈ p.new, Anc par x y)
    (run : During p.todo hs after added gone) {z : Nat}
    (present : ∃ x ∈ hs, Anc par z x) (untouched : ∀ h ∈ gone, ¬ Anc par z h) :
    ∃ h ∈ after, Anc par z h := by
  obtain ⟨x, hx, hz⟩ := present
  have safe : ∀ h, Anc par z h → h ∉ gone := fun h hzh hh => untouched h hh hzh
  by_cases rem : x ∈ oldOf p.read p.new
  · obtain ⟨y, hy, hxy⟩ := covers x rem
    have hzy := hz.trans hxy
    obtain ⟨before, rest, split⟩ := List.append_of_mem hy
    unfold Plan.todo at run
    rw [split, List.map_append, List.append_assoc, List.map_cons, List.cons_append] at run
    rcases handoff run hx (by
      split <;> simp [oldOf]) ⟨safe x hz, safe y hzy⟩ with h | h
    · exact ⟨x, h, hz⟩
    · exact ⟨y, h, hzy⟩
  · refine ⟨x, stays run (.inl hx) ?_ (safe x hz), hz⟩
    unfold Plan.todo
    split <;> simp [rem]

end Musubi.OpHeads.Race
