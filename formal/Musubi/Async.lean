/-
The suffix of a run after the last edit, crash, rollback and obsolete call. Accepting
a push and learning its result are separate steps. The network may still lose, duplicate,
delay and reorder messages. First bound hub advances without any fairness, then use fairness.
-/
import Musubi.Merged
import Musubi.ExecSound

namespace Musubi.Async

/-! ## Assumptions for the head-change bound (`Run`) and convergence (also `Fair`) -/

/-- Which asynchronous steps the driver takes once old calls have drained. The safety
model permits enabled steps in any order, unfiltered replies and repeated realizations. -/
structure Discipline (N : Nat) (s t : State) : Prop where
  stopped : t.U.next ≠ s.U.next → t.U.isMerge s.U.next = true
  reply : ∀ n, n < N → (t.node n).known ≠ (s.node n).known →
    Consistent t n ∧ (Consistent s n → (s.node n).known.seq < (t.node n).known.seq)
  realize : ∀ n, n < N → ∀ x, t.U = s.U → (t.node n).lops x → ¬ (s.node n).lops x →
    Consistent s n ∧ Anc s.U.par x (s.node n).known.head
  push : t.hub.seq ≠ s.hub.seq → ∃ n, n < N ∧ Consistent t n ∧
    ∀ y, (s.node n).heads y ↔ y = t.hub.head

/-- A run may start after any finite prefix, including remaking the hive. -/
structure Run (N : Nat) (r : Nat → State) : Prop where
  start : RReachable N (r 0)
  step : ∀ i, Step N (r i) (r (i + 1))
  follows : ∀ i, Discipline N (r i) (r (i + 1))

/-- The first decision after a successful poll. A node may ask for missing data, and
a push may lose a race or be incomplete. `u` is the state at the hub when it processes
the push, possibly long after the decision at `s`. Local decisions take one step. -/
inductive Turn (n : Nat) (s : State) : State → State → Prop where
  | idle (single : ∀ y, (s.node n).heads y ↔ y = (s.node n).known.head) (u v) : Turn n s u v
  | merge (L O) (v) : Turn n s (s.mergeOp n L O) v
  | realize (x) (missing : ¬ (s.node n).lops x) (v) : Turn n s (s.realize n x) v
  | advance (need : ¬ ∃ h, (s.node n).heads h ∧ Anc s.U.par (s.node n).known.head h)
      (v) : Turn n s (s.advance n) v
  | fetch (x) (below : Anc s.U.par x (s.node n).known.head) (missing : ¬ (s.node n).lops x)
      (gap : ¬ ((s.node n).sops x ∧ ∀ o ∈ s.U.objs x, (s.node n).lobj o ∨ (s.node n).sobj o))
      (u v) : Turn n s u v
  | push (d) (new : d ≠ (s.node n).known.head) (extendsHead : Anc s.U.par (s.node n).known.head d)
      (u v : State)
      (answer : u.hub.head ≠ (s.node n).known.head ∨
        ¬ ClosedAt (u.hubStore (s.upOps n d) (s.upObjs n d)) d ∨ v.hub.head = d) :
      Turn n s u v

/-- Each node has arbitrarily late observations of a hub sample, a decision, its
execution and the result. A permanently converged run can satisfy this by idling
without sending a message. `Serviced` in `Driver.lean` requires actual polls. -/
def Fair (N : Nat) (r : Nat → State) : Prop :=
  ∀ n, n < N → ∀ k, ∃ i j l b H, k ≤ i ∧ i ≤ j ∧ j ≤ l ∧
    ((r j).node n).known = ⟨(r i).hub.seq, (r i).hub.head⟩ ∧
    ((r i).node n).lops b ∧ (∀ o, H o → ((r j).node n).lobj o) ∧
    (∀ x, (r i).sinceOps b x → ((r j).node n).lops x ∨ ((r j).node n).sops x) ∧
    (∀ o, (r i).sinceObjs b H o → ((r j).node n).lobj o ∨ ((r j).node n).sobj o) ∧
    Turn n (r j) (r l) (r (l + 1))

/-! ## Proofs and executable checks -/

variable {N : Nat} {s t : State} {r : Nat → State}

/-- Ignore traffic, staging and unaccepted uploads. -/
structure Still (s t : State) : Prop where
  graph : t.U = s.U
  seq : t.hub.seq = s.hub.seq
  head : t.hub.head = s.hub.head
  nodes : ∀ n, (t.node n).heads = (s.node n).heads ∧
    (t.node n).known = (s.node n).known ∧ (t.node n).lops = (s.node n).lops

/-- One unit of the first component pays for each hub advance. -/
private def Falls (N : Nat) (s t : State) : Prop :=
  (Lex6 (rmeasure N t) (rmeasure N s) ∨ rmeasure N t = rmeasure N s ∧ Still s t) ∧
  t.hub.seq + mBad N t ≤ s.hub.seq + mBad N s

private theorem drop (h : Lex6 (rmeasure N t) (rmeasure N s))
    (seq : t.hub.seq = s.hub.seq) : Falls N s t := by
  refine ⟨.inl h, Nat.add_le_add (Nat.le_of_eq seq) ?_⟩
  suffices ∀ {a b}, Lex6 a b → a.1 ≤ b.1 from this h
  intro a b h
  cases h with
  | left _ _ h => exact Nat.le_of_lt h
  | right => exact Nat.le_refl _

private theorem stage (h : AgreeUpToStaging t s) : Falls N s t := by
  have e := rmeasure_agree (N := N) h
  have hb : mBad N t = mBad N s := congrArg Prod.fst e
  refine ⟨.inr ⟨e, h.graph, by rw [h.hub], by rw [h.hub], fun n =>
    ⟨(h.node n).heads, (h.node n).known, (h.node n).lops⟩⟩, ?_⟩
  rw [hb, h.hub]; exact Nat.le_refl _

private theorem receive {n : Nat} {nd : Node} (d : Discipline N s (s.setNode n nd))
    (hn : n < N) (heads : nd.heads = (s.node n).heads)
    (ops : nd.lops = (s.node n).lops) (objs : nd.lobj = (s.node n).lobj) :
    Falls N s (s.setNode n nd) := by
  by_cases he : ((s.setNode n nd).node n).known = (s.node n).known
  · apply stage
    refine ⟨rfl, rfl, fun i => ?_⟩
    by_cases hi : i = n
    · subst i
      exact ⟨by simpa using ops, by simpa using objs, by simpa using heads, he⟩
    · rw [setNode_ne hi]; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨hc, hs⟩ := d.reply n hn he
    exact drop (measureR_reply hn ⟨rfl, rfl, rfl, rfl, fun _ hi => setNode_ne hi⟩
      (by simpa using heads) hc hs) rfl

private theorem accept (hI : InvR N s) (d : Discipline N s t)
    (seq : t.hub.seq = s.hub.seq + 1) (hist : t.hub.hist = upd s.hub.hist t.hub.seq t.hub.head)
    (graph : t.U = s.U) (node : t.node = s.node)
    (hne : s.hub.head ≠ t.hub.head) (ha : Anc s.U.par s.hub.head t.hub.head) :
    Falls N s t := by
  obtain ⟨n, hn, hc, hh⟩ := d.push (by omega)
  have h := bad_accept (t := t) hI hn hh hne.symm ha graph rfl seq (by rw [hist, seq])
    (fun _ => by rw [node]) (fun _ _ => by rw [node]) hc
  exact ⟨.inl (.left _ _ h), by omega⟩

private theorem falls (hI : InvR N s) (hs : Step N s t) (d : Discipline N s t) :
    Falls N s t := by
  rcases hs with hs | hs
  · cases hs with
    | userOp =>
      have h := d.stopped (Nat.succ_ne_self _)
      simp [State.userOp, State.createOp, State.create] at h
    | merge _ _ _ hn hL h2 => exact drop (measureR_merge hI hn hL h2) rfl
  cases hs with
  | learn _ _ _ _ hn | learnUnfiltered _ _ _ _ hn | loseKnown _ hn | loseVolatile _ hn =>
    exact receive d hn rfl rfl rfl
  | stageOps n | stageObjs n =>
    apply stage
    refine ⟨rfl, rfl, fun i => ?_⟩
    by_cases hi : i = n
    · subst i; constructor <;> simp [State.recvOps, State.recvObjs]
    · constructor <;> simp [State.recvOps, State.recvObjs, setNode_ne hi]
  | casAccept _ _ _ _ hne he ha | hubPushAccept _ _ _ _ _ _ hne he ha =>
    exact accept hI d rfl rfl rfl rfl hne (he ▸ ha)
  | advance _ hn _ hna => exact drop (measureR_advance hI hn hna) rfl
  | realize n x hn =>
    by_cases hl : (s.node n).lops x
    · apply stage
      refine ⟨rfl, rfl, fun i => ?_⟩
      by_cases hi : i = n
      · subst i
        unfold State.realize; rw [setNode_self]
        exact ⟨funext fun y => propext ⟨fun h => h.elim id (fun e => e ▸ hl), Or.inl⟩,
          funext fun o => propext ⟨fun h => h.elim id (hI.lObjs n x o hl), Or.inl⟩, rfl, rfl⟩
      · constructor <;> simp [State.realize, setNode_ne hi]
    · obtain ⟨hc, hx⟩ := d.realize n hn x rfl (by simp [State.realize]) hl
      refine drop ?_ rfl
      rw [rmeasure_agree realize_agree]
      exact measureR_realize hI hn hc hx hl
  | _ => exact ⟨.inr ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, Nat.le_refl _⟩

open Exec in
/-- Check the suffix contract on the same transitions as the conformance oracle. -/
def follows (N : Nat) (s t : EState) : Bool :=
  (t.next == s.next || t.isMergeF s.next) &&
  ((List.range N).all fun n =>
    let a := s.nodeOf n
    let b := t.nodeOf n
    (b.known == a.known || (t.consistentE n &&
      (!s.consistentE n || decide (a.known.seq < b.known.seq)))) &&
    (t.next != s.next || b.lops == a.lops || b.lops.all fun x => a.lops.contains x ||
      (s.consistentE n && ancB s.parF x a.known.head))) &&
  (t.hub.seq == s.hub.seq || (List.range N).any fun n =>
    t.consistentE n && seteq (s.nodeOf n).heads [t.hub.head])

open Exec in
theorem follows_sound {a b : EState} (hp : ParLt a.parF) (h : follows N a b = true) :
    Discipline N (abs a) (abs b) := by
  simp only [follows, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    List.all_eq_true, List.any_eq_true, List.mem_range, List.contains_iff_mem,
    decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, consistentE_iff, ancB_iff hp] at h
  obtain ⟨⟨merge, nodes⟩, push⟩ := h
  refine ⟨fun ne => merge.resolve_left ne, ?_, ?_, ?_⟩
  · intro n hn ne
    obtain ⟨ok, newer⟩ := (nodes n hn).1.resolve_left ne
    exact ⟨ok, fun hc => newer.resolve_left (not_not_intro ((consistentE_iff n).2 hc))⟩
  · intro n hn x e mem fresh
    have changed : (b.nodeOf n).lops ≠ (a.nodeOf n).lops := by
      intro eq
      apply fresh
      change x ∈ (a.nodeOf n).lops
      rw [← eq]; exact mem
    rcases (nodes n hn).2 with (next | same) | added
    · exact absurd (congrArg Univ.next e) next
    · exact absurd same changed
    · exact (added x mem).resolve_left fresh
  · intro ne
    obtain ⟨n, hn, hc, he⟩ := push.resolve_left ne
    refine ⟨n, hn, hc, fun y => ?_⟩
    change setP (a.nodeOf n).heads y ↔ y = b.hub.head
    rw [seteq_setP he]; simp [setP]

/-- The executable guards suffice for the step obligations of a run. -/
theorem of_exec {es : Nat → Exec.EState} {act : Nat → Exec.Action}
    (start : Exec.ExecRReachable N (es 0))
    (steps : ∀ i, Exec.execStep N (es i) (act i) = .ok (es (i+1)))
    (steady : ∀ i, (act i).goesBack = false)
    (d : ∀ i, follows N (es i) (es (i+1)) = true) :
    Run N (fun i => Exec.abs (es i)) := by
  have reach (i : Nat) : Exec.ExecRReachable N (es i) := by
    induction i with
    | zero => exact start
    | succ i ih => exact ih.step _ (steps i)
  exact ⟨Exec.exec_rreachable start, fun i => Exec.exec_sound (steady i) (steps i),
    fun i => follows_sound (Exec.exec_invR (reach i)).parLt (d i)⟩

theorem Run.inv (h : Run N r) (i : Nat) : InvR N (r i) := by
  induction i with
  | zero => exact invR_reachable h.start
  | succ i ih => exact invR_step ih (h.step i)

/-- Even if no reply ever arrives, at most one new acceptance per initially bad node
in total. Stuttering, contention and lost acknowledgements have no retry budget. -/
theorem Run.acceptances (h : Run N r) (i : Nat) :
    (r i).hub.seq + mBad N (r i) ≤ (r 0).hub.seq + mBad N (r 0) := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.le_trans (falls (h.inv i) (h.step i) (h.follows i)).2 ih

/-- A coarse budget that needs only the number of nodes, even after a rollback. -/
theorem Run.head_changes (h : Run N r) (i : Nat) :
    (r i).hub.seq ≤ (r 0).hub.seq + N := by
  have bound (k : Nat) (P : Nat → Prop) : cnt k P ≤ k := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => rw [cnt]; split <;> omega
  have := h.acceptances i
  have : mBad N (r 0) ≤ N := bound N _
  omega

theorem Run.stable (h : Run N r) :
    ∃ k, ∀ i j, k ≤ i → i ≤ j → Still (r i) (r j) := by
  obtain ⟨k, hk⟩ := eventually_quiet lex6_wf (fun i => rmeasure N (r i))
    (fun i => Still (r i) (r (i + 1))) (fun i => (falls (h.inv i) (h.step i) (h.follows i)).1)
  refine ⟨k, fun i j hi hij => ?_⟩
  induction hij with
  | refl => exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | @step j hj ih =>
    have a := hk j (Nat.le_trans hi hj)
    exact ⟨a.graph.trans ih.graph, a.seq.trans ih.seq, a.head.trans ih.head, fun n =>
      ⟨(a.nodes n).1.trans (ih.nodes n).1, (a.nodes n).2.1.trans (ih.nodes n).2.1,
        (a.nodes n).2.2.trans (ih.nodes n).2.2⟩⟩

/-- Once the observation stops changing, the only possible serviced decision is idle. -/
theorem Run.converges (h : Run N r) (fair : Fair N r) :
    ∃ k, ∀ i, k ≤ i → Converged N (r i) := by
  obtain ⟨k, stable⟩ := h.stable
  refine ⟨k, fun a ha n hn => ?_⟩
  obtain ⟨i, j, l, b, H, hai, hij, hjl, hk, hb, hH, ops, objs, turn⟩ := fair n hn a
  have fi := stable a i ha hai
  have fj := stable i j (by omega) hij
  have jl := stable j l (by omega) hjl
  have lv := stable l (l+1) (by omega) (by omega)
  have kn : ((r a).node n).known = ⟨(r a).hub.seq, (r a).hub.head⟩ := by
    rw [← (fi.nodes n).2.1, ← (fj.nodes n).2.1, hk, fi.seq, fi.head]
  refine ⟨?_, kn⟩
  generalize hu : r l = u, hv : r (l+1) = v at turn jl lv
  cases turn with
  | idle single =>
    intro y
    rw [← (fi.nodes n).1, ← (fj.nodes n).1, single, hk, fi.head]
  | merge =>
    have := congrArg Univ.next jl.graph
    exact absurd this (Nat.succ_ne_self _)
  | realize x missing =>
    apply False.elim
    apply missing
    rw [← (jl.nodes n).2.2]
    simp [State.realize]
  | advance need =>
    exfalso
    apply need
    refine ⟨_, ?_, Anc.refl⟩
    rw [← (jl.nodes n).1]
    simpa [State.advance] using (advance_heads_iff_of ((h.inv j).headsAnti n) need
      (y := ((r j).node n).known.head)).2 (Or.inl rfl)
  | fetch x below missing gap =>
    exfalso
    apply gap
    rw [fj.graph, hk] at below
    rw [(fj.nodes n).2.2] at missing
    have sent : (r i).sinceOps b x :=
      ⟨below, fun hx => missing ((h.inv i).lopsAnc hb hx), ((h.inv i).hubClosed x below).1⟩
    refine ⟨(ops x sent).resolve_left (by rwa [(fj.nodes n).2.2]), fun o ho => ?_⟩
    by_cases haveO : H o
    · exact .inl (hH o haveO)
    rw [fj.graph] at ho
    exact objs o ⟨⟨x, sent, ho⟩, haveO, ((h.inv i).hubClosed x below).2 o ho⟩
  | push d new _ u v answer =>
    exfalso
    have current : u.hub.head = ((r j).node n).known.head := by rw [jl.head, fj.head, hk]
    rcases answer with lost | incomplete | accepted
    · exact lost current
    · apply incomplete
      unfold State.upOps State.upObjs
      rw [← jl.graph, ← (jl.nodes n).2.1]
      subst u
      apply pUpload_closed_of (h.inv l).hubClosed
      rw [(jl.nodes n).2.1, ← current]
      exact Anc.refl
    · exact new (accepted.symm.trans (lv.head.trans current))

/-- Eventually every copy holds every operation and its objects. In particular,
agreement on a head cannot mask the disappearance of an earlier operation. -/
theorem Run.replicates (h : Run N r) (fair : Fair N r) :
    ∃ k, ∀ i, k ≤ i → ∀ n, n < N →
      ((r i).node n).known = ⟨(r i).hub.seq, (r i).hub.head⟩ ∧
      ∀ x, x < (r i).U.next →
        ((r i).node n).lops x ∧ ∀ o, o ∈ (r i).U.objs x → ((r i).node n).lobj o := by
  obtain ⟨k, agreed⟩ := h.converges fair
  refine ⟨k, fun i hi n hn => ?_⟩
  have inv := h.inv i
  obtain ⟨heads, known⟩ := agreed i hi n hn
  refine ⟨known, fun x hx => ?_⟩
  have head := inv.headsLocal n _ ((heads _).2 rfl)
  have stored := inv.lopsAnc head (converged_all_acceptedR inv (agreed i hi) hx)
  exact ⟨stored, fun o => inv.lObjs n x o stored⟩

end Musubi.Async
