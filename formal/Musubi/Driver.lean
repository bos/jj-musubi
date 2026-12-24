/-
A service condition on the oracle's actions. Arbitrarily late successful polls are
an environmental assumption. The first decision needn't win, or finish a sync.
-/
import Musubi.Async

namespace Musubi.Async

open Exec

/-- Extra obligations on the first decision after a complete poll. `none` is idle,
which has no state transition. The action still has to pass `execStep`. -/
def first (s : EState) (n : Nat) : Option Action → Bool
  | none => seteq (s.nodeOf n).heads [(s.nodeOf n).known.head]
  | some (.merge m ..) | some (.advance m) => m == n
  | some (.realize m x) => m == n && !(s.nodeOf n).lops.contains x
  | some (.pushAll m S O e d) =>
    m == n && e == (s.nodeOf n).known.head && d != e && ancB s.parF e d &&
      seteq S (s.upOpsL n d) && seteq O (s.upObjsL n d)
  | _ => false

/-- Service assumes a complete operation import. A partial import is a safety step,
but needn't fill the delta even with an unchanged hub. Match messages by payload. -/
def answered (a reply : Action) : Prop :=
  match a with
  | .pushAll n S O e d =>
    ∃ result, reply = .replyPush n S O e d S.length result
  | _ => True

/-- The node took in the sampled head and has the delta from its local base.
Include objects already advertised, which can be in staging. -/
def received (s t : EState) (n b : Nat) : Prop :=
  (t.nodeOf n).known = ⟨s.hub.seq, s.hub.head⟩ ∧ b ∈ (s.nodeOf n).lops ∧
  (∀ x ∈ s.sinceOpsL b, x ∈ (t.nodeOf n).lops ∨ x ∈ (t.nodeOf n).sops) ∧
  (∀ o ∈ s.sinceObjsL b [], o ∈ (t.nodeOf n).lobj ∨ o ∈ (t.nodeOf n).sobj)

instance (s t : EState) (n b : Nat) : Decidable (received s t n b) := by
  unfold received
  infer_instance

/-- A send, a matching sample and a later observation with the effects of receipt.
The node can already be caught up, or take a qualifying action at that observation.
Earlier decisions need not qualify. A push can be handled later still. -/
def Poll (es : Nat → EState) (act : Nat → Action) (n p : Nat) : Prop :=
  ∃ i j b H, p < i ∧ i < j ∧
    act p = .fetchAll n b H ∧ act i = .hubFetch n b H ∧ received (es i) (es j) n b ∧
    (first (es j) n none = true ∨
      (first (es j) n (act j) = true ∧ ∃ l, j ≤ l ∧ answered (act j) (act l)))

/-- Each node receives service arbitrarily late in the execution. -/
def Serviced (N : Nat) (es : Nat → EState) (act : Nat → Action) : Prop :=
  ∀ n, n < N → ∀ k, ∃ p, k ≤ p ∧ Poll es act n p

variable {N n : Nat} {s t u v : EState}

private theorem push_turn {S O : List Nat} {e d : Nat} {a : Action}
    (ok : first s n (.some (.pushAll n S O e d)) = true)
    (matched : answered (.pushAll n S O e d) a)
    (step : execStep N u a = .ok v) (lt : ParLt s.parF) (graph : u.parF = s.parF) :
    Turn n (abs s) (abs u) (abs v) := by
  simp only [first, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨_, rfl⟩, ne⟩, anc⟩, ops⟩, objs⟩ := ok
  refine .push d ne ((ancB_iff lt).1 anc) _ _ ?_
  obtain ⟨result, rfl⟩ := matched
  cases result
  · unstep [execStep, execCore, List.take_length] step with _ _ _ eq
    rw [(abs_send_rest _).2.1]
    exact .inr (.inr (of_decide_eq_true eq))
  · unstep [execStep, execCore, List.take_length] step with _ _ _ _ _ _ _
    rw [(abs_send_rest _).2.1, (abs_send_rest _).2.1]
    exact .inr (.inr rfl)
  · unstep [execStep, execCore, List.take_length] step with _ _ _ _ reject
    simp [graph, anc] at reject
    exact .inl reject
  · unstep [execStep, execCore, List.take_length] step with _ _ _ _ _ missing
    refine .inr (.inl ?_)
    have ho : (abs s).upOps n d = setP S := by
      rw [seteq_setP ops]; exact funext fun _ => propext (mem_upOpsL lt).symm
    have hb : (abs s).upObjs n d = setP O := by
      rw [seteq_setP objs]; exact funext fun _ => propext (mem_upObjsL lt).symm
    rw [ho, hb, ← abs_hubStore]
    intro closed
    have yes := (closedB_iff (es := u.hubStore S O) (graph.symm ▸ lt : ParLt u.parF)).2 closed
    rw [yes] at missing
    contradiction

private theorem decision {a reply : Action}
    (ok : first s n a = true) (step : execStep N s a = .ok t)
    (hub : execStep N u reply = .ok v) (matched : answered a reply)
    (graph : u.parF = s.parF) :
    (∀ w, Turn n (abs s) (abs t) w) ∨ Turn n (abs s) (abs u) (abs v) := by
  have lt := parOK_parLt (req_ok step).1
  cases a <;> try contradiction
  case merge m L O =>
    obtain rfl : m = n := beq_iff_eq.mp ok
    unstep [execStep, execCore] step with _ _ _ _ _
    rw [abs_mergeOp]
    exact .inl fun _ => .merge ..
  case realize m x =>
    simp [first] at ok
    obtain ⟨rfl, missing⟩ := ok
    unstep [execStep, execCore] step with _ _ _ _ _
    rw [abs_realize]
    exact .inl fun _ => .realize x missing _
  case advance m =>
    obtain rfl : m = n := beq_iff_eq.mp ok
    unstep [execStep, execCore] step with _ _ _ need
    rw [abs_advance lt]
    have guard : ¬ ∃ g, (abs s |>.node m).heads g ∧ Anc s.parF (s.nodeOf m).known.head g := by
      rintro ⟨g, hg, hA⟩
      simp only [Bool.not_eq_true', List.any_eq_false] at need
      exact need g hg ((ancB_iff lt).2 hA)
    exact .inl fun _ => .advance guard _
  case pushAll m S O e d =>
    have eq : m = n := by simp [first] at ok; exact ok.1.1.1.1.1
    subst m
    exact .inr (push_turn ok matched hub lt graph)

/-- A serviced execution satisfies the state-based progress condition. Use an
arbitrarily late poll so that the graph used for a push cannot change in flight. -/
theorem Serviced.fair {es : Nat → EState} {act : Nat → Action}
    (service : Serviced N es act) (run : Run N (fun i => abs (es i)))
    (steps : ∀ i, execStep N (es i) (act i) = .ok (es (i+1))) :
    Fair N (fun i => abs (es i)) := by
  obtain ⟨m, stable⟩ := run.stable
  intro n hn k
  obtain ⟨p, hp, i, j, b, H, hi, hj, _, _, ⟨known, base, ops, objs⟩, choice⟩ :=
    service n hn (max k m)
  have lt := parOK_parLt (req_ok (steps i)).1
  have turn : ∃ l, j ≤ l ∧ Turn n (abs (es j)) (abs (es l)) (abs (es (l+1))) := by
    rcases choice with idle | ⟨ok, l, jl, matched⟩
    · refine ⟨j, Nat.le_refl _, .idle ?_ _ _⟩
      intro y
      change setP (es j |>.nodeOf n).heads y ↔ y = (es j |>.nodeOf n).known.head
      rw [seteq_setP (a := (es j |>.nodeOf n).heads)
        (b := [(es j |>.nodeOf n).known.head]) idle]
      simp [setP]
    · have graph := (stable j l (by omega) jl).graph
      rcases decision ok (steps j) (steps l) matched (congrArg Univ.par graph) with done | push
      · exact ⟨j+1, by omega, done _⟩
      · exact ⟨l, jl, push⟩
  obtain ⟨l, jl, done⟩ := turn
  exact ⟨i, j, l, b, setP [], by omega, by omega, jl, known, base,
    fun _ h => False.elim (List.not_mem_nil h),
    fun x hx => ops x ((mem_sinceOpsL lt).2 hx),
    fun o ho => objs o ((mem_sinceObjsL lt).2 ho), done⟩

/-- One copy that stops polling defeats service, even after a prefix of successful polls.
The copies may already agree. -/
theorem no_service_without_polls {es : Nat → EState} {act : Nat → Action}
    (hn : n < N) (k : Nat) (silent : ∀ i ≥ k, ∀ b H, act i ≠ .fetchAll n b H) :
    ¬ Serviced N es act := by
  intro service
  obtain ⟨p, late, _, _, b, H, _, _, send, _⟩ := service n hn k
  exact silent p late b H send

end Musubi.Async
