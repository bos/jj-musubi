/-
The implementation's merged requests (`protocol.md`, "Hub"): `Push` uploads and `Cas`es in one
critical section, and `Fetch` returns the hub's head together with everything accepted since
a base. The policy steps of `Liveness.lean` exchange the fine-grained messages. Here each
merged exchange is shown to be a run of the asynchronous model that ends in a state agreeing
with the corresponding policy step's on everything the measure and convergence depend on:
all but the network and what nodes have staged. So the liveness theorems carry over to a
node that uses the merged requests.

The same holds of a hub that may have gone back (`Regress.lean`): each merged exchange is a
run of the extended system that ends in a state agreeing with the corresponding `PStepR`
step's, and `rmeasure` and convergence read nothing else (`rmeasure_agree`). There a node takes
the head in a reply whatever it knew, as `PStepR` does, which `learnUnfiltered` allows; and a
`Fetch` whose head and `seq` the node knows already stages what it lacks and learns nothing, agreeing
with the state before it (`fetchR_current`).
-/
import Musubi.Regress

namespace Musubi

variable {N : Nat}

/-- Everything a node retains besides staged operations and objects. -/
structure Node.AgreeUpToStaging (s t : Node) : Prop where
  lops : s.lops = t.lops
  lobj : s.lobj = t.lobj
  heads : s.heads = t.heads
  known : s.known = t.known

/-- Two states agree on everything but the network and what nodes have staged. -/
structure AgreeUpToStaging (s t : State) : Prop where
  graph : s.U = t.U
  hub : s.hub = t.hub
  node : ∀ i, (s.node i).AgreeUpToStaging (t.node i)

theorem AgreeUpToStaging.trans {s t u : State} (h₁ : AgreeUpToStaging s t)
    (h₂ : AgreeUpToStaging t u) : AgreeUpToStaging s u :=
  ⟨h₁.graph.trans h₂.graph, h₁.hub.trans h₂.hub, fun n =>
    ⟨(h₁.node n).lops.trans (h₂.node n).lops, (h₁.node n).lobj.trans (h₂.node n).lobj,
      (h₁.node n).heads.trans (h₂.node n).heads, (h₁.node n).known.trans (h₂.node n).known⟩⟩

theorem measureTail_agree {s t : State} (h : AgreeUpToStaging s t) :
    measureTail N s = measureTail N t := by
  simp only [measureTail, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply sumN_congr; intro i _; unfold mMiss; rw [h.graph, h.hub, (h.node i).lops]
  · apply sumN_congr; intro i _; unfold mAdv; rw [h.graph, (h.node i).heads, (h.node i).known]
  · apply sumN_congr; intro i _; unfold mMulti; rw [(h.node i).heads]

theorem measure_agree {s t : State} (h : AgreeUpToStaging s t) : measure N s = measure N t := by
  simp only [measure, Prod.mk.injEq]
  refine ⟨?_, ?_, measureTail_agree h⟩
  · apply cnt_congr; intro i _; unfold dirty; rw [h.graph, h.hub, (h.node i).heads]
  · apply sumN_congr; intro i _; unfold mStale; rw [h.hub, (h.node i).known]

theorem converged_agree {s t : State} (h : AgreeUpToStaging s t) :
    Converged N s ↔ Converged N t := by
  unfold Converged
  simp only [h.hub, (h.node _).heads, (h.node _).known]

/-! ## `Push` -/

/-- A `push` of what `Upload` would send, accepted, then `Accepted` learned: the effect of
`PStep.pushAccept`. -/
theorem pushAccept_merged {s : State} (h : Reachable N s) {n hd : Nat} (hn : n < N)
    (hh : ∀ y, (s.node n).heads y ↔ y = hd) (hne : hd ≠ (s.node n).known.head)
    (hk : Anc s.U.par (s.node n).known.head hd) (hacc : s.hub.head = (s.node n).known.head) :
    ∃ s', Reachable N s' ∧ AgreeUpToStaging s' (s.pPushAccept n hd) := by
  have hI := inv_reachable h
  have hl := hI.headsLocal n hd ((hh hd).2 rfl)
  have r1 := pushUpload_run (fun h st => h.step (Or.inr st)) h hn (hI.lParents n) (hI.lObjs n) hl
  have r2 := r1.step (Or.inr (SyncStep.hubPushAccept _ n (s.upOps n hd) (s.upObjs n hd)
    (s.node n).known.head hd ⟨_, Or.inr rfl, fun _ h => h⟩
    (fun e => hne ((show s.hub.head = hd from e).symm.trans hacc)) hacc hk
    (pUpload_closed hI)))
  have r3 := r2.step (Or.inr (SyncStep.learn _ n .accepted (s.hub.seq + 1) hd hn
    (Or.inl (Or.inr rfl)) (Nat.lt_succ_of_le (hI.known n).1)))
  exact ⟨_, r3, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The effect of `PStep.pushIdem`. -/
theorem pushIdem_merged {s : State} (h : Reachable N s) {n hd : Nat} (hn : n < N)
    (hh : ∀ y, (s.node n).heads y ↔ y = hd) (hne : hd ≠ (s.node n).known.head)
    (hidem : s.hub.head = hd) :
    ∃ s', Reachable N s' ∧ AgreeUpToStaging s' (s.pPushIdem n hd) := by
  have hI := inv_reachable h
  have hl := hI.headsLocal n hd ((hh hd).2 rfl)
  have hlt : (s.node n).known.seq < s.hub.seq := hI.knownSeqLt (by rw [hidem]; exact hne)
  have r1 := pushUpload_run (fun h st => h.step (Or.inr st)) h hn (hI.lParents n) (hI.lObjs n) hl
  have r2 := r1.step (Or.inr (SyncStep.hubPushIdem _ n (s.upOps n hd) (s.upObjs n hd)
    (s.node n).known.head hd ⟨_, Or.inr rfl, fun _ h => h⟩ hidem))
  have r3 := r2.step (Or.inr (SyncStep.learn _ n .accepted s.hub.seq s.hub.head hn
    (Or.inr rfl) hlt))
  exact ⟨_, r3, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The effect of `PStep.pushReject`. -/
theorem pushReject_merged {s : State} (h : Reachable N s) {n hd : Nat} (hn : n < N)
    (hh : ∀ y, (s.node n).heads y ↔ y = hd) (hrej : s.hub.head ≠ (s.node n).known.head)
    (hrej' : s.hub.head ≠ hd) :
    ∃ s', Reachable N s' ∧ AgreeUpToStaging s' (s.pPushReject n hd) := by
  have hI := inv_reachable h
  have hl := hI.headsLocal n hd ((hh hd).2 rfl)
  have hlt : (s.node n).known.seq < s.hub.seq := hI.knownSeqLt hrej
  have r1 := pushUpload_run (fun h st => h.step (Or.inr st)) h hn (hI.lParents n) (hI.lObjs n) hl
  have r2 := r1.step (Or.inr (SyncStep.hubPushReject _ n (s.upOps n hd) (s.upObjs n hd)
    (s.node n).known.head hd ⟨_, Or.inr rfl, fun _ h => h⟩ hrej' (Or.inl hrej)))
  have r3 := r2.step (Or.inr (SyncStep.learn _ n .rejected s.hub.seq s.hub.head hn
    (Or.inr rfl) hlt))
  exact ⟨_, r3, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-! ## `Fetch` -/

/-- Under either policy a fetch learns the head and stages the operations and objects
the node lacks. The messages left in the network do not affect these observations. -/
private theorem fetch_stages {s : State} {n b : Nat} {H : OSet} (hI : Base N s)
    (hb : (s.node n).lops b) (hH : ∀ o, H o → (s.node n).lobj o) :
    let t := ((s.pLearn n).recvOps n (s.sinceOps b)).recvObjs n (s.sinceObjs b H)
    (∀ i, (t.node i).AgreeUpToStaging ((s.pLearn n).node i)) ∧
      ∀ x, Anc s.U.par x s.hub.head → ¬ (s.node n).lops x →
        (t.node n).sops x ∧ ∀ o ∈ s.U.objs x, (t.node n).lobj o ∨ (t.node n).sobj o := by
  refine ⟨fun i => ?_, fun x hx hnl => ?_⟩
  · by_cases hi : i = n <;> constructor <;> simp [State.recvObjs, State.recvOps, hi, setNode_ne]
  · have hxb : ¬ Anc s.U.par x b := fun hxb => hnl (hI.lopsAnc hb hxb)
    have hsince : s.sinceOps b x := ⟨hx, hxb, (hI.hubClosed x hx).1⟩
    refine ⟨?_, fun o ho => ?_⟩
    · simp [State.recvObjs, State.recvOps, State.pLearn, State.learn, hsince]
    · by_cases hoH : H o
      · left
        simp [State.recvObjs, State.recvOps, State.pLearn, State.learn]
        exact hH o hoH
      · right
        have : s.sinceObjs b H o := ⟨⟨x, hsince, ho⟩, hoH, (hI.hubClosed x hx).2 o ho⟩
        simp [State.recvObjs, State.recvOps, State.pLearn, State.learn, this]

/-- A `fetch` from a local base `b`, with haves the node has, answered and taken in: the
effect of `PStep.learn`, and afterwards every operation the node lacks below the head it
learned is staged with its objects at hand, so that `Realize` can take each in turn. -/
theorem fetch_merged {s : State} (h : Reachable N s) {n b : Nat} {H : OSet} (hn : n < N)
    (hs : (s.node n).known.seq < s.hub.seq) (hb : (s.node n).lops b)
    (hH : ∀ o, H o → (s.node n).lobj o) :
    ∃ s', Reachable N s' ∧ AgreeUpToStaging s' (s.pLearn n) ∧
      ∀ x, Anc s.U.par x s.hub.head → ¬ (s.node n).lops x →
        (s'.node n).sops x ∧ ∀ o ∈ s.U.objs x, (s'.node n).lobj o ∨ (s'.node n).sobj o := by
  have hI := inv_reachable h
  have r1 := h.step (Or.inr (SyncStep.fetchAll s n b H hn))
  have r2 := r1.step (Or.inr (SyncStep.hubFetch _ n b H (Or.inr rfl)))
  have r3 := r2.step (Or.inr (SyncStep.learn _ n .head s.hub.seq s.hub.head hn
    (Or.inl (Or.inl (Or.inr rfl))) hs))
  have r4 := r3.step (Or.inr (SyncStep.recvOps _ n (s.sinceOps b) hn (Or.inl (Or.inr rfl))))
  have r5 := r4.step (Or.inr (SyncStep.recvObjs _ n (s.sinceObjs b H) hn (Or.inr rfl)))
  obtain ⟨agree, staged⟩ := fetch_stages hI.toBase hb hH
  exact ⟨_, r5, ⟨rfl, rfl, agree⟩, staged⟩

/-- Realizing a staged operation has the effect of `PStep.realize`, which fetches it first. -/
theorem realize_agree {s : State} {n x : Nat} :
    AgreeUpToStaging (s.realize n x) (s.pRealize n x) := by
  refine ⟨rfl, rfl, fun i => ?_⟩
  by_cases hi : i = n <;> constructor <;>
    simp [State.realize, State.pRealize, State.recvObjs, State.recvOps, State.setNode,
      State.send, upd, hi]

/-! ## A hub that may have gone back -/

theorem rmeasure_agree {s t : State} (h : AgreeUpToStaging s t) :
    rmeasure N s = rmeasure N t := by
  simp only [rmeasure, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, measureTail_agree h⟩
  · apply cnt_congr; intro i _
    unfold Good Consistent Settled
    rw [h.graph, h.hub, (h.node i).heads, (h.node i).known]
  · apply cnt_congr; intro i _; unfold Consistent; rw [h.hub, (h.node i).known]
  · apply sumN_congr; intro i _
    exact staleR_congr (congrArg (·.seq) h.hub) (congrArg (·.hist) h.hub) (h.node i).known

/-- The effect of `PStepR.pushAccept`. -/
theorem pushAcceptR_merged {s : State} (h : RReachable N s) {n hd : Nat} (hn : n < N)
    (hh : ∀ y, (s.node n).heads y ↔ y = hd) (hne : hd ≠ (s.node n).known.head)
    (hk : Anc s.U.par (s.node n).known.head hd) (hacc : s.hub.head = (s.node n).known.head) :
    ∃ s', RReachable N s' ∧ AgreeUpToStaging s' (s.pPushAccept n hd) := by
  have hI := invR_reachable h
  have hl := hI.headsLocal n hd ((hh hd).2 rfl)
  have r1 := pushUpload_run (fun h st => h.sync st) h hn (hI.lParents n) (hI.lObjs n) hl
  have r2 := r1.sync (SyncStep.hubPushAccept _ n (s.upOps n hd) (s.upObjs n hd)
    (s.node n).known.head hd ⟨_, Or.inr rfl, fun _ h => h⟩
    (fun e => hne ((show s.hub.head = hd from e).symm.trans hacc)) hacc hk
    (pUpload_closed_of hI.hubClosed (by rw [hacc]; exact Anc.refl)))
  have r3 := r2.sync (SyncStep.learnUnfiltered _ n .accepted (s.hub.seq + 1) hd hn
    (Or.inl (Or.inr rfl)))
  exact ⟨_, r3, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The effect of `PStepR.pushIdem`. -/
theorem pushIdemR_merged {s : State} (h : RReachable N s) {n hd : Nat} (hn : n < N)
    (hh : ∀ y, (s.node n).heads y ↔ y = hd) (hidem : s.hub.head = hd) :
    ∃ s', RReachable N s' ∧ AgreeUpToStaging s' (s.pPushIdem n hd) := by
  have hI := invR_reachable h
  have hl := hI.headsLocal n hd ((hh hd).2 rfl)
  have r1 := pushUpload_run (fun h st => h.sync st) h hn (hI.lParents n) (hI.lObjs n) hl
  have r2 := r1.sync (SyncStep.hubPushIdem _ n (s.upOps n hd) (s.upObjs n hd)
    (s.node n).known.head hd ⟨_, Or.inr rfl, fun _ h => h⟩ hidem)
  have r3 := r2.sync (SyncStep.learnUnfiltered _ n .accepted s.hub.seq s.hub.head hn
    (Or.inr rfl))
  exact ⟨_, r3, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The effect of `PStepR.pushReject`. -/
theorem pushRejectR_merged {s : State} (h : RReachable N s) {n hd : Nat} (hn : n < N)
    (hh : ∀ y, (s.node n).heads y ↔ y = hd) (hrej : s.hub.head ≠ (s.node n).known.head)
    (hrej' : s.hub.head ≠ hd) :
    ∃ s', RReachable N s' ∧ AgreeUpToStaging s' (s.pPushReject n hd) := by
  have hI := invR_reachable h
  have hl := hI.headsLocal n hd ((hh hd).2 rfl)
  have r1 := pushUpload_run (fun h st => h.sync st) h hn (hI.lParents n) (hI.lObjs n) hl
  have r2 := r1.sync (SyncStep.hubPushReject _ n (s.upOps n hd) (s.upObjs n hd)
    (s.node n).known.head hd ⟨_, Or.inr rfl, fun _ h => h⟩ hrej' (Or.inl hrej))
  have r3 := r2.sync (SyncStep.learnUnfiltered _ n .rejected s.hub.seq s.hub.head hn
    (Or.inr rfl))
  exact ⟨_, r3, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- A `fetch` from a local base `b`, with haves the node has, answered and taken in, whatever
head the node knew: the effect of `PStepR.learn`, and every operation the node lacks below
the hub's head staged with its objects at hand. -/
theorem fetchR_merged {s : State} (h : RReachable N s) {n b : Nat} {H : OSet} (hn : n < N)
    (hb : (s.node n).lops b) (hH : ∀ o, H o → (s.node n).lobj o) :
    ∃ s', RReachable N s' ∧ AgreeUpToStaging s' (s.pLearn n) ∧
      ∀ x, Anc s.U.par x s.hub.head → ¬ (s.node n).lops x →
        (s'.node n).sops x ∧ ∀ o ∈ s.U.objs x, (s'.node n).lobj o ∨ (s'.node n).sobj o := by
  have hI := invR_reachable h
  have r1 := h.sync (SyncStep.fetchAll s n b H hn)
  have r2 := r1.sync (SyncStep.hubFetch _ n b H (Or.inr rfl))
  have r3 := r2.sync (SyncStep.learnUnfiltered _ n .head s.hub.seq s.hub.head hn
    (Or.inl (Or.inl (Or.inr rfl))))
  have r4 := r3.sync (SyncStep.recvOps _ n (s.sinceOps b) hn (Or.inl (Or.inr rfl)))
  have r5 := r4.sync (SyncStep.recvObjs _ n (s.sinceObjs b H) hn (Or.inr rfl))
  obtain ⟨agree, staged⟩ := fetch_stages hI.toBase hb hH
  exact ⟨_, r5, ⟨rfl, rfl, agree⟩, staged⟩

/-- A `fetch` by a node that knows the hub's head and `seq` already learns nothing, so no policy step
corresponds to it: it ends agreeing with the state before it, and stages what the node lacks
below the head as `fetchR_merged` does. -/
theorem fetchR_current {s : State} (h : RReachable N s) {n b : Nat} {H : OSet} (hn : n < N)
    (hb : (s.node n).lops b) (hH : ∀ o, H o → (s.node n).lobj o)
    (hk : (s.node n).known = ⟨s.hub.seq, s.hub.head⟩) :
    ∃ s', RReachable N s' ∧ AgreeUpToStaging s' s ∧
      ∀ x, Anc s.U.par x s.hub.head → ¬ (s.node n).lops x →
        (s'.node n).sops x ∧ ∀ o ∈ s.U.objs x, (s'.node n).lobj o ∨ (s'.node n).sobj o := by
  obtain ⟨s', r, ha, hst⟩ := fetchR_merged h hn hb hH
  have hp : AgreeUpToStaging (s.pLearn n) s := by
    refine ⟨rfl, rfl, fun i => ?_⟩
    by_cases hi : i = n
    · subst hi
      constructor <;> simp [State.pLearn, State.learn, State.setNode, State.send, hk]
    · constructor <;> simp [State.pLearn, State.learn, State.setNode, State.send, upd, hi]
  exact ⟨s', r, ha.trans hp, hst⟩

end Musubi
