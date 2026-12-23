/-
The operation DAG: `anc*`, its order properties, transport across creation of a fresh
operation, and the `max` operator on sets of heads.
-/
import Musubi.Basic

namespace Musubi

/-- `Anc par a x` means `a ∈ anc*(x)`: `a` is `x` or an ancestor of `x`, following the
`par` (parents) function. -/
inductive Anc (par : Nat → List Nat) (a : Nat) : Nat → Prop
  | refl : Anc par a a
  | step {p x : Nat} : p ∈ par x → Anc par a p → Anc par a x

/-- Parents have strictly smaller ids. Fresh ids are allocated in increasing order, so this
holds of every reachable universe and makes the graph acyclic. -/
def ParLt (par : Nat → List Nat) : Prop := ∀ y p, p ∈ par y → p < y

/-- `max(S)`: the elements of `S` that are not ancestors of another element of `S`. -/
def maxSet (par : Nat → List Nat) (S : OSet) : OSet :=
  fun x => S x ∧ ∀ y, S y → Anc par x y → x = y

/-- The maximal operations in a list, in their original order. -/
def maximalOps (isAnc : Nat → Nat → Bool) (ops : List Nat) : List Nat :=
  ops.filter fun x => ops.all fun y => x == y || !isAnc x y

theorem mem_maximalOps {par : Nat → List Nat} {isAnc : Nat → Nat → Bool}
    (hAnc : ∀ x y, isAnc x y = true ↔ Anc par x y) {ops : List Nat} {x : Nat} :
    x ∈ maximalOps isAnc ops ↔ maxSet par (· ∈ ops) x := by
  simp only [maximalOps, maxSet, List.mem_filter, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun y hy hxy => ?_⟩
    rcases hall y hy with h | h
    · exact h
    · rw [← Bool.not_eq_true, hAnc] at h
      exact absurd hxy h
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun y hy => ?_⟩
    by_cases hxy : Anc par x y
    · exact Or.inl (hall y hy hxy)
    · right
      rw [← Bool.not_eq_true, hAnc]
      exact hxy

namespace Anc

variable {par : Nat → List Nat}

theorem parent {p x : Nat} (h : p ∈ par x) : Anc par p x := step h refl

theorem trans {a b c : Nat} (hab : Anc par a b) (hbc : Anc par b c) : Anc par a c := by
  induction hbc with
  | refl => exact hab
  | step hp _ ih => exact step hp ih

theorem le (hlt : ParLt par) {a x : Nat} (h : Anc par a x) : a ≤ x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hp _ ih => exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (hlt _ _ hp))

theorem lt_of_ne (hlt : ParLt par) {a x : Nat} (h : Anc par a x) (hne : a ≠ x) : a < x :=
  Nat.lt_of_le_of_ne (h.le hlt) hne

theorem antisymm (hlt : ParLt par) {a b : Nat} (hab : Anc par a b) (hba : Anc par b a) :
    a = b := Nat.le_antisymm (hab.le hlt) (hba.le hlt)

/-- A set closed under parents is closed under ancestors. -/
theorem closed {S : OSet} (hS : ∀ x p, S x → p ∈ par x → S p) {a x : Nat}
    (h : Anc par a x) (hx : S x) : S a := by
  induction h with
  | refl => exact hx
  | step hp _ ih => exact ih (hS _ _ hx hp)

/-- `x ∉ anc*(y)` when `x > y`. -/
theorem not_of_lt (hlt : ParLt par) {a x : Nat} (h : x < a) : ¬ Anc par a x :=
  fun hA => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (hA.le hlt) h)

end Anc

/-- `anc*(x)` is `x` and what its parents reach. -/
theorem anc_cases {par : Nat → List Nat} {a x : Nat} (hA : Anc par a x) :
    a = x ∨ ∃ p ∈ par x, Anc par a p := by
  cases hA with
  | refl => exact Or.inl rfl
  | step hp hA => exact Or.inr ⟨_, hp, hA⟩

/-- Search for one ancestor. In a parent-first numbering, a branch can stop as soon
as it reaches or passes the target. -/
def isAncestor (par : Nat → List Nat) (a x : Nat) : Bool :=
  a == x || (decide (a < x) && (par x).any fun p => if p < x then isAncestor par a p else false)
termination_by x

theorem isAncestor_sound {par : Nat → List Nat} {a x : Nat} (h : isAncestor par a x = true) :
    Anc par a x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [isAncestor] at h
    simp at h
    rcases h with rfl | ⟨-, p, hp, hpx, hrec⟩
    · exact Anc.refl
    · exact Anc.step hp (ih p hpx hrec)

theorem isAncestor_iff {par : Nat → List Nat} (hlt : ParLt par) (a x : Nat) :
    isAncestor par a x = true ↔ Anc par a x := by
  refine ⟨isAncestor_sound, ?_⟩
  intro h
  induction h with
  | refl => rw [isAncestor]; simp
  | @step p x hp hap ih =>
    have hpx := hlt x p hp
    rw [isAncestor]
    simp
    exact Or.inr ⟨Nat.lt_of_le_of_lt (hap.le hlt) hpx, p, hp, hpx, ih⟩

/-- Two parent functions that agree throughout `anc*(x)` give `x` the same `anc*`. -/
theorem anc_local {p₁ p₂ : Nat → List Nat} {x : Nat} (hpar : ∀ b, Anc p₁ b x → p₁ b = p₂ b)
    {a : Nat} : Anc p₁ a x ↔ Anc p₂ a x := by
  constructor
  · intro hA
    have : ∀ y, Anc p₁ a y → (∀ b, Anc p₁ b y → p₁ b = p₂ b) → Anc p₂ a y := by
      intro y hy
      induction hy with
      | refl => intro _; exact Anc.refl
      | @step p y hp _ ih =>
        intro hb
        have hp₂ : p ∈ p₂ y := by rw [← hb y Anc.refl]; exact hp
        exact Anc.step hp₂ (ih (fun b hb' => hb b (Anc.trans hb' (Anc.parent hp))))
    exact this x hA hpar
  · intro hA
    have : ∀ y, Anc p₂ a y → Anc p₁ y x → Anc p₁ a y := by
      intro y hy
      induction hy with
      | refl => intro _; exact Anc.refl
      | @step p y hp _ ih =>
        intro hyx
        have hp₁ : p ∈ p₁ y := by rw [hpar y hyx]; exact hp
        exact Anc.step hp₁ (ih (Anc.trans (Anc.parent hp₁) hyx))
    exact this x hA Anc.refl

/-! ## Transport across the creation of a fresh operation -/

theorem parLt_upd {par : Nat → List Nat} (hlt : ParLt par) {o : Nat} {L : List Nat}
    (hL : ∀ p ∈ L, p < o) : ParLt (upd par o L) := by
  intro y p hp
  by_cases hy : y = o
  · subst hy; simp at hp; exact hL p hp
  · rw [upd_ne _ _ hy] at hp; exact hlt y p hp

/-- Creating operation `o` with parents `L` does not change `anc*` of older operations. -/
theorem anc_upd_iff {par : Nat → List Nat} (hlt : ParLt par) {o : Nat} {L : List Nat}
    (hL : ∀ p ∈ L, p < o) {a x : Nat} (hx : x < o) :
    Anc (upd par o L) a x ↔ Anc par a x := by
  have hlt' := parLt_upd hlt hL
  constructor
  · intro h
    induction h with
    | refl => exact Anc.refl
    | @step p y hp _ ih =>
      have hy : y ≠ o := Nat.ne_of_lt hx
      rw [upd_ne _ _ hy] at hp
      exact Anc.step hp (ih (Nat.lt_trans (hlt _ _ hp) hx))
  · intro h
    induction h with
    | refl => exact Anc.refl
    | @step p y hp _ ih =>
      have hy : y ≠ o := Nat.ne_of_lt hx
      have hp' : p ∈ upd par o L y := by rw [upd_ne _ _ hy]; exact hp
      exact Anc.step hp' (ih (Nat.lt_trans (hlt _ _ hp) hx))

/-- `anc*` of the fresh operation itself. -/
theorem anc_upd_new {par : Nat → List Nat} (hlt : ParLt par) {o : Nat} {L : List Nat}
    (hL : ∀ p ∈ L, p < o) {a : Nat} :
    Anc (upd par o L) a o ↔ a = o ∨ ∃ p ∈ L, Anc par a p := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | step hp hA =>
      simp at hp
      exact Or.inr ⟨_, hp, (anc_upd_iff hlt hL (hL _ hp)).1 hA⟩
  · rintro (rfl | ⟨p, hp, hA⟩)
    · exact Anc.refl
    · exact Anc.step (by simp; exact hp) ((anc_upd_iff hlt hL (hL _ hp)).2 hA)

/-- Every element of a bounded set is below one of its maximal elements. -/
theorem maxSet_covers {par : Nat → List Nat} (hlt : ParLt par) {S : OSet} {B : Nat}
    (hB : ∀ y, S y → y < B) {x : Nat} (hx : S x) : ∃ y, maxSet par S y ∧ Anc par x y := by
  obtain ⟨m, ⟨hSm, hAm⟩, hmax⟩ :=
    exists_max_le (Q := fun m => S m ∧ Anc par x m) (x := B)
      ⟨hx, Anc.refl⟩ (fun m hm => Nat.le_of_lt (hB m hm.1))
  refine ⟨m, ⟨hSm, fun y hy hmy => ?_⟩, hAm⟩
  have := hmax y ⟨hy, hAm.trans hmy⟩
  exact Nat.le_antisymm (hmy.le hlt) this

end Musubi
