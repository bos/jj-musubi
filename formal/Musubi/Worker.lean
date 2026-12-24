/-
One open, enrolled daemon session. Each row is one completed dispatch in serve_async.
The environment can delay dispatch, starve a wakeup or keep the machine offline.
-/
import Musubi.Driver

namespace Musubi.Async.Worker

inductive Phase where
  | wait | sync
  deriving DecidableEq

inductive Event where
  | trigger | spurious | retry | blocked | success
  deriving DecidableEq

/-- First request to the sync driver’s peer, excluding connection setup. -/
inductive Request where
  | none | fetch | other
  deriving DecidableEq

structure Observation where
  before : Phase
  event : Event
  after : Phase
  first : Request

/-- A spurious move can return to waiting. A failed attempt can stop before
sending anything. A successful attempt must have started by polling. -/
def Observation.valid (r : Observation) : Bool :=
  match r.event with
  | .trigger => r.before == .wait && r.after == .sync && r.first == .none
  | .spurious => r.before == .wait && r.after == .wait && r.first == .none
  | .retry => r.before == .sync && r.after == .sync && r.first != .other
  | .blocked => r.before == .sync && r.after == .wait && r.first != .other
  | .success => r.before == .sync && r.after == .wait && r.first == .fetch

def check (next : Phase) : List Observation → Bool
  | [] => true
  | row :: rest => row.before == next && row.valid && check row.after rest

#guard check .wait [⟨.wait, .trigger, .sync, .none⟩, ⟨.sync, .retry, .sync, .none⟩,
  ⟨.sync, .success, .wait, .fetch⟩]
#guard !check .wait [⟨.wait, .trigger, .sync, .none⟩, ⟨.wait, .spurious, .wait, .none⟩]
#guard !check .wait [⟨.wait, .trigger, .sync, .none⟩, ⟨.sync, .success, .wait, .none⟩]
#guard !check .sync [⟨.sync, .retry, .sync, .other⟩]

/-- One worker continues taking steps, and spurious moves cannot win every
remaining wait. A blocked handler, shutdown, permanent suspension or
endlessly repeated session restarts need not give such an infinite trace. -/
structure Live (r : Nat → Observation) : Prop where
  valid : ∀ i, (r i).valid = true
  follows : ∀ i, (r (i+1)).before = (r i).after
  wakes : ∀ k, ∃ i, k ≤ i ∧ (r i).event ≠ .spurious

variable {r : Nat → Observation}

/-- Dispatch alone gives attempts, even if none can reach the network. -/
theorem Live.attempts (h : Live r) (k : Nat) : ∃ i, k ≤ i ∧ (r i).before = .sync := by
  obtain ⟨i, late, awake⟩ := h.wakes k
  have ok := h.valid i
  cases e : (r i).event with
  | spurious => exact (awake e).elim
  | trigger =>
    simp [Observation.valid, e] at ok
    exact ⟨i+1, by omega, (h.follows i).trans ok.1.2⟩
  | _ =>
    simp [Observation.valid, e] at ok
    exact ⟨i, late, ok.1.1⟩

/-- Eventually no further attempt fails or is held back by local policy. -/
def Recovers (r : Nat → Observation) : Prop :=
  ∃ m, ∀ i, m ≤ i → (r i).event ≠ .retry ∧ (r i).event ≠ .blocked

theorem Live.polls (h : Live r) (recovers : Recovers r) (k : Nat) :
    ∃ i, k ≤ i ∧ (r i).event = .success ∧ (r i).first = .fetch := by
  obtain ⟨m, good⟩ := recovers
  obtain ⟨i, late, attempt⟩ := h.attempts (max k m)
  obtain ⟨retry, blocked⟩ := good i (by omega)
  have ok := h.valid i
  refine ⟨i, by omega, ?_⟩
  cases e : (r i).event with
  | retry => exact (retry e).elim
  | blocked => exact (blocked e).elim
  | _ => simp_all [Observation.valid]

/-- After losing access, a worker can keep retrying without sending a single request. -/
private def offline (_ : Nat) : Observation := ⟨.sync, .retry, .sync, .none⟩

example : Live offline ∧ ¬Recovers offline ∧ ∀ i, (offline i).first = .none := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl, ?_⟩, ?_, fun _ => rfl⟩
  · exact fun k => ⟨k, Nat.le_refl _, by simp [offline]⟩
  rintro ⟨m, good⟩
  exact (good m (Nat.le_refl _)).1 rfl

/-- A valid loop with no failures can still starve the timer and every other trigger. -/
private def starved (_ : Nat) : Observation := ⟨.wait, .spurious, .wait, .none⟩

example : (∀ i, (starved i).valid = true) ∧ Recovers starved ∧ ¬Live starved := by
  refine ⟨fun _ => rfl, ⟨0, fun _ _ => by simp [starved]⟩, fun h => ?_⟩
  obtain ⟨_, _, never⟩ := h.wakes 0
  exact never rfl

open Exec

/-- Relate each successful attempt to its poll in the global protocol trace.
The adapter must supply the actual effects of the poll and its decision, in
order. Neither the scheduling argument nor the finite worker check proves this. -/
theorem serviced {N : Nat} {es : Nat → EState} {act : Nat → Action}
    {rows : Nat → Nat → Observation} {pos : Nat → Nat → Nat}
    (live : ∀ n, n < N → Live (rows n))
    (recovers : ∀ n, n < N → Recovers (rows n))
    (order : ∀ n, n < N → ∀ i j, i < j →
      (rows n i).first = .fetch → (rows n j).first = .fetch → pos n i < pos n j)
    (driver : ∀ n, n < N → ∀ i, (rows n i).event = .success →
      (rows n i).first = .fetch → Poll es act n (pos n i)) :
    Serviced N es act := by
  intro n hn k
  have polls := (live n hn).polls (recovers n hn)
  suffices ∃ i, k ≤ pos n i ∧ (rows n i).event = .success ∧ (rows n i).first = .fetch by
    obtain ⟨i, late, ok, sent⟩ := this
    exact ⟨_, late, driver n hn i ok sent⟩
  induction k with
  | zero =>
    obtain ⟨i, _, ok⟩ := polls 0
    exact ⟨i, Nat.zero_le _, ok⟩
  | succ k ih =>
    obtain ⟨i, late, _, sent⟩ := ih
    obtain ⟨j, later, ok, next⟩ := polls (i+1)
    have lt := order n hn i j later sent next
    exact ⟨j, by omega, ok, next⟩

end Musubi.Async.Worker
