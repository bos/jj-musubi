/-
One daemon worker's first sync. The watch channel serializes the gate, cancellation and
the result of writing the leave. Scheduling and the filesystem are outside the model.
-/
namespace Musubi.FirstSync

inductive Stage where
  | starting | closed | opened | applying | applied | stopping | stopped
  deriving DecidableEq

inductive Event where
  | start | inheritApplied | apply | close | stop | left | failed
  deriving DecidableEq

/-- A stop reserves the gate. Only the caller that reserved it supplies the result. -/
def step : Stage → Event → Stage
  | .starting, .start => .opened
  | .starting, .inheritApplied | .starting, .apply | .opened, .apply => .applying
  | .closed, .inheritApplied | .closed, .apply | .applying, .close => .applied
  | .starting, .close | .opened, .close | .stopping, .failed => .closed
  | .opened, .stop => .stopping
  | .stopping, .left => .stopped
  | s, _ => s

def mayApply (s : Stage) : Bool := decide (s ≠ .stopping ∧ s ≠ .stopped)

def applied (s : Stage) : Bool := decide (s = .applying ∨ s = .applied)

/-- Once granted, permission stays recorded even after the command returns. -/
theorem applied_kept (s : Stage) (events : List Event) (h : applied s = true) :
    applied (events.foldl step s) = true := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih =>
    apply ih (step s e)
    revert h
    cases s <;> cases e <;> decide

/-- No cancellation after passing the gate can leave the hive. -/
theorem apply_blocks_stop (s : Stage) (events : List Event) (h : mayApply s = true) :
    events.foldl step (step s .apply) ≠ .stopped := by
  have kept := applied_kept (step s .apply) events (by
    revert h
    cases s <;> decide)
  intro stopped
  rw [stopped] at kept
  exact Bool.false_ne_true kept

/-- The worker can first observe a stop only on the successful leave transition. -/
theorem exit_requires_leave (s : Stage) (e : Event) (h : s ≠ .stopped) :
    step s e = .stopped ↔ s = .stopping ∧ e = .left := by
  revert h
  cases s <;> cases e <;> decide

/-- Once the leave succeeds the gate stays shut. -/
theorem stopped_stays (events : List Event) :
    events.foldl step .stopped = .stopped := by
  induction events with
  | nil => rfl
  | cons e es ih => cases e <;> exact ih

/-- After a failed leave, no sequence of late cancellation events can block a retry. -/
theorem failed_retries (events : List Event) :
    mayApply (events.foldl step (step .stopping .failed)) = true := by
  suffices ∀ s, s = .closed ∨ s = .applied → mayApply (events.foldl step s) = true from
    this .closed (.inl rfl)
  induction events with
  | nil => rintro _ (rfl | rfl) <;> decide
  | cons e es ih =>
    rintro _ (rfl | rfl) <;> apply ih <;> cases e <;> decide

end Musubi.FirstSync
