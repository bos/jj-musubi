/-
Authorization of a sync stream. Project a history onto one invitation, one credential and
one connection slot. The contenders for an invitation are unbounded. A fresh number names
each signing attempt and the certificate it would issue. Consider each credential under
the invitation that issued it. Other edits of the authorization file can also wake a session.

The file lock orders checks and replacements. Signing, delivery of replies, publication to
the listener and scheduling a woken session need not happen in that order across requests.
See docs/internals/conformance.md for the native boundaries.
-/
namespace Musubi.Authorization

/-! ## One invitation -/

structure Ticket where
  valid : Bool := true
  signed : List Nat := []
  -- Ghost log, newest first. Revoking a certificate never refunds its invitation.
  issued : List Nat := []

inductive Request where
  | sign (id : Nat)   -- attempt the initial check with a valid CSR
  | commit (id : Nat)
  | abort (id : Nat)  -- failure before replacement
  | withdraw
  deriving DecidableEq

/-- The second check sees the file at replacement, even for an old signature. -/
def enroll (single : Bool) (s : Ticket) : Request → Ticket
  | .sign i => if s.valid then { s with signed := i :: s.signed } else s
  | .abort i => { s with signed := s.signed.erase i }
  | .withdraw => { s with valid := false }
  | .commit i =>
    let next := { s with signed := s.signed.erase i }
    if s.valid && s.signed.contains i then
      { next with valid := !single, issued := i :: s.issued }
    else next

/-- An arbitrarily long tail of old requests cannot use a withdrawn or spent invitation. -/
theorem spent (single : Bool) (s : Ticket) (es : List Request) (h : s.valid = false) :
    (es.foldl (enroll single) s).issued = s.issued := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, ih _ (by cases e <;> simp [enroll, h])]
    cases e <;> simp [enroll, h]

theorem single_use (es : List Request) :
    (es.foldl (enroll true) ({} : Ticket)).issued.length ≤ 1 := by
  suffices ∀ s : Ticket, s.issued = [] →
      (es.foldl (enroll true) s).issued.length ≤ 1 from this {} rfl
  induction es with
  | nil => intro s h; simp [h]
  | cons e es ih =>
    intro s h
    rw [List.foldl_cons]
    cases e with
    | commit i =>
      by_cases ok : s.valid = true ∧ i ∈ s.signed
      · rw [spent _ _ _ (by simp [enroll, ok])]
        simp [enroll, ok, h]
      · apply ih; simp [enroll, ok, h]
    | sign i => apply ih; cases hv : s.valid <;> simp [enroll, hv, h]
    | _ => apply ih; exact h

/-- If no commit of i occurs, even a successful signature cannot put i on the list. -/
theorem needs_commit (single : Bool) (s : Ticket) (es : List Request) (i : Nat)
    (fresh : i ∉ s.issued) (absent : Request.commit i ∉ es) :
    i ∉ (es.foldl (enroll single) s).issued := by
  induction es generalizing s with
  | nil => exact fresh
  | cons e es ih =>
    simp only [List.mem_cons, not_or] at absent
    apply ih _ _ absent.2
    cases e with
    | commit j =>
      have ne : i ≠ j := fun eq => absent.1 (by rw [eq])
      simp only [enroll]; split <;> simp [fresh, ne]
    | sign j => cases hv : s.valid <;> simp [enroll, hv, fresh]
    | _ => exact fresh

/-- Even for reusable invitations, every issuance has an earlier check and signature.
A stale commit before a signature cannot make up for a missing later commit. -/
theorem provenance (single : Bool) (s : Ticket) (es : List Request) (i : Nat)
    (fresh : i ∉ s.issued) (unsigned : i ∉ s.signed)
    (got : i ∈ (es.foldl (enroll single) s).issued) :
    ∃ before after, es = before ++ .sign i :: after ∧ .commit i ∈ after := by
  induction es generalizing s with
  | nil => exact False.elim (fresh got)
  | cons e es ih =>
    rw [List.foldl_cons] at got
    by_cases sig : e = .sign i
    · subst e
      have still : i ∉ (enroll single s (.sign i)).issued := by
        cases h : s.valid <;> simp [enroll, h, fresh]
      exact ⟨[], es, rfl, Classical.byContradiction fun no =>
        needs_commit single _ es i still no got⟩
    have clean : i ∉ (enroll single s e).issued ∧ i ∉ (enroll single s e).signed := by
      have erased : ∀ j, i ∉ s.signed.erase j := fun _ h => unsigned (List.mem_of_mem_erase h)
      cases e with
      | sign j =>
        have ne : i ≠ j := fun eq => sig (by rw [eq])
        cases h : s.valid <;> simp [enroll, h, fresh, unsigned, ne]
      | commit j =>
        simp only [enroll]
        split
        · rename_i ok
          have ne : i ≠ j := by
            simp at ok
            exact fun eq => unsigned (eq.symm ▸ ok.2)
          simp [ne, fresh, erased]
        · exact ⟨fresh, erased j⟩
      | abort j => exact ⟨fresh, erased j⟩
      | withdraw => exact ⟨fresh, unsigned⟩
    obtain ⟨before, after, eq, done⟩ := ih _ clean.1 clean.2 got
    exact ⟨e :: before, after, by simp [eq], done⟩

/-! ## Admission and revocation, for one credential -/

inductive Route where
  | tls | ssh
  deriving DecidableEq

inductive Phase where
  | idle | live | pending
  deriving DecidableEq

structure Access where
  listed : Bool := false
  cached : Bool := false
  phase : Phase := .idle
  deriving DecidableEq

inductive Event where
  | grant | remove   -- committed file edits
  | publish          -- locked reload of current state
  | notify           -- a change elsewhere in the same file
  | admit            -- final check for a new authenticated stream
  | service          -- give a watch receiver a turn
  | close            -- stream ended, including completed cancellation
  deriving DecidableEq

def visible : Route → Access → Bool
  | .tls, s => s.cached
  | .ssh, s => s.listed

def wake : Phase → Phase
  | .idle => .idle
  | _ => .pending

/-- Admission linearizes at the final read. The receiver already exists at that point.
A notification coalesces with any earlier one. Service reads the latest cache. -/
def step (r : Route) (s : Access) : Event → Access
  | .grant => { s with listed := true }
  | .remove => { s with listed := false }
  | .admit =>
    if s.phase == .idle && visible r s then { s with phase := .live } else s
  | .close => { s with phase := .idle }
  | .publish =>
    if r == .tls && s.listed != s.cached then
      { s with cached := s.listed, phase := wake s.phase }
    else s
  | .notify => if r == .tls then { s with phase := wake s.phase } else s
  | .service =>
    if r == .tls && s.phase == .pending then
      { s with phase := if s.cached then .live else .idle }
    else s

/-- Check a finite local preservation obligation, then lift it over arbitrary histories. -/
private theorem preserve (r : Route) (P : Access → Prop) (allowed : Event → Prop)
    (keep : ∀ s e, P s → allowed e → P (step r s e)) (s : Access) (es : List Event)
    (start : P s) (ok : ∀ e ∈ es, allowed e) : P (es.foldl (step r) s) := by
  induction es generalizing s with
  | nil => exact start
  | cons e es ih =>
    exact ih _ (keep s e start (ok e (by simp))) (fun a h => ok a (by simp [h]))

/-- Both transports need a grant in the history, even for streams still open after removal. -/
theorem needs_grant (r : Route) (es : List Event) (h : .grant ∉ es) :
    (es.foldl (step r) {}).phase = .idle := by
  have inv := preserve r (fun s => s.listed = false ∧ s.cached = false ∧ s.phase = .idle)
    (· ≠ .grant) (by
      rintro ⟨l,c,p⟩ e ⟨hl,hc,hp⟩
      cases r <;> cases e <;> simp_all [step, visible, wake]) {} es (by decide)
    (fun e he eq => h (eq ▸ he))
  exact inv.2.2

/-- No missed wake. An active stream absent from the cache has work queued. -/
def Watched (s : Access) : Prop := s.phase = .live → s.cached = true

theorem watched (es : List Event) : Watched (es.foldl (step .tls) {}) := by
  apply preserve .tls Watched (fun _ => True) _ _ _ (by simp [Watched]) (by simp)
  rintro ⟨l,c,p⟩ e
  cases l <;> cases c <;> cases p <;> cases e <;> simp [Watched, step, wake, visible]

def Cut (r : Route) (s : Access) : Prop := s.listed = false ∧ visible r s = false

/-- After the authority has observed removal, no fresh admission until another grant.
For ssh the authority is sshd at key authentication, for TLS the listener's cache. -/
theorem no_readmission (r : Route) (s : Access) (es : List Event)
    (cut : Cut r s) (h : .grant ∉ es) :
    let t := es.foldl (step r) s
    step r t .admit = t := by
  have inv := preserve r (Cut r) (· ≠ .grant) (by
    rintro ⟨l,c,p⟩ e
    cases r <;> cases p <;> cases e <;> simp_all [Cut, step, visible]) s es cut
    (fun e he eq => h (eq ▸ he))
  simp [step, inv.2]

private theorem still_listed (r : Route) (s : Access) (es : List Event)
    (h : s.listed = true) (other : .remove ∉ es) :
    (es.foldl (step r) s).listed = true := by
  apply preserve r (fun t => t.listed = true) (· ≠ .remove) _ s es h
    (fun e he eq => other (eq ▸ he))
  intro t e ht
  cases e <;> simp [step, ht] <;> split <;> simp [ht]

/-- An unrelated removal can wake the session. Even arbitrarily many such edits, reloads
and service turns cannot disconnect it unless it is itself removed or closed. -/
theorem unaffected (es : List Event) (s : Access)
    (initial : s.listed = true ∧ s.cached = true ∧ s.phase ≠ .idle)
    (other : ∀ e ∈ es, e ≠ .remove ∧ e ≠ .close) :
    (es.foldl (step .tls) s).phase ≠ .idle := by
  have inv := preserve .tls (fun t => t.listed = true ∧ t.cached = true ∧ t.phase ≠ .idle)
    _ (by
      rintro ⟨l,c,p⟩ e ⟨hl,hc,hp⟩
      cases p <;> cases e <;> simp_all [step, wake, visible]) s es initial other
  exact inv.2.2

/-! ## TLS. Derive grants from commits, alongside arbitrary session events. -/

inductive Input where
  | request (r : Request)
  | remove (id : Nat)
  | publish | notify | admit | service | close

def requests : Input → Option Request
  | .request r => some r
  | _ => none

/-- A grant is the append to the issuance log for this fingerprint. Publishing a new
cache is a separate observation, even when the writer itself hosts the listener. -/
def project (id : Nat) (before after : Ticket) : Input → Option Event
  | .request (.commit i) =>
    if i == id && after.issued != before.issued then some .grant else none
  | .request _ => none
  | .remove i => if i == id then some .remove else none
  | .publish => some .publish
  | .notify => some .notify
  | .admit => some .admit
  | .service => some .service
  | .close => some .close

def events (single : Bool) (id : Nat) (s : Ticket) : List Input → List Event
  | [] => []
  | a :: tail =>
    let t := (requests a).elim s (enroll single s)
    (project id s t a).toList ++ events single id t tail

private theorem grant_issued (single : Bool) (id : Nat) (s : Ticket) (xs : List Input)
    (h : id ∈ s.issued ∨ .grant ∈ events single id s xs) :
    id ∈ ((xs.filterMap requests).foldl (enroll single) s).issued := by
  induction xs generalizing s with
  | nil => simpa [events] using h
  | cons a xs ih =>
    cases a with
    | request r =>
      simp only [List.filterMap_cons, requests, List.foldl_cons]
      apply ih
      simp only [events, requests, Option.elim_some, List.mem_append] at h
      cases r with
      | commit i =>
        by_cases ok : s.valid = true ∧ i ∈ s.signed
        · simp [project, enroll, ok] at h ⊢
          grind
        · simpa [project, enroll, ok] using h
      | sign i =>
        cases hv : s.valid <;> simpa [project, enroll, hv] using h
      | _ => simpa [project, enroll] using h
    | remove i =>
      apply ih
      by_cases eq : i = id <;> simpa [events, requests, project, eq] using h
    | _ => apply ih; simpa [events, requests, project] using h

/-- Revoke by fingerprint. Removing arbitrarily many other certificates, even under the
same invitation or display label, cannot remove this client from the roster. -/
theorem isolation (single : Bool) (id : Nat) (s : Ticket) (xs : List Input) (client : Access)
    (listed : client.listed = true) (other : .remove id ∉ xs) :
    ((events single id s xs).foldl (step .tls) client).listed = true := by
  apply still_listed _ _ _ listed
  induction xs generalizing s with
  | nil => simp [events]
  | cons a xs ih =>
    simp only [List.mem_cons, not_or] at other
    have tail := ih ((requests a).elim s (enroll single s)) other.2
    rw [events]
    simp only [List.mem_append, not_or]
    refine ⟨?_, tail⟩
    cases a with
    | remove i =>
      have ne : i ≠ id := fun eq => other.1 (by rw [eq])
      simp [project, ne]
    | request r =>
      cases r <;> simp [project] <;> split <;> simp
    | _ => simp [project]

/-- Even if the certificate has since been revoked, every open TLS session has an
earlier signature followed by a successful issuance for this very certificate. -/
theorem tls_origin (single : Bool) (id : Nat) (xs : List Input)
    (active : ((events single id {} xs).foldl (step .tls) {}).phase ≠ .idle) :
    let rs := xs.filterMap requests
    id ∈ (rs.foldl (enroll single) {}).issued ∧
      ∃ before after, rs = before ++ .sign id :: after ∧ .commit id ∈ after := by
  have grant : .grant ∈ events single id {} xs :=
    Classical.byContradiction fun h => active (needs_grant .tls _ h)
  have got := grant_issued single id {} xs (.inr grant)
  exact ⟨got, provenance single {} _ id (by simp) (by simp) got⟩

/-! ## Progress on a schedule. A turn can do nothing, including when nobody is waiting. -/

def history (a : Nat → Event) : Nat → List Event
  | 0 => []
  | n + 1 => history a n ++ [a n]

def atTime (a : Nat → Event) (n : Nat) := (history a n).foldl (step .tls) {}

theorem tick (a : Nat → Event) (n : Nat) :
    atTime a (n+1) = step .tls (atTime a n) (a n) := by
  simp [atTime, history]

private theorem stays (a : Nat → Event) (P : Access → Prop)
    (keep : ∀ s e, P s → e ≠ .grant → P (step .tls s e))
    (k : Nat) (start : P (atTime a k)) (absent : ∀ n ≥ k, a n ≠ .grant) :
    ∀ n ≥ k, P (atTime a n) := by
  intro n hn
  induction hn with
  | refl => exact start
  | @step i hi ih => rw [tick]; exact keep _ _ ih (absent i hi)

/-- The scheduler gives the listener and the receiver turns. Neither premise asks for
a particular value in the cache, a delivered notification or a disconnected session. -/
def Often (a : Nat → Event) (e : Event) := ∀ k, ∃ n ≥ k, a n = e

/-- One reload after removal and one later turn suffice, even if polling stops then. -/
theorem closed_after_service (a : Nat → Event) (k i j : Nat) (removed : a k = .remove)
    (absent : ∀ n > k, a n ≠ .grant) (hi : i ≥ k+1) (refresh : a i = .publish)
    (hj : j ≥ i+1) (service : a j = .service) :
    ∀ n ≥ j+1, (atTime a n).phase = .idle := by
  have gone := stays a (fun s => s.listed = false) (by
    intro s e h
    cases e <;> simp [step, h] <;> split <;> simp [h]) (k+1)
    (by rw [tick, removed]; rfl) absent
  have cut := stays a (Cut .tls) (by
    rintro ⟨l,c,p⟩ e
    cases p <;> cases e <;> simp [Cut, visible, step] <;> grind) (i+1) (by
      rw [tick, refresh]
      have h := gone i hi
      cases hc : (atTime a i).cached <;> simp [Cut, visible, step, h, hc])
    (fun n hn => absent n (by omega))
  have queued : Watched (atTime a j) := watched (history a j)
  have closed : (atTime a (j+1)).phase = .idle := by
    have hc : (atTime a j).cached = false := (cut j hj).2
    rw [tick, service]
    unfold Watched at queued
    cases hp : (atTime a j).phase <;> simp_all [step]
  intro n hn
  induction hn with
  | refl => exact closed
  | @step m hm ih =>
    have hc : (atTime a m).cached = false :=
      (cut m (Nat.le_trans hj (Nat.le_trans (Nat.le_succ _) hm))).2
    rw [tick]
    cases a m <;> simp [step, ih, hc, visible, wake] <;> split <;> simp [ih]

theorem eventually_closed (a : Nat → Event) (k : Nat) (removed : a k = .remove)
    (absent : ∀ n > k, a n ≠ .grant) (reload : Often a .publish) (turn : Often a .service) :
    ∃ bound, ∀ n ≥ bound, (atTime a n).phase = .idle := by
  obtain ⟨i, hi, refresh⟩ := reload (k+1)
  obtain ⟨j, hj, service⟩ := turn (i+1)
  exact ⟨j+1, closed_after_service a k i j removed absent hi refresh hj service⟩

-- A fair schedule with an open session at removal, no voluntary close and no later grant.
-- Both fairness premises remain satisfiable after the watch has gone idle.
private def schedule : Nat → Event
  | 0 => .grant
  | 1 => .publish
  | 2 => .admit
  | 3 => .remove
  | n + 4 => if n % 2 == 0 then .publish else .service

example : (atTime schedule 3).phase = .live ∧ schedule 3 = .remove ∧
    (∀ n > 3, schedule n ≠ .grant ∧ schedule n ≠ .close) ∧
    Often schedule .publish ∧ Often schedule .service := by
  refine ⟨by decide, rfl, ?_, ?_, ?_⟩
  · intro n h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp [schedule]; split <;> decide
  · intro k
    exact ⟨2*k + 4, by omega, by simp [schedule]⟩
  · intro k
    exact ⟨2*k + 1 + 4, by omega, by simp [schedule, Nat.add_mod]⟩

/-! ## SSH. One entry installed by musubi, independent of other keys on the account. -/

def command := "musubi hub connect"

def entry (key : String) := "restrict,command=\"" ++ command ++ "\" " ++ key

inductive Install where
  | check | append | remove | admit | close
  deriving DecidableEq

structure Keys where
  file : List String
  -- How many checks missed this key and could still append it?
  writers : Nat := 0
  access : Access := {}

/-- The remote shell tests and appends separately. Only a completed append grants access.
Removal here means an administrator deleting *all* matching entries. -/
def edit (line : String) (s : Keys) : Install → Keys
  | .check => if s.file.contains line then s else { s with writers := s.writers + 1 }
  | .append =>
    if s.writers == 0 then s else
      { file := s.file ++ [line], writers := s.writers - 1, access := step .ssh s.access .grant }
  | .remove =>
    { s with file := s.file.filter (· != line), access := step .ssh s.access .remove }
  | .admit => { s with access := step .ssh s.access .admit }
  | .close => { s with access := step .ssh s.access .close }

/-- Link the abstract permission to the concrete restricted entry after any sequence
of connections, overlapping installations and removals. OpenSSH interprets the options. -/
theorem ssh_listed (key : String) (es : List Install) (s : Keys)
    (h : s.access.listed = s.file.contains (entry key)) :
    let t := es.foldl (edit (entry key)) s
    t.access.listed = t.file.contains (entry key) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    apply ih
    cases e <;> simp [step, edit, h] <;> split <;> simp_all

/-- Once writers quiesce, deleting all matching entries sticks until the next installation
attempt. A new authentication after that removal cannot start a stream. -/
theorem ssh_removed (line : String) (s : Keys) (es : List Install) (quiet : s.writers = 0)
    (h : .check ∉ es) :
    let t := es.foldl (edit line) (edit line s .remove)
    edit line t .admit = t := by
  suffices ∀ t : Keys, t.writers = 0 → t.access.listed = false →
      let u := es.foldl (edit line) t
      edit line u .admit = u by
    exact this _ quiet rfl
  induction es with
  | nil => intro t _ no; simp [edit, step, visible, no]
  | cons e es ih =>
    intro t empty no
    simp only [List.mem_cons, not_or] at h
    apply ih h.2
    · cases e <;> simp_all [edit]
    · cases e <;> simp_all [edit, step, visible]

-- A late append can undo even a complete removal.
example : ([.check, .check, .append, .remove, .append].foldl
    (edit (entry "key")) { file := [] }).access.listed = true := by decide

-- These stronger claims would be false. Removal alone leaves an in-flight TLS handshake
-- a window before refresh, and even repeated scheduler turns cannot disconnect ssh.
example : ([.grant, .publish, .remove, .admit].foldl (step .tls) {}).phase = .live := by
  decide

theorem ssh_survives (es : List Event) (h : .close ∉ es) :
    (([Event.grant, .admit, .remove] ++ es).foldl (step .ssh) {}).phase = .live := by
  rw [List.foldl_append]
  apply preserve .ssh (fun s => s.phase = .live) (· ≠ .close) _ _ _ (by decide)
    (fun e he eq => h (eq ▸ he))
  intro s e hp
  cases e <;> simp [step, hp]

end Musubi.Authorization
