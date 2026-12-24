/-
Publication budgets concern the file versions automatic snapshots add, beyond what explicit
history edits keep and what the hub already has. The native binding supplies each commit's
tree, its parents' merged tree, its parents and ancestors, the versions of its change visible at
the accepted basis, and jj's snapshot flag, creation/rewrite records and explicit revision
selections. Those are checked against actual jj commands. The binding recognizes automatic
reconciliation and musubi transactions separately from explicit jj change commands.

What a pending commit adds, and the safety of charging only that, are in `PublicationDelta.lean`;
`charged_coverage` connects them to the operations here.

Cleanup removes selected whole operations. A fresh checkpoint retains the current view and
the intentional commit versions of the removed operations. Contraction of operation parents
is supplied by Contract.lean; file contents and commit identities are never rewritten here.
-/
import Musubi.Contract
import Musubi.PublicationDelta

namespace Musubi.Publication

open PublicationDelta

structure Write where
  commit : Nat
  workspaceTip : Bool
  /-- The versions jj recorded this one was written from: none for a new commit. -/
  previous : List Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

def Write.rewritten (w : Write) : Bool := !w.previous.isEmpty

structure Operation where
  id : Nat
  parents : List Nat := []
  snapshot : Bool
  /-- Immutable source intent, recorded before any parent contraction. -/
  frozen : Option (List Nat) := none
  writes : List Write
  /-- Existing versions selected explicitly, including parents chosen for fresh WC tips. -/
  selections : List Nat
  /-- The commits its view refers to and the versions its writes record. -/
  required : List Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Newly created working-copy tips can contain the unselected remainder of a partial commit.
Rewriting a change explicitly, including a working-copy change, is intentional. -/
def intentional (op : Operation) : List Nat :=
  op.frozen.getD (if op.snapshot then [] else
    (op.writes.filter (fun w => !w.workspaceTip || w.rewritten)).map Write.commit ++ op.selections)

def protectedRoots (ops : List Operation) : List Nat := (ops.flatMap intentional).eraseDups

def references (ops : List Operation) : List Nat := (ops.flatMap Operation.required).eraseDups

/-- jj's commits, as the native side reads them. -/
structure Commits where
  ids : List Nat
  /-- Every version in every raw side of the commit's tree. -/
  tree : Nat → List File
  /-- Every version in jj's merge of the commit's parents' trees. -/
  base : Nat → List File
  parents : Nat → List Nat
  /-- The commit and its ancestors. -/
  ancestors : Nat → List Nat
  /-- The versions of the commit's change visible at the accepted basis. -/
  known : Nat → List Nat

def closure (cs : Commits) (roots : List Nat) : List Nat := (roots.flatMap cs.ancestors).eraseDups

/-- A commit's earlier versions: those visible at the basis, and those the operations recorded
it was written from. -/
def priors (cs : Commits) (ops : List Operation) (c : Nat) : List Nat :=
  cs.known c ++ ((ops.flatMap Operation.writes).filter (·.commit == c)).flatMap Write.previous

def graph (cs : Commits) (ops : List Operation) : Graph :=
  { tree := cs.tree, base := cs.base, parents := cs.parents, prior := priors cs ops }

/-- The hub has `closure cs known`, what jj's index at the accepted basis holds. Intentional
history is free too. -/
def freeCommits (cs : Commits) (known : List Nat) (ops : List Operation) : List Nat :=
  closure cs (known ++ protectedRoots ops)

def pending (cs : Commits) (known : List Nat) (ops : List Operation) : List Nat :=
  (closure cs (references ops)).filter fun c => !(freeCommits cs known ops).contains c

/-- Intentional versions the hub doesn't have yet: their trees are looked up, path by path. -/
def refs (cs : Commits) (known : List Nat) (ops : List Operation) : List Nat :=
  (protectedRoots ops).filter fun r => !(closure cs known).contains r

def charged (cs : Commits) (known : List Nat) (ops : List Operation) : List File :=
  delta (graph cs ops) (pending cs known ops) (refs cs known ops)

/-- A new path to content a free parent or prior had where this commit no longer does costs a
path but no bytes. File versions shared by several paths or snapshots occupy bytes once. -/
def charge (cs : Commits) (known : List Nat) (ops : List Operation) (size : Nat → Nat) :
    List File × Nat :=
  let files := charged cs known ops
  let free := freeObjects (graph cs ops) (freeCommits cs known ops) (pending cs known ops)
  (files, bytes size free files)

structure Plan where
  /-- Immutable operation identities, accepted basis and all applicable limits. -/
  identity : List Nat
  extra : List File
  bytes : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

def maySend (limits : Limits) (plan : Plan) (approval : Option Plan) : Bool :=
  fits limits (fileCount plan.extra) plan.bytes || approval == some plan

/-- A changed plan cannot use approval for its predecessor. -/
theorem changed_plan_held (limits : Limits) (old next : Plan)
    (hlarge : fits limits (fileCount next.extra) next.bytes = false) (hchanged : old ≠ next) :
    maySend limits next (some old) = false := by
  simp [maySend, hlarge, hchanged]

theorem mem_closure {cs : Commits} {roots : List Nat} {c : Nat} :
    c ∈ closure cs roots ↔ ∃ r ∈ roots, c ∈ cs.ancestors r := by
  simp [closure, List.mem_eraseDups, List.mem_flatMap]

/-- Executable premises of the coverage proof. Ancestor rows include the commit and are
closed under parents. Parents and recorded predecessors precede the commit in table order.
Each predecessor is required by its operation and each visible prior belongs to the basis. -/
def Native (cs : Commits) (known : List Nat) (ops : List Operation) : Prop :=
  (∀ r ∈ known ++ protectedRoots ops ++ references ops, r ∈ cs.ids) ∧
  (∀ r ∈ cs.ids, r ∈ cs.ancestors r ∧ ∀ c ∈ cs.ancestors r,
    c ∈ cs.ids ∧ (∀ p ∈ cs.parents c, p < c ∧ p ∈ cs.ancestors r) ∧
      ∀ s ∈ cs.known c, s ∈ closure cs known) ∧
  (∀ op ∈ ops, ∀ w ∈ op.writes, w.commit ∈ cs.ids ∧
    ∀ s ∈ w.previous, s < w.commit ∧ s ∈ op.required)

instance (cs : Commits) (known : List Nat) (ops : List Operation) :
    Decidable (Native cs known ops) := by
  unfold Native; infer_instance

private theorem Native.protected_self {cs : Commits} {known : List Nat} {ops : List Operation}
    (hn : Native cs known ops) (c : Nat) (h : c ∈ protectedRoots ops) : c ∈ cs.ancestors c :=
  (hn.2.1 c (hn.1 c (by simp [h]))).1

theorem protected_not_pending {cs : Commits} {known : List Nat} {ops : List Operation} {c : Nat}
    (hn : Native cs known ops) (h : c ∈ protectedRoots ops) : c ∉ pending cs known ops := by
  have : c ∈ freeCommits cs known ops :=
    mem_closure.mpr ⟨c, List.mem_append_right _ h, hn.protected_self c h⟩
  simp [pending, List.mem_filter, this]

theorem known_not_pending {cs : Commits} {known : List Nat} {ops : List Operation} {c : Nat}
    (h : c ∈ closure cs known) : c ∉ pending cs known ops := by
  obtain ⟨r, hr, hc⟩ := mem_closure.mp h
  have : c ∈ freeCommits cs known ops := mem_closure.mpr ⟨r, List.mem_append_left _ hr, hc⟩
  simp [pending, List.mem_filter, this]

/-- The operations' pending commits, priors and intentional versions meet `coverage`'s
requirements. -/
theorem closed (cs : Commits) (known : List Nat) (ops : List Operation)
    (hn : Native cs known ops) :
    Closed (graph cs ops) (closure cs (references ops)) (freeCommits cs known ops)
      (pending cs known ops) (refs cs known ops) where
  pend_of c hU hF := by simp [pending, List.mem_filter, hU, hF]
  parents c hU _ q hq := by
    obtain ⟨r, hr, hc⟩ := mem_closure.mp hU
    have row := hn.2.1 r (hn.1 r (List.mem_append_right _ hr))
    obtain ⟨hlt, hp⟩ := (row.2 c hc).2.1 q hq
    exact Or.inr ⟨hlt, mem_closure.mpr ⟨r, hr, hp⟩⟩
  prior c hU _ s hs := by
    simp only [graph, priors, List.mem_append, List.mem_flatMap, List.mem_filter,
      beq_iff_eq] at hs
    rcases hs with hk | ⟨w, ⟨hw, hwc⟩, hs⟩
    · obtain ⟨r, hr, hc⟩ := mem_closure.mp hU
      have row := hn.2.1 r (hn.1 r (List.mem_append_right _ hr))
      obtain ⟨k, hm, hsk⟩ := mem_closure.mp ((row.2 c hc).2.2 s hk)
      exact Or.inl (mem_closure.mpr ⟨k, List.mem_append_left _ hm, hsk⟩)
    · obtain ⟨op, hop, hw⟩ := hw
      obtain ⟨hlt, hreq⟩ := (hn.2.2 op hop w hw).2 s hs
      have hr : s ∈ references ops := by
        simp only [references, List.mem_eraseDups, List.mem_flatMap]
        exact ⟨op, hop, hreq⟩
      have row := hn.2.1 s (hn.1 s (List.mem_append_right _ hr))
      exact Or.inr ⟨hwc ▸ hlt, mem_closure.mpr ⟨s, hr, row.1⟩⟩
  ref_free r hr := by
    simp only [refs, List.mem_filter] at hr
    exact mem_closure.mpr ⟨r, List.mem_append_right _ hr.1, hn.protected_self r hr.1⟩

/-- Safety, for the operations' own definitions: every version a retained commit has is
charged, or the hub has or gets it with intentional history, or jj's merge of a pending
commit's parents made it. -/
theorem charged_coverage {cs : Commits} {known : List Nat} {ops : List Operation}
    (hn : Native cs known ops) {c : Nat} (hc : c ∈ closure cs (references ops)) {f : File}
    (hf : f ∈ cs.tree c) :
    f ∈ charged cs known ops ∨ (∃ k ∈ freeCommits cs known ops, f ∈ cs.tree k) ∨
      ∃ c' ∈ closure cs (references ops), f ∈ mergeCreated (graph cs ops) c' :=
  coverage (closed cs known ops hn) (c + 1) c (by omega) hc hf

/-- For a publication over budget, every retained file version outside free history and
merge results must appear in the user's approved list. The token binding the native approval
to that list is a separate implementation obligation. -/
theorem approved_coverage {cs : Commits} {known : List Nat} {ops : List Operation}
    (hn : Native cs known ops) {limits : Limits} {approved plan : Plan}
    (hfiles : plan.extra = charged cs known ops)
    (hlarge : fits limits (fileCount plan.extra) plan.bytes = false)
    (hsend : maySend limits plan (some approved) = true)
    {c : Nat} (hc : c ∈ closure cs (references ops)) {f : File} (hf : f ∈ cs.tree c) :
    f ∈ approved.extra ∨ (∃ k ∈ freeCommits cs known ops, f ∈ cs.tree k) ∨
      ∃ c' ∈ closure cs (references ops), f ∈ mergeCreated (graph cs ops) c' := by
  by_cases same : approved = plan
  · rw [same, hfiles]
    exact charged_coverage hn hc hf
  · rw [changed_plan_held limits approved plan hlarge same] at hsend
    contradiction

/-- Sealing changes hash-visible nonparent content. It precedes contraction and is not
identified with the source operation's immutable body or physical jj id. -/
def freezeIntent (op : Operation) : Operation := { op with frozen := some (intentional op) }

@[simp] theorem intentional_freezeIntent (op : Operation) :
    intentional (freezeIntent op) = intentional op := by
  simp [freezeIntent, intentional]

structure State where
  heads : List Nat
  /-- Current refs, including working-copy commits, without changing commit identities. -/
  view : List Nat
  operations : List Operation
  /-- Namespace, expected Git values and full foreign causal presence, not just live bits. -/
  context : List Nat := []
  /-- Native command facts must establish intent completely before history can be removed. -/
  intentKnown : Bool := true
  /-- Cleanup is genuine new local activity; it never forges another copy's activity. -/
  localWork : Nat := 0
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

def parents (s : State) (id : Nat) : List Nat :=
  ((s.operations.find? (fun op => op.id == id)).map Operation.parents).getD []

def dropped (selected : List Nat) (id : Nat) : Bool := selected.contains id

/-- Labels stay source labels. Physical identities hash the sealed body and contracted
parents; native preparation rejects coalescing physical identities. -/
def survivor (s : State) (selected : List Nat) (op : Operation) : Operation :=
  { freezeIntent op with parents := Contract.cpar (parents s) (dropped selected) op.id }

def checkpoint (id : Nat) (view roots frontier : List Nat) : Operation :=
  { id, parents := frontier, snapshot := false, frozen := some roots, writes := [],
    selections := [], required := (view ++ roots).eraseDups }

def cleanup (s : State) (selected : List Nat) (fresh : Nat) : State :=
  { heads := [fresh], view := s.view, context := s.context, intentKnown := s.intentKnown,
    localWork := s.localWork + 1,
    operations := (s.operations.filter (fun op => !selected.contains op.id)).map
      (survivor s selected) ++
      [checkpoint fresh s.view (protectedRoots s.operations)
        (Contract.dd (s.heads.flatMap (Contract.exp (parents s) (dropped selected))))] }

@[simp] theorem intentional_survivor (s : State) (selected : List Nat) (op : Operation) :
    intentional (survivor s selected op) = intentional op := by
  simp [survivor, freezeIntent, intentional]

theorem cleanup_keeps_current_view (s : State) (selected : List Nat) (fresh : Nat) :
    (cleanup s selected fresh).view = s.view := rfl

theorem cleanup_keeps_context (s : State) (selected : List Nat) (fresh : Nat) :
    (cleanup s selected fresh).context = s.context := rfl

/-- Contraction changes neither a surviving operation's required commits nor its intent. -/
theorem cleanup_keeps_unselected (s : State) (selected : List Nat) (fresh : Nat)
    (op : Operation) (hop : op ∈ s.operations) (h : selected.contains op.id = false) :
    ∃ kept ∈ (cleanup s selected fresh).operations,
      kept.required = op.required ∧ intentional kept = intentional op := by
  refine ⟨survivor s selected op, ?_, rfl, intentional_survivor s selected op⟩
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨op, List.mem_filter.mpr ⟨hop, by simp only [h, Bool.not_false]⟩, rfl⟩

/-- Every explicit commit version is an actual required reference after cleanup, even if
its source operation is removed. This is stronger than preserving an exemption label. -/
theorem cleanup_requires_intentional (s : State) (selected : List Nat) (fresh c : Nat)
    (h : c ∈ protectedRoots s.operations) :
    c ∈ references (cleanup s selected fresh).operations := by
  simp only [references, List.mem_eraseDups, List.mem_flatMap]
  refine ⟨checkpoint fresh s.view (protectedRoots s.operations)
    (Contract.dd (s.heads.flatMap (Contract.exp (parents s) (dropped selected)))), ?_, ?_⟩
  · simp [cleanup]
  · simp [checkpoint, h]

/-- Intent is fixed from the source, including when a removed parent would otherwise change
what an explicit survivor appears to have introduced. -/
theorem cleanup_keeps_intentional (s : State) (selected : List Nat) (fresh c : Nat) :
    c ∈ protectedRoots (cleanup s selected fresh).operations ↔
    c ∈ protectedRoots s.operations := by
  simp only [protectedRoots, List.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨op, hop, hc⟩
    simp only [cleanup, List.mem_append, List.mem_map, List.mem_filter,
      List.mem_singleton] at hop
    rcases hop with ⟨source, ⟨hs, _⟩, rfl⟩ | rfl
    · exact ⟨source, hs, by simpa using hc⟩
    · simpa [checkpoint, intentional, protectedRoots] using hc
  · intro hc
    refine ⟨checkpoint fresh s.view (protectedRoots s.operations)
      (Contract.dd (s.heads.flatMap (Contract.exp (parents s) (dropped selected)))), ?_, ?_⟩
    · simp [cleanup]
    · simpa [checkpoint, intentional, protectedRoots] using hc

/-- The operation graph uses the existing contraction algebra, with its ordered parents
and surviving-ancestry theorem. The immutable annotation step above is separate. -/
theorem survivor_parent_survives (s : State) (selected : List Nat)
    (hlt : ParLt (parents s)) (op : Operation) (q : Nat)
    (h : q ∈ (survivor s selected op).parents) :
    dropped selected q = false ∧ Anc (parents s) q op.id ∧ q ≠ op.id :=
  Contract.mem_cpar hlt h

theorem survivor_ancestry (s : State) (selected : List Nat)
    (hlt : ParLt (parents s)) (a x : Nat) (ha : dropped selected a = false) :
    Anc (Contract.cpar (parents s) (dropped selected)) a x ↔
      Anc (parents s) a x := Contract.anc_cpar_iff hlt ha

private def sameMembers [BEq α] (xs ys : List α) : Bool :=
  xs.all ys.contains && ys.all xs.contains

/-- Source labels identify physical images after renaming. A survivor must still occur
under the installed head with the contracted parents in order. Extra references can
come from sealing intent. -/
def imagesMatch (s actual : State) (selected : List Nat) (fresh : Nat) : Bool :=
  actual.heads == [fresh] && actual.operations.any (·.id == fresh) &&
  decide (actual.operations.map Operation.id).Nodup &&
  s.operations.all fun op => selected.contains op.id ||
    (isAncestor (parents actual) op.id fresh && actual.operations.any fun image =>
      image.id == op.id && image.parents == (survivor s selected op).parents &&
      sameMembers (intentional image) (intentional op) &&
      op.required.all image.required.contains)

/-- Read back the prepared view, context, protected history and charge. -/
def preparedMatches (cs : Commits) (known : List Nat)
    (source preview actual : State) : Bool :=
  let kept := protectedRoots actual.operations
  actual.view == source.view && actual.context == source.context &&
  kept.all (references actual.operations).contains &&
  sameMembers kept (protectedRoots source.operations) &&
  sameMembers (charged cs known actual.operations) (charged cs known preview.operations)

/-- The gate specifies the combined obligations of preparation, readback and installation.
The native tests also check the image relation on the reopened repository. -/
def applyCleanup (cs : Commits) (known expected : List Nat) (s : State)
    (selected : List Nat) (fresh : Nat) (actual : State) : Option State :=
  if expected == s.heads && s.intentKnown
      && preparedMatches cs known s (cleanup s selected fresh) actual
      && imagesMatch s actual selected fresh
    then some actual else none

/-- Every unselected source operation has a reachable image with its original intent,
required commits and the ordered parents prescribed by contraction. -/
def Survives (source installed : State) (selected : List Nat) (op : Operation) : Prop :=
  (∃ h ∈ installed.heads, Anc (parents installed) op.id h) ∧
  ∃ image ∈ installed.operations, image.id = op.id ∧
    image.parents = (survivor source selected op).parents ∧
    (∀ c, c ∈ intentional image ↔ c ∈ intentional op) ∧
    ∀ c ∈ op.required, c ∈ image.required

theorem installed_keeps_unselected {cs : Commits} {known expected : List Nat}
    {s actual installed : State} {selected : List Nat} {fresh : Nat}
    (h : applyCleanup cs known expected s selected fresh actual = some installed)
    (op : Operation) (mem : op ∈ s.operations) (keep : op.id ∉ selected) :
    Survives s installed selected op := by
  unfold applyCleanup at h
  split at h
  · rename_i checks
    cases h
    simp only [Bool.and_eq_true, imagesMatch, List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq, sameMembers] at checks
    obtain ⟨_, ⟨⟨heads, _⟩, _⟩, all⟩ := checks
    obtain ⟨anc, image, present, ⟨⟨label, ps⟩, fwd, back⟩, required⟩ :=
      (all op mem).resolve_left keep
    exact ⟨⟨fresh, by simp [heads], isAncestor_sound anc⟩, image, present, label, ps,
      fun c => ⟨fwd c, back c⟩, required⟩
  · contradiction

theorem stale_cleanup_refused (cs : Commits) (known : List Nat)
    (s actual : State) (expected selected : List Nat) (fresh : Nat)
    (h : expected ≠ s.heads) :
    applyCleanup cs known expected s selected fresh actual = none := by
  simp [applyCleanup, h]

theorem uncertain_cleanup_refused (cs : Commits) (known expected : List Nat)
    (s actual : State) (selected : List Nat) (fresh : Nat) (h : s.intentKnown = false) :
    applyCleanup cs known expected s selected fresh actual = none := by
  simp [applyCleanup, h]

private theorem installed_effect {cs : Commits} {known expected : List Nat}
    {s actual installed : State} {selected : List Nat} {fresh : Nat}
    (h : applyCleanup cs known expected s selected fresh actual = some installed) :
    (installed.view = s.view ∧ installed.context = s.context) ∧
      ∀ c ∈ protectedRoots s.operations, c ∈ references installed.operations := by
  unfold applyCleanup at h
  split at h
  · rename_i condition
    cases h
    simp only [preparedMatches, sameMembers, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true, List.contains_iff_mem] at condition
    obtain ⟨⟨_, ⟨⟨⟨unchanged, referenced⟩, _, retained⟩, _⟩⟩, _⟩ := condition
    exact ⟨unchanged, fun c hc => referenced c (retained c hc)⟩
  · contradiction

theorem installed_keeps_view_context (cs : Commits) (known expected : List Nat)
    (s actual installed : State) (selected : List Nat) (fresh : Nat)
    (h : applyCleanup cs known expected s selected fresh actual = some installed) :
    installed.view = s.view ∧ installed.context = s.context :=
  (installed_effect h).1

/-- The installed result, not just the planner, still references every intentional version. -/
theorem installed_keeps_intentional (cs : Commits) (known expected : List Nat)
    (s actual installed : State) (selected : List Nat) (fresh c : Nat)
    (happly : applyCleanup cs known expected s selected fresh actual = some installed)
    (hc : c ∈ protectedRoots s.operations) :
    c ∈ references installed.operations :=
  (installed_effect happly).2 c hc

/-- Once the checkpoint is at the head, jj saves each workspace's recorded operation
separately. Each bit says whether that save took effect. On interruption the bits end
early, leaving the remaining records untouched. -/
def finishRecords (checkpoint : String) :
    List (String × String) → List Bool → List (String × String)
  | (name, old) :: rest, saved :: more =>
    (name, if saved then checkpoint else old) :: finishRecords checkpoint rest more
  | records, _ => records

/-- Under the commit-identity check made with all workspaces locked, any pattern of
failures or interruption leaves every file tree based on the same commit. The operation
itself may still be stale. -/
theorem finish_keeps_bases {α : Type} (basis : String × String → α)
    (checkpoint : String) (records : List (String × String)) (saved : List Bool)
    (checked : ∀ r ∈ records, basis (r.1, checkpoint) = basis r) :
    (finishRecords checkpoint records saved).map basis = records.map basis := by
  induction records generalizing saved with
  | nil => simp [finishRecords]
  | cons r rest ih =>
    obtain ⟨name, old⟩ := r
    cases saved with
    | nil => rfl
    | cons b more =>
      have tail := ih more (fun r h => checked r (List.mem_cons_of_mem _ h))
      cases b <;> simp [finishRecords, tail, checked (name, old) (by simp)]

end Musubi.Publication
