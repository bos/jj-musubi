/-
Snapshot budgets: what pending commits add. Instead of subtracting everything reachable from the
hub's accepted state and from intentional history, charge what each pending commit introduces.

A pending commit is one the pending operations require that is neither known to the hub (in jj's
index at the accepted basis) nor intentional (an ancestor of an intentional root). What it
introduces is the file versions of its tree that are in neither jj's merge of its parents'
trees nor any parent's tree (what `jj diff` shows for it), nor any of its priors' trees: the
predecessors the pending operations recorded for it, and the versions of its change visible at
the accepted basis. A version is then charged unless an intentional commit the pending
operations wrote or selected, and the hub doesn't have (`ref`), has it at the same path.

Nothing here walks history: the native side reads the pending commits, their parents and
priors, and looks up only the paths their diffs touch in the `ref` trees. `Publication.lean`
derives the pending commits, priors and `ref` from jj's operation facts.

`coverage` is the safety result: every version of every commit the pending operations retain is
charged, or is in a free (known or intentional) commit's tree, or was created by jj's merge of a
pending commit's parents. `old` is the definition this replaced, which subtracted every version
free history had: its charge is contained in the new one's, apart from merge-created content
(`old_subset`), and the new one charges beyond it only versions that free history had at some
other place (`extra_free`).
-/

namespace Musubi.Publication

structure File where
  path : Nat
  object : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

structure Limits where
  files : Nat
  bytes : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

def fileCount (fs : List File) : Nat := (fs.map File.path).eraseDups.length

/-- Zero disables the corresponding limit. -/
def fits (limits : Limits) (files bytes : Nat) : Bool :=
  (limits.files == 0 || files ≤ limits.files) && (limits.bytes == 0 || bytes ≤ limits.bytes)

end Musubi.Publication

namespace Musubi.PublicationDelta

open Publication (File)

structure Graph where
  tree : Nat → List File
  /-- jj's merge of the commit's parents' trees: what `jj diff -r` compares against. -/
  base : Nat → List File
  parents : Nat → List Nat
  /-- Recorded predecessors, and the newest version of the same change the hub has. -/
  prior : Nat → List Nat

/-- Versions a commit's tree has that its parents' trees, and their merge, don't. -/
def added (g : Graph) (c : Nat) : List File :=
  (g.tree c).filter fun f =>
    !(g.base c).contains f && (g.parents c).all fun q => !(g.tree q).contains f

/-- Of those, the ones no earlier version of the same change had. -/
def introduced (g : Graph) (c : Nat) : List File :=
  (added g c).filter fun f => (g.prior c).all fun s => !(g.tree s).contains f

/-- What the pending commits add, net of intentional commits written or selected meanwhile. -/
def delta (g : Graph) (pend ref : List Nat) : List File :=
  ((pend.flatMap (introduced g)).eraseDups).filter fun f =>
    ref.all fun r => !(g.tree r).contains f

/-- Clean-merge results: in the merged base but in no parent's tree. Not charged. -/
def mergeCreated (g : Graph) (c : Nat) : List File :=
  (g.base c).filter fun f => (g.parents c).all fun q => !(g.tree q).contains f

/-- The definition this replaced, over the retained commits `U` and the free commits `F`
(everything known to the hub, and intentional history). It needs all of `F`'s trees. -/
def old (g : Graph) (U F : List Nat) : List File :=
  ((U.flatMap g.tree).eraseDups).filter fun f => F.all fun k => !(g.tree k).contains f

theorem mem_delta {g : Graph} {pend ref : List Nat} {f : File} :
    f ∈ delta g pend ref ↔
      (∃ c ∈ pend, f ∈ introduced g c) ∧ ∀ r ∈ ref, f ∉ g.tree r := by
  simp [delta, List.mem_filter, List.mem_eraseDups, List.mem_flatMap, List.all_eq_true]

/-- To exempt intentional content, look up each distinct raw tree only once, at the
candidate paths. Several commits may share a tree, including one side of a conflict. -/
theorem delta_by_side {g : Graph} {pend ref : List Nat} (sides : Nat → List Nat)
    (leaves : Nat → List File) (f : File)
    (h : ∀ r ∈ ref, f ∈ g.tree r ↔ ∃ t ∈ sides r, f ∈ leaves t) :
    f ∈ delta g pend ref ↔ (∃ c ∈ pend, f ∈ introduced g c) ∧
      ∀ t ∈ (ref.flatMap sides).eraseDups, f ∉ leaves t := by
  rw [mem_delta]
  apply and_congr Iff.rfl
  constructor
  · intro absent t ht hf
    obtain ⟨r, hr, ht⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp ht)
    exact absent r hr ((h r hr).mpr ⟨t, ht, hf⟩)
  · intro absent r hr hf
    obtain ⟨t, ht, hf⟩ := (h r hr).mp hf
    exact absent t (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨r, hr, ht⟩)) hf

theorem mem_introduced {g : Graph} {c : Nat} {f : File} :
    f ∈ introduced g c ↔
      f ∈ g.tree c ∧ f ∉ g.base c ∧ (∀ q ∈ g.parents c, f ∉ g.tree q) ∧
        ∀ s ∈ g.prior c, f ∉ g.tree s := by
  simp [introduced, added, List.mem_filter, List.all_eq_true]
  intro _
  exact ⟨fun ⟨a, b, c⟩ => ⟨b, c, a⟩, fun ⟨b, c, a⟩ => ⟨a, b, c⟩⟩

/-- Every charged version is in some pending commit's tree: removing a file and pruning every
pending operation that retains a commit with it clears its charge. -/
theorem delta_mem_tree {g : Graph} {pend ref : List Nat} {f : File}
    (h : f ∈ delta g pend ref) : ∃ c ∈ pend, f ∈ g.tree c := by
  obtain ⟨⟨c, hc, hf⟩, _⟩ := mem_delta.mp h
  exact ⟨c, hc, (mem_introduced.mp hf).1⟩

/-- If no pending commit adds anything relative to its parents, nothing is charged. -/
theorem delta_nil_of_quiet {g : Graph} {pend ref : List Nat}
    (h : ∀ c ∈ pend, added g c = []) : delta g pend ref = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro f hf
  obtain ⟨⟨c, hc, hi⟩, _⟩ := mem_delta.mp hf
  have : f ∈ added g c := (List.mem_filter.mp hi).1
  simp [h c hc] at this

private theorem absent_congr {g g' : Graph} {commits : List Nat}
    (h : ∀ c ∈ commits, g.tree c = g'.tree c) (f : File) :
    (commits.all fun c => !(g.tree c).contains f) =
      (commits.all fun c => !(g'.tree c).contains f) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall_congr' fun c => forall_congr' fun hc => by rw [h c hc]

/-- The charge reads only the pending commits, their parents, merged bases and priors, and the
`ref` trees: nothing else in history, known or not, can change it. -/
theorem delta_congr {g g' : Graph} {pend ref : List Nat}
    (hc : ∀ c ∈ pend, g.tree c = g'.tree c ∧ g.base c = g'.base c ∧
      g.parents c = g'.parents c ∧ g.prior c = g'.prior c ∧
      (∀ q ∈ g.parents c, g.tree q = g'.tree q) ∧ (∀ s ∈ g.prior c, g.tree s = g'.tree s))
    (hr : ∀ r ∈ ref, g.tree r = g'.tree r) :
    delta g pend ref = delta g' pend ref := by
  have hi : ∀ c ∈ pend, introduced g c = introduced g' c := by
    intro c hmem
    obtain ⟨ht, hb, hp, hs, hq, hss⟩ := hc c hmem
    simp only [introduced, added, ht, hb, ← hp, ← hs, absent_congr hq, absent_congr hss]
  unfold delta
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left hi]
  exact List.filter_congr fun f _ => absent_congr hr f

/-- Fewer pending commits, or more intentional ones, never charge more. -/
theorem delta_mono {g : Graph} {pend pend' ref ref' : List Nat}
    (hp : ∀ c ∈ pend', c ∈ pend) (hr : ∀ r ∈ ref, r ∈ ref') {f : File}
    (h : f ∈ delta g pend' ref') : f ∈ delta g pend ref := by
  obtain ⟨⟨c, hc, hi⟩, hn⟩ := mem_delta.mp h
  exact mem_delta.mpr ⟨⟨c, hp c hc, hi⟩, fun r hrm => hn r (hr r hrm)⟩

/-- The retained commits' structure the native side guarantees: parents and priors were
written before the commit, and are either free or retained too; pending commits are exactly the
retained ones that aren't free; `ref` commits are free. -/
structure Closed (g : Graph) (U F pend ref : List Nat) : Prop where
  pend_of : ∀ c ∈ U, c ∉ F → c ∈ pend
  parents : ∀ c ∈ U, c ∉ F → ∀ q ∈ g.parents c, q ∈ F ∨ (q < c ∧ q ∈ U)
  prior : ∀ c ∈ U, c ∉ F → ∀ s ∈ g.prior c, s ∈ F ∨ (s < c ∧ s ∈ U)
  ref_free : ∀ r ∈ ref, r ∈ F

/-- Safety: nothing retained escapes both the charge and free history, except versions jj's
merge of a pending commit's parents created. -/
theorem coverage {g : Graph} {U F pend ref : List Nat} (hc : Closed g U F pend ref)
    {f : File} : ∀ n c, c < n → c ∈ U → f ∈ g.tree c →
      f ∈ delta g pend ref ∨ (∃ k ∈ F, f ∈ g.tree k) ∨ ∃ c ∈ U, f ∈ mergeCreated g c := by
  intro n
  induction n with
  | zero => intro c hlt; omega
  | succ n ih =>
    intro c hlt hU hf
    by_cases hF : c ∈ F
    · exact Or.inr (Or.inl ⟨c, hF, hf⟩)
    -- In some parent's tree: that parent accounts for it.
    by_cases hq : ∃ q ∈ g.parents c, f ∈ g.tree q
    · obtain ⟨q, hqm, hfq⟩ := hq
      rcases hc.parents c hU hF q hqm with hqF | ⟨hlt', hqU⟩
      · exact Or.inr (Or.inl ⟨q, hqF, hfq⟩)
      · exact ih q (by omega) hqU hfq
    have hq' : ∀ q ∈ g.parents c, f ∉ g.tree q := fun q hm hfq => hq ⟨q, hm, hfq⟩
    -- Only in the merged base: jj's merge made it.
    by_cases hb : f ∈ g.base c
    · refine Or.inr (Or.inr ⟨c, hU, ?_⟩)
      simp only [mergeCreated, List.mem_filter, List.all_eq_true]
      exact ⟨hb, fun q hm => by simpa using hq' q hm⟩
    -- In an earlier version of the change: that version accounts for it.
    by_cases hs : ∃ s ∈ g.prior c, f ∈ g.tree s
    · obtain ⟨s, hsm, hfs⟩ := hs
      rcases hc.prior c hU hF s hsm with hsF | ⟨hlt', hsU⟩
      · exact Or.inr (Or.inl ⟨s, hsF, hfs⟩)
      · exact ih s (by omega) hsU hfs
    have hs' : ∀ s ∈ g.prior c, f ∉ g.tree s := fun s hm hfs => hs ⟨s, hm, hfs⟩
    have hi : f ∈ introduced g c := mem_introduced.mpr ⟨hf, hb, hq', hs'⟩
    -- Introduced here: charged, unless an intentional commit has it.
    by_cases hr : ∃ r ∈ ref, f ∈ g.tree r
    · obtain ⟨r, hrm, hfr⟩ := hr
      exact Or.inr (Or.inl ⟨r, hc.ref_free r hrm, hfr⟩)
    have hr' : ∀ r ∈ ref, f ∉ g.tree r := fun r hm hfr => hr ⟨r, hm, hfr⟩
    exact Or.inl (mem_delta.mpr ⟨⟨c, hc.pend_of c hU hF, hi⟩, hr'⟩)

/-- Everything the current definition charges, the new one charges too, apart from what jj's
merge of a pending commit's parents created. -/
theorem old_subset {g : Graph} {U F pend ref : List Nat} (hc : Closed g U F pend ref)
    {f : File} (h : f ∈ old g U F) :
    f ∈ delta g pend ref ∨ ∃ c ∈ U, f ∈ mergeCreated g c := by
  simp only [old, List.mem_filter, List.mem_eraseDups, List.mem_flatMap, List.all_eq_true]
    at h
  obtain ⟨⟨c, hU, hf⟩, hnot⟩ := h
  rcases coverage hc (c + 1) c (by omega) hU hf with h | ⟨k, hk, hfk⟩ | h
  · exact Or.inl h
  · have := hnot k hk
    simp [hfk] at this
  · exact Or.inr h

/-- The new definition charges beyond the current one only versions that free history already
had somewhere: a file restored by hand, or content that another change or path once had. -/
theorem extra_free {g : Graph} {U F pend ref : List Nat} (hpU : ∀ c ∈ pend, c ∈ U)
    {f : File} (h : f ∈ delta g pend ref) (hold : f ∉ old g U F) :
    ∃ k ∈ F, f ∈ g.tree k := by
  obtain ⟨c, hc, hf⟩ := delta_mem_tree h
  apply Classical.byContradiction
  intro hno
  apply hold
  simp only [old, List.mem_filter, List.mem_eraseDups, List.mem_flatMap, List.all_eq_true]
  refine ⟨⟨c, hpU c hc, hf⟩, fun k hk => ?_⟩
  have : f ∉ g.tree k := fun hfk => hno ⟨k, hk, hfk⟩
  simpa using this

/-! ## Bytes

An object costs no bytes when a free parent or prior had it at a path the pending commit removed
or changed: the before side of its diff. That covers a rename or move without reading any
tree beyond the diff. A copy of content that stays in place still costs its bytes.
-/

def freeObjects (g : Graph) (F pend : List Nat) : List Nat :=
  pend.flatMap fun c => ((g.parents c ++ g.prior c).filter (F.contains ·)).flatMap fun q =>
    ((g.tree q).filter fun f => !(g.tree c).contains f).map File.object

def bytes (size : Nat → Nat) (free : List Nat) (fs : List File) : Nat :=
  (((fs.map File.object).eraseDups.filter fun o => !free.contains o).map size).sum

/-- So a sync whose pending snapshots add nothing beyond their parents is never held. -/
theorem quiet_fits {g : Graph} {pend ref free : List Nat} (size : Nat → Nat)
    (limits : Publication.Limits) (h : ∀ c ∈ pend, added g c = []) :
    Publication.fits limits (Publication.fileCount (delta g pend ref))
      (bytes size free (delta g pend ref)) = true := by
  simp [delta_nil_of_quiet h, Publication.fits, Publication.fileCount, bytes]

/-- An object counted free is one free history has, so the hub has or receives it anyway. -/
theorem freeObjects_free {g : Graph} {F pend : List Nat} {o : Nat}
    (h : o ∈ freeObjects g F pend) : ∃ k ∈ F, ∃ f ∈ g.tree k, f.object = o := by
  simp only [freeObjects, List.mem_flatMap, List.mem_filter, List.mem_map] at h
  obtain ⟨_, _, q, ⟨_, hq⟩, f, ⟨hf, _⟩, rfl⟩ := h
  exact ⟨q, by simpa using hq, f, hf, rfl⟩

/-! ## Corner cases

Commit 0 is known to the hub, with path 1 holding object 1. Paths and objects share numbers.
-/

private def file (n : Nat) : File := ⟨n, n⟩

/-- Snapshot 1 adds path 2; snapshot 2, a later version of the same change, deletes it. Both
are retained, so path 2 is still charged until the snapshots are pruned. -/
private def addDelete : Graph where
  tree | 0 => [file 1] | 1 => [file 1, file 2] | 2 => [file 1] | _ => []
  base | 1 | 2 => [file 1] | _ => []
  parents | 1 | 2 => [0] | _ => []
  prior | 2 => [1] | _ => []

example : delta addDelete [1, 2] [] = [file 2] := by decide
example : delta addDelete [2] [] = [] := by decide

/-- A snapshot moves path 1 to path 3: one file, no bytes. -/
private def move : Graph where
  tree | 0 => [file 1] | 1 => [⟨3, 1⟩] | _ => []
  base | 1 => [file 1] | _ => []
  parents | 1 => [0] | _ => []
  prior | _ => []

example : delta move [1] [] = [⟨3, 1⟩] := by decide
example : bytes id (freeObjects move [0] [1]) (delta move [1] []) = 0 := by decide

/-- Snapshot 1 adds paths 2 and 4; `jj commit 2` writes commit 2, intentional, and leaves 4 in
the new working copy, commit 3. Path 4 alone is charged. -/
private def partialCommit : Graph where
  tree n := match n with
    | 0 => [file 1]
    | 1 | 3 => [file 1, file 2, file 4]
    | 2 => [file 1, file 2]
    | _ => []
  base | 1 | 2 => [file 1] | 3 => [file 1, file 2] | _ => []
  parents | 1 | 2 => [0] | 3 => [2] | _ => []
  prior | 2 => [1] | _ => []

example : delta partialCommit [1, 3] [2] = [file 4] := by decide

/-- `jj edit` of known commit 0, whose known child is 5, then a snapshot adding path 7: the
snapshot rewrites 0 as 1 and rebases 5 as 2. Their own changes are in their priors; only path 7
is charged. -/
private def editInStack : Graph where
  tree n := match n with
    | 0 => [file 1]
    | 5 => [file 1, file 6]
    | 1 => [file 1, file 7]
    | 2 => [file 1, file 6, file 7]
    | _ => []
  base | 5 => [file 1] | 2 => [file 1, file 7] | _ => []
  parents | 5 => [0] | 2 => [1] | _ => []
  prior | 1 => [0] | 2 => [5] | _ => []

example : delta editInStack [1, 2] [] = [file 7] := by decide

/-- A snapshot restores by hand path 8, which known commit 9 once had: charged, though the
current definition doesn't charge it (`extra_free`). -/
private def restored : Graph where
  tree | 0 => [file 1] | 9 => [file 8] | 1 => [file 1, file 8] | _ => []
  base | 1 => [file 1] | _ => []
  parents | 1 => [0] | _ => []
  prior | _ => []

example : delta restored [1] [] = [file 8] := by decide
example : old restored [0, 1] [0, 9] = [] := by decide

end Musubi.PublicationDelta
