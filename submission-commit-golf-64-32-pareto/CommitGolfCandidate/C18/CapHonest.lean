import CommitGolfCandidate.C18.CapReplay

/-! # P93 — the honest cap path (for RecordedPaths / completeness)

If the recorded rows contain the three forward permutation rows of the honest windows
(`T_{c/6}`, `U_{c/30}`, root, as `GradedParent.P93.tNode/uNode/rootNode` compute them), then
`CapPath rs c (gradedHeap93 … (128 + c)) (rootNode …)` holds: this is the cap part of `Opening93`. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf GradedParent GradedParent.C2.T GradedParent.C2.T.Rows GradedParent.P93
set_option autoImplicit false
set_option maxRecDepth 8192

theorem canonical_zero : Canonical (0 : BitVec 256) := by unfold Canonical; decide

theorem capStep_of_row {rs : List PublicRow} {level j : Nat} {cs : List (BitVec 256)} {y : Block}
    (w : CapWF level cs) (m : PublicRow.permutation (capWindow level cs) y ∈ rs) :
    CapStep rs level j (cs.getD j 0) (capTop y) := ⟨cs, rfl, w, y, m, rfl⟩

theorem getD_of_some {l : List (BitVec 256)} {n : Nat} {v : BitVec 256} (h : l[n]? = some v) :
    l.getD n 0 = v := by
  simp [List.getD_eq_getElem?_getD, h]

theorem wf_one {cs : List (BitVec 256)} (canon : ∀ c ∈ cs, Canonical c) : CapWF 1 cs := by
  refine Or.inl ⟨rfl, fun j _ => ?_⟩
  cases h : cs[j]? with
  | none => rw [List.getD_eq_getElem?_getD, h]; exact canonical_zero
  | some c => rw [getD_of_some h]; exact canon c (List.mem_of_getElem? h)

theorem wf_upper {level : Nat} {cs : List (BitVec 256)} (lv : level = 2 ∨ level = 3)
    (len : cs.length ≤ 5) : CapWF level cs :=
  Or.inr ⟨lv, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl⟩

theorem heap17_canonical (compress : Compression) (leaves : DigestTape) (c : Nat) (hc : c < 128) :
    Canonical (gradedHeap93 compress leaves (128 + c)) := by
  have L : LENGTH = 16777216 := rfl
  rw [gradedHeap93, dif_pos (by rw [L]; omega), if_neg (by omega), if_pos (by rw [L]; omega),
    if_pos (by omega)]
  exact narrowStore_canonical _

theorem tChildren_at : ∀ c < 128, (tChildren (c / 6))[c % 6]? = some c := by decide
theorem uChildren_at : ∀ c < 128, (uChildren (c / 30))[c / 6 % 5]? = some (c / 6) := by decide

theorem tChildren_lt {t c : Nat} (h : c ∈ tChildren t) : c < 128 := by
  unfold tChildren at h
  simpa using (List.mem_filter.mp h).2

theorem uChildren_length (k : Nat) : (uChildren k).length ≤ 5 := by
  unfold uChildren
  exact (List.length_filter_le _ _).trans (by simp)

theorem honest_capPath (compress : Compression) (perm : Block → Block) (leaves : DigestTape)
    (rs : List PublicRow) (c : Nat) (hc : c < 128)
    (r1 : let cs := (tChildren (c / 6)).map fun c => gradedHeap93 compress leaves (128 + c)
      PublicRow.permutation (capWindow 1 cs) (perm (capWindow 1 cs)) ∈ rs)
    (r2 : let cs := (uChildren (c / 30)).map (tNode compress perm leaves)
      PublicRow.permutation (capWindow 2 cs) (perm (capWindow 2 cs)) ∈ rs)
    (r3 : let cs := (List.range 5).map (uNode compress perm leaves)
      PublicRow.permutation (capWindow 3 cs) (perm (capWindow 3 cs)) ∈ rs) :
    CapPath rs c (gradedHeap93 compress leaves (128 + c)) (rootNode compress perm leaves) := by
  refine ⟨tNode compress perm leaves (c / 6), uNode compress perm leaves (c / 30), ?_, ?_, ?_⟩
  · refine ⟨_, ?_, wf_one ?_, _, r1, rfl⟩
    · exact getD_of_some (by rw [List.getElem?_map, tChildren_at c hc]; rfl)
    · intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      exact heap17_canonical compress leaves d (tChildren_lt hd)
  · refine ⟨_, ?_, wf_upper (Or.inl rfl) (by rw [List.length_map]; exact uChildren_length _),
      _, r2, rfl⟩
    exact getD_of_some (by rw [List.getElem?_map, uChildren_at c hc]; rfl)
  · refine ⟨_, ?_, wf_upper (Or.inr rfl) (by simp), _, r3, rfl⟩
    exact getD_of_some (by rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl)

/-- The same, stated with SPEC's `heap93` (node `128 + c` and the root slot `1`). -/
theorem honest_capPath_heap93 (compress : Compression) (perm : Block → Block) (leaves : DigestTape)
    (rs : List PublicRow) (c : Nat) (hc : c < 128)
    (r1 : let cs := (tChildren (c / 6)).map fun c => gradedHeap93 compress leaves (128 + c)
      PublicRow.permutation (capWindow 1 cs) (perm (capWindow 1 cs)) ∈ rs)
    (r2 : let cs := (uChildren (c / 30)).map (tNode compress perm leaves)
      PublicRow.permutation (capWindow 2 cs) (perm (capWindow 2 cs)) ∈ rs)
    (r3 : let cs := (List.range 5).map (uNode compress perm leaves)
      PublicRow.permutation (capWindow 3 cs) (perm (capWindow 3 cs)) ∈ rs) :
    CapPath rs c (heap93 compress perm leaves (128 + c)) (heap93 compress perm leaves 1) := by
  rw [heap93_high compress perm leaves _ (by omega)]
  have e : heap93 compress perm leaves 1 = rootNode compress perm leaves := by simp [heap93]
  rw [e]
  exact honest_capPath compress perm leaves rs c hc r1 r2 r3

end GradedTwoPermutation.Sampling.C18
