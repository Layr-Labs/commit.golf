import CommitGolfCandidate.Graft.CommitGlue

/-! Opener-side reference for the graft trapdoor (f2349aa1 layout).

`GSparse` is what the graft opener reads from the trapdoor: the leaf-digest row (trapdoor + 2^29 + 32 i), the
key (trapdoor + 0x50000008) and the heap nodes `n < 2^19` (trapdoor + 32 n). `grecord`/`greconstruct` are the
f2349aa1 `record`/`reconstruct` with the salt taken from the rival counter scheme (one forward permutation of
`[4096 + 256 (i - r)][key][0]`, `r = (i & 4095) % 11`) instead of the inverse-permutation recovery, and the mate
leaf taken from the row. `greconstruct_eq` turns `GraftInv` into `greconstruct (gsparse td) = graftProof`. -/

namespace CommitGolfCandidate.Graft
open CommitGolf GradedParent GradedParent.C8 GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open CommitGolfCandidate.Permutation.NonceChain (Key Word1600)

set_option autoImplicit false

structure GSparse where
  row : Index → Digest
  key : Key
  high : Nat → Digest

def gsparse {w : Nat} (td : BitVec w) : GSparse where
  row i := td.extractLsb' (8 * rowOffset i.val) 256
  key := td.extractLsb' (8 * keyOffset) 192
  high n := td.extractLsb' (8 * (32 * n)) 256

def gnodes (t : GSparse) (c : Compression) (n : Nat) : Digest :=
  if n < 524288 then t.high n else gradedHeap c t.row n

noncomputable def gsalt (t : GSparse) (π : Equiv.Perm Word1600) (i : Index) : BitVec 128 :=
  Permutation.CounterSalt.salts π t.key i

noncomputable def grecord (t : GSparse) (c : Compression) (π : Equiv.Perm Word1600) (i : Index) :
    List (Nat × Digest) :=
  (128, (gsalt t π i).setWidth 256) ::
    (List.range 15).map fun h => (levelWidth h,
      if h = 0 then t.row (mate i)
      else gnodes t c (((LENGTH+i.val) / 2^h) ^^^ 1))

noncomputable def greconstruct (t : GSparse) (c : Compression) (π : Equiv.Perm Word1600) (pos : Positions) :
    Proof :=
  if pos.card = 0 then [] else
    encodeFields ((pos.attach.sort (fun i j => i.val ≤ j.val)).flatMap (fun i => grecord t c π i.val) ++
      (capFrontierNodes (sortedGroups pos) 1 9).map (fun n => (capWidth n, gnodes t c n)))

section
variable {w : Nat} {o : Oracle} {m : Message} {k : Key} {td : BitVec w}

theorem g_row (h : GraftInv o m k td) : (gsparse td).row = graftDigests o m k := by
  funext i; exact h.row i

theorem g_key (h : GraftInv o m k td) : (gsparse td).key = k := h.key

theorem g_node (h : GraftInv o m k td) (n : Nat) (g : 0 < n) (nt : ¬ TagClass n) :
    gnodes (gsparse td) o.compression n = graftHeap o m k n := by
  unfold gnodes
  split
  · exact h.high n g (by assumption) nt
  · rw [g_row h]; rfl

theorem g_low (h : GraftInv o m k td) (n : Nat) (g : 0 < n) :
    GradedParent.C2.T.drop240 (gnodes (gsparse td) o.compression n) =
      GradedParent.C2.T.drop240 (graftHeap o m k n) := by
  unfold gnodes
  split
  · exact h.low n g (by assumption)
  · rw [g_row h]; rfl

theorem g_bits (h : GraftInv o m k td) (n : Nat) (g : 0 < n) (wd : Nat)
    (hw : (192 ≤ wd ∧ wd ≤ 240) ∨ ¬ TagClass n) :
    fieldBits wd (gnodes (gsparse td) o.compression n) = fieldBits wd (graftHeap o m k n) := by
  by_cases tc : TagClass n
  · have hpair := hw.resolve_right (not_not.mpr tc)
    exact fieldBits_low hpair.1 hpair.2 (g_low h n g)
  · rw [g_node h n g tc]

theorem g_record (h : GraftInv o m k td) (i : Index) :
    (grecord (gsparse td) o.compression o.permutation i).map fieldView =
      (positionFields120 (graftHeap o m k) i (graftSalts o k i)).map fieldView := by
  unfold grecord positionFields120 gsalt
  rw [g_key h]
  simp only [List.map_cons, List.map_map]
  apply congrArg (List.cons _)
  refine List.map_congr_left fun level hl => ?_
  have hl' := List.mem_range.mp hl
  simp only [Function.comp, fieldView]
  by_cases z : level = 0
  · subst z
    rw [ite_eq_left rfl, g_row h, pow_zero, Nat.div_one, leaf_mate_node i.val i.isLt]
    unfold graftHeap
    rw [(gradedHeap_leaf o.compression (graftDigests o m k) (mate i)).symm]
    rfl
  · rw [ite_eq_right z]
    apply congrArg (Prod.mk _)
    exact g_bits h _ (level_node_pos i.val i.isLt level (by omega) (by omega)).1 _
      (level_ok i level (by omega) hl')

theorem greconstruct_eq (h : GraftInv o m k td) (pos : Positions) :
    greconstruct (gsparse td) o.compression o.permutation pos = graftProof o m k pos := by
  unfold graftProof
  rw [c4Proof120_eq]
  unfold greconstruct
  split_ifs with hc
  · rfl
  · apply encode_congr
    rw [List.map_append, List.map_append, List.map_flatMap, List.map_flatMap, List.map_map, List.map_map]
    apply congrArg₂ List.append
    · refine congrArg (fun f => List.flatMap f _) ?_
      funext i
      exact g_record h i.val
    · refine List.map_congr_left fun n hn => ?_
      obtain ⟨a,b⟩ := frontier_range (sortedGroups pos) 9 1 le_rfl (by norm_num) n hn
      simp only [Function.comp, fieldView]
      apply congrArg (Prod.mk _)
      exact g_bits h n a _ (Or.inl (by unfold capWidth; split_ifs <;> omega))

end

end CommitGolfCandidate.Graft
