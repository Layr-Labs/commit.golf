import CommitGolfCandidate.GradedReference.C9OBytes
import CommitGolfCandidate.F64BReadSet

namespace GradedParent.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation GradedTwoPermutation.RV64 GradedTwoPermutation.Sampling
open GradedParent.C7 GradedParent.ShortTree GradedParent.C2.T GradedParent.C2.T.Rows

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem fusion_div_top {x w : Nat} (h : x < 2 ^ w) (hw : 192 ≤ w) : x / 2 ^ 192 < 2 ^ (w - 192) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hw]
  exact h

private theorem fusion_nW_cap' {n : Nat} (h : n < 512) : nW n = C8.capWidth n := by
  unfold nW C8.capWidth; split_ifs <;> omega

private theorem fusion_nodeWidth_cap (n : Nat) : C4.nodeWidth 39 46 n = C8.capWidth n - 192 := by
  unfold C4.nodeWidth C8.capWidth; split <;> rfl

private theorem fusion_capWidth_ge (n : Nat) : 192 ≤ C8.capWidth n := by
  unfold C8.capWidth; split <;> omega

theorem canon_of_readable (td : C8.TD) (P : Positions) (compress : Compression) (p : BiPermutation Block)
    (msg : Message) (salts : CompleteSaltTape)
    (reads : ∀ n, CommitGolfCandidate.F64.BReader.readable P n → mNode (C8.oM0 td P) n = C8.gradedHeap compress (c3pFullLeafDigests compress p msg salts) n)
    (hK : 1 ≤ P.card) : C8.Canon td P := by
  have hL : LENGTH = 16777216 := rfl
  constructor
  · intro j hj u hu
    rw [lvTab_range, List.mem_map] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    have hv' := List.mem_range.mp hv
    have hp : (C8.posO P j).val < LENGTH := (C8.posO P j).isLt
    obtain ⟨a, b⟩ := C8.level_node_pos _ hp (2 + v) (by omega) (by omega)
    obtain ⟨lo, hi⟩ := sib_range hp (show 2 + v < 16 by omega)
    have e1 : C8.sib (2 + v) (C8.posO P j).val = ((LENGTH + (C8.posO P j).val) / 2 ^ (2 + v)) ^^^ 1 := by
      unfold C8.sib; simp only [hL]
    dsimp only
    rw [e1, ← node_top, reads (((LENGTH + (C8.posO P j).val) / 2 ^ (2+v)) ^^^ 1) (CommitGolfCandidate.F64.BReader.sibling_readable P _ (C8.posO_mem P hj) (2+v) (by omega) (by omega))]
    have g := gH_lt compress (c3pFullLeafDigests compress p msg salts)
      (node := ((LENGTH + (C8.posO P j).val) / 2 ^ (2 + v)) ^^^ 1) (by omega) (by omega)
    rw [nW_level (by omega) (by omega) lo hi] at g
    exact fusion_div_top g (lw_ge (show 2 ≤ 2 + v by omega) (show 2 + v < 16 by omega)).1
  · intro i hi
    have hFL := flL_FL P hK
    have hi' : i < (FL P).length := by rw [← hFL, C8.flL_length]; exact hi
    have hmem : (C8.flL P).getD i 0 ∈ capFrontierNodes (C8.sortedGroups P) 1 8 := by
      rw [hFL, List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi'
    obtain ⟨a, b⟩ := C8.frontier_range (C8.sortedGroups P) 8 1 le_rfl (by norm_num) _ hmem
    rw [← node_top, reads _ (Or.inl ⟨a,by omega⟩)]
    have g := gH_lt compress (c3pFullLeafDigests compress p msg salts) (node := (C8.flL P).getD i 0)
      (by omega) (by omega)
    rw [fusion_nW_cap' b] at g
    rw [fusion_nodeWidth_cap]
    exact fusion_div_top g (fusion_capWidth_ge _)
end GradedParent.C9
