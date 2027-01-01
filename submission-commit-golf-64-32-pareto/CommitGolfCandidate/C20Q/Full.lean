import CommitGolfCandidate.C20Q.Link
namespace C20Q
open C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open GradedParent.C2
set_option maxHeartbeats 4000000

/-- A complete field gives enough room for both the three/four-word loads and
the adjacent-word lookahead in the bit reader. -/
theorem _root_.C20E.Decoder.field_room {s : MachineState} {A Q w : Nat} {v : Digest} {fs : Fields}
    (h : Decoder s A Q ((w,v)::fs)) (le : 128 ≤ w) :
    32768 ≤ A ∧ A+32 ≤ 68719476736 ∧ 32768*8 ≤ Q ∧ 8*(Q/64)+16 ≤ 68719476736 := by
  apply h.room
  rw [C20B.fast_length]
  simp only [widths,List.map_cons,List.sum_cons]
  omega

/- Refine the control flow of C20C.Levels using the same C20C setup and
tail cuts. The postconditions retain the actual decoded sibling. -/
variable (o : Oracle) (d : DigestTape) (i : Index)
local notation "F" => gradedHeap o.compression d

theorem full1 {p : Nat} (code : covers p (pre1 ++ restF ++ tail1) = true) :
    Advance o F i p 0 (p+28) 1 [sibling F i 0] := by
  intro s A Q fs g
  have dec : Decoder s A Q ((256,F (nodeAt i.val 0 ^^^ 1))::fs) := g.decode
  obtain ⟨loA,hiA,_,_⟩ := dec.field_room (by decide)
  have alD : slot i 0 % 8 = 0 := by simp [slot];omega
  have loD : 64 ≤ slot i 0 := by simp [slot]
  have hiD : slot i 0+32 ≤ 32768 := by simp [slot];omega
  have val := g.value
  obtain ⟨c12, c3⟩ := (covers_append _ _ _).mp code
  have l : (pre1 ++ restF).length = 20 := rfl
  rw [l] at c3
  obtain ⟨s1, R1, A1, L1, H1, x15, G1, M1⟩ := setupF1_run (o := o) g.pc c12 g.x19 i.isLt g.x26 g.x15
    alD loD hiD dec.align loA hiA
  obtain ⟨t, R2, A2, N2, x26, _, _, z0, z1, z2, z3, G2, M2⟩ := tail1_run (o := o) A1 c3
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact g.x5)
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact g.x11)
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact g.x13)
  have K := cin_oriented L1 H1
  rw [val,dec.full] at K
  have ans := ordinary o.compression d i 0 (by decide) (cin s1 0) K
  have hmask64 : maskW2 (o.compression (cin s1 0)).toNat (GradedParent.P93.levelWidth93 (0+1) - 192) = (o.compression (cin s1 0)).toNat := by
    rw [show GradedParent.P93.levelWidth93 (0+1) - 192 = 64 from rfl]
    unfold maskW2
    have hx : (o.compression (cin s1 0)).toNat < 2^256 := (o.compression (cin s1 0)).isLt
    have h1 : (o.compression (cin s1 0)).toNat / 2^192 % 2^64 = (o.compression (cin s1 0)).toNat / 2^192 :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1]; omega
  rw [hmask64] at ans
  refine ⟨t,_,R1.trans R2,next_level g A2 (N2.trans ans.symm) x26 ?_ ?_ ?_ ⟨z0,z1,by rw [z2];decide,z3⟩ ⟨?_,?_⟩⟩
  · rw [G2 _ (by decide) (by decide) (by decide)]; exact x15
  · rw [G2 _ (by decide) (by decide) (by decide), G1 _ (by decide) (by decide) (by decide)]; exact g.x22
  · rw [G2 _ (by decide) (by decide) (by decide), G1 _ (by decide) (by decide) (by decide)]; exact g.x23
  · intro q ⟨h1, _, _, _, h10, h12, h15, _, _, h26, h27⟩
    rw [G2 q h10 h12 h26, G1 q h1 h15 h27]
  · intro a al ha lo
    rw [M2 a al ha (by omega), M1 a al ha (by omega)]

theorem full2 {p : Nat} (code : covers p (pre3 1 ++ restF ++ tailN 16) = true) :
    Advance o F i p 1 (p+28) 2 [sibling F i 1] := by
  intro s A Q fs g
  have dec : Decoder s A Q ((256,F (nodeAt i.val 1 ^^^ 1))::fs) := g.decode
  obtain ⟨loA,hiA,_,_⟩ := dec.field_room (by decide)
  have x26a : s.getReg .x26 = bv 128 := g.x26
  have val : nw s 128 4 = (F (nodeAt i.val 1)).toNat := g.value
  obtain ⟨c12, c3⟩ := (covers_append _ _ _).mp code
  have l : (pre3 1 ++ restF).length = 21 := rfl
  rw [l] at c3
  obtain ⟨s1, R1, A1, L1, H1, x15, G1, M1⟩ := setupF_run (o := o) g.pc c12 g.x19 i.isLt (by norm_num) x26a g.x15
    (by norm_num) (by norm_num) (by norm_num) dec.align loA hiA
  obtain ⟨t, R2, A2, N2, _, _, G2, M2⟩ := tailN_run (o := o) A1 c3 (by norm_num)
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact g.x5)
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact g.x11)
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact g.x13)
  have K := cin_oriented L1 H1
  rw [val,dec.full] at K
  have ans := ordinary o.compression d i 1 (by decide) (cin s1 0) K
  refine ⟨t,_,R1.trans R2,next_level g A2 (N2.trans ans.symm) ?_ ?_ ?_ ?_ ?_ ⟨?_,?_⟩⟩
  · rw [G2 _ (by decide) (by decide) (by decide), G1 _ (by decide) (by decide) (by decide)]; exact x26a
  · rw [G2 _ (by decide) (by decide) (by decide)]; exact x15
  · rw [G2 _ (by decide) (by decide) (by decide), G1 _ (by decide) (by decide) (by decide)]; exact g.x22
  · rw [G2 _ (by decide) (by decide) (by decide), G1 _ (by decide) (by decide) (by decide)]; exact g.x23
  · exact padOK_of (g.pad (by decide)) fun a al ha lo hi => by rw [M2 a al ha (by omega), M1 a al ha (by omega)]
  · intro q ⟨h1, _, _, _, h10, h12, h15, _, _, _, h27⟩
    rw [G2 q h1 h10 h12, G1 q h1 h15 h27]
  · intro a al ha lo
    rw [M2 a al ha (by omega), M1 a al ha (by omega)]

end C20Q
