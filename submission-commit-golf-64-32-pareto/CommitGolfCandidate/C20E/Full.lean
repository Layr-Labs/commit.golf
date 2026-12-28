import CommitGolfCandidate.C20E.Link
namespace C20E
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
theorem Decoder.field_room {s : MachineState} {A Q w : Nat} {v : Digest} {fs : Fields}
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

/-- Level 1 (MB-1): the full-sibling step of the leaf level, then the 240-bit mask; the parent
`nodeAt i 1` is stored at `levelWidth 1 = 240` bits. -/
theorem wide1 {p : Nat} (code : covers p (pre1 ++ restF ++ tail1 ++ maskc 16) = true) :
    Advance o F i p 0 (p+32) 1 [sibling F i 0] := by
  intro s A Q fs g
  have dec : Decoder s A Q ((256,F (nodeAt i.val 0 ^^^ 1))::fs) := g.decode
  obtain ⟨loA,hiA,_,_⟩ := dec.field_room (by decide)
  have alD : slot i 0 % 8 = 0 := by simp [slot];omega
  have loD : 64 ≤ slot i 0 := by simp [slot]
  have hiD : slot i 0+32 ≤ 32768 := by simp [slot];omega
  have val := g.value
  obtain ⟨c123, c4⟩ := (covers_append _ _ _).mp code
  have l4 : (pre1 ++ restF ++ tail1).length = 28 := rfl
  rw [l4] at c4
  obtain ⟨c12, c3⟩ := (covers_append _ _ _).mp c123
  have l : (pre1 ++ restF).length = 20 := rfl
  rw [l] at c3
  obtain ⟨s1, R1, A1, L1, H1, x15, G1, M1⟩ := setupF1_run (o := o) g.pc c12 g.x19 i.isLt g.x26 g.x15
    alD loD hiD dec.align loA hiA
  obtain ⟨t, R2, A2, N2, x26, _, _, z0, z1, z2, z3, G2, M2⟩ := tail1_run (o := o) A1 c3
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact g.x5)
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact g.x11)
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact g.x13)
  have A2' : At (p+28) t := by rw [show p + 28 = p + 20 + 8 by omega]; exact A2
  obtain ⟨R3, A3, N3, G3, M3⟩ := mask_run (o := o) A2' c4 (by norm_num)
  have K := cin_oriented L1 H1
  rw [val,dec.full] at K
  have ans := ordinary o.compression d i 0 (by decide) (cin s1 0) K
  have w1 : levelWidth (0+1) = 256-16 := by decide
  rw [w1] at ans
  refine ⟨_,_,R1.trans (R2.trans R3),next_level g (by rw [show p+32=p+28+4 by omega]; exact A3)
    (N3.trans (by rw [N2]; exact ans.symm)) (by rw [G3 _ (by decide)]; exact x26) ?_ ?_ ?_
    (padOK_of (s := t) ⟨z0,z1,z2,by rw [z3];decide⟩ fun a al ha lo hi => M3 a al ha (by omega)) ⟨?_,?_⟩⟩
  · rw [G3 _ (by decide), G2 _ (by decide) (by decide) (by decide)]; exact x15
  · rw [G3 _ (by decide), G2 _ (by decide) (by decide) (by decide), G1 _ (by decide) (by decide) (by decide)]
    exact g.x22
  · rw [G3 _ (by decide), G2 _ (by decide) (by decide) (by decide), G1 _ (by decide) (by decide) (by decide)]
    exact g.x23
  · intro q ⟨h1, _, _, _, h10, h12, h15, _, _, h26, h27⟩
    rw [G3 q h1, G2 q h10 h12 h26, G1 q h1 h15 h27]
  · intro a al ha lo
    rw [M3 a al ha (by omega), M2 a al ha (by omega), M1 a al ha (by omega)]

end C20E
