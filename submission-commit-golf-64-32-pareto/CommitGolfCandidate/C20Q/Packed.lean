import CommitGolfCandidate.C20Q.Full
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
variable (o : Oracle) (d : DigestTape) (i : Index)
local notation "F" => gradedHeap o.compression d

theorem packed {p sh r mk : Nat}
    (code : covers p (pre3 sh ++ restP r ++ tailN mk) = true)
    (lo : 2 ≤ sh) (hi : sh < 8)
    (w : GradedParent.P93.levelWidth93 sh = 192+r) (out : GradedParent.P93.levelWidth93 (sh+1) = 256-mk)
    (hr1 : 1 ≤ r) (hr : r < 64) (hmk : mk < 64) :
    Advance o F i p sh (p+41) (sh+1) [sibling F i sh] := by
  intro s A Q fs g
  have dec : Decoder s A Q ((GradedParent.P93.levelWidth93 sh,F (nodeAt i.val sh ^^^ 1))::fs) := g.decode
  obtain ⟨bound,boundS⟩ := width_path o.compression d i sh (by omega)
  rw [w] at dec boundS bound
  rw [Nat.add_sub_cancel_left] at boundS bound
  have sib := dec.sibling (by omega) boundS
  have ds : slot i sh = 128 := ite_eq_right (by omega : sh ≠ 0)
  have x26a := g.x26
  have val := g.value
  rw [ds] at x26a val
  have pad := g.pad (by omega)
  obtain ⟨loA,hiA,loT,hiT⟩ := dec.field_room (by omega)
  obtain ⟨c12, c3⟩ := (covers_append _ _ _).mp code
  have l : (pre3 sh ++ restP r).length = 34 := by rw [List.length_append, restP_len]; rfl
  rw [l] at c3
  obtain ⟨s1, R1, A1, L1, H1, x15, x22, x23, G1, M1⟩ := setupP_run (o := o) g.pc c12 g.x19 i.isLt (by omega) x26a g.x15
    g.x22 g.x23 hr1 hr (by norm_num) (by norm_num) (by norm_num) dec.align loA hiA loT hiT
  obtain ⟨t, R2, A2, N2, _, _, G2, M2⟩ := tailN_run (o := o) A1 c3 hmk
    (by rw [G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g.x5)
    (by rw [G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g.x11)
    (by rw [G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g.x13)
  have K := cin_oriented L1 H1
  rw [val,sib] at K
  have ans := ordinary o.compression d i sh hi (cin s1 0) K
  rw [show GradedParent.P93.levelWidth93 (sh+1) - 192 = 64 - mk by omega] at ans
  refine ⟨t,_,R1.trans R2,next_level g (by rw [show p+41=p+34+7 by omega];exact A2)
    (N2.trans ans.symm) ?_ ?_ ?_ ?_ ?_ ⟨?_,?_⟩⟩
  · rw [G2 _ (by decide) (by decide) (by decide),
      G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact x26a
  · rw [G2 _ (by decide) (by decide) (by decide)]; rw [w,show (192+r)/64=3 by omega];exact x15
  · rw [G2 _ (by decide) (by decide) (by decide)]; rw [w,show (192+r)%64=r by omega];exact x22
  · rw [G2 _ (by decide) (by decide) (by decide)]; rw [w,show (192+r)%64=r by omega];exact x23
  · exact padOK_of pad fun a al ha lo hi => by rw [M2 a al ha (by omega), M1 a al ha (by omega)]
  · intro q ⟨h1, h2, h3, h4, h10, h12, h15, h22, h23, _, h27⟩
    rw [G2 q h1 h10 h12, G1 q h1 h2 h3 h4 h15 h22 h23 h27]
  · intro a al ha lo
    rw [M2 a al ha (by omega), M1 a al ha (by omega)]

end C20Q
