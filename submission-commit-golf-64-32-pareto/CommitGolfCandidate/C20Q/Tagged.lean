import CommitGolfCandidate.C20Q.Packed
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

theorem tagged {p sh hv r n mk : Nat} (h : T.H)
    (code : covers p (pre3 sh ++ restP r ++ tailH hv n mk) = true)
    (shh : sh = h.val+8) (hh : h.val + 9 = hv)
    (hk : T.k h = n + 1) (hb : T.b h = 256 - mk)
    (w : GradedParent.P93.levelWidth93 sh = 192+r) (hr1 : 1 ≤ r) (hr : r ≤ 46) (hmk : mk < 64) :
    Advance o F i p sh (p+46+n) (sh+1) [sibling F i sh] := by
  have hv32 : hv < 32 := by have := h.isLt;omega
  have hsh : 8 ≤ sh ∧ sh ≤ 15 := by have := h.isLt; omega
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
  have hX : w2Bound (nw s 128 4) 46 := by
    rw [val]; exact w2Bound_mono bound hr
  obtain ⟨c12, c3⟩ := (covers_append _ _ _).mp code
  have l : (pre3 sh ++ restP r).length = 34 := by rw [List.length_append, restP_len]; rfl
  rw [l] at c3
  obtain ⟨s1, R1, A1, L1, H1, x15, x22, x23, G1, M1⟩ := setupP_run (o := o) g.pc c12 g.x19 i.isLt (by omega)
    x26a g.x15 g.x22 g.x23 hr1 (by omega) (by norm_num) (by norm_num) (by norm_num) dec.align loA hiA loT hiT
  have pad1 : PadOK s1 := padOK_of pad fun a al ha lo _ => M1 a al ha (by omega)
  have hS : w2Bound (sibP s A Q r) 46 := w2Bound_mono (sibP_bound s A Q r (by omega)) hr
  have hY : w2Bound (nw s1 32 4) 46 := by
    rw [H1]; unfold highHalf; split <;> assumption
  obtain ⟨K, t, L, KK, R2, memL, A2, N2, padT, G2, M2⟩ := tailH_run (o := o) (n := n) A1 c3 hv32 hmk
    (by rw [G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g.x5)
    (by rw [G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g.x11)
    (by rw [G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g.x13)
    pad1 hY
  have eP : padN h = (hv + 257) * 2 ^ 176 := by
    unfold padN; rw [show h.val + 266 = hv + 257 by omega]
  have hK : K.toNat = oriented (nodeAt i.val sh) (nw s 128 4) (sibP s A Q r) + 2 ^ 432 * (h.val + 10) := by
    rw [KK, L1, H1, ← oriented_halves, show h.val + 10 = hv + 1 by omega]; ring
  rw [val,sib] at hK
  have ans : (F (nodeAt i.val (sh+1))).toNat =
      maskW2 (o.compression (ck o.compression (padN h) K (T.k h-1))).toNat (T.b h - 192) := by
    rw [shh] at hK ⊢
    exact hardened o.compression d i h K hK
  rw [hk, Nat.add_sub_cancel, show T.b h - 192 = 64 - mk by omega, eP] at ans
  refine ⟨t,_,R1.trans R2,next_level g (by rw [show p+46+n=p+34+12+n by omega];exact A2)
    (N2.trans ans.symm) ?_ ?_ ?_ ?_ padT ⟨?_,?_⟩⟩
  · rw [G2 _ (by decide) (by decide) (by decide),
      G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact x26a
  · rw [G2 _ (by decide) (by decide) (by decide)]; rw [w,show (192+r)/64=3 by omega];exact x15
  · rw [G2 _ (by decide) (by decide) (by decide)]; rw [w,show (192+r)%64=r by omega];exact x22
  · rw [G2 _ (by decide) (by decide) (by decide)]; rw [w,show (192+r)%64=r by omega];exact x23
  · intro q ⟨h1, h2, h3, h4, h10, h12, h15, h22, h23, _, h27⟩
    rw [G2 q h1 h10 h12, G1 q h1 h2 h3 h4 h15 h22 h23 h27]
  · intro a al ha lo
    rw [M2 a al ha lo, M1 a al ha (by omega)]

end C20Q
