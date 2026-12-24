import CommitGolfCandidate.C20B.Emit
import CommitGolfCandidate.C20B.FieldCutK

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- A digest whose `swapW23` image is below `2^(192+r)` has a `W2` word that fits the remainder. -/
theorem top_fit {s : MachineState} {y r : Nat} {val : Digest} (hr : 0 < r) (small : r < 64)
    (al : y%8=0) (read : readBuffer s y 32 = val)
    (top : (GradedParent.C2.T.swapW23 val).toNat < 2^(192+r)) :
    maskRemainder (s.getMem (bv (y+16))) r = s.getMem (bv (y+16)) := by
  apply mask_of_lt _ hr small
  have w := read_digest_word s y 2 al (by decide)
  rw [read, show y+8*2 = y+16 by omega] at w
  change _ = s.getMem (bv (y+16)) at w
  have sw : val.extractLsb' (64*2) 64 = (GradedParent.C2.T.swapW23 val).extractLsb' 192 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
      GradedParent.C2.T.swapW23_getLsbD _ (192 + j) (by omega)]
    simp [hj, show ¬(192 + j < 128) by omega, show ¬(192 + j < 192) by omega,
      show 192 + j - 64 = 128 + j by omega]
  have ex : ((GradedParent.C2.T.swapW23 val).extractLsb' 192 64).toNat =
      (GradedParent.C2.T.swapW23 val).toNat / 2^192 % 2^64 := by
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  rw [← w, sw, ex]
  have : (GradedParent.C2.T.swapW23 val).toNat / 2^192 < 2^r := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← Nat.pow_add,Nat.add_comm r]; exact top
  exact lt_of_le_of_lt (Nat.mod_le _ _) this

theorem emitK (o : Oracle) {s : MachineState} {b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldK r) = true) (bd : p+20 ≤ 4937)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : Streams s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val) :
    Reaches o s (fun t => At (p+20) t ∧ Stable s t ∧ Streams t b (fs++[(192+r,val)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  apply (field_cutK o pc cov bd (by omega) small k64 h.cursor hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  rw [← read]
  exact extend_field h rfl hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e

theorem emitN (o : Oracle) {s : MachineState} {b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldN r) = true) (bd : p+18 ≤ 4937)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : Streams s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (top : (GradedParent.C2.T.swapW23 val).toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+18) t ∧ Stable s t ∧ Streams t b (fs++[(192+r,val)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  apply (field_cutN o pc cov bd (by omega) small k64 (top_fit hr small al read top) h.cursor hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  rw [← read]
  exact extend_field h rfl hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e

end C20B
