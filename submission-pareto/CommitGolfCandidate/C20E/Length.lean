import CommitGolfCandidate.C20E.RecordState
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open CommitGolf.C18 (tailBits)
set_option maxHeartbeats 2700000

open GradedParent.C4 in
/-- `C20B.actual_caps` (copied here so that C20E does not import the opener's `C20B.Layout`). -/
theorem actual_caps' (p : Positions) : C19B.Op.Caps (frontier p).length (leaves16 (frontier p)) := by
  have h := frontier_count_le (sortedGroups p)
  have w := frontier_bits_le (sortedGroups p)
  have wt := node_sums (frontier p)
  unfold frontier at *
  constructor <;> omega

def arithmetic : List Instr := [
  .ADDI .x1 .x0 392, .MUL .x1 .x16 .x1, .ADDI .x2 .x0 24,
  .MUL .x2 .x26 .x2, .ADD .x1 .x1 .x2, .ADD .x22 .x15 .x1,
  .ADDI .x2 .x0 575, .MUL .x2 .x16 .x2, .ADDI .x3 .x0 46,
  .MUL .x3 .x26 .x3, .ADD .x2 .x2 .x3, .ADDI .x3 .x0 8,
  .MUL .x3 .x27 .x3, .SUB .x2 .x2 .x3, .ADDI .x2 .x2 7,
  .SRLI .x2 .x2 3, .ADD .x25 .x1 .x2]
def resetCode : List Instr := [.ADDI .x23 .x0 0,.ADDI .x24 .x0 0,.ADDI .x5 .x0 0]

theorem mulA (k f : Nat) :
    C19B.Op.w k * C19B.Op.w 392 + C19B.Op.w f * C19B.Op.w 24 = C19B.Op.w (392*k+24*f) := by
  unfold C19B.Op.w
  rw [BitVec.ofNat_mul_ofNat,BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat,
    Nat.mul_comm k,Nat.mul_comm f]

theorem mulB (k f l : Nat) (lim : k ≤ 16777216) (cap : C19B.Op.Caps f l) :
    (C19B.Op.w k * C19B.Op.w 575 + C19B.Op.w f * C19B.Op.w 46 - C19B.Op.w l * C19B.Op.w 8 + C19B.Op.w 7) >>> (3 : Nat) =
      C19B.Op.w ((tailBits k f l + 7)/8) := by
  obtain ⟨a,b,_⟩ := cap
  have h : C19B.Op.w k * C19B.Op.w 575 + C19B.Op.w f * C19B.Op.w 46 - C19B.Op.w l * C19B.Op.w 8 + C19B.Op.w 7 =
      C19B.Op.w (tailBits k f l + 7) := by
    unfold C19B.Op.w tailBits
    rw [BitVec.ofNat_mul_ofNat,BitVec.ofNat_mul_ofNat,BitVec.ofNat_mul_ofNat,
      BitVec.ofNat_add_ofNat,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
      BitVec.ofNat_add_ofNat,Nat.mul_comm k,Nat.mul_comm f,Nat.mul_comm l]
  rw [h,C19B.Op.div8 _ (by unfold tailBits; omega)]

theorem lengths (o : Oracle) {s : MachineState} (pc : At 4376 s)
    {p : Positions} {z : CompleteSaltTape120} {f : Nat → Digest}
    (h : ScanState p.card (encodeFields (payload f p z)).length
      (sortedGroups p) (frontier p) s) :
    ∃ t, Reach o s t [] ∧ At 4398 t ∧ t.mem = s.mem ∧
      Common t proofBase (8*slowBase (payload f p z)) ∧
      t.getReg .x14 = bv (valptr 0) ∧ t.getReg .x18 = bv (ix 0) ∧
      t.getReg .x16 = bv p.card ∧ t.getReg .x20 = bv 8192 ∧
      t.getReg .x21 = bv (8192+2*(frontier p).length) := by
  let k := p.card
  let n := (frontier p).length
  let l := leaves16 (frontier p)
  let fs := payload f p z
  have x15 : s.getReg .x15 = bv proofBase := h.core.regs.out
  have x16 : s.getReg .x16 = bv k := h.core.regs.size
  have x26 : s.getReg .x26 = bv n := h.core.regs.count
  have x27 : s.getReg .x27 = bv l := h.core.regs.lower
  have cap : C19B.Op.Caps n l := actual_caps' p
  have w := split_widths f p z
  have origin : slowBase fs = proofBase+(392*k+24*n) := by
    unfold slowBase fs;rw [w.1];unfold k n;omega
  have length : (encodeFields fs).length = 392*k+24*n+(tailBits k n l+7)/8 := by
    rw [encode_len]
    unfold tailBits fs k n l
    omega
  have ok : linearOK s arithmetic := by
    simp only [arithmetic,linearOK,
      ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,↓reduceIte,C19B.Op.pcPut];simp
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 4376 arithmetic = true by decide +kernel) ok
  let u := seq s arithmetic
  let fast := s.getReg .x16 * bv 392 + s.getReg .x26 * bv 24
  let slow := (s.getReg .x16 * bv 575 + s.getReg .x26 * bv 46 - s.getReg .x27 * bv 8 + bv 7) >>> (3 : Nat)
  have hx : fast = bv (392*k+24*n) := by unfold fast;rw [x16,x26];exact mulA k n
  have hy : slow = bv ((tailBits k n l+7)/8) := by
    unfold slow;rw [x16,x26,x27];exact mulB k n l (card_bound p) cap
  have eq : u.getReg .x25 = u.getReg .x17 := by
    change fast + slow = s.getReg .x17
    rw [hx,hy,bv_add,← length];exact h.size.symm
  have x22 : u.getReg .x22 = bv (slowBase fs) := by
    change s.getReg .x15 + fast = _
    rw [x15,hx,bv_add,origin]
  have op : instr 4393 = some (.BEQ .x25 .x17 (BitVec.ofNat 13 (4*2))) := by decide +kernel
  obtain ⟨v,rv,av,G,M,_⟩ := beq_to (o := o) 2 (show At 4393 u from a) op
    (by decide) (by decide) (by decide)
  rw [ite_eq_left eq] at av
  have lin : linearOK v resetCode := by sym [resetCode]
  obtain ⟨rt,at'⟩ := straight (o := o) (show At 4395 v from av)
    (show covers 4395 resetCode = true by decide +kernel) lin
  have al : slowBase fs % 8 = 0 := by unfold slowBase proofBase;omega
  have ptr : v.getReg .x22 = bv (8*((8*slowBase fs)/64)) := by
    rw [G,x22,show 8*((8*slowBase fs)/64)=slowBase fs by omega]
  have off : (8*slowBase fs)%64 = 0 := by omega
  refine ⟨_,(r.trans rv).trans rt,at',show v.mem = u.mem from funext M,
    ⟨(G .x8).trans h.root,(G .x9).trans h.base,rfl,(G .x15).trans x15,ptr,?_⟩,
    (G .x14).trans h.values,(G .x18).trans h.core.regs.start,(G .x16).trans x16,
    (G .x20).trans h.core.regs.begin,(G .x21).trans h.core.regs.endPtr⟩
  · change 0#64 = bv ((8*slowBase fs)%64)
    rw [off]

end C20E
