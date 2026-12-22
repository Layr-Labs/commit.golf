import CommitGolfCandidate.C19B.OpenFirst

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Address calculation for the selected pair. The separate 400-byte
reply area and the two saved words both fit below the index buffer. -/

def Start (s : MachineState) : Prop :=
  s.getReg .x5 = 0 ∧ s.getReg .x9 = 8589934592 ∧ s.getReg .x28 = 9126805504 ∧
    (∃ i, s.getReg .x18 = bv i ∧ Readable i) ∧ (s.getMem (s.getReg .x18)).toNat < 16777216

structure Pair (y : Nat) (s : MachineState) : Prop where
  idx : WithIndex s
  base : s.getReg .x26 = bv y
  al : y%8=0
  lim : y+416 ≤ 17179869184

theorem Pair.move {s t : MachineState} {y : Nat} (g : Pair y s) (st : Stable s t) :
    Pair y t := ⟨g.idx.stable st,st.x26.trans g.base,g.al,g.lim⟩

theorem bit1 (v : Word) : ∃ n, v &&& signExtend12 1 = bv n ∧ n < 2 := by
  refine ⟨(v &&& signExtend12 1).toNat,?_,?_⟩
  · rw [bv,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [BitVec.toNat_and]; exact Nat.and_le_right.trans_lt (by decide)

theorem sh3 (x : Word) : x <<< (3 : Nat) = bv (8*x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,bv,BitVec.toNat_ofNat,Nat.mul_comm]

theorem bvSmall {n : Nat} (h : n < 2) : (bv n).toNat = n := by
  rw [bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]

def findPair : List Instr := [
  .LD .x19 .x18 0, .SRLI .x1 .x19 1, .ADDI .x2 .x0 416,
  .MUL .x1 .x1 .x2, .ADD .x26 .x28 .x1, .ANDI .x1 .x19 1,
  .SLLI .x2 .x1 3, .ADD .x2 .x26 .x2]
theorem findPair_code : covers 4396 findPair = true := by decide +kernel

theorem findPair_run {s : MachineState} {a b u : Nat} (pc : At 4396 s)
    (g : Start s) (cur : Cursor a b u s) :
    Seg s 11 0 (fun v => At 4404 v ∧ Rest s v ∧ Cursor a b u v ∧
      ∃ y n, Pair y v ∧ n < 2 ∧ v.getReg .x1 = bv n ∧ v.getReg .x2 = bv (y+8*n) ∧ 32 ≤ y) := by
  obtain ⟨tag,trap,pairs,⟨i,hi,hb,al⟩,idx⟩ := g
  have load := offset8 (i := 0) (x := 0) hi rfl (by omega) al (by decide)
  have ok : linearOK s findPair := by
    simp only [findPair,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet,load];simp
  let z := s.getMem (s.getReg .x18 + signExtend12 0)
  have iz : z.toNat < 16777216 := by
    unfold z;rw [show signExtend12 0 = 0#64 by rfl,BitVec.add_zero];exact idx
  let y := 9126805504 + z.toNat / 2 * 416
  have base : s.getReg .x28 + ((z >>> (1 : Nat)) * bv 416) = bv y := by
    rw [show s.getReg .x28 = bv 9126805504 from pairs,shifted_small 1 iz]
    unfold bv;rw [BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat];rfl
  obtain ⟨n,hn,lt⟩ := bit1 z
  have off : (s.getReg .x28 + ((z >>> (1 : Nat)) * bv 416)) +
      ((z &&& signExtend12 1) <<< (3 : Nat)) = bv (y+8*n) := by
    rw [base,hn,sh3,bvSmall lt];exact BitVec.ofNat_add_ofNat _ _
  apply (straight pc findPair_code ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨cur.fast,cur.slow,cur.used⟩,y,n,
    ⟨⟨tag,trap,pairs,iz⟩,base,by unfold y;omega,by unfold y;omega⟩,lt,hn,off,by unfold y;omega⟩

/-- The buddy's base minus 32 (`x27 = x26 − 32n`) is taken while `x2 = 32n`. -/
def readWords : List Instr := [
  .LD .x6 .x2 400, .SLLI .x2 .x1 5, .SUB .x27 .x26 .x2, .ADD .x2 .x26 .x2,
  .LD .x7 .x2 168, .XOR .x6 .x7 .x6]
theorem readWords_code : covers 4404 readWords = true := by decide +kernel

theorem read_words {s : MachineState} {a b u y n : Nat} (pc : At 4404 s)
    (cur : Cursor a b u s) (g : Pair y s) (lt : n < 2)
    (sel : s.getReg .x1 = bv n) (extra : s.getReg .x2 = bv (y+8*n)) (big : 32 ≤ y) :
    Seg s 6 0 (fun v => At 4410 v ∧ Rest s v ∧ Cursor a b u v ∧ Pair y v ∧
      v.getReg .x1 = bv n ∧ v.getReg .x2 = bv (y+32*n) ∧ v.getReg .x27 = bv (y-32*n)) := by
  have off : s.getReg .x26 + (s.getReg .x1 <<< (5 : Nat)) = bv (y+32*n) := by
    rw [g.base,sel,shift5,bvSmall lt];exact BitVec.ofNat_add_ofNat _ _
  have lim := g.lim;have align := g.al
  have rt := offset8 (i := 400) (x := 400) extra rfl (by omega) (by omega) (by decide)
  have rw' := offset8 (i := 168) (x := 168) off rfl (by omega) (by omega) (by decide)
  have ok : linearOK s readWords := by
    simp (disch := decide) only [readWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,rt,↓reduceIte]
    simp;exact rw'
  apply (straight pc readWords_code ok).imp
  rintro _ ⟨pt,rfl⟩
  have st : Stable s (seq s readWords) := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have bud : s.getReg .x26 - (s.getReg .x1 <<< (5 : Nat)) = bv (y-32*n) := by
    rw [g.base,sel,shift5,bvSmall lt]
    exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
  exact ⟨pt,st.rest,⟨cur.fast,cur.slow,cur.used⟩,g.move st,sel,off,bud⟩

end C19B.Op
