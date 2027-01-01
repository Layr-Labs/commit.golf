import CommitGolfCandidate.C19B.OpenPiece

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The mate leaf copy (from the row, words 2969..2976) and the height-one sibling copy, with a
memory frame for each store. -/
theorem apart {p r : Word} {i : BitVec 12} {a d : Nat}
    (h : r = bv a) (imm : signExtend12 i = bv d)
    (aw : Space a 392) (sm : d ≤ 392) (u : p.toNat < 34359738368) :
    p ≠ r + signExtend12 i := by
  intro eq;rw [h,imm] at eq;unfold bv at eq;rw [BitVec.ofNat_add_ofNat] at eq
  rw [eq,BitVec.toNat_ofNat,two_pow_64] at u
  obtain ⟨lo,hi,_⟩ := aw;omega

def pairWords : List Instr := [
  .LD .x1 .x27 0, .SD .x15 .x1 16, .LD .x1 .x27 8,
  .SD .x15 .x1 24, .LD .x1 .x27 16, .SD .x15 .x1 32,
  .LD .x1 .x27 24, .SD .x15 .x1 40]
theorem pairWords_code : covers 2969 pairWords = true := by decide +kernel

theorem pairWords_run {s : MachineState} {a b u y : Nat} (pc : At 2969 s) (c : Cursor a b u s)
    (src : s.getReg .x27 = bv y) (lim : y+32 ≤ 68719476736) (al : y%8=0) (aw : Space a 392) :
    Seg s 8 0 (fun v => At 2977 v ∧ Stable s v ∧ Cursor a b u v) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 0) (x := 0) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 16) (x := 16) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 8) (x := 8) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 24) (x := 24) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd16 := offset8 (i := 16) (x := 16) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 32) (x := 32) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd24 := offset8 (i := 24) (x := 24) src rfl (by omega) al (by decide)
  have wr24 := offset8 (i := 40) (x := 40) c.fast rfl (by omega) aw.2.2 (by decide)
  have ok : linearOK s pairWords := by
    simp (disch := decide) only [pairWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,rd16,wr16,rd24,wr24,↓reduceIte]
    simp
  have frame : Protect s (seq s pairWords) := by
    intro p _ hi
    have ne0 := apart (i := 16) (d := 16) c.fast rfl aw (by decide) hi
    have ne8 := apart (i := 24) (d := 24) c.fast rfl aw (by decide) hi
    have ne16 := apart (i := 32) (d := 32) c.fast rfl aw (by decide) hi
    have ne24 := apart (i := 40) (d := 40) c.fast rfl aw (by decide) hi
    simp (disch := decide) only [seq,pairWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0,memFar _ _ ne8,memFar _ _ ne16,memFar _ _ ne24]
  apply (straight pc pairWords_code ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,c.fast,c.slow,c.used⟩

def nodeWords : List Instr := [
  .LD .x1 .x27 0, .SD .x15 .x1 48, .LD .x1 .x27 8,
  .SD .x15 .x1 56, .LD .x1 .x27 16, .SD .x15 .x1 64,
  .LD .x1 .x27 24, .SD .x15 .x1 72]
theorem nodeWords_code : covers 3083 nodeWords = true := by decide +kernel

theorem nodeWords_run {s : MachineState} {a b u y p : Nat} (pc : At p s) (cov : covers p nodeWords = true)
    (c : Cursor a b u s)
    (src : s.getReg .x27 = bv y) (lim : y+32 ≤ 68719476736) (al : y%8=0) (aw : Space a 392) :
    Seg s 8 0 (fun v => At (p+8) v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x27 = s.getReg .x27) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 0) (x := 0) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 48) (x := 48) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 8) (x := 8) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 56) (x := 56) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd16 := offset8 (i := 16) (x := 16) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 64) (x := 64) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd24 := offset8 (i := 24) (x := 24) src rfl (by omega) al (by decide)
  have wr24 := offset8 (i := 72) (x := 72) c.fast rfl (by omega) aw.2.2 (by decide)
  have ok : linearOK s nodeWords := by
    simp (disch := decide) only [nodeWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,rd16,wr16,rd24,wr24,↓reduceIte]
    simp
  have frame : Protect s (seq s nodeWords) := by
    intro p _ hi
    have ne0 := apart (i := 48) (d := 48) c.fast rfl aw (by decide) hi
    have ne8 := apart (i := 56) (d := 56) c.fast rfl aw (by decide) hi
    have ne16 := apart (i := 64) (d := 64) c.fast rfl aw (by decide) hi
    have ne24 := apart (i := 72) (d := 72) c.fast rfl aw (by decide) hi
    simp (disch := decide) only [seq,nodeWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0,memFar _ _ ne8,memFar _ _ ne16,memFar _ _ ne24]
  apply (straight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨c.fast,c.slow,c.used⟩,rfl⟩

end C19B.Op
