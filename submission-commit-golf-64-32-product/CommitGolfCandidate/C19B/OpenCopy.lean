import CommitGolfCandidate.C19B.OpenPiece

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Fixed-width salt and two full sibling copies, with a memory frame for
each store. All widths and offsets are checked against the opening image. -/
theorem apart {p r : Word} {i : BitVec 12} {a d : Nat}
    (h : r = bv a) (imm : signExtend12 i = bv d)
    (aw : Window a) (sm : d ≤ 24) (u : p.toNat < 34359738368) :
    p ≠ r + signExtend12 i := by
  intro eq;rw [h,imm] at eq;unfold bv at eq;rw [BitVec.ofNat_add_ofNat] at eq
  rw [eq,BitVec.toNat_ofNat,two_pow_64] at u
  obtain ⟨lo,hi,_⟩ := aw;omega

def saltWords : List Instr := [
  .LD .x1 .x0 312, .SD .x15 .x1 0, .LD .x1 .x0 320,
  .SD .x15 .x1 8, .ADDI .x15 .x15 16]
theorem saltWords_code : covers 4419 saltWords = true := by decide +kernel

theorem saltWords_run {s : MachineState} {a b u y : Nat} (pc : At 4419 s) (c : Cursor a b u s)
    (src : s.getReg .x0 = bv y) (lim : y+328 ≤ 68719476736) (al : y%8=0) (aw : Window a) :
    Seg s 5 0 (fun v => At 4424 v ∧ Stable s v ∧ Cursor (a+16) b u v ∧ v.getReg .x27 = s.getReg .x27) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 312) (x := 312) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 0) (x := 0) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 320) (x := 320) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 8) (x := 8) c.fast rfl (by omega) aw.2.2 (by decide)
  have ok : linearOK s saltWords := by
    simp (disch := decide) only [saltWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,↓reduceIte]
    simp
  have frame : Protect s (seq s saltWords) := by
    intro p _ hi
    have ne0 := apart (i := 0) (d := 0) c.fast rfl aw (by decide) hi
    have ne8 := apart (i := 8) (d := 8) c.fast rfl aw (by decide) hi
    simp (disch := decide) only [seq,saltWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0,memFar _ _ ne8]
  have f : s.getReg .x15 + signExtend12 16 = bv (a+16) := by
    rw [c.fast];exact BitVec.ofNat_add_ofNat a 16
  apply (straight pc saltWords_code ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨f,c.slow,c.used⟩,rfl⟩

def pairWords : List Instr := [
  .LD .x1 .x27 200, .SD .x15 .x1 0, .LD .x1 .x27 208,
  .SD .x15 .x1 8, .LD .x1 .x27 216, .SD .x15 .x1 16,
  .LD .x1 .x27 224, .SD .x15 .x1 24, .ADDI .x15 .x15 32]
theorem pairWords_code : covers 4424 pairWords = true := by decide +kernel

theorem pairWords_run {s : MachineState} {a b u y : Nat} (pc : At 4424 s) (c : Cursor a b u s)
    (src : s.getReg .x27 = bv y) (lim : y+232 ≤ 68719476736) (al : y%8=0) (aw : Window a) :
    Seg s 9 0 (fun v => At 4433 v ∧ Stable s v ∧ Cursor (a+32) b u v) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 200) (x := 200) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 0) (x := 0) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 208) (x := 208) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 8) (x := 8) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd16 := offset8 (i := 216) (x := 216) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 16) (x := 16) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd24 := offset8 (i := 224) (x := 224) src rfl (by omega) al (by decide)
  have wr24 := offset8 (i := 24) (x := 24) c.fast rfl (by omega) aw.2.2 (by decide)
  have ok : linearOK s pairWords := by
    simp (disch := decide) only [pairWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,rd16,wr16,rd24,wr24,↓reduceIte]
    simp
  have frame : Protect s (seq s pairWords) := by
    intro p _ hi
    have ne0 := apart (i := 0) (d := 0) c.fast rfl aw (by decide) hi
    have ne8 := apart (i := 8) (d := 8) c.fast rfl aw (by decide) hi
    have ne16 := apart (i := 16) (d := 16) c.fast rfl aw (by decide) hi
    have ne24 := apart (i := 24) (d := 24) c.fast rfl aw (by decide) hi
    simp (disch := decide) only [seq,pairWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0,memFar _ _ ne8,memFar _ _ ne16,memFar _ _ ne24]
  have f : s.getReg .x15 + signExtend12 32 = bv (a+32) := by
    rw [c.fast];exact BitVec.ofNat_add_ofNat a 32
  apply (straight pc pairWords_code ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,f,c.slow,c.used⟩

def nodeWords : List Instr := [
  .LD .x1 .x27 0, .SD .x15 .x1 0, .LD .x1 .x27 8,
  .SD .x15 .x1 8, .LD .x1 .x27 16, .SD .x15 .x1 16,
  .LD .x1 .x27 24, .SD .x15 .x1 24, .ADDI .x15 .x15 32]
theorem nodeWords_code : covers 4458 nodeWords = true := by decide +kernel

theorem nodeWords_run {s : MachineState} {a b u y p : Nat} (pc : At p s) (cov : covers p nodeWords = true)
    (c : Cursor a b u s)
    (src : s.getReg .x27 = bv y) (lim : y+32 ≤ 68719476736) (al : y%8=0) (aw : Window a) :
    Seg s 9 0 (fun v => At (p+9) v ∧ Stable s v ∧ Cursor (a+32) b u v ∧
      v.getReg .x27 = s.getReg .x27) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 0) (x := 0) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 0) (x := 0) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 8) (x := 8) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 8) (x := 8) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd16 := offset8 (i := 16) (x := 16) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 16) (x := 16) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd24 := offset8 (i := 24) (x := 24) src rfl (by omega) al (by decide)
  have wr24 := offset8 (i := 24) (x := 24) c.fast rfl (by omega) aw.2.2 (by decide)
  have ok : linearOK s nodeWords := by
    simp (disch := decide) only [nodeWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,rd16,wr16,rd24,wr24,↓reduceIte]
    simp
  have frame : Protect s (seq s nodeWords) := by
    intro p _ hi
    have ne0 := apart (i := 0) (d := 0) c.fast rfl aw (by decide) hi
    have ne8 := apart (i := 8) (d := 8) c.fast rfl aw (by decide) hi
    have ne16 := apart (i := 16) (d := 16) c.fast rfl aw (by decide) hi
    have ne24 := apart (i := 24) (d := 24) c.fast rfl aw (by decide) hi
    simp (disch := decide) only [seq,nodeWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0,memFar _ _ ne8,memFar _ _ ne16,memFar _ _ ne24]
  have f : s.getReg .x15 + signExtend12 32 = bv (a+32) := by
    rw [c.fast];exact BitVec.ofNat_add_ofNat a 32
  apply (straight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨f,c.slow,c.used⟩,rfl⟩

end C19B.Op
