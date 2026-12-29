import CommitGolfCandidate.C19B.OpenPiece

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Fixed-width 128-bit parity-selected salt copy and two full sibling copies, with a memory
frame for each store. All widths and offsets are checked against the Win #2 opening image. -/
theorem apart {p r : Word} {i : BitVec 12} {a d : Nat}
    (h : r = bv a) (imm : signExtend12 i = bv d)
    (aw : Space a 392) (sm : d ≤ 392) (u : p.toNat < 34359738368) :
    p ≠ r + signExtend12 i := by
  intro eq;rw [h,imm] at eq;unfold bv at eq;rw [BitVec.ofNat_add_ofNat] at eq
  rw [eq,BitVec.toNat_ofNat,two_pow_64] at u
  obtain ⟨lo,hi,_⟩ := aw;omega

def saltEvenHead : List Instr :=
  [.LD .x2 .x0 312, .SD .x15 .x2 0, .LD .x2 .x0 320]
def saltLast : List Instr := [.SD .x15 .x2 8]
def saltOddAll : List Instr :=
  [.LD .x2 .x0 128, .SD .x15 .x2 0, .LD .x2 .x0 136, .SD .x15 .x2 8]
theorem saltEvenHead_code : covers 3026 saltEvenHead = true := by decide +kernel
theorem saltLast_code : covers 3041 saltLast = true := by decide +kernel
theorem saltOddAll_code : covers 3038 saltOddAll = true := by decide +kernel

private theorem setPC_stable (s : MachineState) (z : Word) : Stable s (s.setPC z) :=
  ⟨Protect.refl _, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   by simp only [Hi,MachineState.getReg_setPC]⟩

theorem saltEvenTail_run {s : MachineState} {a b u : Nat} (pc : At 3026 s) (c : Cursor a b u s)
    (aw : Space a 392) :
    Seg s 5 0 (fun v => At 3042 v ∧ Stable s v ∧ Cursor a b u v ∧ v.getReg .x27 = s.getReg .x27 ∧
      v.getReg .x6 = s.getReg .x6) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 312) (x := 312) (show s.getReg .x0 = bv 0 from rfl) (by decide) (by decide) (by decide) (by decide)
  have wr0 := offset8 (i := 0) (x := 0) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 320) (x := 320) (show s.getReg .x0 = bv 0 from rfl) (by decide) (by decide) (by decide) (by decide)
  have ok1 : linearOK s saltEvenHead := by
    simp (disch := decide) only [saltEvenHead,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,↓reduceIte]
    simp
  have frame1 : Protect s (seq s saltEvenHead) := by
    intro p _ hi
    have ne0 := apart (i := 0) (d := 0) c.fast rfl aw (by decide) hi
    simp (disch := decide) only [seq,saltEvenHead,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0]
  refine (straight pc saltEvenHead_code ok1).bind (a := 2) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  let t := seq s saltEvenHead
  have st1 : Stable s t := ⟨frame1,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine (ord (i := .JAL .x0 48) pt (by decide +kernel) (by simp)
    (t := execInstrBr t (.JAL .x0 48)) rfl rfl (by decide) rfl).bind (a := 1) (b := 0) ?_
  rintro _ rfl
  let w := execInstrBr t (.JAL .x0 48)
  have pw : At 3041 w := pc_branch pt (signExtend21 48) rfl (by decide +kernel)
  have sw : Stable s w := st1.trans (setPC_stable t _)
  have w15 : w.getReg .x15 = bv a := MachineState.getReg_setPC.trans c.fast
  have wr8 := offset8 (i := 8) (x := 8) w15 rfl (by omega) aw.2.2 (by decide)
  have ok2 : linearOK w saltLast := by
    simp (disch := decide) only [saltLast,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,wr8,↓reduceIte]
    simp
  have frame2 : Protect w (seq w saltLast) := by
    intro p _ hi
    have ne8 := apart (i := 8) (d := 8) w15 rfl aw (by decide) hi
    simp (disch := decide) only [seq,saltLast,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne8]
  apply (straight pw saltLast_code ok2).imp
  rintro _ ⟨pq,rfl⟩
  exact ⟨pq,
    sw.trans ⟨frame2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨w15, MachineState.getReg_setPC.trans c.slow, MachineState.getReg_setPC.trans c.used⟩,
    MachineState.getReg_setPC, MachineState.getReg_setPC⟩

theorem saltOddTail_run {s : MachineState} {a b u : Nat} (pc : At 3038 s) (c : Cursor a b u s)
    (aw : Space a 392) :
    Seg s 4 0 (fun v => At 3042 v ∧ Stable s v ∧ Cursor a b u v ∧ v.getReg .x27 = s.getReg .x27 ∧
      v.getReg .x6 = s.getReg .x6) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 128) (x := 128) (show s.getReg .x0 = bv 0 from rfl) (by decide) (by decide) (by decide) (by decide)
  have wr0 := offset8 (i := 0) (x := 0) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 136) (x := 136) (show s.getReg .x0 = bv 0 from rfl) (by decide) (by decide) (by decide) (by decide)
  have wr8 := offset8 (i := 8) (x := 8) c.fast rfl (by omega) aw.2.2 (by decide)
  have ok : linearOK s saltOddAll := by
    simp (disch := decide) only [saltOddAll,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,↓reduceIte]
    simp
  have frame : Protect s (seq s saltOddAll) := by
    intro p _ hi
    have ne0 := apart (i := 0) (d := 0) c.fast rfl aw (by decide) hi
    have ne8 := apart (i := 8) (d := 8) c.fast rfl aw (by decide) hi
    simp (disch := decide) only [seq,saltOddAll,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0,memFar _ _ ne8]
  apply (straight pc saltOddAll_code ok).imp
  rintro _ ⟨pq,rfl⟩
  exact ⟨pq,
    ⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨c.fast,c.slow,c.used⟩, rfl, rfl⟩

def pairWords : List Instr := [
  .LD .x1 .x27 208, .SD .x15 .x1 16, .LD .x1 .x27 216,
  .SD .x15 .x1 24, .LD .x1 .x27 224, .SD .x15 .x1 32,
  .LD .x1 .x27 232, .SD .x15 .x1 40]
theorem pairWords_code : covers 3042 pairWords = true := by decide +kernel

theorem pairWords_run {s : MachineState} {a b u y : Nat} (pc : At 3042 s) (c : Cursor a b u s)
    (src : s.getReg .x27 = bv y) (lim : y+240 ≤ 68719476736) (al : y%8=0) (aw : Space a 392) :
    Seg s 8 0 (fun v => At 3050 v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x6 = s.getReg .x6) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 208) (x := 208) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 16) (x := 16) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 216) (x := 216) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 24) (x := 24) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd16 := offset8 (i := 224) (x := 224) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 32) (x := 32) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd24 := offset8 (i := 232) (x := 232) src rfl (by omega) al (by decide)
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
  exact ⟨pt,⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨c.fast,c.slow,c.used⟩,rfl⟩

def nodeWords : List Instr := [
  .LD .x1 .x27 0, .SD .x15 .x1 48, .LD .x1 .x27 8,
  .SD .x15 .x1 56, .LD .x1 .x27 16, .SD .x15 .x1 64,
  .LD .x1 .x27 24, .SD .x15 .x1 72]
theorem nodeWords_code : covers 3109 nodeWords = true := by decide +kernel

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
