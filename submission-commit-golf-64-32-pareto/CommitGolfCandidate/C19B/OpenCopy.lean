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
    (aw : Space a 384) (sm : d ≤ 384) (u : p.toNat < 34359738368) :
    p ≠ r + signExtend12 i := by
  intro eq;rw [h,imm] at eq;unfold bv at eq;rw [BitVec.ofNat_add_ofNat] at eq
  rw [eq,BitVec.toNat_ofNat,two_pow_64] at u
  obtain ⟨lo,hi,_⟩ := aw;omega

def writeSaltFirst : List Instr := [
  .LD .x1 .x0 312, .SD .x15 .x1 0,
  .LD .x1 .x0 320, .AND .x1 .x1 .x4,
  .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2]
/-- The salt's spill shifts by `-u` (mod 64) and lowers the count by 64 before the common
`addi x23,x23,56`; the branch compares the old count against `x8 = 8`. -/
def spill8 : List Instr :=
  [.SUB .x3 .x0 .x23, .SD .x22 .x24 0, .SRL .x24 .x1 .x3, .ADDI .x23 .x23 4032, .ADDI .x22 .x22 8]
theorem writeSaltFirst_code : covers 2956 writeSaltFirst = true := by decide +kernel
theorem saltSpill_code : covers 2963 spill8 = true := by decide +kernel

private theorem setPC_stable (s : MachineState) (z : Word) : Stable s (s.setPC z) :=
  ⟨Protect.refl _, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   by simp only [Hi,MachineState.getReg_setPC]⟩

private theorem writeSaltFirst_run {s : MachineState} {a b u y : Nat} (pc : At 2956 s) (c : Cursor a b u s)
    (src : s.getReg .x0 = bv y) (lim : y+328 ≤ 68719476736) (al : y%8=0) (aw : Space a 384) :
    Seg s 6 0 (fun t => At 2962 t ∧ Stable s t ∧ Cursor a b u t ∧
      t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x27 = s.getReg .x27) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 312) (x := 312) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 0) (x := 0) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 320) (x := 320) src rfl (by omega) al (by decide)
  have ok : linearOK s writeSaltFirst := by
    simp (disch := decide) only [writeSaltFirst,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,↓reduceIte]
    simp
  have frame : Protect s (seq s writeSaltFirst) := by
    intro p _ hi
    have ne0 := apart (i := 0) (d := 0) c.fast rfl aw (by decide) hi
    simp (disch := decide) only [seq,writeSaltFirst,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0]
  apply (straight pc writeSaltFirst_code ok).imp
  rintro _ ⟨ht,rfl⟩
  exact ⟨ht,⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨c.fast,c.slow,c.used⟩,rfl,rfl⟩

private theorem saltSpill_run {s : MachineState} {a b u : Nat} (pc : At 2963 s) (c : Cursor a b u s)
    (bw : Window b) :
    Seg s 5 0 (fun w => At 2968 w ∧ Stable s w ∧ w.getReg .x15 = bv a ∧
      w.getReg .x22 = bv (b+8) ∧ w.getReg .x23 = bv u + signExtend12 4032 ∧ w.getReg .x27 = s.getReg .x27) := by
  obtain ⟨lo,hi,al'⟩ := bw
  have ok2 := offset8 (i := 0) (x := 0) c.slow rfl (by omega) al' (by decide)
  have valid : linearOK s spill8 := by
    simp (disch := decide) only [spill8,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,ok2,↓reduceIte]
    simp
  apply (straight pc saltSpill_code valid).imp
  rintro _ ⟨pw,rfl⟩
  have st : Protect s (s.setMem (s.getReg .x22 + signExtend12 0) (s.getReg .x24)) :=
    store8 (x := 0) c.slow rfl (by omega) (by omega) _
  have sub : s.getReg .x23 + signExtend12 4032 = bv u + signExtend12 4032 := by rw [c.used]
  have add : s.getReg .x22 + signExtend12 8 = bv (b+8) := by
    rw [c.slow]; exact BitVec.ofNat_add_ofNat b 8
  exact ⟨pw,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,c.fast,add,sub,rfl⟩

private theorem saltEnd_run {s : MachineState} (pc : At 2968 s) :
    Seg s 1 0 (fun v => At 2969 v ∧ Stable s v ∧ v.getReg .x15 = s.getReg .x15 ∧
      v.getReg .x22 = s.getReg .x22 ∧ v.getReg .x23 = s.getReg .x23 + signExtend12 56 ∧
      v.getReg .x27 = s.getReg .x27) := by
  let v := execInstrBr s (.ADDI .x23 .x23 56)
  apply (ord pc (i := .ADDI .x23 .x23 56) rfl (by simp) (t := v) rfl rfl (by decide) rfl).imp
  rintro _ rfl
  exact ⟨pc_next pc (by decide),⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl⟩

theorem saltWords_run {s : MachineState} {a b u y : Nat} (pc : At 2956 s) (c : Cursor a b u s)
    (hu : u < 64) (src : s.getReg .x0 = bv y) (lim : y+328 ≤ 68719476736) (al : y%8=0)
    (aw : Space a 384) (bw : Window b) (k8 : s.getReg .x8 = 8#64) :
    Seg s (8+5*((u+56)/64)) 0 (fun v => At 2969 v ∧ Stable s v ∧
      Cursor a (b+8*((u+56)/64)) ((u+56)%64) v ∧ v.getReg .x27 = s.getReg .x27) := by
  rw [show 8+5*((u+56)/64) = 6+(2+5*((u+56)/64)) by omega]
  refine (writeSaltFirst_run pc c src lim al aw).bind (a := 2+5*((u+56)/64)) (b := 0) ?_
  rintro t ⟨ht,keep01,ct,x8_t,x27_1⟩
  have iff' : (t.getReg .x23).ult (t.getReg .x8) = true ↔ u+56 < 64 := by
    rw [BitVec.ult_iff_toNat_lt,ct.used,x8_t.trans k8]
    change u%18446744073709551616 < 8 ↔ _
    omega
  by_cases lt : u+56 < 64
  · rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
    let n := t.setPC (t.pc+signExtend13 24)
    have step : Seg t 1 0 (fun v => v=n) :=
      ord ht (i := .BLTU .x23 .x8 24) rfl (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide) rfl
    have hp : At 2968 n := by
      change (t.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,ht,show (signExtend13 24).toNat=24 by decide,two_pow_64]
    rw [show 2+5*0 = 1+1 by omega]
    refine step.bind (a := 1) (b := 0) ?_
    rintro _ rfl
    apply (saltEnd_run hp).imp
    rintro v ⟨pv,hv,fv,sv,uv,kv⟩
    refine ⟨pv,(keep01.trans (setPC_stable t _)).trans hv,
      ⟨fv.trans ct.fast, by simpa using sv.trans ct.slow, ?_⟩,kv.trans x27_1⟩
    rw [uv]; change t.getReg .x23 + signExtend12 56 = _
    rw [ct.used,show signExtend12 56 = bv 56 by decide]; exact BitVec.ofNat_add_ofNat _ _
  · rw [show (u+56)/64=1 by omega,show (u+56)%64=u+56-64 by omega]
    let n := t.setPC (t.pc+4)
    have step : Seg t 1 0 (fun v => v=n) :=
      ord ht (i := .BLTU .x23 .x8 24) rfl (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide) rfl
    have hp : At 2963 n := pc_next ht (by decide)
    rw [show 2+5*1 = 1+(5+1) by omega]
    refine step.bind (a := 5+1) (b := 0) ?_
    rintro _ rfl
    have cn : Cursor a b u n := ⟨ct.fast,ct.slow,ct.used⟩
    refine (saltSpill_run hp cn bw).bind (a := 1) (b := 0) ?_
    rintro w ⟨pw,hw,fw,sw,xw,kw⟩
    apply (saltEnd_run pw).imp
    rintro v ⟨pv,hv,fv,sv,uv,kv⟩
    refine ⟨pv,((keep01.trans (setPC_stable t _)).trans hw).trans hv,
      ⟨fv.trans fw, by simpa using sv.trans sw, ?_⟩,(kv.trans kw).trans x27_1⟩
    rw [uv,xw,BitVec.add_assoc,show signExtend12 4032 + signExtend12 56 = signExtend12 4088 by decide]
    conv_lhs => rw [show u=(u+56-64)+8 by omega]
    unfold bv
    rw [← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
      show BitVec.ofNat 64 8 + signExtend12 4088 = 0#64 by rfl,BitVec.add_zero]

def pairWords : List Instr := [
  .LD .x1 .x27 208, .SD .x15 .x1 8, .LD .x1 .x27 216,
  .SD .x15 .x1 16, .LD .x1 .x27 224, .SD .x15 .x1 24,
  .LD .x1 .x27 232, .SD .x15 .x1 32]
theorem pairWords_code : covers 2969 pairWords = true := by decide +kernel

theorem pairWords_run {s : MachineState} {a b u y : Nat} (pc : At 2969 s) (c : Cursor a b u s)
    (src : s.getReg .x27 = bv y) (lim : y+240 ≤ 68719476736) (al : y%8=0) (aw : Space a 384) :
    Seg s 8 0 (fun v => At 2977 v ∧ Stable s v ∧ Cursor a b u v) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 208) (x := 208) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 8) (x := 8) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 216) (x := 216) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 16) (x := 16) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd16 := offset8 (i := 224) (x := 224) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 24) (x := 24) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd24 := offset8 (i := 232) (x := 232) src rfl (by omega) al (by decide)
  have wr24 := offset8 (i := 32) (x := 32) c.fast rfl (by omega) aw.2.2 (by decide)
  have ok : linearOK s pairWords := by
    simp (disch := decide) only [pairWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,rd16,wr16,rd24,wr24,↓reduceIte]
    simp
  have frame : Protect s (seq s pairWords) := by
    intro p _ hi
    have ne0 := apart (i := 8) (d := 8) c.fast rfl aw (by decide) hi
    have ne8 := apart (i := 16) (d := 16) c.fast rfl aw (by decide) hi
    have ne16 := apart (i := 24) (d := 24) c.fast rfl aw (by decide) hi
    have ne24 := apart (i := 32) (d := 32) c.fast rfl aw (by decide) hi
    simp (disch := decide) only [seq,pairWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0,memFar _ _ ne8,memFar _ _ ne16,memFar _ _ ne24]
  apply (straight pc pairWords_code ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,c.fast,c.slow,c.used⟩

def nodeWords : List Instr := [
  .LD .x1 .x27 0, .SD .x15 .x1 40, .LD .x1 .x27 8,
  .SD .x15 .x1 48, .LD .x1 .x27 16, .SD .x15 .x1 56,
  .LD .x1 .x27 24, .SD .x15 .x1 64]
theorem nodeWords_code : covers 3083 nodeWords = true := by decide +kernel

theorem nodeWords_run {s : MachineState} {a b u y p : Nat} (pc : At p s) (cov : covers p nodeWords = true)
    (c : Cursor a b u s)
    (src : s.getReg .x27 = bv y) (lim : y+32 ≤ 68719476736) (al : y%8=0) (aw : Space a 384) :
    Seg s 8 0 (fun v => At (p+8) v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x27 = s.getReg .x27) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 0) (x := 0) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 40) (x := 40) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 8) (x := 8) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 48) (x := 48) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd16 := offset8 (i := 16) (x := 16) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 56) (x := 56) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd24 := offset8 (i := 24) (x := 24) src rfl (by omega) al (by decide)
  have wr24 := offset8 (i := 64) (x := 64) c.fast rfl (by omega) aw.2.2 (by decide)
  have ok : linearOK s nodeWords := by
    simp (disch := decide) only [nodeWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,rd16,wr16,rd24,wr24,↓reduceIte]
    simp
  have frame : Protect s (seq s nodeWords) := by
    intro p _ hi
    have ne0 := apart (i := 40) (d := 40) c.fast rfl aw (by decide) hi
    have ne8 := apart (i := 48) (d := 48) c.fast rfl aw (by decide) hi
    have ne16 := apart (i := 56) (d := 56) c.fast rfl aw (by decide) hi
    have ne24 := apart (i := 64) (d := 64) c.fast rfl aw (by decide) hi
    simp (disch := decide) only [seq,nodeWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0,memFar _ _ ne8,memFar _ _ ne16,memFar _ _ ne24]
  apply (straight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨c.fast,c.slow,c.used⟩,rfl⟩

end C19B.Op
