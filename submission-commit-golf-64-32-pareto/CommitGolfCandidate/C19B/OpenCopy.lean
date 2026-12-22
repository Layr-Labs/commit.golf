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

def writeSaltFirst : List Instr := [
  .LD .x1 .x0 312, .SD .x15 .x1 0, .ADDI .x15 .x15 8,
  .LD .x1 .x0 320, .SLLI .x1 .x1 8, .SRLI .x1 .x1 8,
  .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2, .ADDI .x2 .x23 56, .ADDI .x3 .x0 64]
theorem writeSaltFirst_code : covers 4919 writeSaltFirst = true := by decide +kernel
theorem saltSpill_code : covers 4930 spill = true := by decide +kernel

private theorem setPC_stable (s : MachineState) (z : Word) : Stable s (s.setPC z) :=
  ⟨Protect.refl _, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC⟩

private theorem writeSaltFirst_run {s : MachineState} {a b u y : Nat} (pc : At 4919 s) (c : Cursor a b u s)
    (src : s.getReg .x0 = bv y) (lim : y+328 ≤ 68719476736) (al : y%8=0) (aw : Window a) :
    Seg s 10 0 (fun t => At 4929 t ∧ Stable s t ∧ Cursor (a+8) b u t ∧
      t.getReg .x2 = bv (u+56) ∧ t.getReg .x3 = bv 64 ∧ t.getReg .x27 = s.getReg .x27) := by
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
  have f : s.getReg .x15 + signExtend12 8 = bv (a+8) := by
    rw [c.fast];exact BitVec.ofNat_add_ofNat a 8
  have unused : s.getReg .x23 + signExtend12 56 = bv (u+56) := by
    rw [c.used,show signExtend12 56 = bv 56 by decide]; exact BitVec.ofNat_add_ofNat _ _
  apply (straight pc writeSaltFirst_code ok).imp
  rintro _ ⟨ht,rfl⟩
  exact ⟨ht,⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨f,c.slow,c.used⟩,unused,rfl,rfl⟩

private theorem saltSpill_run {s : MachineState} {a b u : Nat} (pc : At 4930 s) (c : Cursor a b u s)
    (num : s.getReg .x2 = bv (u+56)) (ge : 64 ≤ u+56) (bw : Window b) :
    Seg s 5 0 (fun w => At 4935 w ∧ Stable s w ∧ w.getReg .x15 = bv a ∧
      w.getReg .x22 = bv (b+8) ∧ w.getReg .x2 = bv (u+56-64) ∧ w.getReg .x27 = s.getReg .x27) := by
  obtain ⟨lo,hi,al'⟩ := bw
  have ok2 := offset8 (i := 0) (x := 0) c.slow rfl (by omega) al' (by decide)
  have valid : linearOK s spill := by
    simp (disch := decide) only [spill,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,ok2,↓reduceIte]
    simp
  apply (straight pc saltSpill_code valid).imp
  rintro _ ⟨pw,rfl⟩
  have st : Protect s (s.setMem (s.getReg .x22 + signExtend12 0) (s.getReg .x24)) :=
    store8 (x := 0) c.slow rfl (by omega) (by omega) _
  have sub : s.getReg .x2 + signExtend12 4032 = bv (u+56-64) := by
    rw [num]
    conv_lhs => rw [show u+56=(u+56-64)+64 by omega]
    unfold bv
    rw [← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
      show BitVec.ofNat 64 64 + signExtend12 4032 = 0#64 by rfl,BitVec.add_zero]
  have add : s.getReg .x22 + signExtend12 8 = bv (b+8) := by
    rw [c.slow]; exact BitVec.ofNat_add_ofNat b 8
  exact ⟨pw,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,c.fast,add,sub,rfl⟩

private theorem saltEnd_run {s : MachineState} (pc : At 4935 s) :
    Seg s 1 0 (fun v => At 4936 v ∧ Stable s v ∧ v.getReg .x15 = s.getReg .x15 ∧
      v.getReg .x22 = s.getReg .x22 ∧ v.getReg .x23 = s.getReg .x2 ∧ v.getReg .x27 = s.getReg .x27) := by
  let v := execInstrBr s (.ADDI .x23 .x2 0)
  apply (ord pc (i := .ADDI .x23 .x2 0) rfl (by simp) (t := v) rfl rfl (by decide) rfl).imp
  rintro _ rfl
  refine ⟨pc_next pc (by decide),⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,?_,rfl⟩
  change s.getReg .x2 + 0#64 = _
  rw [BitVec.add_zero]

theorem saltWords_run {s : MachineState} {a b u y : Nat} (pc : At 4419 s) (c : Cursor a b u s)
    (hu : u < 64) (src : s.getReg .x0 = bv y) (lim : y+328 ≤ 68719476736) (al : y%8=0)
    (aw : Window a) (bw : Window b) :
    Seg s (14+5*((u+56)/64)) 0 (fun v => At 4424 v ∧ Stable s v ∧
      Cursor (a+8) (b+8*((u+56)/64)) ((u+56)%64) v ∧ v.getReg .x27 = s.getReg .x27) := by
  rw [show 14+5*((u+56)/64) = 1+(10+(2+5*((u+56)/64)+1)) by omega]
  refine (jump0 (q := 4919) (off := 2000) pc rfl rfl).bind (a := 10+(2+5*((u+56)/64)+1)) (b := 0) ?_
  rintro s1 ⟨p1,rfl⟩
  have keep0 : Stable s (s.setPC (s.pc + signExtend21 2000)) := setPC_stable s _
  have c1 : Cursor a b u (s.setPC (s.pc + signExtend21 2000)) := ⟨c.fast, c.slow, c.used⟩
  refine (writeSaltFirst_run p1 c1 src lim al aw).bind (a := 2+5*((u+56)/64)+1) (b := 0) ?_
  rintro t ⟨ht,keep1,ct,x2_t,x3_t,x27_1⟩
  have keep01 : Stable s t := keep0.trans keep1
  have iff' : (t.getReg .x2).ult (t.getReg .x3) = true ↔ u+56 < 64 := by
    rw [BitVec.ult_iff_toNat_lt,x2_t,x3_t]
    change (u+56)%18446744073709551616 < 64 ↔ _
    omega
  have tail_jmp : ∀ v b' u', At 4936 v → Stable s v → Cursor (a+8) b' u' v →
      v.getReg .x27 = s.getReg .x27 →
      Seg v 1 0 (fun w => At 4424 w ∧ Stable s w ∧ Cursor (a+8) b' u' w ∧
        w.getReg .x27 = s.getReg .x27) := by
    intro v b' u' pv sv cv kv
    apply (jump0 (q := 4424) (off := BitVec.ofNat 21 2095104) pv (by decide +kernel) (by decide +kernel)).imp
    rintro _ ⟨pw,rfl⟩
    have hpc : ∀ p, Stable s (v.setPC p) ∧ Cursor (a+8) b' u' (v.setPC p) ∧
        (v.setPC p).getReg .x27 = s.getReg .x27 :=
      fun p => ⟨sv.trans (setPC_stable v p), ⟨cv.fast, cv.slow, cv.used⟩, kv⟩
    exact ⟨pw, (hpc _).1, (hpc _).2.1, (hpc _).2.2⟩
  by_cases lt : u+56 < 64
  · rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
    let n := t.setPC (t.pc+signExtend13 24)
    have step : Seg t 1 0 (fun v => v=n) :=
      ord ht (i := .BLTU .x2 .x3 24) rfl (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide) rfl
    have hp : At 4935 n := by
      change (t.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,ht,show (signExtend13 24).toNat=24 by decide,two_pow_64]
    rw [show 2+5*0+1 = 1+(1+1) by omega]
    refine step.bind (a := 1+1) (b := 0) ?_
    rintro _ rfl
    refine (saltEnd_run hp).bind (a := 1) (b := 0) ?_
    rintro v ⟨pv,hv,fv,sv,uv,kv⟩
    exact tail_jmp v (b+8*0) (u+56) pv ((keep01.trans (setPC_stable t _)).trans hv)
      ⟨fv.trans ct.fast, by simpa using sv.trans ct.slow, uv.trans x2_t⟩
      (kv.trans x27_1)
  · rw [show (u+56)/64=1 by omega,show (u+56)%64=u+56-64 by omega]
    let n := t.setPC (t.pc+4)
    have step : Seg t 1 0 (fun v => v=n) :=
      ord ht (i := .BLTU .x2 .x3 24) rfl (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide) rfl
    have hp : At 4930 n := pc_next ht (by decide)
    rw [show 2+5*1+1 = 1+(5+(1+1)) by omega]
    refine step.bind (a := 5+(1+1)) (b := 0) ?_
    rintro _ rfl
    have cn : Cursor (a+8) b u n := ⟨ct.fast,ct.slow,ct.used⟩
    refine (saltSpill_run hp cn x2_t (by omega) bw).bind (a := 1+1) (b := 0) ?_
    rintro w ⟨pw,hw,fw,sw,xw,kw⟩
    refine (saltEnd_run pw).bind (a := 1) (b := 0) ?_
    rintro v ⟨pv,hv,fv,sv,uv,kv⟩
    exact tail_jmp v (b+8*1) (u+56-64) pv (((keep01.trans (setPC_stable t _)).trans hw).trans hv)
      ⟨fv.trans fw, by simpa using sv.trans sw, uv.trans xw⟩
      ((kv.trans kw).trans x27_1)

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
  exact ⟨pt,⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,f,c.slow,c.used⟩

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
  exact ⟨pt,⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨f,c.slow,c.used⟩,rfl⟩

end C19B.Op
