import CommitGolfCandidate.C20B.Full

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem saltWords_cut (o : Oracle) {s : MachineState} {a b u y : Nat} (pc : At 4418 s) (c : Cursor a b u s)
    (src : s.getReg .x0 = bv y) (lim : y+328 ≤ 68719476736) (al : y%8=0) (aw : Window a)
    (sep : y+328 ≤ a) :
    FixedCut o s 5 5 0 (fun v => At 4423 v ∧ Copied s v a b u (y+312) 16) := by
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
  have bound : a+16 < 2^64 := by omega
  have off0 (w : Nat) : bv w + signExtend12 0 = bv (w+0) := add_small _ 0 (by decide)
  have off8 (w : Nat) : bv w + signExtend12 8 = bv (w+8) := add_small _ 8 (by decide)
  have off312 (w : Nat) : bv w + signExtend12 312 = bv (w+312) := add_small _ 312 (by decide)
  have off320 (w : Nat) : bv w + signExtend12 320 = bv (w+320) := add_small _ 320 (by decide)
  have d0 : bv (y+320) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d1 : bv (a+0) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have frame : Away s (seq s saltWords) a 16 := by
    intro q hq
    simp (disch := decide) only [seq,saltWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,c.fast,src,
      off0,off8,off312,off320,
      memFar _ _ (neq_out (k := 0) hq bound (by decide)),
      memFar _ _ (neq_out (k := 8) hq bound (by decide))]
  have f : s.getReg .x15 + signExtend12 16 = bv (a+16) := by
    rw [c.fast];exact BitVec.ofNat_add_ofNat a 16
  apply (fixedStraight pc saltWords_code ok).imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,⟨(fun q _ hi => frame q (Or.inl (hi.trans_le aw.1))),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,⟨f,c.slow,c.used⟩,frame,?_⟩
  intro k hk
  have lt : k < 2 := by omega
  interval_cases k <;>
    simp (disch := decide) only [wordAt,seq,saltWords,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,c.fast,src,
      off0,off8,off312,off320,
      Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne d0,
      MachineState.getMem_setMem_ne d1]

theorem pairWords_cut (o : Oracle) {s : MachineState} {a b u y : Nat} (pc : At 4427 s) (c : Cursor a b u s)
    (src : s.getReg .x27 = bv y) (lim : y+200 ≤ 68719476736) (al : y%8=0) (aw : Window a)
    (sep : y+200 ≤ a) :
    FixedCut o s 9 9 0 (fun v => At 4436 v ∧ Copied s v a b u (y+168) 32) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 168) (x := 168) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 0) (x := 0) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 176) (x := 176) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 8) (x := 8) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd16 := offset8 (i := 184) (x := 184) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 16) (x := 16) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd24 := offset8 (i := 192) (x := 192) src rfl (by omega) al (by decide)
  have wr24 := offset8 (i := 24) (x := 24) c.fast rfl (by omega) aw.2.2 (by decide)
  have ok : linearOK s pairWords := by
    simp (disch := decide) only [pairWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,rd16,wr16,rd24,wr24,↓reduceIte]
    simp
  have bound : a+32 < 2^64 := by omega
  have off0 (w : Nat) : bv w + signExtend12 0 = bv (w+0) := add_small _ 0 (by decide)
  have off8 (w : Nat) : bv w + signExtend12 8 = bv (w+8) := add_small _ 8 (by decide)
  have off16 (w : Nat) : bv w + signExtend12 16 = bv (w+16) := add_small _ 16 (by decide)
  have off24 (w : Nat) : bv w + signExtend12 24 = bv (w+24) := add_small _ 24 (by decide)
  have off168 (w : Nat) : bv w + signExtend12 168 = bv (w+168) := add_small _ 168 (by decide)
  have off176 (w : Nat) : bv w + signExtend12 176 = bv (w+176) := add_small _ 176 (by decide)
  have off184 (w : Nat) : bv w + signExtend12 184 = bv (w+184) := add_small _ 184 (by decide)
  have off192 (w : Nat) : bv w + signExtend12 192 = bv (w+192) := add_small _ 192 (by decide)
  have d0 : bv (y+176) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d1 : bv (y+184) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d2 : bv (y+184) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d3 : bv (y+192) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d4 : bv (y+192) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d5 : bv (y+192) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d6 : bv (a+0) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d7 : bv (a+0) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d8 : bv (a+8) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d9 : bv (a+0) ≠ bv (a+24) := address_ne (by omega) (by omega) (by omega)
  have d10 : bv (a+8) ≠ bv (a+24) := address_ne (by omega) (by omega) (by omega)
  have d11 : bv (a+16) ≠ bv (a+24) := address_ne (by omega) (by omega) (by omega)
  have frame : Away s (seq s pairWords) a 32 := by
    intro q hq
    simp (disch := decide) only [seq,pairWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,c.fast,src,
      off0,off8,off16,off24,off168,off176,off184,off192,
      memFar _ _ (neq_out (k := 0) hq bound (by decide)),
      memFar _ _ (neq_out (k := 8) hq bound (by decide)),
      memFar _ _ (neq_out (k := 16) hq bound (by decide)),
      memFar _ _ (neq_out (k := 24) hq bound (by decide))]
  have f : s.getReg .x15 + signExtend12 32 = bv (a+32) := by
    rw [c.fast];exact BitVec.ofNat_add_ofNat a 32
  apply (fixedStraight pc pairWords_code ok).imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,⟨(fun q _ hi => frame q (Or.inl (hi.trans_le aw.1))),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,⟨f,c.slow,c.used⟩,frame,?_⟩
  intro k hk
  have lt : k < 4 := by omega
  interval_cases k <;>
    simp (disch := decide) only [wordAt,seq,pairWords,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,c.fast,src,
      off0,off8,off16,off24,off168,off176,off184,off192,
      Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne d0,
      MachineState.getMem_setMem_ne d1,
      MachineState.getMem_setMem_ne d2,
      MachineState.getMem_setMem_ne d3,
      MachineState.getMem_setMem_ne d4,
      MachineState.getMem_setMem_ne d5,
      MachineState.getMem_setMem_ne d6,
      MachineState.getMem_setMem_ne d7,
      MachineState.getMem_setMem_ne d8,
      MachineState.getMem_setMem_ne d9,
      MachineState.getMem_setMem_ne d10,
      MachineState.getMem_setMem_ne d11]

theorem nodeWords_cut (o : Oracle) {s : MachineState} {a b u y p : Nat} (pc : At p s)
    (cov : covers p nodeWords = true) (c : Cursor a b u s)
    (src : s.getReg .x27 = bv y) (lim : y+32 ≤ 68719476736) (al : y%8=0) (aw : Window a)
    (sep : y+32 ≤ a) :
    FixedCut o s 9 9 0 (fun v => At (p+9) v ∧ Copied s v a b u (y+0) 32) := by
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
  have bound : a+32 < 2^64 := by omega
  have off0 (w : Nat) : bv w + signExtend12 0 = bv (w+0) := add_small _ 0 (by decide)
  have off8 (w : Nat) : bv w + signExtend12 8 = bv (w+8) := add_small _ 8 (by decide)
  have off16 (w : Nat) : bv w + signExtend12 16 = bv (w+16) := add_small _ 16 (by decide)
  have off24 (w : Nat) : bv w + signExtend12 24 = bv (w+24) := add_small _ 24 (by decide)
  have d0 : bv (y+8) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d1 : bv (y+16) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d2 : bv (y+16) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d3 : bv (y+24) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d4 : bv (y+24) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d5 : bv (y+24) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d6 : bv (a+0) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d7 : bv (a+0) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d8 : bv (a+8) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d9 : bv (a+0) ≠ bv (a+24) := address_ne (by omega) (by omega) (by omega)
  have d10 : bv (a+8) ≠ bv (a+24) := address_ne (by omega) (by omega) (by omega)
  have d11 : bv (a+16) ≠ bv (a+24) := address_ne (by omega) (by omega) (by omega)
  have frame : Away s (seq s nodeWords) a 32 := by
    intro q hq
    simp (disch := decide) only [seq,nodeWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,c.fast,src,
      off0,off8,off16,off24,
      memFar _ _ (neq_out (k := 0) hq bound (by decide)),
      memFar _ _ (neq_out (k := 8) hq bound (by decide)),
      memFar _ _ (neq_out (k := 16) hq bound (by decide)),
      memFar _ _ (neq_out (k := 24) hq bound (by decide))]
  have f : s.getReg .x15 + signExtend12 32 = bv (a+32) := by
    rw [c.fast];exact BitVec.ofNat_add_ofNat a 32
  apply (fixedStraight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,⟨(fun q _ hi => frame q (Or.inl (hi.trans_le aw.1))),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,⟨f,c.slow,c.used⟩,frame,?_⟩
  intro k hk
  have lt : k < 4 := by omega
  interval_cases k <;>
    simp (disch := decide) only [wordAt,seq,nodeWords,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,c.fast,src,
      off0,off8,off16,off24,
      Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne d0,
      MachineState.getMem_setMem_ne d1,
      MachineState.getMem_setMem_ne d2,
      MachineState.getMem_setMem_ne d3,
      MachineState.getMem_setMem_ne d4,
      MachineState.getMem_setMem_ne d5,
      MachineState.getMem_setMem_ne d6,
      MachineState.getMem_setMem_ne d7,
      MachineState.getMem_setMem_ne d8,
      MachineState.getMem_setMem_ne d9,
      MachineState.getMem_setMem_ne d10,
      MachineState.getMem_setMem_ne d11]

end C20B
