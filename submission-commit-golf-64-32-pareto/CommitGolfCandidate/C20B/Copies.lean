import CommitGolfCandidate.C20B.Full

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem saltWords_cut (o : Oracle) {s : MachineState} {a b u y : Nat} (pc : At 4352 s) (c : Cursor a b u s)
    (src : s.getReg .x0 = bv y) (lim : y+328 ≤ 68719476736) (al : y%8=0) (aw : Space a 48)
    (sep : y+328 ≤ a) :
    FixedCut o s 4 4 0 (fun v => At 4356 v ∧ v.getReg .x15 = bv a ∧
      Copied s (shiftF 16 v) a b u (y+312) 16 ∧ v.getReg .x27 = s.getReg .x27) := by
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
  have frame : Away s (shiftF 16 (seq s saltWords)) a 16 := by
    intro q hq
    change (seq s saltWords).mem q = s.mem q
    simp (disch := decide) only [seq,saltWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,c.fast,src,
      off0,off8,off312,off320,
      memFar _ _ (neq_out (k := 0) hq bound (by decide)),
      memFar _ _ (neq_out (k := 8) hq bound (by decide))]
  have f : (shiftF 16 (seq s saltWords)).getReg .x15 = bv (a+16) := by
    rw [shiftF_x15]; change s.getReg .x15 + bv 16 = _; rw [c.fast]; exact BitVec.ofNat_add_ofNat a 16
  apply (fixedStraight pc saltWords_code ok).imp
  rintro _ ⟨pt,rfl⟩
  have st : Stable s (seq s saltWords) :=
    ⟨(fun q _ hi => frame q (Or.inl (hi.trans_le aw.1))),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨pt,c.fast,⟨st.shiftF_right 16,(shiftF_reg 16 _ (by decide)).trans rfl,
    ⟨f,(shiftF_reg 16 _ (by decide)).trans c.slow,(shiftF_reg 16 _ (by decide)).trans c.used⟩,frame,?_⟩,rfl⟩
  intro k hk
  have lt : k < 2 := by omega
  interval_cases k <;>
    simp (disch := decide) only [wordAt,shiftF,seq,saltWords,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,c.fast,src,
      off0,off8,off312,off320,
      Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne d0,
      MachineState.getMem_setMem_ne d1]

theorem pairWords_cut (o : Oracle) {s : MachineState} {a0 b u y : Nat} (pc : At 4356 s)
    (f0 : s.getReg .x15 = bv a0) (c : Cursor (a0+16) b u (shiftF 16 s))
    (src : s.getReg .x27 = bv y) (lim : y+232 ≤ 68719476736) (al : y%8=0) (aw : Space a0 48)
    (sep : y+232 ≤ a0+16) :
    FixedCut o s 9 9 0 (fun v => At 4365 v ∧ Copied (shiftF 16 s) v (a0+16) b u (y+200) 32) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 200) (x := 200) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 16) (x := 16) f0 rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 208) (x := 208) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 24) (x := 24) f0 rfl (by omega) aw.2.2 (by decide)
  have rd16 := offset8 (i := 216) (x := 216) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 32) (x := 32) f0 rfl (by omega) aw.2.2 (by decide)
  have rd24 := offset8 (i := 224) (x := 224) src rfl (by omega) al (by decide)
  have wr24 := offset8 (i := 40) (x := 40) f0 rfl (by omega) aw.2.2 (by decide)
  have ok : linearOK s pairWords := by
    simp (disch := decide) only [pairWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,rd16,wr16,rd24,wr24,↓reduceIte]
    simp
  have bound : (a0+16)+32 < 2^64 := by omega
  have off16 (w : Nat) : bv w + signExtend12 16 = bv (w+16) := add_small _ 16 (by decide)
  have off24 (w : Nat) : bv w + signExtend12 24 = bv (w+24) := add_small _ 24 (by decide)
  have off32 (w : Nat) : bv w + signExtend12 32 = bv (w+32) := add_small _ 32 (by decide)
  have off40 (w : Nat) : bv w + signExtend12 40 = bv (w+40) := add_small _ 40 (by decide)
  have off200 (w : Nat) : bv w + signExtend12 200 = bv (w+200) := add_small _ 200 (by decide)
  have off208 (w : Nat) : bv w + signExtend12 208 = bv (w+208) := add_small _ 208 (by decide)
  have off216 (w : Nat) : bv w + signExtend12 216 = bv (w+216) := add_small _ 216 (by decide)
  have off224 (w : Nat) : bv w + signExtend12 224 = bv (w+224) := add_small _ 224 (by decide)
  have d0 : bv (y+208) ≠ bv (a0+16) := address_ne (by omega) (by omega) (by omega)
  have d1 : bv (y+216) ≠ bv (a0+16) := address_ne (by omega) (by omega) (by omega)
  have d2 : bv (y+216) ≠ bv (a0+24) := address_ne (by omega) (by omega) (by omega)
  have d3 : bv (y+224) ≠ bv (a0+16) := address_ne (by omega) (by omega) (by omega)
  have d4 : bv (y+224) ≠ bv (a0+24) := address_ne (by omega) (by omega) (by omega)
  have d5 : bv (y+224) ≠ bv (a0+32) := address_ne (by omega) (by omega) (by omega)
  have d6 : bv (a0+16) ≠ bv (a0+24) := address_ne (by omega) (by omega) (by omega)
  have d7 : bv (a0+16) ≠ bv (a0+32) := address_ne (by omega) (by omega) (by omega)
  have d8 : bv (a0+24) ≠ bv (a0+32) := address_ne (by omega) (by omega) (by omega)
  have d9 : bv (a0+16) ≠ bv (a0+40) := address_ne (by omega) (by omega) (by omega)
  have d10 : bv (a0+24) ≠ bv (a0+40) := address_ne (by omega) (by omega) (by omega)
  have d11 : bv (a0+32) ≠ bv (a0+40) := address_ne (by omega) (by omega) (by omega)
  have frame : Away (shiftF 16 s) (seq s pairWords) (a0+16) 32 := by
    intro q hq
    have nq0 : q ≠ bv (a0+16) := by
      simpa [Nat.add_assoc] using neq_out (a := a0+16) (n := 32) (k := 0) hq bound (by decide)
    have nq8 : q ≠ bv (a0+24) := by
      simpa [Nat.add_assoc] using neq_out (a := a0+16) (n := 32) (k := 8) hq bound (by decide)
    have nq16 : q ≠ bv (a0+32) := by
      simpa [Nat.add_assoc] using neq_out (a := a0+16) (n := 32) (k := 16) hq bound (by decide)
    have nq24 : q ≠ bv (a0+40) := by
      simpa [Nat.add_assoc] using neq_out (a := a0+16) (n := 32) (k := 24) hq bound (by decide)
    change (seq s pairWords).mem q = s.mem q
    simp (disch := decide) only [seq,pairWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,f0,src,
      off16,off24,off32,off40,off200,off208,off216,off224,
      memFar _ _ nq0, memFar _ _ nq8, memFar _ _ nq16, memFar _ _ nq24]
  have f : s.getReg .x15 + signExtend12 48 = bv ((a0+16)+32) := by
    rw [f0, show (a0+16)+32 = a0+48 by omega]; exact BitVec.ofNat_add_ofNat a0 48
  apply (fixedStraight pc pairWords_code ok).imp
  rintro _ ⟨pt,rfl⟩
  have st0 : Stable s (seq s pairWords) :=
    ⟨(fun q _ hi => frame q (Or.inl (hi.trans_le (by have := aw.1; omega)))),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨pt,st0.shiftF_left 16,
    (show (seq s pairWords).getReg .x24 = s.getReg .x24 from rfl).trans (shiftF_reg 16 s (r := .x24) (by decide)).symm,
    ⟨(show (seq s pairWords).getReg .x15 = s.getReg .x15 + signExtend12 48 from rfl).trans f,
     (show (seq s pairWords).getReg .x22 = s.getReg .x22 from rfl).trans ((shiftF_reg 16 s (r := .x22) (by decide)).symm.trans c.slow),
     (show (seq s pairWords).getReg .x23 = s.getReg .x23 from rfl).trans ((shiftF_reg 16 s (r := .x23) (by decide)).symm.trans c.used)⟩,
    frame,?_⟩
  intro k hk
  have lt : k < 4 := by omega
  interval_cases k <;>
    simp (disch := decide) only [wordAt,shiftF,seq,pairWords,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,f0,src,
      off16,off24,off32,off40,off200,off208,off216,off224,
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
    FixedCut o s 9 9 0 (fun v => At (p+9) v ∧ Copied s v a b u (y+0) 32 ∧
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
  refine ⟨pt,⟨⟨(fun q _ hi => frame q (Or.inl (hi.trans_le aw.1))),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,⟨f,c.slow,c.used⟩,frame,?_⟩,rfl⟩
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
