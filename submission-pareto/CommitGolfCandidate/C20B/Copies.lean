import CommitGolfCandidate.C20B.Full

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent.C8
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


def storeSalt (s : MachineState) (a y : Nat) : MachineState :=
  (s.setMem (bv a) (s.getMem (bv y))).setMem (bv (a+8)) (s.getMem (bv (y+8)))

structure SaltEmitted (s v : MachineState) (a b u y : Nat) : Prop where
  cursor : Cursor a b u v
  stable : Stable s v
  mem : v.mem = (storeSalt s a y).mem
  carry : v.getReg .x24 = s.getReg .x24

private theorem setPC_stable_c (s : MachineState) (z : Word) : Stable s (s.setPC z) :=
  ⟨Protect.refl _, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   by simp only [Hi,MachineState.getReg_setPC]⟩

private theorem fixedJump0 (o : Oracle) {s : MachineState} {p q : Nat} {off : BitVec 21}
    (pc : At p s) (op : atWord p = some (.JAL .x0 off))
    (dest : (bv (4096 + 4*p) + signExtend21 off).toNat = 4096 + 4*q) :
    FixedCut o s 1 1 0 (fun t => At q t ∧ t = s.setPC (s.pc + signExtend21 off)) := by
  apply (fixedOrd (o := o) pc op (by simp) (t := s.setPC (s.pc + signExtend21 off)) (by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg])).imp
  rintro _ rfl
  refine ⟨?_, rfl⟩
  unfold At at pc ⊢
  have hpc : s.pc = bv (4096 + 4*p) := by
    apply BitVec.eq_of_toNat_eq
    rw [pc, bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change (s.pc + signExtend21 off).toNat = 4096 + 4*q
  rw [hpc, dest]

theorem SaltEmitted.below {s t : MachineState} {a b u y : Nat}
    (e : SaltEmitted s t a b u y) (x : Nat) :
    wordAt t x = wordAt (storeSalt s a y) x := by
  unfold wordAt MachineState.getMem
  rw [e.mem]

theorem pairWords_cut (o : Oracle) {s : MachineState} {e a b u y : Nat} (pc : At 2969 s) (c : Cursor e b u s)
    (src : s.getReg .x27 = bv y) (lim : y+32 ≤ 68719476736) (al : y%8=0) (aw : Window a)
    (ha : e+16 = a) (sep : y+32 ≤ a) :
    FixedCut o s 8 8 0 (fun v => At 2977 v ∧ Copied e s v a b u (y+0) 32) := by
  have big := aw.2.1
  have ea : e%8=0 := by have := aw.2.2; omega
  have rd0 := offset8 (i := 0) (x := 0) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 16) (x := 16) c.fast rfl (by omega) ea (by decide)
  have rd8 := offset8 (i := 8) (x := 8) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 24) (x := 24) c.fast rfl (by omega) ea (by decide)
  have rd16 := offset8 (i := 16) (x := 16) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 32) (x := 32) c.fast rfl (by omega) ea (by decide)
  have rd24 := offset8 (i := 24) (x := 24) src rfl (by omega) al (by decide)
  have wr24 := offset8 (i := 40) (x := 40) c.fast rfl (by omega) ea (by decide)
  have ok : linearOK s pairWords := by
    simp (disch := decide) only [pairWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,rd16,wr16,rd24,wr24,↓reduceIte]
    simp
  have bound : a+32 < 2^64 := by omega
  have to0 : bv e + signExtend12 16 = bv (a+0) := by
    exact (add_small e 16 (by decide)).trans (congrArg bv (by omega))
  have to8 : bv e + signExtend12 24 = bv (a+8) := by
    exact (add_small e 24 (by decide)).trans (congrArg bv (by omega))
  have to16 : bv e + signExtend12 32 = bv (a+16) := by
    exact (add_small e 32 (by decide)).trans (congrArg bv (by omega))
  have to24 : bv e + signExtend12 40 = bv (a+24) := by
    exact (add_small e 40 (by decide)).trans (congrArg bv (by omega))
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
  have frame : Away s (seq s pairWords) a 32 := by
    intro q hq
    simp (disch := decide) only [seq,pairWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,c.fast,src,
      to0,to8,to16,to24,off0,off8,off16,off24,
      memFar _ _ (neq_out (k := 0) hq bound (by decide)),
      memFar _ _ (neq_out (k := 8) hq bound (by decide)),
      memFar _ _ (neq_out (k := 16) hq bound (by decide)),
      memFar _ _ (neq_out (k := 24) hq bound (by decide))]
  apply (fixedStraight pc pairWords_code ok).imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,⟨(fun q _ hi => frame q (Or.inl (hi.trans_le aw.1))),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,⟨c.fast,c.slow,c.used⟩,frame,?_⟩
  intro k hk
  have lt : k < 4 := by omega
  interval_cases k <;>
    simp (disch := decide) only [wordAt,seq,pairWords,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,c.fast,src,
      to0,to8,to16,to24,off0,off8,off16,off24,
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

theorem nodeWords_cut (o : Oracle) {s : MachineState} {e a b u y p : Nat} (pc : At p s)
    (cov : covers p nodeWords = true) (c : Cursor e b u s)
    (src : s.getReg .x27 = bv y) (lim : y+32 ≤ 68719476736) (al : y%8=0) (aw : Window a)
    (ha : e+48 = a) (sep : y+32 ≤ a) :
    FixedCut o s 8 8 0 (fun v => At (p+8) v ∧ Copied e s v a b u (y+0) 32 ∧
      v.getReg .x27 = s.getReg .x27) := by
  have big := aw.2.1
  have ea : e%8=0 := by have := aw.2.2; omega
  have rd0 := offset8 (i := 0) (x := 0) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 48) (x := 48) c.fast rfl (by omega) ea (by decide)
  have rd8 := offset8 (i := 8) (x := 8) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 56) (x := 56) c.fast rfl (by omega) ea (by decide)
  have rd16 := offset8 (i := 16) (x := 16) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 64) (x := 64) c.fast rfl (by omega) ea (by decide)
  have rd24 := offset8 (i := 24) (x := 24) src rfl (by omega) al (by decide)
  have wr24 := offset8 (i := 72) (x := 72) c.fast rfl (by omega) ea (by decide)
  have ok : linearOK s nodeWords := by
    simp (disch := decide) only [nodeWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,rd16,wr16,rd24,wr24,↓reduceIte]
    simp
  have bound : a+32 < 2^64 := by omega
  have to0 : bv e + signExtend12 48 = bv (a+0) := by
    exact (add_small e 48 (by decide)).trans (congrArg bv (by omega))
  have to8 : bv e + signExtend12 56 = bv (a+8) := by
    exact (add_small e 56 (by decide)).trans (congrArg bv (by omega))
  have to16 : bv e + signExtend12 64 = bv (a+16) := by
    exact (add_small e 64 (by decide)).trans (congrArg bv (by omega))
  have to24 : bv e + signExtend12 72 = bv (a+24) := by
    exact (add_small e 72 (by decide)).trans (congrArg bv (by omega))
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
      to0,to8,to16,to24,off0,off8,off16,off24,
      memFar _ _ (neq_out (k := 0) hq bound (by decide)),
      memFar _ _ (neq_out (k := 8) hq bound (by decide)),
      memFar _ _ (neq_out (k := 16) hq bound (by decide)),
      memFar _ _ (neq_out (k := 24) hq bound (by decide))]
  apply (fixedStraight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,⟨⟨(fun q _ hi => frame q (Or.inl (hi.trans_le aw.1))),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,⟨c.fast,c.slow,c.used⟩,frame,?_⟩,rfl⟩
  intro k hk
  have lt : k < 4 := by omega
  interval_cases k <;>
    simp (disch := decide) only [wordAt,seq,nodeWords,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,c.fast,src,
      to0,to8,to16,to24,off0,off8,off16,off24,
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
