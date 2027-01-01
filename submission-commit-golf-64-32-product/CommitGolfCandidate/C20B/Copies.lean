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
  x6 : v.getReg .x6 = s.getReg .x6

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

theorem saltEvenTail_cut (o : Oracle) {s : MachineState} {a b u : Nat}
    (pc : At 3027 s) (c : Cursor a b u s) (aw : Window a) :
    FixedCut o s 5 5 0 (fun v => At 3047 v ∧ SaltEmitted s v a b u 1208 ∧
      v.getReg .x27 = s.getReg .x27) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 1208) (x := 1208) (show s.getReg .x0 = bv 0 from rfl) (by decide) (by decide) (by decide) (by decide)
  have wr0 := offset8 (i := 0) (x := 0) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 1216) (x := 1216) (show s.getReg .x0 = bv 0 from rfl) (by decide) (by decide) (by decide) (by decide)
  have ok1 : linearOK s saltEvenHead := by
    simp (disch := decide) only [saltEvenHead,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,↓reduceIte]
    simp
  have add0 : bv a + signExtend12 0 = bv a := by simpa using add_small a 0 (by decide)
  have add8 : bv a + signExtend12 8 = bv (a+8) := add_small a 8 (by decide)
  have r1208 : s.getReg .x0 + signExtend12 1208 = bv 1208 := by
    rw [show s.getReg .x0 = 0#64 from rfl]; decide
  have r1216 : s.getReg .x0 + signExtend12 1216 = bv 1216 := by
    rw [show s.getReg .x0 = 0#64 from rfl]; decide
  have sep : 1208 + 16 ≤ a := le_trans (by decide : 1208 + 16 ≤ proofBase) aw.1
  have d8 : bv 1216 ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have frame1 : Protect s (seq s saltEvenHead) := by
    intro p _ hi
    have ne0 : p ≠ s.getReg .x15 + signExtend12 0 :=
      fastNe (d := 0) (k := 0) c.fast (by simpa using aw) (by decide) (by decide) hi
    simp (disch := decide) only [seq,saltEvenHead,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0]
  refine (fixedStraight pc saltEvenHead_code ok1).bind (m := 2) (d := 2) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  let t := seq s saltEvenHead
  have st1 : Stable s t := ⟨frame1,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have tmem : t.mem = (s.setMem (bv a) (s.getMem (bv 1208))).mem := by
    simp (disch := decide) only [t,seq,saltEvenHead,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,memPC,memReg,
      c.fast,add0,r1208]
    rfl
  have tx2 : t.getReg .x2 = s.getMem (bv 1216) := by
    simp (disch := decide) only [t,seq,saltEvenHead,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,
      c.fast,add0,r1216,MachineState.getMem_setMem_ne d8]
  refine (fixedJump0 o (p := 3030) (q := 3046) (off := 64) pt (by decide +kernel)
    (by decide +kernel)).bind (m := 1) (d := 1) (r := 0) ?_
  rintro _ ⟨pw,rfl⟩
  let w := t.setPC (t.pc + signExtend21 64)
  have sw : Stable s w := st1.trans (setPC_stable_c t _)
  have w15 : w.getReg .x15 = bv a := MachineState.getReg_setPC.trans c.fast
  have wr8 := offset8 (i := 8) (x := 8) w15 rfl (by omega) aw.2.2 (by decide)
  have ok2 : linearOK w saltLast := by
    simp (disch := decide) only [saltLast,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,wr8,↓reduceIte]
    simp
  have frame2 : Protect w (seq w saltLast) := by
    intro p _ hi
    have ne8 : p ≠ w.getReg .x15 + signExtend12 8 :=
      fastNe (d := 0) (k := 8) w15 (by simpa using aw) (by decide) (by decide) hi
    simp (disch := decide) only [seq,saltLast,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne8]
  have vals : (seq w saltLast).mem = (storeSalt s a 1208).mem := by
    simp (disch := decide) only [seq,saltLast,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,memPC,memReg,
      w15,add8]
    change (w.setMem (bv (a+8)) (w.getReg .x2)).mem = (storeSalt s a 1208).mem
    have wx2 : w.getReg .x2 = s.getMem (bv 1216) := MachineState.getReg_setPC.trans tx2
    rw [wx2]
    funext x
    change (w.setMem (bv (a+8)) (s.getMem (bv 1216))).getMem x =
      ((s.setMem (bv a) (s.getMem (bv 1208))).setMem (bv (a+8)) (s.getMem (bv 1216))).getMem x
    by_cases hx : x = bv (a+8)
    · subst hx; rw [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne hx, MachineState.getMem_setMem_ne hx]
      exact congrFun tmem x
  apply (fixedStraight pw saltLast_code ok2).imp
  rintro _ ⟨pq,rfl⟩
  exact ⟨pq,
    ⟨⟨w15, MachineState.getReg_setPC.trans c.slow, MachineState.getReg_setPC.trans c.used⟩,
     sw.trans ⟨frame2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
     vals, MachineState.getReg_setPC, MachineState.getReg_setPC⟩,
    MachineState.getReg_setPC⟩

theorem saltOddTail_cut (o : Oracle) {s : MachineState} {a b u : Nat}
    (pc : At 3043 s) (c : Cursor a b u s) (aw : Window a) :
    FixedCut o s 4 4 0 (fun v => At 3047 v ∧ SaltEmitted s v a b u 1024 ∧
      v.getReg .x27 = s.getReg .x27) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 1024) (x := 1024) (show s.getReg .x0 = bv 0 from rfl) (by decide) (by decide) (by decide) (by decide)
  have wr0 := offset8 (i := 0) (x := 0) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 1032) (x := 1032) (show s.getReg .x0 = bv 0 from rfl) (by decide) (by decide) (by decide) (by decide)
  have wr8 := offset8 (i := 8) (x := 8) c.fast rfl (by omega) aw.2.2 (by decide)
  have ok : linearOK s saltOddAll := by
    simp (disch := decide) only [saltOddAll,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,↓reduceIte]
    simp
  have add0 : bv a + signExtend12 0 = bv a := by simpa using add_small a 0 (by decide)
  have add8 : bv a + signExtend12 8 = bv (a+8) := add_small a 8 (by decide)
  have r1024 : s.getReg .x0 + signExtend12 1024 = bv 1024 := by
    rw [show s.getReg .x0 = 0#64 from rfl]; decide
  have r1032 : s.getReg .x0 + signExtend12 1032 = bv 1032 := by
    rw [show s.getReg .x0 = 0#64 from rfl]; decide
  have sep : 1024 + 16 ≤ a := le_trans (by decide : 1024 + 16 ≤ proofBase) aw.1
  have d8 : bv 1032 ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have frame : Protect s (seq s saltOddAll) := by
    intro p _ hi
    have ne0 : p ≠ s.getReg .x15 + signExtend12 0 :=
      fastNe (d := 0) (k := 0) c.fast (by simpa using aw) (by decide) (by decide) hi
    have ne8 : p ≠ s.getReg .x15 + signExtend12 8 :=
      fastNe (d := 0) (k := 8) c.fast (by simpa using aw) (by decide) (by decide) hi
    simp (disch := decide) only [seq,saltOddAll,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0,memFar _ _ ne8]
  have vals : (seq s saltOddAll).mem = (storeSalt s a 1024).mem := by
    simp (disch := decide) only [seq,saltOddAll,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,memPC,memReg,
      c.fast,add0,add8,r1024,r1032,MachineState.getMem_setMem_ne d8,storeSalt]
    rfl
  apply (fixedStraight pc saltOddAll_code ok).imp
  rintro _ ⟨pq,rfl⟩
  exact ⟨pq,
    ⟨⟨c.fast,c.slow,c.used⟩,
     ⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
     vals, rfl, rfl⟩,
    rfl⟩

theorem SaltEmitted.below {s t : MachineState} {a b u y : Nat}
    (e : SaltEmitted s t a b u y) (x : Nat) :
    wordAt t x = wordAt (storeSalt s a y) x := by
  unfold wordAt MachineState.getMem
  rw [e.mem]

theorem pairWords_cut (o : Oracle) {s : MachineState} {e a b u y : Nat} (pc : At 3047 s) (c : Cursor e b u s)
    (src : s.getReg .x27 = bv y) (lim : y+64 ≤ 68719476736) (al : y%8=0) (aw : Window a)
    (ha : e+16 = a) (sep : y+64 ≤ a) :
    FixedCut o s 8 8 0 (fun v => At 3055 v ∧ Copied e s v a b u (y+32) 32 ∧
      v.getReg .x6 = s.getReg .x6 ∧ v.getReg .x27 = s.getReg .x27) := by
  have big := aw.2.1
  have ea : e%8=0 := by have := aw.2.2; omega
  have rd0 := offset8 (i := 32) (x := 32) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 16) (x := 16) c.fast rfl (by omega) ea (by decide)
  have rd8 := offset8 (i := 40) (x := 40) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 24) (x := 24) c.fast rfl (by omega) ea (by decide)
  have rd16 := offset8 (i := 48) (x := 48) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 32) (x := 32) c.fast rfl (by omega) ea (by decide)
  have rd24 := offset8 (i := 56) (x := 56) src rfl (by omega) al (by decide)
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
  have off32 (w : Nat) : bv w + signExtend12 32 = bv (w+32) := add_small _ 32 (by decide)
  have off40 (w : Nat) : bv w + signExtend12 40 = bv (w+40) := add_small _ 40 (by decide)
  have off48 (w : Nat) : bv w + signExtend12 48 = bv (w+48) := add_small _ 48 (by decide)
  have off56 (w : Nat) : bv w + signExtend12 56 = bv (w+56) := add_small _ 56 (by decide)
  have d0 : bv (y+40) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d1 : bv (y+48) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d2 : bv (y+48) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d3 : bv (y+56) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d4 : bv (y+56) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d5 : bv (y+56) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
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
      to0,to8,to16,to24,off32,off40,off48,off56,
      memFar _ _ (neq_out (k := 0) hq bound (by decide)),
      memFar _ _ (neq_out (k := 8) hq bound (by decide)),
      memFar _ _ (neq_out (k := 16) hq bound (by decide)),
      memFar _ _ (neq_out (k := 24) hq bound (by decide))]
  apply (fixedStraight pc pairWords_code ok).imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,⟨⟨(fun q _ hi => frame q (Or.inl (hi.trans_le aw.1))),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,⟨c.fast,c.slow,c.used⟩,frame,?_⟩,rfl,rfl⟩
  intro k hk
  have lt : k < 4 := by omega
  interval_cases k <;>
    simp (disch := decide) only [wordAt,seq,pairWords,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,c.fast,src,
      to0,to8,to16,to24,off32,off40,off48,off56,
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

theorem nodeWordsAt_cut (o : Oracle) {s : MachineState} {e a b u y p : Nat} (pc : At p s)
    (cov : covers p (nodeWordsAt y) = true) (c : Cursor e b u s)
    (hy : y+24 < 2048) (al : y%8=0) (aw : Window a)
    (ha : e+48 = a) (sep : y+32 ≤ a) :
    FixedCut o s 8 8 0 (fun v => At (p+8) v ∧ Copied e s v a b u (y+0) 32) := by
  have big := aw.2.1
  have ea : e%8=0 := by have := aw.2.2; omega
  have z0 : s.getReg .x0 = bv 0 := rfl
  have rd0 := offset8 (i := BitVec.ofNat 12 y) (x := y) z0 (smallOff (by omega)) (by omega) (by decide) al
  have wr0 := offset8 (i := 48) (x := 48) c.fast rfl (by omega) ea (by decide)
  have rd8 := offset8 (i := BitVec.ofNat 12 (y+8)) (x := y+8) z0 (smallOff (by omega)) (by omega) (by decide) (by omega)
  have wr8 := offset8 (i := 56) (x := 56) c.fast rfl (by omega) ea (by decide)
  have rd16 := offset8 (i := BitVec.ofNat 12 (y+16)) (x := y+16) z0 (smallOff (by omega)) (by omega) (by decide) (by omega)
  have wr16 := offset8 (i := 64) (x := 64) c.fast rfl (by omega) ea (by decide)
  have rd24 := offset8 (i := BitVec.ofNat 12 (y+24)) (x := y+24) z0 (smallOff (by omega)) (by omega) (by decide) (by omega)
  have wr24 := offset8 (i := 72) (x := 72) c.fast rfl (by omega) ea (by decide)
  have ok : linearOK s (nodeWordsAt y) := by
    simp (disch := decide) only [nodeWordsAt,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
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
  have off0 : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 y) = bv (y+0) := by
    rw [smallOff (by omega),show s.getReg .x0 = 0#64 from rfl,BitVec.zero_add,Nat.add_zero]
  have off8 : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (y+8)) = bv (y+8) := by
    rw [smallOff (by omega),show s.getReg .x0 = 0#64 from rfl,BitVec.zero_add]
  have off16 : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (y+16)) = bv (y+16) := by
    rw [smallOff (by omega),show s.getReg .x0 = 0#64 from rfl,BitVec.zero_add]
  have off24 : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (y+24)) = bv (y+24) := by
    rw [smallOff (by omega),show s.getReg .x0 = 0#64 from rfl,BitVec.zero_add]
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
  have frame : Away s (seq s (nodeWordsAt y)) a 32 := by
    intro q hq
    simp (disch := decide) only [seq,nodeWordsAt,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,c.fast,
      to0,to8,to16,to24,off0,off8,off16,off24,
      memFar _ _ (neq_out (k := 0) hq bound (by decide)),
      memFar _ _ (neq_out (k := 8) hq bound (by decide)),
      memFar _ _ (neq_out (k := 16) hq bound (by decide)),
      memFar _ _ (neq_out (k := 24) hq bound (by decide))]
  apply (fixedStraight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,⟨(fun q _ hi => frame q (Or.inl (hi.trans_le aw.1))),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,⟨c.fast,c.slow,c.used⟩,frame,?_⟩
  intro k hk
  have lt : k < 4 := by omega
  interval_cases k <;>
    simp (disch := decide) only [wordAt,seq,nodeWordsAt,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,c.fast,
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
