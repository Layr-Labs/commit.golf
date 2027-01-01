import CommitGolfCandidate.C19B.OpenPair

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Graft record head, second part (words 2958..2968): one forward permutation of the counter block
at 336 into 128, the residue branch selecting the 16-byte salt window (`16 r` or `200` for `r = 0`),
the salt copy into the record and the row address of the mate leaf `i ^ 1`. -/

theorem permAt {s : MachineState} {p : Nat} (pc : At p s) (op : atWord p = some .ECALL)
    (tag : s.getReg .x5 = 0) (source : s.getReg .x10 = 336)
    (bytes : s.getReg .x11 = 200) (dst : s.getReg .x12 = 128) (kind : s.getReg .x13 = 1) :
    Seg s 8 1 (fun v => At (p+1) v ∧ SameRegs s v) := by
  refine ask pc op tag (by rw [dst]; decide) ?_
  have src : (s.getReg .x10).toNat = 336 := by rw [source]; rfl
  have kind' : (s.getReg .x13).toNat = 1 := by rw [kind];rfl
  have bytes' : (s.getReg .x11).toNat = 200 := by rw [bytes];rfl
  have dst' : (s.getReg .x12).toNat = 128 := by rw [dst];rfl
  simp [oracleInput,kind',bytes',src,dst',rangeValid,MEMORY_BYTES,
    PERMUTATION_WIDTH,oracleCycles,PERMUTATION_CYCLES]

def saltSel : List Instr := [.SLLI .x2 .x1 4]
theorem saltSel_code : covers 2959 saltSel = true := by decide +kernel
def saltZero : List Instr := [.ADDI .x2 .x0 200]
theorem saltZero_code : covers 2961 saltZero = true := by decide +kernel

def saltCopy : List Instr :=
  [.LD .x3 .x2 112, .SD .x15 .x3 0, .LD .x3 .x2 120, .SD .x15 .x3 8,
   .XORI .x1 .x19 1, .SLLI .x1 .x1 5, .ADD .x27 .x1 .x28]
theorem saltCopy_code : covers 2962 saltCopy = true := by decide +kernel

private theorem setPC_stable (s : MachineState) (z : Word) : Stable s (s.setPC z) :=
  ⟨Protect.refl _, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   by simp only [Hi,MachineState.getReg_setPC]⟩

theorem xor1_lt {z : Word} (h : z.toNat < 16777216) : z.toNat ^^^ 1 < 16777216 :=
  Nat.xor_lt_two_pow (n := 24) h (by decide)

/-- The salt copy from the reply window at `q` and the mate row address. -/
theorem saltCopy_run {s : MachineState} {a b u q : Nat} (pc : At 2962 s) (c : Cursor a b u s)
    (g : WithIndex s) (src : s.getReg .x2 = bv q) (qb : q+128 ≤ 8192) (qa : q%8=0)
    (aw : Space a 392) :
    Seg s 7 0 (fun v => At 2969 v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x27 = bv (9126805504+32*((s.getReg .x19).toNat ^^^ 1))) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 112) (x := 112) src rfl (by omega) qa (by decide)
  have wr0 := offset8 (i := 0) (x := 0) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 120) (x := 120) src rfl (by omega) qa (by decide)
  have wr8 := offset8 (i := 8) (x := 8) c.fast rfl (by omega) aw.2.2 (by decide)
  have ok : linearOK s saltCopy := by
    simp (disch := decide) only [saltCopy,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,↓reduceIte]
    simp
  have frame : Protect s (seq s saltCopy) := by
    intro p _ hi
    have ne0 := apart (i := 0) (d := 0) c.fast rfl aw (by decide) hi
    have ne8 := apart (i := 8) (d := 8) c.fast rfl aw (by decide) hi
    simp (disch := decide) only [seq,saltCopy,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0,memFar _ _ ne8]
  have mate : (seq s saltCopy).getReg .x27 = ((s.getReg .x19 ^^^ signExtend12 1) <<< (5 : Nat)) + s.getReg .x28 := by
    simp (disch := decide) only [seq,saltCopy,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    rfl
  have xv : (s.getReg .x19 ^^^ signExtend12 1).toNat = (s.getReg .x19).toNat ^^^ 1 := by
    rw [BitVec.toNat_xor]; rfl
  apply (straight pc saltCopy_code ok).imp
  rintro _ ⟨pq,rfl⟩
  refine ⟨pq,⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨c.fast,c.slow,c.used⟩,?_⟩
  rw [mate,shift5,xv,g.pairs]
  change BitVec.ofNat 64 (32*((s.getReg .x19).toNat ^^^ 1)) + BitVec.ofNat 64 9126805504 =
    BitVec.ofNat 64 (9126805504+32*((s.getReg .x19).toNat ^^^ 1))
  rw [BitVec.ofNat_add_ofNat, Nat.add_comm]

/-- Permutation, residue branch and salt copy: 32 cycles when `r = 0`, 31 otherwise. -/
theorem permAndSalt {s : MachineState} {a b u : Nat} (pc : At 2958 s)
    (cur : Cursor a b u s) (g : WithIndex s)
    (x10 : s.getReg .x10 = 336) (x11 : s.getReg .x11 = 200) (x12 : s.getReg .x12 = 128)
    (x13 : s.getReg .x13 = 1) (r : (s.getReg .x1).toNat < 11) (aw : Space a 392) :
    Seg s (17 + if (s.getReg .x1).toNat = 0 then 1 else 0) 1 (fun v => At 2969 v ∧ Rest s v ∧ Cursor a b u v ∧ WithIndex v ∧
      v.getReg .x27 = bv (9126805504+32*((s.getReg .x19).toNat ^^^ 1))) := by
  have pm := permAt pc (by decide +kernel) g.tag x10 x11 x12 x13
  have ok1 (t : MachineState) : linearOK t saltSel := by
    simp only [saltSel,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have e1 (t : MachineState) : (seq t saltSel).getReg .x1 = t.getReg .x1 := by
    simp (disch := decide) only [seq,saltSel,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne]
  have e2 (t : MachineState) : (seq t saltSel).getReg .x2 = t.getReg .x1 <<< (4 : Nat) := by
    simp (disch := decide) only [seq,saltSel,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_eq]
    rfl
  have rs (t : MachineState) : Rest t (seq t saltSel) :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have bnePos (t : MachineState) : ordinaryStep t (.base (.BNE .x1 .x0 8)) = some (execInstrBr t (.BNE .x1 .x0 8)) := rfl
  by_cases hr : (s.getReg .x1).toNat = 0
  · rw [if_pos hr,show 17+1 = 8+(1+(1+(1+7))) from rfl,show (1:Nat) = 1 + 0 from rfl]
    refine pm.bind (a := 1+(1+(1+7))) (b := 0) ?_
    rintro t ⟨pt,st⟩
    refine (straight pt saltSel_code (ok1 t)).bind (a := 1+(1+7)) (b := 0) ?_
    rintro _ ⟨p1,rfl⟩
    let t1 := seq t saltSel
    have z1 : t1.getReg .x1 = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [e1, st.reg]; simpa using hr
    have eq : (t1.getReg .x1 != t1.getReg .x0) = false := by rw [z1]; rfl
    refine (ord (i := .BNE .x1 .x0 8) (t := execInstrBr t1 (.BNE .x1 .x0 8)) p1 (by decide +kernel)
      (by simp) (bnePos t1) rfl (by decide) (P := fun v => v = execInstrBr t1 (.BNE .x1 .x0 8)) rfl).bind
      (a := 1+7) (b := 0) ?_
    rintro _ rfl
    let n := execInstrBr t1 (.BNE .x1 .x0 8)
    have pn : At 2961 n := by
      simp only [n,execInstrBr,eq,Bool.false_eq_true,↓reduceIte]; exact pc_next p1 (by decide)
    have regs (r : Reg) : n.getReg r = t1.getReg r := by
      simp only [n,execInstrBr,eq,Bool.false_eq_true,↓reduceIte,MachineState.getReg_setPC]
    have mem : n.mem = t1.mem := by
      simp only [n,execInstrBr,eq,Bool.false_eq_true,↓reduceIte]; rfl
    have sr : SameRegs t1 n := ⟨fun q _ _ => by rw [mem],regs⟩
    have ok2 : linearOK n saltZero := by
      simp only [saltZero,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        instructionCycles,↓reduceIte,pcSet]; simp
    refine (straight pn saltZero_code ok2).bind (a := 7) (b := 0) ?_
    rintro _ ⟨p2,rfl⟩
    let t2 := seq n saltZero
    have x2v : t2.getReg .x2 = bv 200 := by
      simp (disch := decide) only [t2,seq,saltZero,List.foldl_cons,List.foldl_nil,execInstrBr,
        MachineState.getReg_setPC,MachineState.getReg_setReg_eq,show n.getReg .x0 = 0#64 from rfl]
      decide
    have r2 : Rest n t2 := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have chain : Rest s t2 := st.stable.rest.trans ((rs t).trans (sr.stable.rest.trans r2))
    have i19 : t2.getReg .x19 = s.getReg .x19 :=
      (show t2.getReg .x19 = n.getReg .x19 from rfl).trans ((sr.reg _).trans
        ((show t1.getReg .x19 = t.getReg .x19 from rfl).trans (st.reg _)))
    have g2 : WithIndex t2 := g.move chain i19
    have c2 : Cursor a b u t2 := ⟨(show t2.getReg .x15 = n.getReg .x15 from rfl).trans
      ((sr.reg _).trans ((show t1.getReg .x15 = t.getReg .x15 from rfl).trans ((st.reg _).trans cur.fast))),
      (show t2.getReg .x22 = n.getReg .x22 from rfl).trans
      ((sr.reg _).trans ((show t1.getReg .x22 = t.getReg .x22 from rfl).trans ((st.reg _).trans cur.slow))),
      (show t2.getReg .x23 = n.getReg .x23 from rfl).trans
      ((sr.reg _).trans ((show t1.getReg .x23 = t.getReg .x23 from rfl).trans ((st.reg _).trans cur.used)))⟩
    apply (saltCopy_run p2 c2 g2 x2v (by decide) (by decide) aw).imp
    rintro v ⟨pv,sv,cv,kv⟩
    exact ⟨pv,chain.trans sv.rest,cv,g2.move sv.rest sv.x19,by rw [kv,i19]⟩
  · rw [if_neg hr,show 17+0 = 8+(1+(1+7)) from rfl,show (1:Nat) = 1 + 0 from rfl]
    refine pm.bind (a := 1+(1+7)) (b := 0) ?_
    rintro t ⟨pt,st⟩
    refine (straight pt saltSel_code (ok1 t)).bind (a := 1+7) (b := 0) ?_
    rintro _ ⟨p1,rfl⟩
    let t1 := seq t saltSel
    have eq : (t1.getReg .x1 != t1.getReg .x0) = true := by
      rw [e1, st.reg]
      simp only [bne_iff_ne,ne_eq]
      intro h; apply hr; rw [h]; rfl
    refine (ord (i := .BNE .x1 .x0 8) (t := execInstrBr t1 (.BNE .x1 .x0 8)) p1 (by decide +kernel)
      (by simp) (bnePos t1) rfl (by decide) (P := fun v => v = execInstrBr t1 (.BNE .x1 .x0 8)) rfl).bind
      (a := 7) (b := 0) ?_
    rintro _ rfl
    let n := execInstrBr t1 (.BNE .x1 .x0 8)
    have pn : At 2962 n := by
      simp only [n,execInstrBr,eq,↓reduceIte]
      exact pc_branch p1 (signExtend13 8) rfl (by decide +kernel)
    have regs (r : Reg) : n.getReg r = t1.getReg r := by
      simp only [n,execInstrBr,eq,↓reduceIte,MachineState.getReg_setPC]
    have mem : n.mem = t1.mem := by
      simp only [n,execInstrBr,eq,↓reduceIte]; rfl
    have sr : SameRegs t1 n := ⟨fun q _ _ => by rw [mem],regs⟩
    have x2v : n.getReg .x2 = bv (16*(s.getReg .x1).toNat) := by
      rw [regs,e2,st.reg]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,bv,BitVec.toNat_ofNat,Nat.mul_comm]
    have chain : Rest s n := st.stable.rest.trans ((rs t).trans sr.stable.rest)
    have i19 : n.getReg .x19 = s.getReg .x19 :=
      (sr.reg _).trans ((show t1.getReg .x19 = t.getReg .x19 from rfl).trans (st.reg _))
    have g2 : WithIndex n := g.move chain i19
    have c2 : Cursor a b u n := ⟨(sr.reg _).trans ((show t1.getReg .x15 = t.getReg .x15 from rfl).trans
        ((st.reg _).trans cur.fast)),
      (sr.reg _).trans ((show t1.getReg .x22 = t.getReg .x22 from rfl).trans ((st.reg _).trans cur.slow)),
      (sr.reg _).trans ((show t1.getReg .x23 = t.getReg .x23 from rfl).trans ((st.reg _).trans cur.used))⟩
    apply (saltCopy_run pn c2 g2 x2v (by omega) (by omega) aw).imp
    rintro v ⟨pv,sv,cv,kv⟩
    exact ⟨pv,chain.trans sv.rest,cv,g2.move sv.rest sv.x19,by rw [kv,i19]⟩

end C19B.Op
