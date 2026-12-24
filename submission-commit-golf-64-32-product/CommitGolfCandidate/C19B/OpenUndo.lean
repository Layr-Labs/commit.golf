import CommitGolfCandidate.C19B.OpenPair

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The stored reply is the inverse's input as it stands. One of two arms of equal cost, chosen by the
parity of the index, points `x10` at it and leaves `x27` at the buddy's base minus 32. -/

theorem inverseAt {s : MachineState} {p a : Nat} (pc : At p s) (op : atWord p = some .ECALL)
    (tag : s.getReg .x5 = 0) (source : s.getReg .x10 = bv a)
    (bytes : s.getReg .x11 = 200) (dst : s.getReg .x12 = 128) (kind : s.getReg .x13 = 2)
    (sz : a+200 ≤ 68719476736) (al : a%8=0) :
    Seg s 30 1 (fun v => At (p+1) v ∧ SameRegs s v) := by
  refine ask pc op tag (by rw [dst]; decide) ?_
  have src : (s.getReg .x10).toNat = a := by
    rw [source,bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]
  have kind' : (s.getReg .x13).toNat = 2 := by rw [kind];rfl
  have bytes' : (s.getReg .x11).toNat = 200 := by rw [bytes];rfl
  have dst' : (s.getReg .x12).toNat = 128 := by rw [dst];rfl
  simp [oracleInput,kind',bytes',src,dst',al,rangeValid,MEMORY_BYTES,
    PERMUTATION_WIDTH,oracleCycles,PERMUTATION_CYCLES]; omega

def armE : List Instr := [.ADDI .x10 .x27 0]
theorem armE_code : covers 2948 armE = true := by decide +kernel
def armO : List Instr := [.ADDI .x10 .x27 8, .ADDI .x27 .x27 3856]
theorem armO_code : covers 2950 armO = true := by decide +kernel
def permArgs : List Instr := [.ADDI .x11 .x0 200, .ADDI .x12 .x0 128, .ADDI .x13 .x0 2]
theorem permArgs_code : covers 2952 permArgs = true := by decide +kernel

/-- The permutation arguments and the inverse, shared by both arms. -/
theorem inverse_run {s : MachineState} {a b u y z w : Nat} (pc : At 2952 s) (cur : Cursor a b u s)
    (g : Pair y s) (src : s.getReg .x10 = bv w) (wb : w+200 ≤ 68719476736) (wa : w%8=0)
    (ptr : s.getReg .x27 = bv z) :
    Seg s 33 1 (fun v => At 2956 v ∧ Rest s v ∧ Cursor a b u v ∧ Pair y v ∧
      v.getReg .x27 = bv z ∧ v.getReg .x19 = s.getReg .x19) := by
  have ok : linearOK s permArgs := by
    simp only [permArgs,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet];simp
  refine (straight pc permArgs_code ok).bind (a := 30) (b := 1) ?_
  rintro _ ⟨pt,rfl⟩
  have rt : Rest s (seq s permArgs) := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have gt : Pair y (seq s permArgs) := g.move rt rfl
  apply (inverseAt (p := 2955) pt (by decide +kernel) gt.idx.tag (show (seq s permArgs).getReg .x10 = bv w from src)
    rfl rfl rfl wb wa).imp
  rintro v ⟨pv,sv⟩
  exact ⟨pv,rt.trans sv.stable.rest,sv.cursor ⟨cur.fast,cur.slow,cur.used⟩,gt.move sv.stable.rest (sv.reg _),
    (sv.reg _).trans ptr,sv.reg _⟩

/-- The parity branch, both arms and the inverse, which leaves the salt words in scratch.
The pair is only read; `x27` is the buddy's base minus 32. -/
theorem recover {s : MachineState} {a b u y n : Nat} (pc : At 2947 s)
    (cur : Cursor a b u s) (g : Pair y s) (lt : n < 2)
    (sel : s.getReg .x1 = bv n) (ptr : s.getReg .x27 = bv (y+208*n)) (big : 32 ≤ y) :
    Seg s 36 1 (fun v => At 2956 v ∧ Rest s v ∧ Cursor a b u v ∧ Pair y v ∧
      v.getReg .x27 = bv (y-32*n) ∧ v.getReg .x19 = s.getReg .x19) := by
  have lim := g.lim; have al := g.al
  have step := ord (i := .BNE .x1 .x0 12) (t := execInstrBr s (.BNE .x1 .x0 12)) pc rfl (by simp) rfl rfl
    (by decide) (P := fun v => v = execInstrBr s (.BNE .x1 .x0 12)) rfl
  refine step.bind (a := 35) (b := 1) ?_
  rintro _ rfl
  interval_cases n
  · have eq : (s.getReg .x1 != s.getReg .x0) = false := by rw [sel]; rfl
    have pt : At 2948 (execInstrBr s (.BNE .x1 .x0 12)) := by
      simp only [execInstrBr,eq,Bool.false_eq_true,↓reduceIte]; exact pc_next pc (by decide)
    have regs (r : Reg) : (execInstrBr s (.BNE .x1 .x0 12)).getReg r = s.getReg r := by
      simp only [execInstrBr,eq,Bool.false_eq_true,↓reduceIte,MachineState.getReg_setPC]
    have mem : (execInstrBr s (.BNE .x1 .x0 12)).mem = s.mem := by
      simp only [execInstrBr,eq,Bool.false_eq_true,↓reduceIte]; rfl
    have sr : SameRegs s (execInstrBr s (.BNE .x1 .x0 12)) := ⟨fun q _ _ => by rw [mem],regs⟩
    let n := execInstrBr s (.BNE .x1 .x0 12)
    have ptrn : n.getReg .x27 = bv y := (sr.reg _).trans (by simpa using ptr)
    have ok : linearOK n armE := by
      simp only [armE,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        instructionCycles,↓reduceIte,pcSet];simp
    refine (straight pt armE_code ok).bind (a := 34) (b := 1) ?_
    rintro _ ⟨pv,rfl⟩
    let v := seq n armE
    have src : v.getReg .x10 = bv y := by
      change n.getReg .x27 + signExtend12 0 = _
      rw [ptrn,show signExtend12 0 = 0#64 by rfl,BitVec.add_zero]
    have rv : Rest n v := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    refine (jump0 (q := 2952) (off := 12) pv (by decide +kernel) (by decide +kernel)).bind (a := 33) (b := 1) ?_
    rintro _ ⟨pz,rfl⟩
    have rz : Rest v (v.setPC (v.pc + signExtend21 12)) :=
      ⟨Protect.refl _,MachineState.getReg_setPC,MachineState.getReg_setPC,MachineState.getReg_setPC,
       MachineState.getReg_setPC,MachineState.getReg_setPC,MachineState.getReg_setPC,MachineState.getReg_setPC,
       MachineState.getReg_setPC,MachineState.getReg_setPC,MachineState.getReg_setPC,
       by simp only [Hi,MachineState.getReg_setPC]⟩
    have r0 : Rest s (v.setPC (v.pc + signExtend21 12)) := sr.stable.rest.trans (rv.trans rz)
    have cn := sr.cursor cur
    apply (inverse_run (z := y) (w := y) pz
      ⟨MachineState.getReg_setPC.trans cn.fast,MachineState.getReg_setPC.trans cn.slow,
        MachineState.getReg_setPC.trans cn.used⟩
      (g.move r0 (MachineState.getReg_setPC.trans ((show v.getReg .x19 = n.getReg .x19 from rfl).trans (sr.reg .x19))))
      (MachineState.getReg_setPC.trans src) (by omega) al (MachineState.getReg_setPC.trans ptrn)).imp
    rintro q ⟨pq,rq,cq,gq,kq,x19q⟩
    exact ⟨pq,r0.trans rq,cq,gq,by simpa using kq,
      x19q.trans (MachineState.getReg_setPC.trans ((show v.getReg .x19 = n.getReg .x19 from rfl).trans (sr.reg .x19)))⟩
  · have eq : (s.getReg .x1 != s.getReg .x0) = true := by rw [sel]; rfl
    have pt : At 2950 (execInstrBr s (.BNE .x1 .x0 12)) := by
      simp only [execInstrBr,eq,↓reduceIte]
      exact pc_branch pc (signExtend13 12) rfl (by decide +kernel)
    have regs (r : Reg) : (execInstrBr s (.BNE .x1 .x0 12)).getReg r = s.getReg r := by
      simp only [execInstrBr,eq,↓reduceIte,MachineState.getReg_setPC]
    have mem : (execInstrBr s (.BNE .x1 .x0 12)).mem = s.mem := by
      simp only [execInstrBr,eq,↓reduceIte]; rfl
    have sr : SameRegs s (execInstrBr s (.BNE .x1 .x0 12)) := ⟨fun q _ _ => by rw [mem],regs⟩
    let n := execInstrBr s (.BNE .x1 .x0 12)
    have ptrn : n.getReg .x27 = bv (y+208) := (sr.reg _).trans (by simpa using ptr)
    have ok : linearOK n armO := by
      simp only [armO,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        instructionCycles,↓reduceIte,pcSet];simp
    refine (straight pt armO_code ok).bind (a := 33) (b := 1) ?_
    rintro _ ⟨pv,rfl⟩
    let v := seq n armO
    have src : v.getReg .x10 = bv (y+216) := by
      change n.getReg .x27 + signExtend12 8 = _
      rw [ptrn,show signExtend12 8 = BitVec.ofNat 64 8 from rfl]
      exact BitVec.ofNat_add_ofNat _ _
    have low : v.getReg .x27 = bv (y-32) := by
      change n.getReg .x27 + signExtend12 3856 = _
      rw [ptrn]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        show (signExtend12 3856).toNat = 2^64-240 by decide]
      omega
    have rv : Rest n v := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have r0 : Rest s v := sr.stable.rest.trans rv
    have cn := sr.cursor cur
    apply (inverse_run (z := y-32) (w := y+216) pv ⟨cn.fast,cn.slow,cn.used⟩
      (g.move r0 ((show v.getReg .x19 = n.getReg .x19 from rfl).trans (sr.reg .x19))) src (by omega) (by omega) low).imp
    rintro q ⟨pq,rq,cq,gq,kq,x19q⟩
    exact ⟨pq,r0.trans rq,cq,gq,by simpa using kq,
      x19q.trans ((show v.getReg .x19 = n.getReg .x19 from rfl).trans (sr.reg .x19))⟩

end C19B.Op
