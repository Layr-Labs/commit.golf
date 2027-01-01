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
    (bytes : s.getReg .x11 = 200) (dst : s.getReg .x12 = 1024) (kind : s.getReg .x13 = 2)
    (sz : a+200 ≤ 68719476736) (al : a%8=0) :
    Seg s 30 1 (fun v => At (p+1) v ∧ SameRegs s v) := by
  refine ask pc op tag (by rw [dst]; decide) ?_
  have src : (s.getReg .x10).toNat = a := by
    rw [source,bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]
  have kind' : (s.getReg .x13).toNat = 2 := by rw [kind];rfl
  have bytes' : (s.getReg .x11).toNat = 200 := by rw [bytes];rfl
  have dst' : (s.getReg .x12).toNat = 1024 := by rw [dst];rfl
  simp [oracleInput,kind',bytes',src,dst',al,rangeValid,MEMORY_BYTES,
    PERMUTATION_WIDTH,oracleCycles,PERMUTATION_CYCLES]; omega

def armE : List Instr := [.ADDI .x10 .x27 3920]
theorem armE_code : covers 3022 armE = true := by decide +kernel
def armO : List Instr := [.SUB .x10 .x27 .x28, .ADDI .x27 .x10 4024]
theorem armO_code : covers 3037 armO = true := by decide +kernel
def permArgs : List Instr := [.ADDI .x11 .x0 200, .ADDI .x12 .x0 1024, .ADDI .x13 .x0 2]
theorem permArgsE_code : covers 3023 permArgs = true := by decide +kernel
theorem permArgsO_code : covers 3039 permArgs = true := by decide +kernel

/-- The permutation arguments and the inverse at code address `p` (`3023` even, `3039` odd). -/
theorem inverse_run {s : MachineState} {p a b u y z w : Nat} (pc : At p s)
    (hcode : covers p permArgs = true) (hecall : atWord (p+3) = some .ECALL)
    (cur : Cursor a b u s)
    (g : Pair y s) (src : s.getReg .x10 = bv w) (wb : w+200 ≤ 68719476736) (wa : w%8=0)
    (ptr : s.getReg .x27 = bv z) :
    Seg s 33 1 (fun v => At (p+4) v ∧ Rest s v ∧ Cursor a b u v ∧ Pair y v ∧
      v.getReg .x27 = bv z ∧ v.getReg .x19 = s.getReg .x19 ∧ v.getReg .x12 = bv 1024) := by
  have ok : linearOK s permArgs := by
    simp only [permArgs,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet];simp
  refine (straight pc hcode ok).bind (a := 30) (b := 1) ?_
  rintro _ ⟨pt,rfl⟩
  have rt : Rest s (seq s permArgs) := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have gt : Pair y (seq s permArgs) := g.move rt rfl rfl
  apply (inverseAt (p := p+3) pt hecall gt.idx.tag (show (seq s permArgs).getReg .x10 = bv w from src)
    rfl rfl rfl wb wa).imp
  rintro v ⟨pv,sv⟩
  exact ⟨pv,rt.trans sv.stable.rest,sv.cursor ⟨cur.fast,cur.slow,cur.used⟩,gt.move sv.stable.rest (sv.reg _) (sv.reg _),
    (sv.reg _).trans ptr,sv.reg _,sv.reg .x12⟩

/-- The parity branch, specialized inverse, and salt copy, costing exactly 40 cycles on both arms. -/
theorem recoverAndSalt {s : MachineState} {a b u y n : Nat} (pc : At 3021 s)
    (cur : Cursor a b u s) (g : Pair y s) (lt : n < 2)
    (sel : (s.getReg .x27).ult (s.getReg .x29) = decide (n = 0)) (ptr : s.getReg .x27 = bv (y+176+9223372036854776016*n)) (big : 32 ≤ y)
    (aw : Space a 392) :
    Seg s 40 1 (fun v => At 3047 v ∧ Rest s v ∧ Cursor a b u v ∧ Pair y v ∧
      v.getReg .x27 = bv (y+176-32*n) ∧ v.getReg .x12 = bv 1024 ∧ v.getReg .x19 = s.getReg .x19) := by
  have lim := g.lim; have al := g.al
  have step := ord (i := .BGEU .x27 .x29 64) (t := execInstrBr s (.BGEU .x27 .x29 64)) pc (by decide +kernel) (by simp) rfl rfl
    (by decide) (P := fun v => v = execInstrBr s (.BGEU .x27 .x29 64)) rfl
  refine step.bind (a := 39) (b := 1) ?_
  rintro _ rfl
  interval_cases n
  · have eq : (s.getReg .x27).ult (s.getReg .x29) = true := sel
    have go : execInstrBr s (.BGEU .x27 .x29 64) = s.setPC (s.pc+4) := by
      simp only [execInstrBr,eq]; rfl
    have pt : At 3022 (execInstrBr s (.BGEU .x27 .x29 64)) := by
      rw [go]; exact pc_next pc (by decide)
    have regs (r : Reg) : (execInstrBr s (.BGEU .x27 .x29 64)).getReg r = s.getReg r := by
      rw [go,MachineState.getReg_setPC]
    have mem : (execInstrBr s (.BGEU .x27 .x29 64)).mem = s.mem := by rw [go]; rfl
    have sr : SameRegs s (execInstrBr s (.BGEU .x27 .x29 64)) := ⟨fun q _ _ => by rw [mem],regs⟩
    let n := execInstrBr s (.BGEU .x27 .x29 64)
    have ptrn : n.getReg .x27 = bv (y+176) := (sr.reg _).trans (by simpa using ptr)
    have ok : linearOK n armE := by
      simp only [armE,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        instructionCycles,↓reduceIte,pcSet];simp
    refine (straight pt armE_code ok).bind (a := 38) (b := 1) ?_
    rintro _ ⟨pv,rfl⟩
    let v := seq n armE
    have src : v.getReg .x10 = bv y := by
      change n.getReg .x27 + signExtend12 3920 = _
      rw [ptrn,biased_even]
    have rv : Rest n v := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have r0 : Rest s v := sr.stable.rest.trans rv
    have cn := sr.cursor cur
    refine (inverse_run (p := 3023) (z := y+176) (w := y) pv permArgsE_code (by decide +kernel)
      ⟨cn.fast,cn.slow,cn.used⟩
      (g.move r0 ((show v.getReg .x19 = n.getReg .x19 from rfl).trans (sr.reg .x19))
        ((show v.getReg .x6 = n.getReg .x6 from rfl).trans (sr.reg .x6)))
      src (by omega) al ptrn).bind (a := 5) (b := 0) ?_
    rintro q ⟨pq,rq,cq,gq,kq,x19q,dst⟩
    apply (saltEvenTail_run pq cq aw).imp
    rintro w ⟨pw,sw,cw,kw,keep⟩
    exact ⟨pw,r0.trans (rq.trans sw.rest),cw,gq.move sw.rest sw.x19 keep,
      by simpa using kw.trans kq, sw.x12.trans dst, sw.x19.trans (x19q.trans (sr.reg .x19))⟩
  · have eq : (s.getReg .x27).ult (s.getReg .x29) = false := sel
    have go : execInstrBr s (.BGEU .x27 .x29 64) = s.setPC (s.pc+signExtend13 64) := by
      simp only [execInstrBr,eq]; rfl
    have pt : At 3037 (execInstrBr s (.BGEU .x27 .x29 64)) := by
      rw [go]; exact pc_branch pc (signExtend13 64) rfl (by decide +kernel)
    have regs (r : Reg) : (execInstrBr s (.BGEU .x27 .x29 64)).getReg r = s.getReg r := by
      rw [go,MachineState.getReg_setPC]
    have mem : (execInstrBr s (.BGEU .x27 .x29 64)).mem = s.mem := by rw [go]; rfl
    have sr : SameRegs s (execInstrBr s (.BGEU .x27 .x29 64)) := ⟨fun q _ _ => by rw [mem],regs⟩
    let n := execInstrBr s (.BGEU .x27 .x29 64)
    have ptrn : n.getReg .x27 = bv (y+176+9223372036854776016) := (sr.reg _).trans (by simpa using ptr)
    have ok : linearOK n armO := by
      simp only [armO,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        instructionCycles,↓reduceIte,pcSet];simp
    refine (straight pt armO_code ok).bind (a := 37) (b := 1) ?_
    rintro _ ⟨pv,rfl⟩
    let v := seq n armO
    have bias : n.getReg .x28 = 9223372036854775976#64 := (sr.reg _).trans g.idx.pairs
    have src : v.getReg .x10 = bv (y+216) := by
      change n.getReg .x27 - n.getReg .x28 = _
      rw [ptrn,bias,biased_odd]
    have low : v.getReg .x27 = bv (y+176-32) := by
      change n.getReg .x27 - n.getReg .x28 + signExtend12 4024 = _
      rw [ptrn,bias,biased_odd,biased_buddy]
    have rv : Rest n v := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have r0 : Rest s v := sr.stable.rest.trans rv
    have cn := sr.cursor cur
    refine (inverse_run (p := 3039) (z := y+176-32) (w := y+216) pv permArgsO_code (by decide +kernel)
      ⟨cn.fast,cn.slow,cn.used⟩
      (g.move r0 ((show v.getReg .x19 = n.getReg .x19 from rfl).trans (sr.reg .x19))
        ((show v.getReg .x6 = n.getReg .x6 from rfl).trans (sr.reg .x6)))
      src (by omega) (by omega) low).bind (a := 4) (b := 0) ?_
    rintro q ⟨pq,rq,cq,gq,kq,x19q,dst⟩
    apply (saltOddTail_run pq cq aw).imp
    rintro w ⟨pw,sw,cw,kw,keep⟩
    exact ⟨pw,r0.trans (rq.trans sw.rest),cw,gq.move sw.rest sw.x19 keep,
      by simpa using kw.trans kq, sw.x12.trans dst, sw.x19.trans (x19q.trans (sr.reg .x19))⟩

end C19B.Op
