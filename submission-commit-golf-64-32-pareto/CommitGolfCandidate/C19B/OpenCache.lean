import CommitGolfCandidate.C19B.Cache
import CommitGolfCandidate.C19B.OpenRoot
import CommitGolfCandidate.C19B.OpenPair

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! One compression replaces the whole opposite half. `x10` points to two
consecutive height-four roots and `x12` to local scratch. `x3` selects the
result if bits 5 and 6 agree, or the surviving height-five node otherwise.
`x6` is the even height-six root. The first branch also puts the height-six
sibling minus 32 into `x27` before the merge. All addresses depend only on the public index, not on trapdoor contents. -/
def cacheCode : List Instr := [
  .SRLI .x6 .x19 7, .MUL .x6 .x6 .x4, .ADD .x6 .x6 .x8,
  .ADDI .x12 .x0 1792, .ANDI .x1 .x19 96]

def chosenAt (i : Nat) := if i/32%2 = i/64%2 then 1792 else spare (i/64)

theorem cache_code : covers 3200 cacheCode = true := by decide +kernel
theorem cache_hash : atWord 3221 = some .ECALL := by decide +kernel
theorem cache_trim : trimOp 3222 1 := Or.inr ⟨rfl,by decide +kernel⟩
theorem cache_field : covers 3223 (fieldB 152 48) = true := by decide +kernel

theorem cache_ok (s : MachineState) : linearOK s cacheCode := by
  simp only [cacheCode,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp

/-- Actual six-step branch path from word 3205 to word 3221. Every step
has a checked ROM word, a concrete RV64 transition and unit cost. -/
inductive CacheWalk : MachineState → MachineState → Nat → Prop where
  | done {s : MachineState} : CacheWalk s s 0
  | step {s v t : MachineState} {p n : Nat} {i : Instr}
      (pc : At p s) (op : atWord p = some i) (ne : i ≠ .ECALL)
      (run : ordinaryStep s (.base i) = some v) (cost : instructionCycles (.base i) = 1)
      (next : CacheWalk v t n) : CacheWalk s t (1+n)

theorem CacheWalk.seg {s t : MachineState} {n : Nat} (h : CacheWalk s t n) :
    Seg s n 0 (· = t) := by
  induction h with
  | done => exact Seg.refl rfl
  | @step s v t p n i pc op ne run cost next ih =>
    have one := ord (P := fun u => u = v) pc op ne run cost (by decide) rfl
    refine one.bind (a := n) (b := 0) ?_
    rintro _ rfl
    exact ih

/-- Bits five and six choose the quarter within this 128-leaf block.
The two equal-bit cases share the scratch target at word 3216. -/
def cacheRoute (s : MachineState) : MachineState :=
  let i := (s.getReg .x19).toNat
  let a := s.getReg .x6 + (if i/64%2 = 0 then signExtend12 3808 else signExtend12 288)
  let p := s.getReg .x6 + (if i/64%2 = 0 then signExtend12 0 else signExtend12 4064)
  let b := if i/32%2 = i/64%2 then s.getReg .x12 + signExtend12 0
    else s.getReg .x6 + (if i/64%2 = 0 then signExtend12 4064 else signExtend12 64)
  (((s.setReg .x10 a).setReg .x27 p).setReg .x3 b).setPC (16980#64)

def cacheState (s : MachineState) := cacheRoute (seq s cacheCode)

private theorem cacheMask (x : Word) :
    x &&& signExtend12 96 = bv (32*(x.toNat/32%4)) := by
  have bits : x &&& signExtend12 96 = ((x >>> (5:Nat)) &&& 3#64) <<< (5:Nat) := by
    rw [show signExtend12 96 = 96#64 by decide]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_ofNat]
    interval_cases j <;> simp [Nat.testBit]
  rw [bits]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_and,
    show (3#64).toNat = 2^2-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,bv,BitVec.toNat_ofNat,
    Nat.mul_comm]

private theorem cacheRegPC (s : MachineState) (x y : Word) (r : Reg) :
    (s.setPC x).setReg r y = (s.setReg r y).setPC x := by cases r <;> rfl

private theorem cachePC (s : MachineState) (x y : Word) :
    (s.setPC x).setPC y = s.setPC y := rfl

private theorem cacheQ0 (s : MachineState) (pc : At 3205 s)
    (sel : s.getReg .x1 = 0#64) (width : s.getReg .x11 = 64)
    (lo : (s.getReg .x19).toNat/32%2 = 0) (hi : (s.getReg .x19).toNat/64%2 = 0) :
    CacheWalk s (cacheRoute s) 6 := by
  have hpc : s.pc = (16916#64) := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := s.setPC (16940#64)
  let v := (u.setReg .x10 (u.getReg .x6 + signExtend12 3808)).setPC (16944#64)
  let w := (v.setReg .x27 (v.getReg .x6 + signExtend12 0)).setPC (16948#64)
  let t := w.setPC (16960#64)
  let z := (t.setReg .x3 (t.getReg .x12 + signExtend12 0)).setPC (16964#64)
  have first : ordinaryStep s (.base (.BLTU .x1 .x11 24)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc,sel,width] <;> rfl
  have sel' : w.getReg .x1 = 0#64 := sel
  have second : ordinaryStep w (.base (.BEQ .x1 .x0 12)) = some t := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,sel'] <;> rfl
  have finish : ordinaryStep z (.base (.JAL .x0 16)) = some (cacheRoute s) := by
    have jump : ordinaryStep z (.base (.JAL .x0 16)) = some (z.setPC 16980) := rfl
    rw [jump]
    simp (disch := decide) only [cacheRoute,lo,hi,↓reduceIte,z,t,w,v,u,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,cacheRegPC,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 5) (i := .BLTU .x1 .x11 24) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  refine CacheWalk.step (n := 4) (p := 3211) (i := .ADDI .x10 .x6 3808) (v := v)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 3) (p := 3212) (i := .ADDI .x27 .x6 0) (v := w)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 2) (p := 3213) (i := .BEQ .x1 .x0 12)
    rfl (by decide +kernel) (by simp) second rfl ?_
  refine CacheWalk.step (n := 1) (p := 3216) (i := .ADDI .x3 .x12 0) (v := z)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 3217) (i := .JAL .x0 16)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem cacheQ1 (s : MachineState) (pc : At 3205 s)
    (sel : s.getReg .x1 = 32#64) (width : s.getReg .x11 = 64)
    (lo : (s.getReg .x19).toNat/32%2 = 1) (hi : (s.getReg .x19).toNat/64%2 = 0) :
    CacheWalk s (cacheRoute s) 6 := by
  have hpc : s.pc = (16916#64) := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := s.setPC (16940#64)
  let v := (u.setReg .x10 (u.getReg .x6 + signExtend12 3808)).setPC (16944#64)
  let w := (v.setReg .x27 (v.getReg .x6 + signExtend12 0)).setPC (16948#64)
  let t := w.setPC (16952#64)
  let z := (t.setReg .x3 (t.getReg .x6 + signExtend12 4064)).setPC (16956#64)
  have first : ordinaryStep s (.base (.BLTU .x1 .x11 24)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc,sel,width] <;> rfl
  have sel' : w.getReg .x1 = 32#64 := sel
  have second : ordinaryStep w (.base (.BEQ .x1 .x0 12)) = some t := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,sel'] <;> rfl
  have finish : ordinaryStep z (.base (.JAL .x0 24)) = some (cacheRoute s) := by
    have jump : ordinaryStep z (.base (.JAL .x0 24)) = some (z.setPC 16980) := rfl
    rw [jump]
    simp (disch := decide) only [cacheRoute,lo,hi,↓reduceIte,z,t,w,v,u,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,cacheRegPC,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 5) (i := .BLTU .x1 .x11 24) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  refine CacheWalk.step (n := 4) (p := 3211) (i := .ADDI .x10 .x6 3808) (v := v)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 3) (p := 3212) (i := .ADDI .x27 .x6 0) (v := w)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 2) (p := 3213) (i := .BEQ .x1 .x0 12)
    rfl (by decide +kernel) (by simp) second rfl ?_
  refine CacheWalk.step (n := 1) (p := 3214) (i := .ADDI .x3 .x6 4064) (v := z)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 3215) (i := .JAL .x0 24)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem cacheQ2 (s : MachineState) (pc : At 3205 s)
    (sel : s.getReg .x1 = 64#64) (width : s.getReg .x11 = 64)
    (lo : (s.getReg .x19).toNat/32%2 = 0) (hi : (s.getReg .x19).toNat/64%2 = 1) :
    CacheWalk s (cacheRoute s) 6 := by
  have hpc : s.pc = (16916#64) := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := s.setPC (16920#64)
  let v := (u.setReg .x10 (u.getReg .x6 + signExtend12 288)).setPC (16924#64)
  let w := (v.setReg .x27 (v.getReg .x6 + signExtend12 4064)).setPC (16928#64)
  let t := w.setPC (16932#64)
  let z := (t.setReg .x3 (t.getReg .x6 + signExtend12 64)).setPC (16936#64)
  have first : ordinaryStep s (.base (.BLTU .x1 .x11 24)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc,sel,width] <;> rfl
  have sel' : w.getReg .x1 = 64#64 := sel
  have width' : w.getReg .x11 = 64 := width
  have second : ordinaryStep w (.base (.BNE .x1 .x11 32)) = some t := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,sel',width'] <;> rfl
  have finish : ordinaryStep z (.base (.JAL .x0 44)) = some (cacheRoute s) := by
    have jump : ordinaryStep z (.base (.JAL .x0 44)) = some (z.setPC 16980) := rfl
    rw [jump]
    simp (disch := decide) only [cacheRoute,lo,hi,↓reduceIte,z,t,w,v,u,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,cacheRegPC,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 5) (i := .BLTU .x1 .x11 24) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  refine CacheWalk.step (n := 4) (p := 3206) (i := .ADDI .x10 .x6 288) (v := v)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 3) (p := 3207) (i := .ADDI .x27 .x6 4064) (v := w)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 2) (p := 3208) (i := .BNE .x1 .x11 32)
    rfl (by decide +kernel) (by simp) second rfl ?_
  refine CacheWalk.step (n := 1) (p := 3209) (i := .ADDI .x3 .x6 64) (v := z)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 3210) (i := .JAL .x0 44)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem cacheQ3 (s : MachineState) (pc : At 3205 s)
    (sel : s.getReg .x1 = 96#64) (width : s.getReg .x11 = 64)
    (lo : (s.getReg .x19).toNat/32%2 = 1) (hi : (s.getReg .x19).toNat/64%2 = 1) :
    CacheWalk s (cacheRoute s) 6 := by
  have hpc : s.pc = (16916#64) := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := s.setPC (16920#64)
  let v := (u.setReg .x10 (u.getReg .x6 + signExtend12 288)).setPC (16924#64)
  let w := (v.setReg .x27 (v.getReg .x6 + signExtend12 4064)).setPC (16928#64)
  let t := w.setPC (16960#64)
  let z := (t.setReg .x3 (t.getReg .x12 + signExtend12 0)).setPC (16964#64)
  have first : ordinaryStep s (.base (.BLTU .x1 .x11 24)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc,sel,width] <;> rfl
  have sel' : w.getReg .x1 = 96#64 := sel
  have width' : w.getReg .x11 = 64 := width
  have second : ordinaryStep w (.base (.BNE .x1 .x11 32)) = some t := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,sel',width'] <;> rfl
  have finish : ordinaryStep z (.base (.JAL .x0 16)) = some (cacheRoute s) := by
    have jump : ordinaryStep z (.base (.JAL .x0 16)) = some (z.setPC 16980) := rfl
    rw [jump]
    simp (disch := decide) only [cacheRoute,lo,hi,↓reduceIte,z,t,w,v,u,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,cacheRegPC,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 5) (i := .BLTU .x1 .x11 24) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  refine CacheWalk.step (n := 4) (p := 3206) (i := .ADDI .x10 .x6 288) (v := v)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 3) (p := 3207) (i := .ADDI .x27 .x6 4064) (v := w)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 2) (p := 3208) (i := .BNE .x1 .x11 32)
    rfl (by decide +kernel) (by simp) second rfl ?_
  refine CacheWalk.step (n := 1) (p := 3216) (i := .ADDI .x3 .x12 0) (v := z)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 3217) (i := .JAL .x0 16)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

theorem cache_walk (s : MachineState) (pc : At 3205 (seq s cacheCode))
    (width : s.getReg .x11 = 64) : CacheWalk (seq s cacheCode) (cacheState s) 6 := by
  let t := seq s cacheCode
  let i := (t.getReg .x19).toNat
  have sel : t.getReg .x1 = bv (32*(i/32%4)) := cacheMask (t.getReg .x19)
  have cases4 : i/32%4=0 ∨ i/32%4=1 ∨ i/32%4=2 ∨ i/32%4=3 := by omega
  rcases cases4 with h|h|h|h
  · exact cacheQ0 t pc (by rw [sel,h]) width
      (show i/32%2=0 by omega) (show i/64%2=0 by omega)
  · exact cacheQ1 t pc (by rw [sel,h]) width
      (show i/32%2=1 by omega) (show i/64%2=0 by omega)
  · exact cacheQ2 t pc (by rw [sel,h]) width
      (show i/32%2=0 by omega) (show i/64%2=1 by omega)
  · exact cacheQ3 t pc (by rw [sel,h]) width
      (show i/32%2=1 by omega) (show i/64%2=1 by omega)

theorem cache_seg {s : MachineState} (pc : At 3200 s) (width : s.getReg .x11 = 64) :
    Seg s 14 0 (fun t => At 3221 t ∧ t = cacheState s) := by
  refine (straight pc cache_code (cache_ok s)).bind (a := 6) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (cache_walk s pt width).seg.imp
  rintro _ rfl
  exact ⟨rfl,rfl⟩

theorem cache_keep (s : MachineState) : Keep s (cacheState s) :=
  ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩

private theorem getBit (z : Word) (j : Nat) :
    (z >>> j) &&& signExtend12 1 = bv (z.toNat / 2^j % 2) := by
  obtain ⟨n,hn,lt⟩ := bit1 (z >>> j)
  rw [hn,and1 hn lt,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem cache_regs {s : MachineState} (lo : Low s) (k : Consts s) :
    let i := (s.getReg .x19).toNat
    let t := cacheState s
    t.getReg .x10 = bv (twins (i/64)) ∧ t.getReg .x12 = bv 1792 ∧
      t.getReg .x3 = bv (chosenAt i) := by
  let z := s.getReg .x19
  let base := (z >>> (7 : Nat)) * s.getReg .x4 + s.getReg .x8
  have d : s.getReg .x0 + signExtend12 1792 = bv 1792 := by rw [lo.base];rfl
  have sz : z.toNat < 16777216 := lo.idx
  have e : (z >>> (7 : Nat)).toNat = z.toNat/128 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have v : base.toNat = 4848661456 + 92160*(z.toNat/128) := by
    unfold base
    rw [k.x4,k.x8,BitVec.toNat_add,BitVec.toNat_mul,e,show (92160#64).toNat = 92160 from rfl,
        show (4848661456#64).toNat = 4848661456 from rfl,two_pow_64]
    omega
  have sp : base + (if z.toNat/64%2 = 0 then signExtend12 4064 else signExtend12 64) =
      bv (spare (z.toNat/64)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,v,bv,BitVec.toNat_ofNat,spare,Nat.div_div_eq_div_mul,two_pow_64]
    rcases Nat.mod_two_eq_zero_or_one (z.toNat/64) with h|h
    · rw [h,ite_eq_left rfl,show (signExtend12 4064).toNat = 18446744073709551584 by decide]
      omega
    · rw [h,ite_eq_right (by decide : (1:Nat) ≠ 0),show (signExtend12 64).toNat = 64 by decide]
      omega
  refine ⟨?_,d,?_⟩
  · change base + (if z.toNat/64%2 = 0 then signExtend12 3808 else signExtend12 288) =
        bv (twins (z.toNat/64))
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,v,bv,BitVec.toNat_ofNat,twins,Nat.div_div_eq_div_mul,two_pow_64]
    rcases Nat.mod_two_eq_zero_or_one (z.toNat/64) with h|h
    · rw [h,ite_eq_left rfl,show (signExtend12 3808).toNat = 18446744073709551328 by decide]
      omega
    · rw [h,ite_eq_right (by decide : (1:Nat) ≠ 0),show (signExtend12 288).toNat = 288 by decide]
      omega
  · change (if z.toNat/32%2 = z.toNat/64%2 then s.getReg .x0 + signExtend12 1792 + signExtend12 0
        else base + (if z.toNat/64%2 = 0 then signExtend12 4064 else signExtend12 64)) =
          bv (chosenAt z.toNat)
    rw [d,sp,show signExtend12 0 = 0#64 by decide,BitVec.add_zero,chosenAt]
    split <;> rfl

/-- The branch records both pointers. The height-five writer reads through x3,
leaving x27 for the next writer and x6 for the height-seven merge. -/
def BlockCursor (s : MachineState) : Prop :=
  s.getReg .x6 = (s.getReg .x19 >>> (7 : Nat)) * s.getReg .x4 + s.getReg .x8

def sixPtr (i : Nat) := 4848661456 + 92160*(i/128) - 32*(i/64%2)

def CachedCursors (s : MachineState) : Prop :=
  BlockCursor s ∧ s.getReg .x27 = bv (sixPtr (s.getReg .x19).toNat)

theorem BlockCursor.move {s t : MachineState} (h : BlockCursor s) (k : Stable s t)
    (x6 : t.getReg .x6 = s.getReg .x6) : BlockCursor t := by
  have a : t.getReg .x4 = s.getReg .x4 := congrArg (fun w : Word × Word × Word × Word × Word × Word => w.1) k.hi
  have b : t.getReg .x8 = s.getReg .x8 := congrArg (fun w : Word × Word × Word × Word × Word × Word => w.2.2.2.1) k.hi
  unfold BlockCursor; rw [x6,k.x19,a,b]; exact h

theorem cached_cursors {s w t : MachineState} (lo : Low s) (k : Consts s)
    (same : SameRegs (cacheState s) w) (st : Stable w t)
    (keep6 : t.getReg .x6 = w.getReg .x6) (keep27 : t.getReg .x27 = w.getReg .x27) :
    CachedCursors t := by
  have x6 := keep6.trans (same.reg .x6)
  have x27 := keep27.trans (same.reg .x27)
  have st' := same.stable.trans st
  refine ⟨BlockCursor.move (s := cacheState s) rfl st' x6,?_⟩
  rw [x27,st'.x19]
  let z := s.getReg .x19
  change (z >>> (7 : Nat)) * s.getReg .x4 + s.getReg .x8 +
    (if z.toNat/64%2 = 0 then signExtend12 0 else signExtend12 4064) = bv (sixPtr z.toNat)
  have sz : z.toNat < 16777216 := lo.idx
  have e : (z >>> (7 : Nat)).toNat = z.toNat/128 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  apply BitVec.eq_of_toNat_eq
  rw [k.x4,k.x8,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,e,
    show (92160#64).toNat = 92160 from rfl,show (4848661456#64).toNat = 4848661456 from rfl,
    bv,BitVec.toNat_ofNat,two_pow_64,sixPtr]
  rcases Nat.mod_two_eq_zero_or_one (z.toNat/64) with h|h
  · rw [h,ite_eq_left rfl,show (signExtend12 0).toNat = 0 by decide]
    omega
  · rw [h,ite_eq_right (by decide : (1:Nat) ≠ 0),show (signExtend12 4064).toNat = 18446744073709551584 by decide]
    omega

theorem cachedB {s : MachineState} {a b u : Nat} (pc : At 3200 s) (lo : Low s) (k : Consts s)
    (cur : CursorX a b u s) (hu : u < 64) (aw : Space a 392) (bw : Window b) :
    Seg s (34+5*((u+48)/64)) 1 (fun t => At 3239 t ∧ Keep s t ∧ CachedCursors t ∧
      Cursor a (b+8*((u+48)/64)) ((u+48)%64) t) := by
  let i := (s.getReg .x19).toNat
  let t := cacheState s
  have hi : i < 16777216 := lo.idx
  obtain ⟨x,y,r⟩ := cache_regs lo k
  have row : Row (twins (i/64)) 1792 (t.getReg .x6).toNat t := row_any _ _ lo.tag x lo.bytes y lo.kind
  have code := cache_seg pc lo.bytes
  rw [show 34+5*((u+48)/64)=14+(8+(1+(11+5*((u+48)/64)))) by omega]
  refine code.bind (a := 8+(1+(11+5*((u+48)/64)))) (b := 1) ?_
  rintro _ ⟨pt,rfl⟩
  refine (compress (p := 3221) pt cache_hash row (by unfold twins;omega) (by decide)
    (by unfold twins;omega) (by decide)).bind (a := 1+(11+5*((u+48)/64))) (b := 0) ?_
  rintro v ⟨pv,kv⟩
  refine (trim pv cache_trim (row.move kv).dst (by decide) (by decide)).bind (a := 11+5*((u+48)/64)) (b := 0) ?_
  rintro w ⟨pw,kw⟩
  have keep := kv.trans kw
  have cw : CursorX a b u w := ⟨(keep.reg _).trans cur.fast,(keep.reg _).trans cur.slow,(keep.reg _).trans cur.used⟩
  have read : Readable (chosenAt i) := by unfold chosenAt Readable spare; split <;> constructor <;> omega
  apply (field_stepB (p := 3223) pw cache_field (by decide) hu (by decide) (row.move keep).bytes cw
    ((keep.reg .x3).trans r) (aw.field (by decide) (by decide)) (by decide) (by decide) bw read).imp
  rintro z ⟨pz,⟨kz,k6,k27⟩,cz⟩
  exact ⟨pz,(cache_keep s).trans (keep.keepR.trans kz.keepR),cached_cursors lo k keep kz k6 k27,cz⟩

theorem pair45 : Piece (fun s => (Low s ∧ ∃ x, RootIn x s) ∧ Consts s)
    (fun s => (Low s ∧ Consts s) ∧ CachedCursors s) 3185 3239 (48+48) 51 2 := by
  intro s a b u pc g cur hu aw bw
  obtain ⟨⟨lo,x,inp⟩,k⟩ := g
  have sum : (u+48)/64 + ((u+48)%64+48)/64 = (u+(48+48))/64 := by omega
  have rem : ((u+48)%64+48)%64 = (u+(48+48))%64 := by omega
  rw [show 51+5*((u+(48+48))/64) = (17+5*((u+48)/64))+(34+5*(((u+48)%64+48)/64)) by omega,
    show (2:Nat) = 1+1 from rfl]
  have bw1 : Window (b+8*((u+48)/64)) :=
    (bw.next (8*((u+48)/64)) (8*(((u+48)%64+48)/64)) (by omega) (by omega)).front
  refine (rootA_seg (p := 3185) (d := 128) (r := 48) pc (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) hu (by decide) cur inp
    (aw.field (by decide) (by decide)) (by decide) bw.front).bind ?_
  rintro v ⟨pv,kv,cv⟩
  apply (cachedB pv (lo.keep kv) (k.move kv.save.rest) cv (by omega) aw bw1).imp
  rintro w ⟨pw,kw,block,cw⟩
  have keep := kv.trans kw
  refine ⟨pw,⟨⟨lo.keep keep,k.move keep.save.rest⟩,block⟩,keep.save.rest,?_⟩
  rw [← rem,show b+8*((u+(48+48))/64) = b+8*((u+48)/64)+8*(((u+48)%64+48)/64) by omega]
  exact cw

/-- Reuse the cursor carried through the preceding pair. The public bit
selects one ADD or SUB; both arms use five ordinary instructions including
the join jump of its arm; both jumps land on the shared ADDI at word 3267. -/
private def sevenFinish (s : MachineState) (a : Word) : MachineState :=
  let t := s.setReg .x1 (s.getReg .x19 &&& signExtend12 128)
  let b := (t.setReg .x10 a).setPC 17164
  (b.setReg .x12 (b.getReg .x15 + signExtend12 200)).setPC 17168

def sevenState (s : MachineState) : MachineState :=
  sevenFinish s (if (s.getReg .x19).toNat / 128 % 2 = 0 then s.getReg .x6 + s.getReg .x4
                 else s.getReg .x6 - s.getReg .x4)

private theorem strideBit (x : Word) :
    x &&& signExtend12 128 = bv (128 * (x.toNat / 128 % 2)) := by
  have eq : x &&& signExtend12 128 = ((x >>> (7 : Nat)) &&& signExtend12 1) <<< (7 : Nat) := by
    rw [show signExtend12 128 = 128#64 by decide, show signExtend12 1 = 1#64 by decide]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_ofNat]
    interval_cases j <;> simp [Nat.testBit]
  rw [eq,getBit,show (2:Nat)^7 = 128 by decide]
  rcases Nat.mod_two_eq_zero_or_one (x.toNat / 128) with h|h <;> rw [h] <;> decide

theorem seven_walk {s : MachineState} (pc : At 3256 s) : CacheWalk s (sevenState s) 5 := by
  have hpc : s.pc = 17120#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (s.setReg .x1 (s.getReg .x19 &&& signExtend12 128)).setPC 17124
  have entry : ordinaryStep s (.base (.ANDI .x1 .x19 128)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  refine CacheWalk.step (n:=4) (i:=.ANDI .x1 .x19 128) pc (by decide +kernel) (by simp) entry rfl ?_
  have mask : u.getReg .x1 = bv (128 * ((s.getReg .x19).toNat / 128 % 2)) := strideBit _
  rcases Nat.mod_two_eq_zero_or_one ((s.getReg .x19).toNat / 128) with h|h
  · let v := u.setPC 17128
    let a := (v.setReg .x10 (s.getReg .x6 + s.getReg .x4)).setPC 17132
    let b := a.setPC 17164
    have br : ordinaryStep u (.base (.BNE .x1 .x0 12)) = some v := by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,mask,h]; rfl
    refine CacheWalk.step (p:=3257) (n:=3) (i:=.BNE .x1 .x0 12) rfl (by decide +kernel) (by simp) br rfl ?_
    refine CacheWalk.step (p:=3258) (n:=2) (i:=.ADD .x10 .x6 .x4) (v:=a) rfl (by decide +kernel) (by simp) rfl rfl ?_
    refine CacheWalk.step (p:=3259) (n:=1) (i:=.JAL .x0 32) (v:=b) rfl (by decide +kernel) (by simp) rfl rfl ?_
    refine CacheWalk.step (p:=3267) (n:=0) (i:=.ADDI .x12 .x15 200) (v:=sevenState s) rfl (by decide +kernel) (by simp) ?_ rfl CacheWalk.done
    rw [sevenState,ite_eq_left h]; rfl
  · let v := u.setPC 17136
    let a := (v.setReg .x10 (s.getReg .x6 - s.getReg .x4)).setPC 17140
    let b := a.setPC 17164
    have br : ordinaryStep u (.base (.BNE .x1 .x0 12)) = some v := by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,mask,h]; rfl
    refine CacheWalk.step (p:=3257) (n:=3) (i:=.BNE .x1 .x0 12) rfl (by decide +kernel) (by simp) br rfl ?_
    refine CacheWalk.step (p:=3260) (n:=2) (i:=.SUB .x10 .x6 .x4) (v:=a) rfl (by decide +kernel) (by simp) rfl rfl ?_
    refine CacheWalk.step (p:=3261) (n:=1) (i:=.JAL .x0 24) (v:=b) rfl (by decide +kernel) (by simp) rfl rfl ?_
    refine CacheWalk.step (p:=3267) (n:=0) (i:=.ADDI .x12 .x15 200) (v:=sevenState s) rfl (by decide +kernel) (by simp) ?_ rfl CacheWalk.done
    rw [sevenState,ite_eq_right (by omega)]; rfl

theorem xor_parts (n : Nat) : (n ^^^ 1) / 2 = n / 2 ∧ (n ^^^ 1) % 2 = 1 - n % 2 := by
  have half : (n ^^^ 1) / 2 = n / 2 := by
    have := Nat.shiftRight_xor_distrib (a := n) (b := 1) (i := 1)
    simpa [Nat.shiftRight_eq_div_pow] using this
  have md : (n ^^^ 1) % 2^1 = (n % 2^1) ^^^ (1 % 2^1) := Nat.xor_mod_two_pow
  rw [Nat.pow_one] at md
  refine ⟨half,?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [md,h] <;> rfl

def sevenX (n : Nat) := 4848661456+92160*((n/128) ^^^ 1)

/-- The sibling is exactly the pair in the adjacent block with bit zero flipped. -/
theorem x_seven {s : MachineState} (base : BlockCursor s)
    (x4 : s.getReg .x4 = 92160#64) (x8 : s.getReg .x8 = 4848661456#64) :
    (sevenState s).getReg .x10 = bv (sevenX (s.getReg .x19).toNat) := by
  let z := s.getReg .x19
  change (if z.toNat / 128 % 2 = 0 then s.getReg .x6 + s.getReg .x4
          else s.getReg .x6 - s.getReg .x4) = bv (sevenX z.toNat)
  unfold BlockCursor at base
  rw [base,x4,x8]
  have hz : s.getReg .x19 >>> (7:Nat) = bv (z.toNat/128) := by
    have eq : (s.getReg .x19 >>> (7:Nat)).toNat = z.toNat/128 := by
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rw [← eq,bv,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  obtain ⟨half,low⟩ := xor_parts (z.toNat/128)
  rw [hz,sevenX]
  split
  · rw [bv,BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat,BitVec.ofNat_add_ofNat]
    apply congrArg (BitVec.ofNat 64); omega
  · rw [bv,BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat,
      BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega)]
    apply congrArg (BitVec.ofNat 64); omega

theorem sevenState_mem (s : MachineState) : (sevenState s).mem = s.mem := rfl

theorem seven_row {s : MachineState} {a : Nat} (h15 : s.getReg .x15 = bv a)
    (base : BlockCursor s) (tag : s.getReg .x5 = 0) (len : s.getReg .x11 = 64)
    (kind : s.getReg .x13 = 0) (x4 : s.getReg .x4 = 92160#64) (x8 : s.getReg .x8 = 4848661456#64) :
    Row (sevenX (s.getReg .x19).toNat) (a+200) (s.getReg .x6).toNat (sevenState s) := by
  refine ⟨tag,x_seven base x4 x8,len,?_,kind,by rw [bv,BitVec.ofNat_toNat,BitVec.setWidth_eq];rfl⟩
  unfold sevenState sevenFinish
  dsimp only
  simp (disch := decide) only [MachineState.getReg_setPC, MachineState.getReg_setReg_eq,
    MachineState.getReg_setReg_ne]
  rw [h15]
  have hs : signExtend12 200 = bv 200 := by decide
  rw [hs]
  exact BitVec.ofNat_add_ofNat _ _

end C19B.Op
