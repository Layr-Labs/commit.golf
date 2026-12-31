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
  .ADDI .x12 .x0 1792, .ANDI .x1 .x19 224, .ADD .x1 .x1 .x4]

def chosenAt (i : Nat) := if i/32%2 = i/64%2 then 1792 else spare (i/64)

theorem cache_code : covers 3200 cacheCode = true := by decide +kernel
theorem cache_field : covers 3234 (fieldB 152 48) = true := by decide +kernel

/-- Word of the hash inside the arm selected by index bits five to seven. -/
def armHash (i : Nat) := 22019 + 8*(i/32%8)

theorem arm_hash (i : Nat) : atWord (armHash i) = some .ECALL := by
  have h : i/32%8 < 8 := Nat.mod_lt _ (by decide)
  unfold armHash
  generalize i/32%8 = k at h
  interval_cases k <;> decide +kernel

theorem arm_trim (i : Nat) : trimOp (armHash i + 1) 1 := by
  have h : i/32%8 < 8 := Nat.mod_lt _ (by decide)
  unfold armHash
  generalize i/32%8 = k at h
  interval_cases k <;> exact Or.inr ⟨rfl,by decide +kernel⟩

theorem cache_ok (s : MachineState) : linearOK s cacheCode := by
  simp only [cacheCode,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp

/-- Actual path from the indirect jump at word 3206 into one of eight arms
at words 22016+8k, and after the arm's hash back to word 3234. Every step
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

/-- Bits five, six and seven choose one of eight arms. `x1` holds
`92160 + 32k`, the program counter of arm `k`, so one indirect jump replaces
both branch levels and the later height-seven branch. The arm sets the three
sources and stops at its own hash, at program counter `92172 + 32k`. -/
def cacheRoute (s : MachineState) : MachineState :=
  let i := (s.getReg .x19).toNat
  let a := s.getReg .x6 + (if i/64%2 = 0 then signExtend12 3808 else signExtend12 288)
  let p := s.getReg .x6 + (if i/64%2 = 0 then signExtend12 0 else signExtend12 4064)
  let b := if i/32%2 = i/64%2 then s.getReg .x12 + signExtend12 0
    else s.getReg .x6 + (if i/64%2 = 0 then signExtend12 4064 else signExtend12 64)
  (((s.setReg .x10 a).setReg .x27 p).setReg .x3 b).setPC (bv (92172 + 32*(i/32%8)))

def cacheState (s : MachineState) := cacheRoute (seq s cacheCode)

/-- After the arm's hash and trim: `x10` becomes the opposite 128-leaf block,
the height-seven source, and the arm jumps back to the shared writers. -/
def sevenRoute (s : MachineState) : MachineState :=
  (s.setReg .x10 (if (s.getReg .x19).toNat/128%2 = 0 then s.getReg .x6 + s.getReg .x4
    else s.getReg .x6 - s.getReg .x4)).setPC (17032#64)

private theorem cacheMask (x : Word) :
    x &&& signExtend12 224 = bv (32*(x.toNat/32%8)) := by
  have bits : x &&& signExtend12 224 = ((x >>> (5:Nat)) &&& 7#64) <<< (5:Nat) := by
    rw [show signExtend12 224 = 224#64 by decide]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_ofNat]
    interval_cases j <;> simp [Nat.testBit]
  rw [bits]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_and,
    show (7#64).toNat = 2^3-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,bv,BitVec.toNat_ofNat,
    Nat.mul_comm]

private theorem cacheRegPC (s : MachineState) (x y : Word) (r : Reg) :
    (s.setPC x).setReg r y = (s.setReg r y).setPC x := by cases r <;> rfl

private theorem cachePC (s : MachineState) (x y : Word) :
    (s.setPC x).setPC y = s.setPC y := rfl

private theorem cacheQ0 (s : MachineState) (pc : At 3206 s)
    (sel : s.getReg .x1 = 92160#64) (arm : (s.getReg .x19).toNat/32%8 = 0)
    (lo : (s.getReg .x19).toNat/32%2 = 0) (hi : (s.getReg .x19).toNat/64%2 = 0) :
    CacheWalk s (cacheRoute s) 4 := by
  let u := s.setPC (92160#64)
  let v := (u.setReg .x10 (u.getReg .x6 + signExtend12 3808)).setPC (92164#64)
  let w := (v.setReg .x27 (v.getReg .x6 + signExtend12 0)).setPC (92168#64)
  have first : ordinaryStep s (.base (.JALR .x0 .x1 0)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,sel] <;> rfl
  have finish : ordinaryStep w (.base (.ADDI .x3 .x12 0)) = some (cacheRoute s) := by
    have step : ordinaryStep w (.base (.ADDI .x3 .x12 0)) =
        some ((w.setReg .x3 (w.getReg .x12 + signExtend12 0)).setPC (92172#64)) := rfl
    rw [step]
    simp (disch := decide) only [cacheRoute,arm,lo,hi,↓reduceIte,w,v,u,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,cacheRegPC,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 3) (i := .JALR .x0 .x1 0) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  refine CacheWalk.step (n := 2) (p := 22016) (i := .ADDI .x10 .x6 3808) (v := v)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 1) (p := 22017) (i := .ADDI .x27 .x6 0) (v := w)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 22018) (i := .ADDI .x3 .x12 0)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem cacheQ1 (s : MachineState) (pc : At 3206 s)
    (sel : s.getReg .x1 = 92192#64) (arm : (s.getReg .x19).toNat/32%8 = 1)
    (lo : (s.getReg .x19).toNat/32%2 = 1) (hi : (s.getReg .x19).toNat/64%2 = 0) :
    CacheWalk s (cacheRoute s) 4 := by
  let u := s.setPC (92192#64)
  let v := (u.setReg .x10 (u.getReg .x6 + signExtend12 3808)).setPC (92196#64)
  let w := (v.setReg .x27 (v.getReg .x6 + signExtend12 0)).setPC (92200#64)
  have first : ordinaryStep s (.base (.JALR .x0 .x1 0)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,sel] <;> rfl
  have finish : ordinaryStep w (.base (.ADDI .x3 .x6 4064)) = some (cacheRoute s) := by
    have step : ordinaryStep w (.base (.ADDI .x3 .x6 4064)) =
        some ((w.setReg .x3 (w.getReg .x6 + signExtend12 4064)).setPC (92204#64)) := rfl
    rw [step]
    simp (disch := decide) only [cacheRoute,arm,lo,hi,↓reduceIte,w,v,u,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,cacheRegPC,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 3) (i := .JALR .x0 .x1 0) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  refine CacheWalk.step (n := 2) (p := 22024) (i := .ADDI .x10 .x6 3808) (v := v)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 1) (p := 22025) (i := .ADDI .x27 .x6 0) (v := w)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 22026) (i := .ADDI .x3 .x6 4064)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem cacheQ2 (s : MachineState) (pc : At 3206 s)
    (sel : s.getReg .x1 = 92224#64) (arm : (s.getReg .x19).toNat/32%8 = 2)
    (lo : (s.getReg .x19).toNat/32%2 = 0) (hi : (s.getReg .x19).toNat/64%2 = 1) :
    CacheWalk s (cacheRoute s) 4 := by
  let u := s.setPC (92224#64)
  let v := (u.setReg .x10 (u.getReg .x6 + signExtend12 288)).setPC (92228#64)
  let w := (v.setReg .x27 (v.getReg .x6 + signExtend12 4064)).setPC (92232#64)
  have first : ordinaryStep s (.base (.JALR .x0 .x1 0)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,sel] <;> rfl
  have finish : ordinaryStep w (.base (.ADDI .x3 .x6 64)) = some (cacheRoute s) := by
    have step : ordinaryStep w (.base (.ADDI .x3 .x6 64)) =
        some ((w.setReg .x3 (w.getReg .x6 + signExtend12 64)).setPC (92236#64)) := rfl
    rw [step]
    simp (disch := decide) only [cacheRoute,arm,lo,hi,↓reduceIte,w,v,u,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,cacheRegPC,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 3) (i := .JALR .x0 .x1 0) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  refine CacheWalk.step (n := 2) (p := 22032) (i := .ADDI .x10 .x6 288) (v := v)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 1) (p := 22033) (i := .ADDI .x27 .x6 4064) (v := w)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 22034) (i := .ADDI .x3 .x6 64)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem cacheQ3 (s : MachineState) (pc : At 3206 s)
    (sel : s.getReg .x1 = 92256#64) (arm : (s.getReg .x19).toNat/32%8 = 3)
    (lo : (s.getReg .x19).toNat/32%2 = 1) (hi : (s.getReg .x19).toNat/64%2 = 1) :
    CacheWalk s (cacheRoute s) 4 := by
  let u := s.setPC (92256#64)
  let v := (u.setReg .x10 (u.getReg .x6 + signExtend12 288)).setPC (92260#64)
  let w := (v.setReg .x27 (v.getReg .x6 + signExtend12 4064)).setPC (92264#64)
  have first : ordinaryStep s (.base (.JALR .x0 .x1 0)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,sel] <;> rfl
  have finish : ordinaryStep w (.base (.ADDI .x3 .x12 0)) = some (cacheRoute s) := by
    have step : ordinaryStep w (.base (.ADDI .x3 .x12 0)) =
        some ((w.setReg .x3 (w.getReg .x12 + signExtend12 0)).setPC (92268#64)) := rfl
    rw [step]
    simp (disch := decide) only [cacheRoute,arm,lo,hi,↓reduceIte,w,v,u,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,cacheRegPC,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 3) (i := .JALR .x0 .x1 0) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  refine CacheWalk.step (n := 2) (p := 22040) (i := .ADDI .x10 .x6 288) (v := v)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 1) (p := 22041) (i := .ADDI .x27 .x6 4064) (v := w)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 22042) (i := .ADDI .x3 .x12 0)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem cacheQ4 (s : MachineState) (pc : At 3206 s)
    (sel : s.getReg .x1 = 92288#64) (arm : (s.getReg .x19).toNat/32%8 = 4)
    (lo : (s.getReg .x19).toNat/32%2 = 0) (hi : (s.getReg .x19).toNat/64%2 = 0) :
    CacheWalk s (cacheRoute s) 4 := by
  let u := s.setPC (92288#64)
  let v := (u.setReg .x10 (u.getReg .x6 + signExtend12 3808)).setPC (92292#64)
  let w := (v.setReg .x27 (v.getReg .x6 + signExtend12 0)).setPC (92296#64)
  have first : ordinaryStep s (.base (.JALR .x0 .x1 0)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,sel] <;> rfl
  have finish : ordinaryStep w (.base (.ADDI .x3 .x12 0)) = some (cacheRoute s) := by
    have step : ordinaryStep w (.base (.ADDI .x3 .x12 0)) =
        some ((w.setReg .x3 (w.getReg .x12 + signExtend12 0)).setPC (92300#64)) := rfl
    rw [step]
    simp (disch := decide) only [cacheRoute,arm,lo,hi,↓reduceIte,w,v,u,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,cacheRegPC,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 3) (i := .JALR .x0 .x1 0) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  refine CacheWalk.step (n := 2) (p := 22048) (i := .ADDI .x10 .x6 3808) (v := v)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 1) (p := 22049) (i := .ADDI .x27 .x6 0) (v := w)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 22050) (i := .ADDI .x3 .x12 0)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem cacheQ5 (s : MachineState) (pc : At 3206 s)
    (sel : s.getReg .x1 = 92320#64) (arm : (s.getReg .x19).toNat/32%8 = 5)
    (lo : (s.getReg .x19).toNat/32%2 = 1) (hi : (s.getReg .x19).toNat/64%2 = 0) :
    CacheWalk s (cacheRoute s) 4 := by
  let u := s.setPC (92320#64)
  let v := (u.setReg .x10 (u.getReg .x6 + signExtend12 3808)).setPC (92324#64)
  let w := (v.setReg .x27 (v.getReg .x6 + signExtend12 0)).setPC (92328#64)
  have first : ordinaryStep s (.base (.JALR .x0 .x1 0)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,sel] <;> rfl
  have finish : ordinaryStep w (.base (.ADDI .x3 .x6 4064)) = some (cacheRoute s) := by
    have step : ordinaryStep w (.base (.ADDI .x3 .x6 4064)) =
        some ((w.setReg .x3 (w.getReg .x6 + signExtend12 4064)).setPC (92332#64)) := rfl
    rw [step]
    simp (disch := decide) only [cacheRoute,arm,lo,hi,↓reduceIte,w,v,u,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,cacheRegPC,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 3) (i := .JALR .x0 .x1 0) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  refine CacheWalk.step (n := 2) (p := 22056) (i := .ADDI .x10 .x6 3808) (v := v)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 1) (p := 22057) (i := .ADDI .x27 .x6 0) (v := w)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 22058) (i := .ADDI .x3 .x6 4064)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem cacheQ6 (s : MachineState) (pc : At 3206 s)
    (sel : s.getReg .x1 = 92352#64) (arm : (s.getReg .x19).toNat/32%8 = 6)
    (lo : (s.getReg .x19).toNat/32%2 = 0) (hi : (s.getReg .x19).toNat/64%2 = 1) :
    CacheWalk s (cacheRoute s) 4 := by
  let u := s.setPC (92352#64)
  let v := (u.setReg .x10 (u.getReg .x6 + signExtend12 288)).setPC (92356#64)
  let w := (v.setReg .x27 (v.getReg .x6 + signExtend12 4064)).setPC (92360#64)
  have first : ordinaryStep s (.base (.JALR .x0 .x1 0)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,sel] <;> rfl
  have finish : ordinaryStep w (.base (.ADDI .x3 .x6 64)) = some (cacheRoute s) := by
    have step : ordinaryStep w (.base (.ADDI .x3 .x6 64)) =
        some ((w.setReg .x3 (w.getReg .x6 + signExtend12 64)).setPC (92364#64)) := rfl
    rw [step]
    simp (disch := decide) only [cacheRoute,arm,lo,hi,↓reduceIte,w,v,u,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,cacheRegPC,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 3) (i := .JALR .x0 .x1 0) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  refine CacheWalk.step (n := 2) (p := 22064) (i := .ADDI .x10 .x6 288) (v := v)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 1) (p := 22065) (i := .ADDI .x27 .x6 4064) (v := w)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 22066) (i := .ADDI .x3 .x6 64)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem cacheQ7 (s : MachineState) (pc : At 3206 s)
    (sel : s.getReg .x1 = 92384#64) (arm : (s.getReg .x19).toNat/32%8 = 7)
    (lo : (s.getReg .x19).toNat/32%2 = 1) (hi : (s.getReg .x19).toNat/64%2 = 1) :
    CacheWalk s (cacheRoute s) 4 := by
  let u := s.setPC (92384#64)
  let v := (u.setReg .x10 (u.getReg .x6 + signExtend12 288)).setPC (92388#64)
  let w := (v.setReg .x27 (v.getReg .x6 + signExtend12 4064)).setPC (92392#64)
  have first : ordinaryStep s (.base (.JALR .x0 .x1 0)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,sel] <;> rfl
  have finish : ordinaryStep w (.base (.ADDI .x3 .x12 0)) = some (cacheRoute s) := by
    have step : ordinaryStep w (.base (.ADDI .x3 .x12 0)) =
        some ((w.setReg .x3 (w.getReg .x12 + signExtend12 0)).setPC (92396#64)) := rfl
    rw [step]
    simp (disch := decide) only [cacheRoute,arm,lo,hi,↓reduceIte,w,v,u,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,cacheRegPC,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 3) (i := .JALR .x0 .x1 0) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  refine CacheWalk.step (n := 2) (p := 22072) (i := .ADDI .x10 .x6 288) (v := v)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 1) (p := 22073) (i := .ADDI .x27 .x6 4064) (v := w)
    rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 22074) (i := .ADDI .x3 .x12 0)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

theorem cache_walk (s : MachineState) (pc : At 3206 (seq s cacheCode))
    (x4 : s.getReg .x4 = 92160#64) : CacheWalk (seq s cacheCode) (cacheState s) 4 := by
  let t := seq s cacheCode
  let i := (t.getReg .x19).toNat
  have sel : t.getReg .x1 = bv (32*(i/32%8)) + 92160#64 := by
    change (t.getReg .x19 &&& signExtend12 224) + s.getReg .x4 = _
    rw [cacheMask,x4]
  have cases8 : i/32%8=0 ∨ i/32%8=1 ∨ i/32%8=2 ∨ i/32%8=3 ∨
      i/32%8=4 ∨ i/32%8=5 ∨ i/32%8=6 ∨ i/32%8=7 := by omega
  rcases cases8 with h|h|h|h|h|h|h|h
  · exact cacheQ0 t pc (by rw [sel,h]; decide) h
      (show i/32%2=0 by omega) (show i/64%2=0 by omega)
  · exact cacheQ1 t pc (by rw [sel,h]; decide) h
      (show i/32%2=1 by omega) (show i/64%2=0 by omega)
  · exact cacheQ2 t pc (by rw [sel,h]; decide) h
      (show i/32%2=0 by omega) (show i/64%2=1 by omega)
  · exact cacheQ3 t pc (by rw [sel,h]; decide) h
      (show i/32%2=1 by omega) (show i/64%2=1 by omega)
  · exact cacheQ4 t pc (by rw [sel,h]; decide) h
      (show i/32%2=0 by omega) (show i/64%2=0 by omega)
  · exact cacheQ5 t pc (by rw [sel,h]; decide) h
      (show i/32%2=1 by omega) (show i/64%2=0 by omega)
  · exact cacheQ6 t pc (by rw [sel,h]; decide) h
      (show i/32%2=0 by omega) (show i/64%2=1 by omega)
  · exact cacheQ7 t pc (by rw [sel,h]; decide) h
      (show i/32%2=1 by omega) (show i/64%2=1 by omega)

theorem cache_at (s : MachineState) : At (armHash (s.getReg .x19).toNat) (cacheState s) := by
  have h : (s.getReg .x19).toNat/32%8 < 8 := Nat.mod_lt _ (by decide)
  change (bv (92172 + 32*((s.getReg .x19).toNat/32%8))).toNat =
    4096 + 4*(22019 + 8*((s.getReg .x19).toNat/32%8))
  rw [bv,BitVec.toNat_ofNat,two_pow_64]; omega

theorem cache_seg {s : MachineState} (pc : At 3200 s) (x4 : s.getReg .x4 = 92160#64) :
    Seg s 13 0 (fun t => t = cacheState s) := by
  refine (straight pc cache_code (cache_ok s)).bind (a := 4) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  exact (cache_walk s pt x4).seg

private theorem armT0 (s : MachineState) (pc : At 22021 s)
    (top : (s.getReg .x19).toNat/128%2 = 0) : CacheWalk s (sevenRoute s) 2 := by
  have hpc : s.pc = 92180#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (s.setReg .x10 (s.getReg .x6 + s.getReg .x4)).setPC (92184#64)
  have first : ordinaryStep s (.base (.ADD .x10 .x6 .x4)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  have land : (92184#64 : Word) + signExtend21 2022000 = 17032#64 := by decide +kernel
  have jump : ordinaryStep u (.base (.JAL .x0 2022000)) = some (u.setPC 17032) :=
    congrArg (fun q => some (u.setPC q)) land
  have finish : ordinaryStep u (.base (.JAL .x0 2022000)) = some (sevenRoute s) := by
    rw [jump]
    simp (disch := decide) only [sevenRoute,top,↓reduceIte,u,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 1) (i := .ADD .x10 .x6 .x4) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  exact CacheWalk.step (n := 0) (p := 22022) (i := .JAL .x0 2022000)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem armT1 (s : MachineState) (pc : At 22029 s)
    (top : (s.getReg .x19).toNat/128%2 = 0) : CacheWalk s (sevenRoute s) 2 := by
  have hpc : s.pc = 92212#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (s.setReg .x10 (s.getReg .x6 + s.getReg .x4)).setPC (92216#64)
  have first : ordinaryStep s (.base (.ADD .x10 .x6 .x4)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  have land : (92216#64 : Word) + signExtend21 2021968 = 17032#64 := by decide +kernel
  have jump : ordinaryStep u (.base (.JAL .x0 2021968)) = some (u.setPC 17032) :=
    congrArg (fun q => some (u.setPC q)) land
  have finish : ordinaryStep u (.base (.JAL .x0 2021968)) = some (sevenRoute s) := by
    rw [jump]
    simp (disch := decide) only [sevenRoute,top,↓reduceIte,u,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 1) (i := .ADD .x10 .x6 .x4) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  exact CacheWalk.step (n := 0) (p := 22030) (i := .JAL .x0 2021968)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem armT2 (s : MachineState) (pc : At 22037 s)
    (top : (s.getReg .x19).toNat/128%2 = 0) : CacheWalk s (sevenRoute s) 2 := by
  have hpc : s.pc = 92244#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (s.setReg .x10 (s.getReg .x6 + s.getReg .x4)).setPC (92248#64)
  have first : ordinaryStep s (.base (.ADD .x10 .x6 .x4)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  have land : (92248#64 : Word) + signExtend21 2021936 = 17032#64 := by decide +kernel
  have jump : ordinaryStep u (.base (.JAL .x0 2021936)) = some (u.setPC 17032) :=
    congrArg (fun q => some (u.setPC q)) land
  have finish : ordinaryStep u (.base (.JAL .x0 2021936)) = some (sevenRoute s) := by
    rw [jump]
    simp (disch := decide) only [sevenRoute,top,↓reduceIte,u,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 1) (i := .ADD .x10 .x6 .x4) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  exact CacheWalk.step (n := 0) (p := 22038) (i := .JAL .x0 2021936)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem armT3 (s : MachineState) (pc : At 22045 s)
    (top : (s.getReg .x19).toNat/128%2 = 0) : CacheWalk s (sevenRoute s) 2 := by
  have hpc : s.pc = 92276#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (s.setReg .x10 (s.getReg .x6 + s.getReg .x4)).setPC (92280#64)
  have first : ordinaryStep s (.base (.ADD .x10 .x6 .x4)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  have land : (92280#64 : Word) + signExtend21 2021904 = 17032#64 := by decide +kernel
  have jump : ordinaryStep u (.base (.JAL .x0 2021904)) = some (u.setPC 17032) :=
    congrArg (fun q => some (u.setPC q)) land
  have finish : ordinaryStep u (.base (.JAL .x0 2021904)) = some (sevenRoute s) := by
    rw [jump]
    simp (disch := decide) only [sevenRoute,top,↓reduceIte,u,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 1) (i := .ADD .x10 .x6 .x4) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  exact CacheWalk.step (n := 0) (p := 22046) (i := .JAL .x0 2021904)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem armT4 (s : MachineState) (pc : At 22053 s)
    (top : (s.getReg .x19).toNat/128%2 = 1) : CacheWalk s (sevenRoute s) 2 := by
  have hpc : s.pc = 92308#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (s.setReg .x10 (s.getReg .x6 - s.getReg .x4)).setPC (92312#64)
  have first : ordinaryStep s (.base (.SUB .x10 .x6 .x4)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  have land : (92312#64 : Word) + signExtend21 2021872 = 17032#64 := by decide +kernel
  have jump : ordinaryStep u (.base (.JAL .x0 2021872)) = some (u.setPC 17032) :=
    congrArg (fun q => some (u.setPC q)) land
  have finish : ordinaryStep u (.base (.JAL .x0 2021872)) = some (sevenRoute s) := by
    rw [jump]
    simp (disch := decide) only [sevenRoute,top,↓reduceIte,u,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 1) (i := .SUB .x10 .x6 .x4) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  exact CacheWalk.step (n := 0) (p := 22054) (i := .JAL .x0 2021872)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem armT5 (s : MachineState) (pc : At 22061 s)
    (top : (s.getReg .x19).toNat/128%2 = 1) : CacheWalk s (sevenRoute s) 2 := by
  have hpc : s.pc = 92340#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (s.setReg .x10 (s.getReg .x6 - s.getReg .x4)).setPC (92344#64)
  have first : ordinaryStep s (.base (.SUB .x10 .x6 .x4)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  have land : (92344#64 : Word) + signExtend21 2021840 = 17032#64 := by decide +kernel
  have jump : ordinaryStep u (.base (.JAL .x0 2021840)) = some (u.setPC 17032) :=
    congrArg (fun q => some (u.setPC q)) land
  have finish : ordinaryStep u (.base (.JAL .x0 2021840)) = some (sevenRoute s) := by
    rw [jump]
    simp (disch := decide) only [sevenRoute,top,↓reduceIte,u,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 1) (i := .SUB .x10 .x6 .x4) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  exact CacheWalk.step (n := 0) (p := 22062) (i := .JAL .x0 2021840)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem armT6 (s : MachineState) (pc : At 22069 s)
    (top : (s.getReg .x19).toNat/128%2 = 1) : CacheWalk s (sevenRoute s) 2 := by
  have hpc : s.pc = 92372#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (s.setReg .x10 (s.getReg .x6 - s.getReg .x4)).setPC (92376#64)
  have first : ordinaryStep s (.base (.SUB .x10 .x6 .x4)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  have land : (92376#64 : Word) + signExtend21 2021808 = 17032#64 := by decide +kernel
  have jump : ordinaryStep u (.base (.JAL .x0 2021808)) = some (u.setPC 17032) :=
    congrArg (fun q => some (u.setPC q)) land
  have finish : ordinaryStep u (.base (.JAL .x0 2021808)) = some (sevenRoute s) := by
    rw [jump]
    simp (disch := decide) only [sevenRoute,top,↓reduceIte,u,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 1) (i := .SUB .x10 .x6 .x4) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  exact CacheWalk.step (n := 0) (p := 22070) (i := .JAL .x0 2021808)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem armT7 (s : MachineState) (pc : At 22077 s)
    (top : (s.getReg .x19).toNat/128%2 = 1) : CacheWalk s (sevenRoute s) 2 := by
  have hpc : s.pc = 92404#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (s.setReg .x10 (s.getReg .x6 - s.getReg .x4)).setPC (92408#64)
  have first : ordinaryStep s (.base (.SUB .x10 .x6 .x4)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  have land : (92408#64 : Word) + signExtend21 2021776 = 17032#64 := by decide +kernel
  have jump : ordinaryStep u (.base (.JAL .x0 2021776)) = some (u.setPC 17032) :=
    congrArg (fun q => some (u.setPC q)) land
  have finish : ordinaryStep u (.base (.JAL .x0 2021776)) = some (sevenRoute s) := by
    rw [jump]
    simp (disch := decide) only [sevenRoute,top,↓reduceIte,u,cachePC]
    <;> rfl
  refine CacheWalk.step (n := 1) (i := .SUB .x10 .x6 .x4) (v := u) pc (by decide +kernel) (by simp) first rfl ?_
  exact CacheWalk.step (n := 0) (p := 22078) (i := .JAL .x0 2021776)
    rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

theorem arm_tail {s : MachineState} (pc : At (armHash (s.getReg .x19).toNat + 2) s) :
    CacheWalk s (sevenRoute s) 2 := by
  have cases8 : (s.getReg .x19).toNat/32%8=0 ∨ (s.getReg .x19).toNat/32%8=1 ∨ (s.getReg .x19).toNat/32%8=2 ∨ (s.getReg .x19).toNat/32%8=3 ∨
      (s.getReg .x19).toNat/32%8=4 ∨ (s.getReg .x19).toNat/32%8=5 ∨ (s.getReg .x19).toNat/32%8=6 ∨ (s.getReg .x19).toNat/32%8=7 := by omega
  unfold armHash at pc
  rcases cases8 with h|h|h|h|h|h|h|h
  · rw [h] at pc
    exact armT0 s pc (by omega)
  · rw [h] at pc
    exact armT1 s pc (by omega)
  · rw [h] at pc
    exact armT2 s pc (by omega)
  · rw [h] at pc
    exact armT3 s pc (by omega)
  · rw [h] at pc
    exact armT4 s pc (by omega)
  · rw [h] at pc
    exact armT5 s pc (by omega)
  · rw [h] at pc
    exact armT6 s pc (by omega)
  · rw [h] at pc
    exact armT7 s pc (by omega)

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

theorem xor_parts (n : Nat) : (n ^^^ 1) / 2 = n / 2 ∧ (n ^^^ 1) % 2 = 1 - n % 2 := by
  have half : (n ^^^ 1) / 2 = n / 2 := by
    have := Nat.shiftRight_xor_distrib (a := n) (b := 1) (i := 1)
    simpa [Nat.shiftRight_eq_div_pow] using this
  have md : (n ^^^ 1) % 2^1 = (n % 2^1) ^^^ (1 % 2^1) := Nat.xor_mod_two_pow
  rw [Nat.pow_one] at md
  refine ⟨half,?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [md,h] <;> rfl

def sevenX (n : Nat) := 4848661456+92160*((n/128) ^^^ 1)

/-- The arm records the pointers. The height-five writer reads through x3,
leaving x27 for the next writer and x10, already the opposite block, for the
height-seven merge. -/
def BlockCursor (s : MachineState) : Prop :=
  s.getReg .x10 = bv (sevenX (s.getReg .x19).toNat)

def sixPtr (i : Nat) := 4848661456 + 92160*(i/128) - 32*(i/64%2)

def CachedCursors (s : MachineState) : Prop :=
  BlockCursor s ∧ s.getReg .x27 = bv (sixPtr (s.getReg .x19).toNat)

theorem BlockCursor.move {s t : MachineState} (h : BlockCursor s) (k : Stable s t)
    (x10 : t.getReg .x10 = s.getReg .x10) : BlockCursor t := by
  unfold BlockCursor; rw [x10,k.x19]; exact h

/-- The sibling is exactly the pair in the adjacent block with bit zero flipped. -/
theorem route_seven {s w : MachineState} (k : Consts s) (same : SameRegs (cacheState s) w) :
    BlockCursor (sevenRoute w) := by
  have e19 : w.getReg .x19 = s.getReg .x19 := same.reg .x19
  have e6 : w.getReg .x6 = (s.getReg .x19 >>> (7:Nat)) * s.getReg .x4 + s.getReg .x8 := same.reg .x6
  have e4 : w.getReg .x4 = s.getReg .x4 := same.reg .x4
  change (if (w.getReg .x19).toNat / 128 % 2 = 0 then w.getReg .x6 + w.getReg .x4
      else w.getReg .x6 - w.getReg .x4) = bv (sevenX (w.getReg .x19).toNat)
  rw [e19,e6,e4,k.x4,k.x8]
  have hz : s.getReg .x19 >>> (7:Nat) = bv ((s.getReg .x19).toNat/128) := by
    have eq : (s.getReg .x19 >>> (7:Nat)).toNat = (s.getReg .x19).toNat/128 := by
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rw [← eq,bv,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  obtain ⟨half,low⟩ := xor_parts ((s.getReg .x19).toNat/128)
  rw [hz,sevenX]
  split
  · rw [bv,BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat,BitVec.ofNat_add_ofNat]
    apply congrArg (BitVec.ofNat 64); omega
  · rw [bv,BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat,
      BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega)]
    apply congrArg (BitVec.ofNat 64); omega

theorem cached_cursors {s w t : MachineState} (lo : Low s) (k : Consts s)
    (same : SameRegs (cacheState s) w) (st : Stable (sevenRoute w) t)
    (keep10 : t.getReg .x10 = (sevenRoute w).getReg .x10)
    (keep27 : t.getReg .x27 = (sevenRoute w).getReg .x27) :
    CachedCursors t := by
  have x27 : t.getReg .x27 = (cacheState s).getReg .x27 := keep27.trans (same.reg .x27)
  have e19 : t.getReg .x19 = s.getReg .x19 := st.x19.trans (same.reg .x19)
  refine ⟨BlockCursor.move (route_seven k same) st keep10,?_⟩
  rw [x27,e19]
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
    Seg s (35+5*((u+48)/64)) 1 (fun t => At 3250 t ∧ Keep s t ∧ CachedCursors t ∧
      Cursor a (b+8*((u+48)/64)) ((u+48)%64) t) := by
  let i := (s.getReg .x19).toNat
  let t := cacheState s
  have hi : i < 16777216 := lo.idx
  obtain ⟨x,y,r⟩ := cache_regs lo k
  have row : Row (twins (i/64)) 1792 (t.getReg .x6).toNat t := row_any _ _ lo.tag x lo.bytes y lo.kind
  have code := cache_seg pc k.x4
  rw [show 35+5*((u+48)/64)=13+(8+(1+(2+(11+5*((u+48)/64))))) by omega]
  refine code.bind (a := 8+(1+(2+(11+5*((u+48)/64))))) (b := 1) ?_
  rintro _ rfl
  have pt : At (armHash i) t := cache_at s
  refine (compress (p := armHash i) pt (arm_hash i) row (by unfold twins;omega) (by decide)
    (by unfold twins;omega) (by decide)).bind (a := 1+(2+(11+5*((u+48)/64)))) (b := 0) ?_
  rintro v ⟨pv,kv⟩
  refine (trim pv (arm_trim i) (row.move kv).dst (by decide) (by decide)).bind
    (a := 2+(11+5*((u+48)/64))) (b := 0) ?_
  rintro w ⟨pw,kw⟩
  have keep := kv.trans kw
  have e19 : w.getReg .x19 = s.getReg .x19 := keep.reg .x19
  have pw' : At (armHash (w.getReg .x19).toNat + 2) w := by rw [e19]; exact pw
  refine (arm_tail pw').seg.bind (a := 11+5*((u+48)/64)) (b := 0) ?_
  rintro _ rfl
  have pj : At 3234 (sevenRoute w) := rfl
  have cw : CursorX a b u w := ⟨(keep.reg _).trans cur.fast,(keep.reg _).trans cur.slow,(keep.reg _).trans cur.used⟩
  have cj : CursorX a b u (sevenRoute w) := ⟨cw.fast,cw.slow,cw.used⟩
  have x3 : (sevenRoute w).getReg .x3 = bv (chosenAt i) := (keep.reg .x3).trans r
  have bytes : (sevenRoute w).getReg .x11 = 64 := (row.move keep).bytes
  have read : Readable (chosenAt i) := by unfold chosenAt Readable spare; split <;> constructor <;> omega
  apply (field_stepB (p := 3234) pj cache_field (by decide) hu (by decide) bytes cj
    x3 (aw.field (by decide) (by decide)) (by decide) (by decide) bw read).imp
  rintro z ⟨pz,⟨kz,k10,k27⟩,cz⟩
  have kr : Keep w (sevenRoute w) :=
    ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
  exact ⟨pz,(cache_keep s).trans (keep.keepR.trans (kr.trans kz.keepR)),
    cached_cursors lo k keep kz k10 k27,cz⟩

theorem pair45 : Piece (fun s => (Low s ∧ ∃ x, RootIn x s) ∧ Consts s)
    (fun s => (Low s ∧ Consts s) ∧ CachedCursors s) 3185 3250 (48+48) 52 2 := by
  intro s a b u pc g cur hu aw bw
  obtain ⟨⟨lo,x,inp⟩,k⟩ := g
  have sum : (u+48)/64 + ((u+48)%64+48)/64 = (u+(48+48))/64 := by omega
  have rem : ((u+48)%64+48)%64 = (u+(48+48))%64 := by omega
  rw [show 52+5*((u+(48+48))/64) = (17+5*((u+48)/64))+(35+5*(((u+48)%64+48)/64)) by omega,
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

/-- The arm already left the opposite block in `x10`: only the destination
ADDI remains before the height-seven hash at word 3268. -/
def sevenState (s : MachineState) : MachineState :=
  (s.setReg .x12 (s.getReg .x15 + signExtend12 200)).setPC 17168

theorem seven_walk {s : MachineState} (pc : At 3267 s) : CacheWalk s (sevenState s) 1 := by
  have hpc : s.pc = 17164#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  have entry : ordinaryStep s (.base (.ADDI .x12 .x15 200)) = some (sevenState s) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  exact CacheWalk.step (n:=0) (i:=.ADDI .x12 .x15 200) pc (by decide +kernel) (by simp) entry rfl CacheWalk.done

theorem x_seven {s : MachineState} (base : BlockCursor s)
    (_x4 : s.getReg .x4 = 92160#64) (_x8 : s.getReg .x8 = 4848661456#64) :
    (sevenState s).getReg .x10 = bv (sevenX (s.getReg .x19).toNat) := base

theorem sevenState_mem (s : MachineState) : (sevenState s).mem = s.mem := rfl

theorem seven_row {s : MachineState} {a : Nat} (h15 : s.getReg .x15 = bv a)
    (base : BlockCursor s) (tag : s.getReg .x5 = 0) (len : s.getReg .x11 = 64)
    (kind : s.getReg .x13 = 0) (x4 : s.getReg .x4 = 92160#64) (x8 : s.getReg .x8 = 4848661456#64) :
    Row (sevenX (s.getReg .x19).toNat) (a+200) (s.getReg .x6).toNat (sevenState s) := by
  refine ⟨tag,x_seven base x4 x8,len,?_,kind,by rw [bv,BitVec.ofNat_toNat,BitVec.setWidth_eq];rfl⟩
  unfold sevenState
  simp (disch := decide) only [MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
  rw [h15]
  have hs : signExtend12 200 = bv 200 := by decide
  rw [hs]
  exact BitVec.ofNat_add_ofNat _ _

end C19B.Op
