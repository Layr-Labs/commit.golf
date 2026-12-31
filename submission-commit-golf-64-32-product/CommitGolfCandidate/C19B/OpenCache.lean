import CommitGolfCandidate.C19B.Cache
import CommitGolfCandidate.C19B.OpenRoot
import CommitGolfCandidate.C19B.OpenPair

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2400000

/-! Cut A: each of the eight 8-word arms at 22016+8k sets `x10` for the
height-five compression, runs `ECALL` and `SH x12, x0, 22` inline, then
materializes `x27`, `x3`, and the opposite-block height-seven pointer directly
in `x10` before jumping to `fieldB` at word 3234. `seven_walk` shrinks to one
instruction (`ADDI x12, x15, 200` at word 3267), saving 128 opening cycles. -/
def cacheCode : List Instr := [
  .SRLI .x6 .x19 7, .MUL .x6 .x6 .x4, .ADD .x6 .x6 .x8,
  .ADDI .x12 .x0 1792, .ANDI .x1 .x19 224, .ADD .x1 .x1 .x4]

def chosenAt (i : Nat) := if i/32%2 = i/64%2 then 1792 else spare (i/64)

theorem cache_code : covers 3200 cacheCode = true := by decide +kernel
theorem cache_field : covers 3234 (fieldB 152 48) = true := by decide +kernel

theorem cache_ok (s : MachineState) : linearOK s cacheCode := by
  simp only [cacheCode,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp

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

def cachePreRoute (s : MachineState) : MachineState :=
  let i := (s.getReg .x19).toNat
  let k := i/32%8
  let a := s.getReg .x6 + (if i/64%2 = 0 then signExtend12 3808 else signExtend12 288)
  (s.setReg .x10 a).setPC (BitVec.ofNat 64 (92164 + 32*k))

def cachePre (s : MachineState) : MachineState := cachePreRoute (seq s cacheCode)

def cachePost (w : MachineState) : MachineState :=
  let i := (w.getReg .x19).toNat
  let p := w.getReg .x6 + (if i/64%2 = 0 then signExtend12 0 else signExtend12 4064)
  let b := if i/32%2 = i/64%2 then w.getReg .x12 + signExtend12 0
    else w.getReg .x6 + (if i/64%2 = 0 then signExtend12 4064 else signExtend12 64)
  let c := if i/128%2 = 0 then w.getReg .x6 + w.getReg .x4 else w.getReg .x6 - w.getReg .x4
  (((w.setReg .x27 p).setReg .x3 b).setReg .x10 c).setPC (17032#64)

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

private theorem pc_of_setPC (s : MachineState) (x : Word) : (s.setPC x).pc = x := rfl

private theorem jal_step (z : MachineState) (pz : Word) (off : BitVec 21)
    (hz : z.pc = pz) (hland : pz + signExtend21 off = 17032#64) :
    ordinaryStep z (.base (.JAL .x0 off)) = some (z.setPC 17032#64) := by
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hz,hland]
  rfl

private theorem collapse4 (w : MachineState) (p1 p2 p3 p4 a b c : Word) :
    ((((((w.setReg .x27 a).setPC p1).setReg .x3 b).setPC p2).setReg .x10 c).setPC p3).setPC p4 =
      (((w.setReg .x27 a).setReg .x3 b).setReg .x10 c).setPC p4 := by
  cases w; rfl

private theorem mk_post (w : MachineState) (a27 a3 a10 p27 p3 p10 : Word)
    (h27 : a27 = p27) (h3 : a3 = p3) (h10 : a10 = p10) :
    (((w.setReg .x27 a27).setReg .x3 a3).setReg .x10 a10).setPC 17032#64 =
      (((w.setReg .x27 p27).setReg .x3 p3).setReg .x10 p10).setPC 17032#64 := by
  subst h27; subst h3; subst h10; rfl

private theorem reg_u (w : MachineState) (p1 a : Word) (r : Reg) (hne : Reg.x27 ≠ r) :
    ((w.setReg .x27 a).setPC p1).getReg r = w.getReg r := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]

private theorem reg_v (w : MachineState) (p1 p2 a b : Word) (r : Reg)
    (h1 : Reg.x3 ≠ r) (h2 : Reg.x27 ≠ r) :
    ((((w.setReg .x27 a).setPC p1).setReg .x3 b).setPC p2).getReg r = w.getReg r := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h1, reg_u w p1 a r h2]

private theorem preQ_arm (k : Nat) (s : MachineState) (pc : At 3206 s)
    (hk : (s.getReg .x19).toNat / 32 % 8 = k)
    (hi : (s.getReg .x19).toNat / 64 % 2 = k / 2 % 2)
    (sel : s.getReg .x1 = BitVec.ofNat 64 (92160 + 32*k))
    (hj : atWord 3206 = some (.JALR .x0 .x1 0))
    (ha : atWord (22016 + 8*k) = some (.ADDI .x10 .x6 (if k / 2 % 2 = 0 then 3808 else 288)))
    (hpc_u : At (22016 + 8*k) (s.setPC (BitVec.ofNat 64 (92160 + 32*k))))
    (halign : BitVec.ofNat 64 (92160 + 32*k) + signExtend12 0 &&& ~~~1#64 = BitVec.ofNat 64 (92160 + 32*k))
    (hpc4 : BitVec.ofNat 64 (92160 + 32*k) + 4 = BitVec.ofNat 64 (92164 + 32*k))
    (hpc_out : At (22017 + 8*k) (cachePreRoute s)) :
    At (22017 + 8*k) (cachePreRoute s) ∧ CacheWalk s (cachePreRoute s) 2 := by
  let u := s.setPC (BitVec.ofNat 64 (92160 + 32*k))
  have first : ordinaryStep s (.base (.JALR .x0 .x1 0)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,sel,halign]
    rfl
  have step2 : ordinaryStep u (.base (.ADDI .x10 .x6 (if k / 2 % 2 = 0 then 3808 else 288))) =
      some (cachePreRoute s) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,
      cachePreRoute,hk,hi,u,MachineState.getReg_setPC,cacheRegPC,cachePC,pc_of_setPC,hpc4]
    split <;> rfl
  refine ⟨hpc_out, CacheWalk.step (n := 1) (i := .JALR .x0 .x1 0) (v := u) pc hj (by simp) first rfl ?_⟩
  exact CacheWalk.step (n := 0) (p := 22016 + 8*k)
    (i := .ADDI .x10 .x6 (if k / 2 % 2 = 0 then 3808 else 288))
    hpc_u ha (by simp) step2 rfl CacheWalk.done

private theorem preQ (k : Nat) (s : MachineState) (pc : At 3206 s) (hlt : k < 8)
    (hk : (s.getReg .x19).toNat / 32 % 8 = k)
    (sel : s.getReg .x1 = BitVec.ofNat 64 (92160 + 32*k)) :
    At (22017 + 8*k) (cachePreRoute s) ∧ CacheWalk s (cachePreRoute s) 2 := by
  interval_cases k
  all_goals
    exact preQ_arm _ s pc hk (by omega) sel (by decide +kernel) (by decide +kernel)
      rfl rfl rfl (by unfold cachePreRoute At; dsimp only; rw [hk]; rfl)

theorem cache_pre_walk (s : MachineState) (pc : At 3206 (seq s cacheCode))
    (x4 : s.getReg .x4 = 92160#64) :
    let k := (s.getReg .x19).toNat / 32 % 8
    At (22017 + 8*k) (cachePre s) ∧ CacheWalk (seq s cacheCode) (cachePre s) 2 := by
  let t := seq s cacheCode
  let i := (t.getReg .x19).toNat
  have heq : (s.getReg .x19).toNat = i := rfl
  have sel : t.getReg .x1 = bv (32*(i/32%8)) + 92160#64 := by
    change (t.getReg .x19 &&& signExtend12 224) + s.getReg .x4 = _
    rw [cacheMask,x4]
  have cases8 : i/32%8=0 ∨ i/32%8=1 ∨ i/32%8=2 ∨ i/32%8=3 ∨
      i/32%8=4 ∨ i/32%8=5 ∨ i/32%8=6 ∨ i/32%8=7 := by omega
  rcases cases8 with h|h|h|h|h|h|h|h
  all_goals
    dsimp only
    rw [heq, h]
    exact preQ _ t pc (by decide) h (by rw [sel, h]; decide +kernel)

theorem cache_arm_ops (k : Nat) (hk : k < 8) :
    atWord (22017 + 8*k) = some .ECALL ∧ trimOp (22017 + 8*k + 1) 1 := by
  interval_cases k
  all_goals exact ⟨by decide +kernel, Or.inr ⟨rfl, by decide +kernel⟩⟩

private theorem postQ0 (w : MachineState) (pc : At 22019 w)
    (lo : (w.getReg .x19).toNat/32%2 = 0) (hi : (w.getReg .x19).toNat/64%2 = 0)
    (top : (w.getReg .x19).toNat/128%2 = 0) :
    CacheWalk w (cachePost w) 4 := by
  have hpc : w.pc = 92172#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (w.setReg .x27 (w.getReg .x6 + signExtend12 0)).setPC (92176#64)
  let v := (u.setReg .x3 (u.getReg .x12 + signExtend12 0)).setPC (92180#64)
  let z := (v.setReg .x10 (v.getReg .x6 + v.getReg .x4)).setPC (92184#64)
  have s1 : ordinaryStep w (.base (.ADDI .x27 .x6 0)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  have finish : ordinaryStep z (.base (.JAL .x0 2022000)) = some (cachePost w) := by
    have land : (92184#64 : Word) + signExtend21 2022000 = 17032#64 := by decide +kernel
    rw [jal_step z 92184#64 2022000 (pc_of_setPC _ _) land]
    apply congrArg some
    rw [collapse4 w 92176#64 92180#64 92184#64 17032#64 _ _ _]
    apply mk_post
    · rw [hi, ite_eq_left rfl]
    · rw [reg_u _ _ _ _ (by decide), lo, hi, ite_eq_left rfl]
    · rw [reg_v _ _ _ _ _ _ (by decide) (by decide), reg_v _ _ _ _ _ _ (by decide) (by decide), top, ite_eq_left rfl]
  refine CacheWalk.step (n := 3) (p := 22019) (i := .ADDI .x27 .x6 0) (v := u) pc (by decide +kernel) (by simp) s1 rfl ?_
  refine CacheWalk.step (n := 2) (p := 22020) (i := .ADDI .x3 .x12 0) (v := v) rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 1) (p := 22021) (i := .ADD .x10 .x6 .x4) (v := z) rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 22022) (i := .JAL .x0 2022000) rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem postQ1 (w : MachineState) (pc : At 22027 w)
    (lo : (w.getReg .x19).toNat/32%2 = 1) (hi : (w.getReg .x19).toNat/64%2 = 0)
    (top : (w.getReg .x19).toNat/128%2 = 0) :
    CacheWalk w (cachePost w) 4 := by
  have hpc : w.pc = 92204#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (w.setReg .x27 (w.getReg .x6 + signExtend12 0)).setPC (92208#64)
  let v := (u.setReg .x3 (u.getReg .x6 + signExtend12 4064)).setPC (92212#64)
  let z := (v.setReg .x10 (v.getReg .x6 + v.getReg .x4)).setPC (92216#64)
  have s1 : ordinaryStep w (.base (.ADDI .x27 .x6 0)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  have finish : ordinaryStep z (.base (.JAL .x0 2021968)) = some (cachePost w) := by
    have land : (92216#64 : Word) + signExtend21 2021968 = 17032#64 := by decide +kernel
    rw [jal_step z 92216#64 2021968 (pc_of_setPC _ _) land]
    apply congrArg some
    rw [collapse4 w 92208#64 92212#64 92216#64 17032#64 _ _ _]
    apply mk_post
    · rw [hi, ite_eq_left rfl]
    · rw [reg_u _ _ _ _ (by decide), lo, hi, ite_eq_right (by decide : (1:Nat) ≠ 0), ite_eq_left rfl]
    · rw [reg_v _ _ _ _ _ _ (by decide) (by decide), reg_v _ _ _ _ _ _ (by decide) (by decide), top, ite_eq_left rfl]
  refine CacheWalk.step (n := 3) (p := 22027) (i := .ADDI .x27 .x6 0) (v := u) pc (by decide +kernel) (by simp) s1 rfl ?_
  refine CacheWalk.step (n := 2) (p := 22028) (i := .ADDI .x3 .x6 4064) (v := v) rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 1) (p := 22029) (i := .ADD .x10 .x6 .x4) (v := z) rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 22030) (i := .JAL .x0 2021968) rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem postQ2 (w : MachineState) (pc : At 22035 w)
    (lo : (w.getReg .x19).toNat/32%2 = 0) (hi : (w.getReg .x19).toNat/64%2 = 1)
    (top : (w.getReg .x19).toNat/128%2 = 0) :
    CacheWalk w (cachePost w) 4 := by
  have hpc : w.pc = 92236#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (w.setReg .x27 (w.getReg .x6 + signExtend12 4064)).setPC (92240#64)
  let v := (u.setReg .x3 (u.getReg .x6 + signExtend12 64)).setPC (92244#64)
  let z := (v.setReg .x10 (v.getReg .x6 + v.getReg .x4)).setPC (92248#64)
  have s1 : ordinaryStep w (.base (.ADDI .x27 .x6 4064)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  have finish : ordinaryStep z (.base (.JAL .x0 2021936)) = some (cachePost w) := by
    have land : (92248#64 : Word) + signExtend21 2021936 = 17032#64 := by decide +kernel
    rw [jal_step z 92248#64 2021936 (pc_of_setPC _ _) land]
    apply congrArg some
    rw [collapse4 w 92240#64 92244#64 92248#64 17032#64 _ _ _]
    apply mk_post
    · rw [hi, ite_eq_right (by decide : (1:Nat) ≠ 0)]
    · rw [reg_u _ _ _ _ (by decide), lo, hi, ite_eq_right (by decide : (0:Nat) ≠ 1), ite_eq_right (by decide : (1:Nat) ≠ 0)]
    · rw [reg_v _ _ _ _ _ _ (by decide) (by decide), reg_v _ _ _ _ _ _ (by decide) (by decide), top, ite_eq_left rfl]
  refine CacheWalk.step (n := 3) (p := 22035) (i := .ADDI .x27 .x6 4064) (v := u) pc (by decide +kernel) (by simp) s1 rfl ?_
  refine CacheWalk.step (n := 2) (p := 22036) (i := .ADDI .x3 .x6 64) (v := v) rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 1) (p := 22037) (i := .ADD .x10 .x6 .x4) (v := z) rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 22038) (i := .JAL .x0 2021936) rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem postQ3 (w : MachineState) (pc : At 22043 w)
    (lo : (w.getReg .x19).toNat/32%2 = 1) (hi : (w.getReg .x19).toNat/64%2 = 1)
    (top : (w.getReg .x19).toNat/128%2 = 0) :
    CacheWalk w (cachePost w) 4 := by
  have hpc : w.pc = 92268#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (w.setReg .x27 (w.getReg .x6 + signExtend12 4064)).setPC (92272#64)
  let v := (u.setReg .x3 (u.getReg .x12 + signExtend12 0)).setPC (92276#64)
  let z := (v.setReg .x10 (v.getReg .x6 + v.getReg .x4)).setPC (92280#64)
  have s1 : ordinaryStep w (.base (.ADDI .x27 .x6 4064)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  have finish : ordinaryStep z (.base (.JAL .x0 2021904)) = some (cachePost w) := by
    have land : (92280#64 : Word) + signExtend21 2021904 = 17032#64 := by decide +kernel
    rw [jal_step z 92280#64 2021904 (pc_of_setPC _ _) land]
    apply congrArg some
    rw [collapse4 w 92272#64 92276#64 92280#64 17032#64 _ _ _]
    apply mk_post
    · rw [hi, ite_eq_right (by decide : (1:Nat) ≠ 0)]
    · rw [reg_u _ _ _ _ (by decide), lo, hi, ite_eq_left rfl]
    · rw [reg_v _ _ _ _ _ _ (by decide) (by decide), reg_v _ _ _ _ _ _ (by decide) (by decide), top, ite_eq_left rfl]
  refine CacheWalk.step (n := 3) (p := 22043) (i := .ADDI .x27 .x6 4064) (v := u) pc (by decide +kernel) (by simp) s1 rfl ?_
  refine CacheWalk.step (n := 2) (p := 22044) (i := .ADDI .x3 .x12 0) (v := v) rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 1) (p := 22045) (i := .ADD .x10 .x6 .x4) (v := z) rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 22046) (i := .JAL .x0 2021904) rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem postQ4 (w : MachineState) (pc : At 22051 w)
    (lo : (w.getReg .x19).toNat/32%2 = 0) (hi : (w.getReg .x19).toNat/64%2 = 0)
    (top : (w.getReg .x19).toNat/128%2 = 1) :
    CacheWalk w (cachePost w) 4 := by
  have hpc : w.pc = 92300#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (w.setReg .x27 (w.getReg .x6 + signExtend12 0)).setPC (92304#64)
  let v := (u.setReg .x3 (u.getReg .x12 + signExtend12 0)).setPC (92308#64)
  let z := (v.setReg .x10 (v.getReg .x6 - v.getReg .x4)).setPC (92312#64)
  have s1 : ordinaryStep w (.base (.ADDI .x27 .x6 0)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  have finish : ordinaryStep z (.base (.JAL .x0 2021872)) = some (cachePost w) := by
    have land : (92312#64 : Word) + signExtend21 2021872 = 17032#64 := by decide +kernel
    rw [jal_step z 92312#64 2021872 (pc_of_setPC _ _) land]
    apply congrArg some
    rw [collapse4 w 92304#64 92308#64 92312#64 17032#64 _ _ _]
    apply mk_post
    · rw [hi, ite_eq_left rfl]
    · rw [reg_u _ _ _ _ (by decide), lo, hi, ite_eq_left rfl]
    · rw [reg_v _ _ _ _ _ _ (by decide) (by decide), reg_v _ _ _ _ _ _ (by decide) (by decide), top, ite_eq_right (by decide : (1:Nat) ≠ 0)]
  refine CacheWalk.step (n := 3) (p := 22051) (i := .ADDI .x27 .x6 0) (v := u) pc (by decide +kernel) (by simp) s1 rfl ?_
  refine CacheWalk.step (n := 2) (p := 22052) (i := .ADDI .x3 .x12 0) (v := v) rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 1) (p := 22053) (i := .SUB .x10 .x6 .x4) (v := z) rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 22054) (i := .JAL .x0 2021872) rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem postQ5 (w : MachineState) (pc : At 22059 w)
    (lo : (w.getReg .x19).toNat/32%2 = 1) (hi : (w.getReg .x19).toNat/64%2 = 0)
    (top : (w.getReg .x19).toNat/128%2 = 1) :
    CacheWalk w (cachePost w) 4 := by
  have hpc : w.pc = 92332#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (w.setReg .x27 (w.getReg .x6 + signExtend12 0)).setPC (92336#64)
  let v := (u.setReg .x3 (u.getReg .x6 + signExtend12 4064)).setPC (92340#64)
  let z := (v.setReg .x10 (v.getReg .x6 - v.getReg .x4)).setPC (92344#64)
  have s1 : ordinaryStep w (.base (.ADDI .x27 .x6 0)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  have finish : ordinaryStep z (.base (.JAL .x0 2021840)) = some (cachePost w) := by
    have land : (92344#64 : Word) + signExtend21 2021840 = 17032#64 := by decide +kernel
    rw [jal_step z 92344#64 2021840 (pc_of_setPC _ _) land]
    apply congrArg some
    rw [collapse4 w 92336#64 92340#64 92344#64 17032#64 _ _ _]
    apply mk_post
    · rw [hi, ite_eq_left rfl]
    · rw [reg_u _ _ _ _ (by decide), lo, hi, ite_eq_right (by decide : (1:Nat) ≠ 0), ite_eq_left rfl]
    · rw [reg_v _ _ _ _ _ _ (by decide) (by decide), reg_v _ _ _ _ _ _ (by decide) (by decide), top, ite_eq_right (by decide : (1:Nat) ≠ 0)]
  refine CacheWalk.step (n := 3) (p := 22059) (i := .ADDI .x27 .x6 0) (v := u) pc (by decide +kernel) (by simp) s1 rfl ?_
  refine CacheWalk.step (n := 2) (p := 22060) (i := .ADDI .x3 .x6 4064) (v := v) rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 1) (p := 22061) (i := .SUB .x10 .x6 .x4) (v := z) rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 22062) (i := .JAL .x0 2021840) rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem postQ6 (w : MachineState) (pc : At 22067 w)
    (lo : (w.getReg .x19).toNat/32%2 = 0) (hi : (w.getReg .x19).toNat/64%2 = 1)
    (top : (w.getReg .x19).toNat/128%2 = 1) :
    CacheWalk w (cachePost w) 4 := by
  have hpc : w.pc = 92364#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (w.setReg .x27 (w.getReg .x6 + signExtend12 4064)).setPC (92368#64)
  let v := (u.setReg .x3 (u.getReg .x6 + signExtend12 64)).setPC (92372#64)
  let z := (v.setReg .x10 (v.getReg .x6 - v.getReg .x4)).setPC (92376#64)
  have s1 : ordinaryStep w (.base (.ADDI .x27 .x6 4064)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  have finish : ordinaryStep z (.base (.JAL .x0 2021808)) = some (cachePost w) := by
    have land : (92376#64 : Word) + signExtend21 2021808 = 17032#64 := by decide +kernel
    rw [jal_step z 92376#64 2021808 (pc_of_setPC _ _) land]
    apply congrArg some
    rw [collapse4 w 92368#64 92372#64 92376#64 17032#64 _ _ _]
    apply mk_post
    · rw [hi, ite_eq_right (by decide : (1:Nat) ≠ 0)]
    · rw [reg_u _ _ _ _ (by decide), lo, hi, ite_eq_right (by decide : (0:Nat) ≠ 1), ite_eq_right (by decide : (1:Nat) ≠ 0)]
    · rw [reg_v _ _ _ _ _ _ (by decide) (by decide), reg_v _ _ _ _ _ _ (by decide) (by decide), top, ite_eq_right (by decide : (1:Nat) ≠ 0)]
  refine CacheWalk.step (n := 3) (p := 22067) (i := .ADDI .x27 .x6 4064) (v := u) pc (by decide +kernel) (by simp) s1 rfl ?_
  refine CacheWalk.step (n := 2) (p := 22068) (i := .ADDI .x3 .x6 64) (v := v) rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 1) (p := 22069) (i := .SUB .x10 .x6 .x4) (v := z) rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 22070) (i := .JAL .x0 2021808) rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

private theorem postQ7 (w : MachineState) (pc : At 22075 w)
    (lo : (w.getReg .x19).toNat/32%2 = 1) (hi : (w.getReg .x19).toNat/64%2 = 1)
    (top : (w.getReg .x19).toNat/128%2 = 1) :
    CacheWalk w (cachePost w) 4 := by
  have hpc : w.pc = 92396#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  let u := (w.setReg .x27 (w.getReg .x6 + signExtend12 4064)).setPC (92400#64)
  let v := (u.setReg .x3 (u.getReg .x12 + signExtend12 0)).setPC (92404#64)
  let z := (v.setReg .x10 (v.getReg .x6 - v.getReg .x4)).setPC (92408#64)
  have s1 : ordinaryStep w (.base (.ADDI .x27 .x6 4064)) = some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  have finish : ordinaryStep z (.base (.JAL .x0 2021776)) = some (cachePost w) := by
    have land : (92408#64 : Word) + signExtend21 2021776 = 17032#64 := by decide +kernel
    rw [jal_step z 92408#64 2021776 (pc_of_setPC _ _) land]
    apply congrArg some
    rw [collapse4 w 92400#64 92404#64 92408#64 17032#64 _ _ _]
    apply mk_post
    · rw [hi, ite_eq_right (by decide : (1:Nat) ≠ 0)]
    · rw [reg_u _ _ _ _ (by decide), lo, hi, ite_eq_left rfl]
    · rw [reg_v _ _ _ _ _ _ (by decide) (by decide), reg_v _ _ _ _ _ _ (by decide) (by decide), top, ite_eq_right (by decide : (1:Nat) ≠ 0)]
  refine CacheWalk.step (n := 3) (p := 22075) (i := .ADDI .x27 .x6 4064) (v := u) pc (by decide +kernel) (by simp) s1 rfl ?_
  refine CacheWalk.step (n := 2) (p := 22076) (i := .ADDI .x3 .x12 0) (v := v) rfl (by decide +kernel) (by simp) rfl rfl ?_
  refine CacheWalk.step (n := 1) (p := 22077) (i := .SUB .x10 .x6 .x4) (v := z) rfl (by decide +kernel) (by simp) rfl rfl ?_
  exact CacheWalk.step (n := 0) (p := 22078) (i := .JAL .x0 2021776) rfl (by decide +kernel) (by simp) finish rfl CacheWalk.done

theorem cache_post_walk (w : MachineState)
    (pc : At (22019 + 8*((w.getReg .x19).toNat / 32 % 8)) w) :
    At 3234 (cachePost w) ∧ CacheWalk w (cachePost w) 4 := by
  have hpc_end : At 3234 (cachePost w) := rfl
  refine ⟨hpc_end, ?_⟩
  let i := (w.getReg .x19).toNat
  have cases8 : i/32%8=0 ∨ i/32%8=1 ∨ i/32%8=2 ∨ i/32%8=3 ∨
      i/32%8=4 ∨ i/32%8=5 ∨ i/32%8=6 ∨ i/32%8=7 := by omega
  rcases cases8 with h|h|h|h|h|h|h|h
  · rw [h] at pc; exact postQ0 w pc (by omega) (by omega) (by omega)
  · rw [h] at pc; exact postQ1 w pc (by omega) (by omega) (by omega)
  · rw [h] at pc; exact postQ2 w pc (by omega) (by omega) (by omega)
  · rw [h] at pc; exact postQ3 w pc (by omega) (by omega) (by omega)
  · rw [h] at pc; exact postQ4 w pc (by omega) (by omega) (by omega)
  · rw [h] at pc; exact postQ5 w pc (by omega) (by omega) (by omega)
  · rw [h] at pc; exact postQ6 w pc (by omega) (by omega) (by omega)
  · rw [h] at pc; exact postQ7 w pc (by omega) (by omega) (by omega)

theorem cache_pre_seg {s : MachineState} (pc : At 3200 s) (x4 : s.getReg .x4 = 92160#64) :
    let k := (s.getReg .x19).toNat / 32 % 8
    Seg s 11 0 (fun t => At (22017 + 8*k) t ∧ t = cachePre s) := by
  refine (straight pc cache_code (cache_ok s)).bind (a := 2) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  obtain ⟨hpc, wlk⟩ := cache_pre_walk s pt x4
  apply wlk.seg.imp
  rintro _ rfl
  exact ⟨hpc, rfl⟩

theorem cache_pre_keep (s : MachineState) : Keep s (cachePre s) :=
  ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem cache_post_keep (w : MachineState) : Keep w (cachePost w) :=
  ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem cache_pre_regs {s : MachineState} (lo : Low s) (k : Consts s) :
    let i := (s.getReg .x19).toNat
    let t := cachePre s
    t.getReg .x10 = bv (twins (i/64)) ∧ t.getReg .x12 = bv 1792 := by
  let z := s.getReg .x19
  let base := (z >>> (7 : Nat)) * s.getReg .x4 + s.getReg .x8
  have d : s.getReg .x0 + signExtend12 1792 = bv 1792 := by rw [lo.base]; rfl
  have sz : z.toNat < 16777216 := lo.idx
  have e : (z >>> (7 : Nat)).toNat = z.toNat/128 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have v : base.toNat = 4848661456 + 92160*(z.toNat/128) := by
    unfold base
    rw [k.x4,k.x8,BitVec.toNat_add,BitVec.toNat_mul,e,show (92160#64).toNat = 92160 from rfl,
        show (4848661456#64).toNat = 4848661456 from rfl,two_pow_64]
    omega
  refine ⟨?_, d⟩
  · change base + (if z.toNat/64%2 = 0 then signExtend12 3808 else signExtend12 288) =
        bv (twins (z.toNat/64))
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,v,bv,BitVec.toNat_ofNat,twins,Nat.div_div_eq_div_mul,two_pow_64]
    rcases Nat.mod_two_eq_zero_or_one (z.toNat/64) with h|h
    · rw [h,ite_eq_left rfl,show (signExtend12 3808).toNat = 18446744073709551328 by decide]
      omega
    · rw [h,ite_eq_right (by decide : (1:Nat) ≠ 0),show (signExtend12 288).toNat = 288 by decide]
      omega

theorem cache_post_chosen {s w : MachineState} (lo : Low s) (k : Consts s)
    (same : SameRegs (cachePre s) w) :
    (cachePost w).getReg .x3 = bv (chosenAt (s.getReg .x19).toNat) := by
  let z := s.getReg .x19
  let base := (z >>> (7 : Nat)) * s.getReg .x4 + s.getReg .x8
  have hx19 : w.getReg .x19 = z := same.reg .x19
  have hx6 : w.getReg .x6 = base := same.reg .x6
  have hx12 : w.getReg .x12 = bv 1792 := (same.reg .x12).trans (cache_pre_regs lo k).2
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
  unfold cachePost
  dsimp only
  simp (disch := decide) only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq, hx19, hx6, hx12]
  rw [sp, show signExtend12 0 = 0#64 by decide, BitVec.add_zero, chosenAt]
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

def BlockCursor (s : MachineState) : Prop :=
  s.getReg .x10 = bv (sevenX (s.getReg .x19).toNat)

def sixPtr (i : Nat) := 4848661456 + 92160*(i/128) - 32*(i/64%2)

def CachedCursors (s : MachineState) : Prop :=
  BlockCursor s ∧ s.getReg .x27 = bv (sixPtr (s.getReg .x19).toNat)

theorem BlockCursor.move {s t : MachineState} (h : BlockCursor s) (k : Stable s t)
    (x10 : t.getReg .x10 = s.getReg .x10) : BlockCursor t := by
  unfold BlockCursor; rw [x10,k.x19]; exact h

theorem route_seven {s w : MachineState} (k : Consts s) (same : SameRegs (cachePre s) w) :
    BlockCursor (cachePost w) := by
  let z := s.getReg .x19
  have hx19 : w.getReg .x19 = z := same.reg .x19
  have hx6 : w.getReg .x6 = (z >>> (7:Nat)) * s.getReg .x4 + s.getReg .x8 := same.reg .x6
  have hx4 : w.getReg .x4 = s.getReg .x4 := same.reg .x4
  unfold BlockCursor cachePost
  dsimp only
  simp (disch := decide) only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq, hx19, hx6, hx4]
  rw [k.x4, k.x8]
  have hz : z >>> (7:Nat) = bv (z.toNat/128) := by
    have eq : (z >>> (7:Nat)).toNat = z.toNat/128 := by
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

theorem cached_cursors {s w z : MachineState} (lo : Low s) (k : Consts s)
    (same : SameRegs (cachePre s) w) (st : Stable (cachePost w) z)
    (keep10 : z.getReg .x10 = (cachePost w).getReg .x10)
    (keep27 : z.getReg .x27 = (cachePost w).getReg .x27) :
    CachedCursors z := by
  refine ⟨BlockCursor.move (route_seven k same) st keep10, ?_⟩
  have hx19w : w.getReg .x19 = s.getReg .x19 := same.reg .x19
  have hx19p : (cachePost w).getReg .x19 = s.getReg .x19 := by
    unfold cachePost; dsimp only
    simp (disch := decide) only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
    exact hx19w
  have hx6 : w.getReg .x6 = (s.getReg .x19 >>> (7:Nat)) * s.getReg .x4 + s.getReg .x8 := same.reg .x6
  rw [keep27, st.x19, hx19p]
  unfold cachePost; dsimp only
  simp (disch := decide) only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq, hx19w, hx6]
  have sz : (s.getReg .x19).toNat < 16777216 := lo.idx
  have e : (s.getReg .x19 >>> (7 : Nat)).toNat = (s.getReg .x19).toNat/128 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  apply BitVec.eq_of_toNat_eq
  rw [k.x4,k.x8,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,e,
    show (92160#64).toNat = 92160 from rfl,show (4848661456#64).toNat = 4848661456 from rfl,
    bv,BitVec.toNat_ofNat,two_pow_64,sixPtr]
  have hdiv : (s.getReg .x19).toNat / 64 / 2 = (s.getReg .x19).toNat / 128 :=
    Nat.div_div_eq_div_mul _ 64 2
  rcases Nat.mod_two_eq_zero_or_one ((s.getReg .x19).toNat/64) with h|h
  · rw [h,ite_eq_left rfl,show (signExtend12 0).toNat = 0 by decide]
    omega
  · rw [h,ite_eq_right (by decide : (1:Nat) ≠ 0),show (signExtend12 4064).toNat = 18446744073709551584 by decide]
    omega

theorem cachePre_x19 (s : MachineState) : (cachePre s).getReg .x19 = s.getReg .x19 := rfl

theorem cachedB {s : MachineState} {a b u : Nat} (pc : At 3200 s) (lo : Low s) (k : Consts s)
    (cur : CursorX a b u s) (hu : u < 64) (aw : Space a 392) (bw : Window b) :
    Seg s (35+5*((u+48)/64)) 1 (fun t => At 3250 t ∧ Keep s t ∧ CachedCursors t ∧
      Cursor a (b+8*((u+48)/64)) ((u+48)%64) t) := by
  let i := (s.getReg .x19).toNat
  let arm := i / 32 % 8
  let t := cachePre s
  have hi : i < 16777216 := lo.idx
  obtain ⟨x,y⟩ := cache_pre_regs lo k
  obtain ⟨op_ecall, op_trim⟩ := cache_arm_ops arm (Nat.mod_lt _ (by decide))
  have row : Row (twins (i/64)) 1792 (t.getReg .x6).toNat t := row_any _ _ lo.tag x lo.bytes y lo.kind
  have code := cache_pre_seg pc k.x4
  rw [show 35+5*((u+48)/64)=11+(8+(1+(4+(11+5*((u+48)/64))))) by omega]
  refine code.bind (a := 8+(1+(4+(11+5*((u+48)/64))))) (b := 1) ?_
  rintro _ ⟨pt,rfl⟩
  refine (compress (p := 22017 + 8*arm) pt op_ecall row (by unfold twins;omega) (by decide)
    (by unfold twins;omega) (by decide)).bind (a := 1+(4+(11+5*((u+48)/64)))) (b := 0) ?_
  rintro v ⟨pv,kv⟩
  refine (trim pv op_trim (row.move kv).dst (by decide) (by decide)).bind (a := 4+(11+5*((u+48)/64))) (b := 0) ?_
  rintro w ⟨pw,kw⟩
  have keep := kv.trans kw
  have arm_w : (w.getReg .x19).toNat / 32 % 8 = arm := by rw [keep.reg .x19, cachePre_x19]
  have pw' : At (22019 + 8*((w.getReg .x19).toNat / 32 % 8)) w := by
    rw [arm_w]; unfold At at pw ⊢; omega
  obtain ⟨pp, post_wlk⟩ := cache_post_walk w pw'
  refine post_wlk.seg.bind (a := 11+5*((u+48)/64)) (b := 0) ?_
  rintro q rfl
  have cq : CursorX a b u (cachePost w) :=
    ⟨(keep.reg .x15).trans cur.fast, (keep.reg .x22).trans cur.slow, (keep.reg .x2).trans cur.used⟩
  have bytes_q : (cachePost w).getReg .x11 = 64 := (keep.reg .x11).trans lo.bytes
  have read : Readable (chosenAt i) := by unfold chosenAt Readable spare; split <;> constructor <;> omega
  apply (field_stepB (p := 3234) pp cache_field (by decide) hu (by decide) bytes_q cq
    (cache_post_chosen lo k keep) (aw.field (by decide) (by decide)) (by decide) (by decide) bw read).imp
  rintro z ⟨pz,⟨kz,k10,k27⟩,cz⟩
  exact ⟨pz, ((cache_pre_keep s).trans keep.keepR).trans ((cache_post_keep w).trans kz.keepR),
    cached_cursors lo k keep kz k10 k27, cz⟩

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

def sevenState (s : MachineState) : MachineState :=
  (s.setReg .x12 (s.getReg .x15 + signExtend12 200)).setPC 17168

theorem seven_walk {s : MachineState} (pc : At 3267 s) : CacheWalk s (sevenState s) 1 := by
  have hpc : s.pc = 17164#64 := by apply BitVec.eq_of_toNat_eq; exact pc
  have entry : ordinaryStep s (.base (.ADDI .x12 .x15 200)) = some (sevenState s) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,hpc]; rfl
  exact CacheWalk.step (p:=3267) (n:=0) (i:=.ADDI .x12 .x15 200) (v:=sevenState s) pc (by decide +kernel) (by simp) entry rfl CacheWalk.done

theorem x_seven {s : MachineState} (base : BlockCursor s)
    (_x4 : s.getReg .x4 = 92160#64) (_x8 : s.getReg .x8 = 4848661456#64) :
    (sevenState s).getReg .x10 = bv (sevenX (s.getReg .x19).toNat) :=
  base

theorem sevenState_mem (s : MachineState) : (sevenState s).mem = s.mem := rfl

theorem seven_row {s : MachineState} {a : Nat} (h15 : s.getReg .x15 = bv a)
    (base : BlockCursor s) (tag : s.getReg .x5 = 0) (len : s.getReg .x11 = 64)
    (kind : s.getReg .x13 = 0) (x4 : s.getReg .x4 = 92160#64) (x8 : s.getReg .x8 = 4848661456#64) :
    Row (sevenX (s.getReg .x19).toNat) (a+200) (s.getReg .x6).toNat (sevenState s) := by
  refine ⟨tag,x_seven base x4 x8,len,?_,kind,by rw [bv,BitVec.ofNat_toNat,BitVec.setWidth_eq];rfl⟩
  unfold sevenState
  simp (disch := decide) only [MachineState.getReg_setPC, MachineState.getReg_setReg_eq,
    MachineState.getReg_setReg_ne]
  rw [h15]
  have hs : signExtend12 200 = bv 200 := by decide
  rw [hs]
  exact BitVec.ofNat_add_ofNat _ _

end C19B.Op
