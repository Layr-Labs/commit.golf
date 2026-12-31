import CommitGolfCandidate.C19B.OpenWalk

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The opening's mark path with the level base folded into the store offset, and the
single root store. Both have the effect of `walk` on the flag bytes. -/

theorem biasOff {b : Nat} (lt : b ≤ 512) :
    signExtend12 (BitVec.ofNat 12 (1024+b)) = BitVec.ofNat 64 (1024+b) := by
  apply BitVec.eq_of_toNat_eq
  rw [signExtend12,BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth_of_le (by decide)]
  simp only [BitVec.toNat_ofNat,two_pow_64]
  rw [decide_eq_false (by omega)]; simp; omega

theorem walkF_once {s : MachineState} {g b : Nat} (lt : g < 1024) (lo : b ≤ g) (small : b ≤ 512)
    (reg : regs s .x4 = g-b) (one : s.getReg .x3 = 1) :
    let i := Instr.SB .x4 .x3 (BitVec.ofNat 12 (1024+b))
    ordinaryStep s (.base i) = some (execInstrBr s i) ∧ doneWalk s 0 g (execInstrBr s i) := by
  have addr : s.getReg .x4 + signExtend12 (BitVec.ofNat 12 (1024+b)) = BitVec.ofNat 64 (1024+g) := by
    apply BitVec.eq_of_toNat_eq
    rw [biasOff small,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    unfold regs at reg; rw [reg,two_pow_64]; omega
  have valid : accessValid (BitVec.ofNat 64 (1024+g)) 1 = true := by
    simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
  dsimp only
  constructor
  · simp only [ordinaryStep,memoryArgumentsValid,memAccess,addr,valid,↓reduceIte]
  simp only [execInstrBr,addr,one]
  refine ⟨fun r _ => by simp only [MachineState.getReg_setPC,getReg_setByte],?_,?_⟩
  · intro a ha
    have ne : a ≠ alignToDword (BitVec.ofNat 64 (1024+g)) := by
      intro eq; rw [eq,align_toNat,BitVec.toNat_ofNat,two_pow_64] at ha; omega
    simp [MachineState.setPC,MachineState.setByte,MachineState.setMem,ne]
  · intro n hn
    change (s.setByte (BitVec.ofNat 64 (1024+g)) 1).getByte (BitVec.ofNat 64 (1024+n)) = _
    rw [getByte_setByte _ (by omega) (by omega)]
    simp [hit,flag,mb]

theorem walkF_len (k b : Nat) : (walkF k b).length = 2*k+1 ∧ price (walkF k b) = 2*k+1 := by
  induction k generalizing b with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    simp only [walkF,price,instructionCycles,List.length_cons,(ih (b/2)).1,(ih (b/2)).2]
    constructor <;> omega

theorem walkF_effect (k : Nat) (s : MachineState) (g b : Nat) (lt : g < 1024)
    (lo : b ≤ g) (up : g < 2*b) (pw : 2^k ∣ b) (small : b ≤ 512)
    (reg : regs s .x4 = g-b) (one : s.getReg .x3 = 1) :
    linearOK s (walkF k b) ∧ doneWalk s k g (seq s (walkF k b)) := by
  induction k generalizing s g b with
  | zero =>
    have h := walkF_once lt lo small reg one
    exact ⟨by rw [walkF,linearOK]; exact ⟨by simp,h.1,rfl,Nat.le_refl 1,trivial⟩,h.2⟩
  | succ k ih =>
    obtain ⟨step,hkeep,hmem,hflag⟩ := walkF_once lt lo small reg one
    obtain ⟨c,hc⟩ := pw
    have hb : b = 2*(2^k*c) := by rw [hc,pow_succ]; ring
    have half : b/2 = 2^k*c := by rw [hb]; exact Nat.mul_div_cancel_left _ (by decide)
    have even : b = 2*(b/2) := by rw [half]; exact hb
    let v := execInstrBr s (.SB .x4 .x3 (BitVec.ofNat 12 (1024+b)))
    let t := execInstrBr v (.SRLI .x4 .x4 1)
    have same4 : v.getReg .x4 = s.getReg .x4 := by simp [v,execInstrBr,getReg_setByte]
    have keep : unchanged s t := by
      intro r hr
      have hv : t.getReg r = v.getReg r := by
        simp only [t,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
      exact hv.trans (hkeep _ hr)
    have rt : regs t .x4 = g/2-b/2 := by
      simp only [regs,t,execInstrBr,MachineState.getReg_setPC,
        MachineState.getReg_setReg_eq (by decide : Reg.x4 ≠ .x0),same4,BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]
      unfold regs at reg; rw [reg]
      change (g-b)/2 = _
      omega
    obtain ⟨next,hk,hm,hf⟩ := ih t (g/2) (b/2) (by omega) (by omega) (by omega)
      ⟨c,half⟩ (by omega) rt ((keep _ (by decide)).trans one)
    constructor
    · rw [walkF,linearOK]
      refine ⟨by simp,step,rfl,Nat.le_refl 1,?_⟩
      rw [linearOK]; exact ⟨by simp,rfl,rfl,by decide,next⟩
    · change doneWalk s (k+1) g (seq t (walkF k (b/2)))
      refine ⟨fun r hr => (hk _ hr).trans (keep _ hr),
        fun a ha => (hm a ha).trans (hmem a ha),?_⟩
      intro n hn
      have eq : flag t n = if hit 0 g n then 1 else flag s n := hflag n hn
      rw [hf _ hn,eq,hit]
      cases ex : (g == n) <;> cases ey : hit k (g/2) n <;> simp only [hit,ex,ey] <;> rfl

/-- The single store of the root flag: registers and high memory are kept. -/
theorem root_once {s : MachineState} (one : s.getReg .x3 = 1) :
    let i := Instr.SB .x0 .x3 1025
    ordinaryStep s (.base i) = some (execInstrBr s i) ∧
    (∀ r, (execInstrBr s i).getReg r = s.getReg r) ∧ high s (execInstrBr s i) ∧
    ∀ n, n < 1024 → flag (execInstrBr s i) n = if n = 1 then 1 else flag s n := by
  have addr : s.getReg .x0 + signExtend12 1025 = BitVec.ofNat 64 (1024+1) := by
    rw [show s.getReg .x0 = 0#64 from rfl]; decide
  have valid : accessValid (BitVec.ofNat 64 (1024+1)) 1 = true := by decide
  dsimp only
  constructor
  · simp only [ordinaryStep,memoryArgumentsValid,memAccess,addr,valid,↓reduceIte]
  simp only [execInstrBr,addr,one]
  refine ⟨fun r => by simp only [MachineState.getReg_setPC,getReg_setByte],?_,?_⟩
  · intro a ha
    have ne : a ≠ alignToDword (BitVec.ofNat 64 (1024+1)) := by
      intro eq; rw [eq,align_toNat,BitVec.toNat_ofNat,two_pow_64] at ha; omega
    simp [MachineState.setPC,MachineState.setByte,MachineState.setMem,ne]
  · intro n hn
    change (s.setByte (BitVec.ofNat 64 (1024+1)) 1).getByte (BitVec.ofNat 64 (1024+n)) = _
    rw [getByte_setByte _ (by omega) (by omega)]
    by_cases h : n = 1
    · subst h; rw [ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right (by omega),ite_eq_right h]; rfl

theorem rootE_ok {s : MachineState} (one : s.getReg .x3 = 1) : linearOK s rootE := by
  rw [rootE,linearOK]; exact ⟨by simp,(root_once one).1,rfl,by decide,trivial⟩

end C19B.Op
