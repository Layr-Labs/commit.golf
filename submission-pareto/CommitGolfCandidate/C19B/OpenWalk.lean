import CommitGolfCandidate.C19B.OpenCode

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! One path in the mark loop. It writes exactly the nine byte flags of a
group and its ancestors. The high memory containing the sorted indices is framed. -/

def high (s t : MachineState) : Prop :=
  ∀ a : Word, (16384 ≤ a.toNat ∨ (344 ≤ a.toNat ∧ a.toNat < 1024)) → t.mem a = s.mem a
def flag (s : MachineState) (n : Nat) := mb s (1024+n)
def hit : Nat → Nat → Nat → Bool
  | 0, g, n => g == n
  | k+1, g, n => (g == n) || hit k (g/2) n
def unchanged (s t : MachineState) : Prop :=
  ∀ r, r ≠ .x4 → t.getReg r = s.getReg r
def doneWalk (s : MachineState) (k g : Nat) (t : MachineState) : Prop :=
  unchanged s t ∧ high s t ∧ ∀ n, n < 1024 →
    flag t n = if hit k g n then 1 else flag s n

theorem walk_once {s : MachineState} {g : Nat} (lt : g < 1024)
    (reg : regs s .x4 = g) (one : s.getReg .x3 = 1) :
    let i := Instr.SB .x4 .x3 1024
    ordinaryStep s (.base i) = some (execInstrBr s i) ∧ doneWalk s 0 g (execInstrBr s i) := by
  have addr : s.getReg .x4 + signExtend12 1024 = BitVec.ofNat 64 (1024+g) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show (signExtend12 1024).toNat = 1024 by decide]
    unfold regs at reg; rw [reg,Nat.add_comm]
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

theorem walk_len (k : Nat) : (walk k).length = 2*k+1 ∧ price (walk k) = 2*k+1 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    simp only [walk,price,instructionCycles,List.length_cons,ih.1,ih.2]
    constructor <;> omega

theorem walk_effect (k : Nat) (s : MachineState) (g : Nat) (lt : g < 1024)
    (reg : regs s .x4 = g) (one : s.getReg .x3 = 1) :
    linearOK s (walk k) ∧ doneWalk s k g (seq s (walk k)) := by
  induction k generalizing s g with
  | zero =>
    have h := walk_once lt reg one
    exact ⟨by rw [walk,linearOK]; exact ⟨by simp,h.1,rfl,by decide,trivial⟩,h.2⟩
  | succ k ih =>
    obtain ⟨step,hkeep,hmem,hflag⟩ := walk_once lt reg one
    let v := execInstrBr s (.SB .x4 .x3 1024)
    let t := execInstrBr v (.SRLI .x4 .x4 1)
    have same4 : v.getReg .x4 = s.getReg .x4 := by simp [v,execInstrBr,getReg_setByte]
    have keep : unchanged s t := by
      intro r hr
      have hv : t.getReg r = v.getReg r := by
        simp only [t,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
      exact hv.trans (hkeep _ hr)
    have rt : regs t .x4 = g/2 := by
      simp only [regs,t,execInstrBr,MachineState.getReg_setPC,
        MachineState.getReg_setReg_eq (by decide : Reg.x4 ≠ .x0),same4,BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]
      unfold regs at reg; rw [reg]; rfl
    obtain ⟨next,hk,hm,hf⟩ := ih t (g/2) (by omega) rt ((keep _ (by decide)).trans one)
    constructor
    · rw [walk,linearOK]
      refine ⟨by simp,step,rfl,by decide,?_⟩
      rw [linearOK]; exact ⟨by simp,rfl,rfl,by decide,next⟩
    · change doneWalk s (k+1) g (seq t (walk k))
      refine ⟨fun r hr => (hk _ hr).trans (keep _ hr),
        fun a ha => (hm a ha).trans (hmem a ha),?_⟩
      intro n hn
      have eq : flag t n = if hit 0 g n then 1 else flag s n := hflag n hn
      rw [hf _ hn,eq,hit]
      cases ex : (g == n) <;> cases ey : hit k (g/2) n <;> simp only [hit,ex,ey] <;> rfl

end C19B.Op
