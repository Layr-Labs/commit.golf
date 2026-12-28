import CommitGolfCandidate.S5Headers
import CommitGolfCandidate.S5Code

set_option Elab.async false
namespace CommitGolfCandidate.S5Machine
open CommitGolfCandidate.Chained
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

structure Common (s : MachineState) : Prop where
  mode : s.getReg .x5=0
  len : s.getReg .x11=96
  kind : s.getReg .x13=0
  base : s.getReg .x18=4294971424
  root : s.getReg .x9=4294971392
  scratch : s.getReg .x24=7650410528
  stride₁ : s.getReg .x25=4032
  stride₂ : s.getReg .x26=4032
  stride₃ : s.getReg .x27=4032

def PassCarry (d : Height) (s : MachineState) : Prop :=
  17 ≤ d.val → s.getReg .x30 = 16383 ∧ s.getReg .x21 = inX21 d ∧ s.getReg .x22 = inX22 d ∧
    ((d.val = 19 ∨ d.val = 21) → s.getReg .x7 = 0)

private theorem hopped_reg (s : MachineState) (d : Height) (r : Reg) : (hopped s d).getReg r = s.getReg r := by
  unfold hopped; split <;> rfl

private theorem hopped_mem (s : MachineState) (d : Height) : (hopped s d).mem = s.mem := by
  unfold hopped; split <;> rfl

private theorem hopped_pc (s : MachineState) (d : Height) (atStart : s.pc = pcAt (pureEntry d)) :
    (hopped s d).pc = pcAt (pureEntry d + headerHop d) := by
  unfold hopped
  split
  · rfl
  · rename_i hlt
    have hh : headerHop d = 0 := (by decide : ∀ h : Height, ¬ 17 ≤ h.val → headerHop h = 0) d hlt
    simp [hh, atStart]

theorem seed_inputs (d : Height) (s : MachineState) (c : Common s) (cy : PassCarry d s) :
    Agrees (phaseSeed d) (hopped s d) := by
  intro r v eq
  rw [hopped_reg]
  cases r <;> simp only [phaseSeed, Option.some.injEq, reduceCtorEq] at eq
  case x7 =>
    split at eq
    · rename_i h19; simp only [Option.some.injEq] at eq; subst v; exact (cy (by omega)).2.2.2 h19
    · simp at eq
  case x21 =>
    split at eq
    · rename_i h17; simp only [Option.some.injEq] at eq; subst v; exact (cy h17).2.1
    · simp at eq
  case x22 =>
    split at eq
    · rename_i h17; simp only [Option.some.injEq] at eq; subst v; exact (cy h17).2.2.1
    · simp at eq
  case x30 =>
    split at eq
    · rename_i h17; simp only [Option.some.injEq] at eq; subst v; exact (cy h17).1
    · simp at eq
  all_goals subst v; first | rfl | exact c.mode | exact c.len | exact c.kind | exact c.base | exact c.root | exact c.scratch | exact c.stride₁ | exact c.stride₂ | exact c.stride₃

private theorem common_outputs : ∀ d : Height,
    completeHeader d .x5=some 0 ∧ completeHeader d .x11=some 96 ∧ completeHeader d .x13=some 0 ∧
    completeHeader d .x18=some 4294971424 ∧ completeHeader d .x9=some 4294971392 ∧
    completeHeader d .x24=some 7650410528 ∧ completeHeader d .x25=some 4032 ∧
    completeHeader d .x26=some 4032 ∧ completeHeader d .x27=some 4032 := by decide +kernel

structure EnteredFrame (s : MachineState) (d : Height) : Prop extends Common s where
  pc : s.pc=pcAt (bodyEntry d)
  src : s.getReg .x21=BitVec.ofNat 64 (nodeAddress d.val 0+cursorBias d)
  dst : s.getReg .x22=BitVec.ofNat 64 (nodeAddress (d.val+1) 0+cursorBias d)
  counter : d.val<23 → s.getReg .x20=BitVec.ofNat 64 (if tileSize d=0 then remainder d else tiles d)
  tag : chained d → s.getReg .x29=BitVec.ofNat 64 (2^63+256*(d.val+1))
  mask : chained d → s.getReg .x30=BitVec.ofNat 64 (2^(wireWidth d-224)-1)
  parity : tileSize d=0 → d.val<23 → s.getReg .x7=0

theorem entered_frame (d : Height) (s : MachineState) (atStart : s.pc=pcAt (pureEntry d)) (c : Common s) (cy : PassCarry d s) :
    EnteredFrame (entered s d) d ∧ (entered s d).mem=s.mem := by
  obtain ⟨legal,size,src,dst,ctr,tag,parity⟩:=header_facts d
  have ok:=fun op mem=>List.all_eq_true.mp legal op mem
  have known : Agrees (completeHeader d) (entered s d):=known_header _ _ _ ok (seed_inputs d s c cy)
  obtain ⟨mem,pc⟩:=header_properties (headerOps d) (hopped s d) ok
  obtain ⟨q5,q11,q13,q18,q9,q24,q25,q26,q27⟩:=common_outputs d
  refine ⟨⟨⟨known _ _ q5,known _ _ q11,known _ _ q13,known _ _ q18,known _ _ q9,
    known _ _ q24,known _ _ q25,known _ _ q26,known _ _ q27⟩,?_,known _ _ src,known _ _ dst,
    fun h=>known _ _ (ctr h),fun h=>known _ _ (tag h).1,fun h=>known _ _ (tag h).2,
    fun a b=>known _ _ (parity a b)⟩,mem.trans (hopped_mem s d)⟩
  change (List.foldl execInstrBr (hopped s d) (headerOps d)).pc=_
  rw [pc,hopped_pc s d atStart,←size,pcAt,pcAt,←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);omega

theorem entered_plain_mask (d : Height) (s : MachineState) (cm : Common s) (cy : PassCarry d s) (w : wireWidth d=238) :
    (entered s d).getReg .x30=16383 := by
  have pureOps := (header_facts d).1
  have known:=known_header (headerOps d) (phaseSeed d) (hopped s d) (List.all_eq_true.mp pureOps) (seed_inputs d s cm cy)
  exact known .x30 16383 ((by decide +kernel : ∀ h : Height,wireWidth h=238→completeHeader h .x30=some 16383) d w)
end CommitGolfCandidate.S5Machine
