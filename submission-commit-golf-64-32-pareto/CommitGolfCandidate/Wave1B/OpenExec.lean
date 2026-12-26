import CommitGolfCandidate.Wave1B.OpenCode
import CommitGolfCandidate.Wave1B.C2Machines

/-! # Wave 1B opening coin-freedom and execution bounds

Proves deterministic register, resource, oracle-call, and index-memory-preservation
invariants over `support (execute openImg ... false)` using atomic-`t` one-step
combinators, and derives `Wave1B.open_coin_free` and `Wave1B.open_runs`. -/

namespace Wave1B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedParent GradedParent.C18Machine
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open GradedTwoPermutation.Sampling.Wave1B
open C19B C20A

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! ### Support predicate and atomic-`t` 1-step combinators -/

def SuppPred (f : Nat) (s : MachineState) (P : Execution → Prop) : Prop :=
  ∀ e ∈ support (execute openImg f s false), P e

theorem SuppPred.mono {f f' : Nat} {s : MachineState} {P Q : Execution → Prop}
    (hf : f = f') (hPQ : ∀ e, P e → Q e) (h : SuppPred f s P) : SuppPred f' s Q := by
  subst hf
  exact fun e he => hPQ e (h e he)

theorem charge_charge (e : Execution) (a b c d : Nat) :
    (e.charge a b).charge c d = e.charge (c + a) (d + b) := by
  rcases e with ⟨ex, st, cy, oc⟩
  simp only [Execution.charge]
  congr 1 <;> omega

theorem charge_charge0 (e : Execution) (a c o : Nat) :
    (e.charge a 0).charge c o = e.charge (c + a) o := by
  rcases e with ⟨ex, st, cy, oc⟩
  simp only [Execution.charge, Nat.zero_add]
  congr 1; omega

theorem charge_zero (e : Execution) : e.charge 0 0 = e := by
  rcases e with ⟨ex, st, cy, oc⟩
  simp [Execution.charge]

private theorem getReg_x0 (s : MachineState) : s.getReg .x0 = 0 := rfl
private theorem zero_add64 (x : BitVec 64) : (0 : BitVec 64) + x = x := BitVec.zero_add x

private theorem view_setPC_setReg (s : MachineState) (dst : Reg) (v w : Word) :
    view ((s.setReg dst v).setPC w) = view s := by
  cases dst <;> rfl

/-! ### Indices-memory preservation invariant & loop invariant -/

def IndicesUntouched (init s : MachineState) : Prop :=
  ∀ k, 8 * 17179869184 ≤ k → k < 8 * 17314086912 → view s k = view init k

theorem indices_rd_eq {init s : MachineState} (h : IndicesUntouched init s)
    {a : Nat} (ha0 : 17179869184 ≤ a) (ha1 : a + 8 ≤ 17314086912) :
    rd (view s) a 64 = rd (view init) a 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_rd _ _ hj, bit_rd _ _ hj]
  exact h (8 * a + j) (by omega) (by omega)

theorem indicesUntouched_put {init s t : MachineState} (h : IndicesUntouched init s)
    {a w : Nat} {v : BitVec w}
    (ht : view t = put (view s) a v)
    (hdis : a + (w + 7) / 8 ≤ 17179869184 ∨ 17314086912 ≤ a) :
    IndicesUntouched init t := by
  intro k hk0 hk1
  rw [ht, put, ite_eq_right (by omega)]
  exact h k hk0 hk1

theorem indicesUntouched_reg {init s : MachineState} (h : IndicesUntouched init s)
    {t : MachineState} (ht : view t = view s) : IndicesUntouched init t := by
  intro k hk0 hk1; rw [ht]; exact h k hk0 hk1

theorem indicesUntouched_writeBits {init s : MachineState} (h : IndicesUntouched init s)
    {a : Word} {w : Nat} (v : BitVec w) (hw : w % 8 = 0)
    (hb : a.toNat + w / 8 ≤ 17179869184 ∨ 17314086912 ≤ a.toNat)
    (hlim : 8 * a.toNat + w ≤ 549755813888) :
    IndicesUntouched init (writeBits s a v) := by
  refine indicesUntouched_put h (write_view s a v hw hlim) ?_
  rw [show (w + 7) / 8 = w / 8 by omega]
  exact hb

structure LoopInv (init s : MachineState) (done rem : Nat) : Prop where
  x5 : s.getReg .x5 = 0
  x9 : s.getReg .x9 = BitVec.ofNat 64 8589934592
  x28 : s.getReg .x28 = BitVec.ofNat 64 9126805504
  x25 : s.getReg .x25 = BitVec.ofNat 64 34359738368
  x29 : s.getReg .x29 = BitVec.ofNat 64 16777216
  x30 : s.getReg .x30 = BitVec.ofNat 64 9126805680
  x21 : s.getReg .x21 = BitVec.ofNat 64 8589934624
  x18 : s.getReg .x18 = BitVec.ofNat 64 (17179869184 + 8 * done)
  x15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * done)
  x16 : s.getReg .x16 = BitVec.ofNat 64 rem
  bound : done + rem ≤ 16777216
  idxOk : ∀ j, j < done + rem → (rd (view init) (17179869184 + 8 * j) 64).toNat < 16777216
  memIdx : IndicesUntouched init s

/-! ### Generic atomic-`t` 1-step combinators -/

private theorem supp_step_plain_at {f pc c o : Nat} {s : MachineState} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    {ins : Instr} (hi : openExpected pc = ins)
    (hp : isPlain ins = true) (hm : memAccess s ins = none) (hc : instructionCycles (.base ins) = 1)
    (next : SuppPred f (execInstrBr s ins) (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  intro e he
  have hf := fetch_open hpc hlt; rw [hi] at hf
  have hne : ins ≠ .ECALL := by cases ins <;> simp_all [isPlain]
  have hs := step_nonMem s ins hp hm
  obtain ⟨e', he', rfl⟩ := (supp_ord hf hne hs).mp he
  rw [hc, charge_charge0]
  exact next e' he'

private theorem supp_rd_at {init s : MachineState} {f pc c o : Nat} {dst : Reg} {v : Word}
    {ins : Instr} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = ins) (hp : isPlain ins = true) (hm : memAccess s ins = none)
    (hc : instructionCycles (.base ins) = 1) (hrd0 : dst ≠ .x0)
    (hexc : execInstrBr s ins = (s.setReg dst v).setPC (s.pc + 4))
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = v → (∀ r, r ≠ dst → t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  refine supp_step_plain_at hpc hlt hi hp hm hc ?_
  rw [hexc]
  exact next _ (by change s.pc + 4 = _; rw [hpc, pc_add4])
    (by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd0])
    (fun r hr => by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm])
    (indicesUntouched_reg mem (view_setPC_setReg s dst v (s.pc + 4)))

private theorem supp_ADDI {init s : MachineState} {f pc c o : Nat} {dst rs : Reg} {imm : BitVec 12}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .ADDI dst rs imm) (hrd0 : dst ≠ .x0)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs + signExtend12 imm →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) :=
  supp_rd_at hpc hlt hi rfl (by simp [memAccess]) rfl hrd0 rfl mem next

private theorem supp_ADD {init s : MachineState} {f pc c o : Nat} {dst r1 r2 : Reg}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .ADD dst r1 r2) (hrd0 : dst ≠ .x0)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg r1 + s.getReg r2 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) :=
  supp_rd_at hpc hlt hi rfl (by simp [memAccess]) rfl hrd0 rfl mem next

private theorem supp_SUB {init s : MachineState} {f pc c o : Nat} {dst r1 r2 : Reg}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .SUB dst r1 r2) (hrd0 : dst ≠ .x0)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg r1 - s.getReg r2 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) :=
  supp_rd_at hpc hlt hi rfl (by simp [memAccess]) rfl hrd0 rfl mem next

private theorem supp_XOR {init s : MachineState} {f pc c o : Nat} {dst r1 r2 : Reg}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .XOR dst r1 r2) (hrd0 : dst ≠ .x0)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg r1 ^^^ s.getReg r2 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) :=
  supp_rd_at hpc hlt hi rfl (by simp [memAccess]) rfl hrd0 rfl mem next

private theorem supp_SLLI {init s : MachineState} {f pc c o : Nat} {dst rs : Reg} {sh : BitVec 6}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .SLLI dst rs sh) (hrd0 : dst ≠ .x0)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs <<< sh.toNat →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) :=
  supp_rd_at hpc hlt hi rfl (by simp [memAccess]) rfl hrd0 rfl mem next

private theorem supp_SRLI {init s : MachineState} {f pc c o : Nat} {dst rs : Reg} {sh : BitVec 6}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .SRLI dst rs sh) (hrd0 : dst ≠ .x0)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs >>> sh.toNat →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) :=
  supp_rd_at hpc hlt hi rfl (by simp [memAccess]) rfl hrd0 rfl mem next

private theorem supp_ANDI {init s : MachineState} {f pc c o : Nat} {dst rs : Reg} {imm : BitVec 12}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .ANDI dst rs imm) (hrd0 : dst ≠ .x0)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs &&& signExtend12 imm →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) :=
  supp_rd_at hpc hlt hi rfl (by simp [memAccess]) rfl hrd0 rfl mem next

private theorem supp_XORI {init s : MachineState} {f pc c o : Nat} {dst rs : Reg} {imm : BitVec 12}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .XORI dst rs imm) (hrd0 : dst ≠ .x0)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs ^^^ signExtend12 imm →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) :=
  supp_rd_at hpc hlt hi rfl (by simp [memAccess]) rfl hrd0 rfl mem next

private theorem supp_LUI {init s : MachineState} {f pc c o : Nat} {dst : Reg} {imm : BitVec 20}
    {v : Word} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .LUI dst imm) (hrd0 : dst ≠ .x0)
    (hv : (imm.zeroExtend 32 <<< 12).signExtend 64 = v)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = v → (∀ r, r ≠ dst → t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  have hexc : execInstrBr s (.LUI dst imm) = (s.setReg dst v).setPC (s.pc + 4) := by
    subst hv; rfl
  exact supp_rd_at hpc hlt hi rfl (by simp [memAccess]) rfl hrd0 hexc mem next

private theorem supp_LD_at {init s : MachineState} {f pc c o : Nat} {dst rs : Reg} {u : BitVec 12}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .LD dst rs u) (hrd0 : dst ≠ .x0)
    (hal : (s.getReg rs + signExtend12 u).toNat % 8 = 0)
    (hhi : (s.getReg rs + signExtend12 u).toNat + 8 ≤ 68719476736)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = rd (view s) (s.getReg rs + signExtend12 u).toNat 64 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  intro e he
  have hf := fetch_open hpc hlt; rw [hi] at hf
  have hs := step_LD s dst rs u hal hhi
  obtain ⟨e', he', rfl⟩ := (supp_ord hf (by simp) hs).mp he
  rw [show instructionCycles (.base (.LD dst rs u)) = 1 from rfl, charge_charge0]
  exact next _ (by rw [exec_LD_pc, hpc, pc_add4])
    (exec_LD_getReg_self s dst rs u hrd0 hal hhi)
    (fun r hr => exec_LD_getReg_ne s dst rs r u hr)
    (indicesUntouched_reg mem (exec_LD_view s dst rs u)) e' he'

private theorem supp_SD_at {init s : MachineState} {f pc c o : Nat} {base val : Reg} {u : BitVec 12}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .SD base val u)
    (hal : (s.getReg base + signExtend12 u).toNat % 8 = 0)
    (hhi : (s.getReg base + signExtend12 u).toNat + 8 ≤ 68719476736)
    (hdis : (s.getReg base + signExtend12 u).toNat + 8 ≤ 17179869184 ∨
      17314086912 ≤ (s.getReg base + signExtend12 u).toNat)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  intro e he
  have hf := fetch_open hpc hlt; rw [hi] at hf
  have hs := step_SD s base val u hal hhi
  obtain ⟨e', he', rfl⟩ := (supp_ord hf (by simp) hs).mp he
  rw [show instructionCycles (.base (.SD base val u)) = 1 from rfl, charge_charge0]
  exact next _ (by rw [exec_SD_pc, hpc, pc_add4])
    (fun r => exec_SD_getReg s base val u r)
    (indicesUntouched_put mem (exec_SD_view s base val u hal hhi) hdis) e' he'

private theorem supp_BEQ_false {init s : MachineState} {f pc c o : Nat} {r1 r2 : Reg} {imm : BitVec 13}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .BEQ r1 r2 imm) (hne : s.getReg r1 ≠ s.getReg r2)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  refine supp_step_plain_at hpc hlt hi rfl (by simp [memAccess]) rfl ?_
  have hexc : execInstrBr s (.BEQ r1 r2 imm) = s.setPC (s.pc + 4) := by
    simp [execInstrBr, hne]
  rw [hexc]
  exact next _ (by change s.pc + 4 = _; rw [hpc, pc_add4]) (fun _ => rfl) mem

private theorem supp_BEQ_true {init s : MachineState} {f pc target c o : Nat} {r1 r2 : Reg}
    {imm : BitVec 13} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .BEQ r1 r2 imm) (heq : s.getReg r1 = s.getReg r2)
    (htgt : BitVec.ofNat 64 (4096 + 4 * pc) + signExtend13 imm = BitVec.ofNat 64 (4096 + 4 * target))
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * target) →
      (∀ r, t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  refine supp_step_plain_at hpc hlt hi rfl (by simp [memAccess]) rfl ?_
  have hexc : execInstrBr s (.BEQ r1 r2 imm) = s.setPC (BitVec.ofNat 64 (4096 + 4 * target)) := by
    simp [execInstrBr, heq, hpc, htgt]
  rw [hexc]
  exact next _ rfl (fun _ => rfl) mem

private theorem supp_JAL0 {init s : MachineState} {f pc target c o : Nat} {imm : BitVec 21}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .JAL .x0 imm)
    (htgt : BitVec.ofNat 64 (4096 + 4 * pc) + signExtend21 imm = BitVec.ofNat 64 (4096 + 4 * target))
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * target) →
      (∀ r, t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  refine supp_step_plain_at hpc hlt hi rfl (by simp [memAccess]) rfl ?_
  have hpc' : (execInstrBr s (.JAL .x0 imm)).pc = BitVec.ofNat 64 (4096 + 4 * target) := by
    change s.pc + signExtend21 imm = _
    rw [hpc, htgt]
  have hreg : ∀ r, (execInstrBr s (.JAL .x0 imm)).getReg r = s.getReg r := by
    intro r
    simp only [execInstrBr, MachineState.getReg_setPC]
    by_cases hr : r = .x0
    · subst r; rfl
    · exact MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr h.symm)
  exact next _ hpc' hreg mem

private theorem supp_comp_at {init s : MachineState} {f pc c o : Nat} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .ECALL) (ht0 : s.getReg .x5 = 0)
    (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (ha0 : (s.getReg .x10).toNat % 8 = 0) (ha2 : (s.getReg .x12).toNat % 8 = 0)
    (hb0 : (s.getReg .x10).toNat + 64 ≤ 68719476736)
    (hb2 : (s.getReg .x12).toNat + 32 ≤ 68719476736)
    (hdis : (s.getReg .x12).toNat + 32 ≤ 17179869184 ∨ 17314086912 ≤ (s.getReg .x12).toNat)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 8) (o + 1)))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  intro e he
  have hf := fetch_open hpc hlt; rw [hi] at hf
  have hq := oracleInput_comp s hk hlen ha0 ha2 hb0 hb2
  obtain ⟨ans, e', he', rfl⟩ := (supp_oracle hf ht0 hq).mp he
  rw [charge_charge]
  have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
  exact next (writeBits s (s.getReg .x12) ans)
    (by rw [(C19B.Prover.after_bits _ _ _).1, hpc, pc_add4])
    (fun r => (C19B.Prover.after_bits _ _ _).2 r)
    (indicesUntouched_writeBits mem ans (by decide) hdis (by omega)) e' he'

private theorem supp_invPerm_at {init s : MachineState} {f pc c o : Nat} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .ECALL) (ht0 : s.getReg .x5 = 0)
    (hk : s.getReg .x13 = 2) (hlen : s.getReg .x11 = 200)
    (ha0 : (s.getReg .x10).toNat % 8 = 0) (ha2 : (s.getReg .x12).toNat % 8 = 0)
    (hb0 : (s.getReg .x10).toNat + 200 ≤ 68719476736)
    (hb2 : (s.getReg .x12).toNat + 200 ≤ 68719476736)
    (hdis : (s.getReg .x12).toNat + 200 ≤ 17179869184 ∨ 17314086912 ≤ (s.getReg .x12).toNat)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) → IndicesUntouched init t →
      ∀ pcost ≤ 30, SuppPred f t (fun e => P (e.charge (c + pcost) (o + 1)))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  intro e he
  have hf := fetch_open hpc hlt; rw [hi] at hf
  have hq := oracleInput_invPerm s hk hlen ha0 ha2 hb0 hb2
  obtain ⟨ans, e', he', rfl⟩ := (supp_oracle hf ht0 hq).mp he
  rw [charge_charge]
  have hdim : PERMUTATION_WIDTH = 1600 := rfl
  exact next (writeBits s (s.getReg .x12) ans)
    (by rw [(C19B.Prover.after_bits _ _ _).1, hpc, pc_add4])
    (fun r => (C19B.Prover.after_bits _ _ _).2 r)
    (indicesUntouched_writeBits mem ans (by decide) hdis (by omega))
    _ (oracleCycles_perm_le _) e' he'

private theorem supp_halt_at {f pc c o : Nat} {s : MachineState} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .ECALL) (ht0 : s.getReg .x5 = 1) (ha0 : s.getReg .x10 = 0)
    (hp : P ({ exit := .success, state := s, cycles := 1, oracleCalls := 0 : Execution }.charge c o)) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  intro e he
  have hf := fetch_open hpc hlt; rw [hi] at hf
  rw [(supp_halt hf ht0).mp he, ha0]
  exact hp

/-! ### Reusable sub-block combinators (`copy1`, `copy4`, `hashStep`, `hashSeq`, `highSib`, `sublevel`) -/

private theorem copy1_supp {init s : MachineState} {f pc c o : Nat}
    {dstBase srcReg : Reg} {srcOff dstOff : Nat} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 1 < 2006)
    (hld : openExpected pc = .LD .x1 srcReg (BitVec.ofNat 12 srcOff))
    (hsd : openExpected (pc + 1) = .SD dstBase .x1 (BitVec.ofNat 12 dstOff))
    (hsrcOff : srcOff < 2048) (hdstOff : dstOff < 2048)
    (ha_s : ((s.getReg srcReg).toNat + srcOff) % 8 = 0)
    (hb_s : (s.getReg srcReg).toNat + srcOff + 8 ≤ 68719476736)
    (ha_d : ((s.getReg dstBase).toNat + dstOff) % 8 = 0)
    (hb_d : (s.getReg dstBase).toNat + dstOff + 8 ≤ 68719476736)
    (hdis : (s.getReg dstBase).toNat + dstOff + 8 ≤ 17179869184 ∨
      17314086912 ≤ (s.getReg dstBase).toNat + dstOff)
    (hsrc_ne : srcReg ≠ .x1) (hdst_ne : dstBase ≠ .x1)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 2)) →
      (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 2) o))) :
    SuppPred (f + 2) s (fun e => P (e.charge c o)) := by
  have addS : (s.getReg srcReg + signExtend12 (BitVec.ofNat 12 srcOff)).toNat =
      (s.getReg srcReg).toNat + srcOff := by
    rw [add_ofNat_small_w _ srcOff hsrcOff, word_toNat_of_lt _ (by omega)]
  refine supp_LD_at hpc (by omega) hld (by decide)
    (by rw [addS]; exact ha_s) (by rw [addS]; exact hb_s) mem ?_
  intro s1 hpc1 _ hreg1 hmem1
  have hd1 : s1.getReg dstBase = s.getReg dstBase := hreg1 dstBase hdst_ne
  have addD : (s1.getReg dstBase + signExtend12 (BitVec.ofNat 12 dstOff)).toNat =
      (s.getReg dstBase).toNat + dstOff := by
    rw [hd1, add_ofNat_small_w _ dstOff hdstOff, word_toNat_of_lt _ (by omega)]
  refine supp_SD_at hpc1 (by omega) hsd
    (by rw [addD]; exact ha_d) (by rw [addD]; exact hb_d) (by rw [addD]; exact hdis) hmem1 ?_
  intro s2 hpc2 hreg2 hmem2
  exact next s2 (by rw [hpc2]; try (congr 2; omega))
    (fun r hr => (hreg2 r).trans (hreg1 r hr)) hmem2

private theorem copy4_supp {init s : MachineState} {f pc c o : Nat}
    {dstBase srcReg : Reg} {srcOff dstOff : Nat} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 8 ≤ 2006)
    (hcode : ∀ j < 8, openExpected (pc + j) = copy4Expected dstBase srcReg srcOff dstOff j)
    (hsrcOff : srcOff + 24 < 2048) (hdstOff : dstOff + 24 < 2048)
    (ha_s : ((s.getReg srcReg).toNat + srcOff) % 8 = 0)
    (hb_s : (s.getReg srcReg).toNat + srcOff + 32 ≤ 68719476736)
    (ha_d : ((s.getReg dstBase).toNat + dstOff) % 8 = 0)
    (hb_d : (s.getReg dstBase).toNat + dstOff + 32 ≤ 68719476736)
    (hdis : (s.getReg dstBase).toNat + dstOff + 32 ≤ 17179869184 ∨
      17314086912 ≤ (s.getReg dstBase).toNat + dstOff)
    (hsrc_ne : srcReg ≠ .x1) (hdst_ne : dstBase ≠ .x1)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 8)) →
      (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 8) o))) :
    SuppPred (f + 8) s (fun e => P (e.charge c o)) := by
  refine copy1_supp hpc (by omega) (hcode 0 (by omega)) (hcode 1 (by omega))
    (by omega) (by omega) ha_s (by omega) ha_d (by omega) (by omega) hsrc_ne hdst_ne mem ?_
  intro t1 hpc1 hreg1 hmem1
  have hs1 := hreg1 srcReg hsrc_ne; have hd1 := hreg1 dstBase hdst_ne
  refine copy1_supp hpc1 (by omega) (hcode 2 (by omega)) (hcode 3 (by omega))
    (by omega) (by omega) (by rw [hs1]; omega) (by rw [hs1]; omega)
    (by rw [hd1]; omega) (by rw [hd1]; omega) (by rw [hd1]; omega) hsrc_ne hdst_ne hmem1 ?_
  intro t2 hpc2 hreg2 hmem2
  have hs2 := (hreg2 srcReg hsrc_ne).trans hs1; have hd2 := (hreg2 dstBase hdst_ne).trans hd1
  refine copy1_supp hpc2 (by omega) (hcode 4 (by omega)) (hcode 5 (by omega))
    (by omega) (by omega) (by rw [hs2]; omega) (by rw [hs2]; omega)
    (by rw [hd2]; omega) (by rw [hd2]; omega) (by rw [hd2]; omega) hsrc_ne hdst_ne hmem2 ?_
  intro t3 hpc3 hreg3 hmem3
  have hs3 := (hreg3 srcReg hsrc_ne).trans hs2; have hd3 := (hreg3 dstBase hdst_ne).trans hd2
  refine copy1_supp hpc3 (by omega) (hcode 6 (by omega)) (hcode 7 (by omega))
    (by omega) (by omega) (by rw [hs3]; omega) (by rw [hs3]; omega)
    (by rw [hd3]; omega) (by rw [hd3]; omega) (by rw [hd3]; omega) hsrc_ne hdst_ne hmem3 ?_
  intro t4 hpc4 hreg4 hmem4
  exact next t4 (by rw [hpc4]; try (congr 2; omega))
    (fun r hr => (hreg4 r hr).trans ((hreg3 r hr).trans ((hreg2 r hr).trans (hreg1 r hr)))) hmem4

private theorem hashStep_supp {init s : MachineState} {f pc c o : Nat}
    {step10 : Nat} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 3 ≤ 2006)
    (hc0 : openExpected pc = .ADDI .x10 .x10 (BitVec.ofNat 12 step10))
    (hc1 : openExpected (pc + 1) = .ADDI .x12 .x12 32)
    (hc2 : openExpected (pc + 2) = .ECALL)
    (hstep : step10 < 2048) (hst8 : step10 % 8 = 0)
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (ha0 : (s.getReg .x10).toNat % 8 = 0)
    (hb0 : (s.getReg .x10).toNat + step10 + 64 ≤ 68719476736)
    (ha2 : (s.getReg .x12).toNat % 8 = 0)
    (hb2 : (s.getReg .x12).toNat + 64 ≤ 2048)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 3)) →
      t.getReg .x10 = BitVec.ofNat 64 ((s.getReg .x10).toNat + step10) →
      t.getReg .x12 = BitVec.ofNat 64 ((s.getReg .x12).toNat + 32) →
      (∀ r, r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 10) (o + 1)))) :
    SuppPred (f + 3) s (fun e => P (e.charge c o)) := by
  refine supp_ADDI hpc (by omega) hc0 (by decide) mem ?_
  intro s1 hpc1 hx10_1 hreg1 hmem1
  have hx10' : s1.getReg .x10 = BitVec.ofNat 64 ((s.getReg .x10).toNat + step10) := by
    rw [hx10_1, add_ofNat_small_w _ step10 hstep]
  have hx12_1 : s1.getReg .x12 = s.getReg .x12 := hreg1 .x12 (by decide)
  refine supp_ADDI hpc1 (by omega) hc1 (by decide) hmem1 ?_
  intro s2 hpc2 hx12_2 hreg2 hmem2
  have hx10_2 : s2.getReg .x10 = BitVec.ofNat 64 ((s.getReg .x10).toNat + step10) :=
    (hreg2 .x10 (by decide)).trans hx10'
  have hx12_2' : s2.getReg .x12 = BitVec.ofNat 64 ((s.getReg .x12).toNat + 32) := by
    rw [hx12_2, hx12_1, add_ofNat_lit_w _ 32 (by decide)]
  have hx5_2 : s2.getReg .x5 = 0 := (hreg2 .x5 (by decide)).trans ((hreg1 .x5 (by decide)).trans ht0)
  have hx13_2 : s2.getReg .x13 = 0 := (hreg2 .x13 (by decide)).trans ((hreg1 .x13 (by decide)).trans hk)
  have hx11_2 : s2.getReg .x11 = 64 := (hreg2 .x11 (by decide)).trans ((hreg1 .x11 (by decide)).trans hlen)
  have hx10_nat : (s2.getReg .x10).toNat = (s.getReg .x10).toNat + step10 := by
    rw [hx10_2, word_toNat_of_lt _ (by omega)]
  have hx12_nat : (s2.getReg .x12).toNat = (s.getReg .x12).toNat + 32 := by
    rw [hx12_2', word_toNat_of_lt _ (by omega)]
  refine supp_comp_at hpc2 (by omega) hc2 hx5_2 hx13_2 hx11_2
    (by rw [hx10_nat]; omega) (by rw [hx12_nat]; omega)
    (by rw [hx10_nat]; omega) (by rw [hx12_nat]; omega)
    (Or.inl (by rw [hx12_nat]; omega)) hmem2 ?_
  intro s3 hpc3 hreg3 hmem3
  rw [show c + 1 + 1 + 8 = c + 10 by omega]
  exact next s3 hpc3 ((hreg3 .x10).trans hx10_2) ((hreg3 .x12).trans hx12_2')
    (fun r hr10 hr12 => (hreg3 r).trans ((hreg2 r hr12).trans (hreg1 r hr10))) hmem3

private theorem hashSeq_supp (n : Nat) {init s : MachineState} {f pc c o : Nat}
    {step10 : Nat} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 3 * n ≤ 2006)
    (hcode : ∀ j < 3 * n, openExpected (pc + j) = match j % 3 with
      | 0 => .ADDI .x10 .x10 (BitVec.ofNat 12 step10)
      | 1 => .ADDI .x12 .x12 32
      | _ => .ECALL)
    (hstep : step10 < 2048) (hst8 : step10 % 8 = 0)
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (ha0 : (s.getReg .x10).toNat % 8 = 0)
    (hb0 : (s.getReg .x10).toNat + step10 * n + 64 ≤ 68719476736)
    (ha2 : (s.getReg .x12).toNat % 8 = 0)
    (hb2 : (s.getReg .x12).toNat + 32 * (n + 1) ≤ 2048)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 3 * n)) →
      (∀ r, r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 10 * n) (o + n)))) :
    SuppPred (f + 3 * n) s (fun e => P (e.charge c o)) := by
  induction n generalizing pc c o s with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at hpc ⊢
    exact next s hpc (fun _ _ _ => rfl) mem
  | succ k ih =>
    rw [show f + 3 * (k + 1) = (f + 3 * k) + 3 by omega]
    have hc0 : openExpected pc = .ADDI .x10 .x10 (BitVec.ofNat 12 step10) := hcode 0 (by omega)
    have hc1 : openExpected (pc + 1) = .ADDI .x12 .x12 32 := hcode 1 (by omega)
    have hc2 : openExpected (pc + 2) = .ECALL := hcode 2 (by omega)
    have hb0_step : (s.getReg .x10).toNat + step10 + 64 ≤ 68719476736 := by
      have h1 : step10 * 1 ≤ step10 * (k + 1) := Nat.mul_le_mul_left step10 (by omega)
      omega
    refine hashStep_supp hpc (by omega) hc0 hc1 hc2 hstep hst8 ht0 hk hlen ha0 hb0_step ha2 (by omega) mem ?_
    intro t1 hpc1 hx10_1 hx12_1 hreg1 hmem1
    have hx10_nat : (t1.getReg .x10).toNat = (s.getReg .x10).toNat + step10 := by
      rw [hx10_1, word_toNat_of_lt _ (by omega)]
    have hx12_nat : (t1.getReg .x12).toNat = (s.getReg .x12).toNat + 32 := by
      rw [hx12_1, word_toNat_of_lt _ (by omega)]
    have hb0' : (t1.getReg .x10).toNat + step10 * k + 64 ≤ 68719476736 := by
      rw [hx10_nat]; rw [Nat.mul_succ] at hb0; omega
    refine ih hpc1 (by omega) (fun j hj => by
        rw [show pc + 3 + j = pc + (3 + j) by omega, hcode (3 + j) (by omega), Nat.add_mod_left])
      (hreg1 .x5 (by decide) (by decide) ▸ ht0)
      (hreg1 .x13 (by decide) (by decide) ▸ hk)
      (hreg1 .x11 (by decide) (by decide) ▸ hlen)
      (by rw [hx10_nat]; omega) hb0' (by rw [hx12_nat]; omega) (by rw [hx12_nat]; omega) hmem1 ?_
    intro t2 hpc2 hreg2 hmem2
    rw [show c + 10 + 10 * k = c + 10 * (k + 1) by omega,
      show o + 1 + k = o + (k + 1) by omega]
    exact next t2 (by rw [hpc2]; congr 2; omega)
      (fun r hr10 hr12 => (hreg2 r hr10 hr12).trans (hreg1 r hr10 hr12)) hmem2

/-! ### Wave 1D low-tree blocks: sibling-subtree address, height-1 pass, reductions, root write -/

private theorem pc_eq {a b : Nat} (h : a = b) :
    BitVec.ofNat 64 (4096 + 4 * a) = BitVec.ofNat 64 (4096 + 4 * b) := by rw [h]

private theorem lowAddr_supp {init s : MachineState} {f pc h idx c o : Nat} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 8 ≤ 2006)
    (hcode : ∀ j < 8, openExpected (pc + j) = lowAddrExpected h j)
    (h1 : 1 ≤ h) (h5 : h ≤ 5)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx) (hidx : idx < 16777216)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 9126805680)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 8)) →
      t.getReg .x10 = BitVec.ofNat 64 (9126805680 + 416 * (2 ^ (h - 1) * ((idx / 2 ^ h) ^^^ 1))) →
      (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x10 → t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 8) o))) :
    SuppPred (f + 8) s (fun e => P (e.charge c o)) := by
  have hq : idx / 2 ^ h ≤ idx := Nat.div_le_self _ _
  have hsv : (idx / 2 ^ h) ^^^ 1 ≤ idx / 2 ^ h + 1 := xor1_le _
  have hp7 : 2 ^ (h + 7) ≤ 4096 := by
    calc 2 ^ (h + 7) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 4096 := by norm_num
  have hp6 : 2 ^ (h + 6) ≤ 4096 := by
    calc 2 ^ (h + 6) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 4096 := by norm_num
  have hp4 : 2 ^ (h + 4) ≤ 4096 := by
    calc 2 ^ (h + 4) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 4096 := by norm_num
  have hsvb : (idx / 2 ^ h) ^^^ 1 < 16777218 := by omega
  have hm7 : ((idx / 2 ^ h) ^^^ 1) * 2 ^ (h + 7) ≤ 16777218 * 4096 :=
    Nat.mul_le_mul (by omega) hp7
  have hm6 : ((idx / 2 ^ h) ^^^ 1) * 2 ^ (h + 6) ≤ 16777218 * 4096 :=
    Nat.mul_le_mul (by omega) hp6
  have hm4 : ((idx / 2 ^ h) ^^^ 1) * 2 ^ (h + 4) ≤ 16777218 * 4096 :=
    Nat.mul_le_mul (by omega) hp4
  -- 0: SRLI x1, x19, h
  refine supp_SRLI hpc (by omega) (hcode 0 (by omega)) (by decide) mem ?_
  intro s1 hpc1 hx1_1 hreg1 m1
  have hx1_1' : s1.getReg .x1 = BitVec.ofNat 64 (idx / 2 ^ h) := by
    rw [hx1_1, hx19, word_srli _ _ (by omega) (by omega)]
  -- 1: XORI x1, x1, 1
  refine supp_XORI hpc1 (by omega) (hcode 1 (by omega)) (by decide) m1 ?_
  intro s2 hpc2 hx1_2 hreg2 m2
  have hx1_2' : s2.getReg .x1 = BitVec.ofNat 64 ((idx / 2 ^ h) ^^^ 1) := by
    rw [hx1_2, hx1_1', word_xori1_lit _ (by omega)]
  -- 2: SLLI x2, x1, h+7
  refine supp_SLLI hpc2 (by omega) (hcode 2 (by omega)) (by decide) m2 ?_
  intro s3 hpc3 hx2_3 hreg3 m3
  have hx2_3' : s3.getReg .x2 = BitVec.ofNat 64 (((idx / 2 ^ h) ^^^ 1) * 2 ^ (h + 7)) := by
    rw [hx2_3, hx1_2', word_slli _ _ (by omega) (by omega)]
  have hx1_3 : s3.getReg .x1 = BitVec.ofNat 64 ((idx / 2 ^ h) ^^^ 1) :=
    (hreg3 .x1 (by decide)).trans hx1_2'
  -- 3: SLLI x3, x1, h+6
  refine supp_SLLI hpc3 (by omega) (hcode 3 (by omega)) (by decide) m3 ?_
  intro s4 hpc4 hx3_4 hreg4 m4
  have hx3_4' : s4.getReg .x3 = BitVec.ofNat 64 (((idx / 2 ^ h) ^^^ 1) * 2 ^ (h + 6)) := by
    rw [hx3_4, hx1_3, word_slli _ _ (by omega) (by omega)]
  have hx2_4 := (hreg4 .x2 (by decide)).trans hx2_3'
  have hx1_4 := (hreg4 .x1 (by decide)).trans hx1_3
  -- 4: ADD x2, x2, x3
  refine supp_ADD hpc4 (by omega) (hcode 4 (by omega)) (by decide) m4 ?_
  intro s5 hpc5 hx2_5 hreg5 m5
  have hx2_5' : s5.getReg .x2 = BitVec.ofNat 64
      (((idx / 2 ^ h) ^^^ 1) * 2 ^ (h + 7) + ((idx / 2 ^ h) ^^^ 1) * 2 ^ (h + 6)) := by
    rw [hx2_5, hx2_4, hx3_4', ← BitVec.ofNat_add]
  have hx1_5 := (hreg5 .x1 (by decide)).trans hx1_4
  -- 5: SLLI x3, x1, h+4
  refine supp_SLLI hpc5 (by omega) (hcode 5 (by omega)) (by decide) m5 ?_
  intro s6 hpc6 hx3_6 hreg6 m6
  have hx3_6' : s6.getReg .x3 = BitVec.ofNat 64 (((idx / 2 ^ h) ^^^ 1) * 2 ^ (h + 4)) := by
    rw [hx3_6, hx1_5, word_slli _ _ (by omega) (by omega)]
  have hx2_6 := (hreg6 .x2 (by decide)).trans hx2_5'
  -- 6: ADD x2, x2, x3
  refine supp_ADD hpc6 (by omega) (hcode 6 (by omega)) (by decide) m6 ?_
  intro s7 hpc7 hx2_7 hreg7 m7
  have hx2_7' : s7.getReg .x2 = BitVec.ofNat 64 (416 * (2 ^ (h - 1) * ((idx / 2 ^ h) ^^^ 1))) := by
    rw [hx2_7, hx2_6, hx3_6', ← BitVec.ofNat_add, low_addr_sum h _ h1]
  have hkeep7 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → s7.getReg r = s.getReg r :=
    fun r h1' h2 h3 => (hreg7 r h2).trans ((hreg6 r h3).trans ((hreg5 r h2).trans ((hreg4 r h3).trans
      ((hreg3 r h2).trans ((hreg2 r h1').trans (hreg1 r h1'))))))
  have hx30_7 : s7.getReg .x30 = BitVec.ofNat 64 9126805680 :=
    (hkeep7 .x30 (by decide) (by decide) (by decide)).trans hx30
  -- 7: ADD x10, x30, x2
  refine supp_ADD hpc7 (by omega) (hcode 7 (by omega)) (by decide) m7 ?_
  intro s8 hpc8 hx10_8 hreg8 m8
  have hx10_8' : s8.getReg .x10 =
      BitVec.ofNat 64 (9126805680 + 416 * (2 ^ (h - 1) * ((idx / 2 ^ h) ^^^ 1))) := by
    rw [hx10_8, hx30_7, hx2_7', ← BitVec.ofNat_add]
  refine (next s8 (hpc8.trans (pc_eq (by omega))) hx10_8'
    (fun r h1' h2 h3 h10 => (hreg8 r h10).trans (hkeep7 r h1' h2 h3)) m8).mono rfl
    (fun e he => by convert he using 2)

private theorem l1_supp (m : Nat) {init s : MachineState} {f pc A c o : Nat} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + (2 + 3 * m) ≤ 2006)
    (hcode : ∀ j < 2 + 3 * m, openExpected (pc + j) = l1Expected j)
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 A) (hA8 : A % 8 = 0)
    (hAb : A + 416 * m + 64 ≤ 68719476736) (hm : 32 * (m + 1) ≤ 2048)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + (2 + 3 * m))) →
      (∀ r, r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + (9 + 10 * m)) (o + (1 + m))))) :
    SuppPred (f + (2 + 3 * m)) s (fun e => P (e.charge c o)) := by
  have hAnat : (s.getReg .x10).toNat = A := by rw [hx10, word_toNat_of_lt _ (by omega)]
  rw [show f + (2 + 3 * m) = (f + 3 * m) + 1 + 1 by omega]
  refine supp_ADDI hpc (by omega) (hcode 0 (by omega)) (by decide) mem ?_
  intro s1 hpc1 hx12_1 hreg1 m1
  have hx12n : (s1.getReg .x12).toNat = 0 := by rw [hx12_1, getReg_x0]; decide
  have hx10_1 : (s1.getReg .x10).toNat = A := by rw [hreg1 .x10 (by decide), hAnat]
  refine supp_comp_at hpc1 (by omega) (hcode 1 (by omega))
    ((hreg1 .x5 (by decide)).trans ht0) ((hreg1 .x13 (by decide)).trans hk)
    ((hreg1 .x11 (by decide)).trans hlen)
    (by rw [hx10_1]; exact hA8) (by rw [hx12n]) (by rw [hx10_1]; omega) (by rw [hx12n]; omega)
    (Or.inl (by rw [hx12n]; omega)) m1 ?_
  intro s2 hpc2 hreg2 m2
  refine hashSeq_supp (step10 := 416) m hpc2 (by omega) (fun j hj => by
      rw [show pc + 1 + 1 + j = pc + (2 + j) by omega, hcode (2 + j) (by omega)]
      unfold l1Expected
      rw [if_neg (by omega), if_neg (by omega), show 2 + j - 2 = j by omega]; rfl)
    (by decide) (by decide)
    ((hreg2 .x5).trans ((hreg1 .x5 (by decide)).trans ht0))
    ((hreg2 .x13).trans ((hreg1 .x13 (by decide)).trans hk))
    ((hreg2 .x11).trans ((hreg1 .x11 (by decide)).trans hlen))
    (by rw [hreg2 .x10, hx10_1]; exact hA8) (by rw [hreg2 .x10, hx10_1]; omega)
    (by rw [hreg2 .x12, hx12n]) (by rw [hreg2 .x12, hx12n]; omega) m2 ?_
  intro t hpct hregt mt
  refine (next t (hpct.trans (pc_eq (by omega)))
    (fun r h10 h12 => (hregt r h10 h12).trans ((hreg2 r).trans (hreg1 r h12))) mt).mono rfl
    (fun e he => by convert he using 2 <;> omega)

private theorem reduce_supp (m : Nat) {init s : MachineState} {f pc src dst c o : Nat}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + (3 + 3 * m) ≤ 2006)
    (hcode : ∀ j < 3 + 3 * m, openExpected (pc + j) = reduceExpected src dst j)
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (hsrc : src % 8 = 0) (hdst : dst % 8 = 0) (hsb : src + 64 * m + 64 ≤ 2048)
    (hdb : dst + 32 * (m + 1) ≤ 2048)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + (3 + 3 * m))) →
      (∀ r, r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + (10 + 10 * m)) (o + (1 + m))))) :
    SuppPred (f + (3 + 3 * m)) s (fun e => P (e.charge c o)) := by
  rw [show f + (3 + 3 * m) = (f + 3 * m) + 1 + 1 + 1 by omega]
  refine supp_ADDI hpc (by omega) (hcode 0 (by omega)) (by decide) mem ?_
  intro s1 hpc1 hx10_1 hreg1 m1
  have hx10_1' : s1.getReg .x10 = BitVec.ofNat 64 src := by
    rw [hx10_1, getReg_x0, zero_add64, signExtend12_of_lt _ (by omega)]
  refine supp_ADDI hpc1 (by omega) (hcode 1 (by omega)) (by decide) m1 ?_
  intro s2 hpc2 hx12_2 hreg2 m2
  have hx12_2' : s2.getReg .x12 = BitVec.ofNat 64 dst := by
    rw [hx12_2, getReg_x0, zero_add64, signExtend12_of_lt _ (by omega)]
  have hx10n : (s2.getReg .x10).toNat = src := by
    rw [hreg2 .x10 (by decide), hx10_1', word_toNat_of_lt _ (by omega)]
  have hx12n : (s2.getReg .x12).toNat = dst := by
    rw [hx12_2', word_toNat_of_lt _ (by omega)]
  have hkeep2 : ∀ r, r ≠ .x10 → r ≠ .x12 → s2.getReg r = s.getReg r := fun r h10 h12 =>
    (hreg2 r h12).trans (hreg1 r h10)
  refine supp_comp_at hpc2 (by omega) (hcode 2 (by omega))
    ((hkeep2 .x5 (by decide) (by decide)).trans ht0) ((hkeep2 .x13 (by decide) (by decide)).trans hk)
    ((hkeep2 .x11 (by decide) (by decide)).trans hlen)
    (by rw [hx10n]; exact hsrc) (by rw [hx12n]; exact hdst) (by rw [hx10n]; omega) (by rw [hx12n]; omega)
    (Or.inl (by rw [hx12n]; omega)) m2 ?_
  intro s3 hpc3 hreg3 m3
  refine hashSeq_supp (step10 := 64) m hpc3 (by omega) (fun j hj => by
      rw [show pc + 1 + 1 + 1 + j = pc + (3 + j) by omega, hcode (3 + j) (by omega)]
      unfold reduceExpected
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 3 + j - 3 = j by omega]; rfl)
    (by decide) (by decide)
    ((hreg3 .x5).trans ((hkeep2 .x5 (by decide) (by decide)).trans ht0))
    ((hreg3 .x13).trans ((hkeep2 .x13 (by decide) (by decide)).trans hk))
    ((hreg3 .x11).trans ((hkeep2 .x11 (by decide) (by decide)).trans hlen))
    (by rw [hreg3 .x10, hx10n]; exact hsrc) (by rw [hreg3 .x10, hx10n]; omega)
    (by rw [hreg3 .x12, hx12n]; exact hdst) (by rw [hreg3 .x12, hx12n]; omega) m3 ?_
  intro t hpct hregt mt
  refine (next t (hpct.trans (pc_eq (by omega)))
    (fun r h10 h12 => (hregt r h10 h12).trans ((hreg3 r).trans (hkeep2 r h10 h12))) mt).mono rfl
    (fun e he => by convert he using 2 <;> omega)

private theorem final_supp {init s : MachineState} {f pc src off R c o : Nat} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 3 ≤ 2006)
    (hcode : ∀ j < 3, openExpected (pc + j) = finalExpected src off j)
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (hsrc : src % 8 = 0) (hsb : src + 64 ≤ 2048) (hoff : off % 8 = 0) (hoffb : off < 2048)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 R) (hR : R % 8 = 0) (hRlo : 17314086912 ≤ R)
    (hRb : R + off + 32 ≤ 68719476736)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 3)) →
      (∀ r, r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 10) (o + 1)))) :
    SuppPred (f + 3) s (fun e => P (e.charge c o)) := by
  rw [show f + 3 = f + 1 + 1 + 1 by omega]
  refine supp_ADDI hpc (by omega) (hcode 0 (by omega)) (by decide) mem ?_
  intro s1 hpc1 hx10_1 hreg1 m1
  have hx10_1' : s1.getReg .x10 = BitVec.ofNat 64 src := by
    rw [hx10_1, getReg_x0, zero_add64, signExtend12_of_lt _ (by omega)]
  refine supp_ADDI hpc1 (by omega) (hcode 1 (by omega)) (by decide) m1 ?_
  intro s2 hpc2 hx12_2 hreg2 m2
  have hx12_2' : s2.getReg .x12 = BitVec.ofNat 64 (R + off) := by
    rw [hx12_2, hreg1 .x15 (by decide), hx15, add_ofNat_small _ _ hoffb]
  have hx10n : (s2.getReg .x10).toNat = src := by
    rw [hreg2 .x10 (by decide), hx10_1', word_toNat_of_lt _ (by omega)]
  have hx12n : (s2.getReg .x12).toNat = R + off := by
    rw [hx12_2', word_toNat_of_lt _ (by omega)]
  have hkeep2 : ∀ r, r ≠ .x10 → r ≠ .x12 → s2.getReg r = s.getReg r := fun r h10 h12 =>
    (hreg2 r h12).trans (hreg1 r h10)
  refine supp_comp_at hpc2 (by omega) (hcode 2 (by omega))
    ((hkeep2 .x5 (by decide) (by decide)).trans ht0) ((hkeep2 .x13 (by decide) (by decide)).trans hk)
    ((hkeep2 .x11 (by decide) (by decide)).trans hlen)
    (by rw [hx10n]; exact hsrc) (by rw [hx12n]; omega) (by rw [hx10n]; omega) (by rw [hx12n]; omega)
    (Or.inr (by rw [hx12n]; omega)) m2 ?_
  intro t hpct hregt mt
  refine (next t (hpct.trans (pc_eq (by omega))) (fun r h10 h12 => (hregt r).trans (hkeep2 r h10 h12)) mt).mono rfl
    (fun e he => by convert he using 2 <;> omega)

private def KeepLow (s t : MachineState) : Prop :=
  ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r

private theorem KeepLow.get {s t : MachineState} (h : KeepLow s t) (r : Reg)
    (h1 : r ≠ .x1 := by decide) (h2 : r ≠ .x2 := by decide) (h3 : r ≠ .x3 := by decide)
    (h10 : r ≠ .x10 := by decide) (h12 : r ≠ .x12 := by decide) : t.getReg r = s.getReg r :=
  h r h1 h2 h3 h10 h12

private theorem KeepLow.addr {s t u : MachineState} (h : KeepLow s t)
    (hu : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x10 → u.getReg r = t.getReg r) : KeepLow s u :=
  fun r h1 h2 h3 h10 h12 => (hu r h1 h2 h3 h10).trans (h r h1 h2 h3 h10 h12)

private theorem KeepLow.hash {s t u : MachineState} (h : KeepLow s t)
    (hu : ∀ r, r ≠ .x10 → r ≠ .x12 → u.getReg r = t.getReg r) : KeepLow s u :=
  fun r h1 h2 h3 h10 h12 => (hu r h10 h12).trans (h r h1 h2 h3 h10 h12)

private theorem lowTree_supp {init s : MachineState} {f idx done c o : Nat} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 42))
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx) (hidx : idx < 16777216)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 9126805680)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * done)) (hdone : done + 1 ≤ 16777216)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 248) →
      KeepLow s t → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 605) (o + 57)))) :
    SuppPred (f + 206) s (fun e => P (e.charge c o)) := by
  have k0 : KeepLow s s := fun _ _ _ _ _ _ => rfl
  have hq1 := low_sib_bound idx 1 hidx (by decide) (by decide)
  have hq2 := low_sib_bound idx 2 hidx (by decide) (by decide)
  have hq3 := low_sib_bound idx 3 hidx (by decide) (by decide)
  have hq4 := low_sib_bound idx 4 hidx (by decide) (by decide)
  have hq5 := low_sib_bound idx 5 hidx (by decide) (by decide)
  generalize hQ1 : 2 ^ (1 - 1) * ((idx / 2 ^ 1) ^^^ 1) = q1 at hq1
  generalize hQ2 : 2 ^ (2 - 1) * ((idx / 2 ^ 2) ^^^ 1) = q2 at hq2
  generalize hQ3 : 2 ^ (3 - 1) * ((idx / 2 ^ 3) ^^^ 1) = q3 at hq3
  generalize hQ4 : 2 ^ (4 - 1) * ((idx / 2 ^ 4) ^^^ 1) = q4 at hq4
  generalize hQ5 : 2 ^ (5 - 1) * ((idx / 2 ^ 5) ^^^ 1) = q5 at hq5
  have hR : (34359738368 + 560 * done) % 8 = 0 := by omega
  -- height 1: 54..63
  rw [show f + 206 = (f + 196) + 1 + 1 + 8 by omega]
  refine lowAddr_supp (h := 1) (pc := 42) hpc (by omega) (fun j hj => by interval_cases j <;> rfl) (by decide) (by decide) hx19 hidx hx30 mem ?_
  intro t1 hpc1 hx10_1 hk1 m1
  rw [hQ1] at hx10_1
  have K1 : KeepLow s t1 := k0.addr hk1
  refine supp_ADDI hpc1 (by omega) rfl (by decide) m1 ?_
  intro t2 hpc2 hx12_2 hreg2 m2
  have hx12n : (t2.getReg .x12).toNat = 34359738368 + 560 * done + 48 := by
    rw [hx12_2, hk1 .x15 (by decide) (by decide) (by decide) (by decide), hx15,
      add_ofNat_lit _ 48 (by decide), word_toNat_of_lt _ (by omega)]
  have hx10n : (t2.getReg .x10).toNat = 9126805680 + 416 * q1 := by
    rw [hreg2 .x10 (by decide), hx10_1, word_toNat_of_lt _ (by omega)]
  have K2 : KeepLow s t2 := K1.hash (fun r _ h12 => hreg2 r h12)
  refine supp_comp_at hpc2 (by omega) rfl ((K2.get .x5).trans ht0) ((K2.get .x13).trans hk)
    ((K2.get .x11).trans hlen) (by rw [hx10n]; omega) (by rw [hx12n]; omega)
    (by rw [hx10n]; omega) (by rw [hx12n]; omega) (Or.inr (by rw [hx12n]; omega)) m2 ?_
  intro t3 hpc3 hreg3 m3
  have K3 : KeepLow s t3 := K2.hash (fun r _ _ => hreg3 r)
  -- height 2: 64..79
  rw [show f + 196 = (f + 188) + 8 by omega]
  refine lowAddr_supp (h := 2) (pc := 52) (hpc3.trans (pc_eq (by omega))) (by omega) (fun j hj => by interval_cases j <;> rfl) (by decide) (by decide)
    ((K3.get .x19).trans hx19) hidx ((K3.get .x30).trans hx30) m3 ?_
  intro t4 hpc4 hx10_4 hk4 m4
  rw [hQ2] at hx10_4
  have K4 : KeepLow s t4 := K3.addr hk4
  rw [show f + 188 = (f + 183) + (2 + 3 * 1) by omega]
  refine l1_supp 1 hpc4 (by omega) (fun j hj => by interval_cases j <;> rfl) ((K4.get .x5).trans ht0) ((K4.get .x13).trans hk)
    ((K4.get .x11).trans hlen) hx10_4 (by omega) (by omega) (by omega) m4 ?_
  intro t5 hpc5 hk5 m5
  have K5 : KeepLow s t5 := K4.hash hk5
  rw [show f + 183 = (f + 180) + 3 by omega]
  refine final_supp (src := 0) (off := 80) hpc5 (by omega) (fun j hj => by interval_cases j <;> rfl) ((K5.get .x5).trans ht0)
    ((K5.get .x13).trans hk) ((K5.get .x11).trans hlen) (by decide) (by decide) (by decide) (by decide)
    ((K5.get .x15).trans hx15) hR (by omega) (by omega) m5 ?_
  intro t6 hpc6 hk6 m6
  have K6 : KeepLow s t6 := K5.hash hk6
  -- height 3: 80..107
  rw [show f + 180 = (f + 172) + 8 by omega]
  refine lowAddr_supp (h := 3) (pc := 68) (hpc6.trans (pc_eq (by omega))) (by omega) (fun j hj => by interval_cases j <;> rfl) (by decide) (by decide)
    ((K6.get .x19).trans hx19) hidx ((K6.get .x30).trans hx30) m6 ?_
  intro t7 hpc7 hx10_7 hk7 m7
  rw [hQ3] at hx10_7
  have K7 : KeepLow s t7 := K6.addr hk7
  rw [show f + 172 = (f + 161) + (2 + 3 * 3) by omega]
  refine l1_supp 3 hpc7 (by omega) (fun j hj => by interval_cases j <;> rfl) ((K7.get .x5).trans ht0) ((K7.get .x13).trans hk)
    ((K7.get .x11).trans hlen) hx10_7 (by omega) (by omega) (by omega) m7 ?_
  intro t8 hpc8 hk8 m8
  have K8 : KeepLow s t8 := K7.hash hk8
  rw [show f + 161 = (f + 155) + (3 + 3 * 1) by omega]
  refine reduce_supp 1 (src := 0) (dst := 128) hpc8 (by omega) (fun j hj => by interval_cases j <;> rfl) ((K8.get .x5).trans ht0)
    ((K8.get .x13).trans hk) ((K8.get .x11).trans hlen) (by decide) (by decide) (by decide) (by decide) m8 ?_
  intro t9 hpc9 hk9 m9
  have K9 : KeepLow s t9 := K8.hash hk9
  rw [show f + 155 = (f + 152) + 3 by omega]
  refine final_supp (src := 128) (off := 112) hpc9 (by omega) (fun j hj => by interval_cases j <;> rfl) ((K9.get .x5).trans ht0)
    ((K9.get .x13).trans hk) ((K9.get .x11).trans hlen) (by decide) (by decide) (by decide) (by decide)
    ((K9.get .x15).trans hx15) hR (by omega) (by omega) m9 ?_
  intro t10 hpc10 hk10 m10
  have K10 : KeepLow s t10 := K9.hash hk10
  -- height 4: 108..159
  rw [show f + 152 = (f + 144) + 8 by omega]
  refine lowAddr_supp (h := 4) (pc := 96) (hpc10.trans (pc_eq (by omega))) (by omega) (fun j hj => by interval_cases j <;> rfl) (by decide) (by decide)
    ((K10.get .x19).trans hx19) hidx ((K10.get .x30).trans hx30) m10 ?_
  intro t11 hpc11 hx10_11 hk11 m11
  rw [hQ4] at hx10_11
  have K11 : KeepLow s t11 := K10.addr hk11
  rw [show f + 144 = (f + 121) + (2 + 3 * 7) by omega]
  refine l1_supp 7 hpc11 (by omega) (fun j hj => by interval_cases j <;> rfl) ((K11.get .x5).trans ht0) ((K11.get .x13).trans hk)
    ((K11.get .x11).trans hlen) hx10_11 (by omega) (by omega) (by omega) m11 ?_
  intro t12 hpc12 hk12 m12
  have K12 : KeepLow s t12 := K11.hash hk12
  rw [show f + 121 = (f + 109) + (3 + 3 * 3) by omega]
  refine reduce_supp 3 (src := 0) (dst := 256) hpc12 (by omega) (fun j hj => by interval_cases j <;> rfl) ((K12.get .x5).trans ht0)
    ((K12.get .x13).trans hk) ((K12.get .x11).trans hlen) (by decide) (by decide) (by decide) (by decide) m12 ?_
  intro t13 hpc13 hk13 m13
  have K13 : KeepLow s t13 := K12.hash hk13
  rw [show f + 109 = (f + 103) + (3 + 3 * 1) by omega]
  refine reduce_supp 1 (src := 256) (dst := 384) hpc13 (by omega) (fun j hj => by interval_cases j <;> rfl) ((K13.get .x5).trans ht0)
    ((K13.get .x13).trans hk) ((K13.get .x11).trans hlen) (by decide) (by decide) (by decide) (by decide) m13 ?_
  intro t14 hpc14 hk14 m14
  have K14 : KeepLow s t14 := K13.hash hk14
  rw [show f + 103 = (f + 100) + 3 by omega]
  refine final_supp (src := 384) (off := 144) hpc14 (by omega) (fun j hj => by interval_cases j <;> rfl) ((K14.get .x5).trans ht0)
    ((K14.get .x13).trans hk) ((K14.get .x11).trans hlen) (by decide) (by decide) (by decide) (by decide)
    ((K14.get .x15).trans hx15) hR (by omega) (by omega) m14 ?_
  intro t15 hpc15 hk15 m15
  have K15 : KeepLow s t15 := K14.hash hk15
  -- height 5: 160..259
  rw [show f + 100 = (f + 92) + 8 by omega]
  refine lowAddr_supp (h := 5) (pc := 148) (hpc15.trans (pc_eq (by omega))) (by omega) (fun j hj => by interval_cases j <;> rfl) (by decide) (by decide)
    ((K15.get .x19).trans hx19) hidx ((K15.get .x30).trans hx30) m15 ?_
  intro t16 hpc16 hx10_16 hk16 m16
  rw [hQ5] at hx10_16
  have K16 : KeepLow s t16 := K15.addr hk16
  rw [show f + 92 = (f + 45) + (2 + 3 * 15) by omega]
  refine l1_supp 15 hpc16 (by omega) (fun j hj => by interval_cases j <;> rfl) ((K16.get .x5).trans ht0) ((K16.get .x13).trans hk)
    ((K16.get .x11).trans hlen) hx10_16 (by omega) (by omega) (by omega) m16 ?_
  intro t17 hpc17 hk17 m17
  have K17 : KeepLow s t17 := K16.hash hk17
  rw [show f + 45 = (f + 21) + (3 + 3 * 7) by omega]
  refine reduce_supp 7 (src := 0) (dst := 512) hpc17 (by omega) (fun j hj => by interval_cases j <;> rfl) ((K17.get .x5).trans ht0)
    ((K17.get .x13).trans hk) ((K17.get .x11).trans hlen) (by decide) (by decide) (by decide) (by decide) m17 ?_
  intro t18 hpc18 hk18 m18
  have K18 : KeepLow s t18 := K17.hash hk18
  rw [show f + 21 = (f + 9) + (3 + 3 * 3) by omega]
  refine reduce_supp 3 (src := 512) (dst := 768) hpc18 (by omega) (fun j hj => by interval_cases j <;> rfl) ((K18.get .x5).trans ht0)
    ((K18.get .x13).trans hk) ((K18.get .x11).trans hlen) (by decide) (by decide) (by decide) (by decide) m18 ?_
  intro t19 hpc19 hk19 m19
  have K19 : KeepLow s t19 := K18.hash hk19
  rw [show f + 9 = (f + 3) + (3 + 3 * 1) by omega]
  refine reduce_supp 1 (src := 768) (dst := 896) hpc19 (by omega) (fun j hj => by interval_cases j <;> rfl) ((K19.get .x5).trans ht0)
    ((K19.get .x13).trans hk) ((K19.get .x11).trans hlen) (by decide) (by decide) (by decide) (by decide) m19 ?_
  intro t20 hpc20 hk20 m20
  have K20 : KeepLow s t20 := K19.hash hk20
  refine final_supp (src := 896) (off := 176) hpc20 (by omega) (fun j hj => by interval_cases j <;> rfl) ((K20.get .x5).trans ht0)
    ((K20.get .x13).trans hk) ((K20.get .x11).trans hlen) (by decide) (by decide) (by decide) (by decide)
    ((K20.get .x15).trans hx15) hR (by omega) (by omega) m20 ?_
  intro t21 hpc21 hk21 m21
  refine (next t21 (hpc21.trans (pc_eq (by omega))) (K20.hash hk21) m21).mono rfl
    (fun e he => by convert he using 2 <;> omega)

private theorem highSib_one_supp (h : Nat) (hlo : 6 ≤ h) (hhi : h < 17)
    {init s : MachineState} {f idx done c o : Nat} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * (249 + 11 * (h - 6))))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (16777216 + idx)) (hidx : idx < 16777216)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 8589934624)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * done))
    (hdone : done + 1 ≤ 16777216)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState,
      t.pc = BitVec.ofNat 64 (4096 + 4 * (249 + 11 * (h + 1 - 6))) →
      (∀ r, r ≠ .x1 → r ≠ .x27 → t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 11) o))) :
    SuppPred (f + 11) s (fun e => P (e.charge c o)) := by
  let pc := 249 + 11 * (h - 6)
  have hcode (k : Nat) (hk : k < 11) : openExpected (pc + k) = highSibExpected h k := by
    rw [openExpected_ge258 (by omega) (by omega)]
    have hm : pc + k - 249 = 11 * (h - 6) + k := by omega
    rw [hm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hk, show 6 + (h - 6) = h by omega]
  have h_srli : ((16777216 + idx) / 2 ^ h) < 524288 := by
    have p2 : 2 ^ 6 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hlo
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : 524288 * 2 ^ 6 ≤ 524288 * 2 ^ h := Nat.mul_le_mul_left 524288 p2
    omega
  have h_sib : (((16777216 + idx) / 2 ^ h) ^^^ 1) < 524288 := by
    change _ < 2 ^ 19
    exact Nat.xor_lt_two_pow (by omega) (by decide)
  rw [show f + 11 = (f + 8) + 3 by omega]
  refine supp_SRLI hpc (by omega) (hcode 0 (by omega)) (by decide) mem ?_
  intro s1 hpc1 hx1_1 hreg1 hmem1
  have hx1_1' : s1.getReg .x1 = BitVec.ofNat 64 ((16777216 + idx) / 2 ^ h) := by
    rw [hx1_1, hx20, word_srli _ h (by omega) (by omega)]
  refine supp_SLLI hpc1 (by omega) (hcode 1 (by omega)) (by decide) hmem1 ?_
  intro s2 hpc2 hx1_2 hreg2 hmem2
  have hx1_2' : s2.getReg .x1 = BitVec.ofNat 64 (((16777216 + idx) / 2 ^ h) * 2 ^ 5) := by
    rw [hx1_2, hx1_1', word_slli_k _ 5 (by omega) (by decide)]
  have hx21_2 : s2.getReg .x21 = BitVec.ofNat 64 8589934624 :=
    (hreg2 .x21 (by decide)).trans ((hreg1 .x21 (by decide)).trans hx21)
  refine supp_XOR hpc2 (by omega) (hcode 2 (by omega)) (by decide) hmem2 ?_
  intro s4 hpc4 hx27_4 hreg4 hmem4
  have hx27_4' : s4.getReg .x27 = BitVec.ofNat 64 (8589934592 + 32 * (((16777216 + idx) / 2 ^ h) ^^^ 1)) := by
    rw [hx27_4, hx1_2', hx21_2, sib_xor_word _ (by omega)]
  have hkeep4 : ∀ r, r ≠ .x1 → r ≠ .x27 → s4.getReg r = s.getReg r := fun r hr1 hr27 =>
    (hreg4 r hr27).trans ((hreg2 r hr1).trans (hreg1 r hr1))
  have hx15_4 : s4.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * done) :=
    (hkeep4 .x15 (by decide) (by decide)).trans hx15
  refine copy4_supp (dstOff := 16 + 32 * h) hpc4 (by omega) (fun j hj => by
      rw [show pc + 1 + 1 + 1 + j = pc + (3 + j) by omega, hcode (3 + j) (by omega)]
      interval_cases j <;> rfl)
    (by decide) (by omega)
    (by rw [hx27_4', word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx27_4', word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx15_4, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx15_4, word_toNat_of_lt _ (by omega)]; omega)
    (Or.inr (by rw [hx15_4, word_toNat_of_lt _ (by omega)]; omega))
    (by decide) (by decide) hmem4 ?_
  intro t hpct hregt hmemt
  rw [show c + 1 + 1 + 1 + 8 = c + 11 by omega]
  exact next t (by rw [hpct]; congr 2; omega)
    (fun r hr1 hr27 => (hregt r hr1).trans (hkeep4 r hr1 hr27))
    hmemt

private theorem highSib_all_supp (k h : Nat) (hk : h + k = 17) (hlo : 6 ≤ h)
    {init s : MachineState} {f idx done c o : Nat} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * (249 + 11 * (h - 6))))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (16777216 + idx)) (hidx : idx < 16777216)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 8589934624)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * done))
    (hdone : done + 1 ≤ 16777216)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 370) →
      (∀ r, r ≠ .x1 → r ≠ .x27 → t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 11 * k) o))) :
    SuppPred (f + 11 * k) s (fun e => P (e.charge c o)) := by
  induction k generalizing h c s with
  | zero =>
    have hh : h = 17 := by omega
    subst hh
    simp only [Nat.mul_zero, Nat.add_zero] at hpc ⊢
    exact next s (by rw [hpc]) (fun _ _ _ => rfl) mem
  | succ k ih =>
    rw [show f + 11 * (k + 1) = (f + 11 * k) + 11 by omega]
    refine highSib_one_supp h hlo (by omega) hpc hx20 hidx hx21 hx15 hdone mem ?_
    intro t1 hpc1 hreg1 hmem1
    refine ih (h + 1) (by omega) (by omega) hpc1
      ((hreg1 .x20 (by decide) (by decide)).trans hx20)
      ((hreg1 .x21 (by decide) (by decide)).trans hx21)
      ((hreg1 .x15 (by decide) (by decide)).trans hx15) hmem1 ?_
    intro t2 hpc2 hreg2 hmem2
    rw [show c + 11 + 11 * k = c + 11 * (k + 1) by omega]
    exact next t2 hpc2
      (fun r hr1 hr27 => (hreg2 r hr1 hr27).trans (hreg1 r hr1 hr27)) hmem2

/-! ### Prologue (`0..6`) and Loop Body (`8..556`) -/

private theorem prologue_supp (d : BitVec (8 * Artifact.submission.sizes.trapdoor)) (p : Positions)
    {f : Nat} {P : Execution → Prop}
    (hk : p.card ≤ 16777216)
    (hidxOk : ∀ j, j < p.card →
      (rd (view (Artifact.submission.initialState .opening (d, p))) (17179869184 + 8 * j) 64).toNat < 16777216)
    (next : ∀ s : MachineState, s.pc = BitVec.ofNat 64 (4096 + 4 * 8) →
      LoopInv (Artifact.submission.initialState .opening (d, p)) s 0 p.card →
      SuppPred f s (fun e => P (e.charge 8 0))) :
    SuppPred (f + 8) (Artifact.submission.initialState .opening (d, p)) P := by
  let s0 := Artifact.submission.initialState .opening (d, p)
  have hpc0 : s0.pc = BitVec.ofNat 64 (4096 + 4 * 0) := rfl
  have hx12 : s0.getReg .x12 = BitVec.ofNat 64 8589934592 := rfl
  have hx13 : s0.getReg .x13 = BitVec.ofNat 64 17179869184 := rfl
  have hx15 : s0.getReg .x15 = BitVec.ofNat 64 34359738368 := rfl
  have hx16 : s0.getReg .x16 = BitVec.ofNat 64 p.card := rfl
  have mem0 : IndicesUntouched s0 s0 := fun _ _ _ => rfl
  refine (?_ : SuppPred (f + 8) s0 (fun e => P (e.charge 0 0))).mono rfl
    (fun e he => by rwa [charge_zero] at he)
  refine supp_ADDI hpc0 (by omega) rfl (by decide) mem0 ?_
  intro s1 hpc1 hx9_1 hreg1 mem1
  refine supp_LUI hpc1 (by omega) rfl (by decide) (by decide : _ = BitVec.ofNat 64 536870912) mem1 ?_
  intro s2 hpc2 hx28_2 hreg2 mem2
  have hx9_2 : s2.getReg .x9 = BitVec.ofNat 64 8589934592 := by
    rw [hreg2 .x9 (by decide), hx9_1, hx12]; decide
  refine supp_ADD hpc2 (by omega) rfl (by decide) mem2 ?_
  intro s3 hpc3 hx28_3 hreg3 mem3
  have hx28_3' : s3.getReg .x28 = BitVec.ofNat 64 9126805504 := by
    rw [hx28_3, hx9_2, hx28_2]; decide
  have hx13_3 : s3.getReg .x13 = BitVec.ofNat 64 17179869184 :=
    (hreg3 .x13 (by decide)).trans ((hreg2 .x13 (by decide)).trans ((hreg1 .x13 (by decide)).trans hx13))
  refine supp_ADDI hpc3 (by omega) rfl (by decide) mem3 ?_
  intro s4 hpc4 hx18_4 hreg4 mem4
  have hx15_4 : s4.getReg .x15 = BitVec.ofNat 64 34359738368 :=
    (hreg4 .x15 (by decide)).trans ((hreg3 .x15 (by decide)).trans
      ((hreg2 .x15 (by decide)).trans ((hreg1 .x15 (by decide)).trans hx15)))
  refine supp_ADDI hpc4 (by omega) rfl (by decide) mem4 ?_
  intro s5 hpc5 hx25_5 hreg5 mem5
  refine supp_LUI hpc5 (by omega) rfl (by decide) (by decide : _ = BitVec.ofNat 64 16777216) mem5 ?_
  intro s6 hpc6 hx29_6 hreg6 mem6
  refine supp_ADDI hpc6 (by omega) rfl (by decide) mem6 ?_
  intro s7' hpc7' hx30_7 hreg7' mem7'
  have hx9_7' : s7'.getReg .x9 = BitVec.ofNat 64 8589934592 :=
    (hreg7' .x9 (by decide)).trans ((hreg6 .x9 (by decide)).trans
      ((hreg5 .x9 (by decide)).trans ((hreg4 .x9 (by decide)).trans (hreg3 .x9 (by decide) |>.trans hx9_2))))
  -- 7: ADDI x21, x9, 32
  refine supp_ADDI hpc7' (by omega) rfl (by decide) mem7' ?_
  intro s7 hpc7 hx21_7 hreg21 mem7
  have hx21_7' : s7.getReg .x21 = BitVec.ofNat 64 8589934624 := by
    rw [hx21_7, hx9_7', add_ofNat_lit _ 32 (by decide)]
  have hreg7 : ∀ r, r ≠ .x30 → r ≠ .x21 → s7.getReg r = s6.getReg r := fun r hr h21 =>
    (hreg21 r h21).trans (hreg7' r hr)
  have hx30_7' : s7.getReg .x30 = s6.getReg .x28 + signExtend12 176 :=
    (hreg21 .x30 (by decide)).trans hx30_7
  have h5 : s0.getReg .x5 = 0 := rfl
  have inv : LoopInv s0 s7 0 p.card := {
    x5 := by
      rw [hreg7 .x5 (by decide) (by decide), hreg6 .x5 (by decide), hreg5 .x5 (by decide), hreg4 .x5 (by decide),
        hreg3 .x5 (by decide), hreg2 .x5 (by decide), hreg1 .x5 (by decide), h5]
    x30 := by
      rw [hx30_7', hreg6 .x28 (by decide), hreg5 .x28 (by decide), hreg4 .x28 (by decide), hx28_3',
        add_ofNat_lit _ 176 (by decide)]
    x9 := (hreg7 .x9 (by decide) (by decide)).trans ((hreg6 .x9 (by decide)).trans
      ((hreg5 .x9 (by decide)).trans ((hreg4 .x9 (by decide)).trans (hreg3 .x9 (by decide) |>.trans hx9_2))))
    x28 := (hreg7 .x28 (by decide) (by decide)).trans ((hreg6 .x28 (by decide)).trans
      ((hreg5 .x28 (by decide)).trans ((hreg4 .x28 (by decide)).trans hx28_3')))
    x25 := (hreg7 .x25 (by decide) (by decide)).trans ((hreg6 .x25 (by decide)).trans
      (by rw [hx25_5, hx15_4]; decide))
    x29 := (hreg7 .x29 (by decide) (by decide)).trans hx29_6
    x21 := hx21_7'
    x18 := (hreg7 .x18 (by decide) (by decide)).trans ((hreg6 .x18 (by decide)).trans
      ((hreg5 .x18 (by decide)).trans (by rw [hx18_4, hx13_3]; decide)))
    x15 := (hreg7 .x15 (by decide) (by decide)).trans ((hreg6 .x15 (by decide)).trans
      ((hreg5 .x15 (by decide)).trans hx15_4))
    x16 := (hreg7 .x16 (by decide) (by decide)).trans ((hreg6 .x16 (by decide)).trans
      ((hreg5 .x16 (by decide)).trans ((hreg4 .x16 (by decide)).trans
      ((hreg3 .x16 (by decide)).trans ((hreg2 .x16 (by decide)).trans ((hreg1 .x16 (by decide)).trans hx16))))))
    bound := by omega
    idxOk := by simpa using hidxOk
    memIdx := mem7
  }
  exact next s7 hpc7 inv

private theorem loopHead1_supp {init s : MachineState} {f done rem c o : Nat} {P : Execution → Prop}
    (inv : LoopInv init s done (rem + 1)) (hpc8 : s.pc = BitVec.ofNat 64 (4096 + 4 * 9))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 17) →
      t.getReg .x19 = BitVec.ofNat 64 (rd (view init) (17179869184 + 8 * done) 64).toNat →
      t.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * ((rd (view init) (17179869184 + 8 * done) 64).toNat / 2)) →
      (∀ r, r ≠ .x19 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x26 → t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 8) o))) :
    SuppPred (f + 8) s (fun e => P (e.charge c o)) := by
  let idx := (rd (view init) (17179869184 + 8 * done) 64).toNat
  have hidx : idx < 16777216 := inv.idxOk done (by omega)
  have hpair : idx / 2 < 8388608 := by omega
  have bnd := inv.bound
  have h8al : (s.getReg .x18 + signExtend12 0#12).toNat % 8 = 0 := by
    rw [inv.x18, add_ofNat_small _ 0 (by decide), word_toNat_of_lt _ (by omega)]; omega
  have h8hi : (s.getReg .x18 + signExtend12 0#12).toNat + 8 ≤ 68719476736 := by
    rw [inv.x18, add_ofNat_small _ 0 (by decide), word_toNat_of_lt _ (by omega)]; omega
  -- 8: LD x19, 0(x18)
  refine supp_LD_at hpc8 (by omega) rfl (by decide) h8al h8hi inv.memIdx ?_
  intro s9 hpc9 hx19_9 hreg9 mem9
  have hx19_9' : s9.getReg .x19 = BitVec.ofNat 64 idx := by
    rw [hx19_9, inv.x18, add_ofNat_lit _ 0 (by decide), word_toNat_of_lt _ (by omega),
      Nat.add_zero, indices_rd_eq inv.memIdx (by omega) (by omega), ofNat_toNat64]
  -- 9: SRLI x1, x19, 1
  refine supp_SRLI hpc9 (by omega) rfl (by decide) mem9 ?_
  intro s10 hpc10 hx1_10 hreg10 mem10
  have hx1_10' : s10.getReg .x1 = BitVec.ofNat 64 (idx / 2) := by
    rw [hx1_10, hx19_9', word_srli_k _ 1 (by omega) (by decide)]; rfl
  -- 10: SLLI x2, x1, 8
  refine supp_SLLI hpc10 (by omega) rfl (by decide) mem10 ?_
  intro s11 hpc11 hx2_11 hreg11 mem11
  have hx2_11' : s11.getReg .x2 = BitVec.ofNat 64 (256 * (idx / 2)) := by
    rw [hx2_11, hx1_10', word_slli_k _ 8 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx1_11 : s11.getReg .x1 = BitVec.ofNat 64 (idx / 2) := (hreg11 .x1 (by decide)).trans hx1_10'
  -- 11: SLLI x3, x1, 7
  refine supp_SLLI hpc11 (by omega) rfl (by decide) mem11 ?_
  intro s12 hpc12 hx3_12 hreg12 mem12
  have hx3_12' : s12.getReg .x3 = BitVec.ofNat 64 (128 * (idx / 2)) := by
    rw [hx3_12, hx1_11, word_slli_k _ 7 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx2_12 : s12.getReg .x2 = BitVec.ofNat 64 (256 * (idx / 2)) := (hreg12 .x2 (by decide)).trans hx2_11'
  -- 12: ADD x2, x2, x3
  refine supp_ADD hpc12 (by omega) rfl (by decide) mem12 ?_
  intro s13 hpc13 hx2_13 hreg13 mem13
  have hx2_13' : s13.getReg .x2 = BitVec.ofNat 64 (384 * (idx / 2)) := by
    rw [hx2_13, hx2_12, hx3_12', ← BitVec.ofNat_add]; congr 1; omega
  have hx1_13 : s13.getReg .x1 = BitVec.ofNat 64 (idx / 2) :=
    (hreg13 .x1 (by decide)).trans ((hreg12 .x1 (by decide)).trans hx1_11)
  -- 13: SLLI x3, x1, 5
  refine supp_SLLI hpc13 (by omega) rfl (by decide) mem13 ?_
  intro s14 hpc14 hx3_14 hreg14 mem14
  have hx3_14' : s14.getReg .x3 = BitVec.ofNat 64 (32 * (idx / 2)) := by
    rw [hx3_14, hx1_13, word_slli_k _ 5 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx2_14 : s14.getReg .x2 = BitVec.ofNat 64 (384 * (idx / 2)) := (hreg14 .x2 (by decide)).trans hx2_13'
  -- 14: ADD x1, x2, x3
  refine supp_ADD hpc14 (by omega) rfl (by decide) mem14 ?_
  intro s15 hpc15 hx1_15 hreg15 mem15
  have hx1_15' : s15.getReg .x1 = BitVec.ofNat 64 (416 * (idx / 2)) := by
    rw [hx1_15, hx2_14, hx3_14', ← BitVec.ofNat_add]; congr 1; omega
  have hkeep15 : ∀ r, r ≠ .x19 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → s15.getReg r = s.getReg r :=
    fun r h19 h1 h2 h3 =>
      (hreg15 r h1).trans ((hreg14 r h3).trans ((hreg13 r h2).trans ((hreg12 r h3).trans
        ((hreg11 r h2).trans ((hreg10 r h1).trans (hreg9 r h19))))))
  have hx28_15 : s15.getReg .x28 = BitVec.ofNat 64 9126805504 :=
    (hkeep15 .x28 (by decide) (by decide) (by decide) (by decide)).trans inv.x28
  -- 15: ADD x26, x28, x1
  refine supp_ADD hpc15 (by omega) rfl (by decide) mem15 ?_
  intro s16 hpc16 hx26_16 hreg16 mem16
  have hx26_16' : s16.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2)) := by
    rw [hx26_16, hx28_15, hx1_15', ← BitVec.ofNat_add]
  have hx19_16 : s16.getReg .x19 = BitVec.ofNat 64 idx :=
    (hreg16 .x19 (by decide)).trans ((hreg15 .x19 (by decide)).trans ((hreg14 .x19 (by decide)).trans
      ((hreg13 .x19 (by decide)).trans ((hreg12 .x19 (by decide)).trans ((hreg11 .x19 (by decide)).trans
        ((hreg10 .x19 (by decide)).trans hx19_9'))))))
  exact next s16 hpc16 hx19_16 hx26_16'
    (fun r h19 h1 h2 h3 h26 => (hreg16 r h26).trans (hkeep15 r h19 h1 h2 h3)) mem16

private theorem loopHead2_supp {init s : MachineState} {f idx c o : Nat} {P : Execution → Prop}
    (hpc16 : s.pc = BitVec.ofNat 64 (4096 + 4 * 17))
    (hx5 : s.getReg .x5 = 0)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx) (hidx : idx < 16777216)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2)))
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 25) →
      t.getReg .x1 = BitVec.ofNat 64 (idx &&& 1) →
      (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x7 →
        r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      ∀ pcost ≤ 30, SuppPred f t (fun e => P (e.charge (c + (7 + pcost)) (o + 1)))) :
    SuppPred (f + 8) s (fun e => P (e.charge c o)) := by
  let par := idx &&& 1
  have hpar : par < 2 := by have : par ≤ 1 := Nat.and_le_right; omega
  have hpair : idx / 2 < 8388608 := by omega
  -- 17: ANDI x1, x19, 1
  refine supp_ANDI hpc16 (by omega) rfl (by decide) mem ?_
  intro s25 hpc25 hx1_17 hreg25 mem25
  have hx1_25 : s25.getReg .x1 = BitVec.ofNat 64 par := by
    rw [hx1_17, hx19, word_andi1_lit idx (by omega)]
  have hx26_25 : s25.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2)) :=
    (hreg25 .x26 (by decide)).trans hx26
  -- 18: SUB x3, x0, x1
  refine supp_SUB hpc25 (by omega) rfl (by decide) mem25 ?_
  intro s26 hpc26 hx3_26 hreg26 mem26
  -- 19: ANDI x3, x3, 216
  refine supp_ANDI hpc26 (by omega) rfl (by decide) mem26 ?_
  intro s30 hpc30 hx3_30 hreg30 mem30
  have hx3_30' : s30.getReg .x3 = BitVec.ofNat 64 (216 * par) := by
    rw [hx3_30, hx3_26, getReg_x0, hx1_25]; exact sel216_word par hpar
  have hkeep30 : ∀ r, r ≠ .x3 → r ≠ .x4 → s30.getReg r = s25.getReg r := fun r h3 _ =>
    (hreg30 r h3).trans (hreg26 r h3)
  have hx26_30 : s30.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2)) :=
    (hkeep30 .x26 (by decide) (by decide)).trans hx26_25
  -- 20: ADD x10, x26, x3
  refine supp_ADD hpc30 (by omega) rfl (by decide) mem30 ?_
  intro s31 hpc31 hx10_31 hreg31 mem31
  have hx10_31' : s31.getReg .x10 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2) + 216 * par) := by
    rw [hx10_31, hx26_30, hx3_30', ← BitVec.ofNat_add]
  -- 21: ADDI x11, x0, 200
  refine supp_ADDI hpc31 (by omega) rfl (by decide) mem31 ?_
  intro s32 hpc32 hx11_32 hreg32 mem32
  -- 22: XORI x12, x3, 16  (x12 = 16 + 184 * par)
  refine supp_XORI hpc32 (by omega) rfl (by decide) mem32 ?_
  intro s33 hpc33 hx12_33 hreg33 mem33
  -- 23: ADDI x13, x0, 2
  refine supp_ADDI hpc33 (by omega) rfl (by decide) mem33 ?_
  intro s34 hpc34 hx13_34 hreg34 mem34
  have hkeep34 : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s34.getReg r = s30.getReg r :=
    fun r h10 h11 h12 h13 =>
      (hreg34 r h13).trans ((hreg33 r h12).trans ((hreg32 r h11).trans (hreg31 r h10)))
  have hx10_34 : s34.getReg .x10 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2) + 216 * par) :=
    (hreg34 .x10 (by decide)).trans ((hreg33 .x10 (by decide)).trans ((hreg32 .x10 (by decide)).trans hx10_31'))
  have hx11_34 : s34.getReg .x11 = 200 := by
    rw [(hreg34 .x11 (by decide)).trans ((hreg33 .x11 (by decide)).trans hx11_32), getReg_x0]
    decide
  have hx3_32 : s32.getReg .x3 = BitVec.ofNat 64 (216 * par) :=
    (hreg32 .x3 (by decide)).trans ((hreg31 .x3 (by decide)).trans hx3_30')
  have hx12_34 : s34.getReg .x12 = BitVec.ofNat 64 (16 + 184 * par) := by
    rw [(hreg34 .x12 (by decide)).trans hx12_33, hx3_32]; exact selXor16_word par hpar
  have h12nat : (s34.getReg .x12).toNat = 16 + 184 * par := by
    rw [hx12_34, word_toNat_of_lt _ (by omega)]
  have hx13_34' : s34.getReg .x13 = 2 := by
    rw [hx13_34, getReg_x0]; decide
  have hx5_34 : s34.getReg .x5 = 0 :=
    (hkeep34 .x5 (by decide) (by decide) (by decide) (by decide)).trans
      ((hkeep30 .x5 (by decide) (by decide)).trans ((hreg25 .x5 (by decide)).trans hx5))
  have h10nat : (s34.getReg .x10).toNat = 9126805504 + 416 * (idx / 2) + 216 * par := by
    rw [hx10_34, word_toNat_of_lt _ (by omega)]
  -- 24: ECALL invPerm
  refine supp_invPerm_at hpc34 (by omega) rfl hx5_34 hx13_34' hx11_34
    (by rw [h10nat]; omega) (by rw [h12nat]; omega)
    (by rw [h10nat]; omega) (by rw [h12nat]; omega)
    (Or.inl (by rw [h12nat]; omega)) mem34 ?_
  intro s35 hpc35 hreg35 mem35 pcost hpcost
  have hx1_35 : s35.getReg .x1 = BitVec.ofNat 64 par :=
    (hreg35 .x1).trans ((hkeep34 .x1 (by decide) (by decide) (by decide) (by decide)).trans
      ((hkeep30 .x1 (by decide) (by decide)).trans hx1_25))
  rw [show c + 1 + 1 + 1 + 1 + 1 + 1 + 1 + pcost = c + (7 + pcost) by omega]
  exact next s35 hpc35 hx1_35 (fun r h1 _ h3 h4 _ _ h10 h11 h12 h13 =>
    (hreg35 r).trans ((hkeep34 r h10 h11 h12 h13).trans
      ((hkeep30 r h3 h4).trans (hreg25 r h1)))) mem35 pcost hpcost

private theorem loopHead3_supp {init s : MachineState} {f idx done c o : Nat} {P : Execution → Prop}
    (hpc36 : s.pc = BitVec.ofNat 64 (4096 + 4 * 25))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx) (hidx : idx < 16777216)
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (idx &&& 1))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2)))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * done)) (hdone : done + 1 ≤ 16777216)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 42) →
      t.getReg .x11 = 64 → t.getReg .x13 = 0 →
      (∀ r, r ≠ .x1 → r ≠ .x27 → r ≠ .x11 → r ≠ .x13 → t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 17) o))) :
    SuppPred (f + 17) s (fun e => P (e.charge c o)) := by
  -- 34..36: sib = (idx &&& 1) ^^^ 1, x27 = x26 + 32*sib
  let sib := (idx &&& 1) ^^^ 1
  have hsib : sib < 2 := and_xor1_lt_pow idx 1 (by decide)
  have hpair : idx / 2 < 8388608 := by omega
  refine supp_XORI hpc36 (by omega) rfl (by decide) mem ?_
  intro s43 hpc43 hx1_43 hreg43 mem43
  have h_xand1 : (idx &&& 1) ≤ 1 := Nat.and_le_right
  have hx1_43' : s43.getReg .x1 = BitVec.ofNat 64 sib := by
    rw [hx1_43, hx1, word_xori1_lit _ (by omega)]
  refine supp_SLLI hpc43 (by omega) rfl (by decide) mem43 ?_
  intro s44 hpc44 hx1_44 hreg44 mem44
  have hx1_44' : s44.getReg .x1 = BitVec.ofNat 64 (32 * sib) := by
    rw [hx1_44, hx1_43', word_slli_k _ 5 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx26_44 : s44.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2)) :=
    (hreg44 .x26 (by decide)).trans ((hreg43 .x26 (by decide)).trans hx26)
  refine supp_ADD hpc44 (by omega) rfl (by decide) mem44 ?_
  intro s45 hpc45 hx27_45 hreg45 mem45
  have hx27_45' : s45.getReg .x27 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2) + 32 * sib) := by
    rw [hx27_45, hx26_44, hx1_44', ← BitVec.ofNat_add]
  have hkeep45 : ∀ r, r ≠ .x1 → r ≠ .x27 → s45.getReg r = s.getReg r := fun r h1 h27 =>
    (hreg45 r h27).trans ((hreg44 r h1).trans (hreg43 r h1))
  have h15nat : (s45.getReg .x15).toNat = 34359738368 + 560 * done := by
    rw [hkeep45 .x15 (by decide) (by decide), hx15, word_toNat_of_lt _ (by omega)]
  -- 37..40: copy2 200(x0)->0(x15), 208(x0)->8(x15)
  refine copy1_supp (srcOff := 200) (dstOff := 0) hpc45 (by omega) rfl rfl (by decide) (by decide)
    (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide)
    (by rw [h15nat]; omega) (by rw [h15nat]; omega) (Or.inr (by rw [h15nat]; omega))
    (by decide) (by decide) mem45 ?_
  intro s38 hpc38 hreg38 mem38
  have h15_38 : (s38.getReg .x15).toNat = 34359738368 + 560 * done := by
    rw [hreg38 .x15 (by decide), h15nat]
  refine copy1_supp (srcOff := 208) (dstOff := 8) hpc38 (by omega) rfl rfl (by decide) (by decide)
    (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide)
    (by rw [h15_38]; omega) (by rw [h15_38]; omega) (Or.inr (by rw [h15_38]; omega))
    (by decide) (by decide) mem38 ?_
  intro s41 hpc41 hreg40 mem41
  have hkeep41 : ∀ r, r ≠ .x1 → r ≠ .x27 → s41.getReg r = s.getReg r := fun r h1 h27 =>
    (hreg40 r h1).trans ((hreg38 r h1).trans (hkeep45 r h1 h27))
  have hx27_41 : s41.getReg .x27 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2) + 32 * sib) :=
    (hreg40 .x27 (by decide)).trans ((hreg38 .x27 (by decide)).trans hx27_45')
  have hx15_41 : s41.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * done) :=
    (hkeep41 .x15 (by decide) (by decide)).trans hx15
  -- 41..48: copy4 x15, x27 168 16
  have h27nat : (s41.getReg .x27).toNat = 9126805504 + 416 * (idx / 2) + 32 * sib := by
    rw [hx27_41, word_toNat_of_lt _ (by omega)]
  have h15nat41 : (s41.getReg .x15).toNat = 34359738368 + 560 * done := by
    rw [hx15_41, word_toNat_of_lt _ (by omega)]
  refine copy4_supp (srcOff := 176) (dstOff := 16) hpc41 (by omega) (fun j hj => by interval_cases j <;> rfl)
    (by decide) (by decide)
    (by rw [h27nat]; omega)
    (by rw [h27nat]; omega)
    (by rw [h15nat41]; omega)
    (by rw [h15nat41]; omega)
    (Or.inr (by rw [h15nat41]; omega))
    (by decide) (by decide) mem41 ?_
  intro s53 hpc53 hreg53 mem53
  -- 49: ADDI x11, x0, 64 ; 50: ADDI x13, x0, 0
  refine supp_ADDI hpc53 (by omega) rfl (by decide) mem53 ?_
  intro s54 hpc54 hx11_54 hreg54 mem54
  refine supp_ADDI hpc54 (by omega) rfl (by decide) mem54 ?_
  intro s55 hpc55 hx13_55 hreg55 mem55
  rw [show c + 1 + 1 + 1 + 2 + 2 + 8 + 1 + 1 = c + 17 by omega]
  exact next s55 hpc55
    (by rw [hreg55 .x11 (by decide), hx11_54, getReg_x0]; decide)
    (by rw [hx13_55, getReg_x0]; decide)
    (fun r h1 h27 h11 h13 => (hreg55 r h13).trans ((hreg54 r h11).trans ((hreg53 r h1).trans (hkeep41 r h1 h27)))) mem55

private theorem loopBody_supp {init s : MachineState} {f done rem : Nat} {P : Execution → Prop}
    (inv : LoopInv init s done (rem + 1)) (hpc8 : s.pc = BitVec.ofNat 64 (4096 + 4 * 9))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 8) →
      LoopInv init t (done + 1) rem →
      ∀ pcost ≤ 30, SuppPred f t (fun e => P (e.charge (763 + pcost) 58))) :
    SuppPred (f + 365) s P := by
  refine (?_ : SuppPred (f + 365) s (fun e => P (e.charge 0 0))).mono rfl
    (fun e he => by rwa [charge_zero] at he)
  let idx := (rd (view init) (17179869184 + 8 * done) 64).toNat
  have hidx : idx < 16777216 := inv.idxOk done (by omega)
  have hdone : done + 1 ≤ 16777216 := by have := inv.bound; omega
  -- 8..15
  rw [show f + 365 = (f + 357) + 8 by omega]
  refine loopHead1_supp (c := 0) (o := 0) inv hpc8 ?_
  intro s16 hpc16 hx19_16 hx26_16 hkeep16 mem16
  have hx5_16 : s16.getReg .x5 = 0 := (hkeep16 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x5
  -- 16..35
  rw [show f + 357 = (f + 349) + 8 by omega]
  refine loopHead2_supp (c := 0 + 8) (o := 0) hpc16 hx5_16 hx19_16 hidx hx26_16 mem16 ?_
  intro s36 hpc36 hx1_36 hkeep36 mem36 pcost hpcost
  have hx19_36 : s36.getReg .x19 = BitVec.ofNat 64 idx :=
    (hkeep36 .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hx19_16
  have hx26_36 : s36.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2)) :=
    (hkeep36 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hx26_16
  have hkeepAll36 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x15 ∨ r = .x16 ∨ r = .x30 ∨ r = .x21 →
      s36.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep36 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans
        (hkeep16 _ (by decide) (by decide) (by decide) (by decide) (by decide))
  -- 36..53
  rw [show f + 349 = (f + 332) + 17 by omega]
  refine loopHead3_supp hpc36 hx19_36 hidx hx1_36 hx26_36
    ((hkeepAll36 .x15 (by simp)).trans inv.x15) hdone mem36 ?_
  intro s54 hpc54 hx11_54 hx13_54 hkeep54 mem54
  have hkeepAll54 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x15 ∨ r = .x16 ∨ r = .x30 ∨ r = .x21 →
      s54.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep54 _ (by decide) (by decide) (by decide) (by decide)).trans (hkeepAll36 _ (by simp))
  have hx19_54 : s54.getReg .x19 = BitVec.ofNat 64 idx :=
    (hkeep54 .x19 (by decide) (by decide) (by decide) (by decide)).trans hx19_36
  -- 54..259: sibling subtrees of heights 1..5
  rw [show f + 332 = (f + 126) + 206 by omega]
  refine lowTree_supp hpc54 ((hkeepAll54 .x5 (by simp)).trans inv.x5) hx13_54 hx11_54 hx19_54 hidx
    ((hkeepAll54 .x30 (by simp)).trans inv.x30) ((hkeepAll54 .x15 (by simp)).trans inv.x15) hdone mem54 ?_
  intro s260 hpc260 K260 mem260
  have hkeepAll260 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x15 ∨ r = .x16 ∨ r = .x30 ∨ r = .x21 →
      s260.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (K260.get _).trans (hkeepAll54 _ (by simp))
  have hx19_260 : s260.getReg .x19 = BitVec.ofNat 64 idx := (K260.get .x19).trans hx19_54
  -- 260: ADD x20, x29, x19
  rw [show f + 126 = (f + 125) + 1 by omega]
  refine supp_ADD hpc260 (by omega) rfl (by decide) mem260 ?_
  intro s261 hpc261 hx20_261 hreg261 mem261
  have hx20_261' : s261.getReg .x20 = BitVec.ofNat 64 (16777216 + idx) := by
    rw [hx20_261, (hkeepAll260 .x29 (by simp)).trans inv.x29, hx19_260, ← BitVec.ofNat_add]
  have hkeep261 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x15 ∨ r = .x16 ∨ r = .x30 ∨ r = .x21 →
      s261.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hreg261 _ (by decide)).trans (hkeepAll260 _ (by simp))
  -- 261..404: highSib_all_supp 12 6
  rw [show f + 125 = (f + 4) + 11 * 11 by omega]
  refine highSib_all_supp 11 6 rfl le_rfl (hpc261.trans (pc_eq (by omega))) hx20_261' hidx
    ((hkeep261 .x21 (by simp)).trans inv.x21) ((hkeep261 .x15 (by simp)).trans inv.x15) hdone mem261 ?_
  intro s536 hpc536 hkeep536 mem536
  have hkeepAll554 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x15 ∨ r = .x16 ∨ r = .x30 ∨ r = .x21 →
      s536.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep536 _ (by decide) (by decide)).trans (hkeep261 _ (by simp))
  -- 405: ADDI x15, x15, 560
  refine supp_ADDI hpc536 (by omega) rfl (by decide) mem536 ?_
  intro s554 hpc554 hx15_554' hreg554 mem554
  have hx15_554 : s554.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * (done + 1)) := by
    rw [hx15_554', (hkeepAll554 .x15 (by simp)).trans inv.x15, add_ofNat_lit_w _ 560 (by decide),
      word_toNat_of_lt _ (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  -- 406: ADDI x18, x18, 8
  refine supp_ADDI hpc554 (by omega) rfl (by decide) mem554 ?_
  intro s555 hpc555 hx18_555 hreg555 mem555
  -- 407: ADDI x16, x16, -1
  refine supp_ADDI hpc555 (by omega) rfl (by decide) mem555 ?_
  intro s556 hpc556 hx16_556 hreg556 mem556
  -- 408: JAL x0 -> 7
  refine supp_JAL0 (target := 8) hpc556 (by omega) rfl (by decide) mem556 ?_
  intro s7next hpc7next hreg7next mem7next
  have hrem_bnd : done + (rem + 1) ≤ 16777216 := inv.bound
  have invNext : LoopInv init s7next (done + 1) rem := {
    x5 := (hreg7next .x5).trans ((hreg556 .x5 (by decide)).trans
      ((hreg555 .x5 (by decide)).trans ((hreg554 .x5 (by decide)).trans ((hkeepAll554 .x5 (by simp)).trans inv.x5))))
    x9 := (hreg7next .x9).trans ((hreg556 .x9 (by decide)).trans
      ((hreg555 .x9 (by decide)).trans ((hreg554 .x9 (by decide)).trans ((hkeepAll554 .x9 (by simp)).trans inv.x9))))
    x28 := (hreg7next .x28).trans ((hreg556 .x28 (by decide)).trans
      ((hreg555 .x28 (by decide)).trans ((hreg554 .x28 (by decide)).trans ((hkeepAll554 .x28 (by simp)).trans inv.x28))))
    x25 := (hreg7next .x25).trans ((hreg556 .x25 (by decide)).trans
      ((hreg555 .x25 (by decide)).trans ((hreg554 .x25 (by decide)).trans ((hkeepAll554 .x25 (by simp)).trans inv.x25))))
    x29 := (hreg7next .x29).trans ((hreg556 .x29 (by decide)).trans
      ((hreg555 .x29 (by decide)).trans ((hreg554 .x29 (by decide)).trans ((hkeepAll554 .x29 (by simp)).trans inv.x29))))
    x30 := (hreg7next .x30).trans ((hreg556 .x30 (by decide)).trans
      ((hreg555 .x30 (by decide)).trans ((hreg554 .x30 (by decide)).trans ((hkeepAll554 .x30 (by simp)).trans inv.x30))))
    x21 := (hreg7next .x21).trans ((hreg556 .x21 (by decide)).trans
      ((hreg555 .x21 (by decide)).trans ((hreg554 .x21 (by decide)).trans ((hkeepAll554 .x21 (by simp)).trans inv.x21))))
    x18 := by
      rw [hreg7next .x18, hreg556 .x18 (by decide), hx18_555,
        (hreg554 .x18 (by decide)).trans ((hkeepAll554 .x18 (by simp)).trans inv.x18), add_ofNat_lit_w _ 8 (by decide), word_toNat_of_lt _ (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    x15 := (hreg7next .x15).trans ((hreg556 .x15 (by decide)).trans
      ((hreg555 .x15 (by decide)).trans hx15_554))
    x16 := by
      rw [hreg7next .x16, hx16_556, hreg555 .x16 (by decide),
        (hreg554 .x16 (by decide)).trans ((hkeepAll554 .x16 (by simp)).trans inv.x16)]
      exact add_ofNat_neg1 rem (by omega)
    bound := by omega
    idxOk := fun j hj => inv.idxOk j (by omega)
    memIdx := mem7next
  }
  refine (next s7next hpc7next invNext pcost hpcost).mono rfl (fun e he => by convert he using 2 <;> omega)

/-! ### Full opening loop, exit, coin-freedom, and `OpenRuns` -/

/-! ### Exit-path layer copies (`401..912`, `917..1428`, `1435..1946`) -/

private theorem openExpected_layerA {j : Nat} (hj : j < 512) :
    openExpected (401 + j) = layerCopyExpected j := by
  unfold openExpected
  rw [if_neg (show ¬ (401 + j < 42) by omega),
    if_neg (show ¬ (401 + j < 248) by omega),
    if_neg (show ¬ (401 + j = 248) by omega),
    if_neg (show ¬ (401 + j < 370) by omega),
    if_neg (show ¬ (401 + j < 374) by omega),
    if_neg (show ¬ (401 + j < 397) by omega),
    if_neg (show ¬ (401 + j < 401) by omega),
    if_pos (show 401 + j < 913 by omega), Nat.add_sub_cancel_left]

private theorem openExpected_layerB {j : Nat} (hj : j < 512) :
    openExpected (917 + j) = layerCopyExpected j := by
  unfold openExpected
  rw [if_neg (show ¬ (917 + j < 42) by omega),
    if_neg (show ¬ (917 + j < 248) by omega),
    if_neg (show ¬ (917 + j = 248) by omega),
    if_neg (show ¬ (917 + j < 370) by omega),
    if_neg (show ¬ (917 + j < 374) by omega),
    if_neg (show ¬ (917 + j < 397) by omega),
    if_neg (show ¬ (917 + j < 401) by omega),
    if_neg (show ¬ (917 + j < 913) by omega),
    if_neg (show ¬ (917 + j < 917) by omega),
    if_pos (show 917 + j < 1429 by omega), Nat.add_sub_cancel_left]

private theorem openExpected_layerC {j : Nat} (hj : j < 512) :
    openExpected (1435 + j) = layerCopyExpected j := by
  unfold openExpected
  rw [if_neg (show ¬ (1435 + j < 42) by omega),
    if_neg (show ¬ (1435 + j < 248) by omega),
    if_neg (show ¬ (1435 + j = 248) by omega),
    if_neg (show ¬ (1435 + j < 370) by omega),
    if_neg (show ¬ (1435 + j < 374) by omega),
    if_neg (show ¬ (1435 + j < 397) by omega),
    if_neg (show ¬ (1435 + j < 401) by omega),
    if_neg (show ¬ (1435 + j < 913) by omega),
    if_neg (show ¬ (1435 + j < 917) by omega),
    if_neg (show ¬ (1435 + j < 1429) by omega),
    if_neg (show ¬ (1435 + j < 1435) by omega),
    if_pos (show 1435 + j < 1947 by omega), Nat.add_sub_cancel_left]

private theorem supp_BNE_true {init s : MachineState} {f pc target c o : Nat} {r1 r2 : Reg}
    {imm : BitVec 13} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .BNE r1 r2 imm) (hne : s.getReg r1 ≠ s.getReg r2)
    (htgt : BitVec.ofNat 64 (4096 + 4 * pc) + signExtend13 imm = BitVec.ofNat 64 (4096 + 4 * target))
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * target) →
      (∀ r, t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  refine supp_step_plain_at hpc hlt hi rfl (by simp [memAccess]) rfl ?_
  have hexc : execInstrBr s (.BNE r1 r2 imm) = s.setPC (BitVec.ofNat 64 (4096 + 4 * target)) := by
    simp [execInstrBr, hne, hpc, htgt]
  rw [hexc]
  exact next _ rfl (fun _ => rfl) mem

private theorem supp_BNE_false {init s : MachineState} {f pc c o : Nat} {r1 r2 : Reg} {imm : BitVec 13}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .BNE r1 r2 imm) (heq : s.getReg r1 = s.getReg r2)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  refine supp_step_plain_at hpc hlt hi rfl (by simp [memAccess]) rfl ?_
  have hexc : execInstrBr s (.BNE r1 r2 imm) = s.setPC (s.pc + 4) := by
    simp [execInstrBr, heq]
  rw [hexc]
  exact next _ (by change s.pc + 4 = _; rw [hpc, pc_add4]) (fun _ => rfl) mem

private theorem layerCopy_supp (B S n w : Nat) {init s : MachineState} {f c o R : Nat} {P : Execution → Prop}
    (hB : ∀ j, j < 512 → openExpected (B + j) = layerCopyExpected j) (hBlt : B + 512 ≤ 2006)
    (hw : w + n ≤ 256)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * (B + 2 * w)))
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 S) (hS8 : S % 8 = 0) (hShi : S + 2048 ≤ 68719476736)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 R) (hR8 : R % 8 = 0) (hRlo : 17314086912 ≤ R)
    (hRhi : R + 2048 ≤ 68719476736)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (B + 2 * (w + n))) →
      (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 2 * n) o))) :
    SuppPred (f + 2 * n) s (fun e => P (e.charge c o)) := by
  induction n generalizing w s c with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at next ⊢
    exact next s hpc (fun _ _ => rfl) mem
  | succ n ih =>
    rw [show f + 2 * (n + 1) = (f + 2 * n) + 2 by omega]
    have h27 : (s.getReg .x27).toNat = S := by rw [hx27, word_toNat_of_lt _ (by omega)]
    have h15 : (s.getReg .x15).toNat = R := by rw [hx15, word_toNat_of_lt _ (by omega)]
    refine copy1_supp (srcOff := 8 * w) (dstOff := 8 * w) hpc (by omega)
      (by rw [hB _ (by omega)]; unfold layerCopyExpected
          rw [if_pos (by omega), show 2 * w / 2 = w by omega])
      (by rw [show B + 2 * w + 1 = B + (2 * w + 1) by omega, hB _ (by omega)]
          unfold layerCopyExpected
          rw [if_neg (by omega), show (2 * w + 1) / 2 = w by omega])
      (by omega) (by omega) (by rw [h27]; omega) (by rw [h27]; omega)
      (by rw [h15]; omega) (by rw [h15]; omega) (Or.inr (by rw [h15]; omega))
      (by decide) (by decide) mem ?_
    intro t1 hpc1 hreg1 hmem1
    refine ih (w + 1) (by omega) (hpc1.trans (by congr 2)) ((hreg1 .x27 (by decide)).trans hx27)
      ((hreg1 .x15 (by decide)).trans hx15) hmem1 ?_
    intro t2 hpc2 hreg2 hmem2
    rw [show c + 2 + 2 * n = c + 2 * (n + 1) by omega]
    exact next t2 (hpc2.trans (by congr 2; omega))
      (fun r hr => (hreg2 r hr).trans (hreg1 r hr)) hmem2

/-! ### c2 exit: view-tracking one-step combinators -/

private theorem vsupp_rd_at {init s : MachineState} {f pc c o : Nat} {dst : Reg} {v : Word}
    {ins : Instr} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = ins) (hp : isPlain ins = true) (hm : memAccess s ins = none)
    (hc : instructionCycles (.base ins) = 1) (hrd0 : dst ≠ .x0)
    (hexc : execInstrBr s ins = (s.setReg dst v).setPC (s.pc + 4))
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = v → (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  refine supp_step_plain_at hpc hlt hi hp hm hc ?_
  rw [hexc]
  exact next _ (by change s.pc + 4 = _; rw [hpc, pc_add4])
    (by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd0])
    (fun r hr => by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm])
    (view_setPC_setReg s dst v (s.pc + 4))
    (indicesUntouched_reg mem (view_setPC_setReg s dst v (s.pc + 4)))

private theorem vsupp_ADDI {init s : MachineState} {f pc c o : Nat} {dst rs : Reg} {imm : BitVec 12}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .ADDI dst rs imm) (hrd0 : dst ≠ .x0)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs + signExtend12 imm →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) :=
  vsupp_rd_at hpc hlt hi rfl (by simp [memAccess]) rfl hrd0 rfl mem next

private theorem vsupp_ADD {init s : MachineState} {f pc c o : Nat} {dst r1 r2 : Reg}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .ADD dst r1 r2) (hrd0 : dst ≠ .x0)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg r1 + s.getReg r2 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) :=
  vsupp_rd_at hpc hlt hi rfl (by simp [memAccess]) rfl hrd0 rfl mem next

private theorem vsupp_SUB {init s : MachineState} {f pc c o : Nat} {dst r1 r2 : Reg}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .SUB dst r1 r2) (hrd0 : dst ≠ .x0)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg r1 - s.getReg r2 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) :=
  vsupp_rd_at hpc hlt hi rfl (by simp [memAccess]) rfl hrd0 rfl mem next

private theorem vsupp_SLLI {init s : MachineState} {f pc c o : Nat} {dst rs : Reg} {sh : BitVec 6}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .SLLI dst rs sh) (hrd0 : dst ≠ .x0)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs <<< sh.toNat →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) :=
  vsupp_rd_at hpc hlt hi rfl (by simp [memAccess]) rfl hrd0 rfl mem next

private theorem vsupp_SRLI {init s : MachineState} {f pc c o : Nat} {dst rs : Reg} {sh : BitVec 6}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .SRLI dst rs sh) (hrd0 : dst ≠ .x0)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs >>> sh.toNat →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) :=
  vsupp_rd_at hpc hlt hi rfl (by simp [memAccess]) rfl hrd0 rfl mem next

private theorem vsupp_LUI {init s : MachineState} {f pc c o : Nat} {dst : Reg} {imm : BitVec 20}
    {v : Word} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .LUI dst imm) (hrd0 : dst ≠ .x0)
    (hv : (imm.zeroExtend 32 <<< 12).signExtend 64 = v)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = v → (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  have hexc : execInstrBr s (.LUI dst imm) = (s.setReg dst v).setPC (s.pc + 4) := by
    subst hv; rfl
  exact vsupp_rd_at hpc hlt hi rfl (by simp [memAccess]) rfl hrd0 hexc mem next

private theorem vsupp_LD {init s : MachineState} {f pc c o : Nat} {dst rs : Reg} {u : BitVec 12}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .LD dst rs u) (hrd0 : dst ≠ .x0)
    (hal : (s.getReg rs + signExtend12 u).toNat % 8 = 0)
    (hhi : (s.getReg rs + signExtend12 u).toNat + 8 ≤ 68719476736)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = rd (view s) (s.getReg rs + signExtend12 u).toNat 64 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  intro e he
  have hf := fetch_open hpc hlt; rw [hi] at hf
  have hs := step_LD s dst rs u hal hhi
  obtain ⟨e', he', rfl⟩ := (supp_ord hf (by simp) hs).mp he
  rw [show instructionCycles (.base (.LD dst rs u)) = 1 from rfl, charge_charge0]
  exact next _ (by rw [exec_LD_pc, hpc, pc_add4])
    (exec_LD_getReg_self s dst rs u hrd0 hal hhi)
    (fun r hr => exec_LD_getReg_ne s dst rs r u hr)
    (exec_LD_view s dst rs u)
    (indicesUntouched_reg mem (exec_LD_view s dst rs u)) e' he'

private theorem vsupp_SD {init s : MachineState} {f pc c o : Nat} {base val : Reg} {u : BitVec 12}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .SD base val u)
    (hal : (s.getReg base + signExtend12 u).toNat % 8 = 0)
    (hhi : (s.getReg base + signExtend12 u).toNat + 8 ≤ 68719476736)
    (hdis : (s.getReg base + signExtend12 u).toNat + 8 ≤ 17179869184 ∨
      17314086912 ≤ (s.getReg base + signExtend12 u).toNat)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) →
      view t = put (view s) (s.getReg base + signExtend12 u).toNat (s.getReg val) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  intro e he
  have hf := fetch_open hpc hlt; rw [hi] at hf
  have hs := step_SD s base val u hal hhi
  obtain ⟨e', he', rfl⟩ := (supp_ord hf (by simp) hs).mp he
  rw [show instructionCycles (.base (.SD base val u)) = 1 from rfl, charge_charge0]
  exact next _ (by rw [exec_SD_pc, hpc, pc_add4])
    (fun r => exec_SD_getReg s base val u r)
    (exec_SD_view s base val u hal hhi)
    (indicesUntouched_put mem (exec_SD_view s base val u hal hhi) hdis) e' he'

private theorem vsupp_BNE_true {init s : MachineState} {f pc target c o : Nat} {r1 r2 : Reg}
    {imm : BitVec 13} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .BNE r1 r2 imm) (hne : s.getReg r1 ≠ s.getReg r2)
    (htgt : BitVec.ofNat 64 (4096 + 4 * pc) + signExtend13 imm = BitVec.ofNat 64 (4096 + 4 * target))
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * target) →
      (∀ r, t.getReg r = s.getReg r) → view t = view s → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  refine supp_step_plain_at hpc hlt hi rfl (by simp [memAccess]) rfl ?_
  have hexc : execInstrBr s (.BNE r1 r2 imm) = s.setPC (BitVec.ofNat 64 (4096 + 4 * target)) := by
    simp [execInstrBr, hne, hpc, htgt]
  rw [hexc]
  exact next _ rfl (fun _ => rfl) rfl mem

private theorem vsupp_BNE_false {init s : MachineState} {f pc c o : Nat} {r1 r2 : Reg} {imm : BitVec 13}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .BNE r1 r2 imm) (heq : s.getReg r1 = s.getReg r2)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) → view t = view s → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  refine supp_step_plain_at hpc hlt hi rfl (by simp [memAccess]) rfl ?_
  have hexc : execInstrBr s (.BNE r1 r2 imm) = s.setPC (s.pc + 4) := by
    simp [execInstrBr, heq]
  rw [hexc]
  exact next _ (by change s.pc + 4 = _; rw [hpc, pc_add4]) (fun _ => rfl) rfl mem

private theorem vsupp_JAL0 {init s : MachineState} {f pc target c o : Nat} {imm : BitVec 21}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .JAL .x0 imm)
    (htgt : BitVec.ofNat 64 (4096 + 4 * pc) + signExtend21 imm = BitVec.ofNat 64 (4096 + 4 * target))
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * target) →
      (∀ r, t.getReg r = s.getReg r) → view t = view s → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 1) o))) :
    SuppPred (f + 1) s (fun e => P (e.charge c o)) := by
  refine supp_step_plain_at hpc hlt hi rfl (by simp [memAccess]) rfl ?_
  have hpc' : (execInstrBr s (.JAL .x0 imm)).pc = BitVec.ofNat 64 (4096 + 4 * target) := by
    change s.pc + signExtend21 imm = _
    rw [hpc, htgt]
  have hreg : ∀ r, (execInstrBr s (.JAL .x0 imm)).getReg r = s.getReg r := by
    intro r
    simp only [execInstrBr, MachineState.getReg_setPC]
    by_cases hr : r = .x0
    · subst r; rfl
    · exact MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr h.symm)
  have hview : view (execInstrBr s (.JAL .x0 imm)) = view s := by
    simp only [execInstrBr]
    exact view_setPC_setReg s .x0 _ _
  exact next _ hpc' hreg hview mem

/-! ### c2 exit arithmetic -/

private theorem addr_lit (x : BitVec 64) (b v : Nat) (hb : b < 2048) (hx : x.toNat = v)
    (hv : v + b < 2 ^ 64) : (x + signExtend12 (OfNat.ofNat b : BitVec 12)).toNat = v + b := by
  rw [add_ofNat_lit_w x b hb, hx, word_toNat_of_lt _ hv]

private theorem reg_lit (x : BitVec 64) (b v : Nat) (hb : b < 2048) (hx : x = BitVec.ofNat 64 v)
    (hv : v + b < 2 ^ 64) : x + signExtend12 (OfNat.ofNat b : BitVec 12) = BitVec.ofNat 64 (v + b) := by
  rw [add_ofNat_lit_w x b hb, hx, word_toNat_of_lt _ (by omega)]

private theorem reg_m1024 (v : Nat) (hv : v + 1024 < 2 ^ 64) :
    BitVec.ofNat 64 (v + 1024) + signExtend12 (3072 : BitVec 12) = BitVec.ofNat 64 v := by
  have he : signExtend12 (3072 : BitVec 12) = BitVec.ofNat 64 (2 ^ 64 - 1024) := by decide
  rw [he, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem toNat_ofNat_lt {v : Nat} (hv : v < 2 ^ 64) {x : BitVec 64} (hx : x = BitVec.ofNat 64 v) :
    x.toNat = v := by rw [hx, word_toNat_of_lt _ hv]

private theorem ofNat_ne_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro e
  have := congrArg BitVec.toNat e
  rw [word_toNat_of_lt _ ha, word_toNat_of_lt _ hb] at this
  exact h this

/-- Slot-16 address list entries: zero or the slot 16 of an output record. -/
def DOk (x : Nat) : Prop := x = 0 ∨ ∃ j, j < 128 ∧ x = 34359738896 + 560 * j

def GoodAm (m : Mem) : Prop := ∀ q, q < 128 → DOk (rd m (34359870464 + 8 * q) 64).toNat

private theorem goodA_put {m : Mem} (h : GoodAm m) {a w : Nat} (v : BitVec w)
    (hdis : 8 * a + w ≤ 8 * 34359870464 ∨ 34359871488 ≤ a) : GoodAm (put m a v) := by
  intro q hq
  rw [far m v (by omega)]
  exact h q hq

private theorem supp_cost_eq {f : Nat} {s : MachineState} {P : Execution → Prop} {c c' o : Nat}
    (h : c' = c) (hs : SuppPred f s (fun e => P (e.charge c o))) :
    SuppPred f s (fun e => P (e.charge c' o)) := by subst h; exact hs

/-! ### c2 exit loops (`Z` zeroes marks and the address list, `KN` marks groups and lists slots,
`W` copies each uncovered layer node into the next listed slot) -/

private theorem zLoop_supp (n : Nat) {init s : MachineState} {f c o : Nat} {P : Execution → Prop}
    (hn : 0 < n) (hn' : n ≤ 128)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1961))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (34359869440 + 8 * (128 - n)))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 34359870464)
    (hz : ∀ q, q < 128 - n → rd (view s) (34359870464 + 8 * q) 64 = 0)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 1965) →
      (∀ r, r ≠ .x6 → t.getReg r = s.getReg r) →
      (∀ q, q < 128 → rd (view t) (34359870464 + 8 * q) 64 = 0) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 4 * n) o))) :
    SuppPred (f + 4 * n) s (fun e => P (e.charge c o)) := by
  induction n generalizing s c with
  | zero => omega
  | succ n ih =>
    have h6 : (s.getReg .x6).toNat = 34359869440 + 8 * (128 - (n + 1)) :=
      toNat_ofNat_lt (by omega) hx6
    rw [show f + 4 * (n + 1) = (((f + 4 * n) + 1) + 1 + 1) + 1 by omega]
    refine vsupp_SD hpc (by omega) rfl (by rw [addr_lit _ 0 _ (by omega) h6 (by omega)]; omega)
      (by rw [addr_lit _ 0 _ (by omega) h6 (by omega)]; omega)
      (Or.inr (by rw [addr_lit _ 0 _ (by omega) h6 (by omega)]; omega)) mem ?_
    intro s1 hpc1 hreg1 hv1 mem1
    have h6' : (s1.getReg .x6).toNat = 34359869440 + 8 * (128 - (n + 1)) := by rw [hreg1]; exact h6
    refine vsupp_SD hpc1 (by omega) rfl (by rw [addr_lit _ 1024 _ (by omega) h6' (by omega)]; omega)
      (by rw [addr_lit _ 1024 _ (by omega) h6' (by omega)]; omega)
      (Or.inr (by rw [addr_lit _ 1024 _ (by omega) h6' (by omega)]; omega)) mem1 ?_
    intro s2 hpc2 hreg2 hv2 mem2
    refine vsupp_ADDI hpc2 (by omega) rfl (by decide) mem2 ?_
    intro s3 hpc3 hx6_3 hreg3 hv3 mem3
    have hx6_3' : s3.getReg .x6 = BitVec.ofNat 64 (34359869440 + 8 * (128 - n)) := by
      rw [hx6_3, hreg2, hreg1, reg_lit _ 8 _ (by omega) hx6 (by omega)]
      try (exact congrArg (BitVec.ofNat 64) (by omega))
    have hx8_3 : s3.getReg .x8 = BitVec.ofNat 64 34359870464 := by
      rw [hreg3 .x8 (by decide), hreg2, hreg1, hx8]
    have hz3 : ∀ q, q < 128 - n → rd (view s3) (34359870464 + 8 * q) 64 = 0 := by
      intro q hq
      rw [hv3, hv2, hreg1 .x6, addr_lit _ 1024 _ (by omega) h6 (by omega), hv1,
        addr_lit _ 0 _ (by omega) h6 (by omega)]
      by_cases hqe : q = 128 - (n + 1)
      · subst hqe
        rw [show 34359869440 + 8 * (128 - (n + 1)) + 1024 = 34359870464 + 8 * (128 - (n + 1)) by omega,
          selfRead]
        rfl
      · rw [far _ _ (by omega), far _ _ (by omega)]
        exact hz q (by omega)
    have hk3 : ∀ r, r ≠ .x6 → s3.getReg r = s.getReg r := fun r hr => by
      rw [hreg3 r hr, hreg2, hreg1]
    by_cases hlast : n = 0
    · subst hlast
      have heq : s3.getReg .x6 = s3.getReg .x8 := by rw [hx6_3', hx8_3]
      refine vsupp_BNE_false hpc3 (by omega) rfl heq mem3 ?_
      intro s4 hpc4 hreg4 hv4 mem4
      refine supp_cost_eq (by omega) (next s4 hpc4 (fun r hr => by rw [hreg4, hk3 r hr]) ?_ mem4)
      intro q hq
      rw [hv4]; exact hz3 q (by omega)
    · have hne : s3.getReg .x6 ≠ s3.getReg .x8 := by
        rw [hx6_3', hx8_3]; exact ofNat_ne_of_lt (by omega) (by omega) (by omega)
      refine vsupp_BNE_true (target := 1961) hpc3 (by omega) rfl hne (by decide) mem3 ?_
      intro s4 hpc4 hreg4 hv4 mem4
      refine ih (s := s4) (c := c + 1 + 1 + 1 + 1) (by omega) (by omega) hpc4 (by rw [hreg4]; exact hx6_3')
        (by rw [hreg4]; exact hx8_3) (fun q hq => by rw [hv4]; exact hz3 q hq) mem4 ?_
      intro t hpct hregt hzt memt
      refine supp_cost_eq (by omega) (next t hpct (fun r hr => by rw [hregt r hr, hreg4, hk3 r hr]) hzt memt)

private theorem knLoop_supp (n : Nat) {init s : MachineState} {f c o r : Nat} {P : Execution → Prop}
    (hn : 0 < n) (hn' : n ≤ 128) (hr : r ≤ 128 - n)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1971))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (17179869184 + 8 * (128 - n)))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (34359870464 + 8 * r))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (34359738896 + 560 * (128 - n)))
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 17179870208)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 34359869440)
    (hidx : ∀ j, j < 128 → (rd (view init) (17179869184 + 8 * j) 64).toNat < 16777216)
    (hgood : ∀ q, q < r → (rd (view s) (34359870464 + 8 * q) 64).toNat = 0 ∨
      ∃ j, j < 128 ∧ (rd (view s) (34359870464 + 8 * q) 64).toNat = 34359738896 + 560 * j)
    (hzero : ∀ q, r ≤ q → q < 128 → rd (view s) (34359870464 + 8 * q) 64 = 0)
    (mem : IndicesUntouched init s)
    (next : ∀ (t : MachineState) (u : Nat), u ≤ 12 * n → t.pc = BitVec.ofNat 64 (4096 + 4 * 1983) →
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x14 → q ≠ .x17 → q ≠ .x22 → q ≠ .x23 → t.getReg q = s.getReg q) →
      GoodAm (view t) → IndicesUntouched init t →
      SuppPred (f + (12 * n - u)) t (fun e => P (e.charge (c + u) o))) :
    SuppPred (f + 12 * n) s (fun e => P (e.charge c o)) := by
  induction n generalizing s c r f with
  | zero => omega
  | succ n ih =>
    have j_lt : 128 - (n + 1) < 128 := by omega
    have h14 : (s.getReg .x14).toNat = 17179869184 + 8 * (128 - (n + 1)) := toNat_ofNat_lt (by omega) hx14
    rw [show f + 12 * (n + 1) = ((f + 12 * n + 2) + 5) + 1 + 1 + 1 + 1 + 1 by omega]
    -- 1971: LD x1, 0(x14)
    refine vsupp_LD hpc (by omega) rfl (by decide) (by rw [addr_lit _ 0 _ (by omega) h14 (by omega)]; omega)
      (by rw [addr_lit _ 0 _ (by omega) h14 (by omega)]; omega) mem ?_
    intro s1 hpc1 hx1_1 hreg1 hv1 mem1
    have hg : (s1.getReg .x1).toNat < 16777216 := by
      rw [hx1_1, addr_lit _ 0 _ (by omega) h14 (by omega), Nat.add_zero,
        indices_rd_eq mem (by omega) (by omega)]
      exact hidx _ j_lt
    -- 1972: SRLI x1, x1, 17
    refine vsupp_SRLI hpc1 (by omega) rfl (by decide) mem1 ?_
    intro s2 hpc2 hx1_2 hreg2 hv2 mem2
    let g := (s1.getReg .x1).toNat / 2 ^ 17
    have hg128 : g < 128 := by
      show (s1.getReg .x1).toNat / 2 ^ 17 < 128
      rw [show (2 : Nat) ^ 17 = 131072 by norm_num]; omega
    have hx1_2' : s2.getReg .x1 = BitVec.ofNat 64 g := by
      rw [hx1_2, ← ofNat_toNat64 (s1.getReg .x1), word_srli_bv _ _ (by omega)]
      rfl
    -- 1973: SLLI x2, x1, 3
    refine vsupp_SLLI hpc2 (by omega) rfl (by decide) mem2 ?_
    intro s3 hpc3 hx2_3 hreg3 hv3 mem3
    have hx2_3' : s3.getReg .x2 = BitVec.ofNat 64 (8 * g) := by
      rw [hx2_3, hx1_2', word_slli_bv _ _ (by omega)]
      congr 1
      rw [show BitVec.toNat (3 : BitVec 6) = 3 from rfl]; ring
    -- 1974: ADD x2, x2, x7
    refine vsupp_ADD hpc3 (by omega) rfl (by decide) mem3 ?_
    intro s4 hpc4 hx2_4 hreg4 hv4 mem4
    have hx7_3 : s3.getReg .x7 = BitVec.ofNat 64 34359869440 := by
      rw [hreg3 .x7 (by decide), hreg2 .x7 (by decide), hreg1 .x7 (by decide), hx7]
    have hx2_4' : s4.getReg .x2 = BitVec.ofNat 64 (34359869440 + 8 * g) := by
      rw [hx2_4, hx2_3', hx7_3, ← BitVec.ofNat_add]; congr 1; omega
    have h2 : (s4.getReg .x2).toNat = 34359869440 + 8 * g := toNat_ofNat_lt (by omega) hx2_4'
    -- 1975: SD x31, 0(x2)
    refine vsupp_SD hpc4 (by omega) rfl (by rw [addr_lit _ 0 _ (by omega) h2 (by omega)]; omega)
      (by rw [addr_lit _ 0 _ (by omega) h2 (by omega)]; omega)
      (Or.inr (by rw [addr_lit _ 0 _ (by omega) h2 (by omega)]; omega)) mem4 ?_
    intro s5 hpc5 hreg5 hv5 mem5
    have hA5 : ∀ q, q < 128 → rd (view s5) (34359870464 + 8 * q) 64 = rd (view s) (34359870464 + 8 * q) 64 := by
      intro q hq
      rw [hv5, addr_lit _ 0 _ (by omega) h2 (by omega), far _ _ (by omega), hv4, hv3, hv2, hv1]
    have hk5 : ∀ q, q ≠ .x1 → q ≠ .x2 → s5.getReg q = s.getReg q := fun q h1 h2' => by
      rw [hreg5, hreg4 q h2', hreg3 q h2', hreg2 q h1, hreg1 q h1]
    have hx1_5 : s5.getReg .x1 = BitVec.ofNat 64 g := by
      rw [hreg5, hreg4 .x1 (by decide), hreg3 .x1 (by decide), hx1_2']
    -- the tail `KN1` (1979..1982) from a state at 1979
    have tail : ∀ (s6 : MachineState) (r' F c6 : Nat), r' ≤ 128 - n →
        s6.pc = BitVec.ofNat 64 (4096 + 4 * 1979) →
        (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x22 → s6.getReg q = s.getReg q) →
        s6.getReg .x1 = BitVec.ofNat 64 g →
        s6.getReg .x22 = BitVec.ofNat 64 (34359870464 + 8 * r') →
        (∀ q, q < r' → (rd (view s6) (34359870464 + 8 * q) 64).toNat = 0 ∨
          ∃ j, j < 128 ∧ (rd (view s6) (34359870464 + 8 * q) 64).toNat = 34359738896 + 560 * j) →
        (∀ q, r' ≤ q → q < 128 → rd (view s6) (34359870464 + 8 * q) 64 = 0) →
        IndicesUntouched init s6 → c ≤ c6 → c6 ≤ c + 8 → F + c6 = f + 12 * (n + 1) + c →
        SuppPred F s6 (fun e => P (e.charge c6 o)) := by
      intro s6 r' F c6 hr' hpc6 hk6 hx1_6 hx22_6 hg6 hz6 mem6 hc6a hc6 hF
      rw [show F = ((F - 4) + 1 + 1 + 1) + 1 by omega]
      refine vsupp_ADDI hpc6 (by omega) rfl (by decide) mem6 ?_
      intro s7 hpc7 _ hreg7 hv7 mem7
      refine vsupp_ADDI hpc7 (by omega) rfl (by decide) mem7 ?_
      intro s8 hpc8 hx23_8 hreg8 hv8 mem8
      refine vsupp_ADDI hpc8 (by omega) rfl (by decide) mem8 ?_
      intro s9 hpc9 hx14_9 hreg9 hv9 mem9
      have hv96 : view s9 = view s6 := by rw [hv9, hv8, hv7]
      have hx14_9' : s9.getReg .x14 = BitVec.ofNat 64 (17179869184 + 8 * (128 - n)) := by
        rw [hx14_9, hreg8 .x14 (by decide), hreg7 .x14 (by decide), hk6 .x14 (by decide) (by decide) (by decide),
          reg_lit _ 8 _ (by omega) hx14 (by omega)]
        try (exact congrArg (BitVec.ofNat 64) (by omega))
      have hx23_9 : s9.getReg .x23 = BitVec.ofNat 64 (34359738896 + 560 * (128 - n)) := by
        rw [hreg9 .x23 (by decide), hx23_8, hreg7 .x23 (by decide), hk6 .x23 (by decide) (by decide) (by decide),
          reg_lit _ 560 _ (by omega) hx23 (by omega)]
        try (exact congrArg (BitVec.ofNat 64) (by omega))
      have hk9 : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x14 → q ≠ .x17 → q ≠ .x22 → q ≠ .x23 →
          s9.getReg q = s.getReg q := fun q h1 h2' h14 h17 h22 h23 => by
        rw [hreg9 q h14, hreg8 q h23, hreg7 q h17, hk6 q h1 h2' h22]
      have hx24_9 : s9.getReg .x24 = BitVec.ofNat 64 17179870208 := by
        rw [hk9 .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx24]
      by_cases hlast : n = 0
      · subst hlast
        have heq : s9.getReg .x14 = s9.getReg .x24 := by rw [hx14_9', hx24_9]
        refine vsupp_BNE_false hpc9 (by omega) rfl heq mem9 ?_
        intro s10 hpc10 hreg10 hv10 mem10
        have hgood10 : GoodAm (view s10) := by
          intro q hq
          rw [hv10, hv96]
          by_cases hq' : q < r'
          · exact hg6 q hq'
          · left; rw [hz6 q (by omega) hq]; rfl
        refine (next s10 (c6 + 1 + 1 + 1 + 1 - c) (by omega) hpc10
          (fun q h1 h2' h14 h17 h22 h23 => by rw [hreg10, hk9 q h1 h2' h14 h17 h22 h23]) hgood10 mem10).mono
          (by omega) (fun e he => by rwa [show c + (c6 + 1 + 1 + 1 + 1 - c) = c6 + 1 + 1 + 1 + 1 by omega] at he)
      · have hne : s9.getReg .x14 ≠ s9.getReg .x24 := by
          rw [hx14_9', hx24_9]; exact ofNat_ne_of_lt (by omega) (by omega) (by omega)
        refine vsupp_BNE_true (target := 1971) hpc9 (by omega) rfl hne (by decide) mem9 ?_
        intro s10 hpc10 hreg10 hv10 mem10
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        refine (ih (s := s10) (c := c6 + 1 + 1 + 1 + 1) (r := r') (f := F - 4 - 12 * (m + 1))
          (by omega) (by omega) (by omega)
          hpc10 (by rw [hreg10]; exact hx14_9')
          (by rw [hreg10, hreg9 .x22 (by decide), hreg8 .x22 (by decide), hreg7 .x22 (by decide)]; exact hx22_6)
          (by rw [hreg10]; exact hx23_9) (by rw [hreg10]; exact hx24_9)
          (by rw [hreg10, hk9 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx7)
          (fun q hq => by rw [hv10, hv96]; exact hg6 q hq) (fun q h1 h2' => by rw [hv10, hv96]; exact hz6 q h1 h2')
          mem10 ?_).mono (by omega) (fun e he => he)
        intro t u hu hpct hkt hgt memt
        refine (next t (c6 + 1 + 1 + 1 + 1 - c + u) (by omega) hpct
          (fun q h1 h2' h14 h17 h22 h23 => by
            rw [hkt q h1 h2' h14 h17 h22 h23, hreg10, hk9 q h1 h2' h14 h17 h22 h23]) hgt memt).mono
          (by omega) (fun e he => by rwa [show c + (c6 + 1 + 1 + 1 + 1 - c + u) = c6 + 1 + 1 + 1 + 1 + u by omega] at he)
    -- 1976: BNE x1, x17
    by_cases hfirst : s5.getReg .x1 = s5.getReg .x17
    · -- non-first record: push the slot address
      refine vsupp_BNE_false hpc5 (by omega) rfl hfirst mem5 ?_
      intro s6 hpc6 hreg6 hv6 mem6
      have h22 : (s6.getReg .x22).toNat = 34359870464 + 8 * r := by
        rw [hreg6, hk5 .x22 (by decide) (by decide)]; exact toNat_ofNat_lt (by omega) hx22
      refine vsupp_SD hpc6 (by omega) rfl (by rw [addr_lit _ 0 _ (by omega) h22 (by omega)]; omega)
        (by rw [addr_lit _ 0 _ (by omega) h22 (by omega)]; omega)
        (Or.inr (by rw [addr_lit _ 0 _ (by omega) h22 (by omega)]; omega)) mem6 ?_
      intro s7 hpc7 hreg7 hv7 mem7
      refine vsupp_ADDI hpc7 (by omega) rfl (by decide) mem7 ?_
      intro s8 hpc8 hx22_8 hreg8 hv8 mem8
      have hv8' : view s8 = put (view s6) (34359870464 + 8 * r) (s6.getReg .x23) := by
        rw [hv8, hv7, addr_lit _ 0 _ (by omega) h22 (by omega), Nat.add_zero]
      have hx23_6 : s6.getReg .x23 = BitVec.ofNat 64 (34359738896 + 560 * (128 - (n + 1))) := by
        rw [hreg6, hk5 .x23 (by decide) (by decide), hx23]
      refine tail s8 (r + 1) _ (c + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (by omega) hpc8
        (fun q h1 h2' h22' => by rw [hreg8 q h22', hreg7, hreg6, hk5 q h1 h2'])
        (by rw [hreg8 .x1 (by decide), hreg7, hreg6, hx1_5])
        (by rw [hx22_8, hreg7, reg_lit _ 8 _ (by omega) (by rw [hreg6, hk5 .x22 (by decide) (by decide), hx22]) (by omega)]
            try (exact congrArg (BitVec.ofNat 64) (by omega)))
        ?_ ?_ mem8 (by omega) (by omega) (by omega)
      · intro q hq
        rw [hv8']
        by_cases hqr : q = r
        · subst hqr
          rw [selfRead, hx23_6, word_toNat_of_lt _ (by omega)]
          exact Or.inr ⟨128 - (n + 1), j_lt, rfl⟩
        · rw [far _ _ (by omega), hv6, hA5 q (by omega)]
          exact hgood q (by omega)
      · intro q hq1 hq2
        rw [hv8', far _ _ (by omega), hv6, hA5 q hq2]
        exact hzero q (by omega) hq2
    · -- first record of its group
      refine vsupp_BNE_true (target := 1979) hpc5 (by omega) rfl hfirst (by decide) mem5 ?_
      intro s6 hpc6 hreg6 hv6 mem6
      refine tail s6 r _ (c + 1 + 1 + 1 + 1 + 1 + 1) (by omega) hpc6
        (fun q h1 h2' _ => by rw [hreg6, hk5 q h1 h2'])
        (by rw [hreg6, hx1_5]) (by rw [hreg6, hk5 .x22 (by decide) (by decide), hx22])
        (fun q hq => by rw [hv6, hA5 q (by omega)]; exact hgood q hq)
        (fun q hq1 hq2 => by rw [hv6, hA5 q hq2]; exact hzero q hq1 hq2) mem6 (by omega) (by omega) (by omega)

private theorem wcopy1_supp {init s : MachineState} {f pc c o off : Nat} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 1 < 2006)
    (hld : openExpected pc = .LD .x1 .x24 (BitVec.ofNat 12 off))
    (hsd : openExpected (pc + 1) = .SD .x2 .x1 (BitVec.ofNat 12 off))
    (hoff : off ≤ 24) (hoff8 : off % 8 = 0)
    (h24 : (s.getReg .x24).toNat % 8 = 0) (h24b : (s.getReg .x24).toNat + 32 ≤ 68719476736)
    (hD : DOk (s.getReg .x2).toNat)
    (hg : GoodAm (view s)) (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 2)) →
      (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) → GoodAm (view t) → IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 2) o))) :
    SuppPred (f + 2) s (fun e => P (e.charge c o)) := by
  have a24 : (s.getReg .x24 + signExtend12 (BitVec.ofNat 12 off)).toNat = (s.getReg .x24).toNat + off := by
    rw [add_ofNat_small_w _ off (by omega), word_toNat_of_lt _ (by omega)]
  refine vsupp_LD hpc (by omega) hld (by decide) (by rw [a24]; omega) (by rw [a24]; omega) mem ?_
  intro s1 hpc1 _ hreg1 hv1 mem1
  have hD1 : (s1.getReg .x2).toNat = (s.getReg .x2).toNat := by rw [hreg1 .x2 (by decide)]
  have hDlt : (s.getReg .x2).toNat + 32 ≤ 34359810048 := by
    rcases hD with h | ⟨j, hj, h⟩ <;> omega
  have a2 : (s1.getReg .x2 + signExtend12 (BitVec.ofNat 12 off)).toNat = (s.getReg .x2).toNat + off := by
    rw [add_ofNat_small_w _ off (by omega), hD1, word_toNat_of_lt _ (by omega)]
  have hal : ((s.getReg .x2).toNat + off) % 8 = 0 := by
    rcases hD with h | ⟨j, hj, h⟩ <;> omega
  refine vsupp_SD hpc1 (by omega) hsd (by rw [a2]; exact hal) (by rw [a2]; omega)
    (by rw [a2]; rcases hD with h | ⟨j, hj, h⟩ <;> omega) mem1 ?_
  intro s2 hpc2 hreg2 hv2 mem2
  refine next s2 (by rw [hpc2]; try (congr 2; omega)) (fun r hr => by rw [hreg2, hreg1 r hr]) ?_ mem2
  rw [hv2, a2, hv1]
  exact goodA_put hg _ (by omega)

private theorem wLoop_supp (n : Nat) {init s : MachineState} {f c o r : Nat} {P : Execution → Prop}
    (hn : 0 < n) (hn' : n ≤ 128) (hr : r ≤ 128 - n)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1988))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (34359869440 + 8 * (128 - n)))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 34359870464)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (34359870464 + 8 * r))
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (8589938688 + 32 * (128 - n)))
    (hgood : GoodAm (view s))
    (mem : IndicesUntouched init s)
    (next : ∀ (t : MachineState) (u : Nat), u ≤ 15 * n → t.pc = BitVec.ofNat 64 (4096 + 4 * 2003) →
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x6 → q ≠ .x22 → q ≠ .x24 → t.getReg q = s.getReg q) →
      IndicesUntouched init t →
      SuppPred (f + (15 * n - u)) t (fun e => P (e.charge (c + u) o))) :
    SuppPred (f + 15 * n) s (fun e => P (e.charge c o)) := by
  induction n generalizing s c r f with
  | zero => omega
  | succ n ih =>
    have h6 : (s.getReg .x6).toNat = 34359869440 + 8 * (128 - (n + 1)) := toNat_ofNat_lt (by omega) hx6
    rw [show f + 15 * (n + 1) = ((f + 15 * n + 13) + 1) + 1 by omega]
    refine vsupp_LD hpc (by omega) rfl (by decide) (by rw [addr_lit _ 0 _ (by omega) h6 (by omega)]; omega)
      (by rw [addr_lit _ 0 _ (by omega) h6 (by omega)]; omega) mem ?_
    intro s1 hpc1 _ hreg1 hv1 mem1
    have tail : ∀ (s2 : MachineState) (r' F c2 : Nat), r' ≤ 128 - n →
        s2.pc = BitVec.ofNat 64 (4096 + 4 * 2000) →
        (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x22 → s2.getReg q = s.getReg q) →
        s2.getReg .x22 = BitVec.ofNat 64 (34359870464 + 8 * r') →
        GoodAm (view s2) → IndicesUntouched init s2 → c ≤ c2 → c2 ≤ c + 12 →
        F + c2 = f + 15 * (n + 1) + c →
        SuppPred F s2 (fun e => P (e.charge c2 o)) := by
      intro s2 r' F c2 hr' hpc2 hk2 hx22_2 hg2 mem2 hc2a hc2 hF
      rw [show F = ((F - 3) + 1 + 1) + 1 by omega]
      refine vsupp_ADDI hpc2 (by omega) rfl (by decide) mem2 ?_
      intro s3 hpc3 hx6_3 hreg3 hv3 mem3
      refine vsupp_ADDI hpc3 (by omega) rfl (by decide) mem3 ?_
      intro s4 hpc4 hx24_4 hreg4 hv4 mem4
      have hx6_4 : s4.getReg .x6 = BitVec.ofNat 64 (34359869440 + 8 * (128 - n)) := by
        rw [hreg4 .x6 (by decide), hx6_3, hk2 .x6 (by decide) (by decide) (by decide),
          reg_lit _ 8 _ (by omega) hx6 (by omega)]
        try (exact congrArg (BitVec.ofNat 64) (by omega))
      have hx24_4' : s4.getReg .x24 = BitVec.ofNat 64 (8589938688 + 32 * (128 - n)) := by
        rw [hx24_4, hreg3 .x24 (by decide), hk2 .x24 (by decide) (by decide) (by decide),
          reg_lit _ 32 _ (by omega) hx24 (by omega)]
        try (exact congrArg (BitVec.ofNat 64) (by omega))
      have hk4 : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x6 → q ≠ .x22 → q ≠ .x24 → s4.getReg q = s.getReg q :=
        fun q h1 h2 h6' h22 h24 => by rw [hreg4 q h24, hreg3 q h6', hk2 q h1 h2 h22]
      have hx8_4 : s4.getReg .x8 = BitVec.ofNat 64 34359870464 := by
        rw [hk4 .x8 (by decide) (by decide) (by decide) (by decide) (by decide), hx8]
      have hv42 : view s4 = view s2 := by rw [hv4, hv3]
      by_cases hlast : n = 0
      · subst hlast
        have heq : s4.getReg .x6 = s4.getReg .x8 := by rw [hx6_4, hx8_4]
        refine vsupp_BNE_false hpc4 (by omega) rfl heq mem4 ?_
        intro s5 hpc5 hreg5 hv5 mem5
        refine (next s5 (c2 + 1 + 1 + 1 - c) (by omega) hpc5
          (fun q h1 h2 h6' h22 h24 => by rw [hreg5, hk4 q h1 h2 h6' h22 h24]) mem5).mono
          (by omega) (fun e he => by rwa [show c + (c2 + 1 + 1 + 1 - c) = c2 + 1 + 1 + 1 by omega] at he)
      · have hne : s4.getReg .x6 ≠ s4.getReg .x8 := by
          rw [hx6_4, hx8_4]; exact ofNat_ne_of_lt (by omega) (by omega) (by omega)
        refine vsupp_BNE_true (target := 1988) hpc4 (by omega) rfl hne (by decide) mem4 ?_
        intro s5 hpc5 hreg5 hv5 mem5
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        refine (ih (s := s5) (c := c2 + 1 + 1 + 1) (r := r') (f := F - 3 - 15 * (m + 1))
          (by omega) (by omega) (by omega) hpc5 (by rw [hreg5]; exact hx6_4) (by rw [hreg5]; exact hx8_4)
          (by rw [hreg5, hreg4 .x22 (by decide), hreg3 .x22 (by decide)]; exact hx22_2)
          (by rw [hreg5]; exact hx24_4') (by rw [hv5, hv42]; exact hg2) mem5 ?_).mono (by omega) (fun e he => he)
        intro t u hu hpct hkt memt
        refine (next t (c2 + 1 + 1 + 1 - c + u) (by omega) hpct
          (fun q h1 h2 h6' h22 h24 => by rw [hkt q h1 h2 h6' h22 h24, hreg5, hk4 q h1 h2 h6' h22 h24]) memt).mono
          (by omega) (fun e he => by rwa [show c + (c2 + 1 + 1 + 1 - c + u) = c2 + 1 + 1 + 1 + u by omega] at he)
    by_cases hcov : s1.getReg .x1 = s1.getReg .x0
    · -- uncovered group: copy the layer node into the next listed slot
      refine vsupp_BNE_false hpc1 (by omega) rfl hcov mem1 ?_
      intro s2 hpc2 hreg2 hv2 mem2
      have h22 : (s2.getReg .x22).toNat = 34359870464 + 8 * r := by
        rw [hreg2, hreg1 .x22 (by decide)]; exact toNat_ofNat_lt (by omega) hx22
      refine vsupp_LD hpc2 (by omega) rfl (by decide) (by rw [addr_lit _ 0 _ (by omega) h22 (by omega)]; omega)
        (by rw [addr_lit _ 0 _ (by omega) h22 (by omega)]; omega) mem2 ?_
      intro s3 hpc3 hx2_3 hreg3 hv3 mem3
      have hD : DOk (s3.getReg .x2).toNat := by
        rw [hx2_3, addr_lit _ 0 _ (by omega) h22 (by omega), Nat.add_zero, hv2, hv1]
        exact hgood r (by omega)
      refine vsupp_ADDI hpc3 (by omega) rfl (by decide) mem3 ?_
      intro s4 hpc4 hx22_4 hreg4 hv4 mem4
      have hx22_4' : s4.getReg .x22 = BitVec.ofNat 64 (34359870464 + 8 * (r + 1)) := by
        rw [hx22_4, hreg3 .x22 (by decide), hreg2, hreg1 .x22 (by decide), reg_lit _ 8 _ (by omega) hx22 (by omega)]
        try (exact congrArg (BitVec.ofNat 64) (by omega))
      have hD4 : DOk (s4.getReg .x2).toNat := by
        rw [hreg4 .x2 (by decide)]; exact hD
      have h24 : (s4.getReg .x24).toNat = 8589938688 + 32 * (128 - (n + 1)) := by
        rw [hreg4 .x24 (by decide), hreg3 .x24 (by decide), hreg2, hreg1 .x24 (by decide)]
        exact toNat_ofNat_lt (by omega) hx24
      have hg4 : GoodAm (view s4) := by rw [hv4, hv3, hv2, hv1]; exact hgood
      have hk4 : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x22 → s4.getReg q = s.getReg q := fun q h1 h2 h22' => by
        rw [hreg4 q h22', hreg3 q h2, hreg2, hreg1 q h1]
      refine wcopy1_supp (off := 0) hpc4 (by omega) rfl rfl (by omega) (by omega) (by rw [h24]; omega)
        (by rw [h24]; omega) hD4 hg4 mem4 ?_
      intro s5 hpc5 hk5 hg5 mem5
      have e5 : ∀ q, q ≠ .x1 → s5.getReg q = s4.getReg q := hk5
      refine wcopy1_supp (off := 8) hpc5 (by omega) rfl rfl (by omega) (by omega)
        (by rw [e5 .x24 (by decide), h24]; omega) (by rw [e5 .x24 (by decide), h24]; omega)
        (by rw [e5 .x2 (by decide)]; exact hD4) hg5 mem5 ?_
      intro s6 hpc6 hk6 hg6 mem6
      have e6 : ∀ q, q ≠ .x1 → s6.getReg q = s4.getReg q := fun q hq => by rw [hk6 q hq, e5 q hq]
      refine wcopy1_supp (off := 16) hpc6 (by omega) rfl rfl (by omega) (by omega)
        (by rw [e6 .x24 (by decide), h24]; omega) (by rw [e6 .x24 (by decide), h24]; omega)
        (by rw [e6 .x2 (by decide)]; exact hD4) hg6 mem6 ?_
      intro s7 hpc7 hk7 hg7 mem7
      have e7 : ∀ q, q ≠ .x1 → s7.getReg q = s4.getReg q := fun q hq => by rw [hk7 q hq, e6 q hq]
      refine wcopy1_supp (off := 24) hpc7 (by omega) rfl rfl (by omega) (by omega)
        (by rw [e7 .x24 (by decide), h24]; omega) (by rw [e7 .x24 (by decide), h24]; omega)
        (by rw [e7 .x2 (by decide)]; exact hD4) hg7 mem7 ?_
      intro s8 hpc8 hk8 hg8 mem8
      have e8 : ∀ q, q ≠ .x1 → s8.getReg q = s4.getReg q := fun q hq => by rw [hk8 q hq, e7 q hq]
      exact tail s8 (r + 1) _ _ (by omega) (by rw [hpc8]) (fun q h1 h2 h22' => by rw [e8 q h1, hk4 q h1 h2 h22'])
        (by rw [e8 .x22 (by decide)]; exact hx22_4') hg8 mem8 (by omega) (by omega) (by omega)
    · -- covered group: skip
      refine vsupp_BNE_true (target := 2000) hpc1 (by omega) rfl hcov (by decide) mem1 ?_
      intro s2 hpc2 hreg2 hv2 mem2
      exact tail s2 r _ _ (by omega) hpc2 (fun q h1 _ _ => by rw [hreg2, hreg1 q h1])
        (by rw [hreg2, hreg1 .x22 (by decide)]; exact hx22) (by rw [hv2, hv1]; exact hgood) mem2
        (by omega) (by omega) (by omega)

/-- Proof length for `k` positions: the c2 records for `k = 128`; otherwise records, the height-17
layer, and (for `k = 1`) the height-18 layer. -/
def wireLen (k : Nat) : Nat := if k = 128 then 71680 else 560 * k + 4096 + (if k = 1 then 2048 else 0)
/-- Lane C exit-path cycles from pc 398. -/
def exitCycOld (k : Nat) : Nat := 1039 + (if k = 1 then 516 else 0)
/-- Exit-path cycles from pc 397. -/
def exitCyc (k : Nat) : Nat := if k = 128 then 3993 else 1046 + (if k = 1 then 516 else 0)

private def LoopGoal (totalDone maxC maxO : Nat) (e : Execution) : Prop :=
  e.exit = .success ∧ e.cycles ≤ maxC ∧ e.oracleCalls = maxO ∧
  e.state.getReg .x11 = BitVec.ofNat 64 (wireLen totalDone)

private theorem exitFinal_supp {init s : MachineState} {f c o L : Nat} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1949))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + L))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 34359738368) (hL : L + 34359738368 < 2 ^ 64)
    (hP : ∀ e : Execution, e.exit = .success → e.cycles ≤ c + 4 → e.oracleCalls = o →
      e.state.getReg .x11 = BitVec.ofNat 64 L → P e)
    (mem : IndicesUntouched init s) :
    SuppPred (f + 4) s (fun e => P (e.charge c o)) := by
  refine supp_SUB hpc (by omega) rfl (by decide) mem ?_
  intro s1 hpc1 hx11_1 hreg1 mem1
  have hx11_1' : s1.getReg .x11 = BitVec.ofNat 64 L := by
    rw [hx11_1, hx15, hx25]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega),
      word_toNat_of_lt _ (by omega)]
    omega
  refine supp_ADDI hpc1 (by omega) rfl (by decide) mem1 ?_
  intro s2 hpc2 hx5_2 hreg2 mem2
  refine supp_ADDI hpc2 (by omega) rfl (by decide) mem2 ?_
  intro s3 hpc3 hx10_3 hreg3 mem3
  have hx5_3 : s3.getReg .x5 = 1 := by
    rw [hreg3 .x5 (by decide), hx5_2, getReg_x0]; decide
  have hx10_3' : s3.getReg .x10 = 0 := by
    rw [hx10_3, getReg_x0]; decide
  have hx11_3 : s3.getReg .x11 = BitVec.ofNat 64 L :=
    (hreg3 .x11 (by decide)).trans ((hreg2 .x11 (by decide)).trans hx11_1')
  refine supp_halt_at hpc3 (by omega) rfl hx5_3 hx10_3' ?_
  exact hP _ rfl (by simp [Execution.charge] <;> omega) (by simp [Execution.charge]) hx11_3

private theorem exitOld_supp (k extra c o : Nat) {init s : MachineState}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 398))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 (560 * k)) (hk128 : k ≠ 128)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * k))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 34359738368)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 8589934592)
    (hk : k ≤ 16777216) (mem : IndicesUntouched init s) :
    SuppPred (1555 + extra) s (fun e => LoopGoal k (c + exitCycOld k) o (e.charge c o)) := by
  rw [show 1555 + extra = (((((((extra + 520) + 1) + 1) + 2) + 2 * 256) + 4) + 2 * 256) + 3 by omega]
  have hpc1 := hpc
  have mem1 := mem
  have hx3_1' := hx3
  have hreg1 : ∀ r, r ≠ Reg.x3 → s.getReg r = s.getReg r := fun _ _ => rfl
  -- 398..400: x27 := x9 + 4096
  refine supp_ADDI hpc1 (by omega) rfl (by decide) mem1 ?_
  intro s2 hpc2 hx27_2 hreg2 mem2
  refine supp_ADDI hpc2 (by omega) rfl (by decide) mem2 ?_
  intro s3 hpc3 hx27_3 hreg3 mem3
  refine supp_ADDI hpc3 (by omega) rfl (by decide) mem3 ?_
  intro s4 hpc4 hx27_4 hreg4 mem4
  have hx27_4' : s4.getReg .x27 = BitVec.ofNat 64 8589938688 := by
    rw [hx27_4, hx27_3, hx27_2, hreg1 .x9 (by decide), hx9]; decide
  have hx15_4 : s4.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * k) :=
    (hreg4 .x15 (by decide)).trans ((hreg3 .x15 (by decide)).trans ((hreg2 .x15 (by decide)).trans
      ((hreg1 .x15 (by decide)).trans hx15)))
  have hkeep4 : ∀ r, r ≠ .x3 → r ≠ .x27 → s4.getReg r = s.getReg r := fun r h3 h27 =>
    (hreg4 r h27).trans ((hreg3 r h27).trans ((hreg2 r h27).trans (hreg1 r h3)))
  have hx3_4 : s4.getReg .x3 = BitVec.ofNat 64 (560 * k) :=
    (hreg4 .x3 (by decide)).trans ((hreg3 .x3 (by decide)).trans ((hreg2 .x3 (by decide)).trans hx3_1'))
  -- 401..912: height-17 layer, first half
  refine layerCopy_supp 401 8589938688 256 0 (R := 34359738368 + 560 * k)
    (fun j hj => openExpected_layerA hj) (by omega) (by omega)
    (hpc4.trans (by congr 2)) hx27_4' (by omega) (by omega) hx15_4 (by omega) (by omega) (by omega) mem4 ?_
  intro s5 hpc5 hreg5 mem5
  -- 913..916
  refine supp_ADDI (hpc5.trans (by congr 2)) (by omega) rfl (by decide) mem5 ?_
  intro s6 hpc6 hx27_6 hreg6 mem6
  refine supp_ADDI hpc6 (by omega) rfl (by decide) mem6 ?_
  intro s7 hpc7 hx27_7 hreg7 mem7
  refine supp_ADDI hpc7 (by omega) rfl (by decide) mem7 ?_
  intro s8 hpc8 hx15_8 hreg8 mem8
  refine supp_ADDI hpc8 (by omega) rfl (by decide) mem8 ?_
  intro s9 hpc9 hx15_9 hreg9 mem9
  have hx27_9 : s9.getReg .x27 = BitVec.ofNat 64 8589940736 := by
    rw [hreg9 .x27 (by decide), hreg8 .x27 (by decide), hx27_7, hx27_6, hreg5 .x27 (by decide), hx27_4']
    decide
  have hx15_9' : s9.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * k + 2048) := by
    rw [hx15_9, hx15_8, hreg7 .x15 (by decide), hreg6 .x15 (by decide), hreg5 .x15 (by decide), hx15_4,
      add_ofNat_lit_w _ 2047 (by decide), word_toNat_of_lt _ (by omega),
      add_ofNat_lit_w _ 1 (by decide), word_toNat_of_lt _ (by omega)]
  have hkeep9 : ∀ r, r ≠ .x1 → r ≠ .x15 → r ≠ .x27 → s9.getReg r = s4.getReg r := fun r h1 h15 h27 =>
    (hreg9 r h15).trans ((hreg8 r h15).trans ((hreg7 r h27).trans ((hreg6 r h27).trans (hreg5 r h1))))
  -- 917..1428: second half
  refine layerCopy_supp 917 8589940736 256 0 (R := 34359738368 + 560 * k + 2048)
    (fun j hj => openExpected_layerB hj) (by omega) (by omega)
    (hpc9.trans (by congr 2)) hx27_9 (by omega) (by omega) hx15_9' (by omega) (by omega) (by omega) mem9 ?_
  intro s10 hpc10 hreg10 mem10
  -- 1429..1431
  refine supp_ADDI (hpc10.trans (by congr 2)) (by omega) rfl (by decide) mem10 ?_
  intro s11 hpc11 hx15_11 hreg11 mem11
  refine supp_ADDI hpc11 (by omega) rfl (by decide) mem11 ?_
  intro s12 hpc12 hx15_12 hreg12 mem12
  refine supp_ADDI hpc12 (by omega) rfl (by decide) mem12 ?_
  intro s13 hpc13 hx2_13 hreg13 mem13
  have hx15_13 : s13.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * k + 4096) := by
    rw [hreg13 .x15 (by decide), hx15_12, hx15_11, hreg10 .x15 (by decide), hx15_9',
      add_ofNat_lit_w _ 2047 (by decide), word_toNat_of_lt _ (by omega),
      add_ofNat_lit_w _ 1 (by decide), word_toNat_of_lt _ (by omega)]
  have hx2_13' : s13.getReg .x2 = BitVec.ofNat 64 560 := by
    rw [hx2_13, getReg_x0]; decide
  have hkeep13 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x15 → r ≠ .x27 → r ≠ .x3 → s13.getReg r = s.getReg r :=
    fun r h1 h2 h15 h27 h3 =>
      (hreg13 r h2).trans ((hreg12 r h15).trans ((hreg11 r h15).trans ((hreg10 r h1).trans
        ((hkeep9 r h1 h15 h27).trans (hkeep4 r h3 h27)))))
  have hx3_13 : s13.getReg .x3 = BitVec.ofNat 64 (560 * k) := by
    rw [hreg13 .x3 (by decide), hreg12 .x3 (by decide), hreg11 .x3 (by decide), hreg10 .x3 (by decide),
      hkeep9 .x3 (by decide) (by decide) (by decide), hx3_4]
  have hx25_13 : s13.getReg .x25 = BitVec.ofNat 64 34359738368 :=
    (hkeep13 .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx25
  have hx9_13 : s13.getReg .x9 = BitVec.ofNat 64 8589934592 :=
    (hkeep13 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx9
  -- 1432: BNE x3, x2
  by_cases hk1 : k = 1
  · subst hk1
    have heq : s13.getReg .x3 = s13.getReg .x2 := by rw [hx3_13, hx2_13']
    refine supp_BNE_false hpc13 (by omega) rfl heq mem13 ?_
    intro s14 hpc14 hreg14 mem14
    rw [show extra + 520 = (((extra + 6) + 2 * 256) + 1) + 1 by omega]
    refine supp_ADDI hpc14 (by omega) rfl (by decide) mem14 ?_
    intro s15 hpc15 hx27_15 hreg15 mem15
    refine supp_ADDI hpc15 (by omega) rfl (by decide) mem15 ?_
    intro s16 hpc16 hx27_16 hreg16 mem16
    have hx27_16' : s16.getReg .x27 = BitVec.ofNat 64 8589936640 := by
      rw [hx27_16, hx27_15, hreg14 .x9, hx9_13]; decide
    have hx15_16 : s16.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * 1 + 4096) := by
      rw [hreg16 .x15 (by decide), hreg15 .x15 (by decide), hreg14 .x15, hx15_13]
    refine layerCopy_supp 1435 8589936640 256 0 (R := 34359738368 + 560 * 1 + 4096)
      (fun j hj => openExpected_layerC hj) (by omega) (by omega)
      (hpc16.trans (by congr 2)) hx27_16' (by omega) (by omega) hx15_16 (by omega) (by omega) (by omega) mem16 ?_
    intro s17 hpc17 hreg17 mem17
    refine supp_ADDI (hpc17.trans (by congr 2)) (by omega) rfl (by decide) mem17 ?_
    intro s18 hpc18 hx15_18 hreg18 mem18
    refine supp_ADDI hpc18 (by omega) rfl (by decide) mem18 ?_
    intro s19 hpc19 hx15_19 hreg19 mem19
    have hx15_19' : s19.getReg .x15 = BitVec.ofNat 64 (34359738368 + 6704) := by
      rw [hx15_19, hx15_18, hreg17 .x15 (by decide), hx15_16]; decide
    have hx25_19 : s19.getReg .x25 = BitVec.ofNat 64 34359738368 := by
      rw [hreg19 .x25 (by decide), hreg18 .x25 (by decide), hreg17 .x25 (by decide), hreg16 .x25 (by decide),
        hreg15 .x25 (by decide), hreg14 .x25, hx25_13]
    refine exitFinal_supp hpc19 hx15_19' hx25_19 (by omega) ?_ mem19
    intro e h1 h2 h3 h4
    have hec : exitCycOld 1 = 1555 := rfl
    exact ⟨h1, by omega, h3, by rw [h4]; unfold wireLen; decide⟩
  · have hne : s13.getReg .x3 ≠ s13.getReg .x2 := by
      rw [hx3_13, hx2_13']
      intro h
      have h' := congrArg BitVec.toNat h
      rw [word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega)] at h'
      omega
    refine supp_BNE_true (target := 1949) hpc13 (by omega) rfl hne (by decide) mem13 ?_
    intro s14 hpc14 hreg14 mem14
    have hx15_14 : s14.getReg .x15 = BitVec.ofNat 64 (34359738368 + (560 * k + 4096)) := by
      rw [hreg14 .x15, hx15_13, Nat.add_assoc]
    refine exitFinal_supp hpc14 hx15_14 ((hreg14 .x25).trans hx25_13) (by omega) ?_ mem14
    intro e h1 h2 h3 h4
    have hec : exitCycOld k = 1039 := by unfold exitCycOld; simp [hk1]
    have hwl : wireLen k = 560 * k + 4096 := by unfold wireLen; simp [hk1, hk128]
    exact ⟨h1, by omega, h3, by rw [h4, hwl]⟩


private theorem exit_supp (k extra c o : Nat) {init s : MachineState}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 397))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * k))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 34359738368)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 8589934592)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (17179869184 + 8 * k))
    (hk : k ≤ 16777216)
    (hidx : ∀ j, j < k → (rd (view init) (17179869184 + 8 * j) 64).toNat < 16777216)
    (mem : IndicesUntouched init s) :
    SuppPred (4000 + extra) s (fun e => LoopGoal k (c + exitCyc k) o (e.charge c o)) := by
  rw [show 4000 + extra = ((((extra + 3995) + 1) + 1) + 1) + 1 + 1 by omega]
  -- 397: JAL x0 -> 1953
  refine vsupp_JAL0 (target := 1953) hpc (by omega) rfl (by decide) mem ?_
  intro s1 hpc1 hreg1 hv1 mem1
  -- 1953: SUB x3, x15, x25
  refine vsupp_SUB hpc1 (by omega) rfl (by decide) mem1 ?_
  intro s2 hpc2 hx3_2 hreg2 hv2 mem2
  have hx3_2' : s2.getReg .x3 = BitVec.ofNat 64 (560 * k) := by
    rw [hx3_2, hreg1, hreg1, hx15, hx25]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega),
      word_toNat_of_lt _ (by omega)]
    omega
  -- 1954: ADDI x4, x0, 35 ; 1955: SLLI x4, x4, 11
  refine vsupp_ADDI hpc2 (by omega) rfl (by decide) mem2 ?_
  intro s3 hpc3 hx4_3 hreg3 hv3 mem3
  refine vsupp_SLLI hpc3 (by omega) rfl (by decide) mem3 ?_
  intro s4 hpc4 hx4_4 hreg4 hv4 mem4
  have hx4_4' : s4.getReg .x4 = BitVec.ofNat 64 71680 := by
    rw [hx4_4, hx4_3, getReg_x0]; decide
  have hx3_4 : s4.getReg .x3 = BitVec.ofNat 64 (560 * k) := by
    rw [hreg4 .x3 (by decide), hreg3 .x3 (by decide), hx3_2']
  have hk4 : ∀ r, r ≠ .x3 → r ≠ .x4 → s4.getReg r = s.getReg r := fun r h3 h4 => by
    rw [hreg4 r h4, hreg3 r h4, hreg2 r h3, hreg1]
  -- 1956: BNE x3, x4 -> 2004
  by_cases h128 : k = 128
  · subst h128
    have heq : s4.getReg .x3 = s4.getReg .x4 := by rw [hx3_4, hx4_4']
    refine vsupp_BNE_false hpc4 (by omega) rfl heq mem4 ?_
    intro s5 hpc5 hreg5 hv5 mem5
    -- 1957: LUI x7, 32 ; 1958: ADD x7, x7, x25 ; 1959: ADDI x6, x7, 0 ; 1960: ADDI x8, x7, 1024
    refine vsupp_LUI hpc5 (by omega) rfl (by decide) (by decide : _ = BitVec.ofNat 64 131072) mem5 ?_
    intro s6 hpc6 hx7_6 hreg6 hv6 mem6
    refine vsupp_ADD hpc6 (by omega) rfl (by decide) mem6 ?_
    intro s7 hpc7 hx7_7 hreg7 hv7 mem7
    have hx7_7' : s7.getReg .x7 = BitVec.ofNat 64 34359869440 := by
      rw [hx7_7, hx7_6, hreg6 .x25 (by decide), hreg5, hk4 .x25 (by decide) (by decide), hx25]; decide
    refine vsupp_ADDI hpc7 (by omega) rfl (by decide) mem7 ?_
    intro s8 hpc8 hx6_8 hreg8 hv8 mem8
    refine vsupp_ADDI hpc8 (by omega) rfl (by decide) mem8 ?_
    intro s9 hpc9 hx8_9 hreg9 hv9 mem9
    have hx6_9 : s9.getReg .x6 = BitVec.ofNat 64 (34359869440 + 8 * (128 - 128)) := by
      rw [hreg9 .x6 (by decide), hx6_8, hx7_7']; decide
    have hx8_9 : s9.getReg .x8 = BitVec.ofNat 64 34359870464 := by
      rw [hx8_9, hreg8 .x7 (by decide), hx7_7']; decide
    have hk9 : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x7 → r ≠ .x8 → s9.getReg r = s.getReg r :=
      fun r h3 h4 h6 h7 h8 => by rw [hreg9 r h8, hreg8 r h6, hreg7 r h7, hreg6 r h7, hreg5, hk4 r h3 h4]
    have hx7_9 : s9.getReg .x7 = BitVec.ofNat 64 34359869440 := by
      rw [hreg9 .x7 (by decide), hreg8 .x7 (by decide), hx7_7']
    -- Z: 1961..1964
    refine SuppPred.mono (f := (extra + 3479) + 4 * 128) (by omega) (fun e he => he)
      (zLoop_supp 128 (c := c + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (by omega) (by omega) hpc9 hx6_9 hx8_9
        (fun q hq => absurd hq (by omega)) mem9 ?_)
    intro sZ hpcZ hkZ hzZ memZ
    have hregZ : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x7 → r ≠ .x8 → sZ.getReg r = s.getReg r :=
      fun r h3 h4 h6 h7 h8 => by rw [hkZ r h6, hk9 r h3 h4 h6 h7 h8]
    have hx7_Z : sZ.getReg .x7 = BitVec.ofNat 64 34359869440 := by rw [hkZ .x7 (by decide), hx7_9]
    have hx8_Z : sZ.getReg .x8 = BitVec.ofNat 64 34359870464 := by rw [hkZ .x8 (by decide), hx8_9]
    -- 1965..1970
    refine vsupp_ADDI hpcZ (by omega) rfl (by decide) memZ ?_
    intro t1 hpct1 hx14_1 hregt1 hvt1 memt1
    have hx14_1' : t1.getReg .x14 = BitVec.ofNat 64 17179869184 := by
      rw [hx14_1, hregZ .x18 (by decide) (by decide) (by decide) (by decide) (by decide), hx18]
      exact reg_m1024 _ (by omega)
    refine vsupp_ADDI hpct1 (by omega) rfl (by decide) memt1 ?_
    intro t2 hpct2 _ hregt2 hvt2 memt2
    refine vsupp_ADDI hpct2 (by omega) rfl (by decide) memt2 ?_
    intro t3 hpct3 hx22_3 hregt3 hvt3 memt3
    refine vsupp_ADDI hpct3 (by omega) rfl (by decide) memt3 ?_
    intro t4 hpct4 hx23_4 hregt4 hvt4 memt4
    refine vsupp_ADDI hpct4 (by omega) rfl (by decide) memt4 ?_
    intro t5 hpct5 hx24_5 hregt5 hvt5 memt5
    refine vsupp_ADDI hpct5 (by omega) rfl (by decide) memt5 ?_
    intro t6 hpct6 _ hregt6 hvt6 memt6
    have hk_t6 : ∀ r, r ≠ .x14 → r ≠ .x17 → r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x31 →
        t6.getReg r = sZ.getReg r := fun r h14 h17 h22 h23 h24 h31 => by
      rw [hregt6 r h31, hregt5 r h24, hregt4 r h23, hregt3 r h22, hregt2 r h17, hregt1 r h14]
    have hvt6 : view t6 = view sZ := by rw [hvt6, hvt5, hvt4, hvt3, hvt2, hvt1]
    have hx14_6 : t6.getReg .x14 = BitVec.ofNat 64 (17179869184 + 8 * (128 - 128)) := by
      rw [hregt6 .x14 (by decide), hregt5 .x14 (by decide), hregt4 .x14 (by decide),
        hregt3 .x14 (by decide), hregt2 .x14 (by decide), hx14_1']
    have hx22_6 : t6.getReg .x22 = BitVec.ofNat 64 (34359870464 + 8 * 0) := by
      rw [hregt6 .x22 (by decide), hregt5 .x22 (by decide), hregt4 .x22 (by decide), hx22_3,
        hregt2 .x7 (by decide), hregt1 .x7 (by decide), hx7_Z]; decide
    have hx23_6 : t6.getReg .x23 = BitVec.ofNat 64 (34359738896 + 560 * (128 - 128)) := by
      rw [hregt6 .x23 (by decide), hregt5 .x23 (by decide), hx23_4, hregt3 .x25 (by decide),
        hregt2 .x25 (by decide), hregt1 .x25 (by decide),
        hregZ .x25 (by decide) (by decide) (by decide) (by decide) (by decide), hx25]; decide
    have hx24_6 : t6.getReg .x24 = BitVec.ofNat 64 17179870208 := by
      rw [hregt6 .x24 (by decide), hx24_5, hregt4 .x14 (by decide), hregt3 .x14 (by decide),
        hregt2 .x14 (by decide), hx14_1']; decide
    have hx7_6 : t6.getReg .x7 = BitVec.ofNat 64 34359869440 := by
      rw [hk_t6 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx7_Z]
    -- KN: 1971..1982
    refine SuppPred.mono (f := (extra + 1937) + 12 * 128) (by omega) (fun e he => he)
      (knLoop_supp 128 (r := 0) (by omega) (by omega) (by omega) hpct6 hx14_6 hx22_6 hx23_6 hx24_6 hx7_6
        (fun j hj => hidx j hj) (fun q hq => absurd hq (by omega))
        (fun q _ hq => by rw [hvt6]; exact hzZ q hq) memt6 ?_)
    intro u1 uK huK hpcu1 hku1 hgu1 memu1
    have hkK : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x14 → r ≠ .x17 → r ≠ .x22 → r ≠ .x23 → r ≠ .x24 →
        r ≠ .x31 → u1.getReg r = sZ.getReg r := fun r h1 h2 h14 h17 h22 h23 h24 h31 => by
      rw [hku1 r h1 h2 h14 h17 h22 h23, hk_t6 r h14 h17 h22 h23 h24 h31]
    -- 1983..1987
    rw [show extra + 1937 + (12 * 128 - uK) = ((((extra + 1932 + (12 * 128 - uK)) + 1) + 1) + 1 + 1) + 1 by omega]
    refine vsupp_ADDI hpcu1 (by omega) rfl (by decide) memu1 ?_
    intro w1 hpcw1 hx6_w1 hregw1 hvw1 memw1
    refine vsupp_ADDI hpcw1 (by omega) rfl (by decide) memw1 ?_
    intro w2 hpcw2 hx22_w2 hregw2 hvw2 memw2
    refine vsupp_ADDI hpcw2 (by omega) rfl (by decide) memw2 ?_
    intro w3 hpcw3 hx24_w3 hregw3 hvw3 memw3
    refine vsupp_ADDI hpcw3 (by omega) rfl (by decide) memw3 ?_
    intro w4 hpcw4 hx24_w4 hregw4 hvw4 memw4
    refine vsupp_ADDI hpcw4 (by omega) rfl (by decide) memw4 ?_
    intro w5 hpcw5 hx24_w5 hregw5 hvw5 memw5
    have hx7_u1 : u1.getReg .x7 = BitVec.ofNat 64 34359869440 := by
      rw [hkK .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hx7_Z]
    have hx9_u1 : u1.getReg .x9 = BitVec.ofNat 64 8589934592 := by
      rw [hkK .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hregZ .x9 (by decide) (by decide) (by decide) (by decide) (by decide), hx9]
    have hx8_u1 : u1.getReg .x8 = BitVec.ofNat 64 34359870464 := by
      rw [hkK .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hx8_Z]
    have hx6_w5 : w5.getReg .x6 = BitVec.ofNat 64 (34359869440 + 8 * (128 - 128)) := by
      rw [hregw5 .x6 (by decide), hregw4 .x6 (by decide), hregw3 .x6 (by decide),
        hregw2 .x6 (by decide), hx6_w1, hx7_u1]; decide
    have hx8_w5 : w5.getReg .x8 = BitVec.ofNat 64 34359870464 := by
      rw [hregw5 .x8 (by decide), hregw4 .x8 (by decide), hregw3 .x8 (by decide),
        hregw2 .x8 (by decide), hregw1 .x8 (by decide), hx8_u1]
    have hx22_w5 : w5.getReg .x22 = BitVec.ofNat 64 (34359870464 + 8 * 0) := by
      rw [hregw5 .x22 (by decide), hregw4 .x22 (by decide), hregw3 .x22 (by decide), hx22_w2,
        hregw1 .x7 (by decide), hx7_u1]; decide
    have hx24_w5' : w5.getReg .x24 = BitVec.ofNat 64 (8589938688 + 32 * (128 - 128)) := by
      rw [hx24_w5, hx24_w4, hx24_w3, hregw2 .x9 (by decide), hregw1 .x9 (by decide), hx9_u1]; decide
    have hvw5 : view w5 = view u1 := by rw [hvw5, hvw4, hvw3, hvw2, hvw1]
    have hkw5 : ∀ r, r ≠ .x6 → r ≠ .x22 → r ≠ .x24 → w5.getReg r = u1.getReg r := fun r h6 h22 h24 => by
      rw [hregw5 r h24, hregw4 r h24, hregw3 r h24, hregw2 r h22, hregw1 r h6]
    -- W: 1988..2002
    refine SuppPred.mono (f := (extra + 12 + (12 * 128 - uK)) + 15 * 128) (by omega) (fun e he => he)
      (wLoop_supp 128 (r := 0) (by omega) (by omega) (by omega) hpcw5 hx6_w5 hx8_w5 hx22_w5 hx24_w5'
        (by rw [hvw5]; exact hgu1) memw5 ?_)
    intro v1 uW huW hpcv1 hkv1 memv1
    have hx15_v1 : v1.getReg .x15 = BitVec.ofNat 64 (34359738368 + 71680) := by
      rw [hkv1 .x15 (by decide) (by decide) (by decide) (by decide) (by decide),
        hkw5 .x15 (by decide) (by decide) (by decide),
        hkK .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hregZ .x15 (by decide) (by decide) (by decide) (by decide) (by decide), hx15]
    have hx25_v1 : v1.getReg .x25 = BitVec.ofNat 64 34359738368 := by
      rw [hkv1 .x25 (by decide) (by decide) (by decide) (by decide) (by decide),
        hkw5 .x25 (by decide) (by decide) (by decide),
        hkK .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hregZ .x25 (by decide) (by decide) (by decide) (by decide) (by decide), hx25]
    -- 2003: JAL x0 -> 1949, then the shared final block
    rw [show extra + 12 + (12 * 128 - uK) + (15 * 128 - uW) =
      ((extra + 7 + (12 * 128 - uK) + (15 * 128 - uW)) + 4) + 1 by omega]
    refine vsupp_JAL0 (target := 1949) hpcv1 (by omega) rfl (by decide) memv1 ?_
    intro v2 hpcv2 hregv2 _ memv2
    refine exitFinal_supp hpcv2 (by rw [hregv2]; exact hx15_v1) (by rw [hregv2]; exact hx25_v1)
      (by omega) ?_ memv2
    intro e h1 h2 h3 h4
    refine ⟨h1, ?_, h3, ?_⟩
    · have hec : exitCyc 128 = 3993 := rfl
      rw [hec]; omega
    · rw [h4]; rfl
  · -- k ≠ 128: back to the lane C exit at 398
    have hne : s4.getReg .x3 ≠ s4.getReg .x4 := by
      rw [hx3_4, hx4_4']; exact ofNat_ne_of_lt (by omega) (by omega) (by omega)
    refine vsupp_BNE_true (target := 2004) hpc4 (by omega) rfl hne (by decide) mem4 ?_
    intro s5 hpc5 hreg5 hv5 mem5
    refine vsupp_SUB hpc5 (by omega) rfl (by decide) mem5 ?_
    intro s6 hpc6 hx3_6 hreg6 hv6 mem6
    have hx3_6' : s6.getReg .x3 = BitVec.ofNat 64 (560 * k) := by
      rw [hx3_6, hreg5, hk4 .x15 (by decide) (by decide), hreg5, hk4 .x25 (by decide) (by decide), hx15, hx25]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega),
        word_toNat_of_lt _ (by omega)]
      omega
    refine vsupp_JAL0 (target := 398) hpc6 (by omega) rfl (by decide) mem6 ?_
    intro s7 hpc7 hreg7 hv7 mem7
    have hk7 : ∀ r, r ≠ .x3 → r ≠ .x4 → s7.getReg r = s.getReg r := fun r h3 h4 => by
      rw [hreg7, hreg6 r h3, hreg5, hk4 r h3 h4]
    have hce : c + exitCyc k = c + 1 + 1 + 1 + 1 + 1 + 1 + 1 + exitCycOld k := by
      unfold exitCyc exitCycOld; simp only [h128, if_false]; omega
    rw [hce]
    exact SuppPred.mono (f := 1555 + (extra + 2438)) (by omega) (fun e he => he)
      (exitOld_supp k (extra + 2438) (c + 1 + 1 + 1 + 1 + 1 + 1 + 1) o hpc7 (by rw [hreg7]; exact hx3_6') h128
        (by rw [hk7 .x15 (by decide) (by decide)]; exact hx15) (by rw [hk7 .x25 (by decide) (by decide)]; exact hx25)
        (by rw [hk7 .x9 (by decide) (by decide)]; exact hx9) hk mem7)

private theorem open_loop_supp (rem done extra c o : Nat) {init s : MachineState}
    (hpc7 : s.pc = BitVec.ofNat 64 (4096 + 4 * 8)) (inv : LoopInv init s done rem) :
    SuppPred (4001 + 366 * rem + extra) s
      (fun e => LoopGoal (done + rem) (c + 1 + exitCyc (done + rem) + 794 * rem) (o + 58 * rem)
        (e.charge c o)) := by
  induction rem generalizing done c o s with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    have hx16z : s.getReg .x16 = s.getReg .x0 := by rw [inv.x16, getReg_x0]; rfl
    have bnd := inv.bound
    rw [show 4001 + extra = (4000 + extra) + 1 by omega]
    -- 7: BEQ x16, x0 -> 397
    refine supp_BEQ_true (target := 397) hpc7 (by omega) rfl hx16z (by decide) inv.memIdx ?_
    intro s397 hpc397 hreg397 mem397
    exact exit_supp done extra (c + 1) o hpc397 ((hreg397 .x15).trans inv.x15)
      ((hreg397 .x25).trans inv.x25) ((hreg397 .x9).trans inv.x9) ((hreg397 .x18).trans inv.x18) (by omega)
      (fun j hj => inv.idxOk j (by omega)) mem397
  | succ rem ih =>
    have hne : s.getReg .x16 ≠ s.getReg .x0 := by
      rw [inv.x16, getReg_x0]
      intro e
      have h' := congrArg BitVec.toNat e
      have bnd := inv.bound
      rw [word_toNat_of_lt _ (by omega)] at h'
      change rem + 1 = 0 at h'
      omega
    rw [show 4001 + 366 * (rem + 1) + extra = ((4001 + 366 * rem + extra) + 365) + 1 by omega]
    -- 7: BEQ not taken -> 8
    refine supp_BEQ_false hpc7 (by omega) rfl hne inv.memIdx ?_
    intro s8 hpc8 hreg8 mem8
    have inv8 : LoopInv init s8 done (rem + 1) := {
      x5 := (hreg8 .x5).trans inv.x5
      x9 := (hreg8 .x9).trans inv.x9
      x28 := (hreg8 .x28).trans inv.x28
      x25 := (hreg8 .x25).trans inv.x25
      x29 := (hreg8 .x29).trans inv.x29
      x30 := (hreg8 .x30).trans inv.x30
      x21 := (hreg8 .x21).trans inv.x21
      x18 := (hreg8 .x18).trans inv.x18
      x15 := (hreg8 .x15).trans inv.x15
      x16 := (hreg8 .x16).trans inv.x16
      bound := inv.bound
      idxOk := inv.idxOk
      memIdx := mem8
    }
    refine (loopBody_supp inv8 hpc8 (fun t hpc7t invt pcost hpcost => ?_)).mono rfl (fun e he => he)
    refine (ih (done + 1) (c + 1 + (763 + pcost)) (o + 58) hpc7t invt).mono rfl (fun e ⟨hex, hcyc, hcalls, hreg⟩ => ?_)
    rw [show done + 1 + rem = done + (rem + 1) by omega] at hcyc hreg
    exact ⟨by simpa [charge_charge] using hex,
      by simp only [Execution.charge] at hcyc ⊢; omega,
      by simp only [Execution.charge] at hcalls ⊢; omega,
      by simpa [charge_charge] using hreg⟩

theorem open_exec_spec (d : BitVec (8 * Artifact.submission.sizes.trapdoor)) (p : Positions) :
    ∀ e ∈ support (execute openImg (Artifact.submission.steps .opening)
        (Artifact.submission.initialState .opening (d, p)) false),
      e.exit = .success ∧
      e.cycles ≤ 9 + exitCyc p.card + 794 * p.card ∧
      e.oracleCalls = 58 * p.card ∧
      e.state.getReg .x11 = BitVec.ofNat 64 (wireLen p.card) := by
  have hpcard : p.card ≤ 16777216 := positions_card_le p
  have hsteps : 4009 + 366 * p.card ≤ Artifact.submission.steps .opening := by
    change 4009 + 366 * p.card ≤ 1099511627776; omega
  have hidx : ∀ j, j < p.card →
      (rd (view (Artifact.submission.initialState .opening (d, p))) (17179869184 + 8 * j) 64).toNat < 16777216 := by
    intro j hj
    have hlt : ((p.sort (· ≤ ·))[j]'(by simpa using hj)).val < 16777216 :=
      ((p.sort (· ≤ ·))[j]'(by simpa using hj)).isLt
    change (rd (view (Artifact.submission.initialState .opening (d, p)))
      (Artifact.submission.layout.indices + 8 * j) 64).toNat < 16777216
    rw [opening_init_index d p j hj, word_toNat_of_lt _ (by omega)]
    exact hlt
  have main : SuppPred (4001 + 366 * p.card + (Artifact.submission.steps .opening - (4009 + 366 * p.card)) + 8)
      (Artifact.submission.initialState .opening (d, p))
      (fun e => LoopGoal (0 + p.card) (8 + 1 + exitCyc (0 + p.card) + 794 * p.card) (0 + 58 * p.card) e) :=
    prologue_supp d p hpcard hidx (fun s hpc7 inv => open_loop_supp p.card 0
      (Artifact.submission.steps .opening - (4009 + 366 * p.card)) 8 0 hpc7 inv)
  have hfuel : 4001 + 366 * p.card + (Artifact.submission.steps .opening - (4009 + 366 * p.card)) + 8 =
      Artifact.submission.steps .opening := by omega
  rw [hfuel] at main
  intro e he
  obtain ⟨hex, hcyc, hcalls, hreg⟩ := main e he
  simp only [Nat.zero_add] at hcyc hcalls hreg
  exact ⟨hex, by omega, hcalls, hreg⟩

private theorem as_open (su : CommitGolf.Submission) (d : su.scheme.Trapdoor) (p : Positions) :
    su.run .opening (d, p) =
      execute (su.image .opening) (su.steps .opening) (su.initialState .opening (d, p)) true := rfl

theorem open_coin_free : C19B.Op.CoinFree := by
  intro d p
  rw [as_open C19B.Op.candidate d p]
  exact C19B.Op.enable_of_success (C19B.Op.candidate.image .opening) (C19B.Op.candidate.steps .opening)
    (C19B.Op.candidate.initialState .opening (d, p))
    (fun e he => (open_exec_spec d p e he).1)

theorem open_runs : OpenRunsC2 Artifact.submission := by
  intro d p result hr
  change result ∈ support (Artifact.submission.run .opening (d, p)) at hr
  rw [open_coin_free d p] at hr
  obtain ⟨hex, hcyc, hcalls, hx11⟩ := open_exec_spec d p result hr
  have hpcard : p.card ≤ 16777216 := positions_card_le p
  have hwl : wireLen p.card ≤ 560 * p.card + 6144 := by unfold wireLen; split_ifs <;> omega
  have hx11nat : (result.state.getReg .x11).toNat = wireLen p.card := by
    rw [hx11, word_toNat_of_lt _ (by omega)]
  have hsucc : Artifact.submission.openingSucceeded result = true := by
    simp only [Submission.openingSucceeded, hex, beq_self_eq_true, Bool.true_and, decide_eq_true_eq, hx11nat]
    change wireLen p.card ≤ 17179869184; omega
  refine ⟨hex, hsucc, ?_, fun batch => ?_⟩
  · rw [hcalls]
    unfold OPEN_BUDGET
    omega
  · rw [batch, show BATCH = 128 from rfl] at hcyc hx11nat
    have hw128 : wireLen 128 = 71680 := by decide
    have he128 : exitCyc 128 = 3993 := by decide
    refine ⟨by omega, ?_⟩
    rw [readProof_eq_bytesSlice]; simp [hsucc, bytesSlice_length, hx11nat, hw128]

end Wave1B
