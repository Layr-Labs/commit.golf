import CommitGolfCandidate.Wave1B.OpenCode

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
  x18 : s.getReg .x18 = BitVec.ofNat 64 (17179869184 + 8 * done)
  x15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done)
  x16 : s.getReg .x16 = BitVec.ofNat 64 rem
  bound : done + rem ≤ 16777216
  idxOk : ∀ j, j < done + rem → (rd (view init) (17179869184 + 8 * j) 64).toNat < 16777216
  memIdx : IndicesUntouched init s

/-! ### Generic atomic-`t` 1-step combinators -/

private theorem supp_step_plain_at {f pc c o : Nat} {s : MachineState} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 1 < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 8 ≤ 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 3 ≤ 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 3 * n ≤ 561)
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

private theorem sublevelExpected_hash {shift mask sibBase dstBase j steps : Nat}
    (hj : j < 3 * steps) :
    sublevelExpected shift mask sibBase dstBase (17 + j) =
      match j % 3 with
      | 0 => .ADDI .x10 .x10 64
      | 1 => .ADDI .x12 .x12 32
      | _ => .ECALL := by
  unfold sublevelExpected
  split_ifs <;> first | omega | (dsimp only; simp only [Nat.add_sub_cancel_left]; rfl)

private theorem sublevel_supp {init s : MachineState}
    {f baseIdx shift maskBits sibBase dstBase steps idx done lev c o : Nat}
    {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * baseIdx))
    (hbase : 159 ≤ baseIdx) (hlim : baseIdx + (17 + 3 * steps) ≤ 305)
    (hcode : ∀ j < 17 + 3 * steps, openExpected (baseIdx + j) =
      sublevelExpected shift (2 ^ maskBits - 1) sibBase dstBase j)
    (hsh : shift < 64) (hmLo : 1 ≤ maskBits) (hmHi : 2 ^ maskBits - 1 < 2048)
    (hsib : sibBase + 32 * 2 ^ maskBits ≤ dstBase)
    (hdst : dstBase + 32 * (steps + 1) ≤ 2048) (hstep8 : sibBase % 8 = 0 ∧ dstBase % 8 = 0)
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx) (hidx : idx < 16777216)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * lev))
    (hdone : done + 1 ≤ 16777216) (hlev : lev ≤ 4)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (baseIdx + 17 + 3 * steps)) →
      t.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * (lev + 1)) →
      (∀ r, r ≠ .x1 → r ≠ .x27 → r ≠ .x15 → r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + (24 + 10 * steps)) (o + (1 + steps))))) :
    SuppPred (f + (17 + 3 * steps)) s (fun e => P (e.charge c o)) := by
  let mask := 2 ^ maskBits - 1
  let sibSlot := ((idx / 2 ^ shift) &&& mask) ^^^ 1
  have h_sib_lt : sibSlot < 2 ^ maskBits := and_xor1_lt_pow _ _ hmLo
  have h_sib_addr_lt : sibBase + 32 * sibSlot + 32 ≤ dstBase := by
    have : 32 * sibSlot + 32 ≤ 32 * 2 ^ maskBits := by omega
    omega
  rw [show f + (17 + 3 * steps) = (f + (12 + 3 * steps)) + 5 by omega]
  -- 0: SRLI x1, x19, shift
  refine supp_SRLI hpc (by omega) (hcode 0 (by omega)) (by decide) mem ?_
  intro s1 hpc1 hx1_1 hreg1 hmem1
  have hx1_1' : s1.getReg .x1 = BitVec.ofNat 64 (idx / 2 ^ shift) := by
    rw [hx1_1, hx19, word_srli _ _ (by omega) hsh]
  -- 1: ANDI x1, x1, mask
  have h_div_lt : idx / 2 ^ shift < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  refine supp_ANDI hpc1 (by omega) (hcode 1 (by omega)) (by decide) hmem1 ?_
  intro s2 hpc2 hx1_2 hreg2 hmem2
  have hx1_2' : s2.getReg .x1 = BitVec.ofNat 64 ((idx / 2 ^ shift) &&& mask) := by
    rw [hx1_2, hx1_1', word_andi _ _ (by omega) hmHi]
  -- 2: XORI x1, x1, 1
  have h_and_lt : ((idx / 2 ^ shift) &&& mask) < 2048 := by
    have : ((idx / 2 ^ shift) &&& mask) ≤ mask := Nat.and_le_right
    omega
  refine supp_XORI hpc2 (by omega) (hcode 2 (by omega)) (by decide) hmem2 ?_
  intro s3 hpc3 hx1_3 hreg3 hmem3
  have hx1_3' : s3.getReg .x1 = BitVec.ofNat 64 sibSlot := by
    rw [hx1_3, hx1_2', word_xori1_lit _ (by omega)]
  -- 3: SLLI x1, x1, 5
  have h_sib_2048 : sibSlot < 2048 := by
    have : sibSlot < 2 ^ maskBits := h_sib_lt
    omega
  refine supp_SLLI hpc3 (by omega) (hcode 3 (by omega)) (by decide) hmem3 ?_
  intro s4 hpc4 hx1_4 hreg4 hmem4
  have hx1_4' : s4.getReg .x1 = BitVec.ofNat 64 (32 * sibSlot) := by
    rw [hx1_4, hx1_3', word_slli_k _ 5 (by omega) (by decide), Nat.mul_comm]; rfl
  -- 4: ADDI x27, x1, sibBase
  refine supp_ADDI hpc4 (by omega) (hcode 4 (by omega)) (by decide) hmem4 ?_
  intro s5 hpc5 hx27_5 hreg5 hmem5
  have hx27_5' : s5.getReg .x27 = BitVec.ofNat 64 (sibBase + 32 * sibSlot) := by
    rw [hx27_5, hx1_4', add_ofNat_small _ _ (by omega), Nat.add_comm]
  have hkeep5 : ∀ r, r ≠ .x1 → r ≠ .x27 → s5.getReg r = s.getReg r := fun r hr1 hr27 =>
    (hreg5 r hr27).trans ((hreg4 r hr1).trans ((hreg3 r hr1).trans ((hreg2 r hr1).trans (hreg1 r hr1))))
  have hx15_5 : s5.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * lev) :=
    (hkeep5 .x15 (by decide) (by decide)).trans hx15
  -- 5..12: copy4 x15, x27
  rw [show f + (12 + 3 * steps) = (f + (4 + 3 * steps)) + 8 by omega]
  refine copy4_supp hpc5 (by omega) (fun j hj => by
      have hc' := hcode (5 + j) (by omega)
      rw [show baseIdx + 5 + j = baseIdx + (5 + j) by omega, hc']
      unfold sublevelExpected
      split_ifs <;> first | omega | (congr 1; omega))
    (by omega) (by decide)
    (by rw [hx27_5', word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx27_5', word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx15_5, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx15_5, word_toNat_of_lt _ (by omega)]; omega)
    (Or.inr (by rw [hx15_5, word_toNat_of_lt _ (by omega)]; omega))
    (by decide) (by decide) hmem5 ?_
  intro s6 hpc6 hreg6 hmem6
  have hkeep6 : ∀ r, r ≠ .x1 → r ≠ .x27 → s6.getReg r = s.getReg r := fun r hr1 hr27 =>
    (hreg6 r hr1).trans (hkeep5 r hr1 hr27)
  have hx15_6 : s6.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * lev) :=
    (hkeep6 .x15 (by decide) (by decide)).trans hx15
  -- 13: ADDI x15, x15, 32
  rw [show f + (4 + 3 * steps) = (f + (3 + 3 * steps)) + 1 by omega]
  refine supp_ADDI hpc6 (by omega) (hcode 13 (by omega)) (by decide) hmem6 ?_
  intro s7 hpc7 hx15_7 hreg7 hmem7
  have hx15_7' : s7.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * (lev + 1)) := by
    rw [hx15_7, hx15_6, add_ofNat_lit_w _ 32 (by decide), word_toNat_of_lt _ (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  -- 14: ADDI x10, x0, sibBase
  rw [show f + (3 + 3 * steps) = (f + (2 + 3 * steps)) + 1 by omega]
  refine supp_ADDI hpc7 (by omega) (hcode 14 (by omega)) (by decide) hmem7 ?_
  intro s8 hpc8 hx10_8 hreg8 hmem8
  have hx10_8' : s8.getReg .x10 = BitVec.ofNat 64 sibBase := by
    rw [hx10_8, getReg_x0, zero_add64, signExtend12_of_lt _ (by omega)]
  -- 15: ADDI x12, x0, dstBase
  rw [show f + (2 + 3 * steps) = (f + (1 + 3 * steps)) + 1 by omega]
  refine supp_ADDI hpc8 (by omega) (hcode 15 (by omega)) (by decide) hmem8 ?_
  intro s9 hpc9 hx12_9 hreg9 hmem9
  have hx12_9' : s9.getReg .x12 = BitVec.ofNat 64 dstBase := by
    rw [hx12_9, getReg_x0, zero_add64, signExtend12_of_lt _ (by omega)]
  have hx10_9 : s9.getReg .x10 = BitVec.ofNat 64 sibBase := (hreg9 .x10 (by decide)).trans hx10_8'
  have hx15_9 : s9.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * (lev + 1)) :=
    (hreg9 .x15 (by decide)).trans ((hreg8 .x15 (by decide)).trans hx15_7')
  have hkeep9 : ∀ r, r ≠ .x1 → r ≠ .x27 → r ≠ .x15 → r ≠ .x10 → r ≠ .x12 → s9.getReg r = s.getReg r :=
    fun r hr1 hr27 hr15 hr10 hr12 =>
      (hreg9 r hr12).trans ((hreg8 r hr10).trans ((hreg7 r hr15).trans (hkeep6 r hr1 hr27)))
  -- 16: ECALL comp
  rw [show f + (1 + 3 * steps) = (f + 3 * steps) + 1 by omega]
  refine supp_comp_at hpc9 (by omega) (hcode 16 (by omega))
    ((hkeep9 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht0)
    ((hkeep9 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hk)
    ((hkeep9 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hlen)
    (by rw [hx10_9, word_toNat_of_lt _ (by omega)]; exact hstep8.1)
    (by rw [hx12_9', word_toNat_of_lt _ (by omega)]; exact hstep8.2)
    (by rw [hx10_9, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx12_9', word_toNat_of_lt _ (by omega)]; omega)
    (Or.inl (by rw [hx12_9', word_toNat_of_lt _ (by omega)]; omega)) hmem9 ?_
  intro s10 hpc10 hreg10 hmem10
  -- 17.. : hashSeq steps
  have hx10_10 : s10.getReg .x10 = BitVec.ofNat 64 sibBase := (hreg10 .x10).trans hx10_9
  have hx12_10 : s10.getReg .x12 = BitVec.ofNat 64 dstBase := (hreg10 .x12).trans hx12_9'
  refine hashSeq_supp (step10 := 64) steps hpc10 (by omega) (fun j hj => by
      rw [show baseIdx + 16 + 1 + j = baseIdx + (17 + j) by omega, hcode (17 + j) (by omega),
        sublevelExpected_hash hj]; rfl)
    (by decide) (by decide)
    ((hreg10 .x5).trans ((hkeep9 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht0))
    ((hreg10 .x13).trans ((hkeep9 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hk))
    ((hreg10 .x11).trans ((hkeep9 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hlen))
    (by rw [hx10_10, word_toNat_of_lt _ (by omega)]; exact hstep8.1)
    (by rw [hx10_10, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx12_10, word_toNat_of_lt _ (by omega)]; exact hstep8.2)
    (by rw [hx12_10, word_toNat_of_lt _ (by omega)]; omega) hmem10 ?_
  intro t hpct hregt hmemt
  rw [show c + 1 + 1 + 1 + 1 + 1 + 8 + 1 + 1 + 1 + 8 + 10 * steps = c + (24 + 10 * steps) by omega,
    show o + 1 + steps = o + (1 + steps) by omega]
  exact next t (by rw [hpct]; try (congr 2; omega))
    ((hregt .x15 (by decide) (by decide)).trans ((hreg10 .x15).trans hx15_9))
    (fun r hr1 hr27 hr15 hr10 hr12 =>
      (hregt r hr10 hr12).trans ((hreg10 r).trans (hkeep9 r hr1 hr27 hr15 hr10 hr12))) hmemt

private theorem highSib_one_supp (h : Nat) (hlo : 6 ≤ h) (hhi : h < 24)
    {init s : MachineState} {f idx done c o : Nat} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * (320 + 13 * (h - 6))))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (16777216 + idx)) (hidx : idx < 16777216)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 8589934592)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * (h - 1)))
    (hdone : done + 1 ≤ 16777216)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState,
      t.pc = BitVec.ofNat 64 (4096 + 4 * (320 + 13 * (h + 1 - 6))) →
      t.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * h) →
      (∀ r, r ≠ .x1 → r ≠ .x27 → r ≠ .x15 → t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 13) o))) :
    SuppPred (f + 13) s (fun e => P (e.charge c o)) := by
  let pc := 320 + 13 * (h - 6)
  have hcode (k : Nat) (hk : k < 13) : openExpected (pc + k) = highSibExpected h k := by
    rw [openExpected_ge320 (by omega) (by omega)]
    have hm : pc + k - 320 = 13 * (h - 6) + k := by omega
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
  rw [show f + 13 = (f + 9) + 4 by omega]
  refine supp_SRLI hpc (by omega) (hcode 0 (by omega)) (by decide) mem ?_
  intro s1 hpc1 hx1_1 hreg1 hmem1
  have hx1_1' : s1.getReg .x1 = BitVec.ofNat 64 ((16777216 + idx) / 2 ^ h) := by
    rw [hx1_1, hx20, word_srli _ h (by omega) (by omega)]
  refine supp_XORI hpc1 (by omega) (hcode 1 (by omega)) (by decide) hmem1 ?_
  intro s2 hpc2 hx1_2 hreg2 hmem2
  have hx1_2' : s2.getReg .x1 = BitVec.ofNat 64 (((16777216 + idx) / 2 ^ h) ^^^ 1) := by
    rw [hx1_2, hx1_1', word_xori1_lit _ (by omega)]
  refine supp_SLLI hpc2 (by omega) (hcode 2 (by omega)) (by decide) hmem2 ?_
  intro s3 hpc3 hx1_3 hreg3 hmem3
  have hx1_3' : s3.getReg .x1 = BitVec.ofNat 64 (32 * (((16777216 + idx) / 2 ^ h) ^^^ 1)) := by
    rw [hx1_3, hx1_2', word_slli_k _ 5 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx9_3 : s3.getReg .x9 = BitVec.ofNat 64 8589934592 :=
    (hreg3 .x9 (by decide)).trans ((hreg2 .x9 (by decide)).trans ((hreg1 .x9 (by decide)).trans hx9))
  refine supp_ADD hpc3 (by omega) (hcode 3 (by omega)) (by decide) hmem3 ?_
  intro s4 hpc4 hx27_4 hreg4 hmem4
  have hx27_4' : s4.getReg .x27 = BitVec.ofNat 64 (8589934592 + 32 * (((16777216 + idx) / 2 ^ h) ^^^ 1)) := by
    rw [hx27_4, hx9_3, hx1_3', ← BitVec.ofNat_add]
  have hkeep4 : ∀ r, r ≠ .x1 → r ≠ .x27 → s4.getReg r = s.getReg r := fun r hr1 hr27 =>
    (hreg4 r hr27).trans ((hreg3 r hr1).trans ((hreg2 r hr1).trans (hreg1 r hr1)))
  have hx15_4 : s4.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * (h - 1)) :=
    (hkeep4 .x15 (by decide) (by decide)).trans hx15
  rw [show f + 9 = (f + 1) + 8 by omega]
  refine copy4_supp hpc4 (by omega) (fun j hj => by
      rw [show pc + 4 + j = pc + (4 + j) by omega, hcode (4 + j) (by omega)]
      interval_cases j <;> rfl)
    (by decide) (by decide)
    (by rw [hx27_4', word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx27_4', word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx15_4, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx15_4, word_toNat_of_lt _ (by omega)]; omega)
    (Or.inr (by rw [hx15_4, word_toNat_of_lt _ (by omega)]; omega))
    (by decide) (by decide) hmem4 ?_
  intro s12 hpc12 hreg12 hmem12
  have hx15_12 : s12.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * (h - 1)) :=
    (hreg12 .x15 (by decide)).trans hx15_4
  refine supp_ADDI hpc12 (by omega) (hcode 12 (by omega)) (by decide) hmem12 ?_
  intro t hpct hx15_t hregt hmemt
  rw [show c + 1 + 1 + 1 + 1 + 8 + 1 = c + 13 by omega]
  exact next t (by rw [hpct]; congr 2; omega)
    (by rw [hx15_t, hx15_12, add_ofNat_lit_w _ 32 (by decide), word_toNat_of_lt _ (by omega)]; congr 1; omega)
    (fun r hr1 hr27 hr15 => (hregt r hr15).trans ((hreg12 r hr1).trans (hkeep4 r hr1 hr27)))
    hmemt

private theorem highSib_all_supp (k h : Nat) (hk : h + k = 24) (hlo : 6 ≤ h)
    {init s : MachineState} {f idx done c o : Nat} {P : Execution → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * (320 + 13 * (h - 6))))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (16777216 + idx)) (hidx : idx < 16777216)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 8589934592)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * (h - 1)))
    (hdone : done + 1 ≤ 16777216)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 554) →
      t.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * (done + 1)) →
      (∀ r, r ≠ .x1 → r ≠ .x27 → r ≠ .x15 → t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 13 * k) o))) :
    SuppPred (f + 13 * k) s (fun e => P (e.charge c o)) := by
  induction k generalizing h c s with
  | zero =>
    have hh : h = 24 := by omega
    subst hh
    simp only [Nat.mul_zero, Nat.add_zero] at hpc ⊢
    exact next s (by rw [hpc]) (by rw [hx15]; congr 1) (fun _ _ _ _ => rfl) mem
  | succ k ih =>
    rw [show f + 13 * (k + 1) = (f + 13 * k) + 13 by omega]
    refine highSib_one_supp h hlo (by omega) hpc hx20 hidx hx9 hx15 hdone mem ?_
    intro t1 hpc1 hx15_1 hreg1 hmem1
    refine ih (h + 1) (by omega) (by omega) hpc1
      ((hreg1 .x20 (by decide) (by decide) (by decide)).trans hx20)
      ((hreg1 .x9 (by decide) (by decide) (by decide)).trans hx9)
      (by simpa [Nat.add_sub_cancel] using hx15_1) hmem1 ?_
    intro t2 hpc2 hx15_2 hreg2 hmem2
    rw [show c + 13 + 13 * k = c + 13 * (k + 1) by omega]
    exact next t2 hpc2 hx15_2
      (fun r hr1 hr27 hr15 => (hreg2 r hr1 hr27 hr15).trans (hreg1 r hr1 hr27 hr15)) hmem2

/-! ### Prologue (`0..6`) and Loop Body (`8..556`) -/

private theorem prologue_supp (d : BitVec (8 * Artifact.submission.sizes.trapdoor)) (p : Positions)
    {f : Nat} {P : Execution → Prop}
    (hk : p.card ≤ 16777216)
    (hidxOk : ∀ j, j < p.card →
      (rd (view (Artifact.submission.initialState .opening (d, p))) (17179869184 + 8 * j) 64).toNat < 16777216)
    (next : ∀ s : MachineState, s.pc = BitVec.ofNat 64 (4096 + 4 * 7) →
      LoopInv (Artifact.submission.initialState .opening (d, p)) s 0 p.card →
      SuppPred f s (fun e => P (e.charge 7 0))) :
    SuppPred (f + 7) (Artifact.submission.initialState .opening (d, p)) P := by
  let s0 := Artifact.submission.initialState .opening (d, p)
  have hpc0 : s0.pc = BitVec.ofNat 64 (4096 + 4 * 0) := rfl
  have hx12 : s0.getReg .x12 = BitVec.ofNat 64 8589934592 := rfl
  have hx13 : s0.getReg .x13 = BitVec.ofNat 64 17179869184 := rfl
  have hx15 : s0.getReg .x15 = BitVec.ofNat 64 34359738368 := rfl
  have hx16 : s0.getReg .x16 = BitVec.ofNat 64 p.card := rfl
  have mem0 : IndicesUntouched s0 s0 := fun _ _ _ => rfl
  refine (?_ : SuppPred (f + 7) s0 (fun e => P (e.charge 0 0))).mono rfl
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
  intro s7 hpc7 hx5_7 hreg7 mem7
  have inv : LoopInv s0 s7 0 p.card := {
    x5 := by rw [hx5_7, getReg_x0]; decide
    x9 := (hreg7 .x9 (by decide)).trans ((hreg6 .x9 (by decide)).trans
      ((hreg5 .x9 (by decide)).trans ((hreg4 .x9 (by decide)).trans (hreg3 .x9 (by decide) |>.trans hx9_2))))
    x28 := (hreg7 .x28 (by decide)).trans ((hreg6 .x28 (by decide)).trans
      ((hreg5 .x28 (by decide)).trans ((hreg4 .x28 (by decide)).trans hx28_3')))
    x25 := (hreg7 .x25 (by decide)).trans ((hreg6 .x25 (by decide)).trans
      (by rw [hx25_5, hx15_4]; decide))
    x29 := (hreg7 .x29 (by decide)).trans hx29_6
    x18 := (hreg7 .x18 (by decide)).trans ((hreg6 .x18 (by decide)).trans
      ((hreg5 .x18 (by decide)).trans (by rw [hx18_4, hx13_3]; decide)))
    x15 := (hreg7 .x15 (by decide)).trans ((hreg6 .x15 (by decide)).trans
      ((hreg5 .x15 (by decide)).trans hx15_4))
    x16 := (hreg7 .x16 (by decide)).trans ((hreg6 .x16 (by decide)).trans
      ((hreg5 .x16 (by decide)).trans ((hreg4 .x16 (by decide)).trans
      ((hreg3 .x16 (by decide)).trans ((hreg2 .x16 (by decide)).trans ((hreg1 .x16 (by decide)).trans hx16))))))
    bound := by omega
    idxOk := by simpa using hidxOk
    memIdx := mem7
  }
  exact next s7 hpc7 inv

private theorem loopHead1_supp {init s : MachineState} {f done rem c o : Nat} {P : Execution → Prop}
    (inv : LoopInv init s done (rem + 1)) (hpc8 : s.pc = BitVec.ofNat 64 (4096 + 4 * 8))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 16) →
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
    (hpc16 : s.pc = BitVec.ofNat 64 (4096 + 4 * 16))
    (hx5 : s.getReg .x5 = 0)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx) (hidx : idx < 16777216)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2)))
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 36) →
      (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x7 →
        r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      ∀ pcost ≤ 30, SuppPred f t (fun e => P (e.charge (c + (19 + pcost)) (o + 1)))) :
    SuppPred (f + 20) s (fun e => P (e.charge c o)) := by
  let par := idx &&& 1
  have hpar : par < 2 := by have : par ≤ 1 := Nat.and_le_right; omega
  have hpair : idx / 2 < 8388608 := by omega
  -- 16: ANDI x1, x19, 1
  refine supp_ANDI hpc16 (by omega) rfl (by decide) mem ?_
  intro s17 hpc17 hx1_17 hreg17 mem17
  have hx1_17' : s17.getReg .x1 = BitVec.ofNat 64 par := by
    rw [hx1_17, hx19, word_andi1_lit idx (by omega)]
  -- 17: SLLI x2, x1, 3
  refine supp_SLLI hpc17 (by omega) rfl (by decide) mem17 ?_
  intro s18 hpc18 hx2_18 hreg18 mem18
  have hx2_18' : s18.getReg .x2 = BitVec.ofNat 64 (8 * par) := by
    rw [hx2_18, hx1_17', word_slli_k _ 3 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx26_18 : s18.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2)) :=
    (hreg18 .x26 (by decide)).trans ((hreg17 .x26 (by decide)).trans hx26)
  -- 18: ADD x2, x26, x2
  refine supp_ADD hpc18 (by omega) rfl (by decide) mem18 ?_
  intro s19 hpc19 hx2_19 hreg19 mem19
  have hx2_19' : s19.getReg .x2 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2) + 8 * par) := by
    rw [hx2_19, hx26_18, hx2_18', ← BitVec.ofNat_add]
  have h19al : (s19.getReg .x2 + signExtend12 400).toNat % 8 = 0 := by
    rw [hx2_19', add_ofNat_lit _ 400 (by decide), word_toNat_of_lt _ (by omega)]; omega
  have h19hi : (s19.getReg .x2 + signExtend12 400).toNat + 8 ≤ 68719476736 := by
    rw [hx2_19', add_ofNat_lit _ 400 (by decide), word_toNat_of_lt _ (by omega)]; omega
  -- 19: LD x6, 400(x2)
  refine supp_LD_at hpc19 (by omega) rfl (by decide) h19al h19hi mem19 ?_
  intro s20 hpc20 _ hreg20 mem20
  have hx1_20 : s20.getReg .x1 = BitVec.ofNat 64 par :=
    (hreg20 .x1 (by decide)).trans ((hreg19 .x1 (by decide)).trans ((hreg18 .x1 (by decide)).trans hx1_17'))
  -- 20: SLLI x2, x1, 5
  refine supp_SLLI hpc20 (by omega) rfl (by decide) mem20 ?_
  intro s21 hpc21 hx2_21 hreg21 mem21
  have hx2_21' : s21.getReg .x2 = BitVec.ofNat 64 (32 * par) := by
    rw [hx2_21, hx1_20, word_slli_k _ 5 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx26_21 : s21.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2)) :=
    (hreg21 .x26 (by decide)).trans ((hreg20 .x26 (by decide)).trans ((hreg19 .x26 (by decide)).trans hx26_18))
  -- 21: ADD x2, x26, x2
  refine supp_ADD hpc21 (by omega) rfl (by decide) mem21 ?_
  intro s22 hpc22 hx2_22 hreg22 mem22
  have hx2_22' : s22.getReg .x2 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2) + 32 * par) := by
    rw [hx2_22, hx26_21, hx2_21', ← BitVec.ofNat_add]
  have h22al : (s22.getReg .x2 + signExtend12 168).toNat % 8 = 0 := by
    rw [hx2_22', add_ofNat_lit _ 168 (by decide), word_toNat_of_lt _ (by omega)]; omega
  have h22hi : (s22.getReg .x2 + signExtend12 168).toNat + 8 ≤ 68719476736 := by
    rw [hx2_22', add_ofNat_lit _ 168 (by decide), word_toNat_of_lt _ (by omega)]; omega
  -- 22: LD x7, 168(x2)
  refine supp_LD_at hpc22 (by omega) rfl (by decide) h22al h22hi mem22 ?_
  intro s23 hpc23 _ hreg23 mem23
  -- 23: XOR x6, x7, x6
  refine supp_XOR hpc23 (by omega) rfl (by decide) mem23 ?_
  intro s24 hpc24 _ hreg24 mem24
  have hx2_24 : s24.getReg .x2 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2) + 32 * par) :=
    (hreg24 .x2 (by decide)).trans ((hreg23 .x2 (by decide)).trans hx2_22')
  have h24nat : (s24.getReg .x2 + signExtend12 168).toNat = 9126805504 + 416 * (idx / 2) + 32 * par + 168 := by
    rw [hx2_24, add_ofNat_lit _ 168 (by decide), word_toNat_of_lt _ (by omega)]
  -- 24: SD x2, x6, 168
  refine supp_SD_at hpc24 (by omega) rfl (by rw [h24nat]; omega) (by rw [h24nat]; omega)
    (Or.inl (by rw [h24nat]; omega)) mem24 ?_
  intro s25 hpc25 hreg25 mem25
  have hpres25 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x6 → r ≠ .x7 → s25.getReg r = s.getReg r :=
    fun r h1 h2 h6 h7 =>
      (hreg25 r).trans ((hreg24 r h6).trans ((hreg23 r h7).trans ((hreg22 r h2).trans
        ((hreg21 r h2).trans ((hreg20 r h6).trans ((hreg19 r h2).trans
        ((hreg18 r h2).trans (hreg17 r h1))))))))
  have hx1_25 : s25.getReg .x1 = BitVec.ofNat 64 par :=
    (hreg25 .x1).trans ((hreg24 .x1 (by decide)).trans ((hreg23 .x1 (by decide)).trans
      ((hreg22 .x1 (by decide)).trans ((hreg21 .x1 (by decide)).trans hx1_20))))
  have hx26_25 : s25.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2)) :=
    (hpres25 .x26 (by decide) (by decide) (by decide) (by decide)).trans hx26
  have hx2_25 : s25.getReg .x2 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2) + 32 * par) :=
    (hreg25 .x2).trans hx2_24
  -- 25: SLLI x3, x1, 7
  refine supp_SLLI hpc25 (by omega) rfl (by decide) mem25 ?_
  intro s26 hpc26 hx3_26 hreg26 mem26
  have hx3_26' : s26.getReg .x3 = BitVec.ofNat 64 (128 * par) := by
    rw [hx3_26, hx1_25, word_slli_k _ 7 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx1_26 : s26.getReg .x1 = BitVec.ofNat 64 par := (hreg26 .x1 (by decide)).trans hx1_25
  -- 26: SLLI x4, x1, 6
  refine supp_SLLI hpc26 (by omega) rfl (by decide) mem26 ?_
  intro s27 hpc27 hx4_27 hreg27 mem27
  have hx4_27' : s27.getReg .x4 = BitVec.ofNat 64 (64 * par) := by
    rw [hx4_27, hx1_26, word_slli_k _ 6 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx3_27 : s27.getReg .x3 = BitVec.ofNat 64 (128 * par) := (hreg27 .x3 (by decide)).trans hx3_26'
  have hx1_27 : s27.getReg .x1 = BitVec.ofNat 64 par := (hreg27 .x1 (by decide)).trans hx1_26
  -- 27: ADD x3, x3, x4
  refine supp_ADD hpc27 (by omega) rfl (by decide) mem27 ?_
  intro s28 hpc28 hx3_28 hreg28 mem28
  have hx3_28' : s28.getReg .x3 = BitVec.ofNat 64 (192 * par) := by
    rw [hx3_28, hx3_27, hx4_27', ← BitVec.ofNat_add]; congr 1; omega
  have hx1_28 : s28.getReg .x1 = BitVec.ofNat 64 par := (hreg28 .x1 (by decide)).trans hx1_27
  -- 28: SLLI x4, x1, 3
  refine supp_SLLI hpc28 (by omega) rfl (by decide) mem28 ?_
  intro s29 hpc29 hx4_29 hreg29 mem29
  have hx4_29' : s29.getReg .x4 = BitVec.ofNat 64 (8 * par) := by
    rw [hx4_29, hx1_28, word_slli_k _ 3 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx3_29 : s29.getReg .x3 = BitVec.ofNat 64 (192 * par) := (hreg29 .x3 (by decide)).trans hx3_28'
  -- 29: ADD x3, x3, x4
  refine supp_ADD hpc29 (by omega) rfl (by decide) mem29 ?_
  intro s30 hpc30 hx3_30 hreg30 mem30
  have hx3_30' : s30.getReg .x3 = BitVec.ofNat 64 (200 * par) := by
    rw [hx3_30, hx3_29, hx4_29', ← BitVec.ofNat_add]; congr 1; omega
  have hkeep30 : ∀ r, r ≠ .x3 → r ≠ .x4 → s30.getReg r = s25.getReg r := fun r h3 h4 =>
    (hreg30 r h3).trans ((hreg29 r h4).trans ((hreg28 r h3).trans ((hreg27 r h4).trans (hreg26 r h3))))
  have hx26_30 : s30.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2)) :=
    (hkeep30 .x26 (by decide) (by decide)).trans hx26_25
  -- 30: ADD x10, x26, x3
  refine supp_ADD hpc30 (by omega) rfl (by decide) mem30 ?_
  intro s31 hpc31 hx10_31 hreg31 mem31
  have hx10_31' : s31.getReg .x10 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2) + 200 * par) := by
    rw [hx10_31, hx26_30, hx3_30', ← BitVec.ofNat_add]
  -- 31: ADDI x11, x0, 200
  refine supp_ADDI hpc31 (by omega) rfl (by decide) mem31 ?_
  intro s32 hpc32 hx11_32 hreg32 mem32
  -- 32: ADDI x12, x0, 128
  refine supp_ADDI hpc32 (by omega) rfl (by decide) mem32 ?_
  intro s33 hpc33 hx12_33 hreg33 mem33
  -- 33: ADDI x13, x0, 2
  refine supp_ADDI hpc33 (by omega) rfl (by decide) mem33 ?_
  intro s34 hpc34 hx13_34 hreg34 mem34
  have hkeep34 : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s34.getReg r = s30.getReg r :=
    fun r h10 h11 h12 h13 =>
      (hreg34 r h13).trans ((hreg33 r h12).trans ((hreg32 r h11).trans (hreg31 r h10)))
  have hx10_34 : s34.getReg .x10 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2) + 200 * par) :=
    (hreg34 .x10 (by decide)).trans ((hreg33 .x10 (by decide)).trans ((hreg32 .x10 (by decide)).trans hx10_31'))
  have hx11_34 : s34.getReg .x11 = 200 := by
    rw [(hreg34 .x11 (by decide)).trans ((hreg33 .x11 (by decide)).trans hx11_32), getReg_x0]
    decide
  have hx12_34 : s34.getReg .x12 = 128 := by
    rw [(hreg34 .x12 (by decide)).trans hx12_33, getReg_x0]; decide
  have hx13_34' : s34.getReg .x13 = 2 := by
    rw [hx13_34, getReg_x0]; decide
  have hx5_34 : s34.getReg .x5 = 0 :=
    (hkeep34 .x5 (by decide) (by decide) (by decide) (by decide)).trans
      ((hkeep30 .x5 (by decide) (by decide)).trans ((hpres25 .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5))
  have h10nat : (s34.getReg .x10).toNat = 9126805504 + 416 * (idx / 2) + 200 * par := by
    rw [hx10_34, word_toNat_of_lt _ (by omega)]
  -- 34: ECALL invPerm
  refine supp_invPerm_at hpc34 (by omega) rfl hx5_34 hx13_34' hx11_34
    (by rw [h10nat]; omega) (by rw [hx12_34]; decide)
    (by rw [h10nat]; omega) (by rw [hx12_34]; decide)
    (Or.inl (by rw [hx12_34]; decide)) mem34 ?_
  intro s35 hpc35 hreg35 mem35 pcost hpcost
  have hx2_35 : s35.getReg .x2 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2) + 32 * par) :=
    (hreg35 .x2).trans ((hkeep34 .x2 (by decide) (by decide) (by decide) (by decide)).trans
      ((hkeep30 .x2 (by decide) (by decide)).trans hx2_25))
  have h35nat : (s35.getReg .x2 + signExtend12 168).toNat = 9126805504 + 416 * (idx / 2) + 32 * par + 168 := by
    rw [hx2_35, add_ofNat_lit _ 168 (by decide), word_toNat_of_lt _ (by omega)]
  -- 35: SD x2, x7, 168
  refine supp_SD_at hpc35 (by omega) rfl (by rw [h35nat]; omega) (by rw [h35nat]; omega)
    (Or.inl (by rw [h35nat]; omega)) mem35 ?_
  intro s36 hpc36 hreg36 mem36
  rw [show c + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + pcost + 1 =
    c + (19 + pcost) by omega]
  exact next s36 hpc36 (fun r h1 h2 h3 h4 h6 h7 h10 h11 h12 h13 =>
    (hreg36 r).trans ((hreg35 r).trans ((hkeep34 r h10 h11 h12 h13).trans
      ((hkeep30 r h3 h4).trans (hpres25 r h1 h2 h6 h7))))) mem36 pcost hpcost

private theorem loopHead3_supp {init s : MachineState} {f idx done c o : Nat} {P : Execution → Prop}
    (hpc36 : s.pc = BitVec.ofNat 64 (4096 + 4 * 36))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx) (hidx : idx < 16777216)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2)))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done)) (hdone : done + 1 ≤ 16777216)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 54) →
      t.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48) →
      (∀ r, r ≠ .x1 → r ≠ .x27 → r ≠ .x15 → t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 18) o))) :
    SuppPred (f + 18) s (fun e => P (e.charge c o)) := by
  have h15nat : (s.getReg .x15).toNat = 34359738368 + 784 * done := by
    rw [hx15, word_toNat_of_lt _ (by omega)]
  -- 36..39: copy2 312(x0)->0(x15), 320(x0)->8(x15); 40: x15 += 16
  refine copy1_supp (srcOff := 312) (dstOff := 0) hpc36 (by omega) rfl rfl (by decide) (by decide)
    (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide)
    (by rw [h15nat]; omega) (by rw [h15nat]; omega) (Or.inr (by rw [h15nat]; omega))
    (by decide) (by decide) mem ?_
  intro s38 hpc38 hreg38 mem38
  have h15_38 : (s38.getReg .x15).toNat = 34359738368 + 784 * done := by
    rw [hreg38 .x15 (by decide), h15nat]
  refine copy1_supp (srcOff := 320) (dstOff := 8) hpc38 (by omega) rfl rfl (by decide) (by decide)
    (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide)
    (by rw [h15_38]; omega) (by rw [h15_38]; omega) (Or.inr (by rw [h15_38]; omega))
    (by decide) (by decide) mem38 ?_
  intro s40 hpc40 hreg40 mem40
  have hx15_40 : s40.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done) :=
    (hreg40 .x15 (by decide)).trans ((hreg38 .x15 (by decide)).trans hx15)
  refine supp_ADDI hpc40 (by omega) rfl (by decide) mem40 ?_
  intro s41 hpc41 hx15_41 hreg41 mem41
  have hx15_41' : s41.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 16) := by
    rw [hx15_41, hx15_40, add_ofNat_lit_w _ 16 (by decide), word_toNat_of_lt _ (by omega)]
  have hkeep41 : ∀ r, r ≠ .x1 → r ≠ .x15 → s41.getReg r = s.getReg r := fun r h1 h15 =>
    (hreg41 r h15).trans ((hreg40 r h1).trans (hreg38 r h1))
  have hx19_41 : s41.getReg .x19 = BitVec.ofNat 64 idx :=
    (hkeep41 .x19 (by decide) (by decide)).trans hx19
  have hx26_41 : s41.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2)) :=
    (hkeep41 .x26 (by decide) (by decide)).trans hx26
  -- 41..44: sib = (idx &&& 1) ^^^ 1, x27 = x26 + 32*sib
  let sib := (idx &&& 1) ^^^ 1
  have hsib : sib < 2 := and_xor1_lt_pow idx 1 (by decide)
  have hpair : idx / 2 < 8388608 := by omega
  refine supp_ANDI hpc41 (by omega) rfl (by decide) mem41 ?_
  intro s42 hpc42 hx1_42 hreg42 mem42
  have hx1_42' : s42.getReg .x1 = BitVec.ofNat 64 (idx &&& 1) := by
    rw [hx1_42, hx19_41, word_andi1_lit idx (by omega)]
  refine supp_XORI hpc42 (by omega) rfl (by decide) mem42 ?_
  intro s43 hpc43 hx1_43 hreg43 mem43
  have h_xand1 : (idx &&& 1) ≤ 1 := Nat.and_le_right
  have hx1_43' : s43.getReg .x1 = BitVec.ofNat 64 sib := by
    rw [hx1_43, hx1_42', word_xori1_lit _ (by omega)]
  refine supp_SLLI hpc43 (by omega) rfl (by decide) mem43 ?_
  intro s44 hpc44 hx1_44 hreg44 mem44
  have hx1_44' : s44.getReg .x1 = BitVec.ofNat 64 (32 * sib) := by
    rw [hx1_44, hx1_43', word_slli_k _ 5 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx26_44 : s44.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2)) :=
    (hreg44 .x26 (by decide)).trans ((hreg43 .x26 (by decide)).trans ((hreg42 .x26 (by decide)).trans hx26_41))
  refine supp_ADD hpc44 (by omega) rfl (by decide) mem44 ?_
  intro s45 hpc45 hx27_45 hreg45 mem45
  have hx27_45' : s45.getReg .x27 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2) + 32 * sib) := by
    rw [hx27_45, hx26_44, hx1_44', ← BitVec.ofNat_add]
  have hkeep45 : ∀ r, r ≠ .x1 → r ≠ .x27 → r ≠ .x15 → s45.getReg r = s.getReg r := fun r h1 h27 h15 =>
    (hreg45 r h27).trans ((hreg44 r h1).trans ((hreg43 r h1).trans ((hreg42 r h1).trans (hkeep41 r h1 h15))))
  have hx15_45 : s45.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 16) :=
    (hreg45 .x15 (by decide)).trans ((hreg44 .x15 (by decide)).trans ((hreg43 .x15 (by decide)).trans
      ((hreg42 .x15 (by decide)).trans hx15_41')))
  -- 45..52: copy4 x15, x27 168 0
  have h27nat : (s45.getReg .x27).toNat = 9126805504 + 416 * (idx / 2) + 32 * sib := by
    rw [hx27_45', word_toNat_of_lt _ (by omega)]
  have h15nat45 : (s45.getReg .x15).toNat = 34359738368 + 784 * done + 16 := by
    rw [hx15_45, word_toNat_of_lt _ (by omega)]
  refine copy4_supp (srcOff := 168) (dstOff := 0) hpc45 (by omega) (fun j hj => by interval_cases j <;> rfl)
    (by decide) (by decide)
    (by rw [h27nat]; omega)
    (by rw [h27nat]; omega)
    (by rw [h15nat45]; omega)
    (by rw [h15nat45]; omega)
    (Or.inr (by rw [h15nat45]; omega))
    (by decide) (by decide) mem45 ?_
  intro s53 hpc53 hreg53 mem53
  have hx15_53 : s53.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 16) :=
    (hreg53 .x15 (by decide)).trans hx15_45
  -- 53: ADDI x15, x15, 32
  refine supp_ADDI hpc53 (by omega) rfl (by decide) mem53 ?_
  intro s54 hpc54 hx15_54 hreg54 mem54
  rw [show c + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 8 + 1 = c + 18 by omega]
  exact next s54 hpc54
    (by rw [hx15_54, hx15_53, add_ofNat_lit _ 32 (by decide)])
    (fun r h1 h27 h15 => (hreg54 r h15).trans ((hreg53 r h1).trans (hkeep45 r h1 h27 h15))) mem54

private theorem loopHead4_supp {init s : MachineState} {f idx c o : Nat} {P : Execution → Prop}
    (hpc54 : s.pc = BitVec.ofNat 64 (4096 + 4 * 54))
    (hx5 : s.getReg .x5 = 0)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 9126805504)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx) (hidx : idx < 16777216)
    (mem : IndicesUntouched init s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 66) →
      t.getReg .x10 = BitVec.ofNat 64 (9126805504 + 13312 * (idx / 64) + 168) →
      t.getReg .x11 = 64 → t.getReg .x12 = 0 → t.getReg .x13 = 0 →
      (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        t.getReg r = s.getReg r) →
      IndicesUntouched init t →
      SuppPred f t (fun e => P (e.charge (c + 19) (o + 1)))) :
    SuppPred (f + 12) s (fun e => P (e.charge c o)) := by
  let g := idx / 64
  have hg : g < 262144 := by omega
  -- 54: SRLI x2, x19, 6
  refine supp_SRLI hpc54 (by omega) rfl (by decide) mem ?_
  intro s55 hpc55 hx2_55 hreg55 mem55
  have hx2_55' : s55.getReg .x2 = BitVec.ofNat 64 g := by
    rw [hx2_55, hx19, word_srli_k idx 6 (by omega) (by decide)]; rfl
  -- 55: SLLI x1, x2, 13
  refine supp_SLLI hpc55 (by omega) rfl (by decide) mem55 ?_
  intro s56 hpc56 hx1_56 hreg56 mem56
  have hx1_56' : s56.getReg .x1 = BitVec.ofNat 64 (8192 * g) := by
    rw [hx1_56, hx2_55', word_slli_k g 13 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx2_56 : s56.getReg .x2 = BitVec.ofNat 64 g := (hreg56 .x2 (by decide)).trans hx2_55'
  -- 56: SLLI x3, x2, 12
  refine supp_SLLI hpc56 (by omega) rfl (by decide) mem56 ?_
  intro s57 hpc57 hx3_57 hreg57 mem57
  have hx3_57' : s57.getReg .x3 = BitVec.ofNat 64 (4096 * g) := by
    rw [hx3_57, hx2_56, word_slli_k g 12 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx1_57 : s57.getReg .x1 = BitVec.ofNat 64 (8192 * g) := (hreg57 .x1 (by decide)).trans hx1_56'
  have hx2_57 : s57.getReg .x2 = BitVec.ofNat 64 g := (hreg57 .x2 (by decide)).trans hx2_56
  -- 57: ADD x1, x1, x3
  refine supp_ADD hpc57 (by omega) rfl (by decide) mem57 ?_
  intro s58 hpc58 hx1_58 hreg58 mem58
  have hx1_58' : s58.getReg .x1 = BitVec.ofNat 64 (12288 * g) := by
    rw [hx1_58, hx1_57, hx3_57', ← BitVec.ofNat_add]; congr 1; omega
  have hx2_58 : s58.getReg .x2 = BitVec.ofNat 64 g := (hreg58 .x2 (by decide)).trans hx2_57
  -- 58: SLLI x3, x2, 10
  refine supp_SLLI hpc58 (by omega) rfl (by decide) mem58 ?_
  intro s59 hpc59 hx3_59 hreg59 mem59
  have hx3_59' : s59.getReg .x3 = BitVec.ofNat 64 (1024 * g) := by
    rw [hx3_59, hx2_58, word_slli_k g 10 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx1_59 : s59.getReg .x1 = BitVec.ofNat 64 (12288 * g) := (hreg59 .x1 (by decide)).trans hx1_58'
  -- 59: ADD x1, x1, x3
  refine supp_ADD hpc59 (by omega) rfl (by decide) mem59 ?_
  intro s60 hpc60 hx1_60 hreg60 mem60
  have hx1_60' : s60.getReg .x1 = BitVec.ofNat 64 (13312 * g) := by
    rw [hx1_60, hx1_59, hx3_59', ← BitVec.ofNat_add]; congr 1; omega
  have hkeep60 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → s60.getReg r = s.getReg r := fun r h1 h2 h3 =>
    (hreg60 r h1).trans ((hreg59 r h3).trans ((hreg58 r h1).trans ((hreg57 r h3).trans
      ((hreg56 r h1).trans (hreg55 r h2)))))
  have hx28_60 : s60.getReg .x28 = BitVec.ofNat 64 9126805504 :=
    (hkeep60 .x28 (by decide) (by decide) (by decide)).trans hx28
  -- 60: ADD x10, x28, x1
  refine supp_ADD hpc60 (by omega) rfl (by decide) mem60 ?_
  intro s61 hpc61 hx10_61 hreg61 mem61
  -- 61: ADDI x10, x10, 168
  refine supp_ADDI hpc61 (by omega) rfl (by decide) mem61 ?_
  intro s62 hpc62 hx10_62 hreg62 mem62
  -- 62: ADDI x12, x0, 0
  refine supp_ADDI hpc62 (by omega) rfl (by decide) mem62 ?_
  intro s63 hpc63 hx12_63 hreg63 mem63
  -- 63: ADDI x11, x0, 64
  refine supp_ADDI hpc63 (by omega) rfl (by decide) mem63 ?_
  intro s64 hpc64 hx11_64 hreg64 mem64
  -- 64: ADDI x13, x0, 0
  refine supp_ADDI hpc64 (by omega) rfl (by decide) mem64 ?_
  intro s65 hpc65 hx13_65 hreg65 mem65
  have hkeep65 : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s65.getReg r = s60.getReg r :=
    fun r h10 h11 h12 h13 =>
      (hreg65 r h13).trans ((hreg64 r h11).trans ((hreg63 r h12).trans ((hreg62 r h10).trans (hreg61 r h10))))
  have hx10_65 : s65.getReg .x10 = BitVec.ofNat 64 (9126805504 + 13312 * g + 168) := by
    rw [(hreg65 .x10 (by decide)).trans ((hreg64 .x10 (by decide)).trans ((hreg63 .x10 (by decide)).trans hx10_62)),
      hx10_61, hx28_60, hx1_60', ← BitVec.ofNat_add, add_ofNat_lit _ 168 (by decide)]
  have hx11_65 : s65.getReg .x11 = 64 := by
    rw [(hreg65 .x11 (by decide)).trans hx11_64, getReg_x0]; decide
  have hx12_65 : s65.getReg .x12 = 0 := by
    rw [(hreg65 .x12 (by decide)).trans ((hreg64 .x12 (by decide)).trans hx12_63), getReg_x0]
    decide
  have hx13_65' : s65.getReg .x13 = 0 := by
    rw [hx13_65, getReg_x0]; decide
  have h10nat : (s65.getReg .x10).toNat = 9126805504 + 13312 * g + 168 := by
    rw [hx10_65, word_toNat_of_lt _ (by omega)]
  -- 65: ECALL comp
  refine supp_comp_at hpc65 (by omega) rfl
    ((hkeep65 .x5 (by decide) (by decide) (by decide) (by decide)).trans
      ((hkeep60 .x5 (by decide) (by decide) (by decide)).trans hx5))
    hx13_65' hx11_65
    (by rw [h10nat]; omega) (by rw [hx12_65]; decide)
    (by rw [h10nat]; omega) (by rw [hx12_65]; decide)
    (Or.inl (by rw [hx12_65]; decide)) mem65 ?_
  intro s66 hpc66 hreg66 mem66
  rw [show c + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 8 = c + 19 by omega]
  exact next s66 hpc66 ((hreg66 .x10).trans hx10_65) ((hreg66 .x11).trans hx11_65)
    ((hreg66 .x12).trans hx12_65) ((hreg66 .x13).trans hx13_65')
    (fun r h1 h2 h3 h10 h11 h12 h13 =>
      (hreg66 r).trans ((hkeep65 r h10 h11 h12 h13).trans (hkeep60 r h1 h2 h3))) mem66

private theorem loopBody_supp {init s : MachineState} {f done rem : Nat} {P : Execution → Prop}
    (inv : LoopInv init s done (rem + 1)) (hpc8 : s.pc = BitVec.ofNat 64 (4096 + 4 * 8))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 7) →
      LoopInv init t (done + 1) rem →
      ∀ pcost ≤ 30, SuppPred f t (fun e => P (e.charge (982 + pcost) 63))) :
    SuppPred (f + 549) s P := by
  refine (?_ : SuppPred (f + 549) s (fun e => P (e.charge 0 0))).mono rfl
    (fun e he => by rwa [charge_zero] at he)
  let idx := (rd (view init) (17179869184 + 8 * done) 64).toNat
  have hidx : idx < 16777216 := inv.idxOk done (by omega)
  have hdone : done + 1 ≤ 16777216 := by have := inv.bound; omega
  -- 8..15
  rw [show f + 549 = (f + 541) + 8 by omega]
  refine loopHead1_supp (c := 0) (o := 0) inv hpc8 ?_
  intro s16 hpc16 hx19_16 hx26_16 hkeep16 mem16
  have hx5_16 : s16.getReg .x5 = 0 := (hkeep16 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x5
  -- 16..35
  rw [show f + 541 = (f + 521) + 20 by omega]
  refine loopHead2_supp (c := 0 + 8) (o := 0) hpc16 hx5_16 hx19_16 hidx hx26_16 mem16 ?_
  intro s36 hpc36 hkeep36 mem36 pcost hpcost
  have hx19_36 : s36.getReg .x19 = BitVec.ofNat 64 idx :=
    (hkeep36 .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hx19_16
  have hx26_36 : s36.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx / 2)) :=
    (hkeep36 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hx26_16
  have hkeepAll36 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x15 ∨ r = .x16 →
      s36.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep36 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans
        (hkeep16 _ (by decide) (by decide) (by decide) (by decide) (by decide))
  -- 36..53
  rw [show f + 521 = (f + 503) + 18 by omega]
  refine loopHead3_supp hpc36 hx19_36 hidx hx26_36
    ((hkeepAll36 .x15 (by simp)).trans inv.x15) hdone mem36 ?_
  intro s54 hpc54 hx15_54 hkeep54 mem54
  have hkeepAll54 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s54.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep54 _ (by decide) (by decide) (by decide)).trans (hkeepAll36 _ (by simp))
  have hx19_54 : s54.getReg .x19 = BitVec.ofNat 64 idx :=
    (hkeep54 .x19 (by decide) (by decide) (by decide)).trans hx19_36
  -- 54..65
  rw [show f + 503 = (f + 491) + 12 by omega]
  refine loopHead4_supp hpc54 ((hkeepAll54 .x5 (by simp)).trans inv.x5)
    ((hkeepAll54 .x28 (by simp)).trans inv.x28) hx19_54 hidx mem54 ?_
  intro s66 hpc66 hx10_66 hx11_66 hx12_66 hx13_66 hkeep66 mem66
  have hkeepAll66 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s66.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep66 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (hkeepAll54 _ (by simp))
  have hx19_66 : s66.getReg .x19 = BitVec.ofNat 64 idx :=
    (hkeep66 .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19_54
  have hx15_66 : s66.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48) :=
    (hkeep66 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15_54
  -- 66..158: hashSeq 31
  rw [show f + 491 = (f + 398) + 3 * 31 by omega]
  refine hashSeq_supp (step10 := 416) 31 hpc66 (by omega) (fun j hj => openExpected_hashSeq hj)
    (by decide) (by decide) ((hkeepAll66 .x5 (by simp)).trans inv.x5) hx13_66 hx11_66
    (by rw [hx10_66, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx10_66, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx12_66]; decide) (by rw [hx12_66]; decide) mem66 ?_
  intro s159 hpc159 hkeep159 mem159
  have hkeepAll159 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s159.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep159 _ (by decide) (by decide)).trans (hkeepAll66 _ (by simp))
  have hx19_159 : s159.getReg .x19 = BitVec.ofNat 64 idx := (hkeep159 .x19 (by decide) (by decide)).trans hx19_66
  have hx15_159 : s159.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * 0) := by
    rw [hkeep159 .x15 (by decide) (by decide), hx15_66]; try congr 1
  have hx13_159 : s159.getReg .x13 = 0 := (hkeep159 .x13 (by decide) (by decide)).trans hx13_66
  have hx11_159 : s159.getReg .x11 = 64 := (hkeep159 .x11 (by decide) (by decide)).trans hx11_66
  -- 159..220: L1
  rw [show f + 398 = (f + 336) + (17 + 3 * 15) by omega]
  refine sublevel_supp (baseIdx := 159) (shift := 1) (maskBits := 5) (sibBase := 0) (dstBase := 1024) (steps := 15) (lev := 0)
    (by rw [hpc159]; try (congr 2; omega)) (by omega) (by omega) (fun j hj => openExpected_sub1 hj)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((hkeepAll159 .x5 (by simp)).trans inv.x5) hx13_159 hx11_159 hx19_159 hidx hx15_159 hdone (by omega) mem159 ?_
  intro s221 hpc221 hx15_221 hkeep221 mem221
  have hkeepAll221 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s221.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep221 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hkeepAll159 _ (by simp))
  have hx19_221 : s221.getReg .x19 = BitVec.ofNat 64 idx :=
    (hkeep221 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19_159
  have hx13_221 : s221.getReg .x13 = 0 :=
    (hkeep221 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13_159
  have hx11_221 : s221.getReg .x11 = 64 :=
    (hkeep221 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11_159
  -- 221..258: L2
  rw [show f + 336 = (f + 298) + (17 + 3 * 7) by omega]
  refine sublevel_supp (baseIdx := 221) (shift := 2) (maskBits := 4) (sibBase := 1024) (dstBase := 1536) (steps := 7) (lev := 1)
    (by rw [hpc221]; try (congr 2; omega)) (by omega) (by omega) (fun j hj => openExpected_sub2 hj)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((hkeepAll221 .x5 (by simp)).trans inv.x5) hx13_221 hx11_221 hx19_221 hidx hx15_221 hdone (by omega) mem221 ?_
  intro s259 hpc259 hx15_259 hkeep259 mem259
  have hkeepAll259 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s259.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep259 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hkeepAll221 _ (by simp))
  have hx19_259 : s259.getReg .x19 = BitVec.ofNat 64 idx :=
    (hkeep259 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19_221
  have hx13_259 : s259.getReg .x13 = 0 :=
    (hkeep259 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13_221
  have hx11_259 : s259.getReg .x11 = 64 :=
    (hkeep259 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11_221
  -- 259..284: L3
  rw [show f + 298 = (f + 272) + (17 + 3 * 3) by omega]
  refine sublevel_supp (baseIdx := 259) (shift := 3) (maskBits := 3) (sibBase := 1536) (dstBase := 1792) (steps := 3) (lev := 2)
    (by rw [hpc259]; try (congr 2; omega)) (by omega) (by omega) (fun j hj => openExpected_sub3 hj)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((hkeepAll259 .x5 (by simp)).trans inv.x5) hx13_259 hx11_259 hx19_259 hidx hx15_259 hdone (by omega) mem259 ?_
  intro s285 hpc285 hx15_285 hkeep285 mem285
  have hkeepAll285 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s285.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep285 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hkeepAll259 _ (by simp))
  have hx19_285 : s285.getReg .x19 = BitVec.ofNat 64 idx :=
    (hkeep285 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19_259
  have hx13_285 : s285.getReg .x13 = 0 :=
    (hkeep285 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13_259
  have hx11_285 : s285.getReg .x11 = 64 :=
    (hkeep285 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11_259
  -- 285..304: L4
  rw [show f + 272 = (f + 252) + (17 + 3 * 1) by omega]
  refine sublevel_supp (baseIdx := 285) (shift := 4) (maskBits := 2) (sibBase := 1792) (dstBase := 1920) (steps := 1) (lev := 3)
    (by rw [hpc285]; try (congr 2; omega)) (by omega) (by omega) (fun j hj => openExpected_sub4 hj)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((hkeepAll285 .x5 (by simp)).trans inv.x5) hx13_285 hx11_285 hx19_285 hidx hx15_285 hdone (by omega) mem285 ?_
  intro s305 hpc305 hx15_305 hkeep305 mem305
  have hkeepAll305 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s305.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep305 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hkeepAll285 _ (by simp))
  have hx19_305 : s305.getReg .x19 = BitVec.ofNat 64 idx :=
    (hkeep305 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19_285
  -- 305..319: L5 emit & x20
  have hpc305' : s305.pc = BitVec.ofNat 64 (4096 + 4 * 305) := by rw [hpc305]; try congr 2
  let slot5 := ((idx / 2 ^ 5) &&& 1) ^^^ 1
  have hsl5 : slot5 < 2 := and_xor1_lt_pow _ 1 (by decide)
  rw [show f + 252 = (f + 247) + 5 by omega]
  refine supp_SRLI hpc305' (by omega) rfl (by decide) mem305 ?_
  intro s306 hpc306 hx1_306 hreg306 mem306
  refine supp_ANDI hpc306 (by omega) rfl (by decide) mem306 ?_
  intro s307 hpc307 hx1_307 hreg307 mem307
  refine supp_XORI hpc307 (by omega) rfl (by decide) mem307 ?_
  intro s308 hpc308 hx1_308 hreg308 mem308
  refine supp_SLLI hpc308 (by omega) rfl (by decide) mem308 ?_
  intro s309 hpc309 hx1_309 hreg309 mem309
  refine supp_ADDI hpc309 (by omega) rfl (by decide) mem309 ?_
  intro s310 hpc310 hx27_310 hreg310 mem310
  have hx27_310' : s310.getReg .x27 = BitVec.ofNat 64 (1920 + 32 * slot5) := by
    have h_srl5 : (idx / 2 ^ 5 &&& 1) ≤ 1 := Nat.and_le_right
    rw [hx27_310, hx1_309, hx1_308, hx1_307, hx1_306, hx19_305,
      word_srli_k idx 5 (by omega) (by decide), word_andi1_lit _ (by omega),
      word_xori1_lit _ (by omega), word_slli_k _ 5 (by omega) (by decide),
      add_ofNat_lit _ 1920 (by decide), Nat.add_comm _ 1920]
    exact congrArg (BitVec.ofNat 64 ∘ (1920 + ·)) (Nat.mul_comm _ 32)
  have hkeep310 : ∀ r, r ≠ .x1 → r ≠ .x27 → s310.getReg r = s305.getReg r := fun r h1 h27 =>
    (hreg310 r h27).trans ((hreg309 r h1).trans ((hreg308 r h1).trans ((hreg307 r h1).trans (hreg306 r h1))))
  have hx15_310 : s310.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * 4) :=
    (hkeep310 .x15 (by decide) (by decide)).trans hx15_305
  rw [show f + 247 = (f + 239) + 8 by omega]
  refine copy4_supp hpc310 (by omega) (fun j hj => by interval_cases j <;> rfl)
    (by decide) (by decide)
    (by rw [hx27_310', word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx27_310', word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx15_310, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx15_310, word_toNat_of_lt _ (by omega)]; omega)
    (Or.inr (by rw [hx15_310, word_toNat_of_lt _ (by omega)]; omega))
    (by decide) (by decide) mem310 ?_
  intro s318 hpc318 hreg318 mem318
  have hpc318' : s318.pc = BitVec.ofNat 64 (4096 + 4 * 318) := by rw [hpc318]; try congr 2
  have hx15_318 : s318.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * 4) :=
    (hreg318 .x15 (by decide)).trans hx15_310
  rw [show f + 239 = (f + 237) + 2 by omega]
  refine supp_ADDI hpc318' (by omega) rfl (by decide) mem318 ?_
  intro s319 hpc319 hx15_319 hreg319 mem319
  have h29_319 : s319.getReg .x29 = BitVec.ofNat 64 16777216 :=
    (hreg319 .x29 (by decide)).trans ((hreg318 .x29 (by decide)).trans
      ((hkeep310 .x29 (by decide) (by decide)).trans ((hkeepAll305 .x29 (by simp)).trans inv.x29)))
  have h19_319 : s319.getReg .x19 = BitVec.ofNat 64 idx :=
    (hreg319 .x19 (by decide)).trans ((hreg318 .x19 (by decide)).trans
      ((hkeep310 .x19 (by decide) (by decide)).trans hx19_305))
  refine supp_ADD hpc319 (by omega) rfl (by decide) mem319 ?_
  intro s320 hpc320 hx20_320 hreg320 mem320
  have hx20_320' : s320.getReg .x20 = BitVec.ofNat 64 (16777216 + idx) := by
    rw [hx20_320, h29_319, h19_319, ← BitVec.ofNat_add]
  have hx15_320 : s320.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * 5) := by
    rw [hreg320 .x15 (by decide), hx15_319, hx15_318, add_ofNat_lit _ 32 (by decide)]; try congr 1
  have hkeep320 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s320.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hreg320 _ (by decide)).trans ((hreg319 _ (by decide)).trans ((hreg318 _ (by decide)).trans
        ((hkeep310 _ (by decide) (by decide)).trans (hkeepAll305 _ (by simp)))))
  -- 320..553: highSib_all_supp 18 6
  rw [show f + 237 = (f + 3) + 13 * 18 by omega]
  refine highSib_all_supp 18 6 rfl le_rfl (by rw [hpc320]; try congr 2) hx20_320' hidx
    ((hkeep320 .x9 (by simp)).trans inv.x9) hx15_320 hdone mem320 ?_
  intro s554 hpc554 hx15_554 hkeep554 mem554
  have hkeepAll554 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s554.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep554 _ (by decide) (by decide) (by decide)).trans (hkeep320 _ (by simp))
  -- 554: ADDI x18, x18, 8
  refine supp_ADDI hpc554 (by omega) rfl (by decide) mem554 ?_
  intro s555 hpc555 hx18_555 hreg555 mem555
  -- 555: ADDI x16, x16, -1
  refine supp_ADDI hpc555 (by omega) rfl (by decide) mem555 ?_
  intro s556 hpc556 hx16_556 hreg556 mem556
  -- 556: JAL x0 -> 7
  refine supp_JAL0 (target := 7) hpc556 (by omega) rfl (by decide) mem556 ?_
  intro s7next hpc7next hreg7next mem7next
  have hrem_bnd : done + (rem + 1) ≤ 16777216 := inv.bound
  have invNext : LoopInv init s7next (done + 1) rem := {
    x5 := (hreg7next .x5).trans ((hreg556 .x5 (by decide)).trans
      ((hreg555 .x5 (by decide)).trans ((hkeepAll554 .x5 (by simp)).trans inv.x5)))
    x9 := (hreg7next .x9).trans ((hreg556 .x9 (by decide)).trans
      ((hreg555 .x9 (by decide)).trans ((hkeepAll554 .x9 (by simp)).trans inv.x9)))
    x28 := (hreg7next .x28).trans ((hreg556 .x28 (by decide)).trans
      ((hreg555 .x28 (by decide)).trans ((hkeepAll554 .x28 (by simp)).trans inv.x28)))
    x25 := (hreg7next .x25).trans ((hreg556 .x25 (by decide)).trans
      ((hreg555 .x25 (by decide)).trans ((hkeepAll554 .x25 (by simp)).trans inv.x25)))
    x29 := (hreg7next .x29).trans ((hreg556 .x29 (by decide)).trans
      ((hreg555 .x29 (by decide)).trans ((hkeepAll554 .x29 (by simp)).trans inv.x29)))
    x18 := by
      rw [hreg7next .x18, hreg556 .x18 (by decide), hx18_555,
        (hkeepAll554 .x18 (by simp)).trans inv.x18, add_ofNat_lit_w _ 8 (by decide), word_toNat_of_lt _ (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    x15 := (hreg7next .x15).trans ((hreg556 .x15 (by decide)).trans
      ((hreg555 .x15 (by decide)).trans hx15_554))
    x16 := by
      rw [hreg7next .x16, hx16_556, hreg555 .x16 (by decide),
        (hkeepAll554 .x16 (by simp)).trans inv.x16]
      exact add_ofNat_neg1 rem (by omega)
    bound := by omega
    idxOk := fun j hj => inv.idxOk j (by omega)
    memIdx := mem7next
  }
  have hcharge : ∀ e : Execution,
      e.charge (0 + 8 + (19 + pcost) + 18 + 19 + 10 * 31 + (24 + 10 * 15) + (24 + 10 * 7) +
        (24 + 10 * 3) + (24 + 10 * 1) + 5 + 8 + 2 + 13 * 18 + 1 + 1 + 1)
        (0 + 1 + 1 + 31 + (1 + 15) + (1 + 7) + (1 + 3) + (1 + 1)) =
      e.charge (982 + pcost) 63 := by
    intro e; rcases e with ⟨ex, st, cy, oc⟩; simp [Execution.charge]; omega
  refine (next s7next hpc7next invNext pcost hpcost).mono rfl (fun e he => by simpa [hcharge] using he)

/-! ### Full opening loop, exit, coin-freedom, and `OpenRuns` -/

private def LoopGoal (totalDone maxC maxO : Nat) (e : Execution) : Prop :=
  e.exit = .success ∧ e.cycles ≤ maxC ∧ e.oracleCalls = maxO ∧
  e.state.getReg .x11 = BitVec.ofNat 64 (784 * totalDone)

private theorem open_loop_supp (rem done extra c o : Nat) {init s : MachineState}
    (hpc7 : s.pc = BitVec.ofNat 64 (4096 + 4 * 7)) (inv : LoopInv init s done rem) :
    SuppPred (5 + 550 * rem + extra) s
      (fun e => LoopGoal (done + rem) (c + 5 + 1013 * rem) (o + 63 * rem) (e.charge c o)) := by
  induction rem generalizing done c o s with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    have hx16z : s.getReg .x16 = s.getReg .x0 := by rw [inv.x16, getReg_x0]; rfl
    rw [show 5 + extra = (extra + 4) + 1 by omega]
    -- 7: BEQ x16, x0, 2200 -> 557
    refine supp_BEQ_true (target := 557) hpc7 (by omega) rfl hx16z (by decide) inv.memIdx ?_
    intro s557 hpc557 hreg557 mem557
    -- 557: SUB x11, x15, x25
    refine supp_SUB hpc557 (by omega) rfl (by decide) mem557 ?_
    intro s558 hpc558 hx11_558 hreg558 mem558
    have hx11_558' : s558.getReg .x11 = BitVec.ofNat 64 (784 * (done + 0)) := by
      rw [hx11_558, hreg557 .x15, inv.x15, hreg557 .x25, inv.x25]
      apply BitVec.eq_of_toNat_eq
      have bnd := inv.bound
      rw [BitVec.toNat_sub, word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega),
        word_toNat_of_lt _ (by omega)]
      omega
    -- 558: ADDI x5, x0, 1
    refine supp_ADDI hpc558 (by omega) rfl (by decide) mem558 ?_
    intro s559 hpc559 hx5_559 hreg559 mem559
    -- 559: ADDI x10, x0, 0
    refine supp_ADDI hpc559 (by omega) rfl (by decide) mem559 ?_
    intro s560 hpc560 hx10_560 hreg560 mem560
    have hx5_560 : s560.getReg .x5 = 1 := by
      rw [hreg560 .x5 (by decide), hx5_559, getReg_x0]; decide
    have hx10_560' : s560.getReg .x10 = 0 := by
      rw [hx10_560, getReg_x0]; decide
    have hx11_560 : s560.getReg .x11 = BitVec.ofNat 64 (784 * (done + 0)) :=
      (hreg560 .x11 (by decide)).trans ((hreg559 .x11 (by decide)).trans hx11_558')
    refine supp_halt_at hpc560 (by omega) rfl hx5_560 hx10_560' ?_
    refine ⟨rfl, by simp [Execution.charge], by simp [Execution.charge], hx11_560⟩
  | succ rem ih =>
    have hne : s.getReg .x16 ≠ s.getReg .x0 := by
      rw [inv.x16, getReg_x0]
      intro e
      have h' := congrArg BitVec.toNat e
      have bnd := inv.bound
      rw [word_toNat_of_lt _ (by omega)] at h'
      change rem + 1 = 0 at h'
      omega
    rw [show 5 + 550 * (rem + 1) + extra = ((5 + 550 * rem + extra) + 549) + 1 by omega]
    -- 7: BEQ not taken -> 8
    refine supp_BEQ_false hpc7 (by omega) rfl hne inv.memIdx ?_
    intro s8 hpc8 hreg8 mem8
    have inv8 : LoopInv init s8 done (rem + 1) := {
      x5 := (hreg8 .x5).trans inv.x5
      x9 := (hreg8 .x9).trans inv.x9
      x28 := (hreg8 .x28).trans inv.x28
      x25 := (hreg8 .x25).trans inv.x25
      x29 := (hreg8 .x29).trans inv.x29
      x18 := (hreg8 .x18).trans inv.x18
      x15 := (hreg8 .x15).trans inv.x15
      x16 := (hreg8 .x16).trans inv.x16
      bound := inv.bound
      idxOk := inv.idxOk
      memIdx := mem8
    }
    refine (loopBody_supp inv8 hpc8 (fun t hpc7t invt pcost hpcost => ?_)).mono rfl (fun e he => he)
    refine (ih (done + 1) (c + 1 + (982 + pcost)) (o + 63) hpc7t invt).mono rfl (fun e ⟨hex, hcyc, hcalls, hreg⟩ => ?_)
    exact ⟨by simpa [charge_charge] using hex,
      by simp only [Execution.charge] at hcyc ⊢; omega,
      by simp only [Execution.charge] at hcalls ⊢; omega,
      by simpa [charge_charge, show done + 1 + rem = done + (rem + 1) by omega] using hreg⟩

theorem open_exec_spec (d : BitVec (8 * Artifact.submission.sizes.trapdoor)) (p : Positions) :
    ∀ e ∈ support (execute openImg (Artifact.submission.steps .opening)
        (Artifact.submission.initialState .opening (d, p)) false),
      e.exit = .success ∧
      e.cycles ≤ 12 + 1013 * p.card ∧
      e.oracleCalls = 63 * p.card ∧
      e.state.getReg .x11 = BitVec.ofNat 64 (784 * p.card) := by
  have hpcard : p.card ≤ 16777216 := positions_card_le p
  have hsteps : 12 + 550 * p.card ≤ Artifact.submission.steps .opening := by
    change 12 + 550 * p.card ≤ 1099511627776; omega
  have hidx : ∀ j, j < p.card →
      (rd (view (Artifact.submission.initialState .opening (d, p))) (17179869184 + 8 * j) 64).toNat < 16777216 := by
    intro j hj
    have hlt : ((p.sort (· ≤ ·))[j]'(by simpa using hj)).val < 16777216 :=
      ((p.sort (· ≤ ·))[j]'(by simpa using hj)).isLt
    change (rd (view (Artifact.submission.initialState .opening (d, p)))
      (Artifact.submission.layout.indices + 8 * j) 64).toNat < 16777216
    rw [opening_init_index d p j hj, word_toNat_of_lt _ (by omega)]
    exact hlt
  have main : SuppPred (5 + 550 * p.card + (Artifact.submission.steps .opening - (12 + 550 * p.card)) + 7)
      (Artifact.submission.initialState .opening (d, p))
      (fun e => LoopGoal (0 + p.card) (7 + 5 + 1013 * p.card) (0 + 63 * p.card) e) :=
    prologue_supp d p hpcard hidx (fun s hpc7 inv => open_loop_supp p.card 0
      (Artifact.submission.steps .opening - (12 + 550 * p.card)) 7 0 hpc7 inv)
  have hfuel : 5 + 550 * p.card + (Artifact.submission.steps .opening - (12 + 550 * p.card)) + 7 =
      Artifact.submission.steps .opening := by omega
  rw [hfuel] at main
  intro e he
  obtain ⟨hex, hcyc, hcalls, hreg⟩ := main e he
  exact ⟨hex, by omega, by simpa using hcalls, by simpa using hreg⟩

private theorem as_open (su : CommitGolf.Submission) (d : su.scheme.Trapdoor) (p : Positions) :
    su.run .opening (d, p) =
      execute (su.image .opening) (su.steps .opening) (su.initialState .opening (d, p)) true := rfl

theorem open_coin_free : C19B.Op.CoinFree := by
  intro d p
  rw [as_open C19B.Op.candidate d p]
  exact C19B.Op.enable_of_success (C19B.Op.candidate.image .opening) (C19B.Op.candidate.steps .opening)
    (C19B.Op.candidate.initialState .opening (d, p))
    (fun e he => (open_exec_spec d p e he).1)

theorem open_runs : OpenRuns Artifact.submission := by
  intro d p result hr
  change result ∈ support (Artifact.submission.run .opening (d, p)) at hr
  rw [open_coin_free d p] at hr
  obtain ⟨hex, hcyc, hcalls, hx11⟩ := open_exec_spec d p result hr
  have hpcard : p.card ≤ 16777216 := positions_card_le p
  have hx11nat : (result.state.getReg .x11).toNat = 784 * p.card := by
    rw [hx11, word_toNat_of_lt _ (by omega)]
  have hsucc : Artifact.submission.openingSucceeded result = true := by
    simp only [Submission.openingSucceeded, hex, beq_self_eq_true, Bool.true_and, decide_eq_true_eq, hx11nat]
    change 784 * p.card ≤ 17179869184; omega
  refine ⟨hex, hsucc, ?_, fun batch => ?_⟩
  · rw [hcalls]
    unfold OPEN_BUDGET
    omega
  · rw [batch, show BATCH = 128 from rfl] at hcyc hx11nat
    refine ⟨by omega, ?_⟩
    rw [readProof_eq_bytesSlice]; simp [hsucc, bytesSlice_length, hx11nat]

end Wave1B
