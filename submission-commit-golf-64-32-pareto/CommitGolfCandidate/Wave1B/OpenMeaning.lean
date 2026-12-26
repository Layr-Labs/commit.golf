import CommitGolfCandidate.Wave1B.OpenExec
import CommitGolfCandidate.Wave1B.OpenCode
import CommitGolfCandidate.Wave1B.Step
import CommitGolfCandidate.Wave1B.Semantics
import CommitGolfCandidate.C20A.Store

/-! # Wave 1B opening semantic proof (`open_meaning`)

Proves `Wave1B.open_meaning : C19B.Op.OpenMeaning` by symbolic deterministic execution of
`Artifact.submission.image .opening` (`evalExec o openImg`) using atomic-`t` 1-step combinators,
showing that the emitted `560 * p.card + 2048` bytes equal `reconstruct (C19B.Op.sparse d) compress π p`. -/

namespace Wave1B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedParent GradedParent.C8 GradedParent.C18Machine
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open GradedTwoPermutation.Sampling.Wave1B
open C19B C20A

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! ### Deterministic `EvalSt` stepping combinators (state-only, cycle-free) -/

private def EvalSt (o : Oracle) (f : Nat) (s : MachineState) (P : MachineState → Prop) : Prop :=
  P (evalExec o openImg f s).state

private theorem getReg_x0 (s : MachineState) : s.getReg .x0 = 0 := rfl
private theorem zero_add64 (x : BitVec 64) : (0 : BitVec 64) + x = x := BitVec.zero_add x
private theorem execInstrBr_setPC (s : MachineState) (dst : Reg) (v w : Word) :
    ((s.setReg dst v).setPC w).pc = w := rfl

private theorem eval_ord {o : Oracle} {f pc : Nat} {s t : MachineState} {ins : Instr}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = ins) (hne : ins ≠ .ECALL)
    (hexc : ordinaryStep s (.base ins) = some t)
    (next : EvalSt o f t P) :
    EvalSt o (f + 1) s P := by
  have hf := fetch_open hpc hlt; rw [hi] at hf
  have htr := traceExec_ord o openImg f hf hne hexc
  have hst : (evalExec o openImg (f + 1) s).state = (evalExec o openImg f t).state := by
    rw [evalExec_eq_traceExec_fst, htr, evalExec_eq_traceExec_fst]; rfl
  unfold EvalSt; rw [hst]; exact next

private theorem eval_plain {o : Oracle} {f pc : Nat} {s : MachineState} {ins : Instr}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = ins) (hp : isPlain ins = true) (hm : memAccess s ins = none)
    (next : EvalSt o f (execInstrBr s ins) P) :
    EvalSt o (f + 1) s P :=
  eval_ord hpc hlt hi (by cases ins <;> simp_all [isPlain])
    (step_nonMem s ins hp hm) next

private theorem eval_plain_next {o : Oracle} {f pc : Nat} {s : MachineState} {ins : Instr}
    {dst : Reg} {v : Word} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = ins) (hp : isPlain ins = true) (hm : memAccess s ins = none)
    (hdst : dst ≠ .x0)
    (hexc : execInstrBr s ins = (s.setReg dst v).setPC (s.pc + 4))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = v → (∀ r, r ≠ dst → t.getReg r = s.getReg r) →
      view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain hpc hlt hi hp hm (by
    rw [hexc]
    refine next _ (by change s.pc + 4 = _; rw [hpc, pc_add4]) ?_ ?_ (by cases dst <;> rfl)
    · simp [MachineState.setPC, MachineState.getReg, MachineState.setReg, hdst]
    · intro r hr; exact MachineState.getReg_setReg_ne _ _ _ _ hr.symm)

private theorem eval_ADDI {o : Oracle} {f pc : Nat} {s : MachineState} {dst rs : Reg} {imm : BitVec 12}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .ADDI dst rs imm) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs + signExtend12 imm →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem eval_ADD {o : Oracle} {f pc : Nat} {s : MachineState} {dst r1 r2 : Reg}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .ADD dst r1 r2) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg r1 + s.getReg r2 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem eval_SUB {o : Oracle} {f pc : Nat} {s : MachineState} {dst r1 r2 : Reg}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .SUB dst r1 r2) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg r1 - s.getReg r2 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem eval_XOR {o : Oracle} {f pc : Nat} {s : MachineState} {dst r1 r2 : Reg}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .XOR dst r1 r2) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg r1 ^^^ s.getReg r2 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem eval_XORI {o : Oracle} {f pc : Nat} {s : MachineState} {dst rs : Reg} {imm : BitVec 12}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .XORI dst rs imm) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs ^^^ signExtend12 imm →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem eval_ANDI {o : Oracle} {f pc : Nat} {s : MachineState} {dst rs : Reg} {imm : BitVec 12}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .ANDI dst rs imm) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs &&& signExtend12 imm →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem eval_SLLI {o : Oracle} {f pc : Nat} {s : MachineState} {dst rs : Reg} {sh : BitVec 6}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .SLLI dst rs sh) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs <<< sh.toNat →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem eval_SRLI {o : Oracle} {f pc : Nat} {s : MachineState} {dst rs : Reg} {sh : BitVec 6}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .SRLI dst rs sh) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs >>> sh.toNat →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem eval_LUI {o : Oracle} {f pc : Nat} {s : MachineState} {dst : Reg} {imm : BitVec 20}
    {v : Word} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .LUI dst imm) (hdst : dst ≠ .x0)
    (hv : (imm.zeroExtend 32 <<< 12).signExtend 64 = v)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = v → (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst (by subst hv; rfl) next

private theorem eval_LD {o : Oracle} {f pc : Nat} {s : MachineState} {dst rs : Reg} {u : BitVec 12}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .LD dst rs u) (hdst : dst ≠ .x0)
    (hal : (s.getReg rs + signExtend12 u).toNat % 8 = 0)
    (hhi : (s.getReg rs + signExtend12 u).toNat + 8 ≤ 68719476736)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = rd (view s) (s.getReg rs + signExtend12 u).toNat 64 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_ord hpc hlt hi (by intro h; nomatch h) (step_LD s dst rs u hal hhi)
    (next _ (by rw [exec_LD_pc, hpc, pc_add4])
      (exec_LD_getReg_self s dst rs u hdst hal hhi)
      (fun r hr => exec_LD_getReg_ne s dst rs r u hr)
      (exec_LD_view s dst rs u))

private theorem eval_SD {o : Oracle} {f pc : Nat} {s : MachineState} {base val : Reg} {u : BitVec 12}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .SD base val u)
    (hal : (s.getReg base + signExtend12 u).toNat % 8 = 0)
    (hhi : (s.getReg base + signExtend12 u).toNat + 8 ≤ 68719476736)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) →
      view t = put (view s) (s.getReg base + signExtend12 u).toNat (s.getReg val) →
      EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_ord hpc hlt hi (by intro h; nomatch h) (step_SD s base val u hal hhi)
    (next _ (by rw [exec_SD_pc, hpc, pc_add4])
      (fun r => exec_SD_getReg s base val u r)
      (exec_SD_view s base val u hal hhi))

private theorem eval_BEQ_true {o : Oracle} {f pc : Nat} {s : MachineState} {r1 r2 : Reg}
    {imm : BitVec 13} {target : Nat} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .BEQ r1 r2 imm)
    (heq : s.getReg r1 = s.getReg r2)
    (ht : BitVec.ofNat 64 (4096 + 4 * pc) + imm.signExtend 64 = BitVec.ofNat 64 (4096 + 4 * target))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * target) →
      (∀ r, t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P := by
  have hexc : execInstrBr s (.BEQ r1 r2 imm) = s.setPC (BitVec.ofNat 64 (4096 + 4 * target)) := by
    simp only [execInstrBr, heq, beq_self_eq_true, ite_true, hpc]
    change s.setPC (BitVec.ofNat 64 (4096 + 4 * pc) + imm.signExtend 64) = _
    rw [ht]
  exact eval_plain hpc hlt hi rfl rfl (by
    rw [hexc]; exact next _ rfl (fun _ => rfl) rfl)

private theorem eval_BEQ_false {o : Oracle} {f pc : Nat} {s : MachineState} {r1 r2 : Reg}
    {imm : BitVec 13} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .BEQ r1 r2 imm)
    (hne : s.getReg r1 ≠ s.getReg r2)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P := by
  have hbeq : (s.getReg r1 == s.getReg r2) = false := beq_false_of_ne hne
  have hexc : execInstrBr s (.BEQ r1 r2 imm) = s.setPC (s.pc + 4) := by
    simp only [execInstrBr, hbeq, Bool.false_eq_true, ite_false]
  exact eval_plain hpc hlt hi rfl rfl (by
    rw [hexc]; exact next _ (by change s.pc + 4 = _; rw [hpc, pc_add4]) (fun _ => rfl) rfl)

private theorem eval_JAL0 {o : Oracle} {f pc : Nat} {s : MachineState} {imm : BitVec 21}
    {target : Nat} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .JAL .x0 imm)
    (ht : BitVec.ofNat 64 (4096 + 4 * pc) + imm.signExtend 64 = BitVec.ofNat 64 (4096 + 4 * target))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * target) →
      (∀ r, t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P := by
  have hexc : execInstrBr s (.JAL .x0 imm) = (s.setReg .x0 (s.pc + 4)).setPC (BitVec.ofNat 64 (4096 + 4 * target)) := by
    simp only [execInstrBr, hpc]
    change (s.setReg .x0 _).setPC (BitVec.ofNat 64 (4096 + 4 * pc) + imm.signExtend 64) = _
    rw [ht]
  exact eval_plain hpc hlt hi rfl rfl (by
    rw [hexc]
    refine next _ rfl (fun r => ?_) rfl
    by_cases hr : r = .x0
    · subst r; rfl
    · exact MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr h.symm))

private theorem eval_comp {o : Oracle} {f pc : Nat} {s : MachineState} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .ECALL) (ht0 : s.getReg .x5 = 0)
    (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (ha0 : (s.getReg .x10).toNat % 8 = 0) (ha2 : (s.getReg .x12).toNat % 8 = 0)
    (hb0 : (s.getReg .x10).toNat + 64 ≤ 68719476736)
    (hb2 : (s.getReg .x12).toNat + 32 ≤ 68719476736)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) →
      view t = put (view s) (s.getReg .x12).toNat (o.compression (rd (view s) (s.getReg .x10).toNat 512)) →
      EvalSt o f t P) :
    EvalSt o (f + 1) s P := by
  have hf := fetch_open hpc hlt; rw [hi] at hf
  have hq := oracleInput_comp s hk hlen ha0 ha2 hb0 hb2
  have htr := traceExec_oracle o openImg f hf ht0 hq
  have hst : (evalExec o openImg (f + 1) s).state =
      (evalExec o openImg f (writeOracleAnswer s (s.getReg .x12)
        (.inl (rd (view s) (s.getReg .x10).toNat 512))
        (o.answer (m := Id) (.inl (rd (view s) (s.getReg .x10).toNat 512))))).state := by
    rw [evalExec_eq_traceExec_fst, htr, evalExec_eq_traceExec_fst]; rfl
  unfold EvalSt; rw [hst]
  exact next _
    (by rw [writeOracleAnswer_pc, hpc, pc_add4])
    (fun r => writeOracleAnswer_getReg _ _ _ _ r)
    (view_writeOracleAnswer_comp s (s.getReg .x12) _ _ hb2)

private theorem eval_invPerm {o : Oracle} {f pc : Nat} {s : MachineState} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .ECALL) (ht0 : s.getReg .x5 = 0)
    (hk : s.getReg .x13 = 2) (hlen : s.getReg .x11 = 200)
    (ha0 : (s.getReg .x10).toNat % 8 = 0) (ha2 : (s.getReg .x12).toNat % 8 = 0)
    (hb0 : (s.getReg .x10).toNat + 200 ≤ 68719476736)
    (hb2 : (s.getReg .x12).toNat + 200 ≤ 68719476736)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) →
      view t = put (view s) (s.getReg .x12).toNat
        ((BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation).inverse (rd (view s) (s.getReg .x10).toNat 1600)) →
      EvalSt o f t P) :
    EvalSt o (f + 1) s P := by
  have hf := fetch_open hpc hlt; rw [hi] at hf
  have hq := oracleInput_invPerm s hk hlen ha0 ha2 hb0 hb2
  have htr := traceExec_oracle o openImg f hf ht0 hq
  have hst : (evalExec o openImg (f + 1) s).state =
      (evalExec o openImg f (writeOracleAnswer s (s.getReg .x12)
        (.inr (.inr (rd (view s) (s.getReg .x10).toNat 1600)))
        (o.answer (m := Id) (.inr (.inr (rd (view s) (s.getReg .x10).toNat 1600)))))).state := by
    rw [evalExec_eq_traceExec_fst, htr, evalExec_eq_traceExec_fst]; rfl
  unfold EvalSt; rw [hst]
  exact next _
    (by rw [writeOracleAnswer_pc, hpc, pc_add4])
    (fun r => writeOracleAnswer_getReg _ _ _ _ r)
    (view_writeOracleAnswer_inv s (s.getReg .x12) _ _ hb2)

private theorem eval_halt {o : Oracle} {f pc : Nat} {s : MachineState} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .ECALL) (ht0 : s.getReg .x5 = 1) (hp : P s) :
    EvalSt o (f + 1) s P := by
  have hf := fetch_open hpc hlt; rw [hi] at hf
  have htr := traceExec_halt o openImg f hf ht0
  have hst : (evalExec o openImg (f + 1) s).state = s := by
    rw [evalExec_eq_traceExec_fst, htr]
  unfold EvalSt; rw [hst]; exact hp

/-! ### Bit-level & memory-copy lemmas -/

private theorem rd_congr {m₁ m₂ : Mem} (a w : Nat)
    (hm : ∀ k, 8 * a ≤ k → k < 8 * a + w → m₁ k = m₂ k) :
    rd m₁ a w = rd m₂ a w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_rd _ _ hj, bit_rd _ _ hj]
  exact hm _ (by omega) (by omega)

private theorem rd_put_concat64_2 (m : Mem) (src dst : Nat)
    (hdis : 8 * dst + 128 ≤ 8 * src ∨ 8 * src + 128 ≤ 8 * dst) :
    let m1 := put m dst (rd m src 64)
    let m2 := put m1 (dst + 8) (rd m1 (src + 8) 64)
    rd m2 dst 128 = rd m src 128 := by
  intro m1 m2
  have hfar1 : rd m1 (src + 8) 64 = rd m (src + 8) 64 := far m (rd m src 64) (by omega)
  have hlo : rd m2 dst 64 = rd m src 64 := by
    change rd (put m1 (dst + 8) (rd m1 (src + 8) 64)) dst 64 = _
    rw [far m1 (rd m1 (src + 8) 64) (by omega), selfRead]
  have hhi : rd m2 (dst + 8) 64 = rd m (src + 8) 64 := by
    change rd (put m1 (dst + 8) (rd m1 (src + 8) 64)) (dst + 8) 64 = _
    rw [selfRead, hfar1]
  rw [concatRead m2 dst 8 64, hhi, hlo, ← concatRead m src 8 64]

private theorem rd_put_concat64_4 (m : Mem) (src dst : Nat)
    (hdis : dst + 32 ≤ src ∨ src + 32 ≤ dst) :
    let m1 := put m dst (rd m src 64)
    let m2 := put m1 (dst + 8) (rd m1 (src + 8) 64)
    let m3 := put m2 (dst + 16) (rd m2 (src + 16) 64)
    let m4 := put m3 (dst + 24) (rd m3 (src + 24) 64)
    rd m4 dst 256 = rd m src 256 := by
  intro m1 m2 m3 m4
  have hs1 : rd m1 (src + 8) 64 = rd m (src + 8) 64 := far m _ (by omega)
  have hs2 : rd m2 (src + 16) 64 = rd m (src + 16) 64 := by
    change rd (put m1 (dst + 8) _) (src + 16) 64 = _
    rw [far m1 _ (by omega), far m _ (by omega)]
  have hs3 : rd m3 (src + 24) 64 = rd m (src + 24) 64 := by
    change rd (put m2 (dst + 16) _) (src + 24) 64 = _
    rw [far m2 _ (by omega), far m1 _ (by omega), far m _ (by omega)]
  have hd0 : rd m4 dst 64 = rd m src 64 := by
    change rd (put m3 (dst + 24) _) dst 64 = _
    rw [far m3 _ (by omega), far m2 _ (by omega), far m1 _ (by omega), selfRead]
  have hd1 : rd m4 (dst + 8) 64 = rd m (src + 8) 64 := by
    change rd (put m3 (dst + 24) _) (dst + 8) 64 = _
    rw [far m3 _ (by omega), far m2 _ (by omega), selfRead, hs1]
  have hd2 : rd m4 (dst + 16) 64 = rd m (src + 16) 64 := by
    change rd (put m3 (dst + 24) _) (dst + 16) 64 = _
    rw [far m3 _ (by omega), selfRead, hs2]
  have hd3 : rd m4 (dst + 24) 64 = rd m (src + 24) 64 := by
    change rd (put m3 (dst + 24) _) (dst + 24) 64 = _
    rw [selfRead, hs3]
  rw [concatRead m4 dst 24 64, hd3, concatRead m4 dst 16 64, hd2,
    concatRead m4 dst 8 64, hd1, hd0,
    ← concatRead m src 8 64, ← concatRead m src 16 64, ← concatRead m src 24 64]

private theorem even_add_xor1 (E a : Nat) (hE : E % 2 = 0) : (E + a) ^^^ 1 = E + (a ^^^ 1) := by
  rcases Nat.even_or_odd a with ha | ha
  · have ha0 : a % 2 = 0 := Nat.even_iff.mp ha
    rw [Nat.xor_one_of_even (Nat.even_iff.mpr (by omega)), Nat.xor_one_of_even ha]; omega
  · have ha1 : a % 2 = 1 := Nat.odd_iff.mp ha
    rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega)), Nat.xor_one_of_odd ha]; omega

private theorem getByte_eq_rd8 (s : MachineState) (a : Nat) (ha : a + 1 ≤ 68719476736) :
    s.getByte (BitVec.ofNat 64 a) = rd (view s) a 8 := by
  have hr := GradedParent.read_buffer_byte s a 1 0 (by decide)
  rw [read_view s a 1 ha, show a + 0 = a by omega] at hr
  change (BitVec.extractLsb' 0 8 (rd (view s) a 8)) = _ at hr
  rw [BitVec.extractLsb'_eq_self] at hr
  exact hr.symm

private theorem bytesSlice_congr_view {s t : MachineState} {base count : Nat}
    (hb : base + count ≤ 68719476736)
    (hview : ∀ k, 8 * base ≤ k → k < 8 * (base + count) → view s k = view t k) :
    bytesSlice s base count = bytesSlice t base count := by
  apply List.ext_getElem
  · simp [bytesSlice_length]
  · intro j hj₁ hj₂
    have hj : j < count := by simpa [bytesSlice_length] using hj₁
    simp only [bytesSlice, List.getElem_map, List.getElem_range]
    rw [getByte_eq_rd8 s _ (by omega), getByte_eq_rd8 t _ (by omega)]
    exact rd_congr _ _ (fun k hk1 hk2 => hview k (by omega) (by omega))

private theorem bytesSlice_tail_eq (s : MachineState) (base : Nat) (f : Nat → Digest) :
    ∀ n, (∀ h < n, bytesSlice s (base + 32 * h) 32 = digestBytes (f h)) →
      bytesSlice s base (32 * n) = (List.range n).flatMap fun h => digestBytes (f h)
  | 0, _ => by simp [bytesSlice]
  | n + 1, hf => by
    rw [show 32 * (n + 1) = 32 * n + 32 by omega, bytesSlice_append,
      bytesSlice_tail_eq s base f n (fun h hh => hf h (by omega)),
      List.range_succ, List.flatMap_append, List.flatMap_singleton, hf n (by omega)]

private theorem bytesSlice_record_eq (s : MachineState) (base : Nat) (sal : BitVec 128)
    (f : Nat → Digest)
    (hs : bytesSlice s base 16 = GradedTwoPermutation.Sampling.Wave1B.saltBytes sal)
    (hf : ∀ h < 17, bytesSlice s (base + 16 + 32 * h) 32 = digestBytes (f h)) :
    bytesSlice s base 560 =
      GradedTwoPermutation.Sampling.Wave1B.saltBytes sal ++ (List.range 17).flatMap fun h => digestBytes (f h) := by
  rw [show (560 : Nat) = 16 + 32 * 17 by omega, bytesSlice_append, hs,
    bytesSlice_tail_eq s (base + 16) f 17 hf]

/-! ### Reusable block evaluators (`eval_copy1`, `eval_copy4`, `eval_hashSeq`, `eval_sublevel`, `eval_highSib`) -/

private theorem eval_copy1 {o : Oracle} {f pc : Nat} {s : MachineState}
    {dstBase srcReg : Reg} {srcOff dstOff : Nat} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 1 < 2006)
    (hld : openExpected pc = .LD .x1 srcReg (BitVec.ofNat 12 srcOff))
    (hsd : openExpected (pc + 1) = .SD dstBase .x1 (BitVec.ofNat 12 dstOff))
    (hsrcOff : srcOff < 2048) (hdstOff : dstOff < 2048)
    (ha_s : ((s.getReg srcReg).toNat + srcOff) % 8 = 0)
    (hb_s : (s.getReg srcReg).toNat + srcOff + 8 ≤ 68719476736)
    (ha_d : ((s.getReg dstBase).toNat + dstOff) % 8 = 0)
    (hb_d : (s.getReg dstBase).toNat + dstOff + 8 ≤ 68719476736)
    (hdst_ne : dstBase ≠ .x1)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 2)) →
      (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) →
      view t = put (view s) ((s.getReg dstBase).toNat + dstOff)
        (rd (view s) ((s.getReg srcReg).toNat + srcOff) 64) →
      EvalSt o f t P) :
    EvalSt o (f + 2) s P := by
  have addS : (s.getReg srcReg + signExtend12 (BitVec.ofNat 12 srcOff)).toNat =
      (s.getReg srcReg).toNat + srcOff := by
    rw [add_ofNat_small_w _ srcOff hsrcOff, word_toNat_of_lt _ (by omega)]
  refine eval_LD hpc (by omega) hld (by decide) (by rw [addS]; exact ha_s) (by rw [addS]; exact hb_s) ?_
  intro s1 hpc1 hx1 hreg1 hv1
  have hd1 : s1.getReg dstBase = s.getReg dstBase := hreg1 dstBase hdst_ne
  have addD : (s1.getReg dstBase + signExtend12 (BitVec.ofNat 12 dstOff)).toNat =
      (s.getReg dstBase).toNat + dstOff := by
    rw [hd1, add_ofNat_small_w _ dstOff hdstOff, word_toNat_of_lt _ (by omega)]
  refine eval_SD hpc1 (by omega) hsd (by rw [addD]; exact ha_d) (by rw [addD]; exact hb_d) ?_
  intro s2 hpc2 hreg2 hv2
  refine next s2 (by rw [hpc2]; try (congr 2; omega)) (fun r hr => (hreg2 r).trans (hreg1 r hr)) ?_
  rw [hv2, addD, hx1, addS, hv1]

private theorem eval_copy4 {o : Oracle} {f pc : Nat} {s : MachineState}
    {dstBase srcReg : Reg} {srcOff dstOff : Nat} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 8 ≤ 2006)
    (hcode : ∀ j < 8, openExpected (pc + j) = copy4Expected dstBase srcReg srcOff dstOff j)
    (hsrcOff : srcOff + 24 < 2048) (hdstOff : dstOff + 24 < 2048)
    (ha_s : ((s.getReg srcReg).toNat + srcOff) % 8 = 0)
    (hb_s : (s.getReg srcReg).toNat + srcOff + 32 ≤ 68719476736)
    (ha_d : ((s.getReg dstBase).toNat + dstOff) % 8 = 0)
    (hb_d : (s.getReg dstBase).toNat + dstOff + 32 ≤ 68719476736)
    (hdis : (s.getReg dstBase).toNat + dstOff + 32 ≤ (s.getReg srcReg).toNat + srcOff ∨
      (s.getReg srcReg).toNat + srcOff + 32 ≤ (s.getReg dstBase).toNat + dstOff)
    (hsrc_ne : srcReg ≠ .x1) (hdst_ne : dstBase ≠ .x1)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 8)) →
      (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) →
      (∀ k, k < 8 * ((s.getReg dstBase).toNat + dstOff) ∨
        8 * ((s.getReg dstBase).toNat + dstOff + 32) ≤ k → view t k = view s k) →
      rd (view t) ((s.getReg dstBase).toNat + dstOff) 256 =
        rd (view s) ((s.getReg srcReg).toNat + srcOff) 256 →
      EvalSt o f t P) :
    EvalSt o (f + 8) s P := by
  refine eval_copy1 hpc (by omega) (hcode 0 (by omega)) (hcode 1 (by omega))
    (by omega) (by omega) ha_s (by omega) ha_d (by omega) hdst_ne ?_
  intro t1 hpc1 hreg1 hv1
  have hs1 := hreg1 srcReg hsrc_ne; have hd1 := hreg1 dstBase hdst_ne
  refine eval_copy1 hpc1 (by omega) (hcode 2 (by omega)) (hcode 3 (by omega))
    (by omega) (by omega) (by rw [hs1]; omega) (by rw [hs1]; omega)
    (by rw [hd1]; omega) (by rw [hd1]; omega) hdst_ne ?_
  intro t2 hpc2 hreg2 hv2
  have hs2 := (hreg2 srcReg hsrc_ne).trans hs1; have hd2 := (hreg2 dstBase hdst_ne).trans hd1
  refine eval_copy1 hpc2 (by omega) (hcode 4 (by omega)) (hcode 5 (by omega))
    (by omega) (by omega) (by rw [hs2]; omega) (by rw [hs2]; omega)
    (by rw [hd2]; omega) (by rw [hd2]; omega) hdst_ne ?_
  intro t3 hpc3 hreg3 hv3
  have hs3 := (hreg3 srcReg hsrc_ne).trans hs2; have hd3 := (hreg3 dstBase hdst_ne).trans hd2
  refine eval_copy1 hpc3 (by omega) (hcode 6 (by omega)) (hcode 7 (by omega))
    (by omega) (by omega) (by rw [hs3]; omega) (by rw [hs3]; omega)
    (by rw [hd3]; omega) (by rw [hd3]; omega) hdst_ne ?_
  intro t4 hpc4 hreg4 hv4
  have hv4' : view t4 =
      let m1 := put (view s) ((s.getReg dstBase).toNat + dstOff)
        (rd (view s) ((s.getReg srcReg).toNat + srcOff) 64)
      let m2 := put m1 ((s.getReg dstBase).toNat + dstOff + 8)
        (rd m1 ((s.getReg srcReg).toNat + srcOff + 8) 64)
      let m3 := put m2 ((s.getReg dstBase).toNat + dstOff + 16)
        (rd m2 ((s.getReg srcReg).toNat + srcOff + 16) 64)
      put m3 ((s.getReg dstBase).toNat + dstOff + 24)
        (rd m3 ((s.getReg srcReg).toNat + srcOff + 24) 64) := by
    rw [hv4, hd3, hs3, hv3, hd2, hs2, hv2, hd1, hs1, hv1]
    simp only [Nat.add_assoc]
  refine next t4 (by rw [hpc4]; try (congr 2; omega))
    (fun r hr => (hreg4 r hr).trans ((hreg3 r hr).trans ((hreg2 r hr).trans (hreg1 r hr)))) ?_ ?_
  · intro k hk
    rw [hv4']; unfold put
    simp only [show ¬(8 * ((s.getReg dstBase).toNat + dstOff + 24) ≤ k ∧
        k < 8 * ((s.getReg dstBase).toNat + dstOff + 24) + 64) by omega,
      show ¬(8 * ((s.getReg dstBase).toNat + dstOff + 16) ≤ k ∧
        k < 8 * ((s.getReg dstBase).toNat + dstOff + 16) + 64) by omega,
      show ¬(8 * ((s.getReg dstBase).toNat + dstOff + 8) ≤ k ∧
        k < 8 * ((s.getReg dstBase).toNat + dstOff + 8) + 64) by omega,
      show ¬(8 * ((s.getReg dstBase).toNat + dstOff) ≤ k ∧
        k < 8 * ((s.getReg dstBase).toNat + dstOff) + 64) by omega, ite_false]
  · rw [hv4']
    exact rd_put_concat64_4 (view s) ((s.getReg srcReg).toNat + srcOff)
      ((s.getReg dstBase).toNat + dstOff) hdis

private theorem eval_hashStep {o : Oracle} {f pc : Nat} {s : MachineState} {step10 : Nat}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 3 ≤ 2006)
    (hc0 : openExpected pc = .ADDI .x10 .x10 (BitVec.ofNat 12 step10))
    (hc1 : openExpected (pc + 1) = .ADDI .x12 .x12 32)
    (hc2 : openExpected (pc + 2) = .ECALL)
    (hstep : step10 < 2048) (hst8 : step10 % 8 = 0)
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (ha0 : (s.getReg .x10).toNat % 8 = 0) (hb0 : (s.getReg .x10).toNat + step10 + 64 ≤ 68719476736)
    (ha2 : (s.getReg .x12).toNat % 8 = 0) (hb2 : (s.getReg .x12).toNat + 64 ≤ 68719476736)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 3)) →
      t.getReg .x10 = BitVec.ofNat 64 ((s.getReg .x10).toNat + step10) →
      t.getReg .x12 = BitVec.ofNat 64 ((s.getReg .x12).toNat + 32) →
      (∀ r, r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) →
      view t = put (view s) ((s.getReg .x12).toNat + 32)
        (o.compression (rd (view s) ((s.getReg .x10).toNat + step10) 512)) →
      EvalSt o f t P) :
    EvalSt o (f + 3) s P := by
  refine eval_ADDI hpc (by omega) hc0 (by decide) ?_
  intro s1 hpc1 hx10_1 hreg1 hv1
  have hx10_1' : s1.getReg .x10 = BitVec.ofNat 64 ((s.getReg .x10).toNat + step10) := by
    rw [hx10_1, add_ofNat_small_w _ step10 hstep]
  refine eval_ADDI hpc1 (by omega) hc1 (by decide) ?_
  intro s2 hpc2 hx12_2 hreg2 hv2
  have hx12_2' : s2.getReg .x12 = BitVec.ofNat 64 ((s.getReg .x12).toNat + 32) := by
    rw [hx12_2, hreg1 .x12 (by decide), add_ofNat_lit_w _ 32 (by decide)]
  have hx10_2 : s2.getReg .x10 = BitVec.ofNat 64 ((s.getReg .x10).toNat + step10) :=
    (hreg2 .x10 (by decide)).trans hx10_1'
  have hx5_2 : s2.getReg .x5 = 0 := (hreg2 .x5 (by decide)).trans ((hreg1 .x5 (by decide)).trans ht0)
  have hx13_2 : s2.getReg .x13 = 0 := (hreg2 .x13 (by decide)).trans ((hreg1 .x13 (by decide)).trans hk)
  have hx11_2 : s2.getReg .x11 = 64 := (hreg2 .x11 (by decide)).trans ((hreg1 .x11 (by decide)).trans hlen)
  have hx10_nat : (s2.getReg .x10).toNat = (s.getReg .x10).toNat + step10 := by
    rw [hx10_2, word_toNat_of_lt _ (by omega)]
  have hx12_nat : (s2.getReg .x12).toNat = (s.getReg .x12).toNat + 32 := by
    rw [hx12_2', word_toNat_of_lt _ (by omega)]
  refine eval_comp hpc2 (by omega) hc2 hx5_2 hx13_2 hx11_2
    (by rw [hx10_nat]; omega) (by rw [hx12_nat]; omega)
    (by rw [hx10_nat]; omega) (by rw [hx12_nat]; omega) ?_
  intro s3 hpc3 hreg3 hv3
  refine next s3 (by rw [hpc3]; try (congr 2; omega)) ((hreg3 .x10).trans hx10_2) ((hreg3 .x12).trans hx12_2')
    (fun r hr10 hr12 => (hreg3 r).trans ((hreg2 r hr12).trans (hreg1 r hr10))) ?_
  rw [hv3, hv2, hv1, hx12_nat, hx10_nat]

private theorem eval_hashSeq (n : Nat) {o : Oracle} {f pc step10 a0 d0 : Nat} {s : MachineState}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 3 * n ≤ 2006)
    (hcode : ∀ j < 3 * n, openExpected (pc + j) = match j % 3 with
      | 0 => .ADDI .x10 .x10 (BitVec.ofNat 12 step10)
      | 1 => .ADDI .x12 .x12 32
      | _ => .ECALL)
    (hstep : step10 < 2048) (hst8 : step10 % 8 = 0)
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a0) (hx12 : s.getReg .x12 = BitVec.ofNat 64 d0)
    (ha0 : a0 % 8 = 0) (hb0 : a0 + step10 * n + 64 ≤ 68719476736)
    (ha2 : d0 % 8 = 0) (hb2 : d0 + 32 * (n + 1) ≤ 68719476736)
    (hdis : d0 + 32 * (n + 1) ≤ a0 + step10 ∨ a0 + step10 * n + 64 ≤ d0 + 32)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 3 * n)) →
      (∀ r, r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) →
      (∀ k, k < 8 * (d0 + 32) ∨ 8 * (d0 + 32 * (n + 1)) ≤ k → view t k = view s k) →
      (∀ j < n, rd (view t) (d0 + 32 * (j + 1)) 256 =
        o.compression (rd (view s) (a0 + step10 * (j + 1)) 512)) →
      EvalSt o f t P) :
    EvalSt o (f + 3 * n) s P := by
  induction n generalizing pc a0 d0 s with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at hpc ⊢
    exact next s hpc (fun _ _ _ => rfl) (fun _ _ => rfl) (fun j hj => by omega)
  | succ k ih =>
    rw [show f + 3 * (k + 1) = (f + 3 * k) + 3 by omega]
    have ha0s : (s.getReg .x10).toNat = a0 := by rw [hx10, word_toNat_of_lt _ (by omega)]
    have hd0s : (s.getReg .x12).toNat = d0 := by rw [hx12, word_toNat_of_lt _ (by omega)]
    have hmul : step10 * 1 ≤ step10 * (k + 1) := Nat.mul_le_mul_left step10 (by omega)
    refine eval_hashStep hpc (by omega) (hcode 0 (by omega)) (hcode 1 (by omega)) (hcode 2 (by omega))
      hstep hst8 ht0 hk hlen (by rw [ha0s]; exact ha0) (by rw [ha0s]; omega)
      (by rw [hd0s]; exact ha2) (by rw [hd0s]; omega) ?_
    intro t1 hpc1 hx10_1 hx12_1 hreg1 hv1
    rw [ha0s] at hx10_1 hv1
    rw [hd0s] at hx12_1 hv1
    have hms : step10 * (k + 1) = step10 * k + step10 := Nat.mul_succ step10 k
    have h32s : 32 * (k + 1 + 1) = 32 + 32 * (k + 1) := by omega
    have hb0' : a0 + step10 + step10 * k + 64 ≤ 68719476736 := by omega
    have hdis' : d0 + 32 + 32 * (k + 1) ≤ a0 + step10 + step10 ∨
        a0 + step10 + step10 * k + 64 ≤ d0 + 32 + 32 := by
      rcases hdis with hd | hd
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    refine ih hpc1 (by omega) (fun j hj => by
        rw [show pc + 3 + j = pc + (3 + j) by omega, hcode (3 + j) (by omega), Nat.add_mod_left])
      ((hreg1 .x5 (by decide) (by decide)).trans ht0)
      ((hreg1 .x13 (by decide) (by decide)).trans hk)
      ((hreg1 .x11 (by decide) (by decide)).trans hlen)
      hx10_1 hx12_1 (by omega) hb0' (by omega) (by omega) hdis' ?_
    intro t2 hpc2 hreg2 hview2 hvals2
    refine next t2 (by rw [hpc2]; congr 2; omega)
      (fun r hr10 hr12 => (hreg2 r hr10 hr12).trans (hreg1 r hr10 hr12)) ?_ ?_
    · have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
      intro b hb
      have hb' := hview2 b (by omega)
      rw [hb', hv1, put]
      exact ite_eq_right (fun h => by rw [hdim] at h; omega)
    · have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
      intro j hj
      cases j with
      | zero =>
        simp only [Nat.zero_add, Nat.mul_one]
        have hc : rd (view t2) (d0 + 32) 256 = rd (view t1) (d0 + 32) 256 :=
          rd_congr _ _ (fun b hb1 hb2 => hview2 b (by omega))
        rw [hc, hv1]; erw [selfRead]
      | succ j' =>
        have hvj := hvals2 j' (by omega)
        have hmul2 : step10 * (j' + 1 + 1) = step10 + step10 * (j' + 1) := by rw [Nat.mul_succ]; omega
        rw [show d0 + 32 + 32 * (j' + 1) = d0 + 32 * (j' + 1 + 1) by omega,
          show a0 + step10 + step10 * (j' + 1) = a0 + step10 * (j' + 1 + 1) by omega] at hvj
        rw [hvj]
        refine congrArg o.compression (rd_congr _ _ (fun b hb1 hb2 => ?_))
        rw [hv1, put]
        have hst_lo : step10 ≤ step10 * (j' + 1 + 1) := Nat.le_mul_of_pos_right step10 (by omega)
        have hst_hi : step10 * (j' + 1 + 1) ≤ step10 * (k + 1) := Nat.mul_le_mul_left step10 (by omega)
        exact ite_eq_right (fun h => by rw [hdim] at h; rcases hdis with hd | hd <;> omega)

/-! ### Full opening loop invariant and step-by-step semantic equivalence -/

private def TrapUntouched (d : BitVec (8 * Artifact.submission.sizes.trapdoor)) (s : MachineState) : Prop :=
  ∀ off len, off + len ≤ Artifact.submission.sizes.trapdoor →
    rd (view s) (8589934592 + off) (8 * len) = d.extractLsb' (8 * off) (8 * len)

private theorem trapUntouched_rd_eq {d : BitVec (8 * Artifact.submission.sizes.trapdoor)} {s : MachineState}
    (ht : TrapUntouched d s) (off len : Nat) (hl : off + len ≤ Artifact.submission.sizes.trapdoor) :
    rd (view s) (8589934592 + off) (8 * len) = d.extractLsb' (8 * off) (8 * len) :=
  ht off len hl

private theorem trapUntouched_put_disjoint {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {s t : MachineState} (ht : TrapUntouched d s) {lo hi : Nat}
    (hvt : ∀ k, k < 8 * lo ∨ 8 * hi ≤ k → view t k = view s k)
    (hdis : hi ≤ 8589934592 ∨ 12616466432 ≤ lo) :
    TrapUntouched d t := by
  intro off len hlen
  have hsz : Artifact.submission.sizes.trapdoor = 4026531840 := rfl
  rw [← ht off len hlen]
  refine rd_congr _ _ (fun k hk1 hk2 => hvt k (by omega))

private theorem indicesUntouched_put_disjoint {init s t : MachineState} (hm : IndicesUntouched init s)
    {lo hi : Nat} (hvt : ∀ k, k < 8 * lo ∨ 8 * hi ≤ k → view t k = view s k)
    (hdis : hi ≤ 17179869184 ∨ 17314086912 ≤ lo) :
    IndicesUntouched init t := by
  intro k hk1 hk2
  rw [hvt k (by omega), hm k hk1 hk2]

private structure SemInv (o : Oracle) (d : BitVec (8 * Artifact.submission.sizes.trapdoor))
    (p : Positions) (init s : MachineState) (done rem : Nat) : Prop where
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
  bound : done + rem ≤ p.card
  trap : TrapUntouched d s
  idxU : IndicesUntouched init s
  idxOk : ∀ j, j < p.card → (rd (view init) (17179869184 + 8 * j) 64).toNat < 16777216
  idxVal : ∀ j, (hj : j < p.card) →
    rd (view init) (17179869184 + 8 * j) 64 =
      BitVec.ofNat 64 ((p.sort (· ≤ ·))[j]'(by simpa using hj)).val
  pref : bytesSlice s 34359738368 (560 * done) =
    ((p.attach.sort (fun i j => i.val ≤ j.val)).take done).flatMap fun i =>
      record (C19B.Op.sparse d) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) i.val

private theorem trap_stored {d : BitVec (8 * Artifact.submission.sizes.trapdoor)} {s : MachineState}
    (ht : TrapUntouched d s) (i : Index) :
    rd (view s) (9126805504 + 416 * (i.val / 2) + 216 * (i.val % 2)) 1600 = (C19B.Op.sparse d).stored i := by
  have hi : i.val < 16777216 := i.isLt
  have hl : C19B.Op.replyAt i + 200 ≤ Artifact.submission.sizes.trapdoor := by
    unfold C19B.Op.replyAt C19B.Op.pairAt
    change _ ≤ 4026531840; omega
  have hs := ht (C19B.Op.replyAt i) 200 hl
  have heq : 8589934592 + C19B.Op.replyAt i = 9126805504 + 416 * (i.val / 2) + 216 * (i.val % 2) := by
    unfold C19B.Op.replyAt C19B.Op.pairAt; omega
  rw [← heq]; exact hs

private theorem trap_high {d : BitVec (8 * Artifact.submission.sizes.trapdoor)} {s : MachineState}
    (ht : TrapUntouched d s) {n : Nat} (hn : n < 524288) :
    rd (view s) (8589934592 + 32 * n) 256 = (C19B.Op.sparse d).high n := by
  have hsz : Artifact.submission.sizes.trapdoor = 4026531840 := rfl
  exact ht (32 * n) 32 (by omega)

private theorem trap_digestWindow {d : BitVec (8 * Artifact.submission.sizes.trapdoor)} {s : MachineState}
    (ht : TrapUntouched d s) (i : Index) :
    rd (view s) (9126805504 + 416 * (i.val / 2) + 176 + 32 * (i.val % 2)) 256 =
      leaves (C19B.Op.sparse d) i := by
  have hi : i.val < 16777216 := i.isLt
  have hl : C19B.Op.digestAt i + 32 ≤ Artifact.submission.sizes.trapdoor := by
    unfold C19B.Op.digestAt C19B.Op.pairAt
    change _ ≤ 4026531840; omega
  have hs := ht (C19B.Op.digestAt i) 32 hl
  have heq : 8589934592 + C19B.Op.digestAt i = 9126805504 + 416 * (i.val / 2) + 176 + 32 * (i.val % 2) := by
    unfold C19B.Op.digestAt C19B.Op.pairAt; omega
  rw [← heq, hs]
  exact (C19B.Op.window d i).symm

private theorem eval_highSib_one {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    (h : Nat) (hlo : 6 ≤ h) (hhi : h < 17)
    {f done : Nat} {s : MachineState} {idx : Index} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * (249 + 11 * (h - 6))))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (16777216 + idx.val))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 8589934624)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * done))
    (hdone : done + 1 ≤ 16777216)
    (htrap : TrapUntouched d s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (249 + 11 * (h + 1 - 6))) →
      (∀ r, r ≠ .x1 → r ≠ .x27 → t.getReg r = s.getReg r) →
      (∀ k, k < 8 * (34359738368 + 560 * done + 16 + 32 * h) ∨
          8 * (34359738368 + 560 * done + 16 + 32 * (h + 1)) ≤ k → view t k = view s k) →
      bytesSlice t (34359738368 + 560 * done + 16 + 32 * h) 32 =
        digestBytes (nodes (C19B.Op.sparse d) o.compression (((LENGTH + idx.val) / 2 ^ h) ^^^ 1)) →
      EvalSt o f t P) :
    EvalSt o (f + 11) s P := by
  have hidx : idx.val < 16777216 := idx.isLt
  have hL : LENGTH = 16777216 := rfl
  let pc0 := 249 + 11 * (h - 6)
  have hpc0 : pc0 < 370 := by omega
  have hcode : ∀ j < 11, openExpected (pc0 + j) = highSibExpected h j := fun j hj => by
    have hr1 : 249 ≤ pc0 + j := by dsimp [pc0]; omega
    have hr2 : pc0 + j < 370 := by dsimp [pc0]; omega
    rw [openExpected_ge258 hr1 hr2, show pc0 + j - 249 = 11 * (h - 6) + j by omega,
      show 6 + (11 * (h - 6) + j) / 11 = h by omega,
      show (11 * (h - 6) + j) % 11 = j by omega]
  let sib := ((16777216 + idx.val) / 2 ^ h) ^^^ 1
  have hsb : 0 < sib ∧ sib < 524288 := by
    have hb := bin_level_node_range idx.val hidx h (by omega) (by show h < 24; omega)
    simp only [hL] at hb
    exact ⟨hb.1, hb.2.2.1 hlo⟩
  have hq : (16777216 + idx.val) / 2 ^ h < 2 ^ 25 := by
    have p2 : 2 ^ 6 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hlo
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : 2 ^ 25 * 2 ^ 6 ≤ 2 ^ 25 * 2 ^ h := Nat.mul_le_mul_left _ p2
    omega
  rw [show f + 11 = (f + 8) + 3 by omega]
  -- 0: SRLI x1, x20, h
  refine eval_SRLI hpc (by omega) (hcode 0 (by omega)) (by decide) ?_
  intro s1 hpc1 hx1_1 hreg1 hv1
  have hx1_1' : s1.getReg .x1 = BitVec.ofNat 64 ((16777216 + idx.val) / 2 ^ h) := by
    rw [hx1_1, hx20, word_srli _ _ (by omega) (by omega)]
  -- 1: SLLI x1, x1, 5
  refine eval_SLLI hpc1 (by omega) (hcode 1 (by omega)) (by decide) ?_
  intro s3 hpc3 hx1_3 hreg3 hv3
  have hx1_3' : s3.getReg .x1 = BitVec.ofNat 64 (((16777216 + idx.val) / 2 ^ h) * 2 ^ 5) := by
    rw [hx1_3, hx1_1', word_slli_k _ 5 (by omega) (by decide)]
  have hx21_3 : s3.getReg .x21 = BitVec.ofNat 64 8589934624 :=
    (hreg3 .x21 (by decide)).trans ((hreg1 .x21 (by decide)).trans hx21)
  -- 2: XOR x27, x1, x21
  refine eval_XOR hpc3 (by omega) (hcode 2 (by omega)) (by decide) ?_
  intro s4 hpc4 hx27_4 hreg4 hv4
  have hx27_4' : s4.getReg .x27 = BitVec.ofNat 64 (8589934592 + 32 * sib) := by
    rw [hx27_4, hx1_3', hx21_3, sib_xor_word _ hq]
  have hkeep4 : ∀ r, r ≠ .x1 → r ≠ .x27 → s4.getReg r = s.getReg r := fun r hr1 hr27 =>
    (hreg4 r hr27).trans ((hreg3 r hr1).trans (hreg1 r hr1))
  have hx15_4 : s4.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * done) :=
    (hkeep4 .x15 (by decide) (by decide)).trans hx15
  have hv4' : view s4 = view s := by rw [hv4, hv3, hv1]
  have hx27_nat : (s4.getReg .x27).toNat = 8589934592 + 32 * sib := by
    rw [hx27_4', word_toNat_of_lt _ (by omega)]
  have hx15_nat : (s4.getReg .x15).toNat = 34359738368 + 560 * done := by
    rw [hx15_4, word_toNat_of_lt _ (by omega)]
  -- 3..10: copy4 x15, x27 0 (32 * (h - 6))
  refine eval_copy4 (srcOff := 0) (dstOff := 16 + 32 * h) hpc4 (by omega)
    (fun j hj => by
      rw [show pc0 + 1 + 1 + 1 + j = pc0 + (3 + j) by omega, hcode (3 + j) (by omega)]
      unfold highSibExpected; interval_cases j <;> rfl)
    (by decide) (by omega)
    (by rw [hx27_nat]; omega) (by rw [hx27_nat]; omega)
    (by rw [hx15_nat]; omega) (by rw [hx15_nat]; omega)
    (Or.inr (by rw [hx27_nat, hx15_nat]; omega)) (by decide) (by decide) ?_
  intro s12 hpc12 hreg12 hv12_dis hv12_rd
  rw [hx15_nat, show 34359738368 + 560 * done + (16 + 32 * h) =
    34359738368 + 560 * done + 16 + 32 * h by omega] at hv12_dis hv12_rd
  rw [hx27_nat] at hv12_rd
  simp only [Nat.add_zero] at hv12_rd
  rw [hv4'] at hv12_dis hv12_rd
  have hkeep12 : ∀ r, r ≠ .x1 → r ≠ .x27 → s12.getReg r = s.getReg r := fun r hr1 hr27 =>
    (hreg12 r hr1).trans (hkeep4 r hr1 hr27)
  have hv13_dis : ∀ k, k < 8 * (34359738368 + 560 * done + 16 + 32 * h) ∨
      8 * (34359738368 + 560 * done + 16 + 32 * (h + 1)) ≤ k → view s12 k = view s k := by
    intro k hk; exact hv12_dis k (by omega)
  have hslice : bytesSlice s12 (34359738368 + 560 * done + 16 + 32 * h) 32 =
      digestBytes (nodes (C19B.Op.sparse d) o.compression (((LENGTH + idx.val) / 2 ^ h) ^^^ 1)) := by
    rw [bytesSlice_32_eq_digestBytes s12 _ (by omega), hv12_rd, trap_high htrap hsb.2]
    have hsb' : (LENGTH + idx.val) / 2 ^ h ^^^ 1 < 524288 := hsb.2
    unfold nodes
    rw [ite_eq_left hsb']
    rfl
  exact next s12 (by rw [hpc12]; try (congr 2; omega))
    (fun r hr1 hr27 => hkeep12 r hr1 hr27)
    hv13_dis hslice

private theorem eval_highSib_all {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    (rem h : Nat) {f done : Nat} {s : MachineState} {idx : Index} {P : MachineState → Prop}
    (hlo : 6 ≤ h) (hsum : h + rem ≤ 17)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * (249 + 11 * (h - 6))))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (16777216 + idx.val))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 8589934624)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * done))
    (hdone : done + 1 ≤ 16777216) (htrap : TrapUntouched d s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (249 + 11 * (h + rem - 6))) →
      (∀ r, r ≠ .x1 → r ≠ .x27 → t.getReg r = s.getReg r) →
      (∀ k, k < 8 * (34359738368 + 560 * done + 16 + 32 * h) ∨
          8 * (34359738368 + 560 * done + 16 + 32 * (h + rem)) ≤ k → view t k = view s k) →
      (∀ j < rem, bytesSlice t (34359738368 + 560 * done + 16 + 32 * (h + j)) 32 =
        digestBytes (nodes (C19B.Op.sparse d) o.compression (((LENGTH + idx.val) / 2 ^ (h + j)) ^^^ 1))) →
      EvalSt o f t P) :
    EvalSt o (f + 11 * rem) s P := by
  induction rem generalizing h s with
  | zero =>
    simp only [Nat.add_zero, Nat.mul_zero] at hpc next ⊢
    exact next s hpc (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ hj => by omega)
  | succ k ih =>
    rw [show f + 11 * (k + 1) = (f + 11 * k) + 11 by omega]
    refine eval_highSib_one h hlo (by omega) hpc hx20 hx21 hx15 hdone htrap ?_
    intro s1 hpc1 hreg1 hv1_dis hslice0
    have htrap1 : TrapUntouched d s1 :=
      trapUntouched_put_disjoint htrap hv1_dis (Or.inr (by omega))
    have hpc1' : s1.pc = BitVec.ofNat 64 (4096 + 4 * (249 + 11 * (h + 1 - 6))) := by
      rw [hpc1]
    refine ih (h + 1) (by omega) (by omega) hpc1'
      ((hreg1 .x20 (by decide) (by decide)).trans hx20)
      ((hreg1 .x21 (by decide) (by decide)).trans hx21)
      ((hreg1 .x15 (by decide) (by decide)).trans hx15) htrap1 ?_
    intro t hpt hreg_t hvt_dis hslices
    refine next t (by rw [hpt]; exact congrArg (BitVec.ofNat 64) (by omega))
      (fun r hr1 hr27 => (hreg_t r hr1 hr27).trans (hreg1 r hr1 hr27))
      (fun b hb => by
        rw [hvt_dis b (by omega), hv1_dis b (by omega)])
      (fun j hj => by
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          have hc : bytesSlice t (34359738368 + 560 * done + 16 + 32 * h) 32 =
              bytesSlice s1 (34359738368 + 560 * done + 16 + 32 * h) 32 :=
            bytesSlice_congr_view (by omega) (fun b hb1 hb2 => hvt_dis b (Or.inl (by omega)))
          rw [hc]; exact hslice0
        | succ j' =>
          have hsj := hslices j' (by omega)
          rw [show h + 1 + j' = h + (j' + 1) by omega] at hsj
          exact hsj)

/-! ### Main loop body stages (`loopHead1..4_eval`, `loopBody_eval`) -/

/-! ### Wave 1D low-tree value semantics -/

private theorem pc_eq {a b : Nat} (h : a = b) :
    BitVec.ofNat 64 (4096 + 4 * a) = BitVec.ofNat 64 (4096 + 4 * b) := by rw [h]

private def KeepLow (s t : MachineState) : Prop :=
  ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r

private theorem KeepLow.get {s t : MachineState} (h : KeepLow s t) (r : Reg)
    (h1 : r ≠ .x1 := by decide) (h2 : r ≠ .x2 := by decide) (h3 : r ≠ .x3 := by decide)
    (h10 : r ≠ .x10 := by decide) (h12 : r ≠ .x12 := by decide) : t.getReg r = s.getReg r :=
  h r h1 h2 h3 h10 h12

private theorem KeepLow.trans {s t u : MachineState} (h : KeepLow s t) (h' : KeepLow t u) : KeepLow s u :=
  fun r h1 h2 h3 h10 h12 => (h' r h1 h2 h3 h10 h12).trans (h r h1 h2 h3 h10 h12)

private theorem KeepLow.addr {s t u : MachineState} (h : KeepLow s t)
    (hu : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x10 → u.getReg r = t.getReg r) : KeepLow s u :=
  fun r h1 h2 h3 h10 h12 => (hu r h1 h2 h3 h10).trans (h r h1 h2 h3 h10 h12)

private theorem KeepLow.hash {s t u : MachineState} (h : KeepLow s t)
    (hu : ∀ r, r ≠ .x10 → r ≠ .x12 → u.getReg r = t.getReg r) : KeepLow s u :=
  fun r h1 h2 h3 h10 h12 => (hu r h10 h12).trans (h r h1 h2 h3 h10 h12)

private theorem trap_of_view {d : BitVec (8 * Artifact.submission.sizes.trapdoor)} {s t : MachineState}
    (ht : TrapUntouched d s) (hv : ∀ k, 8 * 2048 ≤ k → k < 8 * 12616466432 → view t k = view s k) :
    TrapUntouched d t := by
  intro off len hlen
  have hsz : Artifact.submission.sizes.trapdoor = 4026531840 := rfl
  rw [← ht off len hlen]
  exact rd_congr _ _ (fun k hk1 hk2 => hv k (by omega) (by omega))

private theorem pair_node {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {s : MachineState} (ht : TrapUntouched d s) (k : Nat) (hk : k < 8388608) :
    o.compression (rd (view s) (9126805504 + 416 * k + 176) 512) =
      binHeap o.compression (leaves (C19B.Op.sparse d)) (8388608 + k) := by
  have hL : LENGTH = 16777216 := rfl
  have hk0lt : 2 * k < LENGTH := by rw [hL]; omega
  have hk1lt : 2 * k + 1 < LENGTH := by rw [hL]; omega
  have hPair : rd (view s) (9126805504 + 416 * k + 176) 512 =
      leaves (C19B.Op.sparse d) ⟨2 * k + 1, hk1lt⟩ ++ leaves (C19B.Op.sparse d) ⟨2 * k, hk0lt⟩ := by
    rw [concatRead _ _ 32 256]
    have h0 : rd (view s) (9126805504 + 416 * k + 176) 256 = leaves (C19B.Op.sparse d) ⟨2 * k, hk0lt⟩ := by
      have ht0 := trap_digestWindow ht ⟨2 * k, hk0lt⟩
      rw [show (⟨2 * k, hk0lt⟩ : Index).val / 2 = k by change (2 * k) / 2 = k; omega,
        show (⟨2 * k, hk0lt⟩ : Index).val % 2 = 0 by change (2 * k) % 2 = 0; omega] at ht0
      simpa using ht0
    have h1 : rd (view s) (9126805504 + 416 * k + 176 + 32) 256 = leaves (C19B.Op.sparse d) ⟨2 * k + 1, hk1lt⟩ := by
      have ht1 := trap_digestWindow ht ⟨2 * k + 1, hk1lt⟩
      rw [show (⟨2 * k + 1, hk1lt⟩ : Index).val / 2 = k by change (2 * k + 1) / 2 = k; omega,
        show (⟨2 * k + 1, hk1lt⟩ : Index).val % 2 = 1 by change (2 * k + 1) % 2 = 1; omega] at ht1
      simpa using ht1
    rw [h0, h1]
  have hbr := binHeap_branch o.compression (leaves (C19B.Op.sparse d))
    (show 0 < 8388608 + k by omega) (show 8388608 + k < LENGTH by rw [hL]; omega)
  have hl0 : binHeap o.compression (leaves (C19B.Op.sparse d)) (2 * (8388608 + k)) =
      leaves (C19B.Op.sparse d) ⟨2 * k, hk0lt⟩ := by
    convert binHeap_leaf o.compression (leaves (C19B.Op.sparse d)) ⟨2 * k, hk0lt⟩ using 2
    change 2 * (8388608 + k) = LENGTH + 2 * k; rw [hL]; omega
  have hl1 : binHeap o.compression (leaves (C19B.Op.sparse d)) (2 * (8388608 + k) + 1) =
      leaves (C19B.Op.sparse d) ⟨2 * k + 1, hk1lt⟩ := by
    convert binHeap_leaf o.compression (leaves (C19B.Op.sparse d)) ⟨2 * k + 1, hk1lt⟩ using 2
    change 2 * (8388608 + k) + 1 = LENGTH + (2 * k + 1); rw [hL]; omega
  rw [hl0, hl1] at hbr
  unfold combine at hbr
  rw [hPair]
  exact hbr.symm

private theorem node_pair {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {m : Mem} {a nb : Nat} (hnPos : 0 < nb / 2) (hnHi : nb / 2 < LENGTH) (hnEven : nb % 2 = 0)
    (h0 : rd m a 256 = binHeap o.compression (leaves (C19B.Op.sparse d)) nb)
    (h1 : rd m (a + 32) 256 = binHeap o.compression (leaves (C19B.Op.sparse d)) (nb + 1)) :
    o.compression (rd m a 512) = binHeap o.compression (leaves (C19B.Op.sparse d)) (nb / 2) := by
  have hconc : rd m a 512 = rd m (a + 32) 256 ++ rd m a 256 := concatRead m a 32 256
  rw [hconc, h0, h1]
  have hb := binHeap_branch o.compression (leaves (C19B.Op.sparse d)) hnPos hnHi
  rw [show 2 * (nb / 2) = nb by omega] at hb
  exact hb.symm

private theorem eval_lowAddr {o : Oracle} {f pc h idx : Nat} {s : MachineState} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 8 ≤ 2006)
    (hcode : ∀ j < 8, openExpected (pc + j) = lowAddrExpected h j)
    (h1 : 1 ≤ h) (h5 : h ≤ 5)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx) (hidx : idx < 16777216)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 9126805680)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 8)) →
      t.getReg .x10 = BitVec.ofNat 64 (9126805680 + 416 * (2 ^ (h - 1) * ((idx / 2 ^ h) ^^^ 1))) →
      (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x10 → t.getReg r = s.getReg r) →
      view t = view s → EvalSt o f t P) :
    EvalSt o (f + 8) s P := by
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
  refine eval_SRLI hpc (by omega) (hcode 0 (by omega)) (by decide) ?_
  intro s1 hpc1 hx1_1 hreg1 hv1
  have hx1_1' : s1.getReg .x1 = BitVec.ofNat 64 (idx / 2 ^ h) := by
    rw [hx1_1, hx19, word_srli _ _ (by omega) (by omega)]
  refine eval_XORI hpc1 (by omega) (hcode 1 (by omega)) (by decide) ?_
  intro s2 hpc2 hx1_2 hreg2 hv2
  have hx1_2' : s2.getReg .x1 = BitVec.ofNat 64 ((idx / 2 ^ h) ^^^ 1) := by
    rw [hx1_2, hx1_1', word_xori1_lit _ (by omega)]
  refine eval_SLLI hpc2 (by omega) (hcode 2 (by omega)) (by decide) ?_
  intro s3 hpc3 hx2_3 hreg3 hv3
  have hx2_3' : s3.getReg .x2 = BitVec.ofNat 64 (((idx / 2 ^ h) ^^^ 1) * 2 ^ (h + 7)) := by
    rw [hx2_3, hx1_2', word_slli _ _ (by omega) (by omega)]
  have hx1_3 : s3.getReg .x1 = BitVec.ofNat 64 ((idx / 2 ^ h) ^^^ 1) :=
    (hreg3 .x1 (by decide)).trans hx1_2'
  refine eval_SLLI hpc3 (by omega) (hcode 3 (by omega)) (by decide) ?_
  intro s4 hpc4 hx3_4 hreg4 hv4
  have hx3_4' : s4.getReg .x3 = BitVec.ofNat 64 (((idx / 2 ^ h) ^^^ 1) * 2 ^ (h + 6)) := by
    rw [hx3_4, hx1_3, word_slli _ _ (by omega) (by omega)]
  have hx2_4 := (hreg4 .x2 (by decide)).trans hx2_3'
  have hx1_4 := (hreg4 .x1 (by decide)).trans hx1_3
  refine eval_ADD hpc4 (by omega) (hcode 4 (by omega)) (by decide) ?_
  intro s5 hpc5 hx2_5 hreg5 hv5
  have hx2_5' : s5.getReg .x2 = BitVec.ofNat 64
      (((idx / 2 ^ h) ^^^ 1) * 2 ^ (h + 7) + ((idx / 2 ^ h) ^^^ 1) * 2 ^ (h + 6)) := by
    rw [hx2_5, hx2_4, hx3_4', ← BitVec.ofNat_add]
  have hx1_5 := (hreg5 .x1 (by decide)).trans hx1_4
  refine eval_SLLI hpc5 (by omega) (hcode 5 (by omega)) (by decide) ?_
  intro s6 hpc6 hx3_6 hreg6 hv6
  have hx3_6' : s6.getReg .x3 = BitVec.ofNat 64 (((idx / 2 ^ h) ^^^ 1) * 2 ^ (h + 4)) := by
    rw [hx3_6, hx1_5, word_slli _ _ (by omega) (by omega)]
  have hx2_6 := (hreg6 .x2 (by decide)).trans hx2_5'
  refine eval_ADD hpc6 (by omega) (hcode 6 (by omega)) (by decide) ?_
  intro s7 hpc7 hx2_7 hreg7 hv7
  have hx2_7' : s7.getReg .x2 = BitVec.ofNat 64 (416 * (2 ^ (h - 1) * ((idx / 2 ^ h) ^^^ 1))) := by
    rw [hx2_7, hx2_6, hx3_6', ← BitVec.ofNat_add, low_addr_sum h _ h1]
  have hkeep7 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → s7.getReg r = s.getReg r :=
    fun r h1' h2 h3 => (hreg7 r h2).trans ((hreg6 r h3).trans ((hreg5 r h2).trans ((hreg4 r h3).trans
      ((hreg3 r h2).trans ((hreg2 r h1').trans (hreg1 r h1'))))))
  have hx30_7 : s7.getReg .x30 = BitVec.ofNat 64 9126805680 :=
    (hkeep7 .x30 (by decide) (by decide) (by decide)).trans hx30
  refine eval_ADD hpc7 (by omega) (hcode 7 (by omega)) (by decide) ?_
  intro s8 hpc8 hx10_8 hreg8 hv8
  have hx10_8' : s8.getReg .x10 =
      BitVec.ofNat 64 (9126805680 + 416 * (2 ^ (h - 1) * ((idx / 2 ^ h) ^^^ 1))) := by
    rw [hx10_8, hx30_7, hx2_7', ← BitVec.ofNat_add]
  exact next s8 (hpc8.trans (pc_eq (by omega))) hx10_8'
    (fun r h1' h2 h3 h10 => (hreg8 r h10).trans (hkeep7 r h1' h2 h3))
    (by rw [hv8, hv7, hv6, hv5, hv4, hv3, hv2, hv1])

private theorem eval_l1 (m : Nat) {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {f pc q : Nat} {s : MachineState} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + (2 + 3 * m) ≤ 2006)
    (hcode : ∀ j < 2 + 3 * m, openExpected (pc + j) = l1Expected j)
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (9126805680 + 416 * q)) (hq : q + m < 8388608)
    (hm : 32 * (m + 1) ≤ 2048) (htrap : TrapUntouched d s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + (2 + 3 * m))) →
      (∀ r, r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) →
      (∀ k, 8 * (32 * (m + 1)) ≤ k → view t k = view s k) →
      (∀ r < m + 1, rd (view t) (32 * r) 256 =
        binHeap o.compression (leaves (C19B.Op.sparse d)) (8388608 + q + r)) →
      EvalSt o f t P) :
    EvalSt o (f + (2 + 3 * m)) s P := by
  have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
  have hAnat : (s.getReg .x10).toNat = 9126805680 + 416 * q := by
    rw [hx10, word_toNat_of_lt _ (by omega)]
  rw [show f + (2 + 3 * m) = (f + 3 * m) + 1 + 1 by omega]
  refine eval_ADDI hpc (by omega) (hcode 0 (by omega)) (by decide) ?_
  intro s1 hpc1 hx12_1 hreg1 hv1
  have hx12_1' : s1.getReg .x12 = BitVec.ofNat 64 0 := by rw [hx12_1, getReg_x0]; decide
  have hx12n : (s1.getReg .x12).toNat = 0 := by rw [hx12_1']; rfl
  have hx10_1 : (s1.getReg .x10).toNat = 9126805680 + 416 * q := by
    rw [hreg1 .x10 (by decide), hAnat]
  refine eval_comp hpc1 (by omega) (hcode 1 (by omega))
    ((hreg1 .x5 (by decide)).trans ht0) ((hreg1 .x13 (by decide)).trans hk)
    ((hreg1 .x11 (by decide)).trans hlen)
    (by rw [hx10_1]; omega) (by rw [hx12n]) (by rw [hx10_1]; omega) (by rw [hx12n]; omega) ?_
  intro s2 hpc2 hreg2 hv2
  rw [hx12n, hx10_1, hv1] at hv2
  refine eval_hashSeq m (step10 := 416) (a0 := 9126805680 + 416 * q) (d0 := 0) hpc2 (by omega)
    (fun j hj => by
      rw [show pc + 1 + 1 + j = pc + (2 + j) by omega, hcode (2 + j) (by omega)]
      unfold l1Expected
      rw [if_neg (by omega), if_neg (by omega), show 2 + j - 2 = j by omega]; rfl)
    (by decide) (by decide)
    ((hreg2 .x5).trans ((hreg1 .x5 (by decide)).trans ht0))
    ((hreg2 .x13).trans ((hreg1 .x13 (by decide)).trans hk))
    ((hreg2 .x11).trans ((hreg1 .x11 (by decide)).trans hlen))
    ((hreg2 .x10).trans ((hreg1 .x10 (by decide)).trans hx10))
    ((hreg2 .x12).trans hx12_1')
    (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) ?_
  intro t hpct hregt hvt_dis hvt_vals
  refine next t (hpct.trans (pc_eq (by omega)))
    (fun r h10 h12 => (hregt r h10 h12).trans ((hreg2 r).trans (hreg1 r h12))) ?_ ?_
  · intro k hk
    rw [hvt_dis k (Or.inr (by omega)), hv2, put, ite_eq_right (fun h => by rw [hdim] at h; omega)]
  · intro r hr
    cases r with
    | zero =>
      have hc : rd (view t) (32 * 0) 256 = rd (view s2) 0 256 :=
        rd_congr _ _ (fun b hb1 hb2 => hvt_dis b (Or.inl (by omega)))
      rw [hc, hv2]; erw [selfRead]
      rw [show 9126805680 + 416 * q = 9126805504 + 416 * q + 176 by omega, pair_node htrap q (by omega), Nat.add_zero]
    | succ r' =>
      have hv := hvt_vals r' (by omega)
      rw [Nat.zero_add] at hv
      rw [hv]
      have hs2 : rd (view s2) (9126805680 + 416 * q + 416 * (r' + 1)) 512 =
          rd (view s) (9126805504 + 416 * (q + (r' + 1)) + 176) 512 := by
        rw [show 9126805680 + 416 * q + 416 * (r' + 1) = 9126805504 + 416 * (q + (r' + 1)) + 176 by omega]
        refine rd_congr _ _ (fun b hb1 hb2 => ?_)
        rw [hv2, put]
        exact ite_eq_right (fun h => by rw [hdim] at h; omega)
      rw [hs2, pair_node htrap _ (by omega), Nat.add_assoc]

private theorem eval_reduce (m : Nat) {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {f pc src dst nb : Nat} {s : MachineState} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + (3 + 3 * m) ≤ 2006)
    (hcode : ∀ j < 3 + 3 * m, openExpected (pc + j) = reduceExpected src dst j)
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (hsrc : src % 8 = 0) (hdst : dst % 8 = 0) (hsd : src + 64 * (m + 1) ≤ dst)
    (hdb : dst + 32 * (m + 1) ≤ 2048)
    (hnPos : 0 < nb / 2) (hnHi : nb / 2 + m < LENGTH) (hnEven : nb % 2 = 0)
    (hvals : ∀ r < 2 * (m + 1), rd (view s) (src + 32 * r) 256 =
      binHeap o.compression (leaves (C19B.Op.sparse d)) (nb + r))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + (3 + 3 * m))) →
      (∀ r, r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) →
      (∀ k, k < 8 * dst ∨ 8 * (dst + 32 * (m + 1)) ≤ k → view t k = view s k) →
      (∀ r < m + 1, rd (view t) (dst + 32 * r) 256 =
        binHeap o.compression (leaves (C19B.Op.sparse d)) (nb / 2 + r)) →
      EvalSt o f t P) :
    EvalSt o (f + (3 + 3 * m)) s P := by
  have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
  rw [show f + (3 + 3 * m) = (f + 3 * m) + 1 + 1 + 1 by omega]
  refine eval_ADDI hpc (by omega) (hcode 0 (by omega)) (by decide) ?_
  intro s1 hpc1 hx10_1 hreg1 hv1
  have hx10_1' : s1.getReg .x10 = BitVec.ofNat 64 src := by
    rw [hx10_1, getReg_x0, zero_add64, signExtend12_of_lt _ (by omega)]
  refine eval_ADDI hpc1 (by omega) (hcode 1 (by omega)) (by decide) ?_
  intro s2 hpc2 hx12_2 hreg2 hv2
  have hx12_2' : s2.getReg .x12 = BitVec.ofNat 64 dst := by
    rw [hx12_2, getReg_x0, zero_add64, signExtend12_of_lt _ (by omega)]
  have hx10_2 : s2.getReg .x10 = BitVec.ofNat 64 src := (hreg2 .x10 (by decide)).trans hx10_1'
  have hkeep2 : ∀ r, r ≠ .x10 → r ≠ .x12 → s2.getReg r = s.getReg r := fun r h10 h12 =>
    (hreg2 r h12).trans (hreg1 r h10)
  have hv2' : view s2 = view s := by rw [hv2, hv1]
  refine eval_comp hpc2 (by omega) (hcode 2 (by omega))
    ((hkeep2 .x5 (by decide) (by decide)).trans ht0) ((hkeep2 .x13 (by decide) (by decide)).trans hk)
    ((hkeep2 .x11 (by decide) (by decide)).trans hlen)
    (by rw [hx10_2, word_toNat_of_lt _ (by omega)]; exact hsrc)
    (by rw [hx12_2', word_toNat_of_lt _ (by omega)]; exact hdst)
    (by rw [hx10_2, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx12_2', word_toNat_of_lt _ (by omega)]; omega) ?_
  intro s3 hpc3 hreg3 hv3
  rw [hx10_2, hx12_2', word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega), hv2'] at hv3
  have hsrc_s3 : ∀ r < 2 * (m + 1), rd (view s3) (src + 32 * r) 256 =
      binHeap o.compression (leaves (C19B.Op.sparse d)) (nb + r) := by
    intro r hr
    rw [hv3, far _ _ (by rw [hdim]; omega)]
    exact hvals r hr
  refine eval_hashSeq m (step10 := 64) (a0 := src) (d0 := dst) hpc3 (by omega)
    (fun j hj => by
      rw [show pc + 1 + 1 + 1 + j = pc + (3 + j) by omega, hcode (3 + j) (by omega)]
      unfold reduceExpected
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 3 + j - 3 = j by omega]; rfl)
    (by decide) (by decide)
    ((hreg3 .x5).trans ((hkeep2 .x5 (by decide) (by decide)).trans ht0))
    ((hreg3 .x13).trans ((hkeep2 .x13 (by decide) (by decide)).trans hk))
    ((hreg3 .x11).trans ((hkeep2 .x11 (by decide) (by decide)).trans hlen))
    ((hreg3 .x10).trans hx10_2) ((hreg3 .x12).trans hx12_2')
    hsrc (by omega) hdst (by omega) (Or.inr (by omega)) ?_
  intro t hpct hregt hvt_dis hvt_vals
  refine next t (hpct.trans (pc_eq (by omega)))
    (fun r h10 h12 => (hregt r h10 h12).trans ((hreg3 r).trans (hkeep2 r h10 h12))) ?_ ?_
  · intro k hk
    rw [hvt_dis k (by omega), hv3, put, ite_eq_right (fun h => by rw [hdim] at h; omega)]
  · intro r hr
    cases r with
    | zero =>
      have hc : rd (view t) (dst + 32 * 0) 256 = rd (view s3) dst 256 :=
        rd_congr _ _ (fun b hb1 hb2 => hvt_dis b (Or.inl (by omega)))
      rw [hc, hv3]; erw [selfRead]
      rw [Nat.add_zero]
      refine node_pair hnPos (by omega) hnEven ?_ ?_
      · simpa using hvals 0 (by omega)
      · simpa using hvals 1 (by omega)
    | succ r' =>
      have hv := hvt_vals r' (by omega)
      rw [hv]
      have hpos : 0 < (nb + 2 * (r' + 1)) / 2 := by omega
      have hres := node_pair (o := o) (d := d) (m := view s3) (a := src + 64 * (r' + 1))
        (nb := nb + 2 * (r' + 1)) hpos (by omega) (by omega)
        (by rw [show src + 64 * (r' + 1) = src + 32 * (2 * (r' + 1)) by omega]
            exact hsrc_s3 _ (by omega))
        (by rw [show src + 64 * (r' + 1) + 32 = src + 32 * (2 * (r' + 1) + 1) by omega,
              show nb + 2 * (r' + 1) + 1 = nb + (2 * (r' + 1) + 1) by omega]
            exact hsrc_s3 _ (by omega))
      rw [hres]; congr 1; omega

private theorem eval_final {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {f pc src off R nb : Nat} {s : MachineState} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 3 ≤ 2006)
    (hcode : ∀ j < 3, openExpected (pc + j) = finalExpected src off j)
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (hsrc : src % 8 = 0) (hsb : src + 64 ≤ 2048) (hoff : off % 8 = 0) (hoffb : off < 2048)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 R) (hR : R % 8 = 0) (hRlo : 2048 ≤ R)
    (hRb : R + off + 32 ≤ 68719476736)
    (hnPos : 0 < nb / 2) (hnHi : nb / 2 < LENGTH) (hnEven : nb % 2 = 0)
    (hv0 : rd (view s) src 256 = binHeap o.compression (leaves (C19B.Op.sparse d)) nb)
    (hv1 : rd (view s) (src + 32) 256 = binHeap o.compression (leaves (C19B.Op.sparse d)) (nb + 1))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 3)) →
      (∀ r, r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) →
      (∀ k, k < 8 * (R + off) ∨ 8 * (R + off + 32) ≤ k → view t k = view s k) →
      rd (view t) (R + off) 256 = binHeap o.compression (leaves (C19B.Op.sparse d)) (nb / 2) →
      EvalSt o f t P) :
    EvalSt o (f + 3) s P := by
  have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
  rw [show f + 3 = f + 1 + 1 + 1 by omega]
  refine eval_ADDI hpc (by omega) (hcode 0 (by omega)) (by decide) ?_
  intro s1 hpc1 hx10_1 hreg1 hv1'
  have hx10_1' : s1.getReg .x10 = BitVec.ofNat 64 src := by
    rw [hx10_1, getReg_x0, zero_add64, signExtend12_of_lt _ (by omega)]
  refine eval_ADDI hpc1 (by omega) (hcode 1 (by omega)) (by decide) ?_
  intro s2 hpc2 hx12_2 hreg2 hv2
  have hx12_2' : s2.getReg .x12 = BitVec.ofNat 64 (R + off) := by
    rw [hx12_2, hreg1 .x15 (by decide), hx15, add_ofNat_small _ _ hoffb]
  have hx10_2 : s2.getReg .x10 = BitVec.ofNat 64 src := (hreg2 .x10 (by decide)).trans hx10_1'
  have hkeep2 : ∀ r, r ≠ .x10 → r ≠ .x12 → s2.getReg r = s.getReg r := fun r h10 h12 =>
    (hreg2 r h12).trans (hreg1 r h10)
  have hv2' : view s2 = view s := by rw [hv2, hv1']
  refine eval_comp hpc2 (by omega) (hcode 2 (by omega))
    ((hkeep2 .x5 (by decide) (by decide)).trans ht0) ((hkeep2 .x13 (by decide) (by decide)).trans hk)
    ((hkeep2 .x11 (by decide) (by decide)).trans hlen)
    (by rw [hx10_2, word_toNat_of_lt _ (by omega)]; exact hsrc)
    (by rw [hx12_2', word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx10_2, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx12_2', word_toNat_of_lt _ (by omega)]; omega) ?_
  intro t hpct hregt hvt
  rw [hx10_2, hx12_2', word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega), hv2'] at hvt
  refine next t (hpct.trans (pc_eq (by omega))) (fun r h10 h12 => (hregt r).trans (hkeep2 r h10 h12)) ?_ ?_
  · intro k hk
    rw [hvt, put, ite_eq_right (fun h => by rw [hdim] at h; omega)]
  · rw [hvt]; erw [selfRead]
    exact node_pair hnPos hnHi hnEven hv0 hv1

private theorem eval_sib1 {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {f R idx : Nat} {s : MachineState} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 42))
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx) (hidx : idx < 16777216)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 9126805680)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 R) (hR8 : R % 8 = 0) (hRlo : 2048 ≤ R)
    (hRb : R + 208 ≤ 68719476736) (htrap : TrapUntouched d s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 52) → KeepLow s t →
      (∀ k, 8 * 2048 ≤ k → (k < 8 * (R + 48) ∨ 8 * (R + 48 + 32) ≤ k) → view t k = view s k) →
      rd (view t) (R + 48) 256 = binHeap o.compression (leaves (C19B.Op.sparse d)) (8388608 + ((idx / 2) ^^^ 1)) →
      EvalSt o f t P) :
    EvalSt o (f + 10) s P := by
  have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
  have hsb := low_sib_bound idx 1 hidx (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reducePow, Nat.one_mul] at hsb
  have hL : LENGTH = 16777216 := rfl
  generalize hS : (idx / 2) ^^^ 1 = sv at hsb next
  have k0 : KeepLow s s := fun _ _ _ _ _ _ => rfl
  rw [show f + 10 = (f + 2) + 8 by omega]
  refine eval_lowAddr (h := 1) (pc := 42) hpc (by omega) (fun j hj => by interval_cases j <;> rfl)
    (by decide) (by decide) hx19 hidx hx30 ?_
  intro t1 hpc1 hx10_1 hk1 hv1
  simp only [Nat.reduceSub, Nat.reducePow, Nat.one_mul] at hx10_1
  rw [hS] at hx10_1
  have K1 : KeepLow s t1 := k0.addr hk1
  rw [show f + 2 = f + 1 + 1 by omega]
  refine eval_ADDI hpc1 (by omega) rfl (by decide) ?_
  intro t2 hpc2 hx12_2 hreg2 hv2
  have hx12_2' : t2.getReg .x12 = BitVec.ofNat 64 (R + 48) := by
    rw [hx12_2, K1.get .x15, hx15, add_ofNat_lit _ 48 (by decide)]
  have hx10_2 : t2.getReg .x10 = BitVec.ofNat 64 (9126805680 + 416 * sv) :=
    (hreg2 .x10 (by decide)).trans hx10_1
  have K2 : KeepLow s t2 := K1.hash (fun r _ h12 => hreg2 r h12)
  refine eval_comp hpc2 (by omega) rfl ((K2.get .x5).trans ht0) ((K2.get .x13).trans hk)
    ((K2.get .x11).trans hlen)
    (by rw [hx10_2, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx12_2', word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx10_2, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx12_2', word_toNat_of_lt _ (by omega)]; omega) ?_
  intro t3 hpc3 hreg3 hv3
  rw [hx10_2, hx12_2', word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega), hv2, hv1] at hv3
  refine next t3 (hpc3.trans (pc_eq (by omega))) (K2.hash (fun r _ _ => hreg3 r)) ?_ ?_
  · intro k hk1 hk2
    rw [hv3, put, ite_eq_right (fun h => by rw [hdim] at h; omega)]
  · rw [hv3]; erw [selfRead]
    rw [show 9126805680 + 416 * sv = 9126805504 + 416 * sv + 176 by omega, pair_node htrap sv (by omega)]

private theorem eval_sib2 {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {f R idx : Nat} {s : MachineState} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 52))
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx) (hidx : idx < 16777216)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 9126805680)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 R) (hR8 : R % 8 = 0) (hRlo : 2048 ≤ R)
    (hRb : R + 208 ≤ 68719476736) (htrap : TrapUntouched d s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 68) → KeepLow s t →
      (∀ k, 8 * 2048 ≤ k → (k < 8 * (R + 80) ∨ 8 * (R + 80 + 32) ≤ k) → view t k = view s k) →
      rd (view t) (R + 80) 256 = binHeap o.compression (leaves (C19B.Op.sparse d)) (4194304 + ((idx / 4) ^^^ 1)) →
      EvalSt o f t P) :
    EvalSt o (f + 16) s P := by
  have hsb := low_sib_bound idx 2 hidx (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reducePow] at hsb
  have hL : LENGTH = 16777216 := rfl
  generalize hS : (idx / 4) ^^^ 1 = sv at hsb next
  have k0 : KeepLow s s := fun _ _ _ _ _ _ => rfl
  rw [show f + 16 = (f + 8) + 8 by omega]
  refine eval_lowAddr (h := 2) (pc := 52) hpc (by omega) (fun j hj => by interval_cases j <;> rfl)
    (by decide) (by decide) hx19 hidx hx30 ?_
  intro t1 hpc1 hx10_1 hk1 hv1
  simp only [Nat.reduceSub, Nat.reducePow] at hx10_1
  rw [hS] at hx10_1
  have K1 : KeepLow s t1 := k0.addr hk1
  have htrap1 : TrapUntouched d t1 := fun a l hl => by rw [hv1]; exact htrap a l hl
  rw [show f + 8 = (f + 3) + (2 + 3 * 1) by omega]
  refine eval_l1 1 (q := 2 * sv) (pc := 60) (hpc1.trans (pc_eq (by omega))) (by omega)
    (fun j hj => by interval_cases j <;> rfl)
    ((K1.get .x5).trans ht0) ((K1.get .x13).trans hk) ((K1.get .x11).trans hlen) hx10_1 (by omega) (by decide) htrap1 ?_
  intro t2 hpc2 hk2 hv2 hl2
  have K2 : KeepLow s t2 := K1.hash hk2
  refine eval_final (src := 0) (off := 80) (R := R) (nb := 8388608 + 2 * sv) (pc := 65) (hpc2.trans (pc_eq (by omega))) (by omega)
    (fun j hj => by interval_cases j <;> rfl)
    ((K2.get .x5).trans ht0) ((K2.get .x13).trans hk) ((K2.get .x11).trans hlen)
    (by decide) (by decide) (by decide) (by decide) ((K2.get .x15).trans hx15) hR8 hRlo (by omega)
    (by omega) (by omega) (by omega)
    (by convert hl2 0 (by omega) using 2 <;> omega) (by convert hl2 1 (by omega) using 2 <;> omega) ?_
  intro tf hpcf hkf hvf hresf
  refine next tf (hpcf.trans (pc_eq (by omega))) (K2.hash hkf) ?_ ?_
  · intro k hk1 hk2
    rw [hvf k (by omega), hv2 k (by omega), hv1]
  · rw [hresf]; congr 1; omega

private theorem eval_sib3 {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {f R idx : Nat} {s : MachineState} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 68))
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx) (hidx : idx < 16777216)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 9126805680)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 R) (hR8 : R % 8 = 0) (hRlo : 2048 ≤ R)
    (hRb : R + 208 ≤ 68719476736) (htrap : TrapUntouched d s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 96) → KeepLow s t →
      (∀ k, 8 * 2048 ≤ k → (k < 8 * (R + 112) ∨ 8 * (R + 112 + 32) ≤ k) → view t k = view s k) →
      rd (view t) (R + 112) 256 = binHeap o.compression (leaves (C19B.Op.sparse d)) (2097152 + ((idx / 8) ^^^ 1)) →
      EvalSt o f t P) :
    EvalSt o (f + 28) s P := by
  have hsb := low_sib_bound idx 3 hidx (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reducePow] at hsb
  have hL : LENGTH = 16777216 := rfl
  generalize hS : (idx / 8) ^^^ 1 = sv at hsb next
  have k0 : KeepLow s s := fun _ _ _ _ _ _ => rfl
  rw [show f + 28 = (f + 20) + 8 by omega]
  refine eval_lowAddr (h := 3) (pc := 68) hpc (by omega) (fun j hj => by interval_cases j <;> rfl)
    (by decide) (by decide) hx19 hidx hx30 ?_
  intro t1 hpc1 hx10_1 hk1 hv1
  simp only [Nat.reduceSub, Nat.reducePow] at hx10_1
  rw [hS] at hx10_1
  have K1 : KeepLow s t1 := k0.addr hk1
  have htrap1 : TrapUntouched d t1 := fun a l hl => by rw [hv1]; exact htrap a l hl
  rw [show f + 20 = (f + 9) + (2 + 3 * 3) by omega]
  refine eval_l1 3 (q := 4 * sv) (pc := 76) (hpc1.trans (pc_eq (by omega))) (by omega)
    (fun j hj => by interval_cases j <;> rfl)
    ((K1.get .x5).trans ht0) ((K1.get .x13).trans hk) ((K1.get .x11).trans hlen) hx10_1 (by omega) (by decide) htrap1 ?_
  intro t2 hpc2 hk2 hv2 hl2
  have K2 : KeepLow s t2 := K1.hash hk2
  rw [show f + 9 = (f + 3) + (3 + 3 * 1) by omega]
  refine eval_reduce 1 (src := 0) (dst := 128) (nb := 8388608 + 4 * sv) (pc := 87) (hpc2.trans (pc_eq (by omega))) (by omega)
    (fun j hj => by interval_cases j <;> rfl)
    ((K2.get .x5).trans ht0) ((K2.get .x13).trans hk) ((K2.get .x11).trans hlen)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    (fun r hr => by convert hl2 r (by omega) using 2 <;> omega) ?_
  intro t3 hpc3 hk3 hv3 hl3
  have K3 : KeepLow s t3 := K2.hash hk3
  refine eval_final (src := 128) (off := 112) (R := R) (nb := 4194304 + 2 * sv) (pc := 93) (hpc3.trans (pc_eq (by omega))) (by omega)
    (fun j hj => by interval_cases j <;> rfl)
    ((K3.get .x5).trans ht0) ((K3.get .x13).trans hk) ((K3.get .x11).trans hlen)
    (by decide) (by decide) (by decide) (by decide) ((K3.get .x15).trans hx15) hR8 hRlo (by omega)
    (by omega) (by omega) (by omega)
    (by convert hl3 0 (by omega) using 2 <;> omega) (by convert hl3 1 (by omega) using 2 <;> omega) ?_
  intro tf hpcf hkf hvf hresf
  refine next tf (hpcf.trans (pc_eq (by omega))) (K3.hash hkf) ?_ ?_
  · intro k hk1 hk2
    rw [hvf k (by omega), hv3 k (by omega), hv2 k (by omega), hv1]
  · rw [hresf]; congr 1; omega

private theorem eval_sib4 {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {f R idx : Nat} {s : MachineState} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 96))
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx) (hidx : idx < 16777216)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 9126805680)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 R) (hR8 : R % 8 = 0) (hRlo : 2048 ≤ R)
    (hRb : R + 208 ≤ 68719476736) (htrap : TrapUntouched d s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 148) → KeepLow s t →
      (∀ k, 8 * 2048 ≤ k → (k < 8 * (R + 144) ∨ 8 * (R + 144 + 32) ≤ k) → view t k = view s k) →
      rd (view t) (R + 144) 256 = binHeap o.compression (leaves (C19B.Op.sparse d)) (1048576 + ((idx / 16) ^^^ 1)) →
      EvalSt o f t P) :
    EvalSt o (f + 52) s P := by
  have hsb := low_sib_bound idx 4 hidx (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reducePow] at hsb
  have hL : LENGTH = 16777216 := rfl
  generalize hS : (idx / 16) ^^^ 1 = sv at hsb next
  have k0 : KeepLow s s := fun _ _ _ _ _ _ => rfl
  rw [show f + 52 = (f + 44) + 8 by omega]
  refine eval_lowAddr (h := 4) (pc := 96) hpc (by omega) (fun j hj => by interval_cases j <;> rfl)
    (by decide) (by decide) hx19 hidx hx30 ?_
  intro t1 hpc1 hx10_1 hk1 hv1
  simp only [Nat.reduceSub, Nat.reducePow] at hx10_1
  rw [hS] at hx10_1
  have K1 : KeepLow s t1 := k0.addr hk1
  have htrap1 : TrapUntouched d t1 := fun a l hl => by rw [hv1]; exact htrap a l hl
  rw [show f + 44 = (f + 21) + (2 + 3 * 7) by omega]
  refine eval_l1 7 (q := 8 * sv) (pc := 104) (hpc1.trans (pc_eq (by omega))) (by omega)
    (fun j hj => by interval_cases j <;> rfl)
    ((K1.get .x5).trans ht0) ((K1.get .x13).trans hk) ((K1.get .x11).trans hlen) hx10_1 (by omega) (by decide) htrap1 ?_
  intro t2 hpc2 hk2 hv2 hl2
  have K2 : KeepLow s t2 := K1.hash hk2
  rw [show f + 21 = (f + 9) + (3 + 3 * 3) by omega]
  refine eval_reduce 3 (src := 0) (dst := 256) (nb := 8388608 + 8 * sv) (pc := 127) (hpc2.trans (pc_eq (by omega))) (by omega)
    (fun j hj => by interval_cases j <;> rfl)
    ((K2.get .x5).trans ht0) ((K2.get .x13).trans hk) ((K2.get .x11).trans hlen)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    (fun r hr => by convert hl2 r (by omega) using 2 <;> omega) ?_
  intro t3 hpc3 hk3 hv3 hl3
  have K3 : KeepLow s t3 := K2.hash hk3
  rw [show f + 9 = (f + 3) + (3 + 3 * 1) by omega]
  refine eval_reduce 1 (src := 256) (dst := 384) (nb := 4194304 + 4 * sv) (pc := 139) (hpc3.trans (pc_eq (by omega))) (by omega)
    (fun j hj => by interval_cases j <;> rfl)
    ((K3.get .x5).trans ht0) ((K3.get .x13).trans hk) ((K3.get .x11).trans hlen)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    (fun r hr => by convert hl3 r (by omega) using 2 <;> omega) ?_
  intro t4 hpc4 hk4 hv4 hl4
  have K4 : KeepLow s t4 := K3.hash hk4
  refine eval_final (src := 384) (off := 144) (R := R) (nb := 2097152 + 2 * sv) (pc := 145) (hpc4.trans (pc_eq (by omega))) (by omega)
    (fun j hj => by interval_cases j <;> rfl)
    ((K4.get .x5).trans ht0) ((K4.get .x13).trans hk) ((K4.get .x11).trans hlen)
    (by decide) (by decide) (by decide) (by decide) ((K4.get .x15).trans hx15) hR8 hRlo (by omega)
    (by omega) (by omega) (by omega)
    (by convert hl4 0 (by omega) using 2 <;> omega) (by convert hl4 1 (by omega) using 2 <;> omega) ?_
  intro tf hpcf hkf hvf hresf
  refine next tf (hpcf.trans (pc_eq (by omega))) (K4.hash hkf) ?_ ?_
  · intro k hk1 hk2
    rw [hvf k (by omega), hv4 k (by omega), hv3 k (by omega), hv2 k (by omega), hv1]
  · rw [hresf]; congr 1; omega

private theorem eval_sib5 {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {f R idx : Nat} {s : MachineState} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 148))
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx) (hidx : idx < 16777216)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 9126805680)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 R) (hR8 : R % 8 = 0) (hRlo : 2048 ≤ R)
    (hRb : R + 208 ≤ 68719476736) (htrap : TrapUntouched d s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 248) → KeepLow s t →
      (∀ k, 8 * 2048 ≤ k → (k < 8 * (R + 176) ∨ 8 * (R + 176 + 32) ≤ k) → view t k = view s k) →
      rd (view t) (R + 176) 256 = binHeap o.compression (leaves (C19B.Op.sparse d)) (524288 + ((idx / 32) ^^^ 1)) →
      EvalSt o f t P) :
    EvalSt o (f + 100) s P := by
  have hsb := low_sib_bound idx 5 hidx (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reducePow] at hsb
  have hL : LENGTH = 16777216 := rfl
  generalize hS : (idx / 32) ^^^ 1 = sv at hsb next
  have k0 : KeepLow s s := fun _ _ _ _ _ _ => rfl
  rw [show f + 100 = (f + 92) + 8 by omega]
  refine eval_lowAddr (h := 5) (pc := 148) hpc (by omega) (fun j hj => by interval_cases j <;> rfl)
    (by decide) (by decide) hx19 hidx hx30 ?_
  intro t1 hpc1 hx10_1 hk1 hv1
  simp only [Nat.reduceSub, Nat.reducePow] at hx10_1
  rw [hS] at hx10_1
  have K1 : KeepLow s t1 := k0.addr hk1
  have htrap1 : TrapUntouched d t1 := fun a l hl => by rw [hv1]; exact htrap a l hl
  rw [show f + 92 = (f + 45) + (2 + 3 * 15) by omega]
  refine eval_l1 15 (q := 16 * sv) (pc := 156) (hpc1.trans (pc_eq (by omega))) (by omega)
    (fun j hj => by interval_cases j <;> rfl)
    ((K1.get .x5).trans ht0) ((K1.get .x13).trans hk) ((K1.get .x11).trans hlen) hx10_1 (by omega) (by decide) htrap1 ?_
  intro t2 hpc2 hk2 hv2 hl2
  have K2 : KeepLow s t2 := K1.hash hk2
  rw [show f + 45 = (f + 21) + (3 + 3 * 7) by omega]
  refine eval_reduce 7 (src := 0) (dst := 512) (nb := 8388608 + 16 * sv) (pc := 203) (hpc2.trans (pc_eq (by omega))) (by omega)
    (fun j hj => by interval_cases j <;> rfl)
    ((K2.get .x5).trans ht0) ((K2.get .x13).trans hk) ((K2.get .x11).trans hlen)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    (fun r hr => by convert hl2 r (by omega) using 2 <;> omega) ?_
  intro t3 hpc3 hk3 hv3 hl3
  have K3 : KeepLow s t3 := K2.hash hk3
  rw [show f + 21 = (f + 9) + (3 + 3 * 3) by omega]
  refine eval_reduce 3 (src := 512) (dst := 768) (nb := 4194304 + 8 * sv) (pc := 227) (hpc3.trans (pc_eq (by omega))) (by omega)
    (fun j hj => by interval_cases j <;> rfl)
    ((K3.get .x5).trans ht0) ((K3.get .x13).trans hk) ((K3.get .x11).trans hlen)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    (fun r hr => by convert hl3 r (by omega) using 2 <;> omega) ?_
  intro t4 hpc4 hk4 hv4 hl4
  have K4 : KeepLow s t4 := K3.hash hk4
  rw [show f + 9 = (f + 3) + (3 + 3 * 1) by omega]
  refine eval_reduce 1 (src := 768) (dst := 896) (nb := 2097152 + 4 * sv) (pc := 239) (hpc4.trans (pc_eq (by omega))) (by omega)
    (fun j hj => by interval_cases j <;> rfl)
    ((K4.get .x5).trans ht0) ((K4.get .x13).trans hk) ((K4.get .x11).trans hlen)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    (fun r hr => by convert hl4 r (by omega) using 2 <;> omega) ?_
  intro t5 hpc5 hk5 hv5 hl5
  have K5 : KeepLow s t5 := K4.hash hk5
  refine eval_final (src := 896) (off := 176) (R := R) (nb := 1048576 + 2 * sv) (pc := 245) (hpc5.trans (pc_eq (by omega))) (by omega)
    (fun j hj => by interval_cases j <;> rfl)
    ((K5.get .x5).trans ht0) ((K5.get .x13).trans hk) ((K5.get .x11).trans hlen)
    (by decide) (by decide) (by decide) (by decide) ((K5.get .x15).trans hx15) hR8 hRlo (by omega)
    (by omega) (by omega) (by omega)
    (by convert hl5 0 (by omega) using 2 <;> omega) (by convert hl5 1 (by omega) using 2 <;> omega) ?_
  intro tf hpcf hkf hvf hresf
  refine next tf (hpcf.trans (pc_eq (by omega))) (K5.hash hkf) ?_ ?_
  · intro k hk1 hk2
    rw [hvf k (by omega), hv5 k (by omega), hv4 k (by omega), hv3 k (by omega), hv2 k (by omega), hv1]
  · rw [hresf]; congr 1; omega

private theorem sib_node' (idx D E : Nat) (hD : 0 < D) (hE : 16777216 = E * D) (hEven : E % 2 = 0) :
    ((16777216 + idx) / D) ^^^ 1 = E + ((idx / D) ^^^ 1) := by
  rw [hE, Nat.mul_comm, Nat.mul_add_div hD]
  exact even_add_xor1 _ _ hEven

private theorem eval_lowTree {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {f R idx : Nat} {s : MachineState} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 42))
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx) (hidx : idx < 16777216)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 9126805680)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 R) (hR8 : R % 8 = 0) (hRlo : 2048 ≤ R)
    (hRb : R + 208 ≤ 68719476736) (hRtr : 12616466432 ≤ R) (htrap : TrapUntouched d s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 248) → KeepLow s t →
      (∀ k, 8 * 2048 ≤ k → (k < 8 * (R + 48) ∨ 8 * (R + 208) ≤ k) → view t k = view s k) →
      (∀ h, 1 ≤ h → h ≤ 5 → rd (view t) (R + 16 + 32 * h) 256 =
        binHeap o.compression (leaves (C19B.Op.sparse d)) (((16777216 + idx) / 2 ^ h) ^^^ 1)) →
      EvalSt o f t P) :
    EvalSt o (f + 206) s P := by
  rw [show f + 206 = (f + 196) + 10 by omega]
  refine eval_sib1 hpc ht0 hk hlen hx19 hidx hx30 hx15 hR8 hRlo hRb htrap ?_
  intro t1 hpc1 K1 hv1 hr1
  have htrap1 : TrapUntouched d t1 := trap_of_view htrap (fun k hk1 hk2 => hv1 k hk1 (Or.inl (by omega)))
  rw [show f + 196 = (f + 180) + 16 by omega]
  refine eval_sib2 hpc1 ((K1.get .x5).trans ht0) ((K1.get .x13).trans hk) ((K1.get .x11).trans hlen)
    ((K1.get .x19).trans hx19) hidx ((K1.get .x30).trans hx30) ((K1.get .x15).trans hx15) hR8 hRlo hRb htrap1 ?_
  intro t2 hpc2 K2 hv2 hr2
  have K12 := K1.trans K2
  have htrap2 : TrapUntouched d t2 := trap_of_view htrap1 (fun k hk1 hk2 => hv2 k hk1 (Or.inl (by omega)))
  rw [show f + 180 = (f + 152) + 28 by omega]
  refine eval_sib3 hpc2 ((K12.get .x5).trans ht0) ((K12.get .x13).trans hk) ((K12.get .x11).trans hlen)
    ((K12.get .x19).trans hx19) hidx ((K12.get .x30).trans hx30) ((K12.get .x15).trans hx15) hR8 hRlo hRb htrap2 ?_
  intro t3 hpc3 K3 hv3 hr3
  have K13 := K12.trans K3
  have htrap3 : TrapUntouched d t3 := trap_of_view htrap2 (fun k hk1 hk2 => hv3 k hk1 (Or.inl (by omega)))
  rw [show f + 152 = (f + 100) + 52 by omega]
  refine eval_sib4 hpc3 ((K13.get .x5).trans ht0) ((K13.get .x13).trans hk) ((K13.get .x11).trans hlen)
    ((K13.get .x19).trans hx19) hidx ((K13.get .x30).trans hx30) ((K13.get .x15).trans hx15) hR8 hRlo hRb htrap3 ?_
  intro t4 hpc4 K4 hv4 hr4
  have K14 := K13.trans K4
  have htrap4 : TrapUntouched d t4 := trap_of_view htrap3 (fun k hk1 hk2 => hv4 k hk1 (Or.inl (by omega)))
  refine eval_sib5 hpc4 ((K14.get .x5).trans ht0) ((K14.get .x13).trans hk) ((K14.get .x11).trans hlen)
    ((K14.get .x19).trans hx19) hidx ((K14.get .x30).trans hx30) ((K14.get .x15).trans hx15) hR8 hRlo hRb htrap4 ?_
  intro t5 hpc5 K5 hv5 hr5
  refine next t5 hpc5 (K14.trans K5) ?_ ?_
  · intro k hk1 hk2
    rw [hv5 k hk1 (by omega), hv4 k hk1 (by omega), hv3 k hk1 (by omega), hv2 k hk1 (by omega),
      hv1 k hk1 (by omega)]
  · intro h h1 h5
    interval_cases h
    · rw [show R + 16 + 32 * 1 = R + 48 by omega,
        sib_node' idx (2 ^ 1) 8388608 (by decide) (by decide) (by decide)]
      have hc : rd (view t5) (R + 48) 256 = rd (view t1) (R + 48) 256 :=
        rd_congr _ _ (fun k hk1 hk2 => (hv5 k (by omega) (by omega)).trans ((hv4 k (by omega) (by omega)).trans ((hv3 k (by omega) (by omega)).trans (hv2 k (by omega) (by omega)))))
      rw [hc]
      simpa using hr1
    · rw [show R + 16 + 32 * 2 = R + 80 by omega,
        sib_node' idx (2 ^ 2) 4194304 (by decide) (by decide) (by decide)]
      have hc : rd (view t5) (R + 80) 256 = rd (view t2) (R + 80) 256 :=
        rd_congr _ _ (fun k hk1 hk2 => (hv5 k (by omega) (by omega)).trans ((hv4 k (by omega) (by omega)).trans (hv3 k (by omega) (by omega))))
      rw [hc]
      simpa using hr2
    · rw [show R + 16 + 32 * 3 = R + 112 by omega,
        sib_node' idx (2 ^ 3) 2097152 (by decide) (by decide) (by decide)]
      have hc : rd (view t5) (R + 112) 256 = rd (view t3) (R + 112) 256 :=
        rd_congr _ _ (fun k hk1 hk2 => (hv5 k (by omega) (by omega)).trans (hv4 k (by omega) (by omega)))
      rw [hc]
      simpa using hr3
    · rw [show R + 16 + 32 * 4 = R + 144 by omega,
        sib_node' idx (2 ^ 4) 1048576 (by decide) (by decide) (by decide)]
      have hc : rd (view t5) (R + 144) 256 = rd (view t4) (R + 144) 256 :=
        rd_congr _ _ (fun k hk1 hk2 => hv5 k (by omega) (by omega))
      rw [hc]
      simpa using hr4
    · rw [show R + 16 + 32 * 5 = R + 176 by omega,
        sib_node' idx (2 ^ 5) 524288 (by decide) (by decide) (by decide)]
      simpa using hr5

private theorem loopHead1_eval {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {p : Positions} {init s : MachineState} {f done rem : Nat}
    {P : MachineState → Prop}
    (hpc8 : s.pc = BitVec.ofNat 64 (4096 + 4 * 9))
    (inv : SemInv o d p init s done (rem + 1))
    (next : ∀ (t : MachineState) (idx : Index),
      idx = ((p.attach.sort (fun i j => i.val ≤ j.val))[done]'(by have := inv.bound; simpa using (show done < p.card by omega))).val →
      t.pc = BitVec.ofNat 64 (4096 + 4 * 17) →
      t.getReg .x19 = BitVec.ofNat 64 idx.val →
      t.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2)) →
      (∀ r, r ≠ .x19 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x26 → t.getReg r = s.getReg r) →
      view t = view s →
      EvalSt o f t P) :
    EvalSt o (f + 8) s P := by
  have bnd := inv.bound
  have hpcard := positions_card_le p
  have hdoneLt : done < p.card := by omega
  let iSub : Index := ((p.attach.sort (fun i j => i.val ≤ j.val))[done]'(by simpa using hdoneLt)).val
  have hiVal : iSub.val = ((p.sort (· ≤ ·))[done]'(by simpa using hdoneLt)).val := by
    have hmap := congrArg (fun xs : List Index => xs[done]?) (attach_sort_map_val p)
    have hlen1 : done < (p.attach.sort (fun i j => i.val ≤ j.val)).length := by simp [Finset.length_sort]; exact hdoneLt
    have hlen2 : done < (p.sort (· ≤ ·)).length := by simp [Finset.length_sort]; exact hdoneLt
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlen1,
      List.getElem?_eq_getElem hlen2, Option.map_some, Option.some.injEq] at hmap
    exact congrArg Fin.val hmap
  have hidx : iSub.val < 16777216 := iSub.isLt
  have hpair : iSub.val / 2 < 8388608 := by omega
  have h8al : (s.getReg .x18 + signExtend12 0#12).toNat % 8 = 0 := by
    have h0 : signExtend12 0#12 = 0#64 := rfl
    rw [inv.x18, h0, BitVec.add_zero, word_toNat_of_lt _ (by omega)]; omega
  have h8hi : (s.getReg .x18 + signExtend12 0#12).toNat + 8 ≤ 68719476736 := by
    have h0 : signExtend12 0#12 = 0#64 := rfl
    rw [inv.x18, h0, BitVec.add_zero, word_toNat_of_lt _ (by omega)]; omega
  -- 8: LD x19, 0(x18)
  refine eval_LD hpc8 (by omega) rfl (by decide) h8al h8hi ?_
  intro s9 hpc9 hx19_9 hreg9 hv9
  have hx19_9' : s9.getReg .x19 = BitVec.ofNat 64 iSub.val := by
    rw [hx19_9, inv.x18, add_ofNat_lit _ 0 (by decide), word_toNat_of_lt _ (by omega),
      Nat.add_zero, indices_rd_eq inv.idxU (by omega) (by omega), inv.idxVal done hdoneLt, ← hiVal]
  -- 9: SRLI x1, x19, 1
  refine eval_SRLI hpc9 (by omega) rfl (by decide) ?_
  intro s10 hpc10 hx1_10 hreg10 hv10
  have hx1_10' : s10.getReg .x1 = BitVec.ofNat 64 (iSub.val / 2) := by
    rw [hx1_10, hx19_9', word_srli_k _ 1 (by omega) (by decide)]; rfl
  -- 10: SLLI x2, x1, 8
  refine eval_SLLI hpc10 (by omega) rfl (by decide) ?_
  intro s11 hpc11 hx2_11 hreg11 hv11
  have hx2_11' : s11.getReg .x2 = BitVec.ofNat 64 (256 * (iSub.val / 2)) := by
    rw [hx2_11, hx1_10', word_slli_k _ 8 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx1_11 : s11.getReg .x1 = BitVec.ofNat 64 (iSub.val / 2) := (hreg11 .x1 (by decide)).trans hx1_10'
  -- 11: SLLI x3, x1, 7
  refine eval_SLLI hpc11 (by omega) rfl (by decide) ?_
  intro s12 hpc12 hx3_12 hreg12 hv12
  have hx3_12' : s12.getReg .x3 = BitVec.ofNat 64 (128 * (iSub.val / 2)) := by
    rw [hx3_12, hx1_11, word_slli_k _ 7 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx2_12 : s12.getReg .x2 = BitVec.ofNat 64 (256 * (iSub.val / 2)) := (hreg12 .x2 (by decide)).trans hx2_11'
  have hx1_12 : s12.getReg .x1 = BitVec.ofNat 64 (iSub.val / 2) := (hreg12 .x1 (by decide)).trans hx1_11
  -- 12: ADD x2, x2, x3
  refine eval_ADD hpc12 (by omega) rfl (by decide) ?_
  intro s13 hpc13 hx2_13 hreg13 hv13
  have hx2_13' : s13.getReg .x2 = BitVec.ofNat 64 (384 * (iSub.val / 2)) := by
    rw [hx2_13, hx2_12, hx3_12', ← BitVec.ofNat_add]; congr 1; omega
  have hx1_13 : s13.getReg .x1 = BitVec.ofNat 64 (iSub.val / 2) := (hreg13 .x1 (by decide)).trans hx1_12
  -- 13: SLLI x3, x1, 5
  refine eval_SLLI hpc13 (by omega) rfl (by decide) ?_
  intro s14 hpc14 hx3_14 hreg14 hv14
  have hx3_14' : s14.getReg .x3 = BitVec.ofNat 64 (32 * (iSub.val / 2)) := by
    rw [hx3_14, hx1_13, word_slli_k _ 5 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx2_14 : s14.getReg .x2 = BitVec.ofNat 64 (384 * (iSub.val / 2)) := (hreg14 .x2 (by decide)).trans hx2_13'
  -- 14: ADD x1, x2, x3
  refine eval_ADD hpc14 (by omega) rfl (by decide) ?_
  intro s15 hpc15 hx1_15 hreg15 hv15
  have hx1_15' : s15.getReg .x1 = BitVec.ofNat 64 (416 * (iSub.val / 2)) := by
    rw [hx1_15, hx2_14, hx3_14', ← BitVec.ofNat_add]; congr 1; omega
  have hkeep15 : ∀ r, r ≠ .x19 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → s15.getReg r = s.getReg r := fun r h19 h1 h2 h3 =>
    (hreg15 r h1).trans ((hreg14 r h3).trans ((hreg13 r h2).trans ((hreg12 r h3).trans
      ((hreg11 r h2).trans ((hreg10 r h1).trans (hreg9 r h19))))))
  have hx28_15 : s15.getReg .x28 = BitVec.ofNat 64 9126805504 :=
    (hkeep15 .x28 (by decide) (by decide) (by decide) (by decide)).trans inv.x28
  -- 15: ADD x26, x28, x1
  refine eval_ADD hpc15 (by omega) rfl (by decide) ?_
  intro s16 hpc16 hx26_16 hreg16 hv16
  have hx26_16' : s16.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (iSub.val / 2)) := by
    rw [hx26_16, hx28_15, hx1_15', ← BitVec.ofNat_add]
  have hx19_16 : s16.getReg .x19 = BitVec.ofNat 64 iSub.val :=
    (hreg16 .x19 (by decide)).trans ((hreg15 .x19 (by decide)).trans ((hreg14 .x19 (by decide)).trans
      ((hreg13 .x19 (by decide)).trans ((hreg12 .x19 (by decide)).trans ((hreg11 .x19 (by decide)).trans
        ((hreg10 .x19 (by decide)).trans hx19_9'))))))
  exact next s16 iSub rfl hpc16 hx19_16 hx26_16'
    (fun r h19 h1 h2 h3 h26 => (hreg16 r h26).trans (hkeep15 r h19 h1 h2 h3))
    (by rw [hv16, hv15, hv14, hv13, hv12, hv11, hv10, hv9])

/-- Lane C pair-merged salt: the opener reads the salt by index parity, from bytes `184..200` of the
inverse of the stored reply for even leaves and from bytes `0..16` for odd leaves. -/
private theorem recoverSalt_parity (d : BitVec (8 * Artifact.submission.sizes.trapdoor))
    (π : BiPermutation GradedTwoPermutation.Sampling.Block) (idx : Index) :
    recoverSalt (C19B.Op.sparse d) π idx =
      if idx.val % 2 = 0 then (π.inverse ((C19B.Op.sparse d).stored idx)).extractLsb' 1472 128
      else (π.inverse ((C19B.Op.sparse d).stored idx)).extractLsb' 0 128 := by
  unfold recoverSalt
  by_cases h : idx.val % 2 = 0
  · rw [if_pos (show c3pEven idx from h), if_pos h]
  · rw [if_neg (show ¬ c3pEven idx from h), if_neg h]

private theorem loopHead2_eval {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {f : Nat} {s : MachineState} {idx : Index} {P : MachineState → Prop}
    (hpc16 : s.pc = BitVec.ofNat 64 (4096 + 4 * 17))
    (hx5 : s.getReg .x5 = 0)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx.val)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2)))
    (htrap : TrapUntouched d s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 25) →
      t.getReg .x1 = BitVec.ofNat 64 (idx.val &&& 1) →
      (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x7 →
        r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → t.getReg r = s.getReg r) →
      (∀ k, k < 8 * 16 ∨ 8 * 400 ≤ k → view t k = view s k) →
      rd (view t) 200 128 =
        recoverSalt (C19B.Op.sparse d) (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) idx →
      EvalSt o f t P) :
    EvalSt o (f + 8) s P := by
  have hidx : idx.val < 16777216 := idx.isLt
  let par := idx.val &&& 1
  have hpar_mod : par = idx.val % 2 := Nat.and_one_is_mod idx.val
  have hpar : par < 2 := by rw [hpar_mod]; omega
  have hpair : idx.val / 2 < 8388608 := by omega
  -- 17: ANDI x1, x19, 1
  refine eval_ANDI hpc16 (by omega) rfl (by decide) ?_
  intro s25 hpc25 hx1_17 hreg25 hv25
  have hx1_25 : s25.getReg .x1 = BitVec.ofNat 64 par := by
    rw [hx1_17, hx19, word_andi1_lit idx.val (by omega)]
  have hx26_25 : s25.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2)) :=
    (hreg25 .x26 (by decide)).trans hx26
  -- 18: SUB x3, x0, x1
  refine eval_SUB hpc25 (by omega) rfl (by decide) ?_
  intro s26 hpc26 hx3_26 hreg26 hv26
  -- 19: ANDI x3, x3, 216
  refine eval_ANDI hpc26 (by omega) rfl (by decide) ?_
  intro s30 hpc30 hx3_30 hreg30 hv30
  have hx3_30' : s30.getReg .x3 = BitVec.ofNat 64 (216 * par) := by
    rw [hx3_30, hx3_26, getReg_x0, hx1_25]; exact sel216_word par hpar
  have hkeep30 : ∀ r, r ≠ .x3 → r ≠ .x4 → s30.getReg r = s25.getReg r := fun r h3 _ =>
    (hreg30 r h3).trans (hreg26 r h3)
  have hx26_30 : s30.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2)) :=
    (hkeep30 .x26 (by decide) (by decide)).trans hx26_25
  -- 20: ADD x10, x26, x3
  refine eval_ADD hpc30 (by omega) rfl (by decide) ?_
  intro s31 hpc31 hx10_31 hreg31 hv31
  have hx10_31' : s31.getReg .x10 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2) + 216 * par) := by
    rw [hx10_31, hx26_30, hx3_30', ← BitVec.ofNat_add]
  -- 21: ADDI x11, x0, 200
  refine eval_ADDI hpc31 (by omega) rfl (by decide) ?_
  intro s32 hpc32 hx11_32 hreg32 hv32
  -- 22: XORI x12, x3, 16  (x12 = 16 + 184 * par)
  refine eval_XORI hpc32 (by omega) rfl (by decide) ?_
  intro s33 hpc33 hx12_33 hreg33 hv33
  -- 23: ADDI x13, x0, 2
  refine eval_ADDI hpc33 (by omega) rfl (by decide) ?_
  intro s34 hpc34 hx13_34 hreg34 hv34
  have hkeep34 : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s34.getReg r = s30.getReg r :=
    fun r h10 h11 h12 h13 =>
      (hreg34 r h13).trans ((hreg33 r h12).trans ((hreg32 r h11).trans (hreg31 r h10)))
  have hx10_34 : s34.getReg .x10 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2) + 216 * par) :=
    (hreg34 .x10 (by decide)).trans ((hreg33 .x10 (by decide)).trans ((hreg32 .x10 (by decide)).trans hx10_31'))
  have hx11_34 : s34.getReg .x11 = 200 := by
    rw [(hreg34 .x11 (by decide)).trans ((hreg33 .x11 (by decide)).trans hx11_32), getReg_x0]; decide
  have hx3_32 : s32.getReg .x3 = BitVec.ofNat 64 (216 * par) :=
    (hreg32 .x3 (by decide)).trans ((hreg31 .x3 (by decide)).trans hx3_30')
  have hx12_34 : s34.getReg .x12 = BitVec.ofNat 64 (16 + 184 * par) := by
    rw [(hreg34 .x12 (by decide)).trans hx12_33, hx3_32]; exact selXor16_word par hpar
  have hx12nat : (s34.getReg .x12).toNat = 16 + 184 * par := by
    rw [hx12_34, word_toNat_of_lt _ (by omega)]
  have hx13_34' : s34.getReg .x13 = 2 := by
    rw [hx13_34, getReg_x0]; decide
  have hx5_34 : s34.getReg .x5 = 0 :=
    (hkeep34 .x5 (by decide) (by decide) (by decide) (by decide)).trans
      ((hkeep30 .x5 (by decide) (by decide)).trans ((hreg25 .x5 (by decide)).trans hx5))
  let rep := 9126805504 + 416 * (idx.val / 2) + 216 * par
  have h10nat : (s34.getReg .x10).toNat = rep := by
    rw [hx10_34, word_toNat_of_lt _ (by omega)]
  have hv34' : view s34 = view s := by
    rw [hv34, hv33, hv32, hv31, hv30, hv26, hv25]
  -- 24: ECALL invPerm
  refine eval_invPerm hpc34 (by omega) rfl hx5_34 hx13_34' hx11_34
    (by rw [h10nat]; omega) (by rw [hx12nat]; omega)
    (by rw [h10nat]; omega) (by rw [hx12nat]; omega) ?_
  intro s35 hpc35 hreg35 hv35
  have hst : rd (view s34) (s34.getReg .x10).toNat 1600 = (C19B.Op.sparse d).stored idx := by
    rw [h10nat, hv34', show rep = 9126805504 + 416 * (idx.val / 2) + 216 * (idx.val % 2) by
      dsimp [rep]; omega]
    exact trap_stored htrap idx
  have hv35' : view s35 = put (view s) (16 + 184 * par)
      ((BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation).inverse ((C19B.Op.sparse d).stored idx)) := by
    rw [hv35, hx12nat, hst, hv34']
  have hpw : PERMUTATION_WIDTH = 1600 := rfl
  refine next s35 hpc35
    ((hreg35 .x1).trans ((hkeep34 .x1 (by decide) (by decide) (by decide) (by decide)).trans
      ((hkeep30 .x1 (by decide) (by decide)).trans hx1_25)))
    (fun r h1 _ h3 h4 _ _ h10 h11 h12 h13 =>
      (hreg35 r).trans ((hkeep34 r h10 h11 h12 h13).trans
        ((hkeep30 r h3 h4).trans (hreg25 r h1))))
    (fun k hk => by rw [hv35', put, ite_eq_right (fun h => by rw [hpw] at h; omega)]) ?_
  rw [hv35', inside _ _ (by omega) (by first | omega | (rw [hpw]; omega)), recoverSalt_parity]
  rcases Nat.mod_two_eq_zero_or_one idx.val with h | h
  · rw [if_pos h, show 8 * (200 - (16 + 184 * par)) = 1472 by omega]
  · rw [if_neg (by omega), show 8 * (200 - (16 + 184 * par)) = 0 by omega]

private theorem loopHead3_eval {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {f done : Nat} {s : MachineState} {idx : Index} {P : MachineState → Prop}
    (hpc36 : s.pc = BitVec.ofNat 64 (4096 + 4 * 25))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * done))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx.val)
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (idx.val &&& 1))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2)))
    (hdone : done + 1 ≤ 16777216) (htrap : TrapUntouched d s)
    (hsalt : rd (view s) 200 128 =
      recoverSalt (C19B.Op.sparse d) (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) idx)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 42) →
      t.getReg .x11 = 64 → t.getReg .x13 = 0 →
      (∀ r, r ≠ .x1 → r ≠ .x27 → r ≠ .x11 → r ≠ .x13 → t.getReg r = s.getReg r) →
      (∀ k, k < 8 * (34359738368 + 560 * done) ∨
          8 * (34359738368 + 560 * done + 48) ≤ k → view t k = view s k) →
      bytesSlice t (34359738368 + 560 * done) 16 =
        GradedTwoPermutation.Sampling.Wave1B.saltBytes (recoverSalt (C19B.Op.sparse d) (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) idx) →
      bytesSlice t (34359738368 + 560 * done + 16) 32 =
        digestBytes (leaves (C19B.Op.sparse d) (mate idx)) →
      EvalSt o f t P) :
    EvalSt o (f + 17) s P := by
  have hidx : idx.val < 16777216 := idx.isLt
  -- 34..36: sib = (idx &&& 1) ^^^ 1, x27 = x26 + 32*sib
  let sib := (idx.val &&& 1) ^^^ 1
  have hsib : sib < 2 := and_xor1_lt_pow idx.val 1 (by decide)
  have hpair : idx.val / 2 < 8388608 := by omega
  refine eval_XORI hpc36 (by omega) rfl (by decide) ?_
  intro s43 hpc43 hx1_43 hreg43 hv43
  have h_xand1 : (idx.val &&& 1) ≤ 1 := Nat.and_le_right
  have hx1_43' : s43.getReg .x1 = BitVec.ofNat 64 sib := by
    rw [hx1_43, hx1, word_xori1_lit _ (by omega)]
  refine eval_SLLI hpc43 (by omega) rfl (by decide) ?_
  intro s44 hpc44 hx1_44 hreg44 hv44
  have hx1_44' : s44.getReg .x1 = BitVec.ofNat 64 (32 * sib) := by
    rw [hx1_44, hx1_43', word_slli_k _ 5 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx26_44 : s44.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2)) :=
    (hreg44 .x26 (by decide)).trans ((hreg43 .x26 (by decide)).trans hx26)
  refine eval_ADD hpc44 (by omega) rfl (by decide) ?_
  intro s45 hpc45 hx27_45 hreg45 hv45
  have hx27_45' : s45.getReg .x27 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2) + 32 * sib) := by
    rw [hx27_45, hx26_44, hx1_44', ← BitVec.ofNat_add]
  have hkeep45 : ∀ r, r ≠ .x1 → r ≠ .x27 → s45.getReg r = s.getReg r := fun r h1 h27 =>
    (hreg45 r h27).trans ((hreg44 r h1).trans (hreg43 r h1))
  have hv45s : view s45 = view s := by rw [hv45, hv44, hv43]
  have h15nat : (s45.getReg .x15).toNat = 34359738368 + 560 * done := by
    rw [hkeep45 .x15 (by decide) (by decide), hx15, word_toNat_of_lt _ (by omega)]
  -- 37..40: copy2 200(x0)->0(x15), 208(x0)->8(x15)
  refine eval_copy1 (srcOff := 200) (dstOff := 0) hpc45 (by omega) rfl rfl (by decide) (by decide)
    (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide)
    (by rw [h15nat]; omega) (by rw [h15nat]; omega) (by decide) ?_
  intro s38 hpc38 hreg38 hv38
  have h15_38 : (s38.getReg .x15).toNat = 34359738368 + 560 * done := by
    rw [hreg38 .x15 (by decide), h15nat]
  refine eval_copy1 (srcOff := 208) (dstOff := 8) hpc38 (by omega) rfl rfl (by decide) (by decide)
    (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide)
    (by rw [h15_38]; omega) (by rw [h15_38]; omega) (by decide) ?_
  intro s40 hpc40 hreg40 hv40
  have hv40' : view s40 =
      let m1 := put (view s) (34359738368 + 560 * done) (rd (view s) 200 64)
      put m1 (34359738368 + 560 * done + 8) (rd m1 208 64) := by
    rw [hv40, h15_38, getReg_x0, show (0 : Word).toNat = 0 from rfl, Nat.zero_add,
      hv38, h15nat, getReg_x0, show (0 : Word).toNat = 0 from rfl, Nat.zero_add, Nat.add_zero, hv45s]
  have hs40_dis : ∀ k, k < 8 * (34359738368 + 560 * done) ∨
      8 * (34359738368 + 560 * done + 16) ≤ k → view s40 k = view s k := by
    intro k hk; rw [hv40']; unfold put
    simp only [show ¬(8 * (34359738368 + 560 * done + 8) ≤ k ∧
        k < 8 * (34359738368 + 560 * done + 8) + 64) by omega,
      show ¬(8 * (34359738368 + 560 * done) ≤ k ∧
        k < 8 * (34359738368 + 560 * done) + 64) by omega, ite_false]
  have hsalt40 : bytesSlice s40 (34359738368 + 560 * done) 16 =
      GradedTwoPermutation.Sampling.Wave1B.saltBytes (recoverSalt (C19B.Op.sparse d) (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) idx) := by
    rw [bytesSlice_16_eq_saltBytes _ _ (by omega), hv40',
      rd_put_concat64_2 (view s) 200 (34359738368 + 560 * done) (Or.inr (by omega)), hsalt]
  have hkeep40 : ∀ r, r ≠ .x1 → r ≠ .x27 → s40.getReg r = s.getReg r := fun r h1 h27 =>
    (hreg40 r h1).trans ((hreg38 r h1).trans (hkeep45 r h1 h27))
  have hx15_45 : s40.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * done) :=
    (hkeep40 .x15 (by decide) (by decide)).trans hx15
  have hx27_40 : s40.getReg .x27 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2) + 32 * sib) :=
    (hreg40 .x27 (by decide)).trans ((hreg38 .x27 (by decide)).trans hx27_45')
  -- 41..48: copy4 x15, x27 168 16
  have h27nat : (s40.getReg .x27).toNat = 9126805504 + 416 * (idx.val / 2) + 32 * sib := by
    rw [hx27_40, word_toNat_of_lt _ (by omega)]
  have h15nat45 : (s40.getReg .x15).toNat = 34359738368 + 560 * done := by
    rw [hx15_45, word_toNat_of_lt _ (by omega)]
  refine eval_copy4 (srcOff := 176) (dstOff := 16) hpc40 (by omega)
    (fun j hj => by interval_cases j <;> rfl)
    (by decide) (by decide)
    (by rw [h27nat]; omega) (by rw [h27nat]; omega)
    (by rw [h15nat45]; omega) (by rw [h15nat45]; omega)
    (Or.inr (by rw [h15nat45, h27nat]; omega)) (by decide) (by decide) ?_
  intro s53 hpc53 hreg53 hv53_dis hv53_rd
  rw [h15nat45] at hv53_dis hv53_rd
  rw [h27nat] at hv53_rd
  -- 52: ADDI x11, x0, 64 ; 53: ADDI x13, x0, 0
  refine eval_ADDI hpc53 (by omega) rfl (by decide) ?_
  intro s54 hpc54 hx11_54 hreg54 hv54a
  refine eval_ADDI hpc54 (by omega) rfl (by decide) ?_
  intro s55 hpc55 hx13_55 hreg55 hv55a
  have hv54 : view s55 = view s53 := by rw [hv55a, hv54a]
  have hv54_dis : ∀ k, k < 8 * (34359738368 + 560 * done) ∨
      8 * (34359738368 + 560 * done + 48) ≤ k → view s55 k = view s k := by
    intro k hk; rw [hv54, hv53_dis k (by omega), hs40_dis k (by omega)]
  have hsalt54 : bytesSlice s55 (34359738368 + 560 * done) 16 =
      GradedTwoPermutation.Sampling.Wave1B.saltBytes (recoverSalt (C19B.Op.sparse d) (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) idx) := by
    have hc : bytesSlice s55 (34359738368 + 560 * done) 16 =
        bytesSlice s40 (34359738368 + 560 * done) 16 :=
      bytesSlice_congr_view (by omega) (fun k hk1 hk2 => by rw [hv54, hv53_dis k (by omega)])
    rw [hc]; exact hsalt40
  have hmate54 : bytesSlice s55 (34359738368 + 560 * done + 16) 32 =
      digestBytes (leaves (C19B.Op.sparse d) (mate idx)) := by
    rw [bytesSlice_32_eq_digestBytes _ _ (by omega), rd_congr _ _ (fun k hk1 hk2 => by rw [hv54]), hv53_rd]
    have hmdiv : (mate idx).val / 2 = idx.val / 2 := by
      change (idx.val ^^^ 1) / 2 = idx.val / 2
      rcases Nat.even_or_odd idx.val with h | h
      · rw [Nat.xor_one_of_even h]; have := Nat.even_iff.mp h; omega
      · rw [Nat.xor_one_of_odd h]; have := Nat.odd_iff.mp h; omega
    have hmpar : (mate idx).val % 2 = sib := by
      change (idx.val ^^^ 1) % 2 = (idx.val &&& 1) ^^^ 1
      rw [Nat.and_one_is_mod]
      rcases Nat.even_or_odd idx.val with h | h
      · have hm := Nat.even_iff.mp h
        rw [Nat.xor_one_of_even h, hm, show (0 ^^^ 1) = 1 from rfl]; omega
      · have hm := Nat.odd_iff.mp h
        rw [Nat.xor_one_of_odd h, hm, show (1 ^^^ 1) = 0 from rfl]; omega
    have haddr : 9126805504 + 416 * (idx.val / 2) + 32 * sib + 176 =
        9126805504 + 416 * ((mate idx).val / 2) + 176 + 32 * ((mate idx).val % 2) := by
      rw [hmdiv, hmpar]; omega
    rw [haddr]
    have hs45_s : rd (view s40) (9126805504 + 416 * ((mate idx).val / 2) + 176 + 32 * ((mate idx).val % 2)) 256 =
        rd (view s) (9126805504 + 416 * ((mate idx).val / 2) + 176 + 32 * ((mate idx).val % 2)) 256 :=
      rd_congr _ _ (fun k hk1 hk2 => hs40_dis k (Or.inl (by omega)))
    rw [hs45_s, trap_digestWindow htrap (mate idx)]
  exact next s55 hpc55
    (by rw [hreg55 .x11 (by decide), hx11_54, getReg_x0]; decide)
    (by rw [hx13_55, getReg_x0]; decide)
    (fun r h1 h27 h11 h13 => (hreg55 r h13).trans ((hreg54 r h11).trans ((hreg53 r h1).trans (hkeep40 r h1 h27))))
    hv54_dis hsalt54 hmate54

private theorem loopBody_eval {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {p : Positions} {init s : MachineState} {f done rem : Nat} {P : MachineState → Prop}
    (hpc8 : s.pc = BitVec.ofNat 64 (4096 + 4 * 9))
    (inv : SemInv o d p init s done (rem + 1))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 8) →
      SemInv o d p init t (done + 1) rem → EvalSt o f t P) :
    EvalSt o (f + 365) s P := by
  have bnd := inv.bound
  have hdone : done + 1 ≤ 16777216 := by have hp := positions_card_le p; omega
  rw [show f + 365 = (f + 357) + 8 by omega]
  refine loopHead1_eval hpc8 inv ?_
  intro s16 idx hidxEq hpc16 hx19_16 hx26_16 hkeep16 hv16
  have hidx : idx.val < 16777216 := idx.isLt
  have hx5_16 : s16.getReg .x5 = 0 := (hkeep16 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x5
  have htrap16 : TrapUntouched d s16 := fun a l hl => by rw [hv16]; exact inv.trap a l hl
  -- 16..35
  rw [show f + 357 = (f + 349) + 8 by omega]
  refine loopHead2_eval hpc16 hx5_16 hx19_16 hx26_16 htrap16 ?_
  intro s36 hpc36 hx1_36 hkeep36 hv36_dis hsalt36
  have hv36_pref : bytesSlice s36 34359738368 (560 * done) = bytesSlice s 34359738368 (560 * done) := by
    refine bytesSlice_congr_view (by omega) (fun k hk1 hk2 => ?_)
    rw [hv36_dis k (by omega), hv16]
  have htrap36 : TrapUntouched d s36 :=
    trapUntouched_put_disjoint htrap16 hv36_dis (Or.inl (by omega))
  have hx15_36 : s36.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * done) :=
    (hkeep36 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans
      ((hkeep16 .x15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x15)
  have hx19_36 : s36.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hkeep36 .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hx19_16
  have hx26_36 : s36.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2)) :=
    (hkeep36 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hx26_16
  -- 36..53
  rw [show f + 349 = (f + 332) + 17 by omega]
  refine loopHead3_eval hpc36 hx15_36 hx19_36 hx1_36 hx26_36 hdone htrap36 hsalt36 ?_
  intro s54 hpc54 hx11_54 hx13_54 hkeep54 hv54_dis hsliceSalt hsliceMate
  have hkeepAll54 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x15 ∨ r = .x16 ∨ r = .x30 ∨ r = .x21 →
      s54.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep54 _ (by decide) (by decide) (by decide) (by decide)).trans
        ((hkeep36 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans
        (hkeep16 _ (by decide) (by decide) (by decide) (by decide) (by decide)))
  have htrap54 : TrapUntouched d s54 := trapUntouched_put_disjoint htrap36 hv54_dis (Or.inr (by omega))
  have hx19_54 : s54.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hkeep54 .x19 (by decide) (by decide) (by decide) (by decide)).trans hx19_36
  -- 54..259: sibling subtrees of heights 1..5, written straight into the record
  rw [show f + 332 = (f + 126) + 206 by omega]
  refine eval_lowTree (R := 34359738368 + 560 * done) hpc54 ((hkeepAll54 .x5 (by simp)).trans inv.x5)
    hx13_54 hx11_54 hx19_54 hidx ((hkeepAll54 .x30 (by simp)).trans inv.x30)
    ((hkeepAll54 .x15 (by simp)).trans inv.x15) (by omega) (by omega) (by omega) (by omega) htrap54 ?_
  intro s260 hpc260 K260 hv260 hlow
  have hkeepAll260 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x15 ∨ r = .x16 ∨ r = .x30 ∨ r = .x21 →
      s260.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (K260.get _).trans (hkeepAll54 _ (by simp))
  have hx19_260 : s260.getReg .x19 = BitVec.ofNat 64 idx.val := (K260.get .x19).trans hx19_54
  have htrap260 : TrapUntouched d s260 :=
    trap_of_view htrap54 (fun k hk1 hk2 => hv260 k hk1 (Or.inl (by omega)))
  -- 260: ADD x20, x29, x19
  rw [show f + 126 = (f + 125) + 1 by omega]
  refine eval_ADD hpc260 (by omega) rfl (by decide) ?_
  intro s261 hpc261 hx20_261 hreg261 hv261
  have hx20_261' : s261.getReg .x20 = BitVec.ofNat 64 (16777216 + idx.val) := by
    rw [hx20_261, (hkeepAll260 .x29 (by simp)).trans inv.x29, hx19_260, ← BitVec.ofNat_add]
  have hkeep261 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x15 ∨ r = .x16 ∨ r = .x30 ∨ r = .x21 →
      s261.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hreg261 _ (by decide)).trans (hkeepAll260 _ (by simp))
  have htrap261 : TrapUntouched d s261 := fun a l hl => by rw [hv261]; exact htrap260 a l hl
  -- 261..404: eval_highSib_all 12 6
  rw [show f + 125 = (f + 4) + 11 * 11 by omega]
  refine eval_highSib_all 11 6 le_rfl (by omega) (hpc261.trans (pc_eq (by omega))) hx20_261'
    ((hkeep261 .x21 (by simp)).trans inv.x21) ((hkeep261 .x15 (by simp)).trans inv.x15) hdone htrap261 ?_
  intro s536 hpc536 hkeep536 hv536_dis hs536_hi
  -- 405: ADDI x15, x15, 560
  refine eval_ADDI hpc536 (by omega) rfl (by decide) ?_
  intro s554 hpc554 hx15_554' hreg554 hv554
  have hx15_554 : s554.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * (done + 1)) := by
    rw [hx15_554', hkeep536 .x15 (by decide) (by decide), (hkeep261 .x15 (by simp)).trans inv.x15,
      add_ofNat_lit_w _ 560 (by decide), word_toNat_of_lt _ (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hkeepAll554 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 ∨ r = .x30 ∨ r = .x21 →
      s554.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hreg554 _ (by decide)).trans ((hkeep536 _ (by decide) (by decide)).trans (hkeep261 _ (by simp)))
  -- 478: ADDI x18, x18, 8
  refine eval_ADDI hpc554 (by omega) rfl (by decide) ?_
  intro s555 hpc555 hx18_555 hreg555 hv555
  -- 479: ADDI x16, x16, -1
  refine eval_ADDI hpc555 (by omega) rfl (by decide) ?_
  intro s556 hpc556 hx16_556 hreg556 hv556
  -- 480: JAL x0 -> 7
  refine eval_JAL0 (target := 8) hpc556 (by omega) rfl (by decide) ?_
  intro s7next hpc7next hreg7next hv7next
  have hpcard := positions_card_le p
  have hrem_bnd : done + (rem + 1) ≤ 16777216 := by omega
  have hv554_to_54 : ∀ k, 8 * 2048 ≤ k → (k < 8 * (34359738368 + 560 * done + 48) ∨
      8 * (34359738368 + 560 * (done + 1)) ≤ k) → view s7next k = view s54 k := by
    intro k hk0 hk
    rw [hv7next, hv556, hv555, hv554, hv536_dis k (by omega), hv261, hv260 k hk0 (by omega)]
  have hv7_to_s : ∀ k, 8 * 2048 ≤ k → (k < 8 * (34359738368 + 560 * done) ∨
      8 * (34359738368 + 560 * (done + 1)) ≤ k) → view s7next k = view s k := by
    intro k hk0 hk
    rw [hv554_to_54 k hk0 (by omega), hv54_dis k (by omega), hv36_dis k (by omega), hv16]
  have htrapNext : TrapUntouched d s7next := by
    intro off len hlen
    have hsz : Artifact.submission.sizes.trapdoor = 4026531840 := rfl
    rw [← inv.trap off len hlen]
    refine rd_congr _ _ (fun k hk1 hk2 => hv7_to_s k (by omega) (Or.inl (by omega)))
  have hidxUNext : IndicesUntouched init s7next := by
    intro k hk1 hk2
    rw [hv7_to_s k (by omega) (Or.inl (by omega)), inv.idxU k hk1 hk2]
  have hrec7 : bytesSlice s7next (34359738368 + 560 * done) 560 =
      record (C19B.Op.sparse d) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) idx := by
    unfold record
    refine bytesSlice_record_eq s7next (34359738368 + 560 * done) _ _ ?_ ?_
    · rw [bytesSlice_congr_view (by omega) (fun k hk1 hk2 => hv554_to_54 k (by omega) (Or.inl (by omega)))]
      exact hsliceSalt
    · intro h hh
      by_cases hz : h = 0
      · subst hz; simp only [Nat.mul_zero, Nat.add_zero, ↓reduceIte]
        rw [bytesSlice_congr_view (by omega) (fun k hk1 hk2 => hv554_to_54 k (by omega) (Or.inl (by omega)))]
        exact hsliceMate
      · rw [if_neg hz]
        by_cases h5 : h ≤ 5
        · -- levels 1..5
          have hnodes_hi : nodes (C19B.Op.sparse d) o.compression (((LENGTH + idx.val) / 2 ^ h) ^^^ 1) =
              binHeap o.compression (leaves (C19B.Op.sparse d)) (((LENGTH + idx.val) / 2 ^ h) ^^^ 1) := by
            unfold nodes
            have h524 : ¬ (((LENGTH + idx.val) / 2 ^ h) ^^^ 1 < 524288) := by
              have := (bin_level_node_range idx.val hidx h (by omega) (by show h < 24; omega)).2.2.2 h5
              omega
            rw [ite_eq_right h524]
          rw [hnodes_hi]
          have hc : bytesSlice s7next (34359738368 + 560 * done + 16 + 32 * h) 32 =
              bytesSlice s260 (34359738368 + 560 * done + 16 + 32 * h) 32 :=
            bytesSlice_congr_view (by omega) (fun k hk1 hk2 => by
              rw [hv7next, hv556, hv555, hv554, hv536_dis k (by omega), hv261])
          rw [hc, bytesSlice_32_eq_digestBytes _ _ (by omega), hlow h (by omega) h5]
          rfl
        · -- levels 6..17
          have hc : bytesSlice s7next (34359738368 + 560 * done + 16 + 32 * h) 32 =
              bytesSlice s536 (34359738368 + 560 * done + 16 + 32 * h) 32 :=
            bytesSlice_congr_view (by omega) (fun k hk1 hk2 => by rw [hv7next, hv556, hv555, hv554])
          rw [hc]
          have hsj := hs536_hi (h - 6) (by omega)
          rw [show 6 + (h - 6) = h by omega] at hsj
          exact hsj
  have hprefNext : bytesSlice s7next 34359738368 (560 * (done + 1)) =
      ((p.attach.sort (fun i j => i.val ≤ j.val)).take (done + 1)).flatMap fun i =>
        record (C19B.Op.sparse d) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) i.val := by
    have hdoneLt : done < (p.attach.sort (fun i j => i.val ≤ j.val)).length := by
      have : done < p.card := by omega
      simpa using this
    rw [show 560 * (done + 1) = 560 * done + 560 by omega, bytesSlice_append,
      bytesSlice_congr_view (by omega) (fun k hk1 hk2 => hv7_to_s k (by omega) (Or.inl (by omega))),
      inv.pref, hrec7, List.take_succ_eq_append_getElem hdoneLt, List.flatMap_append,
      List.flatMap_singleton, hidxEq]
  have invNext : SemInv o d p init s7next (done + 1) rem := {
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
    x30 := (hreg7next .x30).trans ((hreg556 .x30 (by decide)).trans
      ((hreg555 .x30 (by decide)).trans ((hkeepAll554 .x30 (by simp)).trans inv.x30)))
    x21 := (hreg7next .x21).trans ((hreg556 .x21 (by decide)).trans
      ((hreg555 .x21 (by decide)).trans ((hkeepAll554 .x21 (by simp)).trans inv.x21)))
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
    trap := htrapNext
    idxU := hidxUNext
    idxOk := inv.idxOk
    idxVal := inv.idxVal
    pref := hprefNext
  }
  exact next s7next hpc7next invNext

/-! ### Exit path: the shared height-17 layer and, for one position, the height-18 layer -/

private theorem openExpected_layerA' {j : Nat} (hj : j < 512) :
    openExpected (401 + j) = layerCopyExpected j := by
  unfold openExpected
  rw [if_neg (show ¬ (401 + j < 42) by omega), if_neg (show ¬ (401 + j < 248) by omega),
    if_neg (show ¬ (401 + j = 248) by omega), if_neg (show ¬ (401 + j < 370) by omega),
    if_neg (show ¬ (401 + j < 374) by omega), if_neg (show ¬ (401 + j < 397) by omega), if_neg (show ¬ (401 + j < 401) by omega),
    if_pos (show 401 + j < 913 by omega), Nat.add_sub_cancel_left]

private theorem openExpected_layerB' {j : Nat} (hj : j < 512) :
    openExpected (917 + j) = layerCopyExpected j := by
  unfold openExpected
  rw [if_neg (show ¬ (917 + j < 42) by omega), if_neg (show ¬ (917 + j < 248) by omega),
    if_neg (show ¬ (917 + j = 248) by omega), if_neg (show ¬ (917 + j < 370) by omega),
    if_neg (show ¬ (917 + j < 374) by omega), if_neg (show ¬ (917 + j < 397) by omega), if_neg (show ¬ (917 + j < 401) by omega),
    if_neg (show ¬ (917 + j < 913) by omega), if_neg (show ¬ (917 + j < 917) by omega),
    if_pos (show 917 + j < 1429 by omega), Nat.add_sub_cancel_left]

private theorem openExpected_layerC' {j : Nat} (hj : j < 512) :
    openExpected (1435 + j) = layerCopyExpected j := by
  unfold openExpected
  rw [if_neg (show ¬ (1435 + j < 42) by omega), if_neg (show ¬ (1435 + j < 248) by omega),
    if_neg (show ¬ (1435 + j = 248) by omega), if_neg (show ¬ (1435 + j < 370) by omega),
    if_neg (show ¬ (1435 + j < 374) by omega), if_neg (show ¬ (1435 + j < 397) by omega), if_neg (show ¬ (1435 + j < 401) by omega),
    if_neg (show ¬ (1435 + j < 913) by omega), if_neg (show ¬ (1435 + j < 917) by omega),
    if_neg (show ¬ (1435 + j < 1429) by omega), if_neg (show ¬ (1435 + j < 1435) by omega),
    if_pos (show 1435 + j < 1947 by omega), Nat.add_sub_cancel_left]

private theorem eval_BNE_true {o : Oracle} {f pc : Nat} {s : MachineState} {r1 r2 : Reg}
    {imm : BitVec 13} {target : Nat} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .BNE r1 r2 imm)
    (hne : s.getReg r1 ≠ s.getReg r2)
    (ht : BitVec.ofNat 64 (4096 + 4 * pc) + imm.signExtend 64 = BitVec.ofNat 64 (4096 + 4 * target))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * target) →
      (∀ r, t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P := by
  have hb : (s.getReg r1 != s.getReg r2) = true := bne_iff_ne.mpr hne
  have hexc : execInstrBr s (.BNE r1 r2 imm) = s.setPC (BitVec.ofNat 64 (4096 + 4 * target)) := by
    simp only [execInstrBr, hb, ite_true, hpc]
    change s.setPC (BitVec.ofNat 64 (4096 + 4 * pc) + imm.signExtend 64) = _
    rw [ht]
  exact eval_plain hpc hlt hi rfl rfl (by
    rw [hexc]; exact next _ rfl (fun _ => rfl) rfl)

private theorem eval_BNE_false {o : Oracle} {f pc : Nat} {s : MachineState} {r1 r2 : Reg}
    {imm : BitVec 13} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006)
    (hi : openExpected pc = .BNE r1 r2 imm)
    (heq : s.getReg r1 = s.getReg r2)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P := by
  have hb : (s.getReg r1 != s.getReg r2) = false := by simp [heq]
  have hexc : execInstrBr s (.BNE r1 r2 imm) = s.setPC (s.pc + 4) := by
    simp only [execInstrBr, hb, Bool.false_eq_true, ite_false]
  exact eval_plain hpc hlt hi rfl rfl (by
    rw [hexc]; exact next _ (by change s.pc + 4 = _; rw [hpc, pc_add4]) (fun _ => rfl) rfl)

private theorem eval_layerCopy (B S n w : Nat) {o : Oracle} {f R : Nat} {s : MachineState}
    {P : MachineState → Prop}
    (hB : ∀ j, j < 512 → openExpected (B + j) = layerCopyExpected j) (hBlt : B + 512 ≤ 2006)
    (hw : w + n ≤ 256)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * (B + 2 * w)))
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 S) (hS8 : S % 8 = 0) (hShi : S + 2048 ≤ 68719476736)
    (hSR : S + 2048 ≤ R)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 R) (hR8 : R % 8 = 0) (hRlo : 17179869184 ≤ R)
    (hRhi : R + 2048 ≤ 68719476736)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (B + 2 * (w + n))) →
      (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) →
      (∀ k, k < 8 * (R + 8 * w) ∨ 8 * (R + 8 * (w + n)) ≤ k → view t k = view s k) →
      (∀ v, w ≤ v → v < w + n → rd (view t) (R + 8 * v) 64 = rd (view s) (S + 8 * v) 64) →
      EvalSt o f t P) :
    EvalSt o (f + 2 * n) s P := by
  induction n generalizing w s with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at next ⊢
    exact next s hpc (fun _ _ => rfl) (fun _ _ => rfl) (fun v h1 h2 => absurd h2 (by omega))
  | succ n ih =>
    rw [show f + 2 * (n + 1) = (f + 2 * n) + 2 by omega]
    have h27 : (s.getReg .x27).toNat = S := by rw [hx27, word_toNat_of_lt _ (by omega)]
    have h15 : (s.getReg .x15).toNat = R := by rw [hx15, word_toNat_of_lt _ (by omega)]
    refine eval_copy1 (srcOff := 8 * w) (dstOff := 8 * w) hpc (by omega)
      (by rw [hB _ (by omega)]; unfold layerCopyExpected
          rw [if_pos (by omega), show 2 * w / 2 = w by omega])
      (by rw [show B + 2 * w + 1 = B + (2 * w + 1) by omega, hB _ (by omega)]
          unfold layerCopyExpected
          rw [if_neg (by omega), show (2 * w + 1) / 2 = w by omega])
      (by omega) (by omega) (by rw [h27]; omega) (by rw [h27]; omega)
      (by rw [h15]; omega) (by rw [h15]; omega) (by decide) ?_
    intro s1 hpc1 hreg1 hv1
    rw [h15, h27] at hv1
    have hv1_out : ∀ k, k < 8 * (R + 8 * w) ∨ 8 * (R + 8 * w) + 64 ≤ k → view s1 k = view s k := by
      intro k hk
      rw [hv1, put, ite_eq_right (fun h => by omega)]
    refine ih (w + 1) (by omega) (hpc1.trans (by congr 2)) ((hreg1 .x27 (by decide)).trans hx27)
      ((hreg1 .x15 (by decide)).trans hx15) ?_
    intro t hpct hregt hvt_dis hvt_vals
    refine next t (hpct.trans (by congr 2; omega)) (fun r hr => (hregt r hr).trans (hreg1 r hr)) ?_ ?_
    · intro k hk
      rw [hvt_dis k (by omega), hv1_out k (by omega)]
    · intro v hv1' hv2'
      by_cases hvw : v = w
      · subst hvw
        have hc : rd (view t) (R + 8 * v) 64 = rd (view s1) (R + 8 * v) 64 :=
          rd_congr _ _ (fun k hk1 hk2 => hvt_dis k (Or.inl (by omega)))
        rw [hc, hv1]; erw [selfRead]
      · rw [hvt_vals v (by omega) (by omega)]
        exact rd_congr _ _ (fun k hk1 hk2 => hv1_out k (Or.inl (by omega)))

private theorem layer_gen {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {s t : MachineState} {R N0 cnt : Nat} (hR : R + 32 * cnt ≤ 68719476736) (hN : N0 + cnt ≤ 524288)
    (ht : TrapUntouched d s)
    (hv : ∀ v, v < 4 * cnt → rd (view t) (R + 8 * v) 64 = rd (view s) (8589934592 + 32 * N0 + 8 * v) 64) :
    bytesSlice t R (32 * cnt) =
      (List.range cnt).flatMap fun j => digestBytes (nodes (C19B.Op.sparse d) o.compression (N0 + j)) := by
  refine bytesSlice_tail_eq t R (fun j => nodes (C19B.Op.sparse d) o.compression (N0 + j)) cnt ?_
  intro j hj
  rw [bytesSlice_32_eq_digestBytes _ _ (by omega)]
  congr 1
  have h4 : ∀ (m : Mem) (a : Nat), rd m a 256 =
      rd m (a + 24) 64 ++ (rd m (a + 16) 64 ++ (rd m (a + 8) 64 ++ rd m a 64)) := by
    intro m a
    rw [concatRead m a 24 64, concatRead m a 16 64, concatRead m a 8 64]
  have hw : ∀ q < 4, rd (view t) (R + 32 * j + 8 * q) 64 =
      rd (view s) (8589934592 + 32 * (N0 + j) + 8 * q) 64 := by
    intro q hq
    have := hv (4 * j + q) (by omega)
    rw [show R + 8 * (4 * j + q) = R + 32 * j + 8 * q by omega,
      show 8589934592 + 32 * N0 + 8 * (4 * j + q) = 8589934592 + 32 * (N0 + j) + 8 * q by omega] at this
    exact this
  have hread : rd (view t) (R + 32 * j) 256 = rd (view s) (8589934592 + 32 * (N0 + j)) 256 := by
    rw [h4, h4]
    have e0 := hw 0 (by omega); have e1 := hw 1 (by omega)
    have e2 := hw 2 (by omega); have e3 := hw 3 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at e0 e1
    rw [e0, e1, show R + 32 * j + 16 = R + 32 * j + 8 * 2 by omega, e2,
      show R + 32 * j + 24 = R + 32 * j + 8 * 3 by omega, e3]
  rw [hread]
  have hsz : Artifact.submission.sizes.trapdoor = 4026531840 := rfl
  have htr := ht (32 * (N0 + j)) 32 (by rw [hsz]; omega)
  rw [htr]
  unfold nodes
  rw [if_pos (by omega)]
  rfl

private theorem eval_exitFinal {o : Oracle} {f L : Nat} {s : MachineState} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1949))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + L))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 34359738368) (hL : L + 34359738368 < 2 ^ 64)
    (next : ∀ t : MachineState, t.getReg .x11 = BitVec.ofNat 64 L → view t = view s → P t) :
    EvalSt o (f + 4) s P := by
  refine eval_SUB hpc (by omega) rfl (by decide) ?_
  intro s1 hpc1 hx11_1 hreg1 hv1
  have hx11_1' : s1.getReg .x11 = BitVec.ofNat 64 L := by
    rw [hx11_1, hx15, hx25]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega),
      word_toNat_of_lt _ (by omega)]
    omega
  refine eval_ADDI hpc1 (by omega) rfl (by decide) ?_
  intro s2 hpc2 hx5_2 hreg2 hv2
  refine eval_ADDI hpc2 (by omega) rfl (by decide) ?_
  intro s3 hpc3 hx10_3 hreg3 hv3
  have hx5_3 : s3.getReg .x5 = 1 := by
    rw [hreg3 .x5 (by decide), hx5_2, getReg_x0]; decide
  refine eval_halt hpc3 (by omega) rfl hx5_3 ?_
  exact next s3 ((hreg3 .x11 (by decide)).trans ((hreg2 .x11 (by decide)).trans hx11_1'))
    (by rw [hv3, hv2, hv1])


/-! ### c2 exit semantics (`k = 128`) -/

private theorem eval_fuel {o : Oracle} {s : MachineState} {P : MachineState → Prop} {F : Nat}
    (n : Nat) (h : n ≤ F) (k : ∀ f, EvalSt o (f + n) s P) : EvalSt o F s P := by
  have := k (F - n); rwa [Nat.sub_add_cancel h] at this

private theorem toNat_ofNat_lt' {v : Nat} (hv : v < 2 ^ 64) {x : BitVec 64} (hx : x = BitVec.ofNat 64 v) :
    x.toNat = v := by rw [hx, word_toNat_of_lt _ hv]

private theorem addr_lit' (x : BitVec 64) (b v : Nat) (hb : b < 2048) (hx : x.toNat = v)
    (hv : v + b < 2 ^ 64) : (x + signExtend12 (OfNat.ofNat b : BitVec 12)).toNat = v + b := by
  rw [add_ofNat_lit_w x b hb, hx, word_toNat_of_lt _ hv]

private theorem reg_lit' (x : BitVec 64) (b v : Nat) (hb : b < 2048) (hx : x = BitVec.ofNat 64 v)
    (hv : v + b < 2 ^ 64) : x + signExtend12 (OfNat.ofNat b : BitVec 12) = BitVec.ofNat 64 (v + b) := by
  rw [add_ofNat_lit_w x b hb, hx, word_toNat_of_lt _ (by omega)]

private theorem ofNat_ne_of_lt' {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro e
  have := congrArg BitVec.toNat e
  rw [word_toNat_of_lt _ ha, word_toNat_of_lt _ hb] at this
  exact h this

/-- Memory frame: agreement outside `[lo, hi)` bytes. -/
private def FrameOut (lo hi : Nat) (s t : MachineState) : Prop :=
  ∀ k, k < 8 * lo ∨ 8 * hi ≤ k → view t k = view s k

private theorem zLoop_eval (n K : Nat) {o : Oracle} {s0 s : MachineState} {P : MachineState → Prop}
    (hn : 0 < n) (hn' : n ≤ 128)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1961))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (34359869440 + 8 * (128 - n)))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 34359870464)
    (hz : ∀ q, q < 128 - n → rd (view s) (34359869440 + 8 * q) 64 = 0 ∧
      rd (view s) (34359870464 + 8 * q) 64 = 0)
    (hfr : FrameOut 34359869440 34359871488 s0 s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 1965) →
      (∀ r, r ≠ .x6 → t.getReg r = s.getReg r) →
      (∀ q, q < 128 → rd (view t) (34359869440 + 8 * q) 64 = 0 ∧
        rd (view t) (34359870464 + 8 * q) 64 = 0) →
      FrameOut 34359869440 34359871488 s0 t → ∀ F, K ≤ F → EvalSt o F t P) :
    ∀ F, 4 * n + K ≤ F → EvalSt o F s P := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    intro F hF
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 4 := ⟨F - 4, by omega⟩
    have h6 : (s.getReg .x6).toNat = 34359869440 + 8 * (128 - (n + 1)) := toNat_ofNat_lt' (by omega) hx6
    refine eval_SD hpc (by omega) rfl (by rw [addr_lit' _ 0 _ (by omega) h6 (by omega)]; omega)
      (by rw [addr_lit' _ 0 _ (by omega) h6 (by omega)]; omega) ?_
    intro s1 hpc1 hreg1 hv1
    have h6' : (s1.getReg .x6).toNat = 34359869440 + 8 * (128 - (n + 1)) := by rw [hreg1]; exact h6
    refine eval_SD hpc1 (by omega) rfl (by rw [addr_lit' _ 1024 _ (by omega) h6' (by omega)]; omega)
      (by rw [addr_lit' _ 1024 _ (by omega) h6' (by omega)]; omega) ?_
    intro s2 hpc2 hreg2 hv2
    refine eval_ADDI hpc2 (by omega) rfl (by decide) ?_
    intro s3 hpc3 hx6_3 hreg3 hv3
    have hv3' : view s3 = put (put (view s) (34359869440 + 8 * (128 - (n + 1))) (0 : BitVec 64))
        (34359870464 + 8 * (128 - (n + 1))) (0 : BitVec 64) := by
      rw [hv3, hv2, hreg1 .x6, addr_lit' _ 1024 _ (by omega) h6 (by omega), hv1,
        addr_lit' _ 0 _ (by omega) h6 (by omega)]
      rw [show 34359869440 + 8 * (128 - (n + 1)) + 1024 = 34359870464 + 8 * (128 - (n + 1)) by omega,
        Nat.add_zero]
      rfl
    have hx6_3' : s3.getReg .x6 = BitVec.ofNat 64 (34359869440 + 8 * (128 - n)) := by
      rw [hx6_3, hreg2, hreg1, reg_lit' _ 8 _ (by omega) hx6 (by omega)]
      try (exact congrArg (BitVec.ofNat 64) (by omega))
    have hx8_3 : s3.getReg .x8 = BitVec.ofNat 64 34359870464 := by
      rw [hreg3 .x8 (by decide), hreg2, hreg1, hx8]
    have hz3 : ∀ q, q < 128 - n → rd (view s3) (34359869440 + 8 * q) 64 = 0 ∧
        rd (view s3) (34359870464 + 8 * q) 64 = 0 := by
      intro q hq
      rw [hv3']
      by_cases hqe : q = 128 - (n + 1)
      · subst hqe
        refine ⟨?_, selfRead _ _ _⟩
        rw [far _ _ (by omega), selfRead]
      · rw [far _ _ (by omega), far _ _ (by omega), far _ _ (by omega), far _ _ (by omega)]
        exact hz q (by omega)
    have hfr3 : FrameOut 34359869440 34359871488 s0 s3 := by
      intro k hk
      rw [hv3']; unfold put
      rw [if_neg (by omega), if_neg (by omega)]
      exact hfr k hk
    have hk3 : ∀ r, r ≠ .x6 → s3.getReg r = s.getReg r := fun r hr => by rw [hreg3 r hr, hreg2, hreg1]
    by_cases hlast : n = 0
    · subst hlast
      have heq : s3.getReg .x6 = s3.getReg .x8 := by rw [hx6_3', hx8_3]
      refine eval_BNE_false hpc3 (by omega) rfl heq ?_
      intro s4 hpc4 hreg4 hv4
      refine next s4 hpc4 (fun r hr => by rw [hreg4, hk3 r hr]) (fun q hq => by rw [hv4]; exact hz3 q (by omega))
        (fun k hk => by rw [hv4]; exact hfr3 k hk) f (by omega)
    · have hne : s3.getReg .x6 ≠ s3.getReg .x8 := by
        rw [hx6_3', hx8_3]; exact ofNat_ne_of_lt' (by omega) (by omega) (by omega)
      refine eval_BNE_true (target := 1961) hpc3 (by omega) rfl hne (by decide) ?_
      intro s4 hpc4 hreg4 hv4
      refine ih (s := s4) (by omega) (by omega) hpc4 (by rw [hreg4]; exact hx6_3') (by rw [hreg4]; exact hx8_3)
        (fun q hq => by rw [hv4]; exact hz3 q hq) (fun k hk => by rw [hv4]; exact hfr3 k hk) ?_ f (by omega)
      intro t hpct hregt hzt hfrt
      exact next t hpct (fun r hr => by rw [hregt r hr, hreg4, hk3 r hr]) hzt hfrt

private theorem knLoop_eval (ps : List Nat) (n K : Nat) {o : Oracle} {s0 s : MachineState}
    {P : MachineState → Prop}
    (hn : 0 < n) (hn' : n ≤ 128)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1971))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (17179869184 + 8 * (128 - n)))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (34359870464 + 8 * (nfUpTo ps (128 - n)).length))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (34359738896 + 560 * (128 - n)))
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 17179870208)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 34359869440)
    (hx31 : s.getReg .x31 = BitVec.ofNat 64 1)
    (hx17 : s.getReg .x17 = if 128 - n = 0 then BitVec.ofNat 64 (2 ^ 64 - 1)
      else BitVec.ofNat 64 (grp (ps.getD (128 - n - 1) 0)))
    (hidx : ∀ i, i < 128 → rd (view s0) (17179869184 + 8 * i) 64 = BitVec.ofNat 64 (ps.getD i 0) ∧
      ps.getD i 0 < 16777216)
    (hmark : ∀ g, g < 128 → rd (view s) (34359869440 + 8 * g) 64 =
      if covUpTo ps (128 - n) g then BitVec.ofNat 64 1 else 0)
    (hA : ∀ q, q < 128 → rd (view s) (34359870464 + 8 * q) 64 =
      if q < (nfUpTo ps (128 - n)).length then
        BitVec.ofNat 64 (34359738896 + 560 * (nfUpTo ps (128 - n)).getD q 0) else 0)
    (hfr : FrameOut 34359869440 34359871488 s0 s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 1983) →
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x14 → q ≠ .x17 → q ≠ .x22 → q ≠ .x23 → t.getReg q = s.getReg q) →
      (∀ g, g < 128 → rd (view t) (34359869440 + 8 * g) 64 = if covB ps g then BitVec.ofNat 64 1 else 0) →
      (∀ q, q < 128 → rd (view t) (34359870464 + 8 * q) 64 =
        if q < (nfList ps).length then BitVec.ofNat 64 (34359738896 + 560 * (nfList ps).getD q 0) else 0) →
      FrameOut 34359869440 34359871488 s0 t → ∀ F, K ≤ F → EvalSt o F t P) :
    ∀ F, 12 * n + K ≤ F → EvalSt o F s P := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    intro F hF
    have j_lt : 128 - (n + 1) < 128 := by omega
    set j := 128 - (n + 1) with hj
    have hj1 : 128 - n = j + 1 := by omega
    obtain ⟨hidxj, hpsj⟩ := hidx j j_lt
    have h14 : (s.getReg .x14).toNat = 17179869184 + 8 * j := toNat_ofNat_lt' (by omega) hx14
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 6 := ⟨F - 6, by omega⟩
    -- 1971: LD x1, 0(x14)
    refine eval_LD hpc (by omega) rfl (by decide) (by rw [addr_lit' _ 0 _ (by omega) h14 (by omega)]; omega)
      (by rw [addr_lit' _ 0 _ (by omega) h14 (by omega)]; omega) ?_
    intro s1 hpc1 hx1_1 hreg1 hv1
    have hx1_1' : s1.getReg .x1 = BitVec.ofNat 64 (ps.getD j 0) := by
      rw [hx1_1, addr_lit' _ 0 _ (by omega) h14 (by omega), Nat.add_zero, ← hidxj]
      exact rd_congr _ _ (fun k hk1 hk2 => hfr k (Or.inl (by omega)))
    -- 1972: SRLI x1, x1, 17
    refine eval_SRLI hpc1 (by omega) rfl (by decide) ?_
    intro s2 hpc2 hx1_2 hreg2 hv2
    have hg128 : grp (ps.getD j 0) < 128 := by unfold grp; omega
    have hx1_2' : s2.getReg .x1 = BitVec.ofNat 64 (grp (ps.getD j 0)) := by
      rw [hx1_2, hx1_1', word_srli_bv _ _ (by omega)]
      rfl
    -- 1973: SLLI x2, x1, 3 ; 1974: ADD x2, x2, x7
    refine eval_SLLI hpc2 (by omega) rfl (by decide) ?_
    intro s3 hpc3 hx2_3 hreg3 hv3
    refine eval_ADD hpc3 (by omega) rfl (by decide) ?_
    intro s4 hpc4 hx2_4 hreg4 hv4
    have hx2_4' : s4.getReg .x2 = BitVec.ofNat 64 (34359869440 + 8 * grp (ps.getD j 0)) := by
      rw [hx2_4, hx2_3, hx1_2', word_slli_bv _ _ (by omega), hreg3 .x7 (by decide), hreg2 .x7 (by decide),
        hreg1 .x7 (by decide), hx7, ← BitVec.ofNat_add]
      congr 1
      rw [show BitVec.toNat (3 : BitVec 6) = 3 from rfl]; ring
    have h2 : (s4.getReg .x2).toNat = 34359869440 + 8 * grp (ps.getD j 0) := toNat_ofNat_lt' (by omega) hx2_4'
    -- 1975: SD x31, 0(x2)
    refine eval_SD hpc4 (by omega) rfl (by rw [addr_lit' _ 0 _ (by omega) h2 (by omega)]; omega)
      (by rw [addr_lit' _ 0 _ (by omega) h2 (by omega)]; omega) ?_
    intro s5 hpc5 hreg5 hv5
    have hx31_4 : s4.getReg .x31 = BitVec.ofNat 64 1 := by
      rw [hreg4 .x31 (by decide), hreg3 .x31 (by decide), hreg2 .x31 (by decide), hreg1 .x31 (by decide), hx31]
    have hv5' : view s5 = put (view s) (34359869440 + 8 * grp (ps.getD j 0)) (BitVec.ofNat 64 1) := by
      rw [hv5, addr_lit' _ 0 _ (by omega) h2 (by omega), Nat.add_zero, hx31_4, hv4, hv3, hv2, hv1]
    have hk5 : ∀ q, q ≠ .x1 → q ≠ .x2 → s5.getReg q = s.getReg q := fun q h1 h2' => by
      rw [hreg5, hreg4 q h2', hreg3 q h2', hreg2 q h1, hreg1 q h1]
    have hx1_5 : s5.getReg .x1 = BitVec.ofNat 64 (grp (ps.getD j 0)) := by
      rw [hreg5, hreg4 .x1 (by decide), hreg3 .x1 (by decide), hx1_2']
    have hmark5 : ∀ g, g < 128 → rd (view s5) (34359869440 + 8 * g) 64 =
        if covUpTo ps (j + 1) g then BitVec.ofNat 64 1 else 0 := by
      intro g hg
      rw [hv5', covUpTo_succ]
      by_cases hgg : g = grp (ps.getD j 0)
      · subst hgg; rw [selfRead]; simp
      · rw [far _ _ (by omega), hmark g hg]
        have : (grp (ps.getD j 0) == g) = false := beq_eq_false_iff_ne.mpr (fun h => hgg h.symm)
        rw [this, Bool.or_false]
    have hA5 : ∀ q, q < 128 → rd (view s5) (34359870464 + 8 * q) 64 = rd (view s) (34359870464 + 8 * q) 64 := by
      intro q hq; rw [hv5', far _ _ (by omega)]
    have hfr5 : FrameOut 34359869440 34359871488 s0 s5 := by
      intro k hk; rw [hv5']; unfold put; rw [if_neg (by omega)]; exact hfr k hk
    -- `nfB ps j` is exactly the branch condition
    have hnf_iff : nfB ps j = true ↔ s5.getReg .x1 = s5.getReg .x17 := by
      rw [hx1_5, hk5 .x17 (by decide) (by decide), hx17]
      unfold nfB
      by_cases hj0 : j = 0
      · have : 128 - (n + 1) = 0 := hj0
        have hg0 : grp (ps.getD 0 0) < 128 := by
          have := (hidx 0 (by omega)).2; unfold grp; omega
        simp only [hj0, if_pos this, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true,
          false_iff]
        exact ofNat_ne_of_lt' (by omega) (by omega) (by omega)
      · have : ¬ (128 - (n + 1) = 0) := hj0
        rw [if_neg this]
        simp only [show 0 < j by omega, decide_true, Bool.true_and, beq_iff_eq]
        constructor
        · intro h; rw [h]
        · intro h
          have h' := congrArg BitVec.toNat h
          have hp : ps.getD (j - 1) 0 < 16777216 := (hidx (j - 1) (by omega)).2
          have : grp (ps.getD (j - 1) 0) < 128 := by unfold grp; omega
          rw [word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega)] at h'
          exact h'
    -- the tail `KN1` from 1979
    have tail : ∀ (s6 : MachineState), s6.pc = BitVec.ofNat 64 (4096 + 4 * 1979) →
        (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x22 → s6.getReg q = s.getReg q) →
        s6.getReg .x1 = BitVec.ofNat 64 (grp (ps.getD j 0)) →
        s6.getReg .x22 = BitVec.ofNat 64 (34359870464 + 8 * (nfUpTo ps (j + 1)).length) →
        (∀ g, g < 128 → rd (view s6) (34359869440 + 8 * g) 64 =
          if covUpTo ps (j + 1) g then BitVec.ofNat 64 1 else 0) →
        (∀ q, q < 128 → rd (view s6) (34359870464 + 8 * q) 64 =
          if q < (nfUpTo ps (j + 1)).length then
            BitVec.ofNat 64 (34359738896 + 560 * (nfUpTo ps (j + 1)).getD q 0) else 0) →
        FrameOut 34359869440 34359871488 s0 s6 →
        ∀ F, 4 + 12 * n + K ≤ F → EvalSt o F s6 P := by
      intro s6 hpc6 hk6 hx1_6 hx22_6 hm6 hA6 hfr6 F6 hF6
      obtain ⟨f6, rfl⟩ : ∃ f6, F6 = f6 + 4 := ⟨F6 - 4, by omega⟩
      refine eval_ADDI hpc6 (by omega) rfl (by decide) ?_
      intro s7 hpc7 hx17_7 hreg7 hv7
      refine eval_ADDI hpc7 (by omega) rfl (by decide) ?_
      intro s8 hpc8 hx23_8 hreg8 hv8
      refine eval_ADDI hpc8 (by omega) rfl (by decide) ?_
      intro s9 hpc9 hx14_9 hreg9 hv9
      have hv96 : view s9 = view s6 := by rw [hv9, hv8, hv7]
      have hx14_9' : s9.getReg .x14 = BitVec.ofNat 64 (17179869184 + 8 * (128 - n)) := by
        rw [hx14_9, hreg8 .x14 (by decide), hreg7 .x14 (by decide), hk6 .x14 (by decide) (by decide) (by decide),
          reg_lit' _ 8 _ (by omega) hx14 (by omega)]
        try (exact congrArg (BitVec.ofNat 64) (by omega))
      have hx23_9 : s9.getReg .x23 = BitVec.ofNat 64 (34359738896 + 560 * (128 - n)) := by
        rw [hreg9 .x23 (by decide), hx23_8, hreg7 .x23 (by decide), hk6 .x23 (by decide) (by decide) (by decide),
          reg_lit' _ 560 _ (by omega) hx23 (by omega)]
        try (exact congrArg (BitVec.ofNat 64) (by omega))
      have hx17_9 : s9.getReg .x17 = BitVec.ofNat 64 (grp (ps.getD j 0)) := by
        rw [hreg9 .x17 (by decide), hreg8 .x17 (by decide), hx17_7, hx1_6]
        rw [show signExtend12 0 = (0 : BitVec 64) by decide]; simp
      have hk9 : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x14 → q ≠ .x17 → q ≠ .x22 → q ≠ .x23 →
          s9.getReg q = s.getReg q := fun q h1 h2' h14 h17 h22 h23 => by
        rw [hreg9 q h14, hreg8 q h23, hreg7 q h17, hk6 q h1 h2' h22]
      have hx24_9 : s9.getReg .x24 = BitVec.ofNat 64 17179870208 := by
        rw [hk9 .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx24]
      by_cases hlast : n = 0
      · subst hlast
        have heq : s9.getReg .x14 = s9.getReg .x24 := by rw [hx14_9', hx24_9]
        refine eval_BNE_false hpc9 (by omega) rfl heq ?_
        intro s10 hpc10 hreg10 hv10
        have hj127 : j + 1 = 128 := by omega
        refine next s10 hpc10 (fun q h1 h2' h14 h17 h22 h23 => by rw [hreg10, hk9 q h1 h2' h14 h17 h22 h23])
          (fun g hg => by rw [hv10, hv96, hm6 g hg, covB_eq, hj127])
          (fun q hq => by rw [hv10, hv96, hA6 q hq, nfList_eq, hj127]) (fun k hk => by rw [hv10, hv96]; exact hfr6 k hk)
          f6 (by omega)
      · have hne : s9.getReg .x14 ≠ s9.getReg .x24 := by
          rw [hx14_9', hx24_9]; exact ofNat_ne_of_lt' (by omega) (by omega) (by omega)
        refine eval_BNE_true (target := 1971) hpc9 (by omega) rfl hne (by decide) ?_
        intro s10 hpc10 hreg10 hv10
        refine ih (s := s10) (by omega) (by omega) hpc10 (by rw [hreg10]; exact hx14_9')
          (by rw [hreg10, hreg9 .x22 (by decide), hreg8 .x22 (by decide), hreg7 .x22 (by decide), hx22_6, hj1])
          (by rw [hreg10]; exact hx23_9) (by rw [hreg10]; exact hx24_9)
          (by rw [hreg10, hk9 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx7)
          (by rw [hreg10, hk9 .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx31)
          (by rw [hreg10, hx17_9, if_neg (by omega), hj1]; rfl)
          (fun g hg => by rw [hv10, hv96, hm6 g hg, hj1]) (fun q hq => by rw [hv10, hv96, hA6 q hq, hj1])
          (fun k hk => by rw [hv10, hv96]; exact hfr6 k hk) ?_ f6 (by omega)
        intro t hpct hkt hmt hAt hfrt
        exact next t hpct (fun q h1 h2' h14 h17 h22 h23 => by
          rw [hkt q h1 h2' h14 h17 h22 h23, hreg10, hk9 q h1 h2' h14 h17 h22 h23]) hmt hAt hfrt
    -- 1976: BNE x1, x17
    have hlenj : (nfUpTo ps j).length ≤ j := by
      unfold nfUpTo
      exact (List.length_filter_le _ _).trans (by simp)
    by_cases hfirst : s5.getReg .x1 = s5.getReg .x17
    · -- non-first record: list its slot 16
      have hnf : nfB ps j = true := hnf_iff.mpr hfirst
      refine eval_BNE_false hpc5 (by omega) rfl hfirst ?_
      intro s6 hpc6 hreg6 hv6
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
      have h22 : (s6.getReg .x22).toNat = 34359870464 + 8 * (nfUpTo ps j).length := by
        rw [hreg6, hk5 .x22 (by decide) (by decide)]; exact toNat_ofNat_lt' (by omega) hx22
      refine eval_SD hpc6 (by omega) rfl (by rw [addr_lit' _ 0 _ (by omega) h22 (by omega)]; omega)
        (by rw [addr_lit' _ 0 _ (by omega) h22 (by omega)]; omega) ?_
      intro s7 hpc7 hreg7 hv7
      refine eval_ADDI hpc7 (by omega) rfl (by decide) ?_
      intro s8 hpc8 hx22_8 hreg8 hv8
      have hx23_6 : s6.getReg .x23 = BitVec.ofNat 64 (34359738896 + 560 * j) := by
        rw [hreg6, hk5 .x23 (by decide) (by decide), hx23]
      have hv8' : view s8 = put (view s5) (34359870464 + 8 * (nfUpTo ps j).length)
          (BitVec.ofNat 64 (34359738896 + 560 * j)) := by
        rw [hv8, hv7, addr_lit' _ 0 _ (by omega) h22 (by omega), Nat.add_zero, hx23_6, hv6]
      have hsucc : nfUpTo ps (j + 1) = nfUpTo ps j ++ [j] := by rw [nfUpTo_succ, if_pos hnf]
      refine tail s8 hpc8 (fun q h1 h2' h22' => by rw [hreg8 q h22', hreg7, hreg6, hk5 q h1 h2'])
        (by rw [hreg8 .x1 (by decide), hreg7, hreg6, hx1_5])
        (by rw [hx22_8, hreg7, reg_lit' _ 8 _ (by omega) (by rw [hreg6, hk5 .x22 (by decide) (by decide), hx22])
              (by omega), hsucc, List.length_append]
            exact congrArg (BitVec.ofNat 64) (by simp only [List.length_singleton]; omega))
        (fun g hg => by rw [hv8', far _ _ (by omega)]; exact hmark5 g hg) ?_
        (fun k hk => by rw [hv8']; unfold put; rw [if_neg (by omega)]; exact hfr5 k hk) f' (by omega)
      intro q hq
      rw [hv8', hsucc, List.length_append, List.length_singleton]
      by_cases hqe : q = (nfUpTo ps j).length
      · subst hqe
        rw [selfRead, if_pos (by omega), List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
        rfl
      · rw [far _ _ (by omega), hA5 q hq, hA q hq]
        by_cases hql : q < (nfUpTo ps j).length
        · rw [if_pos hql, if_pos (by omega), List.getD_append _ _ _ _ hql]
        · rw [if_neg hql, if_neg (by omega)]
    · -- first record of its group
      have hnf : nfB ps j = false := by
        cases h : nfB ps j
        · rfl
        · exact absurd (hnf_iff.mp h) hfirst
      refine eval_BNE_true (target := 1979) hpc5 (by omega) rfl hfirst (by decide) ?_
      intro s6 hpc6 hreg6 hv6
      have hsucc : nfUpTo ps (j + 1) = nfUpTo ps j := by rw [nfUpTo_succ, if_neg (by simp [hnf]), List.append_nil]
      refine tail s6 hpc6 (fun q h1 h2' _ => by rw [hreg6, hk5 q h1 h2'])
        (by rw [hreg6, hx1_5]) (by rw [hreg6, hk5 .x22 (by decide) (by decide), hx22, hsucc])
        (fun g hg => by rw [hv6]; exact hmark5 g hg)
        (fun q hq => by rw [hv6, hA5 q hq, hA q hq, hsucc])
        (fun k hk => by rw [hv6]; exact hfr5 k hk) f (by omega)

private theorem bytesSlice_setBlock {s t : MachineState} {base N a : Nat}
    (ha : base ≤ a) (haN : a + 32 ≤ base + N) (hN : base + N ≤ 68719476736)
    (hout : FrameOut a (a + 32) s t) :
    bytesSlice t base N = setBlock (bytesSlice s base N) (a - base) (bytesSlice t a 32) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = base + c := ⟨a - base, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, N = c + (32 + r) := ⟨N - c - 32, by omega⟩
  have hX : bytesSlice t base c = bytesSlice s base c :=
    bytesSlice_congr_view (by omega) (fun k _ hk2 => hout k (Or.inl (by omega)))
  have hZ : bytesSlice t (base + c + 32) r = bytesSlice s (base + c + 32) r :=
    bytesSlice_congr_view (by omega) (fun k hk1 _ => hout k (Or.inr (by omega)))
  rw [bytesSlice_append t base c (32 + r), bytesSlice_append t (base + c) 32 r,
    bytesSlice_append s base c (32 + r), bytesSlice_append s (base + c) 32 r, hX, hZ,
    show base + c - base = c by omega]
  unfold setBlock
  have hl : (bytesSlice s base c).length = c := bytesSlice_length _ _ _
  have hl2 : (bytesSlice s (base + c) 32).length = 32 := bytesSlice_length _ _ _
  have hl3 : (bytesSlice t (base + c) 32).length = 32 := bytesSlice_length _ _ _
  generalize bytesSlice s base c = A at hl ⊢
  generalize bytesSlice s (base + c) 32 = B at hl2 ⊢
  generalize bytesSlice t (base + c) 32 = T at hl3 ⊢
  subst hl
  rw [hl3, ← hl2, List.take_left, List.drop_append, Nat.add_sub_cancel_left,
    List.drop_of_length_le (by omega), List.nil_append, List.drop_left, List.append_assoc]

private theorem wLoop_eval (ps : List Nat) (L : Proof) (n K : Nat) {o : Oracle} {s : MachineState}
    {P : MachineState → Prop}
    (hn : 0 < n) (hn' : n ≤ 128)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1988))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (34359869440 + 8 * (128 - n)))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 34359870464)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (34359870464 + 8 * (wFold ps L (128 - n)).2))
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (8589938688 + 32 * (128 - n)))
    (hr : (wFold ps L (128 - n)).2 ≤ 128 - n)
    (hmark : ∀ g, g < 128 → rd (view s) (34359869440 + 8 * g) 64 = if covB ps g then BitVec.ofNat 64 1 else 0)
    (hA : ∀ q, q < 128 → rd (view s) (34359870464 + 8 * q) 64 =
      if q < (nfList ps).length then BitVec.ofNat 64 (34359738896 + 560 * (nfList ps).getD q 0) else 0)
    (hheap : ∀ g, g < 128 → bytesSlice s (8589938688 + 32 * g) 32 = (L.drop (71680 + 32 * g)).take 32)
    (hout : bytesSlice s 34359738368 71680 = (wFold ps L (128 - n)).1)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 2003) →
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x6 → q ≠ .x22 → q ≠ .x24 → t.getReg q = s.getReg q) →
      bytesSlice t 34359738368 71680 = c2Patch ps L → ∀ F, K ≤ F → EvalSt o F t P) :
    ∀ F, 15 * n + K ≤ F → EvalSt o F s P := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    intro F hF
    have hg : 128 - (n + 1) < 128 := by omega
    have hg1 : 128 - n = 128 - (n + 1) + 1 := by omega
    set g := 128 - (n + 1) with hgdef
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 2 := ⟨F - 2, by omega⟩
    have h6 : (s.getReg .x6).toNat = 34359869440 + 8 * g := toNat_ofNat_lt' (by omega) hx6
    refine eval_LD hpc (by omega) rfl (by decide) (by rw [addr_lit' _ 0 _ (by omega) h6 (by omega)]; omega)
      (by rw [addr_lit' _ 0 _ (by omega) h6 (by omega)]; omega) ?_
    intro s1 hpc1 hx1_1 hreg1 hv1
    have hx1_1' : s1.getReg .x1 = if covB ps g then BitVec.ofNat 64 1 else 0 := by
      rw [hx1_1, addr_lit' _ 0 _ (by omega) h6 (by omega), Nat.add_zero, hmark g hg]
    -- the tail `W1` from 2000
    have tail : ∀ (s2 : MachineState), s2.pc = BitVec.ofNat 64 (4096 + 4 * 2000) →
        (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x22 → s2.getReg q = s.getReg q) →
        s2.getReg .x22 = BitVec.ofNat 64 (34359870464 + 8 * (wFold ps L (g + 1)).2) →
        (∀ g', g' < 128 → rd (view s2) (34359869440 + 8 * g') 64 = if covB ps g' then BitVec.ofNat 64 1 else 0) →
        (∀ q, q < 128 → rd (view s2) (34359870464 + 8 * q) 64 =
          if q < (nfList ps).length then BitVec.ofNat 64 (34359738896 + 560 * (nfList ps).getD q 0) else 0) →
        (∀ g', g' < 128 → bytesSlice s2 (8589938688 + 32 * g') 32 = (L.drop (71680 + 32 * g')).take 32) →
        bytesSlice s2 34359738368 71680 = (wFold ps L (g + 1)).1 →
        ∀ F, 3 + 15 * n + K ≤ F → EvalSt o F s2 P := by
      intro s2 hpc2 hk2 hx22_2 hm2 hA2 hh2 ho2 F2 hF2
      obtain ⟨f2, rfl⟩ : ∃ f2, F2 = f2 + 3 := ⟨F2 - 3, by omega⟩
      refine eval_ADDI hpc2 (by omega) rfl (by decide) ?_
      intro s3 hpc3 hx6_3 hreg3 hv3
      refine eval_ADDI hpc3 (by omega) rfl (by decide) ?_
      intro s4 hpc4 hx24_4 hreg4 hv4
      have hv42 : view s4 = view s2 := by rw [hv4, hv3]
      have hx6_4 : s4.getReg .x6 = BitVec.ofNat 64 (34359869440 + 8 * (128 - n)) := by
        rw [hreg4 .x6 (by decide), hx6_3, hk2 .x6 (by decide) (by decide) (by decide),
          reg_lit' _ 8 _ (by omega) hx6 (by omega)]
        try (exact congrArg (BitVec.ofNat 64) (by omega))
      have hx24_4' : s4.getReg .x24 = BitVec.ofNat 64 (8589938688 + 32 * (128 - n)) := by
        rw [hx24_4, hreg3 .x24 (by decide), hk2 .x24 (by decide) (by decide) (by decide),
          reg_lit' _ 32 _ (by omega) hx24 (by omega)]
        try (exact congrArg (BitVec.ofNat 64) (by omega))
      have hk4 : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x6 → q ≠ .x22 → q ≠ .x24 → s4.getReg q = s.getReg q :=
        fun q h1 h2 h6' h22 h24 => by rw [hreg4 q h24, hreg3 q h6', hk2 q h1 h2 h22]
      have hx8_4 : s4.getReg .x8 = BitVec.ofNat 64 34359870464 := by
        rw [hk4 .x8 (by decide) (by decide) (by decide) (by decide) (by decide), hx8]
      by_cases hlast : n = 0
      · subst hlast
        have heq : s4.getReg .x6 = s4.getReg .x8 := by rw [hx6_4, hx8_4]
        refine eval_BNE_false hpc4 (by omega) rfl heq ?_
        intro s5 hpc5 hreg5 hv5
        refine next s5 hpc5 (fun q h1 h2 h6' h22 h24 => by rw [hreg5, hk4 q h1 h2 h6' h22 h24]) ?_ f2 (by omega)
        rw [c2Patch_eq_wFold, show (128 : Nat) = g + 1 by omega, ← ho2]
        exact bytesSlice_congr_view (by omega) (fun k _ _ => by rw [hv5, hv42])
      · have hne : s4.getReg .x6 ≠ s4.getReg .x8 := by
          rw [hx6_4, hx8_4]; exact ofNat_ne_of_lt' (by omega) (by omega) (by omega)
        refine eval_BNE_true (target := 1988) hpc4 (by omega) rfl hne (by decide) ?_
        intro s5 hpc5 hreg5 hv5
        have hv52 : view s5 = view s2 := by rw [hv5, hv42]
        have hr' : (wFold ps L (g + 1)).2 ≤ g + 1 := by
          rw [wFold_succ]; unfold wStep; split <;> (try dsimp only) <;> omega
        refine ih (s := s5) (by omega) (by omega) hpc5 (by rw [hreg5]; exact hx6_4) (by rw [hreg5]; exact hx8_4)
          (by rw [hreg5, hreg4 .x22 (by decide), hreg3 .x22 (by decide), hx22_2, hg1])
          (by rw [hreg5]; exact hx24_4') (by rw [hg1]; exact hr')
          (fun g' hg' => by rw [hv52]; exact hm2 g' hg') (fun q hq => by rw [hv52]; exact hA2 q hq)
          (fun g' hg' => by rw [← hh2 g' hg']; exact bytesSlice_congr_view (by omega) (fun k _ _ => by rw [hv52]))
          (by rw [hg1, ← ho2]; exact bytesSlice_congr_view (by omega) (fun k _ _ => by rw [hv52])) ?_ f2 (by omega)
        intro t hpct hkt hot
        exact next t hpct (fun q h1 h2 h6' h22 h24 => by rw [hkt q h1 h2 h6' h22 h24, hreg5, hk4 q h1 h2 h6' h22 h24]) hot
    have hx22v : (s.getReg .x22).toNat = 34359870464 + 8 * (wFold ps L g).2 := toNat_ofNat_lt' (by omega) hx22
    by_cases hcov : covB ps g = true
    · have hne : s1.getReg .x1 ≠ s1.getReg .x0 := by
        rw [hx1_1', if_pos hcov, getReg_x0]; decide
      refine eval_BNE_true (target := 2000) hpc1 (by omega) rfl hne (by decide) ?_
      intro s2 hpc2 hreg2 hv2
      have hv2s : view s2 = view s := by rw [hv2, hv1]
      have hw : wFold ps L (g + 1) = wFold ps L g := by
        rw [wFold_succ]; unfold wStep; rw [if_pos hcov]
      refine tail s2 hpc2 (fun q h1 _ _ => by rw [hreg2, hreg1 q h1])
        (by rw [hreg2, hreg1 .x22 (by decide), hw]; exact hx22)
        (fun g' hg' => by rw [hv2s]; exact hmark g' hg') (fun q hq => by rw [hv2s]; exact hA q hq)
        (fun g' hg' => by rw [← hheap g' hg']; exact bytesSlice_congr_view (by omega) (fun k _ _ => by rw [hv2s]))
        (by rw [hw, ← hout]; exact bytesSlice_congr_view (by omega) (fun k _ _ => by rw [hv2s])) f (by omega)
    · have heq : s1.getReg .x1 = s1.getReg .x0 := by rw [hx1_1', if_neg hcov, getReg_x0]
      refine eval_BNE_false hpc1 (by omega) rfl heq ?_
      intro s2 hpc2 hreg2 hv2
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 10 := ⟨f - 10, by omega⟩
      have hrg : (wFold ps L g).2 < 128 := by omega
      have h22 : (s2.getReg .x22).toNat = 34359870464 + 8 * (wFold ps L g).2 := by
        rw [hreg2, hreg1 .x22 (by decide)]; exact hx22v
      refine eval_LD hpc2 (by omega) rfl (by decide) (by rw [addr_lit' _ 0 _ (by omega) h22 (by omega)]; omega)
        (by rw [addr_lit' _ 0 _ (by omega) h22 (by omega)]; omega) ?_
      intro s3 hpc3 hx2_3 hreg3 hv3
      have hx2_3' : s3.getReg .x2 = if (wFold ps L g).2 < (nfList ps).length then
          BitVec.ofNat 64 (34359738896 + 560 * (nfList ps).getD (wFold ps L g).2 0) else 0 := by
        rw [hx2_3, addr_lit' _ 0 _ (by omega) h22 (by omega), Nat.add_zero, hv2, hv1, hA _ hrg]
      refine eval_ADDI hpc3 (by omega) rfl (by decide) ?_
      intro s4 hpc4 hx22_4 hreg4 hv4
      have hv4s : view s4 = view s := by rw [hv4, hv3, hv2, hv1]
      have hx24_4 : s4.getReg .x24 = BitVec.ofNat 64 (8589938688 + 32 * g) := by
        rw [hreg4 .x24 (by decide), hreg3 .x24 (by decide), hreg2, hreg1 .x24 (by decide), hx24]
      have h24 : (s4.getReg .x24).toNat = 8589938688 + 32 * g := toNat_ofNat_lt' (by omega) hx24_4
      have hx2_4 := (hreg4 .x2 (by decide)).trans hx2_3'
      obtain ⟨D, hD, hDc⟩ : ∃ D, (s4.getReg .x2).toNat = D ∧
          ((∃ hrl : (wFold ps L g).2 < (nfList ps).length,
            D = 34359738896 + 560 * (nfList ps)[(wFold ps L g).2]'hrl) ∨
           (¬ (wFold ps L g).2 < (nfList ps).length ∧ D = 0)) := by
        by_cases hrl : (wFold ps L g).2 < (nfList ps).length
        · have hb := nfList_lt ps _ hrl
          refine ⟨_, ?_, Or.inl ⟨hrl, rfl⟩⟩
          rw [hx2_4, if_pos hrl, List.getD_eq_getElem _ _ hrl]
          exact word_toNat_of_lt _ (by omega)
        · exact ⟨0, by rw [hx2_4, if_neg hrl]; rfl, Or.inr ⟨hrl, rfl⟩⟩
      have hDb : D + 32 ≤ 34359738368 + 71680 ∧ (D = 0 ∨ 34359738368 ≤ D) := by
        rcases hDc with ⟨hrl, rfl⟩ | ⟨_, rfl⟩
        · have := nfList_lt ps _ hrl; omega
        · omega
      refine eval_copy4 (dstBase := .x2) (srcReg := .x24) (srcOff := 0) (dstOff := 0) hpc4 (by omega)
        (fun j hj => by interval_cases j <;> rfl) (by omega) (by omega)
        (by rw [h24]; omega) (by rw [h24]; omega) (by rw [hD]; omega) (by rw [hD]; omega)
        (by rw [hD, h24]; omega) (by decide) (by decide) ?_
      intro s5 hpc5 hreg5 hfr5 hrd5
      rw [hD, h24, Nat.add_zero, Nat.add_zero] at hrd5
      rw [hD, Nat.add_zero] at hfr5
      have hfrD : FrameOut D (D + 32) s4 s5 := hfr5
      have hfar : ∀ a c, (a + c ≤ D ∨ D + 32 ≤ a) → a + c ≤ 68719476736 →
          bytesSlice s5 a c = bytesSlice s a c := fun a c hac hb =>
        bytesSlice_congr_view hb (fun k hk1 hk2 => by rw [hfrD k (by omega), hv4s])
      have hrdfar : ∀ a, (a + 8 ≤ D ∨ D + 32 ≤ a) → rd (view s5) a 64 = rd (view s) a 64 := fun a ha =>
        by rw [← hv4s]; exact rd_congr _ _ (fun k hk1 hk2 => hfrD k (by omega))
      have hw1 : (wFold ps L (g + 1)).2 = (wFold ps L g).2 + 1 := by
        rw [wFold_succ]; unfold wStep; rw [if_neg hcov]
      refine tail s5 (hpc5.trans (by congr 2))
        (fun q h1 h2 h22' => by rw [hreg5 q h1, hreg4 q h22', hreg3 q h2, hreg2, hreg1 q h1])
        (by rw [hreg5 .x22 (by decide), hx22_4, hreg3 .x22 (by decide), hreg2, hreg1 .x22 (by decide),
              reg_lit' _ 8 _ (by omega) hx22 (by omega), hw1]; congr 1)
        (fun g' hg' => by rw [hrdfar _ (by omega)]; exact hmark g' hg')
        (fun q hq => by rw [hrdfar _ (by omega)]; exact hA q hq)
        (fun g' hg' => by rw [hfar _ _ (by omega) (by omega)]; exact hheap g' hg') ?_ f' (by omega)
      rcases hDc with ⟨hrl, hDv⟩ | ⟨hrl, hDv⟩
      · have hblk : bytesSlice s5 D 32 = (L.drop (71680 + 32 * g)).take 32 := by
          rw [bytesSlice_32_eq_digestBytes _ _ (by omega), hrd5, ← bytesSlice_32_eq_digestBytes _ _ (by omega),
            ← hheap g hg]
          exact bytesSlice_congr_view (by omega) (fun k _ _ => by rw [hv4s])
        rw [bytesSlice_setBlock (s := s4) (by omega) (by omega) (by omega) hfrD, hblk,
          bytesSlice_congr_view (s := s4) (t := s) (by omega) (fun k _ _ => by rw [hv4s]), hout,
          wFold_succ]
        unfold wStep
        rw [if_neg hcov, dif_pos hrl]
        have hoff : D - 34359738368 = 560 * (nfList ps)[(wFold ps L g).2] + 528 := by rw [hDv]; omega
        rw [hoff]
      · rw [hfar _ _ (by omega) (by omega), hout, wFold_succ]
        unfold wStep
        rw [if_neg hcov, dif_neg hrl]

private theorem reg_m1024' (v : Nat) (hv : v + 1024 < 2 ^ 64) :
    BitVec.ofNat 64 (v + 1024) + signExtend12 (3072 : BitVec 12) = BitVec.ofNat 64 v := by
  have he : signExtend12 (3072 : BitVec 12) = BitVec.ofNat 64 (2 ^ 64 - 1024) := by decide
  rw [he, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The `k = 128` branch of the exit, from pc 1957 to the halt. -/
private theorem c2exit_eval (ps : List Nat) (L : Proof) (fuel : Nat) {o : Oracle} {s : MachineState}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1957))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 34359738368)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 8589934592)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 17179870208)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 71680))
    (hidx : ∀ i, i < 128 → rd (view s) (17179869184 + 8 * i) 64 = BitVec.ofNat 64 (ps.getD i 0) ∧
      ps.getD i 0 < 16777216)
    (hheap : ∀ g, g < 128 → bytesSlice s (8589938688 + 32 * g) 32 = (L.drop (71680 + 32 * g)).take 32)
    (hout : bytesSlice s 34359738368 71680 = L.take 71680)
    (next : ∀ t : MachineState, t.getReg .x11 = BitVec.ofNat 64 71680 →
      bytesSlice t 34359738368 71680 = c2Patch ps L → P t) :
    EvalSt o (fuel + 3988) s P := by
  -- 1957..1960
  refine eval_LUI hpc (by omega) rfl (by decide) (v := BitVec.ofNat 64 131072) (by decide) ?_
  intro s1 hpc1 hx7_1 hreg1 hv1
  refine eval_ADD hpc1 (by omega) rfl (by decide) ?_
  intro s2 hpc2 hx7_2 hreg2 hv2
  have hx7_2' : s2.getReg .x7 = BitVec.ofNat 64 34359869440 := by
    rw [hx7_2, hx7_1, hreg1 .x25 (by decide), hx25]; decide
  refine eval_ADDI hpc2 (by omega) rfl (by decide) ?_
  intro s3 hpc3 hx6_3 hreg3 hv3
  refine eval_ADDI hpc3 (by omega) rfl (by decide) ?_
  intro s4 hpc4 hx8_4 hreg4 hv4
  have hv4s : view s4 = view s := by rw [hv4, hv3, hv2, hv1]
  have hk4 : ∀ q, q ≠ .x7 → q ≠ .x6 → q ≠ .x8 → s4.getReg q = s.getReg q := fun q h7 h6 h8 => by
    rw [hreg4 q h8, hreg3 q h6, hreg2 q h7, hreg1 q h7]
  have hx7_4 : s4.getReg .x7 = BitVec.ofNat 64 34359869440 := by
    rw [hreg4 .x7 (by decide), hreg3 .x7 (by decide), hx7_2']
  have hx6_4 : s4.getReg .x6 = BitVec.ofNat 64 (34359869440 + 8 * (128 - 128)) := by
    rw [hreg4 .x6 (by decide), hx6_3, reg_lit' _ 0 _ (by omega) hx7_2' (by omega)]
  have hx8_4' : s4.getReg .x8 = BitVec.ofNat 64 34359870464 := by
    rw [hx8_4, hreg3 .x7 (by decide), reg_lit' _ 1024 _ (by omega) hx7_2' (by omega)]
  -- Z loop
  refine zLoop_eval 128 (3472 + fuel) (s0 := s4) (by omega) (by omega) (hpc4.trans (by congr 2)) hx6_4 hx8_4'
    (fun q hq => absurd hq (by omega)) (fun _ _ => rfl) ?_ (fuel + 3984) (by omega)
  intro t hpct hkt hzt hfrt F hF
  obtain ⟨f, rfl⟩ : ∃ f, F = f + 6 := ⟨F - 6, by omega⟩
  have hkt' : ∀ q, q ≠ .x7 → q ≠ .x6 → q ≠ .x8 → t.getReg q = s.getReg q := fun q h7 h6 h8 => by
    rw [hkt q h6, hk4 q h7 h6 h8]
  have hx7_t : t.getReg .x7 = BitVec.ofNat 64 34359869440 := by rw [hkt .x7 (by decide), hx7_4]
  -- 1965..1970
  refine eval_ADDI hpct (by omega) rfl (by decide) ?_
  intro t1 hpc1' hx14_1 hreg1' hv1'
  refine eval_ADDI hpc1' (by omega) rfl (by decide) ?_
  intro t2 hpc2' hx17_2 hreg2' hv2'
  refine eval_ADDI hpc2' (by omega) rfl (by decide) ?_
  intro t3 hpc3' hx22_3 hreg3' hv3'
  refine eval_ADDI hpc3' (by omega) rfl (by decide) ?_
  intro t4 hpc4' hx23_4 hreg4' hv4'
  refine eval_ADDI hpc4' (by omega) rfl (by decide) ?_
  intro t5 hpc5' hx24_5 hreg5' hv5'
  refine eval_ADDI hpc5' (by omega) rfl (by decide) ?_
  intro t6 hpc6' hx31_6 hreg6' hv6'
  have hv6t : view t6 = view t := by rw [hv6', hv5', hv4', hv3', hv2', hv1']
  have hk6 : ∀ q, q ≠ .x14 → q ≠ .x17 → q ≠ .x22 → q ≠ .x23 → q ≠ .x24 → q ≠ .x31 →
      t6.getReg q = t.getReg q := fun q h14 h17 h22 h23 h24 h31 => by
    rw [hreg6' q h31, hreg5' q h24, hreg4' q h23, hreg3' q h22, hreg2' q h17, hreg1' q h14]
  have hx14_6 : t6.getReg .x14 = BitVec.ofNat 64 (17179869184 + 8 * (128 - 128)) := by
    rw [hreg6' .x14 (by decide), hreg5' .x14 (by decide), hreg4' .x14 (by decide), hreg3' .x14 (by decide),
      hreg2' .x14 (by decide), hx14_1, hkt' .x18 (by decide) (by decide) (by decide), hx18,
      show (17179870208 : Nat) = 17179869184 + 1024 from rfl, reg_m1024' _ (by omega)]
  have hx14_1' : t1.getReg .x14 = BitVec.ofNat 64 17179869184 := by
    rw [hx14_1, hkt' .x18 (by decide) (by decide) (by decide), hx18,
      show (17179870208 : Nat) = 17179869184 + 1024 from rfl, reg_m1024' _ (by omega)]
  have hx22_6 : t6.getReg .x22 = BitVec.ofNat 64 (34359870464 + 8 * (nfUpTo ps (128 - 128)).length) := by
    rw [hreg6' .x22 (by decide), hreg5' .x22 (by decide), hreg4' .x22 (by decide), hx22_3,
      hreg2' .x7 (by decide), hreg1' .x7 (by decide), reg_lit' _ 1024 _ (by omega) hx7_t (by omega)]
    rfl
  have hx23_6 : t6.getReg .x23 = BitVec.ofNat 64 (34359738896 + 560 * (128 - 128)) := by
    rw [hreg6' .x23 (by decide), hreg5' .x23 (by decide), hx23_4, hreg3' .x25 (by decide),
      hreg2' .x25 (by decide), hreg1' .x25 (by decide), hkt' .x25 (by decide) (by decide) (by decide),
      reg_lit' _ 528 _ (by omega) hx25 (by omega)]
  have hx24_6 : t6.getReg .x24 = BitVec.ofNat 64 17179870208 := by
    rw [hreg6' .x24 (by decide), hx24_5, hreg4' .x14 (by decide), hreg3' .x14 (by decide),
      hreg2' .x14 (by decide), reg_lit' _ 1024 _ (by omega) hx14_1' (by omega)]
  have hx7_6 : t6.getReg .x7 = BitVec.ofNat 64 34359869440 := by
    rw [hk6 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx7_t]
  have hx31_6' : t6.getReg .x31 = BitVec.ofNat 64 1 := by
    rw [hx31_6, getReg_x0]; decide
  have hx17_6 : t6.getReg .x17 = if 128 - 128 = 0 then BitVec.ofNat 64 (2 ^ 64 - 1)
      else BitVec.ofNat 64 (grp (ps.getD (128 - 128 - 1) 0)) := by
    rw [if_pos rfl, hreg6' .x17 (by decide), hreg5' .x17 (by decide), hreg4' .x17 (by decide),
      hreg3' .x17 (by decide), hx17_2, getReg_x0]; decide
  have hidx6 : ∀ i, i < 128 → rd (view t6) (17179869184 + 8 * i) 64 = BitVec.ofNat 64 (ps.getD i 0) ∧
      ps.getD i 0 < 16777216 := by
    intro i hi
    refine ⟨?_, (hidx i hi).2⟩
    rw [hv6t, ← (hidx i hi).1, ← hv4s]
    exact rd_congr _ _ (fun k hk1 hk2 => hfrt k (Or.inl (by omega)))
  -- KN loop
  refine knLoop_eval ps 128 (1930 + fuel) (s0 := t6) (by omega) (by omega) (hpc6'.trans (by congr 2))
    hx14_6 hx22_6 hx23_6 hx24_6 hx7_6 hx31_6' hx17_6 hidx6
    (fun g hg => by rw [show (128 : Nat) - 128 = 0 from rfl, covUpTo_zero, if_neg (by simp), hv6t]; exact (hzt g hg).1)
    (fun q hq => by
      rw [show (128 : Nat) - 128 = 0 from rfl, nfUpTo_zero, if_neg (by simp), hv6t]; exact (hzt q hq).2)
    (fun _ _ => rfl) ?_ f (by omega)
  intro u hpcu hku hmu hAu hfru F hF
  obtain ⟨f, rfl⟩ : ∃ f', F = f' + 5 := ⟨F - 5, by omega⟩
  -- 1983..1987
  refine eval_ADDI hpcu (by omega) rfl (by decide) ?_
  intro u1 hpcu1 hx6_u1 hregu1 hvu1
  refine eval_ADDI hpcu1 (by omega) rfl (by decide) ?_
  intro u2 hpcu2 hx22_u2 hregu2 hvu2
  refine eval_ADDI hpcu2 (by omega) rfl (by decide) ?_
  intro u3 hpcu3 hx24_u3 hregu3 hvu3
  refine eval_ADDI hpcu3 (by omega) rfl (by decide) ?_
  intro u4 hpcu4 hx24_u4 hregu4 hvu4
  refine eval_ADDI hpcu4 (by omega) rfl (by decide) ?_
  intro u5 hpcu5 hx24_u5 hregu5 hvu5
  have hvu5 : view u5 = view u := by rw [hvu5, hvu4, hvu3, hvu2, hvu1]
  have hlowu : ∀ k, k < 8 * 34359869440 → view u5 k = view s k := fun k hk => by
    rw [hvu5, hfru k (Or.inl hk), hv6t, hfrt k (Or.inl hk), hv4s]
  have hku' : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x14 → q ≠ .x17 → q ≠ .x22 → q ≠ .x23 → q ≠ .x24 →
      q ≠ .x31 → q ≠ .x6 → q ≠ .x7 → q ≠ .x8 → u.getReg q = s.getReg q :=
    fun q h1 h2 h14 h17 h22 h23 h24 h31 h6 h7 h8 => by
      rw [hku q h1 h2 h14 h17 h22 h23, hk6 q h14 h17 h22 h23 h24 h31, hkt' q h7 h6 h8]
  have hx7_u : u.getReg .x7 = BitVec.ofNat 64 34359869440 := by
    rw [hku .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx7_6]
  have hx8_u : u.getReg .x8 = BitVec.ofNat 64 34359870464 := by
    rw [hku .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hk6 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hkt .x8 (by decide), hx8_4']
  have hx9_u : u.getReg .x9 = BitVec.ofNat 64 8589934592 := by
    rw [hku' .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hx9]
  have hx24_u3' : u3.getReg .x24 = BitVec.ofNat 64 (8589934592 + 2047) := by
    rw [hx24_u3, hregu2 .x9 (by decide), hregu1 .x9 (by decide), reg_lit' _ 2047 _ (by omega) hx9_u (by omega)]
  have hx24_u4' : u4.getReg .x24 = BitVec.ofNat 64 (8589934592 + 2047 + 2047) := by
    rw [hx24_u4, reg_lit' _ 2047 _ (by omega) hx24_u3' (by omega)]
  refine wLoop_eval ps L 128 (5 + fuel) (s := u5) (by omega) (by omega) (hpcu5.trans (by congr 2))
    (by rw [hregu5 .x6 (by decide), hregu4 .x6 (by decide), hregu3 .x6 (by decide), hregu2 .x6 (by decide),
          hx6_u1, reg_lit' _ 0 _ (by omega) hx7_u (by omega)])
    (by rw [hregu5 .x8 (by decide), hregu4 .x8 (by decide), hregu3 .x8 (by decide), hregu2 .x8 (by decide),
          hregu1 .x8 (by decide), hx8_u])
    (by rw [hregu5 .x22 (by decide), hregu4 .x22 (by decide), hregu3 .x22 (by decide), hx22_u2,
          hregu1 .x7 (by decide), reg_lit' _ 1024 _ (by omega) hx7_u (by omega)]; rfl)
    (by rw [hx24_u5, reg_lit' _ 2 _ (by omega) hx24_u4' (by omega)])
    (by simp [wFold_zero])
    (fun g hg => by rw [hvu5]; exact hmu g hg) (fun q hq => by rw [hvu5]; exact hAu q hq)
    (fun g hg => by
      rw [← hheap g hg]; exact bytesSlice_congr_view (by omega) (fun k _ hk2 => hlowu k (by omega)))
    (by
      have e1 : bytesSlice u5 34359738368 71680 = bytesSlice s 34359738368 71680 :=
        bytesSlice_congr_view (by omega) (fun k _ hk2 => hlowu k (by omega))
      rw [e1, hout, show (128 : Nat) - 128 = 0 from rfl, wFold_zero]) ?_ f (by omega)
  intro w hpcw hkw how F hF
  obtain ⟨f, rfl⟩ : ∃ f', F = f' + 5 := ⟨F - 5, by omega⟩
  refine eval_JAL0 (target := 1949) hpcw (by omega) rfl (by decide) ?_
  intro w1 hpcw1 hregw1 hvw1
  have hx15_w : w1.getReg .x15 = BitVec.ofNat 64 (34359738368 + 71680) := by
    rw [hregw1, hkw .x15 (by decide) (by decide) (by decide) (by decide) (by decide),
      hregu5 .x15 (by decide), hregu4 .x15 (by decide), hregu3 .x15 (by decide), hregu2 .x15 (by decide),
      hregu1 .x15 (by decide),
      hku' .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hx15]
  have hx25_w : w1.getReg .x25 = BitVec.ofNat 64 34359738368 := by
    rw [hregw1, hkw .x25 (by decide) (by decide) (by decide) (by decide) (by decide),
      hregu5 .x25 (by decide), hregu4 .x25 (by decide), hregu3 .x25 (by decide), hregu2 .x25 (by decide),
      hregu1 .x25 (by decide),
      hku' .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hx25]
  refine eval_exitFinal hpcw1 hx15_w hx25_w (by omega) ?_
  intro z hx11 hvz
  refine next z hx11 ?_
  rw [← how]
  exact bytesSlice_congr_view (by omega) (fun k _ _ => by rw [hvz, hvw1])

private theorem exitOld_eval {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    (k fuel : Nat) {s : MachineState} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2004))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * k))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 34359738368)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 8589934592)
    (hk : k ≤ 16777216) (hk128 : k ≠ 128) (ht : TrapUntouched d s)
    (next : ∀ t : MachineState, t.getReg .x11 = BitVec.ofNat 64 (wireLen k) →
      (∀ b, b < 8 * (34359738368 + 560 * k) → view t b = view s b) →
      bytesSlice t (34359738368 + 560 * k) (4096 + if k = 1 then 2048 else 0) =
        layer17Bytes (nodes (C19B.Op.sparse d) o.compression) ++
          (if k = 1 then layerBytes (nodes (C19B.Op.sparse d) o.compression) else []) → P t) :
    EvalSt o (fuel + 1557) s P := by
  rw [show fuel + 1557 = ((((((((fuel + 520) + 1) + 1) + 2) + 2 * 256) + 4) + 2 * 256) + 4) + 1 by omega]
  -- 397: SUB x3, x15, x25
  refine eval_SUB hpc (by omega) rfl (by decide) ?_
  intro s1 hpc1 hx3_1 hreg1 hv1
  have hx3_1' : s1.getReg .x3 = BitVec.ofNat 64 (560 * k) := by
    rw [hx3_1, hx15, hx25]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega),
      word_toNat_of_lt _ (by omega)]
    omega
  refine eval_JAL0 (target := 398) hpc1 (by omega) rfl (by decide) ?_
  intro s1j hpc1j hreg1j hv1j
  have hx3_1' : s1j.getReg .x3 = BitVec.ofNat 64 (560 * k) := (hreg1j .x3).trans hx3_1'
  have hreg1 : ∀ r, r ≠ .x3 → s1j.getReg r = s.getReg r := fun r h => (hreg1j r).trans (hreg1 r h)
  have hv1 : view s1j = view s := hv1j.trans hv1
  refine eval_ADDI hpc1j (by omega) rfl (by decide) ?_
  intro s2 hpc2 hx27_2 hreg2 hv2
  refine eval_ADDI hpc2 (by omega) rfl (by decide) ?_
  intro s3 hpc3 hx27_3 hreg3 hv3
  refine eval_ADDI hpc3 (by omega) rfl (by decide) ?_
  intro s4 hpc4 hx27_4 hreg4 hv4
  have hx27_4' : s4.getReg .x27 = BitVec.ofNat 64 8589938688 := by
    rw [hx27_4, hx27_3, hx27_2, hreg1 .x9 (by decide), hx9]; decide
  have hx15_4 : s4.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * k) :=
    (hreg4 .x15 (by decide)).trans ((hreg3 .x15 (by decide)).trans ((hreg2 .x15 (by decide)).trans
      ((hreg1 .x15 (by decide)).trans hx15)))
  have hx3_4 : s4.getReg .x3 = BitVec.ofNat 64 (560 * k) :=
    (hreg4 .x3 (by decide)).trans ((hreg3 .x3 (by decide)).trans ((hreg2 .x3 (by decide)).trans hx3_1'))
  have hv4s : view s4 = view s := by rw [hv4, hv3, hv2, hv1]
  have hkeep4 : ∀ r, r ≠ .x3 → r ≠ .x27 → s4.getReg r = s.getReg r := fun r h3 h27 =>
    (hreg4 r h27).trans ((hreg3 r h27).trans ((hreg2 r h27).trans (hreg1 r h3)))
  -- 401..912
  refine eval_layerCopy 401 8589938688 256 0 (R := 34359738368 + 560 * k)
    (fun j hj => openExpected_layerA' hj) (by omega) (by omega)
    (hpc4.trans (by congr 2)) hx27_4' (by omega) (by omega) (by omega) hx15_4 (by omega) (by omega) (by omega) ?_
  intro s5 hpc5 hreg5 hv5_dis hv5_vals
  -- 913..916
  refine eval_ADDI (hpc5.trans (by congr 2)) (by omega) rfl (by decide) ?_
  intro s6 hpc6 hx27_6 hreg6 hv6
  refine eval_ADDI hpc6 (by omega) rfl (by decide) ?_
  intro s7 hpc7 hx27_7 hreg7 hv7
  refine eval_ADDI hpc7 (by omega) rfl (by decide) ?_
  intro s8 hpc8 hx15_8 hreg8 hv8
  refine eval_ADDI hpc8 (by omega) rfl (by decide) ?_
  intro s9 hpc9 hx15_9 hreg9 hv9
  have hv95 : view s9 = view s5 := by rw [hv9, hv8, hv7, hv6]
  have hx27_9 : s9.getReg .x27 = BitVec.ofNat 64 8589940736 := by
    rw [hreg9 .x27 (by decide), hreg8 .x27 (by decide), hx27_7, hx27_6, hreg5 .x27 (by decide), hx27_4']
    decide
  have hx15_9' : s9.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * k + 2048) := by
    rw [hx15_9, hx15_8, hreg7 .x15 (by decide), hreg6 .x15 (by decide), hreg5 .x15 (by decide), hx15_4,
      add_ofNat_lit_w _ 2047 (by decide), word_toNat_of_lt _ (by omega),
      add_ofNat_lit_w _ 1 (by decide), word_toNat_of_lt _ (by omega)]
  have hkeep9 : ∀ r, r ≠ .x1 → r ≠ .x15 → r ≠ .x27 → s9.getReg r = s4.getReg r := fun r h1 h15 h27 =>
    (hreg9 r h15).trans ((hreg8 r h15).trans ((hreg7 r h27).trans ((hreg6 r h27).trans (hreg5 r h1))))
  -- 917..1428
  refine eval_layerCopy 917 8589940736 256 0 (R := 34359738368 + 560 * k + 2048)
    (fun j hj => openExpected_layerB' hj) (by omega) (by omega)
    (hpc9.trans (by congr 2)) hx27_9 (by omega) (by omega) (by omega) hx15_9' (by omega) (by omega) (by omega) ?_
  intro s10 hpc10 hreg10 hv10_dis hv10_vals
  -- 1429..1431
  refine eval_ADDI (hpc10.trans (by congr 2)) (by omega) rfl (by decide) ?_
  intro s11 hpc11 hx15_11 hreg11 hv11
  refine eval_ADDI hpc11 (by omega) rfl (by decide) ?_
  intro s12 hpc12 hx15_12 hreg12 hv12
  refine eval_ADDI hpc12 (by omega) rfl (by decide) ?_
  intro s13 hpc13 hx2_13 hreg13 hv13
  have hv1310 : view s13 = view s10 := by rw [hv13, hv12, hv11]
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
  -- memory facts after the height-17 layer
  have hlow13 : ∀ b, b < 8 * (34359738368 + 560 * k) → view s13 b = view s b := by
    intro b hb
    rw [hv1310, hv10_dis b (Or.inl (by omega)), hv95, hv5_dis b (Or.inl (by omega)), hv4s]
  have hL17 : ∀ v, v < 512 → rd (view s13) (34359738368 + 560 * k + 8 * v) 64 =
      rd (view s) (8589934592 + 32 * 128 + 8 * v) 64 := by
    intro v hv
    rw [hv1310]
    by_cases hv256 : v < 256
    · have hc : rd (view s10) (34359738368 + 560 * k + 8 * v) 64 =
          rd (view s9) (34359738368 + 560 * k + 8 * v) 64 :=
        rd_congr _ _ (fun b hb1 hb2 => hv10_dis b (Or.inl (by omega)))
      rw [hc, hv95, hv5_vals v (by omega) (by omega), hv4s,
        show 8589938688 + 8 * v = 8589934592 + 32 * 128 + 8 * v by omega]
    · have hv10 := hv10_vals (v - 256) (by omega) (by omega)
      rw [show 34359738368 + 560 * k + 2048 + 8 * (v - 256) = 34359738368 + 560 * k + 8 * v by omega]
        at hv10
      rw [hv10, hv95]
      have hc : rd (view s5) (8589940736 + 8 * (v - 256)) 64 =
          rd (view s4) (8589940736 + 8 * (v - 256)) 64 :=
        rd_congr _ _ (fun b hb1 hb2 => hv5_dis b (Or.inl (by omega)))
      rw [hc, hv4s, show 8589940736 + 8 * (v - 256) = 8589934592 + 32 * 128 + 8 * v by omega]
  have hbytes17 : ∀ t : MachineState,
      (∀ b, 8 * (34359738368 + 560 * k) ≤ b → b < 8 * (34359738368 + 560 * k + 4096) → view t b = view s13 b) →
      bytesSlice t (34359738368 + 560 * k) 4096 = layer17Bytes (nodes (C19B.Op.sparse d) o.compression) := by
    intro t hvt
    have hc : bytesSlice t (34359738368 + 560 * k) 4096 = bytesSlice s13 (34359738368 + 560 * k) 4096 :=
      bytesSlice_congr_view (by omega) (fun b hb1 hb2 => hvt b hb1 (by omega))
    rw [hc, show (4096 : Nat) = 32 * 128 by rfl]
    unfold layer17Bytes
    exact layer_gen (s := s) (N0 := 128) (by omega) (by omega) ht
      (fun v hv => hL17 v (by omega))
  -- 1432: BNE x3, x2
  by_cases hk1 : k = 1
  · subst hk1
    have heq : s13.getReg .x3 = s13.getReg .x2 := by rw [hx3_13, hx2_13']
    refine eval_BNE_false hpc13 (by omega) rfl heq ?_
    intro s14 hpc14 hreg14 hv14
    rw [show fuel + 520 = (((fuel + 6) + 2 * 256) + 1) + 1 by omega]
    refine eval_ADDI hpc14 (by omega) rfl (by decide) ?_
    intro s15 hpc15 hx27_15 hreg15 hv15
    refine eval_ADDI hpc15 (by omega) rfl (by decide) ?_
    intro s16 hpc16 hx27_16 hreg16 hv16
    have hv1613 : view s16 = view s13 := by rw [hv16, hv15, hv14]
    have hx27_16' : s16.getReg .x27 = BitVec.ofNat 64 8589936640 := by
      rw [hx27_16, hx27_15, hreg14 .x9, hx9_13]; decide
    have hx15_16 : s16.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * 1 + 4096) := by
      rw [hreg16 .x15 (by decide), hreg15 .x15 (by decide), hreg14 .x15, hx15_13]
    refine eval_layerCopy 1435 8589936640 256 0 (R := 34359738368 + 560 * 1 + 4096)
      (fun j hj => openExpected_layerC' hj) (by omega) (by omega)
      (hpc16.trans (by congr 2)) hx27_16' (by omega) (by omega) (by omega) hx15_16 (by omega) (by omega) (by omega) ?_
    intro s17 hpc17 hreg17 hv17_dis hv17_vals
    refine eval_ADDI (hpc17.trans (by congr 2)) (by omega) rfl (by decide) ?_
    intro s18 hpc18 hx15_18 hreg18 hv18
    refine eval_ADDI hpc18 (by omega) rfl (by decide) ?_
    intro s19 hpc19 hx15_19 hreg19 hv19
    have hv1917 : view s19 = view s17 := by rw [hv19, hv18]
    have hx15_19' : s19.getReg .x15 = BitVec.ofNat 64 (34359738368 + 6704) := by
      rw [hx15_19, hx15_18, hreg17 .x15 (by decide), hx15_16]; decide
    have hx25_19 : s19.getReg .x25 = BitVec.ofNat 64 34359738368 := by
      rw [hreg19 .x25 (by decide), hreg18 .x25 (by decide), hreg17 .x25 (by decide), hreg16 .x25 (by decide),
        hreg15 .x25 (by decide), hreg14 .x25, hx25_13]
    refine eval_exitFinal hpc19 hx15_19' hx25_19 (by omega) ?_
    intro t hx11 hvt
    have hvt17 : view t = view s17 := by rw [hvt, hv1917]
    refine next t (by rw [hx11]; rfl) ?_ ?_
    · intro b hb
      rw [hvt17, hv17_dis b (Or.inl (by omega)), hv1613, hlow13 b hb]
    · simp only [if_true]
      rw [show (4096 + 2048 : Nat) = 4096 + 32 * 64 by rfl, bytesSlice_append]
      congr 1
      · exact hbytes17 t (fun b hb1 hb2 => by
          rw [hvt17, hv17_dis b (Or.inl (by omega)), hv1613])
      · unfold layerBytes
        refine layer_gen (s := s) (N0 := 64) (by omega) (by omega) ht (fun v hv => ?_)
        rw [hvt17, show 34359738368 + 560 * 1 + 4096 + 8 * v = 34359738368 + 560 * 1 + 4096 + 8 * v from rfl,
          hv17_vals v (by omega) (by omega), hv1613]
        have hc : rd (view s13) (8589936640 + 8 * v) 64 = rd (view s) (8589936640 + 8 * v) 64 :=
          rd_congr _ _ (fun b hb1 hb2 => hlow13 b (by omega))
        rw [hc, show 8589936640 + 8 * v = 8589934592 + 32 * 64 + 8 * v by omega]
  · have hne : s13.getReg .x3 ≠ s13.getReg .x2 := by
      rw [hx3_13, hx2_13']
      intro h
      have h' := congrArg BitVec.toNat h
      rw [word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega)] at h'
      omega
    refine eval_BNE_true (target := 1949) hpc13 (by omega) rfl hne (by decide) ?_
    intro s14 hpc14 hreg14 hv14
    have hx15_14 : s14.getReg .x15 = BitVec.ofNat 64 (34359738368 + (560 * k + 4096)) := by
      rw [hreg14 .x15, hx15_13, Nat.add_assoc]
    rw [show fuel + 520 = (fuel + 516) + 4 by omega]
    refine eval_exitFinal hpc14 hx15_14 ((hreg14 .x25).trans hx25_13) (by omega) ?_
    intro t hx11 hvt
    have hvt13 : view t = view s13 := by rw [hvt, hv14]
    have hwl : wireLen k = 560 * k + 4096 := by unfold wireLen; simp [hk1, hk128]
    refine next t (by rw [hx11, hwl]) ?_ ?_
    · intro b hb
      rw [hvt13, hlow13 b hb]
    · simp only [hk1, if_false, Nat.add_zero, List.append_nil]
      exact hbytes17 t (fun b hb1 hb2 => by rw [hvt13])


private theorem exit_eval {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    (k fuel : Nat) (ps : List Nat) {s : MachineState} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 397))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 560 * k))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 34359738368)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 8589934592)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (17179869184 + 8 * k))
    (hk : k ≤ 16777216) (ht : TrapUntouched d s)
    (hidx : k = 128 → ∀ i, i < 128 → rd (view s) (17179869184 + 8 * i) 64 = BitVec.ofNat 64 (ps.getD i 0) ∧
      ps.getD i 0 < 16777216)
    (next : ∀ t : MachineState, t.getReg .x11 = BitVec.ofNat 64 (wireLen k) →
      bytesSlice t 34359738368 (wireLen k) =
        (if k = 128 then c2Patch ps else id)
          (bytesSlice s 34359738368 (560 * k) ++ layer17Bytes (nodes (C19B.Op.sparse d) o.compression) ++
            (if k = 1 then layerBytes (nodes (C19B.Op.sparse d) o.compression) else [])) → P t) :
    EvalSt o (fuel + 4000) s P := by
  rw [show fuel + 4000 = (fuel + 3995) + 1 + 1 + 1 + 1 + 1 by omega]
  refine eval_JAL0 (target := 1953) hpc (by omega) rfl (by decide) ?_
  intro s1 hpc1 hreg1 hv1
  refine eval_SUB hpc1 (by omega) rfl (by decide) ?_
  intro s2 hpc2 hx3_2 hreg2 hv2
  have hx3_2' : s2.getReg .x3 = BitVec.ofNat 64 (560 * k) := by
    rw [hx3_2, hreg1, hreg1, hx15, hx25]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega),
      word_toNat_of_lt _ (by omega)]
    omega
  refine eval_ADDI hpc2 (by omega) rfl (by decide) ?_
  intro s3 hpc3 hx4_3 hreg3 hv3
  refine eval_SLLI hpc3 (by omega) rfl (by decide) ?_
  intro s4 hpc4 hx4_4 hreg4 hv4
  have hx4_4' : s4.getReg .x4 = BitVec.ofNat 64 71680 := by
    rw [hx4_4, hx4_3, getReg_x0]; decide
  have hx3_4 : s4.getReg .x3 = BitVec.ofNat 64 (560 * k) := by
    rw [hreg4 .x3 (by decide), hreg3 .x3 (by decide), hx3_2']
  have hv4s : view s4 = view s := by rw [hv4, hv3, hv2, hv1]
  have hk4 : ∀ q, q ≠ .x3 → q ≠ .x4 → s4.getReg q = s.getReg q := fun q h3 h4 => by
    rw [hreg4 q h4, hreg3 q h4, hreg2 q h3, hreg1]
  by_cases hk128 : k = 128
  · subst hk128
    have heq : s4.getReg .x3 = s4.getReg .x4 := by rw [hx3_4, hx4_4']
    refine eval_BNE_false hpc4 (by omega) rfl heq ?_
    intro s5 hpc5 hreg5 hv5
    have hv5s : view s5 = view s := by rw [hv5, hv4s]
    have hk5 : ∀ q, q ≠ .x3 → q ≠ .x4 → s5.getReg q = s.getReg q := fun q h3 h4 => by rw [hreg5, hk4 q h3 h4]
    have hC : (if (128 : Nat) = 1 then layerBytes (nodes (C19B.Op.sparse d) o.compression) else []) = [] :=
      if_neg (by decide)
    have hA : (bytesSlice s 34359738368 (560 * 128)).length = 71680 := bytesSlice_length _ _ _
    have hB : (layer17Bytes (nodes (C19B.Op.sparse d) o.compression)).length = 4096 := by
      unfold layer17Bytes
      simp only [List.length_flatMap, digestBytes_length, List.map_const', List.length_range,
        List.sum_replicate, smul_eq_mul]
    refine c2exit_eval ps (bytesSlice s 34359738368 (560 * 128) ++ layer17Bytes (nodes (C19B.Op.sparse d) o.compression) ++
        (if (128 : Nat) = 1 then layerBytes (nodes (C19B.Op.sparse d) o.compression) else [])) (fuel + 7)
      (hpc5.trans (by congr 2))
      (by rw [hk5 .x25 (by decide) (by decide), hx25]) (by rw [hk5 .x9 (by decide) (by decide), hx9])
      (by rw [hk5 .x18 (by decide) (by decide), hx18])
      (by rw [hk5 .x15 (by decide) (by decide), hx15])
      (fun i hi => by rw [hv5s]; exact hidx rfl i hi) ?_ ?_ ?_
    · intro g hg
      rw [hC, List.append_nil]
      rw [show 71680 + 32 * g = (bytesSlice s 34359738368 (560 * 128)).length + 32 * g by rw [hA],
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
        layer17Bytes_block _ g hg]
      have hgen := layer_gen (o := o) (d := d) (s := s) (t := s5) (R := 8589938688 + 32 * g) (N0 := 128 + g)
        (cnt := 1) (by omega) (by omega) ht (fun v hv => by
          rw [hv5s, show 8589934592 + 32 * (128 + g) + 8 * v = 8589938688 + 32 * g + 8 * v by omega])
      simpa using hgen
    · rw [List.append_assoc, List.take_left' hA, show (560 * 128 : Nat) = 71680 from rfl]
      exact bytesSlice_congr_view (by omega) (fun b _ _ => by rw [hv5s])
    · intro t hx11 hbytes
      refine next t (by rw [hx11]; rfl) ?_
      rw [if_pos rfl]
      exact hbytes
  · have hne : s4.getReg .x3 ≠ s4.getReg .x4 := by
      rw [hx3_4, hx4_4']; exact ofNat_ne_of_lt' (by omega) (by omega) (by omega)
    refine eval_BNE_true (target := 2004) hpc4 (by omega) rfl hne (by decide) ?_
    intro s5 hpc5 hreg5 hv5
    have hv5s : view s5 = view s := by rw [hv5, hv4s]
    have hk5 : ∀ q, q ≠ .x3 → q ≠ .x4 → s5.getReg q = s.getReg q := fun q h3 h4 => by rw [hreg5, hk4 q h3 h4]
    rw [show fuel + 3995 = (fuel + 2438) + 1557 by omega]
    refine exitOld_eval k (fuel + 2438) hpc5 (by rw [hk5 .x15 (by decide) (by decide), hx15])
      (by rw [hk5 .x25 (by decide) (by decide), hx25]) (by rw [hk5 .x9 (by decide) (by decide), hx9])
      hk hk128 (fun a l hl => by rw [hv5s]; exact ht a l hl) ?_
    intro t hx11 hlow hbytes
    refine next t hx11 ?_
    rw [if_neg hk128, id]
    have hwl : wireLen k = 560 * k + (4096 + if k = 1 then 2048 else 0) := by
      unfold wireLen; rw [if_neg hk128]; omega
    rw [hwl, bytesSlice_append, List.append_assoc, hbytes]
    congr 1
    exact bytesSlice_congr_view (by omega) (fun b _ hb2 => by rw [hlow b (by omega), hv5s])

private theorem open_loop_eval {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {p : Positions} {init : MachineState}
    (rem done fuel : Nat) {s : MachineState}
    (hpc7 : s.pc = BitVec.ofNat 64 (4096 + 4 * 8))
    (inv : SemInv o d p init s done rem) :
    EvalSt o (fuel + 366 * rem + 4001) s (fun st =>
      st.getReg .x11 = BitVec.ofNat 64 (wireLen (done + rem)) ∧
      bytesSlice st 34359738368 (wireLen (done + rem)) =
        (if done + rem = 128 then c2Patch (sortedIdx p) else id)
        (((p.attach.sort (fun i j => i.val ≤ j.val)).take (done + rem)).flatMap (fun i =>
          record (C19B.Op.sparse d) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) i.val) ++
        layer17Bytes (nodes (C19B.Op.sparse d) o.compression) ++
        (if done + rem = 1 then layerBytes (nodes (C19B.Op.sparse d) o.compression) else []))) := by
  induction rem generalizing done fuel s with
  | zero =>
    have hdone : done ≤ 16777216 := by have hp := positions_card_le p; have := inv.bound; omega
    simp only [Nat.add_zero, Nat.mul_zero]
    rw [show fuel + 4001 = (fuel + 4000) + 1 by omega]
    refine eval_BEQ_true (target := 397) hpc7 (by omega) rfl (by rw [inv.x16, getReg_x0]; rfl) (by decide) ?_
    intro s397 hpc397 hreg397 hv397
    have htrap397 : TrapUntouched d s397 := fun a l hl => by rw [hv397]; exact inv.trap a l hl
    have hidx397 : done = 128 → ∀ i, i < 128 → rd (view s397) (17179869184 + 8 * i) 64 =
        BitVec.ofNat 64 ((sortedIdx p).getD i 0) ∧ (sortedIdx p).getD i 0 < 16777216 := by
      intro h128 i hi
      have hcard : 128 ≤ p.card := by have := inv.bound; omega
      have hlen : (p.sort (· ≤ ·)).length = p.card := Finset.length_sort _
      have hg : (sortedIdx p).getD i 0 = ((p.sort (· ≤ ·))[i]'(by omega)).val := by
        unfold sortedIdx
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_map]; omega), List.getElem_map]
      rw [hg]
      refine ⟨?_, ((p.sort (· ≤ ·))[i]'(by omega)).isLt⟩
      rw [hv397, indices_rd_eq inv.idxU (by omega) (by omega)]
      exact inv.idxVal i (by omega)
    refine exit_eval done fuel (sortedIdx p) hpc397 ((hreg397 .x15).trans inv.x15) ((hreg397 .x25).trans inv.x25)
      ((hreg397 .x9).trans inv.x9) ((hreg397 .x18).trans inv.x18) hdone htrap397 hidx397 ?_
    intro t hx11 hbytes
    refine ⟨hx11, ?_⟩
    rw [hbytes]
    have hvc : bytesSlice s397 34359738368 (560 * done) = bytesSlice s 34359738368 (560 * done) :=
      bytesSlice_congr_view (by omega) (fun b _ _ => by rw [hv397])
    rw [hvc, inv.pref]
  | succ k ih =>
    have hne : s.getReg .x16 ≠ s.getReg .x0 := by
      rw [inv.x16, getReg_x0]
      intro h
      have ht := congrArg BitVec.toNat h
      rw [word_toNat_of_lt (k + 1) (by have hp := positions_card_le p; have := inv.bound; omega),
        show (0 : Word).toNat = 0 from rfl] at ht
      omega
    rw [show fuel + 366 * (k + 1) + 4001 = ((fuel + 366 * k + 4001) + 365) + 1 by omega]
    refine eval_BEQ_false hpc7 (by omega) rfl hne ?_
    intro s8 hpc8 hreg8 hv8
    have inv8 : SemInv o d p init s8 done (k + 1) := {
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
      trap := fun off len hl => by rw [hv8]; exact inv.trap off len hl
      idxU := fun b hb1 hb2 => by rw [hv8, inv.idxU b hb1 hb2]
      idxOk := inv.idxOk
      idxVal := inv.idxVal
      pref := by
        have hvc : bytesSlice s8 34359738368 (560 * done) = bytesSlice s 34359738368 (560 * done) :=
          bytesSlice_congr_view (by have hp := positions_card_le p; have := inv.bound; omega)
            (fun b _ _ => by rw [hv8])
        rw [hvc]; exact inv.pref
    }
    refine loopBody_eval hpc8 inv8 ?_
    intro s7next hpc7next invNext
    have hst := ih (done + 1) fuel hpc7next invNext
    rw [show done + 1 + k = done + (k + 1) by omega] at hst
    exact hst

private theorem prologue_eval (o : Oracle)
    (d : BitVec (8 * Artifact.submission.sizes.trapdoor)) (p : Positions)
    {fuel : Nat} {P : MachineState → Prop}
    (next : ∀ s : MachineState, s.pc = BitVec.ofNat 64 (4096 + 4 * 8) →
      SemInv o d p (Artifact.submission.initialState .opening (d, p)) s 0 p.card →
      EvalSt o fuel s P) :
    EvalSt o (fuel + 8) (Artifact.submission.initialState .opening (d, p)) P := by
  let init := Artifact.submission.initialState .opening (d, p)
  have hpc0 : init.pc = BitVec.ofNat 64 (4096 + 4 * 0) := rfl
  have hx12 : init.getReg .x12 = BitVec.ofNat 64 8589934592 := rfl
  have hx13 : init.getReg .x13 = BitVec.ofNat 64 17179869184 := rfl
  have hx15 : init.getReg .x15 = BitVec.ofNat 64 34359738368 := rfl
  have hx16 : init.getReg .x16 = BitVec.ofNat 64 p.card := rfl
  -- 0: ADDI x9, x12, 0
  refine eval_ADDI hpc0 (by omega) rfl (by decide) ?_
  intro s1 hpc1 hx9_1 hreg1 hv1
  -- 1: LUI x28, 131072
  refine eval_LUI hpc1 (by omega) rfl (by decide) (v := BitVec.ofNat 64 536870912) (by decide) ?_
  intro s2 hpc2 hx28_2 hreg2 hv2
  have hx9_2 : s2.getReg .x9 = BitVec.ofNat 64 8589934592 := by
    rw [hreg2 .x9 (by decide), hx9_1, hx12]; decide
  -- 2: ADD x28, x9, x28
  refine eval_ADD hpc2 (by omega) rfl (by decide) ?_
  intro s3 hpc3 hx28_3 hreg3 hv3
  have hx28_3' : s3.getReg .x28 = BitVec.ofNat 64 9126805504 := by
    rw [hx28_3, hx9_2, hx28_2]; decide
  -- 3: ADDI x18, x13, 0
  refine eval_ADDI hpc3 (by omega) rfl (by decide) ?_
  intro s4 hpc4 hx18_4 hreg4 hv4
  -- 4: ADDI x25, x15, 0
  refine eval_ADDI hpc4 (by omega) rfl (by decide) ?_
  intro s5 hpc5 hx25_5 hreg5 hv5
  -- 5: LUI x29, 4096
  refine eval_LUI hpc5 (by omega) rfl (by decide) (v := BitVec.ofNat 64 16777216) (by decide) ?_
  intro s6 hpc6 hx29_6 hreg6 hv6
  -- 6: ADDI x30, x28, 176
  refine eval_ADDI hpc6 (by omega) rfl (by decide) ?_
  intro s7 hpc7 hx30_7 hreg7 hv7
  have hx30_7' : s7.getReg .x30 = BitVec.ofNat 64 9126805680 := by
    rw [hx30_7, hreg6 .x28 (by decide), hreg5 .x28 (by decide), hreg4 .x28 (by decide), hx28_3',
      add_ofNat_lit _ 176 (by decide)]
  have hkeep7 : ∀ r, r ≠ .x9 → r ≠ .x28 → r ≠ .x18 → r ≠ .x25 → r ≠ .x29 → r ≠ .x30 →
      s7.getReg r = init.getReg r := fun r h9 h28 h18 h25 h29 h5 =>
    (hreg7 r h5).trans ((hreg6 r h29).trans ((hreg5 r h25).trans
      ((hreg4 r h18).trans ((hreg3 r h28).trans ((hreg2 r h28).trans (hreg1 r h9))))))
  have htrap0 : TrapUntouched d init := by
    intro off len hl
    exact opening_init_trapdoor d p off len hl
  have hidxOk : ∀ j, j < p.card → (rd (view init) (17179869184 + 8 * j) 64).toNat < 16777216 := by
    intro j hj
    have hlt : ((p.sort (· ≤ ·))[j]'(by simpa using hj)).val < 16777216 :=
      ((p.sort (· ≤ ·))[j]'(by simpa using hj)).isLt
    change (rd (view (Artifact.submission.initialState .opening (d, p)))
      (Artifact.submission.layout.indices + 8 * j) 64).toNat < 16777216
    rw [opening_init_index d p j hj, word_toNat_of_lt _ (by omega)]
    exact hlt
  have hidxVal : ∀ j, (hj : j < p.card) →
      rd (view init) (17179869184 + 8 * j) 64 =
        BitVec.ofNat 64 ((p.sort (· ≤ ·))[j]'(by simpa using hj)).val := by
    intro j hj
    exact opening_init_index d p j hj
  -- 7: ADDI x21, x9, 32
  refine eval_ADDI hpc7 (by omega) rfl (by decide) ?_
  intro s8 hpc8 hx21_8 hreg8 hv8
  have hx9_7 : s7.getReg .x9 = BitVec.ofNat 64 8589934592 :=
    (hreg7 .x9 (by decide)).trans ((hreg6 .x9 (by decide)).trans ((hreg5 .x9 (by decide)).trans
      ((hreg4 .x9 (by decide)).trans ((hreg3 .x9 (by decide)).trans hx9_2))))
  have inv8 : SemInv o d p init s8 0 p.card := {
    x5 := (hreg8 .x5 (by decide)).trans (by
      rw [hkeep7 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl)
    x9 := (hreg8 .x9 (by decide)).trans ((hreg7 .x9 (by decide)).trans ((hreg6 .x9 (by decide)).trans ((hreg5 .x9 (by decide)).trans
      ((hreg4 .x9 (by decide)).trans ((hreg3 .x9 (by decide)).trans hx9_2)))))
    x28 := (hreg8 .x28 (by decide)).trans ((hreg7 .x28 (by decide)).trans ((hreg6 .x28 (by decide)).trans ((hreg5 .x28 (by decide)).trans
      ((hreg4 .x28 (by decide)).trans hx28_3'))))
    x25 := (hreg8 .x25 (by decide)).trans (by
      rw [hreg7 .x25 (by decide), hreg6 .x25 (by decide), hx25_5,
        hreg4 .x15 (by decide), hreg3 .x15 (by decide), hreg2 .x15 (by decide), hreg1 .x15 (by decide), hx15]
      decide)
    x29 := (hreg8 .x29 (by decide)).trans ((hreg7 .x29 (by decide)).trans hx29_6)
    x30 := (hreg8 .x30 (by decide)).trans (hx30_7')
    x21 := by rw [hx21_8, hx9_7, add_ofNat_lit _ 32 (by decide)]
    x18 := (hreg8 .x18 (by decide)).trans (by
      rw [hreg7 .x18 (by decide), hreg6 .x18 (by decide), hreg5 .x18 (by decide), hx18_4,
        hreg3 .x13 (by decide), hreg2 .x13 (by decide), hreg1 .x13 (by decide), hx13]
      decide)
    x15 := (hreg8 .x15 (by decide)).trans (by
      rw [hkeep7 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx15])
    x16 := (hreg8 .x16 (by decide)).trans ((hkeep7 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16)
    bound := by omega
    trap := fun off len hl => by rw [hv8, hv7, hv6, hv5, hv4, hv3, hv2, hv1]; exact htrap0 off len hl
    idxU := fun k hk1 hk2 => by rw [hv8, hv7, hv6, hv5, hv4, hv3, hv2, hv1]
    idxOk := hidxOk
    idxVal := hidxVal
    pref := by simp [bytesSlice]
  }
  exact next s8 hpc8 inv8

theorem open_meaning : C19B.Op.OpenMeaningC2 := by
  intro o _ _ ⟨_, d⟩ _ p
  have hpcard : p.card ≤ 16777216 := positions_card_le p
  let fuelRem := Artifact.submission.steps .opening - (4009 + 366 * p.card)
  have hfuel : fuelRem + 366 * p.card + 4001 + 8 = Artifact.submission.steps .opening := by
    change (1099511627776 - (4009 + 366 * p.card)) + 366 * p.card + 4001 + 8 = 1099511627776
    omega
  have hwl : wireLen p.card ≤ 560 * p.card + 6144 := by unfold wireLen; split_ifs <;> omega
  have main : EvalSt o (fuelRem + 366 * p.card + 4001 + 8)
      (Artifact.submission.initialState .opening (d, p)) (fun st =>
        st.getReg .x11 = BitVec.ofNat 64 (wireLen p.card) ∧
        bytesSlice st 34359738368 (wireLen p.card) =
          c2Out p (reconstruct (C19B.Op.sparse d) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) p)) := by
    refine prologue_eval o d p (fun s hpc7 inv => ?_)
    have hl := open_loop_eval p.card 0 fuelRem hpc7 inv
    rw [Nat.zero_add, List.take_of_length_le (by simp)] at hl
    have hc : ∀ X : Proof, (if p.card = 128 then c2Patch (sortedIdx p) else id) X = c2Out p X := by
      intro X; unfold c2Out; split <;> rfl
    simp only [hc] at hl
    exact hl
  rw [hfuel] at main
  obtain ⟨hx11, hbytes⟩ := main
  have hmem : evalExec o openImg (Artifact.submission.steps .opening)
      (Artifact.submission.initialState .opening (d, p)) ∈
      support (Artifact.submission.run .opening (d, p)) := by
    rw [open_coin_free d p]
    exact evalExec_mem_support o openImg _ _
  have hsucc : C19B.Op.candidate.openingSucceeded
      (evalExec o openImg (Artifact.submission.steps .opening)
        (Artifact.submission.initialState .opening (d, p))) = true :=
    (open_runs d p _ hmem).2.1
  have hx11nat : ((evalExec o openImg (Artifact.submission.steps .opening)
      (Artifact.submission.initialState .opening (d, p))).state.getReg .x11).toNat = wireLen p.card := by
    rw [hx11, word_toNat_of_lt _ (by omega)]
  unfold C19B.Op.output
  rw [open_coin_free d p]
  change C19B.Op.candidate.readProof
      (evalExec o openImg (Artifact.submission.steps .opening)
        (Artifact.submission.initialState .opening (d, p))) = _
  rw [readProof_eq_bytesSlice]
  simp only [hsucc, ↓reduceIte, hx11nat]
  exact hbytes

end Wave1B
