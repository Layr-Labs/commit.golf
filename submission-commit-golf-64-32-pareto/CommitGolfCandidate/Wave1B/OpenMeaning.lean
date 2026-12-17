import CommitGolfCandidate.Wave1B.OpenExec
import CommitGolfCandidate.Wave1B.OpenCode
import CommitGolfCandidate.Wave1B.Step
import CommitGolfCandidate.Wave1B.Semantics
import CommitGolfCandidate.C20A.Store

/-! # Wave 1B opening semantic proof (`open_meaning`)

Proves `Wave1B.open_meaning : C19B.Op.OpenMeaning` by symbolic deterministic execution of
`Artifact.submission.image .opening` (`evalExec o openImg`) using atomic-`t` 1-step combinators,
showing that the emitted `784 * p.card` bytes equal `reconstruct (C19B.Op.sparse d) compress π p`. -/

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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
    (hi : openExpected pc = ins) (hp : isPlain ins = true) (hm : memAccess s ins = none)
    (next : EvalSt o f (execInstrBr s ins) P) :
    EvalSt o (f + 1) s P :=
  eval_ord hpc hlt hi (by cases ins <;> simp_all [isPlain])
    (step_nonMem s ins hp hm) next

private theorem eval_plain_next {o : Oracle} {f pc : Nat} {s : MachineState} {ins : Instr}
    {dst : Reg} {v : Word} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
    (hi : openExpected pc = .ADDI dst rs imm) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs + signExtend12 imm →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem eval_ADD {o : Oracle} {f pc : Nat} {s : MachineState} {dst r1 r2 : Reg}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
    (hi : openExpected pc = .ADD dst r1 r2) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg r1 + s.getReg r2 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem eval_SUB {o : Oracle} {f pc : Nat} {s : MachineState} {dst r1 r2 : Reg}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
    (hi : openExpected pc = .SUB dst r1 r2) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg r1 - s.getReg r2 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem eval_XOR {o : Oracle} {f pc : Nat} {s : MachineState} {dst r1 r2 : Reg}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
    (hi : openExpected pc = .XOR dst r1 r2) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg r1 ^^^ s.getReg r2 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem eval_XORI {o : Oracle} {f pc : Nat} {s : MachineState} {dst rs : Reg} {imm : BitVec 12}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
    (hi : openExpected pc = .XORI dst rs imm) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs ^^^ signExtend12 imm →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem eval_ANDI {o : Oracle} {f pc : Nat} {s : MachineState} {dst rs : Reg} {imm : BitVec 12}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
    (hi : openExpected pc = .ANDI dst rs imm) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs &&& signExtend12 imm →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem eval_SLLI {o : Oracle} {f pc : Nat} {s : MachineState} {dst rs : Reg} {sh : BitVec 6}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
    (hi : openExpected pc = .SLLI dst rs sh) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs <<< sh.toNat →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem eval_SRLI {o : Oracle} {f pc : Nat} {s : MachineState} {dst rs : Reg} {sh : BitVec 6}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
    (hi : openExpected pc = .SRLI dst rs sh) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs >>> sh.toNat →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem eval_LUI {o : Oracle} {f pc : Nat} {s : MachineState} {dst : Reg} {imm : BitVec 20}
    {v : Word} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
    (hi : openExpected pc = .LUI dst imm) (hdst : dst ≠ .x0)
    (hv : (imm.zeroExtend 32 <<< 12).signExtend 64 = v)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = v → (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → EvalSt o f t P) :
    EvalSt o (f + 1) s P :=
  eval_plain_next hpc hlt hi rfl rfl hdst (by subst hv; rfl) next

private theorem eval_LD {o : Oracle} {f pc : Nat} {s : MachineState} {dst rs : Reg} {u : BitVec 12}
    {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 561)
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

private theorem put_digest_lowWord (m : Mem) (i : Index) :
    let pair := 9126805504 + 416 * (i.val / 2)
    let rep := pair + 200 * (i.val % 2)
    let dig := pair + 168 + 32 * (i.val % 2)
    let lw : BitVec 64 := rd m (pair + 400 + 8 * (i.val % 2)) 64
    let orig : BitVec 64 := rd m dig 64
    rd (put m dig (orig ^^^ lw)) rep 1600 = toggle i lw (rd m rep 1600) := by
  intro pair rep dig lw orig
  unfold toggle
  by_cases hev : c3pEven i
  · have hpar : i.val % 2 = 0 := by unfold c3pEven at hev; simpa using hev
    have hdig : dig = rep + 168 := by dsimp [dig, rep, pair]; omega
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [bit_rd _ _ hj, hdig, put]
    have hsp : c3pSplit i (rd m rep 1600) =
        (c3pEvenDigest (rd m rep 1600), (rd m rep 1600).extractLsb' 0 1344) := by
      unfold c3pSplit; rw [if_pos hev]; rfl
    have hinv : (c3pSplit i).symm (twist ((0 : BitVec 192) ++ lw) (c3pSplit i (rd m rep 1600))) =
        ((c3pEvenDigest (rd m rep 1600) ^^^ ((0 : BitVec 192) ++ lw)) ++
          (rd m rep 1600).extractLsb' 0 1344) := by
      rw [hsp]; unfold twist c3pSplit; rw [if_pos hev]; rfl
    have horig : ∀ j0 < 64, orig.getLsbD j0 = m (8 * (rep + 168) + j0) := fun j0 hj0 =>
      (bit_rd m dig hj0).trans (by rw [hdig])
    rw [hinv]
    have hcw : ∀ x : BitVec 1600, c3pEvenDigest x = x.extractLsb' 1344 256 := fun _ => rfl
    rw [hcw, show (0 : BitVec 192) = 0#192 from rfl]
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
    by_cases hlt1344 : j < 1344
    · simp only [hlt1344, ↓reduceIte, decide_eq_true, Bool.true_and, Nat.zero_add, bit_rd _ _ hj]
      exact ite_eq_right (fun h => by omega)
    · by_cases hlt1408 : j - 1344 < 64
      · simp only [hlt1344, ↓reduceIte, hlt1408, and_self, ite_true,
          show 8 * (rep + 168) ≤ 8 * rep + j ∧ 8 * rep + j < 8 * (rep + 168) + 64 by omega,
          decide_eq_true (show j - 1344 < 256 by omega), Bool.true_and,
          show 1344 + (j - 1344) = j by omega, bit_rd _ _ hj,
          show 8 * rep + j - 8 * (rep + 168) = j - 1344 by omega, horig _ hlt1408,
          show 8 * (rep + 168) + (j - 1344) = 8 * rep + j by omega]
      · simp only [hlt1344, ↓reduceIte, hlt1408, Bool.xor_false,
          show ¬ (8 * (rep + 168) ≤ 8 * rep + j ∧ 8 * rep + j < 8 * (rep + 168) + 64) by omega,
          decide_eq_true (show j - 1344 < 256 by omega), Bool.true_and,
          show 1344 + (j - 1344) = j by omega, bit_rd _ _ hj]
  · have hpar : i.val % 2 = 1 := by unfold c3pEven at hev; omega
    have hdig : dig = rep := by dsimp [dig, rep, pair]; omega
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [bit_rd _ _ hj, hdig, put]
    have hsp : c3pSplit i (rd m rep 1600) =
        (outputDigest (rd m rep 1600), (rd m rep 1600).extractLsb' 256 1344) := by
      unfold c3pSplit; rw [ite_eq_right hev]; rfl
    have hinv : (c3pSplit i).symm (twist ((0 : BitVec 192) ++ lw) (c3pSplit i (rd m rep 1600))) =
        ((rd m rep 1600).extractLsb' 256 1344 ++
          (outputDigest (rd m rep 1600) ^^^ ((0 : BitVec 192) ++ lw))) := by
      rw [hsp]; unfold twist c3pSplit; rw [ite_eq_right hev]; rfl
    have horig : ∀ j0 < 64, orig.getLsbD j0 = m (8 * rep + j0) := fun j0 hj0 =>
      (bit_rd m dig hj0).trans (by rw [hdig])
    rw [hinv]
    have how : ∀ x : BitVec 1600, outputDigest x = x.extractLsb' 0 256 := fun _ => rfl
    rw [how, show (0 : BitVec 192) = 0#192 from rfl]
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
    by_cases hlt256 : j < 256
    · by_cases hlt64 : j < 64
      · simp only [hlt256, ↓reduceIte, hlt64,
          show 8 * rep ≤ 8 * rep + j ∧ 8 * rep + j < 8 * rep + 64 by omega, and_self,
          decide_eq_true hlt256, decide_true, Bool.true_and, Nat.zero_add, bit_rd _ _ hj,
          show 8 * rep + j - 8 * rep = j by omega, horig j hlt64]
      · simp only [hlt256, ↓reduceIte, hlt64, Bool.xor_false,
          show ¬ (8 * rep ≤ 8 * rep + j ∧ 8 * rep + j < 8 * rep + 64) by omega,
          decide_eq_true hlt256, decide_true, Bool.true_and, Nat.zero_add, bit_rd _ _ hj]
    · simp only [hlt256, ↓reduceIte,
        show ¬ (8 * rep ≤ 8 * rep + j ∧ 8 * rep + j < 8 * rep + 64) by omega,
        decide_eq_true (show j - 256 < 1344 by omega), Bool.true_and,
        show 256 + (j - 256) = j by omega, bit_rd _ _ hj]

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
    (hf : ∀ h < 24, bytesSlice s (base + 16 + 32 * h) 32 = digestBytes (f h)) :
    bytesSlice s base 784 =
      GradedTwoPermutation.Sampling.Wave1B.saltBytes sal ++ (List.range 24).flatMap fun h => digestBytes (f h) := by
  rw [show (784 : Nat) = 16 + 32 * 24 by omega, bytesSlice_append, hs,
    bytesSlice_tail_eq s (base + 16) f 24 hf]

/-! ### Reusable block evaluators (`eval_copy1`, `eval_copy4`, `eval_hashSeq`, `eval_sublevel`, `eval_highSib`) -/

private theorem eval_copy1 {o : Oracle} {f pc : Nat} {s : MachineState}
    {dstBase srcReg : Reg} {srcOff dstOff : Nat} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 1 < 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 8 ≤ 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 3 ≤ 561)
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
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 3 * n ≤ 561)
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
  x18 : s.getReg .x18 = BitVec.ofNat 64 (17179869184 + 8 * done)
  x15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done)
  x16 : s.getReg .x16 = BitVec.ofNat 64 rem
  bound : done + rem ≤ p.card
  trap : TrapUntouched d s
  idxU : IndicesUntouched init s
  idxOk : ∀ j, j < p.card → (rd (view init) (17179869184 + 8 * j) 64).toNat < 16777216
  idxVal : ∀ j, (hj : j < p.card) →
    rd (view init) (17179869184 + 8 * j) 64 =
      BitVec.ofNat 64 ((p.sort (· ≤ ·))[j]'(by simpa using hj)).val
  pref : bytesSlice s 34359738368 (784 * done) =
    ((p.attach.sort (fun i j => i.val ≤ j.val)).take done).flatMap fun i =>
      record (C19B.Op.sparse d) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) i.val

private theorem trap_stored {d : BitVec (8 * Artifact.submission.sizes.trapdoor)} {s : MachineState}
    (ht : TrapUntouched d s) (i : Index) :
    rd (view s) (9126805504 + 416 * (i.val / 2) + 200 * (i.val % 2)) 1600 = (C19B.Op.sparse d).stored i := by
  have hi : i.val < 16777216 := i.isLt
  have hl : C19B.Op.replyAt i + 200 ≤ Artifact.submission.sizes.trapdoor := by
    unfold C19B.Op.replyAt C19B.Op.pairAt
    change _ ≤ 4026531840; omega
  have hs := ht (C19B.Op.replyAt i) 200 hl
  have heq : 8589934592 + C19B.Op.replyAt i = 9126805504 + 416 * (i.val / 2) + 200 * (i.val % 2) := by
    unfold C19B.Op.replyAt C19B.Op.pairAt; omega
  rw [← heq]; exact hs

private theorem trap_lowWord {d : BitVec (8 * Artifact.submission.sizes.trapdoor)} {s : MachineState}
    (ht : TrapUntouched d s) (i : Index) :
    rd (view s) (9126805504 + 416 * (i.val / 2) + 400 + 8 * (i.val % 2)) 64 = (C19B.Op.sparse d).lowWord i := by
  have hi : i.val < 16777216 := i.isLt
  have hl : C19B.Op.extraAt i + 8 ≤ Artifact.submission.sizes.trapdoor := by
    unfold C19B.Op.extraAt C19B.Op.pairAt
    change _ ≤ 4026531840; omega
  have hs := ht (C19B.Op.extraAt i) 8 hl
  have heq : 8589934592 + C19B.Op.extraAt i = 9126805504 + 416 * (i.val / 2) + 400 + 8 * (i.val % 2) := by
    unfold C19B.Op.extraAt C19B.Op.pairAt; omega
  rw [← heq]; exact hs

private theorem trap_high {d : BitVec (8 * Artifact.submission.sizes.trapdoor)} {s : MachineState}
    (ht : TrapUntouched d s) {n : Nat} (hn : n < 524288) :
    rd (view s) (8589934592 + 32 * n) 256 = (C19B.Op.sparse d).high n := by
  have hsz : Artifact.submission.sizes.trapdoor = 4026531840 := rfl
  exact ht (32 * n) 32 (by omega)

private theorem trap_digestWindow {d : BitVec (8 * Artifact.submission.sizes.trapdoor)} {s : MachineState}
    (ht : TrapUntouched d s) (i : Index) :
    rd (view s) (9126805504 + 416 * (i.val / 2) + 168 + 32 * (i.val % 2)) 256 =
      leaves (C19B.Op.sparse d) i := by
  have hi : i.val < 16777216 := i.isLt
  have hl : C19B.Op.digestAt i + 32 ≤ Artifact.submission.sizes.trapdoor := by
    unfold C19B.Op.digestAt C19B.Op.pairAt
    change _ ≤ 4026531840; omega
  have hs := ht (C19B.Op.digestAt i) 32 hl
  have heq : 8589934592 + C19B.Op.digestAt i = 9126805504 + 416 * (i.val / 2) + 168 + 32 * (i.val % 2) := by
    unfold C19B.Op.digestAt C19B.Op.pairAt; omega
  rw [← heq, hs]
  exact (C19B.Op.window d i).symm

private theorem eval_sublevel {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {s : MachineState}
    {f baseIdx shift maskBits sibBase dstBase steps nodeBase done lev : Nat}
    {idx : Index} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * baseIdx))
    (hbase : 159 ≤ baseIdx) (hlim : baseIdx + (17 + 3 * steps) ≤ 305)
    (hcode : ∀ j < 17 + 3 * steps, openExpected (baseIdx + j) =
      sublevelExpected shift (2 ^ maskBits - 1) sibBase dstBase j)
    (hsh : shift < 64) (hmLo : 1 ≤ maskBits) (hmHi : 2 ^ maskBits - 1 < 2048)
    (hsib : sibBase + 32 * 2 ^ maskBits ≤ dstBase)
    (hdst : dstBase + 32 * (steps + 1) ≤ 2048) (hstep8 : sibBase % 8 = 0 ∧ dstBase % 8 = 0)
    (hstepsPow : steps + 1 = 2 ^ (maskBits - 1))
    (ht0 : s.getReg .x5 = 0) (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx.val)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * lev))
    (hdone : done + 1 ≤ 16777216) (hlev : lev ≤ 4)
    (hnPos : 0 < nodeBase / 2) (hnHi : nodeBase / 2 + steps < LENGTH) (hnEven : nodeBase % 2 = 0)
    (hsibVals : ∀ r < 2 ^ maskBits,
      rd (view s) (sibBase + 32 * r) 256 =
        binHeap o.compression (leaves (C19B.Op.sparse d)) (nodeBase + r))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (baseIdx + 17 + 3 * steps)) →
      t.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * (lev + 1)) →
      (∀ r, r ≠ .x1 → r ≠ .x27 → r ≠ .x15 → r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) →
      (∀ k, k < 8 * dstBase ∨ (8 * (dstBase + 32 * (steps + 1)) ≤ k ∧
          k < 8 * (34359738368 + 784 * done + 48 + 32 * lev)) ∨
          8 * (34359738368 + 784 * done + 48 + 32 * (lev + 1)) ≤ k →
        view t k = view s k) →
      bytesSlice t (34359738368 + 784 * done + 48 + 32 * lev) 32 =
        digestBytes (binHeap o.compression (leaves (C19B.Op.sparse d))
          (nodeBase + (((idx.val / 2 ^ shift) &&& (2 ^ maskBits - 1)) ^^^ 1))) →
      (∀ r < steps + 1, rd (view t) (dstBase + 32 * r) 256 =
        binHeap o.compression (leaves (C19B.Op.sparse d)) (nodeBase / 2 + r)) →
      EvalSt o f t P) :
    EvalSt o (f + (17 + 3 * steps)) s P := by
  have hidx : idx.val < 16777216 := idx.isLt
  let mask := 2 ^ maskBits - 1
  let sibSlot := ((idx.val / 2 ^ shift) &&& mask) ^^^ 1
  have h_sib_lt : sibSlot < 2 ^ maskBits := and_xor1_lt_pow _ _ hmLo
  have h_sib_addr_lt : sibBase + 32 * sibSlot + 32 ≤ dstBase := by
    have : 32 * sibSlot + 32 ≤ 32 * 2 ^ maskBits := by omega
    omega
  rw [show f + (17 + 3 * steps) = (f + (12 + 3 * steps)) + 5 by omega]
  -- 0: SRLI x1, x19, shift
  refine eval_SRLI hpc (by omega) (hcode 0 (by omega)) (by decide) ?_
  intro s1 hpc1 hx1_1 hreg1 hv1
  have hx1_1' : s1.getReg .x1 = BitVec.ofNat 64 (idx.val / 2 ^ shift) := by
    rw [hx1_1, hx19, word_srli _ _ (by omega) hsh]
  -- 1: ANDI x1, x1, mask
  have h_div_lt : idx.val / 2 ^ shift < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  refine eval_ANDI hpc1 (by omega) (hcode 1 (by omega)) (by decide) ?_
  intro s2 hpc2 hx1_2 hreg2 hv2
  have hx1_2' : s2.getReg .x1 = BitVec.ofNat 64 ((idx.val / 2 ^ shift) &&& mask) := by
    rw [hx1_2, hx1_1', word_andi _ _ (by omega) hmHi]
  -- 2: XORI x1, x1, 1
  have h_and_lt : ((idx.val / 2 ^ shift) &&& mask) < 2048 := by
    have : ((idx.val / 2 ^ shift) &&& mask) ≤ mask := Nat.and_le_right
    omega
  refine eval_XORI hpc2 (by omega) (hcode 2 (by omega)) (by decide) ?_
  intro s3 hpc3 hx1_3 hreg3 hv3
  have hx1_3' : s3.getReg .x1 = BitVec.ofNat 64 sibSlot := by
    rw [hx1_3, hx1_2', word_xori1_lit _ (by omega)]
  -- 3: SLLI x1, x1, 5
  have h_sib_2048 : sibSlot < 2048 := by
    have : sibSlot < 2 ^ maskBits := h_sib_lt
    omega
  refine eval_SLLI hpc3 (by omega) (hcode 3 (by omega)) (by decide) ?_
  intro s4 hpc4 hx1_4 hreg4 hv4
  have hx1_4' : s4.getReg .x1 = BitVec.ofNat 64 (32 * sibSlot) := by
    rw [hx1_4, hx1_3', word_slli_k _ 5 (by omega) (by decide), Nat.mul_comm]; rfl
  -- 4: ADDI x27, x1, sibBase
  refine eval_ADDI hpc4 (by omega) (hcode 4 (by omega)) (by decide) ?_
  intro s5 hpc5 hx27_5 hreg5 hv5
  have hx27_5' : s5.getReg .x27 = BitVec.ofNat 64 (sibBase + 32 * sibSlot) := by
    rw [hx27_5, hx1_4', add_ofNat_small _ _ (by omega), Nat.add_comm]
  have hkeep5 : ∀ r, r ≠ .x1 → r ≠ .x27 → s5.getReg r = s.getReg r := fun r hr1 hr27 =>
    (hreg5 r hr27).trans ((hreg4 r hr1).trans ((hreg3 r hr1).trans ((hreg2 r hr1).trans (hreg1 r hr1))))
  have hx15_5 : s5.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * lev) :=
    (hkeep5 .x15 (by decide) (by decide)).trans hx15
  have hv5' : view s5 = view s := by rw [hv5, hv4, hv3, hv2, hv1]
  have hx27_nat : (s5.getReg .x27).toNat = sibBase + 32 * sibSlot := by
    rw [hx27_5', word_toNat_of_lt _ (by omega)]
  have hx15_nat : (s5.getReg .x15).toNat = 34359738368 + 784 * done + 48 + 32 * lev := by
    rw [hx15_5, word_toNat_of_lt _ (by omega)]
  -- 5..12: copy4 x15, x27 0 0
  rw [show f + (12 + 3 * steps) = (f + (4 + 3 * steps)) + 8 by omega]
  refine eval_copy4 (srcOff := 0) (dstOff := 0) hpc5 (by omega)
    (fun j hj => by
      rw [show baseIdx + 5 + j = baseIdx + (5 + j) by omega, hcode (5 + j) (by omega)]
      unfold sublevelExpected; split_ifs <;> first | omega | (congr 1; omega))
    (by decide) (by decide)
    (by rw [hx27_nat]; omega) (by rw [hx27_nat]; omega)
    (by rw [hx15_nat]; omega) (by rw [hx15_nat]; omega)
    (Or.inr (by rw [hx27_nat, hx15_nat]; omega)) (by decide) (by decide) ?_
  intro s6 hpc6 hreg6 hv6_dis hv6_rd
  rw [hx15_nat, Nat.add_zero] at hv6_dis hv6_rd
  rw [hx27_nat] at hv6_rd
  simp only [Nat.add_zero] at hv6_rd
  rw [hv5'] at hv6_dis hv6_rd
  have hkeep6 : ∀ r, r ≠ .x1 → r ≠ .x27 → s6.getReg r = s.getReg r := fun r hr1 hr27 =>
    (hreg6 r hr1).trans (hkeep5 r hr1 hr27)
  have hx15_6 : s6.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * lev) :=
    (hkeep6 .x15 (by decide) (by decide)).trans hx15
  -- 13: ADDI x15, x15, 32
  rw [show f + (4 + 3 * steps) = (f + (3 + 3 * steps)) + 1 by omega]
  refine eval_ADDI hpc6 (by omega) (hcode 13 (by omega)) (by decide) ?_
  intro s7 hpc7 hx15_7 hreg7 hv7
  have hx15_7' : s7.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * (lev + 1)) := by
    rw [hx15_7, hx15_6, add_ofNat_lit_w _ 32 (by decide), word_toNat_of_lt _ (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  -- 14: ADDI x10, x0, sibBase
  rw [show f + (3 + 3 * steps) = (f + (2 + 3 * steps)) + 1 by omega]
  refine eval_ADDI hpc7 (by omega) (hcode 14 (by omega)) (by decide) ?_
  intro s8 hpc8 hx10_8 hreg8 hv8
  have hx10_8' : s8.getReg .x10 = BitVec.ofNat 64 sibBase := by
    rw [hx10_8, getReg_x0, zero_add64, signExtend12_of_lt _ (by omega)]
  -- 15: ADDI x12, x0, dstBase
  rw [show f + (2 + 3 * steps) = (f + (1 + 3 * steps)) + 1 by omega]
  refine eval_ADDI hpc8 (by omega) (hcode 15 (by omega)) (by decide) ?_
  intro s9 hpc9 hx12_9 hreg9 hv9
  have hx12_9' : s9.getReg .x12 = BitVec.ofNat 64 dstBase := by
    rw [hx12_9, getReg_x0, zero_add64, signExtend12_of_lt _ (by omega)]
  have hx10_9 : s9.getReg .x10 = BitVec.ofNat 64 sibBase := (hreg9 .x10 (by decide)).trans hx10_8'
  have hx15_9 : s9.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * (lev + 1)) :=
    (hreg9 .x15 (by decide)).trans ((hreg8 .x15 (by decide)).trans hx15_7')
  have hkeep9 : ∀ r, r ≠ .x1 → r ≠ .x27 → r ≠ .x15 → r ≠ .x10 → r ≠ .x12 → s9.getReg r = s.getReg r :=
    fun r hr1 hr27 hr15 hr10 hr12 =>
      (hreg9 r hr12).trans ((hreg8 r hr10).trans ((hreg7 r hr15).trans (hkeep6 r hr1 hr27)))
  have hv9' : view s9 = view s6 := by rw [hv9, hv8, hv7]
  -- 16: ECALL comp
  rw [show f + (1 + 3 * steps) = (f + 3 * steps) + 1 by omega]
  refine eval_comp hpc9 (by omega) (hcode 16 (by omega))
    ((hkeep9 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht0)
    ((hkeep9 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hk)
    ((hkeep9 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hlen)
    (by rw [hx10_9, word_toNat_of_lt _ (by omega)]; exact hstep8.1)
    (by rw [hx12_9', word_toNat_of_lt _ (by omega)]; exact hstep8.2)
    (by rw [hx10_9, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx12_9', word_toNat_of_lt _ (by omega)]; omega) ?_
  intro s10 hpc10 hreg10 hv10
  have hx10_10 : s10.getReg .x10 = BitVec.ofNat 64 sibBase := (hreg10 .x10).trans hx10_9
  have hx12_10 : s10.getReg .x12 = BitVec.ofNat 64 dstBase := (hreg10 .x12).trans hx12_9'
  rw [hx10_9, hx12_9', word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega)] at hv10
  have hsib_s10 : ∀ r < 2 ^ maskBits,
      rd (view s10) (sibBase + 32 * r) 256 =
        binHeap o.compression (leaves (C19B.Op.sparse d)) (nodeBase + r) := by
    intro r hr
    have hdis_r : (8 * (sibBase + 32 * r) + 256 ≤ 8 * dstBase) := by omega
    have hdis_s : ∀ k, 8 * (sibBase + 32 * r) ≤ k → k < 8 * (sibBase + 32 * r) + 256 →
        view s10 k = view s k := by
      intro k hk1 hk2
      rw [hv10, put, ite_eq_right (by omega), hv9']
      exact hv6_dis k (by omega)
    rw [rd_congr _ _ hdis_s]
    exact hsibVals r hr
  have hsteps64 : 64 * (steps + 1) ≤ 32 * 2 ^ maskBits := by
    have h2 : 2 * (steps + 1) = 2 ^ maskBits := by
      rw [hstepsPow, ← Nat.pow_succ']
      congr 1; omega
    omega
  refine eval_hashSeq steps (step10 := 64) hpc10 (by omega)
    (fun j hj => by
      rw [show baseIdx + 16 + 1 + j = baseIdx + (17 + j) by omega, hcode (17 + j) (by omega)]
      simp [sublevelExpected]
      split_ifs <;> first | omega | rfl)
    (by decide) (by decide)
    ((hreg10 .x5).trans ((hkeep9 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht0))
    ((hreg10 .x13).trans ((hkeep9 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hk))
    ((hreg10 .x11).trans ((hkeep9 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hlen))
    hx10_10 hx12_10 hstep8.1 (by omega) hstep8.2 (by omega) (Or.inr (by omega)) ?_
  intro t hpct hregt hvt_dis hvt_vals
  have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
  refine next t (by rw [hpct]; try (congr 2; omega))
    ((hregt .x15 (by decide) (by decide)).trans ((hreg10 .x15).trans hx15_9))
    (fun r hr1 hr27 hr15 hr10 hr12 =>
      (hregt r hr10 hr12).trans ((hreg10 r).trans (hkeep9 r hr1 hr27 hr15 hr10 hr12)))
    (fun k hk => ?_) ?_ ?_
  · rw [hvt_dis k (by omega), hv10, put, ite_eq_right (fun h => by rw [hdim] at h; omega), hv9']
    exact hv6_dis k (by omega)
  · have hcong : bytesSlice t (34359738368 + 784 * done + 48 + 32 * lev) 32 =
        bytesSlice s6 (34359738368 + 784 * done + 48 + 32 * lev) 32 := by
      refine bytesSlice_congr_view (by omega) (fun k hk1 hk2 => ?_)
      rw [hvt_dis k (by omega), hv10, put, ite_eq_right (fun h => by rw [hdim] at h; omega), hv9']
    rw [hcong, bytesSlice_32_eq_digestBytes _ _ (by omega), hv6_rd, hsibVals _ h_sib_lt]
  · intro r hr
    cases r with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      have hc : rd (view t) dstBase 256 = rd (view s10) dstBase 256 :=
        rd_congr _ _ (fun k hk1 hk2 => hvt_dis k (Or.inl (by omega)))
      rw [hc, hv10]; erw [selfRead]
      have hconc : rd (view s9) sibBase 512 =
          rd (view s9) (sibBase + 32) 256 ++ rd (view s9) sibBase 256 := concatRead (view s9) sibBase 32 256
      have hs9_0 : rd (view s9) sibBase 256 = rd (view s) sibBase 256 :=
        rd_congr _ _ (fun k hk1 hk2 => by rw [hv9']; exact hv6_dis k (by omega))
      have hs9_1 : rd (view s9) (sibBase + 32) 256 = rd (view s) (sibBase + 32) 256 :=
        rd_congr _ _ (fun k hk1 hk2 => by rw [hv9']; exact hv6_dis k (by omega))
      have h0 := hsibVals 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at h0
      have h1 := hsibVals 1 (by omega); simp only [Nat.mul_one] at h1
      rw [hconc, hs9_0, hs9_1, h0, h1]
      have hb := binHeap_branch o.compression (leaves (C19B.Op.sparse d)) hnPos (by omega)
      rw [show 2 * (nodeBase / 2) = nodeBase by omega] at hb
      exact hb.symm
    | succ r' =>
      have hv := hvt_vals r' (by omega)
      rw [show dstBase + 32 * (r' + 1) = dstBase + 32 * (r' + 1) by rfl]
      rw [hv]
      have hconc : rd (view s10) (sibBase + 64 * (r' + 1)) 512 =
          rd (view s10) (sibBase + 64 * (r' + 1) + 32) 256 ++
          rd (view s10) (sibBase + 64 * (r' + 1)) 256 :=
        concatRead (view s10) (sibBase + 64 * (r' + 1)) 32 256
      rw [hconc,
        show sibBase + 64 * (r' + 1) = sibBase + 32 * (2 * (r' + 1)) by omega,
        show sibBase + 32 * (2 * (r' + 1)) + 32 = sibBase + 32 * (2 * (r' + 1) + 1) by omega,
        hsib_s10 (2 * (r' + 1)) (by omega), hsib_s10 (2 * (r' + 1) + 1) (by omega)]
      have hb := binHeap_branch o.compression (leaves (C19B.Op.sparse d))
        (show 0 < nodeBase / 2 + (r' + 1) by omega) (by omega)
      rw [show 2 * (nodeBase / 2 + (r' + 1)) = nodeBase + 2 * (r' + 1) by omega,
        Nat.add_assoc nodeBase (2 * (r' + 1)) 1] at hb
      exact hb.symm

private theorem eval_highSib_one {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    (h : Nat) (hlo : 6 ≤ h) (hhi : h < 24)
    {f done : Nat} {s : MachineState} {idx : Index} {P : MachineState → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * (320 + 13 * (h - 6))))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (16777216 + idx.val))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 8589934592)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * (h - 1)))
    (hdone : done + 1 ≤ 16777216)
    (htrap : TrapUntouched d s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (320 + 13 * (h + 1 - 6))) →
      t.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * h) →
      (∀ r, r ≠ .x1 → r ≠ .x27 → r ≠ .x15 → t.getReg r = s.getReg r) →
      (∀ k, k < 8 * (34359738368 + 784 * done + 48 + 32 * (h - 1)) ∨
          8 * (34359738368 + 784 * done + 48 + 32 * h) ≤ k → view t k = view s k) →
      bytesSlice t (34359738368 + 784 * done + 16 + 32 * h) 32 =
        digestBytes (nodes (C19B.Op.sparse d) o.compression (((LENGTH + idx.val) / 2 ^ h) ^^^ 1)) →
      EvalSt o f t P) :
    EvalSt o (f + 13) s P := by
  have hidx : idx.val < 16777216 := idx.isLt
  have hL : LENGTH = 16777216 := rfl
  let pc0 := 320 + 13 * (h - 6)
  have hpc0 : pc0 < 554 := by omega
  have hcode : ∀ j < 13, openExpected (pc0 + j) = highSibExpected h j := fun j hj => by
    have hr1 : 320 ≤ pc0 + j := by dsimp [pc0]; omega
    have hr2 : pc0 + j < 554 := by dsimp [pc0]; omega
    rw [openExpected_ge320 hr1 hr2, show pc0 + j - 320 = 13 * (h - 6) + j by omega,
      show 6 + (13 * (h - 6) + j) / 13 = h by omega,
      show (13 * (h - 6) + j) % 13 = j by omega]
  let sib := ((16777216 + idx.val) / 2 ^ h) ^^^ 1
  have hsb : 0 < sib ∧ sib < 524288 := by
    have hb := bin_level_node_range idx.val hidx h (by omega) hhi
    simp only [hL] at hb
    exact ⟨hb.1, hb.2.2.1 hlo⟩
  rw [show f + 13 = (f + 9) + 4 by omega]
  -- 0: SRLI x1, x20, h
  refine eval_SRLI hpc (by omega) (hcode 0 (by omega)) (by decide) ?_
  intro s1 hpc1 hx1_1 hreg1 hv1
  have hx1_1' : s1.getReg .x1 = BitVec.ofNat 64 ((16777216 + idx.val) / 2 ^ h) := by
    rw [hx1_1, hx20, word_srli _ _ (by omega) (by omega)]
  -- 1: XORI x1, x1, 1
  have hdiv : (16777216 + idx.val) / 2 ^ h < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  refine eval_XORI hpc1 (by omega) (hcode 1 (by omega)) (by decide) ?_
  intro s2 hpc2 hx1_2 hreg2 hv2
  have hx1_2' : s2.getReg .x1 = BitVec.ofNat 64 sib := by
    rw [hx1_2, hx1_1', word_xori1_lit _ hdiv]
  -- 2: SLLI x1, x1, 5
  refine eval_SLLI hpc2 (by omega) (hcode 2 (by omega)) (by decide) ?_
  intro s3 hpc3 hx1_3 hreg3 hv3
  have hx1_3' : s3.getReg .x1 = BitVec.ofNat 64 (32 * sib) := by
    rw [hx1_3, hx1_2', word_slli_k _ 5 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx9_3 : s3.getReg .x9 = BitVec.ofNat 64 8589934592 :=
    (hreg3 .x9 (by decide)).trans ((hreg2 .x9 (by decide)).trans ((hreg1 .x9 (by decide)).trans hx9))
  -- 3: ADD x27, x9, x1
  refine eval_ADD hpc3 (by omega) (hcode 3 (by omega)) (by decide) ?_
  intro s4 hpc4 hx27_4 hreg4 hv4
  have hx27_4' : s4.getReg .x27 = BitVec.ofNat 64 (8589934592 + 32 * sib) := by
    rw [hx27_4, hx9_3, hx1_3', ← BitVec.ofNat_add]
  have hkeep4 : ∀ r, r ≠ .x1 → r ≠ .x27 → s4.getReg r = s.getReg r := fun r hr1 hr27 =>
    (hreg4 r hr27).trans ((hreg3 r hr1).trans ((hreg2 r hr1).trans (hreg1 r hr1)))
  have hx15_4 : s4.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * (h - 1)) :=
    (hkeep4 .x15 (by decide) (by decide)).trans hx15
  have hv4' : view s4 = view s := by rw [hv4, hv3, hv2, hv1]
  have hx27_nat : (s4.getReg .x27).toNat = 8589934592 + 32 * sib := by
    rw [hx27_4', word_toNat_of_lt _ (by omega)]
  have hx15_nat : (s4.getReg .x15).toNat = 34359738368 + 784 * done + 48 + 32 * (h - 1) := by
    rw [hx15_4, word_toNat_of_lt _ (by omega)]
  -- 4..11: copy4 x15, x27 0 0
  rw [show f + 9 = (f + 1) + 8 by omega]
  refine eval_copy4 (srcOff := 0) (dstOff := 0) hpc4 (by omega)
    (fun j hj => by
      rw [show pc0 + 4 + j = pc0 + (4 + j) by omega, hcode (4 + j) (by omega)]
      unfold highSibExpected; interval_cases j <;> rfl)
    (by decide) (by decide)
    (by rw [hx27_nat]; omega) (by rw [hx27_nat]; omega)
    (by rw [hx15_nat]; omega) (by rw [hx15_nat]; omega)
    (Or.inr (by rw [hx27_nat, hx15_nat]; omega)) (by decide) (by decide) ?_
  intro s12 hpc12 hreg12 hv12_dis hv12_rd
  rw [hx15_nat, Nat.add_zero] at hv12_dis hv12_rd
  rw [hx27_nat] at hv12_rd
  simp only [Nat.add_zero] at hv12_rd
  rw [hv4'] at hv12_dis hv12_rd
  have hkeep12 : ∀ r, r ≠ .x1 → r ≠ .x27 → s12.getReg r = s.getReg r := fun r hr1 hr27 =>
    (hreg12 r hr1).trans (hkeep4 r hr1 hr27)
  have hx15_12 : s12.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * (h - 1)) :=
    (hkeep12 .x15 (by decide) (by decide)).trans hx15
  -- 12: ADDI x15, x15, 32
  refine eval_ADDI hpc12 (by omega) (hcode 12 (by omega)) (by decide) ?_
  intro s13 hpc13 hx15_13 hreg13 hv13
  have hv13_dis : ∀ k, k < 8 * (34359738368 + 784 * done + 48 + 32 * (h - 1)) ∨
      8 * (34359738368 + 784 * done + 48 + 32 * h) ≤ k → view s13 k = view s k := by
    intro k hk; rw [hv13]; exact hv12_dis k (by omega)
  have hslice : bytesSlice s13 (34359738368 + 784 * done + 16 + 32 * h) 32 =
      digestBytes (nodes (C19B.Op.sparse d) o.compression (((LENGTH + idx.val) / 2 ^ h) ^^^ 1)) := by
    rw [show 34359738368 + 784 * done + 16 + 32 * h =
        34359738368 + 784 * done + 48 + 32 * (h - 1) by omega]
    rw [bytesSlice_32_eq_digestBytes s13 _ (by omega),
      rd_congr _ _ (fun k hk1 hk2 => by rw [hv13]), hv12_rd, trap_high htrap hsb.2]
    have hsb' : (LENGTH + idx.val) / 2 ^ h ^^^ 1 < 524288 := hsb.2
    unfold nodes
    rw [ite_eq_left hsb']
    rfl
  exact next s13 (by rw [hpc13]; try (congr 2; omega))
    (by rw [hx15_13, hx15_12, add_ofNat_lit_w _ 32 (by decide), word_toNat_of_lt _ (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega))
    (fun r hr1 hr27 hr15 => (hreg13 r hr15).trans (hkeep12 r hr1 hr27))
    hv13_dis hslice

private theorem eval_highSib_all {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    (rem h : Nat) {f done : Nat} {s : MachineState} {idx : Index} {P : MachineState → Prop}
    (hlo : 6 ≤ h) (hsum : h + rem ≤ 24)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * (320 + 13 * (h - 6))))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (16777216 + idx.val))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 8589934592)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * (h - 1)))
    (hdone : done + 1 ≤ 16777216) (htrap : TrapUntouched d s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (320 + 13 * (h + rem - 6))) →
      t.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * (h + rem - 1)) →
      (∀ r, r ≠ .x1 → r ≠ .x27 → r ≠ .x15 → t.getReg r = s.getReg r) →
      (∀ k, k < 8 * (34359738368 + 784 * done + 48 + 32 * (h - 1)) ∨
          8 * (34359738368 + 784 * done + 48 + 32 * (h + rem - 1)) ≤ k → view t k = view s k) →
      (∀ j < rem, bytesSlice t (34359738368 + 784 * done + 16 + 32 * (h + j)) 32 =
        digestBytes (nodes (C19B.Op.sparse d) o.compression (((LENGTH + idx.val) / 2 ^ (h + j)) ^^^ 1))) →
      EvalSt o f t P) :
    EvalSt o (f + 13 * rem) s P := by
  induction rem generalizing h s with
  | zero =>
    simp only [Nat.add_zero, Nat.mul_zero] at hpc next ⊢
    exact next s hpc hx15 (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ hj => by omega)
  | succ k ih =>
    rw [show f + 13 * (k + 1) = (f + 13 * k) + 13 by omega]
    refine eval_highSib_one h hlo (by omega) hpc hx20 hx9 hx15 hdone htrap ?_
    intro s1 hpc1 hx15_1 hreg1 hv1_dis hslice0
    have htrap1 : TrapUntouched d s1 :=
      trapUntouched_put_disjoint htrap hv1_dis (Or.inr (by omega))
    have hpc1' : s1.pc = BitVec.ofNat 64 (4096 + 4 * (320 + 13 * (h + 1 - 6))) := by
      rw [hpc1]
    have hx15_1' : s1.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * (h + 1 - 1)) := by
      rw [hx15_1]; try exact congrArg (BitVec.ofNat 64) (by omega)
    refine ih (h + 1) (by omega) (by omega) hpc1'
      ((hreg1 .x20 (by decide) (by decide) (by decide)).trans hx20)
      ((hreg1 .x9 (by decide) (by decide) (by decide)).trans hx9) hx15_1' htrap1 ?_
    intro t hpt hx15_t hreg_t hvt_dis hslices
    refine next t (by rw [hpt]; exact congrArg (BitVec.ofNat 64) (by omega))
      (by rw [hx15_t]; exact congrArg (BitVec.ofNat 64) (by omega))
      (fun r hr1 hr27 hr15 => (hreg_t r hr1 hr27 hr15).trans (hreg1 r hr1 hr27 hr15))
      (fun b hb => by
        rw [hvt_dis b (by omega), hv1_dis b (by omega)])
      (fun j hj => by
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          have hc : bytesSlice t (34359738368 + 784 * done + 16 + 32 * h) 32 =
              bytesSlice s1 (34359738368 + 784 * done + 16 + 32 * h) 32 :=
            bytesSlice_congr_view (by omega) (fun b hb1 hb2 => hvt_dis b (Or.inl (by omega)))
          rw [hc]; exact hslice0
        | succ j' =>
          have hsj := hslices j' (by omega)
          rw [show h + 1 + j' = h + (j' + 1) by omega] at hsj
          exact hsj)

/-! ### Main loop body stages (`loopHead1..4_eval`, `loopBody_eval`) -/

private theorem loopHead1_eval {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {p : Positions} {init s : MachineState} {f done rem : Nat}
    {P : MachineState → Prop}
    (hpc8 : s.pc = BitVec.ofNat 64 (4096 + 4 * 8))
    (inv : SemInv o d p init s done (rem + 1))
    (next : ∀ (t : MachineState) (idx : Index),
      idx = ((p.attach.sort (fun i j => i.val ≤ j.val))[done]'(by have := inv.bound; simpa using (show done < p.card by omega))).val →
      t.pc = BitVec.ofNat 64 (4096 + 4 * 16) →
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

private theorem loopHead2_eval {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {f : Nat} {s : MachineState} {idx : Index} {P : MachineState → Prop}
    (hpc16 : s.pc = BitVec.ofNat 64 (4096 + 4 * 16))
    (hx5 : s.getReg .x5 = 0)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx.val)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2)))
    (htrap : TrapUntouched d s)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 36) →
      (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x7 →
        r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → t.getReg r = s.getReg r) →
      (∀ k, k < 8 * 128 ∨ 8 * 328 ≤ k → view t k = view s k) →
      rd (view t) 312 128 =
        recoverSalt (C19B.Op.sparse d) (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) idx →
      EvalSt o f t P) :
    EvalSt o (f + 20) s P := by
  have hidx : idx.val < 16777216 := idx.isLt
  let par := idx.val &&& 1
  have hpar_mod : par = idx.val % 2 := Nat.and_one_is_mod idx.val
  have hpar : par < 2 := by rw [hpar_mod]; omega
  have hpair : idx.val / 2 < 8388608 := by omega
  -- 16: ANDI x1, x19, 1
  refine eval_ANDI hpc16 (by omega) rfl (by decide) ?_
  intro s17 hpc17 hx1_17 hreg17 hv17
  have hx1_17' : s17.getReg .x1 = BitVec.ofNat 64 par := by
    rw [hx1_17, hx19, word_andi1_lit idx.val (by omega)]
  -- 17: SLLI x2, x1, 3
  refine eval_SLLI hpc17 (by omega) rfl (by decide) ?_
  intro s18 hpc18 hx2_18 hreg18 hv18
  have hx2_18' : s18.getReg .x2 = BitVec.ofNat 64 (8 * par) := by
    rw [hx2_18, hx1_17', word_slli_k _ 3 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx26_18 : s18.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2)) :=
    (hreg18 .x26 (by decide)).trans ((hreg17 .x26 (by decide)).trans hx26)
  -- 18: ADD x2, x26, x2
  refine eval_ADD hpc18 (by omega) rfl (by decide) ?_
  intro s19 hpc19 hx2_19 hreg19 hv19
  have hx2_19' : s19.getReg .x2 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2) + 8 * par) := by
    rw [hx2_19, hx26_18, hx2_18', ← BitVec.ofNat_add]
  have h19al : (s19.getReg .x2 + signExtend12 400).toNat % 8 = 0 := by
    rw [hx2_19', add_ofNat_lit _ 400 (by decide), word_toNat_of_lt _ (by omega)]; omega
  have h19hi : (s19.getReg .x2 + signExtend12 400).toNat + 8 ≤ 68719476736 := by
    rw [hx2_19', add_ofNat_lit _ 400 (by decide), word_toNat_of_lt _ (by omega)]; omega
  -- 19: LD x6, 400(x2)
  refine eval_LD hpc19 (by omega) rfl (by decide) h19al h19hi ?_
  intro s20 hpc20 hx6_20 hreg20 hv20
  have hv19' : view s19 = view s := by rw [hv19, hv18, hv17]
  have hx6_20' : s20.getReg .x6 = (C19B.Op.sparse d).lowWord idx := by
    rw [hx6_20, hx2_19', add_ofNat_lit _ 400 (by decide), word_toNat_of_lt _ (by omega),
      hv19', hpar_mod, Nat.add_right_comm _ (8 * (idx.val % 2)) 400]
    exact trap_lowWord htrap idx
  have hx1_20 : s20.getReg .x1 = BitVec.ofNat 64 par :=
    (hreg20 .x1 (by decide)).trans ((hreg19 .x1 (by decide)).trans ((hreg18 .x1 (by decide)).trans hx1_17'))
  -- 20: SLLI x2, x1, 5
  refine eval_SLLI hpc20 (by omega) rfl (by decide) ?_
  intro s21 hpc21 hx2_21 hreg21 hv21
  have hx2_21' : s21.getReg .x2 = BitVec.ofNat 64 (32 * par) := by
    rw [hx2_21, hx1_20, word_slli_k _ 5 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx26_21 : s21.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2)) :=
    (hreg21 .x26 (by decide)).trans ((hreg20 .x26 (by decide)).trans ((hreg19 .x26 (by decide)).trans hx26_18))
  -- 21: ADD x2, x26, x2
  refine eval_ADD hpc21 (by omega) rfl (by decide) ?_
  intro s22 hpc22 hx2_22 hreg22 hv22
  have hx2_22' : s22.getReg .x2 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2) + 32 * par) := by
    rw [hx2_22, hx26_21, hx2_21', ← BitVec.ofNat_add]
  have h22al : (s22.getReg .x2 + signExtend12 168).toNat % 8 = 0 := by
    rw [hx2_22', add_ofNat_lit _ 168 (by decide), word_toNat_of_lt _ (by omega)]; omega
  have h22hi : (s22.getReg .x2 + signExtend12 168).toNat + 8 ≤ 68719476736 := by
    rw [hx2_22', add_ofNat_lit _ 168 (by decide), word_toNat_of_lt _ (by omega)]; omega
  -- 22: LD x7, 168(x2)
  refine eval_LD hpc22 (by omega) rfl (by decide) h22al h22hi ?_
  intro s23 hpc23 hx7_23 hreg23 hv23
  let dig := 9126805504 + 416 * (idx.val / 2) + 168 + 32 * par
  have hdigNat : (s22.getReg .x2 + signExtend12 168).toNat = dig := by
    rw [hx2_22', add_ofNat_lit _ 168 (by decide), word_toNat_of_lt _ (by omega)]
    dsimp [dig]; omega
  have hv22' : view s22 = view s := by rw [hv22, hv21, hv20, hv19']
  have hv23' : view s23 = view s := by rw [hv23, hv22']
  have hx7_23' : s23.getReg .x7 = rd (view s) dig 64 := by
    rw [hx7_23, hdigNat, hv22']
  have hx6_23 : s23.getReg .x6 = (C19B.Op.sparse d).lowWord idx :=
    (hreg23 .x6 (by decide)).trans ((hreg22 .x6 (by decide)).trans ((hreg21 .x6 (by decide)).trans hx6_20'))
  -- 23: XOR x6, x7, x6
  refine eval_XOR hpc23 (by omega) rfl (by decide) ?_
  intro s24 hpc24 hx6_24 hreg24 hv24
  have hx6_24' : s24.getReg .x6 = rd (view s) dig 64 ^^^ (C19B.Op.sparse d).lowWord idx := by
    rw [hx6_24, (hreg24 .x7 (by decide)).trans hx7_23' |> fun _ => hx7_23', hx6_23]
  -- Wait: hreg24 has `s24.getReg .x6 = s23.getReg .x7 ^^^ s23.getReg .x6` directly!
  have hx2_24 : s24.getReg .x2 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2) + 32 * par) :=
    (hreg24 .x2 (by decide)).trans ((hreg23 .x2 (by decide)).trans hx2_22')
  have h24nat : (s24.getReg .x2 + signExtend12 168).toNat = dig := by
    rw [hx2_24, add_ofNat_lit _ 168 (by decide), word_toNat_of_lt _ (by omega)]
    dsimp [dig]; omega
  -- 24: SD x2, x6, 168
  refine eval_SD hpc24 (by omega) rfl (by rw [h24nat]; omega) (by rw [h24nat]; omega) ?_
  intro s25 hpc25 hreg25 hv25
  have hpres25 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x6 → r ≠ .x7 → s25.getReg r = s.getReg r :=
    fun r h1 h2 h6 h7 =>
      (hreg25 r).trans ((hreg24 r h6).trans ((hreg23 r h7).trans ((hreg22 r h2).trans
        ((hreg21 r h2).trans ((hreg20 r h6).trans ((hreg19 r h2).trans
        ((hreg18 r h2).trans (hreg17 r h1))))))))
  have hx1_25 : s25.getReg .x1 = BitVec.ofNat 64 par :=
    (hreg25 .x1).trans ((hreg24 .x1 (by decide)).trans ((hreg23 .x1 (by decide)).trans
      ((hreg22 .x1 (by decide)).trans ((hreg21 .x1 (by decide)).trans hx1_20))))
  have hx26_25 : s25.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2)) :=
    (hpres25 .x26 (by decide) (by decide) (by decide) (by decide)).trans hx26
  have hx2_25 : s25.getReg .x2 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2) + 32 * par) :=
    (hreg25 .x2).trans hx2_24
  have hx7_25 : s25.getReg .x7 = rd (view s) dig 64 :=
    (hreg25 .x7).trans ((hreg24 .x7 (by decide)).trans hx7_23')
  have hv25' : view s25 = put (view s) dig (rd (view s) dig 64 ^^^ (C19B.Op.sparse d).lowWord idx) := by
    rw [hv25, h24nat, hx6_24, hx7_23', hx6_23, hv24, hv23']
  -- 25: SLLI x3, x1, 7
  refine eval_SLLI hpc25 (by omega) rfl (by decide) ?_
  intro s26 hpc26 hx3_26 hreg26 hv26
  have hx3_26' : s26.getReg .x3 = BitVec.ofNat 64 (128 * par) := by
    rw [hx3_26, hx1_25, word_slli_k _ 7 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx1_26 : s26.getReg .x1 = BitVec.ofNat 64 par := (hreg26 .x1 (by decide)).trans hx1_25
  -- 26: SLLI x4, x1, 6
  refine eval_SLLI hpc26 (by omega) rfl (by decide) ?_
  intro s27 hpc27 hx4_27 hreg27 hv27
  have hx4_27' : s27.getReg .x4 = BitVec.ofNat 64 (64 * par) := by
    rw [hx4_27, hx1_26, word_slli_k _ 6 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx3_27 : s27.getReg .x3 = BitVec.ofNat 64 (128 * par) := (hreg27 .x3 (by decide)).trans hx3_26'
  have hx1_27 : s27.getReg .x1 = BitVec.ofNat 64 par := (hreg27 .x1 (by decide)).trans hx1_26
  -- 27: ADD x3, x3, x4
  refine eval_ADD hpc27 (by omega) rfl (by decide) ?_
  intro s28 hpc28 hx3_28 hreg28 hv28
  have hx3_28' : s28.getReg .x3 = BitVec.ofNat 64 (192 * par) := by
    rw [hx3_28, hx3_27, hx4_27', ← BitVec.ofNat_add]; congr 1; omega
  have hx1_28 : s28.getReg .x1 = BitVec.ofNat 64 par := (hreg28 .x1 (by decide)).trans hx1_27
  -- 28: SLLI x4, x1, 3
  refine eval_SLLI hpc28 (by omega) rfl (by decide) ?_
  intro s29 hpc29 hx4_29 hreg29 hv29
  have hx4_29' : s29.getReg .x4 = BitVec.ofNat 64 (8 * par) := by
    rw [hx4_29, hx1_28, word_slli_k _ 3 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx3_29 : s29.getReg .x3 = BitVec.ofNat 64 (192 * par) := (hreg29 .x3 (by decide)).trans hx3_28'
  -- 29: ADD x3, x3, x4
  refine eval_ADD hpc29 (by omega) rfl (by decide) ?_
  intro s30 hpc30 hx3_30 hreg30 hv30
  have hx3_30' : s30.getReg .x3 = BitVec.ofNat 64 (200 * par) := by
    rw [hx3_30, hx3_29, hx4_29', ← BitVec.ofNat_add]; congr 1; omega
  have hkeep30 : ∀ r, r ≠ .x3 → r ≠ .x4 → s30.getReg r = s25.getReg r := fun r h3 h4 =>
    (hreg30 r h3).trans ((hreg29 r h4).trans ((hreg28 r h3).trans ((hreg27 r h4).trans (hreg26 r h3))))
  have hx26_30 : s30.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2)) :=
    (hkeep30 .x26 (by decide) (by decide)).trans hx26_25
  -- 30: ADD x10, x26, x3
  refine eval_ADD hpc30 (by omega) rfl (by decide) ?_
  intro s31 hpc31 hx10_31 hreg31 hv31
  have hx10_31' : s31.getReg .x10 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2) + 200 * par) := by
    rw [hx10_31, hx26_30, hx3_30', ← BitVec.ofNat_add]
  -- 31: ADDI x11, x0, 200
  refine eval_ADDI hpc31 (by omega) rfl (by decide) ?_
  intro s32 hpc32 hx11_32 hreg32 hv32
  -- 32: ADDI x12, x0, 128
  refine eval_ADDI hpc32 (by omega) rfl (by decide) ?_
  intro s33 hpc33 hx12_33 hreg33 hv33
  -- 33: ADDI x13, x0, 2
  refine eval_ADDI hpc33 (by omega) rfl (by decide) ?_
  intro s34 hpc34 hx13_34 hreg34 hv34
  have hkeep34 : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s34.getReg r = s30.getReg r :=
    fun r h10 h11 h12 h13 =>
      (hreg34 r h13).trans ((hreg33 r h12).trans ((hreg32 r h11).trans (hreg31 r h10)))
  have hx10_34 : s34.getReg .x10 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2) + 200 * par) :=
    (hreg34 .x10 (by decide)).trans ((hreg33 .x10 (by decide)).trans ((hreg32 .x10 (by decide)).trans hx10_31'))
  have hx11_34 : s34.getReg .x11 = 200 := by
    rw [(hreg34 .x11 (by decide)).trans ((hreg33 .x11 (by decide)).trans hx11_32), getReg_x0]; decide
  have hx12_34 : s34.getReg .x12 = 128 := by
    rw [(hreg34 .x12 (by decide)).trans hx12_33, getReg_x0]; decide
  have hx13_34' : s34.getReg .x13 = 2 := by
    rw [hx13_34, getReg_x0]; decide
  have hx5_34 : s34.getReg .x5 = 0 :=
    (hkeep34 .x5 (by decide) (by decide) (by decide) (by decide)).trans
      ((hkeep30 .x5 (by decide) (by decide)).trans ((hpres25 .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5))
  let rep := 9126805504 + 416 * (idx.val / 2) + 200 * par
  have h10nat : (s34.getReg .x10).toNat = rep := by
    rw [hx10_34, word_toNat_of_lt _ (by omega)]
  have hv34' : view s34 = view s25 := by
    rw [hv34, hv33, hv32, hv31, hv30, hv29, hv28, hv27, hv26]
  -- 34: ECALL invPerm
  refine eval_invPerm hpc34 (by omega) rfl hx5_34 hx13_34' hx11_34
    (by rw [h10nat]; omega) (by rw [hx12_34]; decide)
    (by rw [h10nat]; omega) (by rw [hx12_34]; decide) ?_
  intro s35 hpc35 hreg35 hv35
  have hraw : rd (view s34) (s34.getReg .x10).toNat 1600 = raw (C19B.Op.sparse d) idx := by
    rw [h10nat, hv34', hv25']
    have hlow : (C19B.Op.sparse d).lowWord idx = rd (view s) (9126805504 + 416 * (idx.val / 2) + 400 + 8 * (idx.val % 2)) 64 :=
      (trap_lowWord htrap idx).symm
    have hst : (C19B.Op.sparse d).stored idx = rd (view s) rep 1600 := by
      rw [show rep = 9126805504 + 416 * (idx.val / 2) + 200 * (idx.val % 2) by dsimp [rep]; omega]
      exact (trap_stored htrap idx).symm
    unfold raw
    rw [hst]
    have htog := put_digest_lowWord (view s) idx
    simp only [← hpar_mod] at htog hlow
    rw [← hlow] at htog
    exact htog
  have hx2_35 : s35.getReg .x2 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2) + 32 * par) :=
    (hreg35 .x2).trans ((hkeep34 .x2 (by decide) (by decide) (by decide) (by decide)).trans
      ((hkeep30 .x2 (by decide) (by decide)).trans hx2_25))
  have hx7_35 : s35.getReg .x7 = rd (view s) dig 64 :=
    (hreg35 .x7).trans ((hkeep34 .x7 (by decide) (by decide) (by decide) (by decide)).trans
      ((hkeep30 .x7 (by decide) (by decide)).trans hx7_25))
  have h35nat : (s35.getReg .x2 + signExtend12 168).toNat = dig := by
    rw [hx2_35, add_ofNat_lit _ 168 (by decide), word_toNat_of_lt _ (by omega)]
    dsimp [dig]; omega
  -- 35: SD x2, x7, 168
  refine eval_SD hpc35 (by omega) rfl (by rw [h35nat]; omega) (by rw [h35nat]; omega) ?_
  intro s36 hpc36 hreg36 hv36
  have hx12nat : (s34.getReg .x12).toNat = 128 := by rw [hx12_34]; decide
  have hv36' : view s36 = put (put (put (view s) dig (rd (view s) dig 64 ^^^ (C19B.Op.sparse d).lowWord idx)) 128
      ((BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation).inverse (raw (C19B.Op.sparse d) idx)))
      dig (rd (view s) dig 64) := by
    rw [hv36, h35nat, hx7_35, hv35, hx12nat, hraw, hv34', hv25']
  have hv36_comm : view s36 = put (view s) 128
      ((BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation).inverse (raw (C19B.Op.sparse d) idx)) := by
    have hpw : PERMUTATION_WIDTH = 1600 := rfl
    rw [hv36']
    rw [put_comm _ dig 128 _ _ (Or.inr (by dsimp [dig]; rw [hpw]; omega))]
    have hro : rd (view s) dig 64 =
        rd (put (view s) 128 ((BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation).inverse
          (raw (C19B.Op.sparse d) idx))) dig 64 :=
      rd_congr _ _ (fun k hk1 hk2 => by
        rw [put, ite_eq_right (fun h => by rw [hpw] at h; dsimp [dig] at *; omega)])
    rw [hro, put_restore]
  have hpw : PERMUTATION_WIDTH = 1600 := rfl
  refine next s36 hpc36 (fun r h1 h2 h3 h4 h6 h7 h10 h11 h12 h13 =>
      (hreg36 r).trans ((hreg35 r).trans ((hkeep34 r h10 h11 h12 h13).trans
        ((hkeep30 r h3 h4).trans (hpres25 r h1 h2 h6 h7)))))
    (fun k hk => by rw [hv36_comm, put, ite_eq_right (fun h => by rw [hpw] at h; omega)]) ?_
  rw [hv36_comm, inside _ _ (by omega) (by first | omega | (rw [hpw]; omega))]
  exact rfl

private theorem loopHead3_eval {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {f done : Nat} {s : MachineState} {idx : Index} {P : MachineState → Prop}
    (hpc36 : s.pc = BitVec.ofNat 64 (4096 + 4 * 36))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx.val)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2)))
    (hdone : done + 1 ≤ 16777216) (htrap : TrapUntouched d s)
    (hsalt : rd (view s) 312 128 =
      recoverSalt (C19B.Op.sparse d) (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) idx)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 54) →
      t.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48) →
      (∀ r, r ≠ .x1 → r ≠ .x27 → r ≠ .x15 → t.getReg r = s.getReg r) →
      (∀ k, k < 8 * (34359738368 + 784 * done) ∨
          8 * (34359738368 + 784 * done + 48) ≤ k → view t k = view s k) →
      bytesSlice t (34359738368 + 784 * done) 16 =
        GradedTwoPermutation.Sampling.Wave1B.saltBytes (recoverSalt (C19B.Op.sparse d) (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) idx) →
      bytesSlice t (34359738368 + 784 * done + 16) 32 =
        digestBytes (leaves (C19B.Op.sparse d) (mate idx)) →
      EvalSt o f t P) :
    EvalSt o (f + 18) s P := by
  have hidx : idx.val < 16777216 := idx.isLt
  have h15nat : (s.getReg .x15).toNat = 34359738368 + 784 * done := by
    rw [hx15, word_toNat_of_lt _ (by omega)]
  -- 36..39: copy2 312(x0)->0(x15), 320(x0)->8(x15); 40: x15 += 16
  refine eval_copy1 (srcOff := 312) (dstOff := 0) hpc36 (by omega) rfl rfl (by decide) (by decide)
    (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide)
    (by rw [h15nat]; omega) (by rw [h15nat]; omega) (by decide) ?_
  intro s38 hpc38 hreg38 hv38
  have h15_38 : (s38.getReg .x15).toNat = 34359738368 + 784 * done := by
    rw [hreg38 .x15 (by decide), h15nat]
  refine eval_copy1 (srcOff := 320) (dstOff := 8) hpc38 (by omega) rfl rfl (by decide) (by decide)
    (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide)
    (by rw [h15_38]; omega) (by rw [h15_38]; omega) (by decide) ?_
  intro s40 hpc40 hreg40 hv40
  have hv40' : view s40 =
      let m1 := put (view s) (34359738368 + 784 * done) (rd (view s) 312 64)
      put m1 (34359738368 + 784 * done + 8) (rd m1 320 64) := by
    rw [hv40, h15_38, getReg_x0, show (0 : Word).toNat = 0 from rfl, Nat.zero_add,
      hv38, h15nat, getReg_x0, show (0 : Word).toNat = 0 from rfl, Nat.zero_add, Nat.add_zero]
  have hs40_dis : ∀ k, k < 8 * (34359738368 + 784 * done) ∨
      8 * (34359738368 + 784 * done + 16) ≤ k → view s40 k = view s k := by
    intro k hk; rw [hv40']; unfold put
    simp only [show ¬(8 * (34359738368 + 784 * done + 8) ≤ k ∧
        k < 8 * (34359738368 + 784 * done + 8) + 64) by omega,
      show ¬(8 * (34359738368 + 784 * done) ≤ k ∧
        k < 8 * (34359738368 + 784 * done) + 64) by omega, ite_false]
  have hsalt40 : bytesSlice s40 (34359738368 + 784 * done) 16 =
      GradedTwoPermutation.Sampling.Wave1B.saltBytes (recoverSalt (C19B.Op.sparse d) (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) idx) := by
    rw [bytesSlice_16_eq_saltBytes _ _ (by omega), hv40',
      rd_put_concat64_2 (view s) 312 (34359738368 + 784 * done) (Or.inr (by omega)), hsalt]
  have hx15_40 : s40.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done) :=
    (hreg40 .x15 (by decide)).trans ((hreg38 .x15 (by decide)).trans hx15)
  refine eval_ADDI hpc40 (by omega) rfl (by decide) ?_
  intro s41 hpc41 hx15_41 hreg41 hv41
  have hx15_41' : s41.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 16) := by
    rw [hx15_41, hx15_40, add_ofNat_lit_w _ 16 (by decide), word_toNat_of_lt _ (by omega)]
  have hkeep41 : ∀ r, r ≠ .x1 → r ≠ .x15 → s41.getReg r = s.getReg r := fun r h1 h15 =>
    (hreg41 r h15).trans ((hreg40 r h1).trans (hreg38 r h1))
  have hx19_41 : s41.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hkeep41 .x19 (by decide) (by decide)).trans hx19
  have hx26_41 : s41.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2)) :=
    (hkeep41 .x26 (by decide) (by decide)).trans hx26
  -- 41..44: sib = (idx &&& 1) ^^^ 1, x27 = x26 + 32*sib
  let sib := (idx.val &&& 1) ^^^ 1
  have hsib : sib < 2 := and_xor1_lt_pow idx.val 1 (by decide)
  have hpair : idx.val / 2 < 8388608 := by omega
  refine eval_ANDI hpc41 (by omega) rfl (by decide) ?_
  intro s42 hpc42 hx1_42 hreg42 hv42
  have hx1_42' : s42.getReg .x1 = BitVec.ofNat 64 (idx.val &&& 1) := by
    rw [hx1_42, hx19_41, word_andi1_lit idx.val (by omega)]
  refine eval_XORI hpc42 (by omega) rfl (by decide) ?_
  intro s43 hpc43 hx1_43 hreg43 hv43
  have h_xand1 : (idx.val &&& 1) ≤ 1 := Nat.and_le_right
  have hx1_43' : s43.getReg .x1 = BitVec.ofNat 64 sib := by
    rw [hx1_43, hx1_42', word_xori1_lit _ (by omega)]
  refine eval_SLLI hpc43 (by omega) rfl (by decide) ?_
  intro s44 hpc44 hx1_44 hreg44 hv44
  have hx1_44' : s44.getReg .x1 = BitVec.ofNat 64 (32 * sib) := by
    rw [hx1_44, hx1_43', word_slli_k _ 5 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx26_44 : s44.getReg .x26 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2)) :=
    (hreg44 .x26 (by decide)).trans ((hreg43 .x26 (by decide)).trans ((hreg42 .x26 (by decide)).trans hx26_41))
  refine eval_ADD hpc44 (by omega) rfl (by decide) ?_
  intro s45 hpc45 hx27_45 hreg45 hv45
  have hx27_45' : s45.getReg .x27 = BitVec.ofNat 64 (9126805504 + 416 * (idx.val / 2) + 32 * sib) := by
    rw [hx27_45, hx26_44, hx1_44', ← BitVec.ofNat_add]
  have hkeep45 : ∀ r, r ≠ .x1 → r ≠ .x27 → r ≠ .x15 → s45.getReg r = s.getReg r := fun r h1 h27 h15 =>
    (hreg45 r h27).trans ((hreg44 r h1).trans ((hreg43 r h1).trans ((hreg42 r h1).trans (hkeep41 r h1 h15))))
  have hx15_45 : s45.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 16) :=
    (hreg45 .x15 (by decide)).trans ((hreg44 .x15 (by decide)).trans ((hreg43 .x15 (by decide)).trans
      ((hreg42 .x15 (by decide)).trans hx15_41')))
  have hv45' : view s45 = view s40 := by rw [hv45, hv44, hv43, hv42, hv41]
  -- 45..52: copy4 x15, x27 168 0
  have h27nat : (s45.getReg .x27).toNat = 9126805504 + 416 * (idx.val / 2) + 32 * sib := by
    rw [hx27_45', word_toNat_of_lt _ (by omega)]
  have h15nat45 : (s45.getReg .x15).toNat = 34359738368 + 784 * done + 16 := by
    rw [hx15_45, word_toNat_of_lt _ (by omega)]
  refine eval_copy4 (srcOff := 168) (dstOff := 0) hpc45 (by omega)
    (fun j hj => by interval_cases j <;> rfl)
    (by decide) (by decide)
    (by rw [h27nat]; omega) (by rw [h27nat]; omega)
    (by rw [h15nat45]; omega) (by rw [h15nat45]; omega)
    (Or.inr (by rw [h15nat45, h27nat]; omega)) (by decide) (by decide) ?_
  intro s53 hpc53 hreg53 hv53_dis hv53_rd
  rw [h15nat45, Nat.add_zero] at hv53_dis hv53_rd
  rw [h27nat] at hv53_rd
  have hx15_53 : s53.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 16) :=
    (hreg53 .x15 (by decide)).trans hx15_45
  -- 53: ADDI x15, x15, 32
  refine eval_ADDI hpc53 (by omega) rfl (by decide) ?_
  intro s54 hpc54 hx15_54 hreg54 hv54
  have hv54_dis : ∀ k, k < 8 * (34359738368 + 784 * done) ∨
      8 * (34359738368 + 784 * done + 48) ≤ k → view s54 k = view s k := by
    intro k hk; rw [hv54, hv53_dis k (by omega), hv45', hs40_dis k (by omega)]
  have hsalt54 : bytesSlice s54 (34359738368 + 784 * done) 16 =
      GradedTwoPermutation.Sampling.Wave1B.saltBytes (recoverSalt (C19B.Op.sparse d) (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) idx) := by
    have hc : bytesSlice s54 (34359738368 + 784 * done) 16 =
        bytesSlice s40 (34359738368 + 784 * done) 16 :=
      bytesSlice_congr_view (by omega) (fun k hk1 hk2 => by rw [hv54, hv53_dis k (by omega), hv45'])
    rw [hc]; exact hsalt40
  have hmate54 : bytesSlice s54 (34359738368 + 784 * done + 16) 32 =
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
    have haddr : 9126805504 + 416 * (idx.val / 2) + 32 * sib + 168 =
        9126805504 + 416 * ((mate idx).val / 2) + 168 + 32 * ((mate idx).val % 2) := by
      rw [hmdiv, hmpar]; omega
    rw [haddr]
    have hs45_s : rd (view s45) (9126805504 + 416 * ((mate idx).val / 2) + 168 + 32 * ((mate idx).val % 2)) 256 =
        rd (view s) (9126805504 + 416 * ((mate idx).val / 2) + 168 + 32 * ((mate idx).val % 2)) 256 :=
      rd_congr _ _ (fun k hk1 hk2 => by rw [hv45']; exact hs40_dis k (Or.inl (by omega)))
    rw [hs45_s, trap_digestWindow htrap (mate idx)]
  exact next s54 hpc54
    (by rw [hx15_54, hx15_53, add_ofNat_lit _ 32 (by decide)])
    (fun r h1 h27 h15 => (hreg54 r h15).trans ((hreg53 r h1).trans (hkeep45 r h1 h27 h15)))
    hv54_dis hsalt54 hmate54

private theorem loopHead4_eval {o : Oracle} {f : Nat} {s : MachineState} {idx : Index}
    {P : MachineState → Prop}
    (hpc54 : s.pc = BitVec.ofNat 64 (4096 + 4 * 54))
    (hx5 : s.getReg .x5 = 0)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 9126805504)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx.val)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 66) →
      (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → t.getReg r = s.getReg r) →
      t.getReg .x5 = 0 → t.getReg .x13 = 0 → t.getReg .x11 = 64 →
      t.getReg .x10 = BitVec.ofNat 64 (9126805504 + 416 * 32 * (idx.val / 64) + 168) →
      t.getReg .x12 = 0 →
      view t = put (view s) 0 (o.compression (rd (view s) (9126805504 + 416 * 32 * (idx.val / 64) + 168) 512)) →
      EvalSt o f t P) :
    EvalSt o (f + 12) s P := by
  have hidx : idx.val < 16777216 := idx.isLt
  have hgrp : idx.val / 64 < 262144 := by omega
  -- 54: SRLI x2, x19, 6
  refine eval_SRLI hpc54 (by omega) rfl (by decide) ?_
  intro s55 hpc55 hx2_55 hreg55 hv55
  have hx2_55' : s55.getReg .x2 = BitVec.ofNat 64 (idx.val / 64) := by
    rw [hx2_55, hx19, word_srli_k _ 6 (by omega) (by decide)]; rfl
  -- 55: SLLI x1, x2, 13
  refine eval_SLLI hpc55 (by omega) rfl (by decide) ?_
  intro s56 hpc56 hx1_56 hreg56 hv56
  have hx1_56' : s56.getReg .x1 = BitVec.ofNat 64 (8192 * (idx.val / 64)) := by
    rw [hx1_56, hx2_55', word_slli_k _ 13 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx2_56 : s56.getReg .x2 = BitVec.ofNat 64 (idx.val / 64) := (hreg56 .x2 (by decide)).trans hx2_55'
  -- 56: SLLI x3, x2, 12
  refine eval_SLLI hpc56 (by omega) rfl (by decide) ?_
  intro s57 hpc57 hx3_57 hreg57 hv57
  have hx3_57' : s57.getReg .x3 = BitVec.ofNat 64 (4096 * (idx.val / 64)) := by
    rw [hx3_57, hx2_56, word_slli_k _ 12 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx1_57 : s57.getReg .x1 = BitVec.ofNat 64 (8192 * (idx.val / 64)) := (hreg57 .x1 (by decide)).trans hx1_56'
  have hx2_57 : s57.getReg .x2 = BitVec.ofNat 64 (idx.val / 64) := (hreg57 .x2 (by decide)).trans hx2_56
  -- 57: ADD x1, x1, x3
  refine eval_ADD hpc57 (by omega) rfl (by decide) ?_
  intro s58 hpc58 hx1_58 hreg58 hv58
  have hx1_58' : s58.getReg .x1 = BitVec.ofNat 64 (12288 * (idx.val / 64)) := by
    rw [hx1_58, hx1_57, hx3_57', ← BitVec.ofNat_add]; congr 1; omega
  have hx2_58 : s58.getReg .x2 = BitVec.ofNat 64 (idx.val / 64) := (hreg58 .x2 (by decide)).trans hx2_57
  -- 58: SLLI x3, x2, 10
  refine eval_SLLI hpc58 (by omega) rfl (by decide) ?_
  intro s59 hpc59 hx3_59 hreg59 hv59
  have hx3_59' : s59.getReg .x3 = BitVec.ofNat 64 (1024 * (idx.val / 64)) := by
    rw [hx3_59, hx2_58, word_slli_k _ 10 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx1_59 : s59.getReg .x1 = BitVec.ofNat 64 (12288 * (idx.val / 64)) := (hreg59 .x1 (by decide)).trans hx1_58'
  -- 59: ADD x1, x1, x3
  refine eval_ADD hpc59 (by omega) rfl (by decide) ?_
  intro s60 hpc60 hx1_60 hreg60 hv60
  have hx1_60' : s60.getReg .x1 = BitVec.ofNat 64 (13312 * (idx.val / 64)) := by
    rw [hx1_60, hx1_59, hx3_59', ← BitVec.ofNat_add]; congr 1; omega
  have hkeep60 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → s60.getReg r = s.getReg r := fun r h1 h2 h3 =>
    (hreg60 r h1).trans ((hreg59 r h3).trans ((hreg58 r h1).trans ((hreg57 r h3).trans
      ((hreg56 r h1).trans (hreg55 r h2)))))
  have hx28_60 : s60.getReg .x28 = BitVec.ofNat 64 9126805504 :=
    (hkeep60 .x28 (by decide) (by decide) (by decide)).trans hx28
  -- 60: ADD x10, x28, x1
  refine eval_ADD hpc60 (by omega) rfl (by decide) ?_
  intro s61 hpc61 hx10_61 hreg61 hv61
  have hx10_61' : s61.getReg .x10 = BitVec.ofNat 64 (9126805504 + 416 * 32 * (idx.val / 64)) := by
    rw [hx10_61, hx28_60, hx1_60', ← BitVec.ofNat_add]
  -- 61: ADDI x10, x10, 168
  refine eval_ADDI hpc61 (by omega) rfl (by decide) ?_
  intro s62 hpc62 hx10_62 hreg62 hv62
  have hx10_62' : s62.getReg .x10 = BitVec.ofNat 64 (9126805504 + 416 * 32 * (idx.val / 64) + 168) := by
    rw [hx10_62, hx10_61', add_ofNat_lit _ 168 (by decide), Nat.add_assoc]
  -- 62: ADDI x12, x0, 0
  refine eval_ADDI hpc62 (by omega) rfl (by decide) ?_
  intro s63 hpc63 hx12_63 hreg63 hv63
  -- 63: ADDI x11, x0, 64
  refine eval_ADDI hpc63 (by omega) rfl (by decide) ?_
  intro s64 hpc64 hx11_64 hreg64 hv64
  -- 64: ADDI x13, x0, 0
  refine eval_ADDI hpc64 (by omega) rfl (by decide) ?_
  intro s65 hpc65 hx13_65 hreg65 hv65
  have hkeep65 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
      s65.getReg r = s.getReg r := fun r h1 h2 h3 h10 h11 h12 h13 =>
    (hreg65 r h13).trans ((hreg64 r h11).trans ((hreg63 r h12).trans
      ((hreg62 r h10).trans ((hreg61 r h10).trans (hkeep60 r h1 h2 h3)))))
  have hx10_65 : s65.getReg .x10 = BitVec.ofNat 64 (9126805504 + 416 * 32 * (idx.val / 64) + 168) :=
    (hreg65 .x10 (by decide)).trans ((hreg64 .x10 (by decide)).trans
      ((hreg63 .x10 (by decide)).trans hx10_62'))
  have hx12_65 : s65.getReg .x12 = 0 := by
    rw [(hreg65 .x12 (by decide)).trans ((hreg64 .x12 (by decide)).trans hx12_63), getReg_x0]; decide
  have hx11_65 : s65.getReg .x11 = 64 := by
    rw [(hreg65 .x11 (by decide)).trans hx11_64, getReg_x0]; decide
  have hx13_65' : s65.getReg .x13 = 0 := by rw [hx13_65, getReg_x0]; decide
  have hx5_65 : s65.getReg .x5 = 0 :=
    (hkeep65 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5
  have h10nat : (s65.getReg .x10).toNat = 9126805504 + 416 * 32 * (idx.val / 64) + 168 := by
    rw [hx10_65, word_toNat_of_lt _ (by omega)]
  have hv65' : view s65 = view s := by
    rw [hv65, hv64, hv63, hv62, hv61, hv60, hv59, hv58, hv57, hv56, hv55]
  -- 65: ECALL comp
  refine eval_comp hpc65 (by omega) rfl hx5_65 hx13_65' hx11_65
    (by rw [h10nat]; omega) (by rw [hx12_65]; decide)
    (by rw [h10nat]; omega) (by rw [hx12_65]; decide) ?_
  intro s66 hpc66 hreg66 hv66
  have hx12nat : (s65.getReg .x12).toNat = 0 := by rw [hx12_65]; decide
  rw [hx12nat, h10nat, hv65'] at hv66
  exact next s66 hpc66
    (fun r h1 h2 h3 h10 h11 h12 h13 => (hreg66 r).trans (hkeep65 r h1 h2 h3 h10 h11 h12 h13))
    ((hreg66 .x5).trans hx5_65) ((hreg66 .x13).trans hx13_65') ((hreg66 .x11).trans hx11_65)
    ((hreg66 .x10).trans hx10_65) ((hreg66 .x12).trans hx12_65) hv66

private theorem loopBody_eval {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {p : Positions} {init s : MachineState} {f done rem : Nat} {P : MachineState → Prop}
    (hpc8 : s.pc = BitVec.ofNat 64 (4096 + 4 * 8))
    (inv : SemInv o d p init s done (rem + 1))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 7) →
      SemInv o d p init t (done + 1) rem → EvalSt o f t P) :
    EvalSt o (f + 549) s P := by
  have bnd := inv.bound
  have hdone : done + 1 ≤ 16777216 := by have hp := positions_card_le p; omega
  rw [show f + 549 = (f + 541) + 8 by omega]
  refine loopHead1_eval hpc8 inv ?_
  intro s16 idx hidxEq hpc16 hx19_16 hx26_16 hkeep16 hv16
  have hidx : idx.val < 16777216 := idx.isLt
  have hx5_16 : s16.getReg .x5 = 0 := (hkeep16 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x5
  have htrap16 : TrapUntouched d s16 := fun a l hl => by rw [hv16]; exact inv.trap a l hl
  -- 16..35
  rw [show f + 541 = (f + 521) + 20 by omega]
  refine loopHead2_eval hpc16 hx5_16 hx19_16 hx26_16 htrap16 ?_
  intro s36 hpc36 hkeep36 hv36_dis hsalt36
  have hv36_pref : bytesSlice s36 34359738368 (784 * done) = bytesSlice s 34359738368 (784 * done) := by
    refine bytesSlice_congr_view (by omega) (fun k hk1 hk2 => ?_)
    rw [hv36_dis k (by omega), hv16]
  have htrap36 : TrapUntouched d s36 :=
    trapUntouched_put_disjoint htrap16 hv36_dis (Or.inl (by omega))
  have hx15_36 : s36.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done) :=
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
  rw [show f + 521 = (f + 503) + 18 by omega]
  refine loopHead3_eval hpc36 hx15_36 hx19_36 hx26_36 hdone htrap36 hsalt36 ?_
  intro s54 hpc54 hx15_54 hkeep54 hv54_dis hsliceSalt hsliceMate
  have hkeepAll54 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s54.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep54 _ (by decide) (by decide) (by decide)).trans
        ((hkeep36 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans
        (hkeep16 _ (by decide) (by decide) (by decide) (by decide) (by decide)))
  have htrap54 : TrapUntouched d s54 := trapUntouched_put_disjoint htrap36 hv54_dis (Or.inr (by omega))
  have hx19_54 : s54.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hkeep54 .x19 (by decide) (by decide) (by decide)).trans hx19_36
  -- 54..65
  rw [show f + 503 = (f + 491) + 12 by omega]
  refine loopHead4_eval hpc54 ((hkeepAll54 .x5 (by simp)).trans inv.x5)
    ((hkeepAll54 .x28 (by simp)).trans inv.x28) hx19_54 ?_
  intro s66 hpc66 hkeep66 hx5_66 hx13_66 hx11_66 hx10_66 hx12_66 hv66
  have hkeepAll66 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s66.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep66 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (hkeepAll54 _ (by simp))
  have hx19_66 : s66.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hkeep66 .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19_54
  have hx15_66 : s66.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48) :=
    (hkeep66 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15_54
  -- 66..158: eval_hashSeq 31
  rw [show f + 491 = (f + 398) + 3 * 31 by omega]
  have hx12_66' : s66.getReg .x12 = BitVec.ofNat 64 0 := hx12_66
  refine eval_hashSeq 31 (step10 := 416) hpc66 (by omega) (fun j hj => openExpected_hashSeq hj)
    (by decide) (by decide) hx5_66 hx13_66 hx11_66 hx10_66 hx12_66'
    (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) ?_
  intro s159 hpc159 hkeep159 hv159_dis hv159_vals
  have hkeepAll159 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s159.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep159 _ (by decide) (by decide)).trans (hkeepAll66 _ (by simp))
  have hx19_159 : s159.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hkeep159 .x19 (by decide) (by decide)).trans hx19_66
  have hx15_159 : s159.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * 0) := by
    rw [hkeep159 .x15 (by decide) (by decide), hx15_66]
  have hx13_159 : s159.getReg .x13 = 0 := (hkeep159 .x13 (by decide) (by decide)).trans hx13_66
  have hx11_159 : s159.getReg .x11 = 64 := (hkeep159 .x11 (by decide) (by decide)).trans hx11_66
  have hgrp : idx.val / 64 < 262144 := by omega
  have hL : LENGTH = 16777216 := rfl
  have hL1_vals : ∀ r < 32, rd (view s159) (32 * r) 256 =
      binHeap o.compression (leaves (C19B.Op.sparse d)) (8388608 + 32 * (idx.val / 64) + r) := by
    intro r hr
    let k := 32 * (idx.val / 64) + r
    have hk : k < 8388608 := by dsimp [k]; omega
    have hk0lt : 2 * k < LENGTH := by rw [hL]; omega
    have hk1lt : 2 * k + 1 < LENGTH := by rw [hL]; omega
    have hPair : rd (view s54) (9126805504 + 416 * k + 168) 512 =
        leaves (C19B.Op.sparse d) ⟨2 * k + 1, hk1lt⟩ ++ leaves (C19B.Op.sparse d) ⟨2 * k, hk0lt⟩ := by
      rw [concatRead _ _ 32 256]
      have h0 : rd (view s54) (9126805504 + 416 * k + 168) 256 = leaves (C19B.Op.sparse d) ⟨2 * k, hk0lt⟩ := by
        have ht := trap_digestWindow htrap54 ⟨2 * k, hk0lt⟩
        rw [show (⟨2 * k, hk0lt⟩ : Index).val / 2 = k by change (2 * k) / 2 = k; omega,
          show (⟨2 * k, hk0lt⟩ : Index).val % 2 = 0 by change (2 * k) % 2 = 0; omega] at ht
        simpa using ht
      have h1 : rd (view s54) (9126805504 + 416 * k + 168 + 32) 256 = leaves (C19B.Op.sparse d) ⟨2 * k + 1, hk1lt⟩ := by
        have ht := trap_digestWindow htrap54 ⟨2 * k + 1, hk1lt⟩
        rw [show (⟨2 * k + 1, hk1lt⟩ : Index).val / 2 = k by change (2 * k + 1) / 2 = k; omega,
          show (⟨2 * k + 1, hk1lt⟩ : Index).val % 2 = 1 by change (2 * k + 1) % 2 = 1; omega] at ht
        simpa using ht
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
    cases r with
    | zero =>
      simp only [Nat.mul_zero] at hv159_dis ⊢
      have hc : rd (view s159) 0 256 = rd (view s66) 0 256 :=
        rd_congr _ _ (fun b hb1 hb2 => hv159_dis b (Or.inl (by omega)))
      rw [hc, hv66]; erw [selfRead]
      rw [show 9126805504 + 416 * 32 * (idx.val / 64) + 168 = 9126805504 + 416 * k + 168 by dsimp [k]; omega, hPair]
      convert hbr.symm using 2
    | succ r' =>
      have hv := hv159_vals r' (by omega)
      rw [Nat.zero_add] at hv
      rw [hv]
      have hs66_eq : rd (view s66) (9126805504 + 416 * 32 * (idx.val / 64) + 168 + 416 * (r' + 1)) 512 =
          rd (view s54) (9126805504 + 416 * k + 168) 512 := by
        have haddr : 9126805504 + 416 * 32 * (idx.val / 64) + 168 + 416 * (r' + 1) =
            9126805504 + 416 * k + 168 := by dsimp [k]; omega
        rw [haddr]
        refine rd_congr _ _ (fun b hb1 hb2 => ?_)
        have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
        rw [hv66, put]
        exact ite_eq_right (fun h => by rw [hdim] at h; omega)
      rw [hs66_eq, hPair]; convert hbr.symm using 2; dsimp [k]; omega
  -- 159..220: L1
  rw [show f + 398 = (f + 336) + (17 + 3 * 15) by omega]
  refine eval_sublevel (baseIdx := 159) (shift := 1) (maskBits := 5) (sibBase := 0) (dstBase := 1024) (steps := 15) (lev := 0)
    (nodeBase := 8388608 + 32 * (idx.val / 64))
    (by rw [hpc159]; try (congr 2; omega)) (by omega) (by omega) (fun j hj => openExpected_sub1 hj)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((hkeepAll159 .x5 (by simp)).trans inv.x5) hx13_159 hx11_159 hx19_159 hx15_159 hdone (by omega)
    (by omega) (by change _ < 16777216; omega) (by omega)
    (fun r hr => by simpa using hL1_vals r hr) ?_
  intro s221 hpc221 hx15_221 hkeep221 hv221_dis hs221_sib hs221_vals
  have hkeepAll221 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s221.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep221 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hkeepAll159 _ (by simp))
  have hx19_221 : s221.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hkeep221 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19_159
  have hx13_221 : s221.getReg .x13 = 0 :=
    (hkeep221 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13_159
  have hx11_221 : s221.getReg .x11 = 64 :=
    (hkeep221 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11_159
  -- 221..258: L2
  rw [show f + 336 = (f + 298) + (17 + 3 * 7) by omega]
  refine eval_sublevel (baseIdx := 221) (shift := 2) (maskBits := 4) (sibBase := 1024) (dstBase := 1536) (steps := 7) (lev := 1)
    (nodeBase := 4194304 + 16 * (idx.val / 64))
    (by rw [hpc221]; try (congr 2; omega)) (by omega) (by omega) (fun j hj => openExpected_sub2 hj)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((hkeepAll221 .x5 (by simp)).trans inv.x5) hx13_221 hx11_221 hx19_221 hx15_221 hdone (by omega)
    (by omega) (by change _ < 16777216; omega) (by omega)
    (fun r hr => by convert hs221_vals r hr using 2; omega) ?_
  intro s259 hpc259 hx15_259 hkeep259 hv259_dis hs259_sib hs259_vals
  have hkeepAll259 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s259.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep259 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hkeepAll221 _ (by simp))
  have hx19_259 : s259.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hkeep259 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19_221
  have hx13_259 : s259.getReg .x13 = 0 :=
    (hkeep259 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13_221
  have hx11_259 : s259.getReg .x11 = 64 :=
    (hkeep259 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11_221
  -- 259..284: L3
  rw [show f + 298 = (f + 272) + (17 + 3 * 3) by omega]
  refine eval_sublevel (baseIdx := 259) (shift := 3) (maskBits := 3) (sibBase := 1536) (dstBase := 1792) (steps := 3) (lev := 2)
    (nodeBase := 2097152 + 8 * (idx.val / 64))
    (by rw [hpc259]; try (congr 2; omega)) (by omega) (by omega) (fun j hj => openExpected_sub3 hj)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((hkeepAll259 .x5 (by simp)).trans inv.x5) hx13_259 hx11_259 hx19_259 hx15_259 hdone (by omega)
    (by omega) (by change _ < 16777216; omega) (by omega)
    (fun r hr => by convert hs259_vals r hr using 2; omega) ?_
  intro s285 hpc285 hx15_285 hkeep285 hv285_dis hs285_sib hs285_vals
  have hkeepAll285 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s285.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep285 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hkeepAll259 _ (by simp))
  have hx19_285 : s285.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hkeep285 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19_259
  have hx13_285 : s285.getReg .x13 = 0 :=
    (hkeep285 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13_259
  have hx11_285 : s285.getReg .x11 = 64 :=
    (hkeep285 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11_259
  -- 285..304: L4
  rw [show f + 272 = (f + 252) + (17 + 3 * 1) by omega]
  refine eval_sublevel (baseIdx := 285) (shift := 4) (maskBits := 2) (sibBase := 1792) (dstBase := 1920) (steps := 1) (lev := 3)
    (nodeBase := 1048576 + 4 * (idx.val / 64))
    (by rw [hpc285]; try (congr 2; omega)) (by omega) (by omega) (fun j hj => openExpected_sub4 hj)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((hkeepAll285 .x5 (by simp)).trans inv.x5) hx13_285 hx11_285 hx19_285 hx15_285 hdone (by omega)
    (by omega) (by change _ < 16777216; omega) (by omega)
    (fun r hr => by convert hs285_vals r hr using 2; omega) ?_
  intro s305 hpc305 hx15_305 hkeep305 hv305_dis hs305_sib hs305_vals
  have hkeepAll305 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s305.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep305 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hkeepAll285 _ (by simp))
  have hx19_305 : s305.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hkeep305 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19_285
  -- 305..319: L5 emit & x20
  have hpc305' : s305.pc = BitVec.ofNat 64 (4096 + 4 * 305) := by rw [hpc305]; try congr 2
  let slot5 := ((idx.val / 2 ^ 5) &&& 1) ^^^ 1
  have hsl5 : slot5 < 2 := and_xor1_lt_pow _ 1 (by decide)
  rw [show f + 252 = (f + 247) + 5 by omega]
  refine eval_SRLI hpc305' (by omega) rfl (by decide) ?_
  intro s306 hpc306 hx1_306 hreg306 hv306
  refine eval_ANDI hpc306 (by omega) rfl (by decide) ?_
  intro s307 hpc307 hx1_307 hreg307 hv307
  refine eval_XORI hpc307 (by omega) rfl (by decide) ?_
  intro s308 hpc308 hx1_308 hreg308 hv308
  refine eval_SLLI hpc308 (by omega) rfl (by decide) ?_
  intro s309 hpc309 hx1_309 hreg309 hv309
  refine eval_ADDI hpc309 (by omega) rfl (by decide) ?_
  intro s310 hpc310 hx27_310 hreg310 hv310
  have hx27_310' : s310.getReg .x27 = BitVec.ofNat 64 (1920 + 32 * slot5) := by
    have h_srl5 : (idx.val / 2 ^ 5 &&& 1) ≤ 1 := Nat.and_le_right
    rw [hx27_310, hx1_309, hx1_308, hx1_307, hx1_306, hx19_305,
      word_srli_k idx.val 5 (by omega) (by decide), word_andi1_lit _ (by omega),
      word_xori1_lit _ (by omega), word_slli_k _ 5 (by omega) (by decide),
      add_ofNat_lit _ 1920 (by decide), Nat.add_comm _ 1920]
    exact congrArg (BitVec.ofNat 64 ∘ (1920 + ·)) (Nat.mul_comm _ 32)
  have hkeep310 : ∀ r, r ≠ .x1 → r ≠ .x27 → s310.getReg r = s305.getReg r := fun r h1 h27 =>
    (hreg310 r h27).trans ((hreg309 r h1).trans ((hreg308 r h1).trans ((hreg307 r h1).trans (hreg306 r h1))))
  have hx15_310 : s310.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * 4) :=
    (hkeep310 .x15 (by decide) (by decide)).trans hx15_305
  have hv310' : view s310 = view s305 := by rw [hv310, hv309, hv308, hv307, hv306]
  rw [show f + 247 = (f + 239) + 8 by omega]
  refine eval_copy4 hpc310 (by omega) (fun j hj => by interval_cases j <;> rfl)
    (by decide) (by decide)
    (by rw [hx27_310', word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx27_310', word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx15_310, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx15_310, word_toNat_of_lt _ (by omega)]; omega)
    (Or.inr (by rw [hx27_310', hx15_310, word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega)]; omega))
    (by decide) (by decide) ?_
  intro s318 hpc318 hreg318 hv318_dis hv318_rd
  have hx27_nat : (s310.getReg .x27).toNat = 1920 + 32 * slot5 := by
    rw [hx27_310', word_toNat_of_lt _ (by omega)]
  have hx15_nat : (s310.getReg .x15).toNat = 34359738368 + 784 * done + 48 + 32 * 4 := by
    rw [hx15_310, word_toNat_of_lt _ (by omega)]
  rw [hx15_nat, Nat.add_zero] at hv318_dis hv318_rd
  rw [hx27_nat] at hv318_rd
  simp only [Nat.add_zero] at hv318_rd
  rw [hv310'] at hv318_dis hv318_rd
  have hpc318' : s318.pc = BitVec.ofNat 64 (4096 + 4 * 318) := by rw [hpc318]; try congr 2
  have hx15_318 : s318.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * 4) :=
    (hreg318 .x15 (by decide)).trans hx15_310
  rw [show f + 239 = (f + 237) + 2 by omega]
  refine eval_ADDI hpc318' (by omega) rfl (by decide) ?_
  intro s319 hpc319 hx15_319 hreg319 hv319
  have h29_319 : s319.getReg .x29 = BitVec.ofNat 64 16777216 :=
    (hreg319 .x29 (by decide)).trans ((hreg318 .x29 (by decide)).trans
      ((hkeep310 .x29 (by decide) (by decide)).trans ((hkeepAll305 .x29 (by simp)).trans inv.x29)))
  have h19_319 : s319.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hreg319 .x19 (by decide)).trans ((hreg318 .x19 (by decide)).trans
      ((hkeep310 .x19 (by decide) (by decide)).trans hx19_305))
  refine eval_ADD hpc319 (by omega) rfl (by decide) ?_
  intro s320 hpc320 hx20_320 hreg320 hv320
  have hx20_320' : s320.getReg .x20 = BitVec.ofNat 64 (16777216 + idx.val) := by
    rw [hx20_320, h29_319, h19_319, ← BitVec.ofNat_add]
  have hx15_320 : s320.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done + 48 + 32 * 5) := by
    rw [hreg320 .x15 (by decide), hx15_319, hx15_318, add_ofNat_lit _ 32 (by decide)]
  have hkeep320 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s320.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hreg320 _ (by decide)).trans ((hreg319 _ (by decide)).trans ((hreg318 _ (by decide)).trans
        ((hkeep310 _ (by decide) (by decide)).trans (hkeepAll305 _ (by simp)))))
  have hv320_eq : view s320 = view s318 := by rw [hv320, hv319]
  have htrap320 : TrapUntouched d s320 := by
    intro off len hlen
    have hsz : Artifact.submission.sizes.trapdoor = 4026531840 := rfl
    have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
    rw [← htrap54 off len hlen]
    refine rd_congr _ _ (fun k hk1 hk2 => ?_)
    rw [hv320_eq, hv318_dis k (by omega), hv305_dis k (by omega), hv285_dis k (by omega),
      hv259_dis k (by omega), hv221_dis k (by omega), hv159_dis k (by omega), hv66, put,
      ite_eq_right (fun h => by rw [hdim] at h; omega)]
  -- 320..553: eval_highSib_all 18 6
  rw [show f + 237 = (f + 3) + 13 * 18 by omega]
  refine eval_highSib_all 18 6 le_rfl (by omega) (by rw [hpc320]; try congr 2) hx20_320'
    ((hkeep320 .x9 (by simp)).trans inv.x9) hx15_320 hdone htrap320 ?_
  intro s554 hpc554 hx15_554 hkeep554 hv554_dis hs554_hi
  have hkeepAll554 : ∀ r, r = .x5 ∨ r = .x9 ∨ r = .x28 ∨ r = .x25 ∨ r = .x29 ∨ r = .x18 ∨ r = .x16 →
      s554.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hkeep554 _ (by decide) (by decide) (by decide)).trans (hkeep320 _ (by simp))
  -- 554: ADDI x18, x18, 8
  refine eval_ADDI hpc554 (by omega) rfl (by decide) ?_
  intro s555 hpc555 hx18_555 hreg555 hv555
  -- 555: ADDI x16, x16, -1
  refine eval_ADDI hpc555 (by omega) rfl (by decide) ?_
  intro s556 hpc556 hx16_556 hreg556 hv556
  -- 556: JAL x0 -> 7
  refine eval_JAL0 (target := 7) hpc556 (by omega) rfl (by decide) ?_
  intro s7next hpc7next hreg7next hv7next
  have hpcard := positions_card_le p
  have hrem_bnd : done + (rem + 1) ≤ 16777216 := by omega
  have hv554_to_54 : ∀ k, 8 * 2048 ≤ k → (k < 8 * (34359738368 + 784 * done + 48) ∨
      8 * (34359738368 + 784 * (done + 1)) ≤ k) → view s7next k = view s54 k := by
    intro k hk0 hk
    have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
    rw [hv7next, hv556, hv555, hv554_dis k (by omega), hv320_eq, hv318_dis k (by omega),
      hv305_dis k (by omega), hv285_dis k (by omega), hv259_dis k (by omega),
      hv221_dis k (by omega), hv159_dis k (by omega), hv66, put,
      ite_eq_right (fun h => by rw [hdim] at h; omega)]
  have hv7_to_s : ∀ k, 8 * 2048 ≤ k → (k < 8 * (34359738368 + 784 * done) ∨
      8 * (34359738368 + 784 * (done + 1)) ≤ k) → view s7next k = view s k := by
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
  have hrec7 : bytesSlice s7next (34359738368 + 784 * done) 784 =
      record (C19B.Op.sparse d) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) idx := by
    unfold record
    refine bytesSlice_record_eq s7next (34359738368 + 784 * done) _ _ ?_ ?_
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
          have hL : LENGTH = 16777216 := rfl
          have hnd : (((LENGTH + idx.val) / 2 ^ h) ^^^ 1) < LENGTH :=
            (bin_level_node_range idx.val hidx h (by omega) hh).2.1
          have hnode_eq : ∀ (shift maskBits nodeBase : Nat),
              shift = h → maskBits = 6 - h → nodeBase = 2 ^ (24 - h) + 2 ^ (6 - h) * (idx.val / 64) →
              nodeBase + (((idx.val / 2 ^ shift) &&& (2 ^ maskBits - 1)) ^^^ 1) =
                ((LENGTH + idx.val) / 2 ^ h) ^^^ 1 := by
            intro shift maskBits nodeBase hs hm hn
            subst hs; subst hm; subst hn
            rw [Nat.and_two_pow_sub_one_eq_mod]
            change 2 ^ (24 - shift) + 2 ^ (6 - shift) * (idx.val / 64) +
                ((idx.val / 2 ^ shift) % 2 ^ (6 - shift) ^^^ 1) =
              ((2 ^ 24 + idx.val) / 2 ^ shift) ^^^ 1
            have hdiv2 : (2 ^ 24 + idx.val) / 2 ^ shift =
                (2 ^ (24 - shift) + 2 ^ (6 - shift) * (idx.val / 64)) + (idx.val / 2 ^ shift) % 2 ^ (6 - shift) := by
              have hq : idx.val / 64 = (idx.val / 2 ^ shift) / 2 ^ (6 - shift) := by
                rw [Nat.div_div_eq_div_mul, ← pow_add, show shift + (6 - shift) = 6 by omega]
                rfl
              have h6 : idx.val / 2 ^ shift = 2 ^ (6 - shift) * (idx.val / 64) + (idx.val / 2 ^ shift) % 2 ^ (6 - shift) := by
                rw [hq]; exact (Nat.div_add_mod _ _).symm
              have h24 : 2 ^ 24 + idx.val = 2 ^ shift * 2 ^ (24 - shift) + idx.val := by
                rw [Nat.mul_comm, ← pow_add, show 24 - shift + shift = 24 by omega]
              rw [h24, Nat.mul_add_div (Nat.two_pow_pos shift)]
              conv_lhs => rw [h6]
              rw [Nat.add_assoc]
            rw [hdiv2]
            refine (even_add_xor1 _ _ ?_).symm
            have p1 : 1 ≤ 24 - shift := by omega
            have p2 : 1 ≤ 6 - shift := by omega
            obtain ⟨a, ha⟩ : ∃ a, 24 - shift = a + 1 := ⟨24 - shift - 1, by omega⟩
            obtain ⟨b, hb⟩ : ∃ b, 6 - shift = b + 1 := ⟨6 - shift - 1, by omega⟩
            rw [ha, hb, Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_comm (2 ^ b) 2,
              Nat.mul_assoc 2, ← Nat.mul_add, Nat.mul_mod_right]
          have hnodes_hi : nodes (C19B.Op.sparse d) o.compression (((LENGTH + idx.val) / 2 ^ h) ^^^ 1) =
              binHeap o.compression (leaves (C19B.Op.sparse d)) (((LENGTH + idx.val) / 2 ^ h) ^^^ 1) := by
            unfold nodes
            have h524 : ¬ (((LENGTH + idx.val) / 2 ^ h) ^^^ 1 < 524288) := by
              have := (bin_level_node_range idx.val hidx h (by omega) hh).2.2.2 h5
              omega
            rw [ite_eq_right h524]
          rw [hnodes_hi]
          have hh1 : 1 ≤ h := Nat.pos_of_ne_zero hz
          interval_cases h
          · -- h = 1
            have hc1 : bytesSlice s7next (34359738368 + 784 * done + 16 + 32 * 1) 32 =
                bytesSlice s221 (34359738368 + 784 * done + 16 + 32 * 1) 32 :=
              bytesSlice_congr_view (by omega) (fun k hk1 hk2 => by
                rw [hv7next, hv556, hv555, hv554_dis k (by omega), hv320_eq, hv318_dis k (by omega),
                  hv305_dis k (by omega), hv285_dis k (by omega), hv259_dis k (by omega)])
            rw [hc1, show 34359738368 + 784 * done + 16 + 32 * 1 = 34359738368 + 784 * done + 48 + 32 * 0 by omega,
              hs221_sib]; congr 2
            exact hnode_eq 1 5 _ rfl rfl (by norm_num)
          · -- h = 2
            have hc2 : bytesSlice s7next (34359738368 + 784 * done + 16 + 32 * 2) 32 =
                bytesSlice s259 (34359738368 + 784 * done + 16 + 32 * 2) 32 :=
              bytesSlice_congr_view (by omega) (fun k hk1 hk2 => by
                rw [hv7next, hv556, hv555, hv554_dis k (by omega), hv320_eq, hv318_dis k (by omega),
                  hv305_dis k (by omega), hv285_dis k (by omega)])
            rw [hc2, show 34359738368 + 784 * done + 16 + 32 * 2 = 34359738368 + 784 * done + 48 + 32 * 1 by omega,
              hs259_sib]; congr 2
            exact hnode_eq 2 4 _ rfl rfl (by norm_num)
          · -- h = 3
            have hc3 : bytesSlice s7next (34359738368 + 784 * done + 16 + 32 * 3) 32 =
                bytesSlice s285 (34359738368 + 784 * done + 16 + 32 * 3) 32 :=
              bytesSlice_congr_view (by omega) (fun k hk1 hk2 => by
                rw [hv7next, hv556, hv555, hv554_dis k (by omega), hv320_eq, hv318_dis k (by omega),
                  hv305_dis k (by omega)])
            rw [hc3, show 34359738368 + 784 * done + 16 + 32 * 3 = 34359738368 + 784 * done + 48 + 32 * 2 by omega,
              hs285_sib]; congr 2
            exact hnode_eq 3 3 _ rfl rfl (by norm_num)
          · -- h = 4
            have hc4 : bytesSlice s7next (34359738368 + 784 * done + 16 + 32 * 4) 32 =
                bytesSlice s305 (34359738368 + 784 * done + 16 + 32 * 4) 32 :=
              bytesSlice_congr_view (by omega) (fun k hk1 hk2 => by
                rw [hv7next, hv556, hv555, hv554_dis k (by omega), hv320_eq, hv318_dis k (by omega)])
            rw [hc4, show 34359738368 + 784 * done + 16 + 32 * 4 = 34359738368 + 784 * done + 48 + 32 * 3 by omega,
              hs305_sib]; congr 2
            exact hnode_eq 4 2 _ rfl rfl (by norm_num)
          · -- h = 5
            have hc5 : bytesSlice s7next (34359738368 + 784 * done + 16 + 32 * 5) 32 =
                bytesSlice s318 (34359738368 + 784 * done + 16 + 32 * 5) 32 :=
              bytesSlice_congr_view (by omega) (fun k hk1 hk2 => by
                rw [hv7next, hv556, hv555, hv554_dis k (by omega), hv320_eq])
            rw [hc5, show 34359738368 + 784 * done + 16 + 32 * 5 = 34359738368 + 784 * done + 176 by omega,
              bytesSlice_32_eq_digestBytes _ _ (by omega), hv318_rd]
            have h305v : rd (view s305) (1920 + 32 * slot5) 256 =
                binHeap o.compression (leaves (C19B.Op.sparse d)) (524288 + 2 * (idx.val / 64) + slot5) := by
              convert hs305_vals slot5 hsl5 using 2; omega
            rw [h305v]; congr 2
            exact hnode_eq 5 1 _ rfl rfl (by norm_num)
        · -- levels 6..23
          have hc : bytesSlice s7next (34359738368 + 784 * done + 16 + 32 * h) 32 =
              bytesSlice s554 (34359738368 + 784 * done + 16 + 32 * h) 32 :=
            bytesSlice_congr_view (by omega) (fun k hk1 hk2 => by rw [hv7next, hv556, hv555])
          rw [hc]
          have hsj := hs554_hi (h - 6) (by omega)
          rw [show 6 + (h - 6) = h by omega] at hsj
          exact hsj
  have hprefNext : bytesSlice s7next 34359738368 (784 * (done + 1)) =
      ((p.attach.sort (fun i j => i.val ≤ j.val)).take (done + 1)).flatMap fun i =>
        record (C19B.Op.sparse d) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) i.val := by
    have hdoneLt : done < (p.attach.sort (fun i j => i.val ≤ j.val)).length := by
      have : done < p.card := by omega
      simpa using this
    rw [show 784 * (done + 1) = 784 * done + 784 by omega, bytesSlice_append,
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

private theorem open_loop_eval {o : Oracle} {d : BitVec (8 * Artifact.submission.sizes.trapdoor)}
    {p : Positions} {init : MachineState}
    (rem done fuel : Nat) {s : MachineState}
    (hpc7 : s.pc = BitVec.ofNat 64 (4096 + 4 * 7))
    (inv : SemInv o d p init s done rem) :
    EvalSt o (fuel + 550 * rem + 5) s (fun st =>
      st.getReg .x11 = BitVec.ofNat 64 (784 * (done + rem)) ∧
      bytesSlice st 34359738368 (784 * (done + rem)) =
        ((p.attach.sort (fun i j => i.val ≤ j.val)).take (done + rem)).flatMap fun i =>
          record (C19B.Op.sparse d) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) i.val) := by
  induction rem generalizing done fuel s with
  | zero =>
    have hfuel : fuel + 550 * 0 + 5 = (fuel + 1) + 4 := by omega
    rw [hfuel]
    refine eval_BEQ_true (target := 557) hpc7 (by omega) rfl (by rw [inv.x16, getReg_x0]; rfl) (by decide) ?_
    intro s557 hpc557 hreg557 hv557
    refine eval_SUB hpc557 (by omega) rfl (by decide) ?_
    intro s558 hpc558 hx11_558 hreg558 hv558
    have hx11_558' : s558.getReg .x11 = BitVec.ofNat 64 (784 * (done + 0)) := by
      have hx15 : s557.getReg .x15 = BitVec.ofNat 64 (34359738368 + 784 * done) :=
        (hreg557 .x15).trans inv.x15
      have hx25 : s557.getReg .x25 = BitVec.ofNat 64 34359738368 :=
        (hreg557 .x25).trans inv.x25
      rw [hx11_558, hx15, hx25]
      apply BitVec.eq_of_toNat_eq
      have hdone : done ≤ 16777216 := by have hp := positions_card_le p; have := inv.bound; omega
      have ha : (BitVec.ofNat 64 (34359738368 + 784 * done)).toNat = 34359738368 + 784 * done :=
        word_toNat_of_lt _ (by omega)
      have hb : (BitVec.ofNat 64 34359738368).toNat = 34359738368 := by decide
      rw [BitVec.toNat_sub, word_toNat_of_lt (784 * (done + 0)) (by omega), two_pow_64, ha, hb]
      omega
    refine eval_ADDI hpc558 (by omega) rfl (by decide) ?_
    intro s559 hpc559 hx5_559 hreg559 hv559
    refine eval_ADDI hpc559 (by omega) rfl (by decide) ?_
    intro s560 hpc560 hx10_560 hreg560 hv560
    have hx5_560 : s560.getReg .x5 = 1 := by
      rw [hreg560 .x5 (by decide), hx5_559, getReg_x0]; decide
    refine eval_halt hpc560 (by omega) rfl hx5_560 ?_
    refine ⟨(hreg560 .x11 (by decide)).trans ((hreg559 .x11 (by decide)).trans hx11_558'), ?_⟩
    rw [Nat.add_zero]
    have hvc : bytesSlice s560 34359738368 (784 * done) = bytesSlice s 34359738368 (784 * done) :=
      bytesSlice_congr_view (by have hp := positions_card_le p; have := inv.bound; omega)
        (fun k _ _ => by rw [hv560, hv559, hv558, hv557])
    rw [hvc]; exact inv.pref
  | succ k ih =>
    have hne : s.getReg .x16 ≠ s.getReg .x0 := by
      rw [inv.x16, getReg_x0]
      intro h
      have ht := congrArg BitVec.toNat h
      rw [word_toNat_of_lt (k + 1) (by have hp := positions_card_le p; have := inv.bound; omega),
        show (0 : Word).toNat = 0 from rfl] at ht
      omega
    rw [show fuel + 550 * (k + 1) + 5 = ((fuel + 550 * k + 5) + 549) + 1 by omega]
    refine eval_BEQ_false hpc7 (by omega) rfl hne ?_
    intro s8 hpc8 hreg8 hv8
    have inv8 : SemInv o d p init s8 done (k + 1) := {
      x5 := (hreg8 .x5).trans inv.x5
      x9 := (hreg8 .x9).trans inv.x9
      x28 := (hreg8 .x28).trans inv.x28
      x25 := (hreg8 .x25).trans inv.x25
      x29 := (hreg8 .x29).trans inv.x29
      x18 := (hreg8 .x18).trans inv.x18
      x15 := (hreg8 .x15).trans inv.x15
      x16 := (hreg8 .x16).trans inv.x16
      bound := inv.bound
      trap := fun off len hl => by rw [hv8]; exact inv.trap off len hl
      idxU := fun b hb1 hb2 => by rw [hv8, inv.idxU b hb1 hb2]
      idxOk := inv.idxOk
      idxVal := inv.idxVal
      pref := by
        have hvc : bytesSlice s8 34359738368 (784 * done) = bytesSlice s 34359738368 (784 * done) :=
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
    (next : ∀ s : MachineState, s.pc = BitVec.ofNat 64 (4096 + 4 * 7) →
      SemInv o d p (Artifact.submission.initialState .opening (d, p)) s 0 p.card →
      EvalSt o fuel s P) :
    EvalSt o (fuel + 7) (Artifact.submission.initialState .opening (d, p)) P := by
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
  -- 6: ADDI x5, x0, 0
  refine eval_ADDI hpc6 (by omega) rfl (by decide) ?_
  intro s7 hpc7 hx5_7 hreg7 hv7
  have hkeep7 : ∀ r, r ≠ .x9 → r ≠ .x28 → r ≠ .x18 → r ≠ .x25 → r ≠ .x29 → r ≠ .x5 →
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
  have inv7 : SemInv o d p init s7 0 p.card := {
    x5 := by rw [hx5_7, getReg_x0]; decide
    x9 := (hreg7 .x9 (by decide)).trans ((hreg6 .x9 (by decide)).trans ((hreg5 .x9 (by decide)).trans
      ((hreg4 .x9 (by decide)).trans ((hreg3 .x9 (by decide)).trans hx9_2))))
    x28 := (hreg7 .x28 (by decide)).trans ((hreg6 .x28 (by decide)).trans ((hreg5 .x28 (by decide)).trans
      ((hreg4 .x28 (by decide)).trans hx28_3')))
    x25 := by
      rw [hreg7 .x25 (by decide), hreg6 .x25 (by decide), hx25_5,
        hreg4 .x15 (by decide), hreg3 .x15 (by decide), hreg2 .x15 (by decide), hreg1 .x15 (by decide), hx15]
      decide
    x29 := (hreg7 .x29 (by decide)).trans hx29_6
    x18 := by
      rw [hreg7 .x18 (by decide), hreg6 .x18 (by decide), hreg5 .x18 (by decide), hx18_4,
        hreg3 .x13 (by decide), hreg2 .x13 (by decide), hreg1 .x13 (by decide), hx13]
      decide
    x15 := by
      rw [hkeep7 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx15]
    x16 := (hkeep7 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16
    bound := by omega
    trap := fun off len hl => by rw [hv7, hv6, hv5, hv4, hv3, hv2, hv1]; exact htrap0 off len hl
    idxU := fun k hk1 hk2 => by rw [hv7, hv6, hv5, hv4, hv3, hv2, hv1]
    idxOk := hidxOk
    idxVal := hidxVal
    pref := by simp [bytesSlice]
  }
  exact next s7 hpc7 inv7

theorem open_meaning : C19B.Op.OpenMeaning := by
  intro o _ _ ⟨_, d⟩ _ p
  have hpcard : p.card ≤ 16777216 := positions_card_le p
  let fuelRem := Artifact.submission.steps .opening - (12 + 550 * p.card)
  have hfuel : fuelRem + 550 * p.card + 5 + 7 = Artifact.submission.steps .opening := by
    change (1099511627776 - (12 + 550 * p.card)) + 550 * p.card + 5 + 7 = 1099511627776
    omega
  have main : EvalSt o (fuelRem + 550 * p.card + 5 + 7)
      (Artifact.submission.initialState .opening (d, p)) (fun st =>
        st.getReg .x11 = BitVec.ofNat 64 (784 * p.card) ∧
        bytesSlice st 34359738368 (784 * p.card) =
          reconstruct (C19B.Op.sparse d) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) p) := by
    refine prologue_eval o d p (fun s hpc7 inv => ?_)
    have hl := open_loop_eval p.card 0 fuelRem hpc7 inv
    rw [Nat.zero_add, List.take_of_length_le (by simp)] at hl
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
      (Artifact.submission.initialState .opening (d, p))).state.getReg .x11).toNat = 784 * p.card := by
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