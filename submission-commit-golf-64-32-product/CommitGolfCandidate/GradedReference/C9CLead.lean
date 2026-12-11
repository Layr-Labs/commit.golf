import CommitGolfCandidate.GradedReference.R1bNarrowLane
import CommitGolfCandidate.GradedReference.TwoPermutationHybridLower
import CommitGolfCandidate.GradedReference.TwoPermutationPackedParentImage
import CommitGolfCandidate.GradedReference.C3PCommitBlock
import CommitGolfCandidate.GradedReference.TwoPermutationCommitSetup

/-! # C9: leader commit-run lemmas that do not involve the changed words

Verbatim copies (statements and proofs unchanged; only the namespace gains a `C9Lead` suffix, two
`private` markers are dropped, and the removed declarations are listed below) of parts of the pinned
leader's

* `R1bParentExecution.lean`: `wideFetch`, `wideWords`, `laneRun`, `laneEnd` (not `node_execution`);
  `laneRun`'s premise `Ready s (n+1)` is replaced by the two fields its proof uses (`ParentRegs` and the
  program counter), since our lanes run with other values of `s2`;
* `R1bParentEntry.lean`: `setupOps`, `setup`, `setupRun`, `setupReady` (all);
* `TwoPermutationHybridPhase.lean`: `hybridStart`, `hybrid_start_run`, `hybrid_start_regs`,
  `hybrid_start_regsP`, `hybrid_threshold`, `hybrid_skip_run`, `fixedLowerCode` (not the upper phase);
* `C3PCommitRun.lean`: setup, first jump, leaf-block loop, exit (not `commitTraceP` and
  `paired_commit_execution`).

These leader modules cannot be imported against our artifact: they import `R1bParentControl`, whose
`dispatch` decides the three leader words our commit image changes (words 40988, 53277, 53279). None of
the copied declarations reads those words; each compiles here unchanged against the frozen artifact. The
upper parent phase, which does read them, is replaced by `C9CUpper`. Copyright of the copied text stays
with its upstream authors. The upstream linter warnings of the copied text are silenced below; no
proof is affected. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace GradedTwoPermutation.RV64.R1bParents.C9Lead
open CommitGolf CommitGolf.Riscv GradedParent RiscvZkvm.Rv64 OracleComp
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] execute writeBits

private theorem wideFetch (slot : Nat) (hs : slot<10240) (k : Fin 4) (s : MachineState)
    (pc : s.pc=ip (26+4*slot+k.val)) :
    fetch packedWideCommitImage s=some (.base wideOps[k.val]) := by
  have dec:=decodedWideBlock (slot/64) (by omega) ⟨slot%64,by omega⟩ k
  change Manifest.decodeBase (packed_wideCodeWord (26+4*(64*(slot/64)+slot%64)+k.val))=some wideOps[k.val] at dec
  rw [show 64*(slot/64)+slot%64=slot by omega] at dec
  exact packed_wide_fetch_decoded s (26+4*slot+k.val) (by omega) pc _ dec

private theorem wideWords (slot : Nat) (hs : slot<10240) :
    PackedParentWordsAt packedWideCommitImage (ip (26+4*slot)) := by
  have offset (k : Fin 4) : ip (26+4*slot+k.val)=ip (26+4*slot)+BitVec.ofNat 64 (4*k.val) := by
    unfold ip;rw [←BitVec.ofNat_add];congr 1;omega
  refine ⟨fun s pc=>?_,fun s pc=>?_,fun s pc=>?_,fun s pc=>?_⟩
  · exact wideFetch slot hs 0 s pc
  · exact wideFetch slot hs 1 s (pc.trans (offset 1).symm)
  · exact wideFetch slot hs 2 s (pc.trans (offset 2).symm)
  · exact wideFetch slot hs 3 s (pc.trans (offset 3).symm)

theorem laneRun (s : MachineState) (n fuel : Nat) (bound : n<8388607) (regs : ParentRegs s (n+1))
    (hpc : s.pc=nodeIP (n+1)) :
    execute packedWideCommitImage (width (n+1)+fuel) s true =
      (do let v ← (liftM (World.query (.inr (.inl (parentInput s (n+1))))) : OracleComp World (BitVec 256))
          let out ← execute packedWideCommitImage fuel (laneState s (n+1) v) true
          return out.charge (width (n+1)+7) 1) := by
  have here : s.pc=ip (site (n+1)) := hpc
  have advance (w : Nat) : s.pc+BitVec.ofNat 64 (4*w)=ip (site (n+1)+w) := by
    rw [here];unfold ip;rw [←BitVec.ofNat_add];congr 1;omega
  by_cases low : n+1<524288
  · let slot := (2048-(n+1)%2048)%2048
    have hs : slot<2048 := Nat.mod_lt _ (by decide)
    have sitePC : s.pc=ip (40989+6*slot) := by simpa [site,low,slot] using here
    have call:=parent_call_at packedWideCommitImage s (n+1) (5+fuel) (by omega) regs (fetchLane _ 0 hs (by decide) s sitePC)
    rw [width,if_pos low,show 6+fuel=(5+fuel)+1 by omega,call]
    apply bind_congr_of_forall_mem_support
    intro v _
    rw [narrowSuffix v (by omega) hs regs sitePC fuel]
    simp [laneState,low,Execution.charge,bind_assoc,←Nat.add_assoc]
  · let slot := 10239-(n+1+8192)%10240
    have hs : slot<10240 := by unfold slot;omega
    have sitePC : s.pc=ip (26+4*slot) := by simpa [site,low,slot] using here
    rw [width,if_neg low,packed_parent_step _ _ _ _ _ sitePC (by omega) regs (wideWords slot hs)]
    apply bind_congr_of_forall_mem_support
    intro v _
    simp only [laneState,if_neg low]

theorem laneEnd (s : MachineState) (n : Nat) (v : BitVec 256) (pc : s.pc=ip (site n)) :
    (laneState s n v).pc=ip (site n+width n) := by
  have move (w : Nat) : s.pc+BitVec.ofNat 64 (4*w)=ip (site n+w) := by
    rw [pc];unfold ip;rw [←BitVec.ofNat_add];congr 1;omega
  unfold laneState width
  split
  · rw [suffixPC,show (parentWritten s n v).pc=s.pc+4 from written_pc s _ v,BitVec.add_assoc]
    exact move 6
  · rw [packed_parent_pc];exact move 4

end GradedTwoPermutation.RV64.R1bParents.C9Lead

namespace GradedTwoPermutation.RV64.R1bParents.C9Lead
open CommitGolf CommitGolf.Riscv GradedParent RiscvZkvm.Rv64 OracleComp

set_option maxRecDepth 8192

def setupOps : List Instr := [.LUI .x18 4096,.ADDI .x18 .x18 4064,.ADD .x18 .x9 .x18,.LUI .x6 4,.ADDI .x6 .x6 4095]
def setup (s : MachineState) (k : Nat) := (setupOps.take k).foldl execInstrBr s

theorem setupRun (s : MachineState) (pc : s.pc=4180) (fuel : Nat) :
    execute packedWideCommitImage (5+fuel) s true =
      (do let out ← execute packedWideCommitImage fuel (setup s 5) true;return out.charge 5 0) := by
  apply execute_unit_steps (states:=setup s)
  intro j hj
  have dec : ∀ k : Fin 5, Manifest.decodeBase (packed_wideCodeWord (21+k.val))=some (setupOps[k.val]?.getD .EBREAK) := by decide
  have here : (setup s j).pc=BitVec.ofNat 64 (4096+4*(21+j)) := by
    interval_cases j <;> simp [setup,setupOps,List.foldl,execInstrBr,MachineState.setPC,pc]
  refine ⟨.base (setupOps[j]?.getD .EBREAK),packed_wide_fetch_decoded (setup s j) (21+j) (by omega) here _ (dec ⟨j,hj⟩),?_,?_⟩
  · interval_cases j <;> rfl
  · interval_cases j <;> rfl

theorem setupReady (s : MachineState) (pc : s.pc=4180) (regs : ParentRegs s 8388607) :
    Ready (setup s 5) 8388607 := by
  refine ⟨⟨regs.source,regs.target,regs.selector,regs.size,regs.primitive,regs.heap⟩,?_,?_,?_⟩
  · change s.pc+4+4+4+4+4=_
    rw [pc] <;> rfl
  · change s.getReg .x9+(16777216#64+signExtend12 4064)=_
    rw [regs.heap] <;> decide
  · change 16384#64+signExtend12 4095=16383#64
    decide

end GradedTwoPermutation.RV64.R1bParents.C9Lead

namespace GradedTwoPermutation.RV64.C9Lead
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
attribute [local irreducible] execute packedWideCommitImage

def hybridStart (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr s (.LUI .x18 65536)) (.ADD .x18 .x18 .x8)

theorem hybrid_start_run (s : MachineState) (pc : s.pc=217572) (fuel : Nat) :
    execute packedWideCommitImage (2+fuel) s true =
      (do let out ← execute packedWideCommitImage fuel (hybridStart s) true
          return out.charge 2 0) := by
  let mid := execInstrBr s (.LUI .x18 65536)
  have here : mid.pc=217576 := by change s.pc+4=_;rw [pc];rfl
  rw [show 2+fuel=(fuel+1)+1 by omega,
    GradedParent.execute_ordinary_step _ _ _ _ _ _ (hybrid_threshold_lui s pc)
      (show ordinaryStep s _=some mid from rfl),
    GradedParent.execute_ordinary_step _ _ _ _ _ _ (hybrid_threshold_add mid here)
      (show ordinaryStep mid _=some (hybridStart s) from rfl)]
  simp [instructionCycles,Execution.charge,←Nat.add_assoc]

theorem hybrid_start_regs (s : MachineState) (n : Nat) (regs : ParentRegs s n) :
    ParentRegs (hybridStart s) n :=
  ⟨regs.source,regs.target,regs.selector,regs.size,regs.primitive,regs.heap⟩

theorem hybrid_start_regsP (s : MachineState) (n : Nat) (regs : ParentRegsP s n) :
    ParentRegsP (hybridStart s) n :=
  ⟨regs.source,regs.target,regs.selector,regs.size,regs.primitive,regs.heap⟩

theorem hybrid_threshold (s : MachineState) (out : s.getReg .x8=4294971392) :
    (hybridStart s).getReg .x18=wordAddress (treeWord hybridCut) := by
  change 268435456+s.getReg .x8=_;rw [out];rfl

theorem hybrid_skip_run (s : MachineState) (pc : s.pc=610804) (fuel : Nat) :
    execute packedWideCommitImage (1+fuel) s true =
      (do let out ← execute packedWideCommitImage fuel (s.setPC 4180) true
          return out.charge 1 0) := by
  have jump : ordinaryStep s (.base (.JAL .x0 1490528)) = some (s.setPC 4180) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,MachineState.setPC,pc]
    rfl
  rw [Nat.add_comm 1 fuel,GradedParent.execute_ordinary_step _ _ _ _ _ _ (hybrid_skip s pc) jump]
  rfl

theorem fixedLowerCode : HybridLowerCodeP packedWideCommitImage :=
  ⟨hybrid_full_words,hybrid_lower_branch,hybrid_lower_back⟩

end GradedTwoPermutation.RV64.C9Lead

namespace GradedTwoPermutation.RV64.C3P.C9Lead
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedTwoPermutation.Sampling
open GradedTwoPermutation.RV64.C3Leaves (address_up address_down addi_mem addi_pc word_access)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option pp.maxSteps 4000
attribute [local irreducible] execute packedWideCommitImage blockTrace

/-! ### Setup and the first jump -/

def firstState (s : MachineState) : MachineState := (runOpsC s setupOps).setPC (cpc blockStart)

theorem setup_run (s : MachineState) (entry : CommitEntry s) (fuel : Nat) :
    execute packedWideCommitImage (12 + fuel) s true =
      (do let r ← execute packedWideCommitImage fuel (firstState s) true; return r.charge 12 0) := by
  have spc : s.pc = cpc 0 := entry.pc
  have runS : ∀ X, execute packedWideCommitImage (11 + X) s true =
      (do let r ← execute packedWideCommitImage X (runOpsC s setupOps) true; return r.charge 11 0) := fun X =>
    alu_run_c s 0 setupOps X spc
      (fun j h u hu => by rw [← op_at_eq setupOps j h]; exact fetch_setup j h u (by simpa using hu))
      (by intro j h t; have hj : j < 10 := (by change j + 1 < 11 at h; omega); interval_cases j <;> rfl)
      (by intro j h t; change j < 11 at h; interval_cases j <;> rfl)
      (by intro j h; change j < 11 at h; interval_cases j <;> rfl)
  have jumpPC : (runOpsC s setupOps).pc = cpc 11 := by
    rw [show (runOpsC s setupOps).pc = s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 from rfl, spc]; decide
  have jump : ordinaryStep (runOpsC s setupOps) (.base (.JAL .x0 608216)) = some (firstState s) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, jumpPC, firstState]
    simp only [↓reduceIte, Option.some.injEq]
    have : cpc 11 + signExtend21 608216 = cpc blockStart := by decide
    rw [this]
    rfl
  rw [show 12 + fuel = 11 + (1 + fuel) by omega, runS,
    ordinary_c _ (firstState s) _ _ (fetch_first_jump _ jumpPC) jump rfl]
  simp only [bind_assoc, pure_bind, charge_charge, Nat.reduceAdd]

theorem first_regs (s : MachineState) (entry : CommitEntry s) (x5 : s.getReg .x5 = 0) :
    BlockRegsP (firstState s) 0 ∧ (firstState s).getReg .x21 = wordAddress (D0 2048 - 25) ∧
    (firstState s).getReg .x8 = 4294971392 ∧ (firstState s).getReg .x9 = 4294971424 ∧
    (firstState s).getReg .x19 = 536870912 := by
  have regs (g : Reg) : (firstState s).getReg g = (runOpsC s setupOps).getReg g := by
    simp only [firstState, MachineState.getReg_setPC]
  refine ⟨⟨rfl, ?_, ?_, by decide, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> rw [regs] <;>
    simp only [runOpsC, setupOps, List.foldl, execInstrBr, Opening.getReg_setReg, MachineState.getReg_setPC,
      reduceCtorEq, false_and, true_and, ne_eq, not_false_eq_true, not_true_eq_false, and_false, ↓reduceIte,
      and_self, reg_zero_c]
  · rw [entry.message]; decide
  · rw [entry.commitment]; decide
  · exact x5
  · decide
  · decide
  · rw [entry.commitment]; decide
  · rw [entry.commitment]; decide
  · rw [entry.heap]; decide
  · decide

/-! ### The latch and the block loop -/

def latchPC (g : Nat) : Word := if g + 1 = 2048 then cpc 258571 else cpc blockStart
def latchCost (g : Nat) : Nat := if g + 1 = 2048 then 1 else 2

theorem latch_run (t : MachineState) (g : Nat) (hg : g < 2048) (pc : t.pc = cpc 258569)
    (x20 : t.getReg .x20 = wordAddress (D0 (g + 1) - 25)) (x21 : t.getReg .x21 = wordAddress (D0 2048 - 25))
    (fuel : Nat) :
    execute packedWideCommitImage (latchCost g + fuel) t true =
      (do let r ← execute packedWideCommitImage fuel (t.setPC (latchPC g)) true; return r.charge (latchCost g) 0) := by
  have db := d0_bounds g hg
  have equal : t.getReg .x20 = t.getReg .x21 ↔ g + 1 = 2048 := by
    rw [x20, x21]
    constructor
    · intro same
      have index := wordAddress_injective_of_bound (by unfold D0 replyW at *; omega)
        (by unfold D0 replyW; omega) same
      unfold D0 at index; omega
    · intro h; rw [h]
  by_cases last : g + 1 = 2048
  · have step : ordinaryStep t (.base (.BEQ .x20 .x21 8)) = some (t.setPC (cpc 258571)) := by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, pc, equal.mpr last]
      exact congrArg t.setPC (by decide)
    rw [latchCost, if_pos last, latchPC, if_pos last, Nat.add_comm 1 fuel,
      GradedParent.execute_ordinary_step _ _ _ _ _ _ (fetch_latch t pc) step]
    rfl
  · let mid := t.setPC (cpc 258570)
    have diff : t.getReg .x20 ≠ t.getReg .x21 := fun h => last (equal.mp h)
    have step : ordinaryStep t (.base (.BEQ .x20 .x21 8)) = some mid := by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, pc, diff, mid]
      exact congrArg t.setPC (by decide)
    have jump : ordinaryStep mid (.base (.JAL .x0 1671132)) = some (t.setPC (cpc blockStart)) := by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, mid, MachineState.setReg, MachineState.setPC]
      decide
    rw [latchCost, if_neg last, latchPC, if_neg last, show 2 + fuel = 1 + (1 + fuel) by omega,
      ordinary_c t mid _ _ (fetch_latch t pc) step rfl,
      ordinary_c mid _ _ _ (fetch_loop_jump mid rfl) jump rfl]
    simp only [bind_assoc, pure_bind, charge_charge, Nat.reduceAdd]

def leafPhaseP : Nat → Nat → MachineState → OracleComp World MachineState
  | 0, _, s => pure s
  | n + 1, g, s => do let t ← blockTrace g s; leafPhaseP n (g + 1) (t.setPC (latchPC g))

def blocksSteps (n : Nat) : Nat := 106504 * n + (2 * n - 1)
def blocksCycles (n : Nat) : Nat := 532488 * n + (2 * n - 1)

structure LoopRegs (s : MachineState) (g : Nat) (x8 x9 x19 : Word) : Prop where
  regs : BlockRegsP s g
  stop : s.getReg .x21 = wordAddress (D0 2048 - 25)
  out : s.getReg .x8 = x8
  heap : s.getReg .x9 = x9
  stride : s.getReg .x19 = x19

theorem blocks_run (x8 x9 x19 : Word) : ∀ n g (s : MachineState), g + n = 2048 → LoopRegs s g x8 x9 x19 → ∀ fuel,
    execute packedWideCommitImage (blocksSteps n + fuel) s true =
      (do let t ← leafPhaseP n g s
          let res ← execute packedWideCommitImage fuel t true
          return res.charge (blocksCycles n) (32768 * n)) := by
  intro n
  induction n with
  | zero =>
    intro g s _ _ fuel
    have h : ∀ res : Execution, res.charge 0 0 = res := fun res => by simp [Execution.charge]
    simp only [leafPhaseP, blocksSteps, blocksCycles, Nat.mul_zero, Nat.zero_add, Nat.zero_sub, pure_bind, h, bind_pure]
  | succ n ih =>
    intro g s total inv fuel
    have hg : g < 2048 := by omega
    rw [show blocksSteps (n + 1) + fuel = 106504 + (latchCost g + (blocksSteps n + fuel)) by
        unfold blocksSteps latchCost; split <;> omega,
      block_run s g inv.regs]
    simp only [leafPhaseP, bind_assoc]
    apply bind_congr_of_forall_mem_support
    intro t reached
    obtain ⟨tpc, t10, t20, t5, tk⟩ := block_post s g inv.regs t reached
    have t21 : t.getReg .x21 = wordAddress (D0 2048 - 25) :=
      (tk .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.stop
    rw [latch_run t g hg tpc t20 t21]
    simp only [bind_assoc, pure_bind]
    by_cases last : n = 0
    · subst last
      have hl : latchCost g = 1 := by unfold latchCost; rw [if_pos (by omega)]
      rw [hl]
      simp only [leafPhaseP, blocksCycles, pure_bind, charge_charge, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
        Nat.zero_add, Nat.mul_one, show blocksSteps 0 = 0 from rfl]
    · have next : LoopRegs (t.setPC (latchPC g)) (g + 1) x8 x9 x19 := by
        have np : latchPC g = cpc blockStart := by unfold latchPC; rw [if_neg (by omega)]
        refine ⟨⟨by rw [np]; rfl, by simpa using t10, by simpa using t20, by omega, by simpa using t5,
          by simpa using (tk .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.regs.rewind1,
          by simpa using (tk .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.regs.rewind2⟩, by simpa using t21, ?_, ?_, ?_⟩
        · simp only [MachineState.getReg_setPC]
          exact (tk .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.out
        · simp only [MachineState.getReg_setPC]
          exact (tk .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.heap
        · simp only [MachineState.getReg_setPC]
          exact (tk .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            inv.stride
      rw [ih (g + 1) _ (by omega) next]
      simp only [bind_assoc, pure_bind, charge_charge]
      have hl : latchCost g = 2 := by unfold latchCost; rw [if_neg (by omega)]
      rw [hl, show 532488 + 2 + blocksCycles n = blocksCycles (n + 1) by unfold blocksCycles; omega,
        show 32768 + 0 + 32768 * n = 32768 * (n + 1) by ring]

theorem blocks_post (x8 x9 x19 : Word) : ∀ n g (s : MachineState), g + n = 2048 → 0 < n → LoopRegs s g x8 x9 x19 →
    ∀ t ∈ support (leafPhaseP n g s), t.pc = cpc 258571 ∧ t.getReg .x5 = 0 ∧
      t.getReg .x21 = wordAddress (D0 2048 - 25) ∧ t.getReg .x8 = x8 ∧ t.getReg .x9 = x9 ∧ t.getReg .x19 = x19 := by
  intro n
  induction n with
  | zero => intro g s _ h; omega
  | succ n ih =>
    intro g s total _ inv t reached
    have hg : g < 2048 := by omega
    simp only [leafPhaseP, mem_support_bind_iff] at reached
    obtain ⟨u, hu, rest⟩ := reached
    obtain ⟨upc, u10, u20, u5, uk⟩ := block_post s g inv.regs u hu
    have k (reg : Reg) (a : reg ≠ .x5) (b : reg ≠ .x10) (c : reg ≠ .x11) (d : reg ≠ .x12) (e : reg ≠ .x13)
        (f : reg ≠ .x18) (h : reg ≠ .x20) : (u.setPC (latchPC g)).getReg reg = s.getReg reg := by
      simp only [MachineState.getReg_setPC]; exact uk reg a b c d e f h
    by_cases last : n = 0
    · subst last
      simp only [leafPhaseP, support_pure, Set.mem_singleton_iff] at rest
      subst rest
      have np : latchPC g = cpc 258571 := by unfold latchPC; rw [if_pos (by omega)]
      refine ⟨by rw [np]; rfl, by simpa using u5, ?_, ?_, ?_, ?_⟩
      · exact (k .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.stop
      · exact (k .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.out
      · exact (k .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.heap
      · exact (k .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          inv.stride
    · have np : latchPC g = cpc blockStart := by unfold latchPC; rw [if_neg (by omega)]
      have next : LoopRegs (u.setPC (latchPC g)) (g + 1) x8 x9 x19 :=
        ⟨⟨by rw [np]; rfl, by simpa using u10, by simpa using u20, by omega, by simpa using u5,
          (k .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.regs.rewind1,
          (k .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.regs.rewind2⟩,
          (k .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.stop,
          (k .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.out,
          (k .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.heap,
          (k .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.stride⟩
      exact ih (g + 1) _ (by omega) (by omega) next t rest

/-! ### Exit, parents, root -/

def exitState (t : MachineState) : MachineState := (runOpsC t exitOps).setPC 217572

theorem exit_run (t : MachineState) (pc : t.pc = cpc 258571) (fuel : Nat) :
    execute packedWideCommitImage (5 + fuel) t true =
      (do let r ← execute packedWideCommitImage fuel (exitState t) true; return r.charge 5 0) := by
  have runX : ∀ X, execute packedWideCommitImage (4 + X) t true =
      (do let r ← execute packedWideCommitImage X (runOpsC t exitOps) true; return r.charge 4 0) := fun X =>
    alu_run_c t 258571 exitOps X pc
      (fun j h u hu => by rw [← op_at_eq exitOps j h]; exact fetch_exit j h u hu)
      (by intro j h t; have hj : j < 3 := (by change j + 1 < 4 at h; omega); interval_cases j <;> rfl)
      (by intro j h t; change j < 4 at h; interval_cases j <;> rfl)
      (by intro j h; change j < 4 at h; interval_cases j <;> rfl)
  have xpc : (runOpsC t exitOps).pc = cpc 258575 := by
    rw [show (runOpsC t exitOps).pc = t.pc + 4 + 4 + 4 + 4 from rfl, pc]; decide
  have jump : ordinaryStep (runOpsC t exitOps) (.base (.JAL .x0 1276328)) = some (exitState t) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, xpc, exitState]
    simp only [↓reduceIte, Option.some.injEq]
    have : cpc 258575 + signExtend21 1276328 = 217572 := by decide
    rw [this]
    rfl
  rw [show 5 + fuel = 4 + (1 + fuel) by omega, runX,
    ordinary_c _ (exitState t) _ _ (fetch_exit_jump _ xpc) jump rfl]
  simp only [bind_assoc, pure_bind, charge_charge, Nat.reduceAdd]

theorem exit_regs (t : MachineState) (x5 : t.getReg .x5 = 0) (x21 : t.getReg .x21 = wordAddress (D0 2048 - 25))
    (x8 : t.getReg .x8 = 4294971392) (x9 : t.getReg .x9 = 4294971424) (x19 : t.getReg .x19 = 536870912) :
    ParentRegsP (exitState t) (2 ^ 24 - 1) ∧ (exitState t).pc = 217572 ∧
      (exitState t).getReg .x8 = t.getReg .x8 := by
  have regs (g : Reg) : (exitState t).getReg g = (runOpsC t exitOps).getReg g := by
    simp only [exitState, MachineState.getReg_setPC]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩ <;> rw [regs] <;>
    simp only [runOpsC, exitOps, List.foldl, execInstrBr, Opening.getReg_setReg, MachineState.getReg_setPC,
      reduceCtorEq, false_and, true_and, ne_eq, not_false_eq_true, not_true_eq_false, and_false, ↓reduceIte,
      and_self, reg_zero_c]
  · rw [x21]; decide
  · rw [x8, x19]; decide
  · exact x5
  · decide
  · decide
  · rw [x9]; decide

end GradedTwoPermutation.RV64.C3P.C9Lead
