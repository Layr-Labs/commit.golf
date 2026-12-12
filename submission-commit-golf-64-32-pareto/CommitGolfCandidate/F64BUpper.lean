import CommitGolfCandidate.F64Ecall
import CommitGolfCandidate.F64DetSegment
import CommitGolfCandidate.F64BUpperSites
import CommitGolfCandidate.F64Entry
import CommitGolfCandidate.F64Boundary
import CommitGolfCandidate.F64BReference
import CommitGolfCandidate.R1bParentExecution
import CommitGolfCandidate.R1bParentNodeContent
import CommitGolfCandidate.TwoPermutationRootBytes

namespace CommitGolfCandidate.F64.BUpper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.R1bParents
open TwoPermutationPrototype.RV64.C3P (cpc pLeaves)
open CommitGolfCandidate (read_buffer_memory_congr read_buffer_slice write_bits_digest write_bits_read_outside execute_ordinary_step)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

abbrev commitImg : Image := F64BImage.submission.image .commit

private theorem codeAt (n : Nat) (small : n < 262071) (u : MachineState) (op : Instr)
    (p : u.pc = cpc n) (word : Manifest.decodeBase (BSites.actual n) = some op) :
    fetch commitImg u = some (.base op) := by
  rw [BSites.fetched small p]
  unfold Manifest.decodeBase at word
  cases e : decodeInstruction (BSites.actual n) with
  | none => simp [e] at word
  | some i => cases i <;> simp_all

/-! ### Upper transition (`142047..142056`): 10 steps into `nodeIP 262143` -/

def transOps : List Instr :=
  [.LUI .x10 257, .SLLI .x10 .x10 12, .ADDI .x10 .x10 2047, .ADDI .x10 .x10 2017,
   .LUI .x12 257, .ADDI .x12 .x12 2049, .SLLI .x12 .x12 12,
   .LUI .x6 4, .ADDI .x6 .x6 4095]

private theorem fetchTrans : ∀ j : Fin 9,
    Manifest.decodeBase (BSites.actual (142047 + j.val)) = some (transOps[j.val]?.getD .EBREAK) := by
  decide +kernel

private theorem fetchTransJump :
    Manifest.decodeBase (BSites.actual 142056) = some (.JAL .x0 (BitVec.ofInt 21 (-551700))) := by
  decide +kernel

def transState (s : MachineState) : MachineState :=
  (Entry.runOpsC s transOps).setPC (nodeIP 262143)

theorem runTransition (o : Oracle) (s : MachineState) (hpc : s.pc = cpc 142047) :
    DetRun o commitImg s 10 (transState s) 10 0 := by
  have r9 : DetRun o commitImg s 9 (Entry.runOpsC s transOps) 9 0 := by
    apply DetRun.ofSegment o
    intro fuel
    apply Entry.alu_run_c commitImg s 142047 transOps fuel hpc
    · intro j hj u hu
      have h := fetchTrans ⟨j, hj⟩
      rw [List.getElem?_eq_getElem hj, Option.getD_some] at h
      exact codeAt _ (by change j < 9 at hj; omega) u _ hu h
    · intro j hj t
      change j + 1 < 9 at hj
      have hj' : j < 8 := by omega
      interval_cases j <;> rfl
    · intro j hj t; change j < 9 at hj; interval_cases j <;> rfl
    · intro j hj; change j < 9 at hj; interval_cases j <;> rfl
  have pc9 : (Entry.runOpsC s transOps).pc = cpc 142056 := by
    change s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 = cpc 142056
    rw [hpc]; decide
  have stepJ : ordinaryStep (Entry.runOpsC s transOps) (.base (.JAL .x0 (BitVec.ofInt 21 (-551700)))) =
      some (transState s) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, ite_true, execInstrBr, pc9, transState,
      MachineState.setReg, MachineState.setPC]
    exact congrArg (some ∘ (Entry.runOpsC s transOps).setPC) (by decide)
  have rJ : DetRun o commitImg (Entry.runOpsC s transOps) 1 (transState s) 1 0 :=
    DetRun.step1 (codeAt 142056 (by decide) _ _ pc9 fetchTransJump) stepJ rfl
  exact r9.trans rJ

/-! ### Narrow parent loop (`262143` down to `1`) on `commitImg` without `x18` -/

structure UpperReady (s : MachineState) (n : Nat) extends ParentRegs s n : Prop where
  pc : s.pc = nodeIP n
  mask : s.getReg .x6 = 16383

theorem trans_ready (s : MachineState)
    (x5 : s.getReg .x5 = 0) (x8 : s.getReg .x8 = 4294971392) (x9 : s.getReg .x9 = 4294971424)
    (x11 : s.getReg .x11 = 64) (x13 : s.getReg .x13 = 0) :
    UpperReady (transState s) 262143 ∧ (transState s).getReg .x8 = 4294971392 ∧ (transState s).mem = s.mem := by
  have hkeep : ∀ q : Reg, q ≠ .x10 → q ≠ .x12 → q ≠ .x6 → (transState s).getReg q = s.getReg q := by
    intro q h10 h12 h6
    cases q <;> simp_all [transState, Entry.runOpsC, transOps, List.foldl, execInstrBr,
      TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC]
  have h10 : (transState s).getReg .x10 = wordAddress (treeWord (2 * 262143)) := by
    simp only [transState, Entry.runOpsC, transOps, List.foldl, execInstrBr,
      TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC,
      reduceCtorEq, false_and, true_and, ne_eq, not_false_eq_true, ite_true, ite_false, and_self]
    decide
  have h12 : (transState s).getReg .x12 = wordAddress (treeWord 262143) := by
    simp only [transState, Entry.runOpsC, transOps, List.foldl, execInstrBr,
      TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC,
      reduceCtorEq, false_and, true_and, ne_eq, not_false_eq_true, ite_true, ite_false, and_self]
    decide
  have h6 : (transState s).getReg .x6 = 16383 := by
    simp only [transState, Entry.runOpsC, transOps, List.foldl, execInstrBr,
      TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC,
      reduceCtorEq, false_and, true_and, ne_eq, not_false_eq_true, ite_true, ite_false, and_self]
    decide
  refine ⟨⟨⟨h10, h12, (hkeep .x5 (by decide) (by decide) (by decide)).trans x5,
    (hkeep .x11 (by decide) (by decide) (by decide)).trans x11,
    (hkeep .x13 (by decide) (by decide) (by decide)).trans x13,
    (hkeep .x9 (by decide) (by decide) (by decide)).trans x9⟩, rfl, h6⟩,
    (hkeep .x8 (by decide) (by decide) (by decide)).trans x8, rfl⟩

private theorem ip_succ_b (n : Nat) : ip (n + 1) = ip n + 4 := by
  unfold ip; rw [show 4096 + 4 * (n + 1) = 4096 + 4 * n + 4 by omega, BitVec.ofNat_add]; rfl

private theorem fetchLaneB (slot k : Nat) (hs : slot < 1024) (hk : k < 6) (s : MachineState)
    (hpc : s.pc = ip (4125 + 6 * slot + k)) :
    fetch commitImg s = some (.base (narrowOps[k]?.getD .EBREAK)) := by
  rw [BUpperSites.upperFetchEq (4125 + 6 * slot + k) (by omega) (by omega) s hpc]
  exact fetchLane slot k hs hk s hpc

private theorem narrowSuffixB {s : MachineState} {n slot : Nat} (v : BitVec 256) (hn : n < 524288)
    (hs : slot < 1024) (regs : ParentRegs s n) (hpc : s.pc = ip (4125 + 6 * slot)) (fuel : Nat) :
    let raw := parentWritten s n v
    execute commitImg (5 + fuel) raw true =
      (do let out ← execute commitImg fuel (suffixState raw 5) true
          return out.charge 5 0) := by
  let raw := parentWritten s n v
  let addr := 8 * treeWord n + 28
  have here : raw.pc = s.pc + 4 := written_pc ..
  have hereK (k : Nat) (hk : k < 5) : (suffixState raw k).pc = ip (4125 + 6 * slot + (k + 1)) := by
    have start : raw.pc = ip (4125 + 6 * slot + 1) := here.trans ((congrArg (· + 4) hpc).trans (ip_succ_b _).symm)
    interval_cases k
    · exact start
    · change raw.pc + 4 = _; rw [start, ← ip_succ_b]
    · change raw.pc + 4 + 4 = _; rw [start, ← ip_succ_b, ← ip_succ_b]
    · change raw.pc + 4 + 4 + 4 = _; rw [start, ← ip_succ_b, ← ip_succ_b, ← ip_succ_b]
    · change raw.pc + 4 + 4 + 4 + 4 = _; rw [start, ← ip_succ_b, ← ip_succ_b, ← ip_succ_b, ← ip_succ_b]
  have limit : addr + 4 ≤ MEMORY_BYTES := by dsimp [addr, treeWord, MEMORY_BYTES]; omega
  have ok (j : Nat) (h : j = 2 ∨ j = 4) : accessValid (BitVec.ofNat 64 addr) j = true := by
    have mem : MEMORY_BYTES < 2 ^ 64 := by decide
    rcases h with rfl | rfl <;>
      simp [accessValid, rangeValid, Nat.mod_eq_of_lt (by omega : addr < 2 ^ 64),
        show addr % 2 = 0 by dsimp [addr]; omega, show addr % 4 = 0 by dsimp [addr]; omega] <;> omega
  have a : raw.getReg .x12 + signExtend12 28 = BitVec.ofNat 64 addr := narrowPtr s n v regs
  have load : accessValid (raw.getReg .x12 + signExtend12 28) 2 = true := by rw [a]; exact ok _ (Or.inl rfl)
  have store : accessValid (raw.getReg .x12 + signExtend12 28) 4 = true := by rw [a]; exact ok _ (Or.inr rfl)
  apply CommitGolfCandidate.execute_unit_steps (states := suffixState raw)
  intro k hk
  refine ⟨.base (narrowOps[k + 1]?.getD .EBREAK), fetchLaneB slot _ hs (by omega) _ (hereK k hk), ?_, ?_⟩
  · interval_cases k
    · change (if accessValid (raw.getReg .x12 + signExtend12 28) 2 then some _ else none) = _
      rw [load]; rfl
    · rfl
    · change (if accessValid (raw.getReg .x12 + signExtend12 28) 4 then some _ else none) = _
      rw [store]; rfl
    · rfl
    · rfl
  · interval_cases k <;> rfl

private theorem latchB (s : MachineState) (branch jumpAt dest : Nat) (off : BitVec 21)
    (hpc : s.pc = ip branch) (blo : 4125 ≤ branch) (bhi : branch < 10272)
    (jlo : 4125 ≤ jumpAt) (jhi : jumpAt < 10272)
    (test : Manifest.decodeBase (packed_wideCodeWord branch) = some (.BEQ .x12 .x9 8))
    (eq : ip jumpAt = if s.getReg .x12 = s.getReg .x9 then ip branch + 8 else ip branch + 4)
    (jump : Manifest.decodeBase (packed_wideCodeWord jumpAt) = some (.JAL .x0 off))
    (endPC : ip jumpAt + signExtend21 off = ip dest) (fuel : Nat) :
    execute commitImg (2 + fuel) s true =
      (do let out ← execute commitImg fuel (s.setPC (ip dest)) true
          return out.charge 2 0) := by
  have fB : fetch commitImg s = some (.base (.BEQ .x12 .x9 8)) := by
    rw [BUpperSites.upperFetchEq branch blo bhi s hpc]
    exact packed_wide_fetch_decoded s branch (by omega) hpc _ test
  have fJ : fetch commitImg (s.setPC (ip jumpAt)) = some (.base (.JAL .x0 off)) := by
    rw [BUpperSites.upperFetchEq jumpAt jlo jhi (s.setPC (ip jumpAt)) rfl]
    exact packed_wide_fetch_decoded _ jumpAt (by omega) rfl _ jump
  have branchStep : ordinaryStep s (.base (.BEQ .x12 .x9 8)) = some (s.setPC (ip jumpAt)) := by
    by_cases same : s.getReg .x12 = s.getReg .x9 <;>
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hpc, eq, same, signExtend13]
  have jumpStep : ordinaryStep (s.setPC (ip jumpAt)) (.base (.JAL .x0 off)) = some (s.setPC (ip dest)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, MachineState.setPC, endPC]
  rw [show 2 + fuel = (fuel + 1) + 1 by omega,
      execute_ordinary_step _ _ _ _ _ _ fB branchStep,
      execute_ordinary_step _ _ _ _ _ _ fJ jumpStep]
  simp [Execution.charge, instructionCycles, ← Nat.add_assoc]

private theorem ptrEqB {n m : Nat} (hn : n < 8388608) (hm : m < 8388608) :
    wordAddress (treeWord n) = wordAddress (treeWord m) ↔ n = m := by
  constructor
  · intro e
    have atWord := wordAddress_injective_of_bound (a := treeWord n) (b := treeWord m)
      (by unfold treeWord; omega) (by unfold treeWord; omega) e
    unfold treeWord at atWord; omega
  · rintro rfl; rfl

private theorem dispatchNarrowB (s : MachineState) (n fuel : Nat) (hn : 0 < n) (low : n < 524288)
    (hpc : s.pc = ip (site n + width n)) (regs : ParentRegs s (n - 1)) :
    execute commitImg (controlSteps n + fuel) s true =
      (do let out ← execute commitImg fuel (s.setPC (nodeIP (n - 1))) true
          return out.charge (controlSteps n) 0) := by
  have noop (same : s.pc = nodeIP (n - 1)) : s.setPC (nodeIP (n - 1)) = s := by rw [← same]; cases s; rfl
  by_cases edge : n % 1024 = 1
  · have here : s.pc = ip 10269 := by rw [hpc]; unfold site width; rw [if_pos low, if_pos low, edge]
    have cmp : s.getReg .x12 = s.getReg .x9 ↔ n = 1 := by
      rw [regs.target, regs.heap, ptrEqB (by omega) (by decide)]; omega
    rw [controlSteps, if_pos low, if_pos edge]
    by_cases last : n = 1
    · subst n
      exact latchB s 10269 10271 262060 1007156 here (by decide) (by decide) (by decide) (by decide)
        (by decide) (by rw [if_pos (cmp.mpr rfl)]; decide) (by decide) (by decide) fuel
    · have next : nodeIP (n - 1) = ip 4125 := by
        unfold nodeIP site; rw [if_neg (by omega), if_pos (by omega), show (n - 1) % 1024 = 0 by omega]
      rw [next]
      exact latchB s 10269 10270 4125 (BitVec.ofInt 21 (-24580)) here (by decide) (by decide) (by decide) (by decide)
        (by decide) (by rw [if_neg (mt cmp.mp last)]; decide) (by decide) (by decide) fuel
  · have same : s.pc = nodeIP (n - 1) := by
      rw [hpc]; unfold nodeIP; apply congrArg ip; unfold site width; split_ifs <;> omega
    rw [controlSteps, if_pos low, if_neg edge, noop same]
    simp [Execution.charge]

def upperStep (o : Oracle) (n : Nat) (s : MachineState) : MachineState :=
  nextState s n (o.compression (parentInput s n))

def upperDet (o : Oracle) : Nat → MachineState → MachineState
  | 0, s => s
  | n + 1, s => upperDet o n (upperStep o (n + 1) s)

private theorem upperReady_next (o : Oracle) {s : MachineState} {n : Nat} (hn : n + 1 < 524288)
    (r : UpperReady s (n + 1)) : UpperReady (upperStep o (n + 1) s) n := by
  have t : ParentRegs (laneState s (n + 1) (o.compression (parentInput s (n + 1)))) n := by
    unfold laneState; rw [if_pos hn]; exact narrowRegs s n _ r.toParentRegs
  exact ⟨⟨t.source, t.target, t.selector, t.size, t.primitive, t.heap⟩, rfl,
    (laneKeeps s (n + 1) _ .x6 (by decide) (by decide) (by decide)).trans r.mask⟩

private theorem narrowNodeRunB (o : Oracle) (s : MachineState) (n : Nat) (hn : n + 1 < 524288)
    (r : UpperReady s (n + 1)) :
    DetRun o commitImg s (width (n + 1) + controlSteps (n + 1)) (upperStep o (n + 1) s)
      (width (n + 1) + controlSteps (n + 1) + 7) 1 := by
  let slot := (1024 - (n + 1) % 1024) % 1024
  have hs : slot < 1024 := Nat.mod_lt _ (by decide)
  have sitePC : s.pc = ip (4125 + 6 * slot) := by
    have hpc : s.pc = ip (site (n + 1)) := r.pc
    simpa [site, hn, slot] using hpc
  let v := o.compression (parentInput s (n + 1))
  have call : DetRun o commitImg s 1 (parentWritten s (n+1) v) 8 1 :=
    compressionQuery o commitImg s (parentInput s (n+1)) (wordAddress (treeWord (n+1)))
      (fetchLaneB slot 0 hs (by decide) s sitePC) r.selector
      (compressionInput s (8 * treeWord (2*(n+1))) (8 * treeWord (n+1))
        r.source r.target r.size r.primitive (by omega) (by omega)
        (by unfold treeWord MEMORY_BYTES; omega) (by unfold treeWord MEMORY_BYTES; omega))
      r.target
  have endPC : (laneState s (n + 1) v).pc = ip (site (n + 1) + width (n + 1)) := by
    have move (w : Nat) : s.pc + BitVec.ofNat 64 (4 * w) = ip (site (n + 1) + w) := by
      rw [show s.pc = ip (site (n + 1)) from r.pc]; unfold ip; rw [← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    unfold laneState width; rw [if_pos hn, if_pos hn, suffixPC,
      show (parentWritten s (n + 1) v).pc = s.pc + 4 from written_pc s _ v, BitVec.add_assoc]
    exact move 6
  have nextR := upperReady_next o hn r
  have hL : laneState s (n+1) v = suffixState (parentWritten s (n+1) v) 5 := by
    unfold laneState; rw [if_pos hn]
  have suf : DetRun o commitImg (parentWritten s (n+1) v) 5 (laneState s (n+1) v) 5 0 := by
    rw [hL]
    exact DetRun.ofSegment o (narrowSuffixB v hn hs r.toParentRegs sitePC)
  have regsAfter : ParentRegs (laneState s (n+1) v) n :=
    ⟨nextR.source, nextR.target, nextR.selector, nextR.size, nextR.primitive, nextR.heap⟩
  have disp : DetRun o commitImg (laneState s (n+1) v) (controlSteps (n+1))
      (upperStep o (n+1) s) (controlSteps (n+1)) 0 :=
    DetRun.ofSegment o (fun fuel => dispatchNarrowB _ _ fuel (by omega) hn endPC regsAfter)
  have joined := (call.trans suf).trans disp
  rw [width, if_pos hn]
  have cost : 6 + controlSteps (n+1) + 7 = 8+5 + controlSteps (n+1) := by omega
  rw [cost]; exact joined

theorem runUpperLoop (o : Oracle) :
    ∀ n (hn : n < 524288) (s : MachineState) (r : UpperReady s n),
      DetRun o commitImg s (remainingSteps n) (upperDet o n s) (remainingSteps n + 7 * n) n := by
  intro n
  induction n with
  | zero =>
    intro _ s _
    simpa [remainingSteps, upperDet] using DetRun.refl o commitImg s
  | succ n ih =>
    intro hn s r
    have hcost := stepCount (n := n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hcost
    have r1 := narrowNodeRunB o s n hn r
    have r2 := ih (by omega) (upperStep o (n + 1) s) (upperReady_next o hn r)
    have hJoin := r1.trans r2
    have hc : (width (n+1) + controlSteps (n+1) + 7) + (remainingSteps n + 7*n) =
        remainingSteps (n+1) + 7*(n+1) := by omega
    rw [← hcost, hc, Nat.add_comm 1 n] at hJoin
    exact hJoin

/-! ### Content and frame of `upperDet` -/

theorem upperDet_facts (o : Oracle) (leaves : DigestTape) :
    ∀ n (hn : n < 262144) (s : MachineState) (r : UpperReady s n),
      (∀ j, n < j → j < 2 ^ 19 → readBuffer s (tdBase + 32 * j) 32 = Hybrid.heap o.compression leaves j) →
      let t := upperDet o n s
      UpperReady t 0 ∧ t.getReg .x8 = s.getReg .x8 ∧
      (∀ j, 0 < j → j < 2 ^ 19 → readBuffer t (tdBase + 32 * j) 32 = Hybrid.heap o.compression leaves j) ∧
      (∀ a len, a + len ≤ 2 ^ 64 → (a + len ≤ tdBase + 32 ∨ tdBase + 32 * (n + 1) ≤ a) →
        readBuffer t a len = readBuffer s a len) := by
  intro n
  induction n with
  | zero =>
    intro _ s r hnodes
    refine ⟨r, rfl, fun j hlo hhi => hnodes j hlo hhi, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    intro hn s r hnodes
    let cur := n + 1
    have hlow : cur < 524288 := by dsimp [cur]; omega
    let raw := o.compression (parentInput s cur)
    let reply := RV64.pad238 raw
    let u := upperStep o cur s
    have hmem : u.mem = (parentWritten s cur reply).mem := by
      change (laneState s cur raw).mem = _
      unfold laneState; rw [if_pos hlow]
      exact narrowed_mem s cur raw (by omega) r.toParentRegs r.mask
    have hwriteRange : 8 * treeWord cur + 32 ≤ 2 ^ 64 := by unfold treeWord; omega
    have htreeAddr (k : Nat) : 8 * treeWord k = tdBase + 32 * k := by unfold treeWord tdBase; omega
    have hnodeCur : readBuffer u (tdBase + 32 * cur) 32 = Hybrid.heap o.compression leaves cur := by
      rw [read_buffer_memory_congr u (parentWritten s cur reply) hmem, ← htreeAddr cur]
      have written := write_bits_digest (bits := 256) s (8 * treeWord cur) 0 reply (by decide) (by decide)
      simp only [Nat.add_zero, Nat.mul_zero, BitVec.extractLsb'_eq_self] at written
      apply written.trans
      have hpa : parentInput s cur =
          Hybrid.heap o.compression leaves (2 * cur + 1) ++ Hybrid.heap o.compression leaves (2 * cur) := by
        rw [child_pair]
        unfold nodeDigest
        rw [htreeAddr (2 * cur + 1), htreeAddr (2 * cur),
            hnodes (2 * cur + 1) (by omega) (by omega), hnodes (2 * cur) (by omega) (by omega)]
      have hmask := Hybrid.masked_parent o.compression leaves cur (by omega) (by omega)
      unfold R1bParents.retained at hmask
      rw [if_pos hlow] at hmask
      rw [hmask, ← hpa]
    have hframe1 : ∀ a len, a + len ≤ 2 ^ 64 →
        (a + len ≤ tdBase + 32 * cur ∨ tdBase + 32 * (cur + 1) ≤ a) →
        readBuffer u a len = readBuffer s a len := by
      intro a len fit out
      rw [read_buffer_memory_congr u (parentWritten s cur reply) hmem]
      apply write_bits_read_outside (bits := 256) s reply (8 * treeWord cur) a len hwriteRange fit
      rw [htreeAddr cur]
      rcases out with h1 | h2
      · left; omega
      · right; omega
    have hnodesU : ∀ j, n < j → j < 2 ^ 19 → readBuffer u (tdBase + 32 * j) 32 = Hybrid.heap o.compression leaves j := by
      intro j hlo hhi
      by_cases eq : j = cur
      · subst eq; exact hnodeCur
      · rw [hframe1 (tdBase + 32 * j) 32 (by unfold tdBase; omega) (Or.inr (by omega))]
        exact hnodes j (by omega) hhi
    have ⟨rEnd, x8End, nodesEnd, frEnd⟩ := ih (by omega) u (upperReady_next o hlow r) hnodesU
    refine ⟨rEnd, x8End.trans (laneKeeps s cur raw .x8 (by decide) (by decide) (by decide)), nodesEnd, ?_⟩
    intro a len fit out
    have outRest : a + len ≤ tdBase + 32 ∨ tdBase + 32 * (n + 1) ≤ a := by
      rcases out with h1 | h2
      · left; exact h1
      · right; omega
    have out1 : a + len ≤ tdBase + 32 * cur ∨ tdBase + 32 * (cur + 1) ≤ a := by
      rcases out with h1 | h2
      · left; omega
      · right; omega
    exact (frEnd a len fit outRest).trans (hframe1 a len fit out1)

/-! ### Root copy + HALT (`262060..262070`) on `commitImg` -/

private theorem fetchRootB : ∀ j : Fin 11,
    Manifest.decodeBase (BSites.actual (262060 + j.val)) =
      some (if j.val < 10 then rootOps[j.val]?.getD .EBREAK else .ECALL) := by
  decide +kernel

private theorem root_access_B (s : MachineState) (heap : s.getReg .x9 = 4294971424)
    (out : s.getReg .x8 = 4294971392) (i : Nat) (hi : i < 10) :
    memoryArgumentsValid (rootPrefix s i) (rootOps[i]?.getD .EBREAK) = true := by
  interval_cases i
  · change accessValid (s.getReg .x9 + 32) 8 = true; rw [heap]; decide
  · change accessValid (s.getReg .x8 + 0) 8 = true; rw [out]; decide
  · change accessValid (s.getReg .x9 + 40) 8 = true; rw [heap]; decide
  · change accessValid (s.getReg .x8 + 8) 8 = true; rw [out]; decide
  · change accessValid (s.getReg .x9 + 48) 8 = true; rw [heap]; decide
  · change accessValid (s.getReg .x8 + 16) 8 = true; rw [out]; decide
  · change accessValid (s.getReg .x9 + 56) 8 = true; rw [heap]; decide
  · change accessValid (s.getReg .x8 + 24) 8 = true; rw [out]; decide
  · rfl
  · rfl

theorem executeRootB (s : MachineState) (hpc : s.pc = nodeIP 0)
    (heap : s.getReg .x9 = 4294971424) (out : s.getReg .x8 = 4294971392) (fuel : Nat) :
    execute commitImg (11 + fuel) s true = pure ⟨.success, rootPrefix s 10, 11, 0⟩ := by
  have pcVal : s.pc = cpc 262060 := hpc
  have prefixPC (i : Nat) (hi : i < 11) : (rootPrefix s i).pc = cpc (262060 + i) := by
    interval_cases i <;>
      simp only [rootPrefix, rootOps, List.take, List.foldl, execInstrBr, MachineState.setPC, pcVal] <;> decide
  have run10 (left : Nat) :
      execute commitImg (10 + left) s true =
        (do let res ← execute commitImg left (rootPrefix s 10) true
            return res.charge 10 0) := by
    apply CommitGolfCandidate.execute_unit_steps (states := rootPrefix s)
    intro i hi
    refine ⟨.base (rootOps[i]?.getD .EBREAK), ?_, ?_, ?_⟩
    · have hf := fetchRootB ⟨i, by omega⟩
      simp only [hi, ite_true] at hf
      exact codeAt (262060 + i) (by omega) _ _ (prefixPC i (by omega)) hf
    · have acc := root_access_B s heap out i hi
      interval_cases i <;>
        simp only [rootOps, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at acc ⊢ <;>
        simp only [ordinaryStep, acc, ite_true] <;> rfl
    · interval_cases i <;> rfl
  have fEcall : fetch commitImg (rootPrefix s 10) = some (.base .ECALL) :=
    codeAt 262070 (by decide) _ _ (prefixPC 10 (by decide)) (fetchRootB ⟨10, by decide⟩)
  have halt : (rootPrefix s 10).getReg .x5 = 1 := rfl
  have success : (rootPrefix s 10).getReg .x10 = 0 := rfl
  rw [show 11 + fuel = 10 + (fuel + 1) by omega, run10, execute, fEcall]
  simp only [halt, success]; rfl

/-! ### Complete upper phase from `BottomPost .B` to final `Execution` -/

def upperEndState (o : Oracle) (s : MachineState) : MachineState :=
  rootPrefix (upperDet o 262143 (transState s)) 10

theorem runUpperPhase (o : Oracle) (m : Message) (salts : CompleteSaltTape) (s : MachineState)
    (bp : BottomPost .B referenceB o m salts s) (fuel : Nat) :
    o.run (execute commitImg (1573391 + fuel) s true) =
      pure (⟨.success, upperEndState o s, 3408392, 262143⟩, 262143) := by
  have tr := trans_ready s bp.selector bp.rootPtr bp.tdPtr bp.size bp.kind
  have rTrans := runTransition o s bp.next
  have rLoop := runUpperLoop o 262143 (by decide) (transState s) tr.1
  have rBoth := rTrans.trans rLoop
  have uFacts := upperDet_facts o (pLeaves o m salts) 262143 (by decide) (transState s) tr.1 (fun j hlo hhi => by
    rw [read_buffer_memory_congr _ _ tr.2.2]
    have hsub : j = 2 ^ 18 + (j - 2 ^ 18) := by omega
    rw [hsub]; exact bp.complete (j - 2 ^ 18) (by omega))
  have hsteps : 10 + remainingSteps 262143 = 1573380 := by decide
  have hcyc : 10 + (remainingSteps 262143 + 7 * 262143) = 3408381 := by decide
  rw [show 1573391 + fuel = (10 + remainingSteps 262143) + (11 + fuel) by rw [← Nat.add_assoc, hsteps],
      rBoth (11 + fuel),
      executeRootB _ uFacts.1.pc uFacts.1.heap (uFacts.2.1.trans tr.2.1),
      oracle_run_pure, map_pure]
  simp only [Execution.charge, upperEndState]
  congr 1

theorem upperEnd_facts (o : Oracle) (m : Message) (salts : CompleteSaltTape) (s : MachineState)
    (bp : BottomPost .B referenceB o m salts s) :
    let final := upperEndState o s
    readBuffer final 4294971392 32 = heap referenceB o m salts 1 ∧
    Stored referenceB o m salts (readBuffer final tdBase tdBytes) := by
  intro final
  have tr := trans_ready s bp.selector bp.rootPtr bp.tdPtr bp.size bp.kind
  let F := upperDet o 262143 (transState s)
  have uFacts := upperDet_facts o (pLeaves o m salts) 262143 (by decide) (transState s) tr.1 (fun j hlo hhi => by
    rw [read_buffer_memory_congr _ _ tr.2.2]
    have hsub : j = 2 ^ 18 + (j - 2 ^ 18) := by omega
    rw [hsub]; exact bp.complete (j - 2 ^ 18) (by omega))
  have F8 : F.getReg .x8 = 4294971392 := uFacts.2.1.trans tr.2.1
  have F9 : F.getReg .x9 = 4294971424 := uFacts.1.heap
  have htdEq : readBuffer final tdBase tdBytes = readBuffer F tdBase tdBytes := by
    have h := root_preserves_heap_buffer F F8 536871428 tdBytes (by decide) (by decide) (by decide)
    change readBuffer (rootPrefix F 10) tdBase tdBytes = _
    exact h
  refine ⟨?_, ?_⟩
  · change readBuffer (rootPrefix F 10) 4294971392 32 = _
    rw [root_copy_output F F9 F8]
    unfold nodeDigest
    rw [show 8 * treeWord 1 = tdBase + 32 * 1 by decide]
    exact uFacts.2.2.1 1 (by decide) (by decide)
  · rw [htdEq]
    refine ⟨?_, ?_, ?_⟩
    · intro n hlo hhi
      unfold slice
      rw [read_buffer_slice F tdBase tdBytes (32 * n) 32 (by unfold tdBytes; omega)]
      exact uFacts.2.2.1 n hlo hhi
    · intro i
      unfold slice
      have hi : i.val < 2 ^ 24 := i.isLt
      rw [read_buffer_slice F tdBase tdBytes (replyOffset + 200 * i.val) 200 (by unfold replyOffset tdBytes; omega),
          uFacts.2.2.2 _ 200 (by unfold tdBase replyOffset; omega) (Or.inr (by unfold tdBase replyOffset; omega)),
          read_buffer_memory_congr _ _ tr.2.2]
      simpa only [Nat.add_assoc] using bp.replies i
    · intro a ha hor
      unfold slice
      rw [read_buffer_slice F tdBase tdBytes a 1 (by omega),
          uFacts.2.2.2 (tdBase + a) 1 (by unfold tdBase tdBytes at *; omega) (by
            rcases hor with h1 | ⟨h2, h3⟩ | h4
            · left; omega
            · right; omega
            · right; unfold replyOffset LENGTH at h4; omega),
          read_buffer_memory_congr _ _ tr.2.2]
      apply bp.zero a ha
      rcases hor with h1 | ⟨h2, h3⟩ | h4
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨h2, h3⟩)
      · exact Or.inr (Or.inr h4)

end CommitGolfCandidate.F64.BUpper
