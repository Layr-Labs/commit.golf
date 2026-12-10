import CommitGolfCandidate.C9CLane

/-! # C9: the upper parent phase of our commit image

Nodes 8,388,607 … 1 after the leader's setup (word 4180):

* nodes 8,388,607 … 524,289: the leader's wide lane (`seg_run`, stop slot 524,287);
* node 524,288: wide lane, its latch taken; the patched word 40,988 jumps to `T1`, which sets
  `s2 := s1 + 2^21` (the slot of node 65,536) and returns to the narrow lane (`node_t1`);
* nodes 524,287 … 65,538: the narrow lane (`seg_run`, stop slot 65,536);
* node 65,537: narrow lane, latch taken, `j DISPATCH`, `bne s2, s1` taken to `H` (`node_h`);
* node 65,536 at `H` and the hardened heights 9..16 (`hphase_runs`), back at node 255 with `s2 = s1`;
* nodes 255 … 2: the narrow lane (`seg_run`, stop slot 0);
* node 1: latch taken, `j DISPATCH`, `bne` not taken, `j` to the root epilogue (`node_end`).

`upper_runs`: 35,172,591 steps, 95,994,856 cycles, 8,688,895 public calls; afterwards the state is the
leader's root-epilogue entry (`ParentRegs _ 0`, pc 1,052,336, `s0` unchanged). -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.RV64.R1bParents (ip site width controlSteps remainingSteps nodeIP laneState
  nextState laneKeeps narrowRegs suffixState suffix narrowOps narrowPtr suffixKeeps suffixPC)
open CommitGolfCandidate.C7 (AS Sim avalid astep ea AValid arun sim_set)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
attribute [local irreducible] execute writeBits

/-! ### Abstracting a concrete state -/

def absOf (st : MachineState) : AS := ⟨fun r => st.getReg r, memoryView st⟩

theorem absOf_get (st : MachineState) (r : Reg) : (absOf st).get r = st.getReg r := by
  cases r <;> rfl

theorem sim_absOf (st : MachineState) : Sim st (absOf st) :=
  ⟨fun r => (absOf_get st r).symm, fun _ _ => rfl⟩

theorem set_x0 (a : AS) (v : Word) : a.set .x0 v = a := rfl

theorem step_beq (st : MachineState) (a : AS) (k : Nat) (r1 r2 : Reg) (o : BitVec 13) (hs : Sim st a)
    (code : At k (.BEQ r1 r2 o)) (kb : k < 262071) (pc : st.pc = ip k) :
    Step st 1 1 0 (pure (execInstrBr st (.BEQ r1 r2 o)))
      (fun u => Sim u a ∧ u.pc = if a.get r1 = a.get r2 then ip k + signExtend13 o else ip (k + 1)) := by
  refine ⟨runs_ctl1 st k _ code kb pc rfl rfl, fun u hu => ?_⟩
  simp only [support_pure, Set.mem_singleton_iff] at hu
  subst hu
  simp only [execInstrBr, hs.1 r1, hs.1 r2]
  by_cases e : a.get r1 = a.get r2
  · simp only [e, beq_self_eq_true, ↓reduceIte]
    exact ⟨sim_setPC hs _, by rw [pc]; rfl⟩
  · simp only [e, ↓reduceIte, beq_iff_eq]
    exact ⟨sim_setPC hs _, by rw [pc, ip_succ]; rfl⟩

/-! ### Lane steps -/

def laneC (a : MachineState) (n : Nat) : OracleComp World MachineState :=
  (liftM (World.query (.inr (.inl (parentInput a n)))) : OracleComp World (BitVec 256)) >>= fun v =>
    pure (laneState a n v)

theorem lane_step (s : MachineState) (n : Nat) (bound : n < 8388607) (regs : ParentRegs s (n + 1))
    (hpc : s.pc = nodeIP (n + 1)) :
    Step s (width (n + 1)) (width (n + 1) + 7) 1 (laneC s (n + 1))
      (fun z => ParentRegs z n ∧ z.pc = ip (site (n + 1) + width (n + 1)) ∧
        ∀ r : Reg, Reg.x10 ≠ r → Reg.x12 ≠ r → Reg.x7 ≠ r → z.getReg r = s.getReg r) := by
  refine ⟨fun fuel => ?_, fun z hz => ?_⟩
  · rw [R1bParents.C9Lead.laneRun s n fuel bound regs hpc]
    simp only [laneC, bind_assoc, pure_bind]
  · simp only [laneC, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨v, _, rfl⟩ := hz
    refine ⟨?_, R1bParents.C9Lead.laneEnd s (n + 1) v hpc, fun r a b c => laneKeeps s (n + 1) v r a b c⟩
    unfold laneState; split
    · exact narrowRegs s n v regs
    · exact packed_next_parent_regs s n v regs

/-! ### The three changed dispatch paths -/

def jal40988 : Instr := .JAL .x0 (BitVec.ofInt 21 (4 * (258576 - 40988 : Int)))
def jal258578 : Instr := .JAL .x0 (BitVec.ofInt 21 (4 * (40995 - 258578 : Int)))
def jal53279 : Instr := .JAL .x0 (BitVec.ofInt 21 (4 * (258579 - 53279 : Int)))
def jal258580 : Instr := .JAL .x0 (BitVec.ofInt 21 (4 * (262060 - 258580 : Int)))
def t1Ops : List Instr := [.LUI .x18 512, .ADD .x18 .x18 .x9]

theorem t1code : CodeAt 258576 t1Ops := by unfold CodeAt At; decide +kernel
theorem j258578 : At 258578 jal258578 := by unfold At; decide +kernel
theorem bne258579 : At 258579 (.BNE .x18 .x9 8) := by unfold At; decide +kernel
theorem j258580 : At 258580 jal258580 := by unfold At; decide +kernel

/-- `T1`: from the wide latch of node 524,288 to the narrow lane, with `s2 := s1 + 2^21`. -/
def t1C (z : MachineState) : OracleComp World MachineState :=
  pure (execInstrBr z (.BEQ .x12 .x18 8)) >>= fun z1 => pure (execInstrBr z1 jal40988) >>= fun z2 =>
    pure (t1Ops.foldl execInstrBr z2) >>= fun z3 => pure (execInstrBr z3 jal258578)

/-- From the narrow latch of node 65,537 to `H`. -/
def hC (z : MachineState) : OracleComp World MachineState :=
  pure (execInstrBr z (.BEQ .x12 .x18 8)) >>= fun z1 => pure (execInstrBr z1 jal53279) >>= fun z2 =>
    pure (execInstrBr z2 (.BNE .x18 .x9 8))

/-- From the narrow latch of node 1 to the root epilogue. -/
def endC (z : MachineState) : OracleComp World MachineState :=
  pure (execInstrBr z (.BEQ .x12 .x18 8)) >>= fun z1 => pure (execInstrBr z1 jal53279) >>= fun z2 =>
    pure (execInstrBr z2 (.BNE .x18 .x9 8)) >>= fun z3 => pure (execInstrBr z3 jal258580)

theorem tw0 : wordAddress (treeWord 0) = wordAddress T0 := rfl

theorem node_t1 (s : MachineState) (r : ReadyX s 524288 524287) :
    Step s (4 + (1 + (1 + (2 + 1)))) (11 + (1 + (1 + (2 + 1)))) (1 + (0 + (0 + (0 + 0))))
      (laneC s 524288 >>= t1C) (fun t => ReadyX t 524287 65536 ∧ t.getReg .x8 = s.getReg .x8) := by
  refine (lane_step s 524287 (by decide) r.toParentRegs r.pc).bind (fun z hz => ?_)
  obtain ⟨zr, zpc, zk⟩ := hz
  have z18 : z.getReg .x18 = wordAddress (treeWord 524287) := (zk _ (by decide) (by decide) (by decide)).trans r.stop
  have a0 := sim_absOf z
  refine (step_beq z (absOf z) 40986 .x12 .x18 8 a0 latch40986 (by decide) (by rw [zpc]; decide)).bind
    (fun z1 h1 => ?_)
  obtain ⟨hs1, pc1⟩ := h1
  rw [absOf_get, absOf_get, zr.target, z18, ite_eq_left rfl] at pc1
  refine (step_jal z1 (absOf z) 40988 .x0 _ hs1 patch40988 (by decide) (by rw [pc1]; decide)).bind
    (fun z2 h2 => ?_)
  obtain ⟨hs2, pc2⟩ := h2
  rw [set_x0] at hs2
  refine (step_ops t1Ops z2 (absOf z) 258576 hs2 ⟨trivial, trivial, trivial⟩ rfl t1code (by decide)
    (by rw [pc2]; decide)).bind (fun z3 h3 => ?_)
  obtain ⟨hs3, pc3⟩ := h3
  refine (step_jal z3 _ 258578 .x0 _ hs3 j258578 (by decide) pc3).mono (fun t ⟨hst, pct⟩ => ?_)
  rw [set_x0] at hst
  have g : ∀ r : Reg, (arun (absOf z) t1Ops).get r =
      if r = .x18 then ((((512 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32)).signExtend 64) + z.getReg .x9
      else z.getReg r := by
    intro r
    simp only [arun, t1Ops, List.foldl_cons, List.foldl_nil, astep, AS.get_set, absOf_get]
    by_cases e : r = .x18
    · subst e; simp
    · simp [e]
  have reg (r : Reg) (h : r ≠ .x18) : t.getReg r = z.getReg r := by
    rw [hst.1 r, g, ite_eq_right h]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [reg _ (by decide)]; exact zr.source
  · rw [reg _ (by decide)]; exact zr.target
  · rw [reg _ (by decide)]; exact zr.selector
  · rw [reg _ (by decide)]; exact zr.size
  · rw [reg _ (by decide)]; exact zr.primitive
  · rw [reg _ (by decide)]; exact zr.heap
  · rw [pct]; decide +kernel
  · rw [hst.1, g, ite_eq_left rfl, zr.heap]; decide +kernel
  · rw [reg _ (by decide), zk _ (by decide) (by decide) (by decide)]; exact r.mask
  · rw [reg _ (by decide), zk _ (by decide) (by decide) (by decide)]

/-- What node 65,537 leaves at `H`. -/
structure AtH (t : MachineState) (s : MachineState) : Prop where
  regs : ParentRegs t 65536
  pc : t.pc = ip 258581
  stop : t.getReg .x18 = wordAddress (treeWord 65536)
  mask : t.getReg .x6 = 16383
  out : t.getReg .x8 = s.getReg .x8

theorem node_h (s : MachineState) (r : ReadyX s 65537 65536) :
    Step s (6 + (1 + (1 + 1))) (13 + (1 + (1 + 1))) (1 + (0 + (0 + 0))) (laneC s 65537 >>= hC) (fun t => AtH t s) := by
  refine (lane_step s 65536 (by decide) r.toParentRegs r.pc).bind (fun z hz => ?_)
  obtain ⟨zr, zpc, zk⟩ := hz
  have z18 : z.getReg .x18 = wordAddress (treeWord 65536) := (zk _ (by decide) (by decide) (by decide)).trans r.stop
  have a0 := sim_absOf z
  refine (step_beq z (absOf z) 53277 .x12 .x18 8 a0 patch53277 (by decide) (by rw [zpc]; decide)).bind
    (fun z1 h1 => ?_)
  obtain ⟨hs1, pc1⟩ := h1
  rw [absOf_get, absOf_get, zr.target, z18, ite_eq_left rfl] at pc1
  refine (step_jal z1 (absOf z) 53279 .x0 _ hs1 patch53279 (by decide) (by rw [pc1]; decide)).bind
    (fun z2 h2 => ?_)
  obtain ⟨hs2, pc2⟩ := h2
  rw [set_x0] at hs2
  refine (step_bne z2 (absOf z) 258579 .x18 .x9 8 hs2 bne258579 (by decide) (by rw [pc2]; decide)).mono
    (fun t ⟨hst, pct⟩ => ?_)
  have reg (r : Reg) : t.getReg r = z.getReg r := by rw [hst.1 r, absOf_get]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [reg]; exact zr.source
  · rw [reg]; exact zr.target
  · rw [reg]; exact zr.selector
  · rw [reg]; exact zr.size
  · rw [reg]; exact zr.primitive
  · rw [reg]; exact zr.heap
  · rw [pct, absOf_get, absOf_get, z18, zr.heap, ite_eq_right (by decide +kernel)]; decide +kernel
  · rw [reg]; exact z18
  · rw [reg, zk _ (by decide) (by decide) (by decide)]; exact r.mask
  · rw [reg, zk _ (by decide) (by decide) (by decide)]

theorem node_end (s : MachineState) (r : ReadyX s 1 0) :
    Step s (6 + (1 + (1 + (1 + 1)))) (13 + (1 + (1 + (1 + 1)))) (1 + (0 + (0 + (0 + 0))))
      (laneC s 1 >>= endC)
      (fun t => ParentRegs t 0 ∧ t.pc = 1052336 ∧ t.getReg .x8 = s.getReg .x8) := by
  refine (lane_step s 0 (by decide) r.toParentRegs r.pc).bind (fun z hz => ?_)
  obtain ⟨zr, zpc, zk⟩ := hz
  have z18 : z.getReg .x18 = wordAddress (treeWord 0) := (zk _ (by decide) (by decide) (by decide)).trans r.stop
  have a0 := sim_absOf z
  refine (step_beq z (absOf z) 53277 .x12 .x18 8 a0 patch53277 (by decide) (by rw [zpc]; decide)).bind
    (fun z1 h1 => ?_)
  obtain ⟨hs1, pc1⟩ := h1
  rw [absOf_get, absOf_get, zr.target, z18, ite_eq_left rfl] at pc1
  refine (step_jal z1 (absOf z) 53279 .x0 _ hs1 patch53279 (by decide) (by rw [pc1]; decide)).bind
    (fun z2 h2 => ?_)
  obtain ⟨hs2, pc2⟩ := h2
  rw [set_x0] at hs2
  refine (step_bne z2 (absOf z) 258579 .x18 .x9 8 hs2 bne258579 (by decide) (by rw [pc2]; decide)).bind
    (fun z3 h3 => ?_)
  obtain ⟨hs3, pc3⟩ := h3
  rw [absOf_get, absOf_get, z18, zr.heap, ite_eq_left rfl] at pc3
  refine (step_jal z3 (absOf z) 258580 .x0 _ hs3 j258580 (by decide) pc3).mono (fun t ⟨hst, pct⟩ => ?_)
  rw [set_x0] at hst
  have reg (r : Reg) : t.getReg r = z.getReg r := by rw [hst.1 r, absOf_get]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [reg]; exact zr.source
  · rw [reg]; exact zr.target
  · rw [reg]; exact zr.selector
  · rw [reg]; exact zr.size
  · rw [reg]; exact zr.primitive
  · rw [reg]; exact zr.heap
  · rw [pct]; decide +kernel
  · rw [reg, zk _ (by decide) (by decide) (by decide)]

/-! ### Node 65,536 at `H` and the hardened heights -/

theorem ecall258581 : At 258581 .ECALL := by unfold At; decide +kernel
theorem hword : ∀ k : Fin 5, At (258582 + k.val) (narrowOps[k.val + 1]?.getD .EBREAK) := by
  unfold At; decide +kernel

def copyOps : List Instr := [.ADDI .x25 .x10 0, .ADDI .x26 .x12 0]
theorem copycode : CodeAt 258587 copyOps := by unfold CodeAt At; decide +kernel

/-- The leader's `narrowSuffix`, for the lane copy at `H` (words 258,582 … 258,586). -/
theorem hSuffix {s : MachineState} {n : Nat} (v : BitVec 256) (hn : n < 8388608)
    (regs : ParentRegs s n) (pc : s.pc = ip 258581) (fuel : Nat) :
    let raw := parentWritten s n v
    execute img (5 + fuel) raw true =
    (do let out ← execute img fuel (suffixState raw 5) true
        return out.charge 5 0) := by
  let raw := parentWritten s n v
  let addr := 8 * treeWord n + 28
  have here : raw.pc = s.pc + 4 := written_pc ..
  have hereK (k : Nat) (hk : k < 5) : (suffixState raw k).pc = ip (258582 + k) := by
    have start : raw.pc = ip 258582 := here.trans ((congrArg (· + 4) pc).trans (ip_succ _).symm)
    interval_cases k
    · exact start
    · change raw.pc + 4 = _; rw [start, ← ip_succ]
    · change raw.pc + 4 + 4 = _; rw [start, ← ip_succ, ← ip_succ]
    · change raw.pc + 4 + 4 + 4 = _; rw [start, ← ip_succ, ← ip_succ, ← ip_succ]
    · change raw.pc + 4 + 4 + 4 + 4 = _; rw [start, ← ip_succ, ← ip_succ, ← ip_succ, ← ip_succ]
  have limit : addr + 4 ≤ MEMORY_BYTES := by dsimp [addr, treeWord, MEMORY_BYTES]; omega
  have ok (j : Nat) (h : j = 2 ∨ j = 4) : accessValid (BitVec.ofNat 64 addr) j = true := by
    have mem : MEMORY_BYTES < 2 ^ 64 := by decide
    rcases h with rfl | rfl <;> simp [accessValid, rangeValid,
      show addr % 2 = 0 by dsimp [addr]; omega, show addr % 4 = 0 by dsimp [addr]; omega] <;> omega
  have a : raw.getReg .x12 + signExtend12 28 = BitVec.ofNat 64 addr := narrowPtr s n v regs
  have load : accessValid (raw.getReg .x12 + signExtend12 28) 2 = true := by rw [a]; exact ok _ (Or.inl rfl)
  have store : accessValid (raw.getReg .x12 + signExtend12 28) 4 = true := by rw [a]; exact ok _ (Or.inr rfl)
  apply execute_unit_steps (states := suffixState raw)
  intro k hk
  refine ⟨.base (narrowOps[k + 1]?.getD .EBREAK),
    fetch_at _ (258582 + k) _ (by omega) (hereK k hk) (hword ⟨k, hk⟩), ?_, ?_⟩
  · interval_cases k
    · change (if accessValid (raw.getReg .x12 + signExtend12 28) 2 then some _ else none) = _
      rw [load]; rfl
    · rfl
    · change (if accessValid (raw.getReg .x12 + signExtend12 28) 4 then some _ else none) = _
      rw [store]; rfl
    · rfl
    · rfl
  · interval_cases k <;> rfl

def hLane (s : MachineState) : OracleComp World MachineState :=
  (liftM (World.query (.inr (.inl (parentInput s 65536)))) : OracleComp World (BitVec 256)) >>= fun v =>
    pure (suffixState (parentWritten s 65536 v) 5)

def hPhase (s : MachineState) : OracleComp World MachineState :=
  hLane s >>= fun z => pure (copyOps.foldl execInstrBr z) >>= hard

theorem tw2 : wordAddress (treeWord (2 * 65535)) = wordAddress (T0 + 8 * 65535) := rfl
theorem tw1 : wordAddress (treeWord 65535) = wordAddress (T0 + 4 * 65535) := rfl

theorem hphase_runs (s0 : MachineState) (st : MachineState) (h : AtH st s0) :
    Step st (6 + (2 + 959270)) (13 + (2 + 3518246)) (1 + (0 + 365568)) (hPhase st)
      (fun t => ReadyX t 255 0 ∧ t.getReg .x8 = s0.getReg .x8) := by
  have lane : Step st 6 13 1 (hLane st)
      (fun z => ParentRegs z 65535 ∧ z.pc = ip 258587 ∧
        ∀ r : Reg, Reg.x10 ≠ r → Reg.x12 ≠ r → Reg.x7 ≠ r → z.getReg r = st.getReg r) := by
    refine ⟨fun fuel => ?_, fun z hz => ?_⟩
    · rw [show 6 + fuel = (5 + fuel) + 1 by omega,
        parent_call_at img st 65536 (5 + fuel) (by decide) h.regs (fetch_at st 258581 .ECALL (by decide) h.pc
          ecall258581)]
      simp only [hLane, bind_assoc, pure_bind]
      apply bind_congr_of_forall_mem_support
      intro v _
      rw [hSuffix v (by decide) h.regs h.pc fuel]
      simp only [bind_assoc, pure_bind, charge2]
    · simp only [hLane, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨v, _, rfl⟩ := hz
      refine ⟨narrowRegs st 65535 v h.regs, ?_, fun r a b c => ?_⟩
      · rw [suffixPC, show (parentWritten st 65536 v).pc = st.pc + 4 from written_pc .., h.pc]; decide +kernel
      · exact (suffixKeeps _ r a b c).trans (CommitGolfCandidate.writeBits_register st _ v r)
  refine (lane.bind (fun z hz => ?_))
  obtain ⟨zr, zpc, zk⟩ := hz
  have a0 := sim_absOf z
  refine (step_ops copyOps z (absOf z) 258587 a0 ⟨trivial, trivial, trivial⟩ rfl copycode (by decide) zpc).bind
    (fun y hy => ?_)
  obtain ⟨hsy, pcy⟩ := hy
  have g : ∀ r : Reg, (arun (absOf z) copyOps).get r =
      if r = .x26 then z.getReg .x12 else if r = .x25 then z.getReg .x10 else z.getReg r := by
    intro r
    simp only [arun, copyOps, List.foldl_cons, List.foldl_nil, astep, AS.get_set, absOf_get, se_c0]
    by_cases e26 : r = .x26
    · subst e26; simp
    · by_cases e25 : r = .x25
      · subst e25; simp
      · simp [e26, e25]
  have keep (r : Reg) (h1 : r ≠ .x26) (h2 : r ≠ .x25) : (arun (absOf z) copyOps).get r = z.getReg r := by
    rw [g, ite_eq_right h1, ite_eq_right h2]
  have hr := hard_runs y (arun (absOf z) copyOps) hsy pcy
    (by rw [g, ite_eq_right (by decide), ite_eq_left rfl, zr.source, tw2])
    (by rw [g, ite_eq_left rfl, zr.target, tw1])
    (by rw [keep _ (by decide) (by decide)]; exact zr.selector)
    (by rw [keep _ (by decide) (by decide)]; exact zr.size)
    (by rw [keep _ (by decide) (by decide)]; exact zr.primitive)
    (by rw [keep _ (by decide) (by decide), zr.heap]; rfl)
  refine hr.mono (fun t ⟨a', hst, kp, x10, x12, x18, pct⟩ => ?_)
  have reg (r : Reg) (h1 : r ∉ hardRegs) (h2 : r ≠ .x18) : t.getReg r = z.getReg r := by
    rw [hst.1 r, kp r h1 h2, keep r (ne_of_not_mem h1 (by decide)) (ne_of_not_mem h1 (by decide))]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [hst.1, x10]; rfl
  · rw [hst.1, x12]; rfl
  · rw [reg _ (by decide) (by decide)]; exact zr.selector
  · rw [reg _ (by decide) (by decide)]; exact zr.size
  · rw [reg _ (by decide) (by decide)]; exact zr.primitive
  · rw [reg _ (by decide) (by decide)]; exact zr.heap
  · rw [pct]; decide +kernel
  · rw [hst.1, x18, keep _ (by decide) (by decide)]; exact zr.heap
  · rw [reg _ (by decide) (by decide), zk _ (by decide) (by decide) (by decide)]; exact h.mask
  · rw [reg _ (by decide) (by decide), zk _ (by decide) (by decide) (by decide)]; exact h.out

/-! ### The whole upper phase -/

def upper9 (s : MachineState) : OracleComp World MachineState :=
  pure (R1bParents.C9Lead.setup s 5) >>= fun s0 =>
  traceC 7864319 8388607 s0 >>= fun a => (laneC a 524288 >>= t1C) >>= fun b =>
  traceC 458750 524287 b >>= fun c => (laneC c 65537 >>= hC) >>= fun d =>
  hPhase d >>= fun e => traceC 254 255 e >>= fun f => laneC f 1 >>= endC

theorem setup_step (s : MachineState) (pc : s.pc = 4180) (regs : ParentRegs s 8388607) :
    Step s 5 5 0 (pure (R1bParents.C9Lead.setup s 5)) (fun t => ReadyX t 8388607 524287 ∧ t.getReg .x8 = s.getReg .x8) := by
  refine ⟨fun fuel => ?_, fun t ht => ?_⟩
  · rw [R1bParents.C9Lead.setupRun s pc fuel]; simp only [pure_bind]
  · simp only [support_pure, Set.mem_singleton_iff] at ht
    subst ht
    have r := R1bParents.C9Lead.setupReady s pc regs
    exact ⟨⟨r.toParentRegs, r.pc, r.stop, r.mask⟩, rfl⟩

theorem upper_runs (s : MachineState) (pc : s.pc = 4180) (regs : ParentRegs s 8388607) :
    Step s 35172591 95994856 8688895 (upper9 s)
      (fun t => ParentRegs t 0 ∧ t.pc = 1052336 ∧ t.getReg .x8 = s.getReg .x8) := by
  refine Step.congr (n := 5 + (segSteps 8388607 7864319 + ((4 + (1 + (1 + (2 + 1)))) +
      (segSteps 524287 458750 + ((6 + (1 + (1 + 1))) + ((6 + (2 + 959270)) +
      (segSteps 255 254 + (6 + (1 + (1 + (1 + 1)))))))))))
    (c := 5 + ((segSteps 8388607 7864319 + 7 * 7864319) + ((11 + (1 + (1 + (2 + 1)))) +
      ((segSteps 524287 458750 + 7 * 458750) + ((13 + (1 + (1 + 1))) + ((13 + (2 + 3518246)) +
      ((segSteps 255 254 + 7 * 254) + (13 + (1 + (1 + (1 + 1)))))))))))
    (q := 0 + (7864319 + ((1 + (0 + (0 + (0 + 0)))) + (458750 + ((1 + (0 + (0 + 0))) + ((1 + (0 + 365568)) +
      (254 + (1 + (0 + (0 + (0 + 0)))))))))))
    ?_ (by decide) (by decide) (by decide)
  refine (setup_step s pc regs).bind (fun s0 h0 => ?_)
  obtain ⟨r0, x0⟩ := h0
  refine (seg_run 524287 (by decide) 7864319 8388607 s0 (by decide) (by decide) (by decide) (by decide)
    (by decide) r0).bind (fun a ha => ?_)
  obtain ⟨ra, xa⟩ := ha
  refine (node_t1 a ra).bind (fun b hb => ?_)
  obtain ⟨rb, xb⟩ := hb
  refine (seg_run 65536 (by decide) 458750 524287 b (by decide) (by decide) (by decide) (by decide)
    (by decide) rb).bind (fun c hc => ?_)
  obtain ⟨rc, xc⟩ := hc
  refine (node_h c rc).bind (fun d hd => ?_)
  refine (hphase_runs c d hd).bind (fun e he => ?_)
  obtain ⟨re, xe⟩ := he
  refine (seg_run 0 (by decide) 254 255 e (by decide) (by decide) (by decide) (by decide) (by decide) re).bind
    (fun f hf => ?_)
  obtain ⟨rf, xf⟩ := hf
  refine (node_end f rf).mono (fun t ⟨rt, pt, xt⟩ => ⟨rt, pt, ?_⟩)
  rw [xt, xf, xe, xc, xb, xa, x0]

end CommitGolfCandidate.C9
