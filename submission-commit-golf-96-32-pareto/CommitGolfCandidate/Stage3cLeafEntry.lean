import CommitGolfCandidate.Stage3cInitialize
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Registers the draw loop must hand to the leaf setup. -/
structure Saved (s : MachineState) : Prop where
  msg : s.getReg .x8 = 4096
  root : s.getReg .x9 = 4294971392
  td : s.getReg .x18 = 4294975488
  rows : s.getReg .x19 = 5905588224
  scratch : s.getReg .x24 = 7516200960
  spare : s.getReg .x27 = 0

private theorem header_saved (s : MachineState) (m : s.getReg .x10 = 4096)
    (r : s.getReg .x11 = 4294971392) (t : s.getReg .x12 = 4294975488)
    (z : s.getReg .x27 = 0) : Saved (initializeOps.foldl execInstrBr s) := by
  have m' : s.regs .x10 = 4096 := m
  have r' : s.regs .x11 = 4294971392 := r
  have t' : s.regs .x12 = 4294975488 := t
  have z' : s.regs .x27 = 0 := z
  constructor <;> simp [initializeOps, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, signExtend12, m', r', t', z'] <;> rfl

private theorem coin_keeps (p : Nat) (s : MachineState) (w : Draw40) (r : Reg)
    (a : Reg.x10 ≠ r) (b : Reg.x20 ≠ r) (c : Reg.x31 ≠ r) :
    (nextPair p s w).getReg r = s.getReg r := by
  have same := (random_registers s w).2.2 r a.symm c.symm
  unfold nextPair; split
  · simpa only [latchState, decrement, MachineState.getReg_setPC, execInstrBr,
      MachineState.getReg_setReg_ne _ _ _ _ b] using same
  · exact same

private theorem tape_keeps (ws : List Draw40) (p : Nat) (s : MachineState) (r : Reg)
    (a : Reg.x10 ≠ r) (b : Reg.x20 ≠ r) (c : Reg.x31 ≠ r) :
    (applyPairs p s ws).getReg r = s.getReg r := by
  induction ws generalizing p s with
  | nil => rfl
  | cons w ws ih => exact (ih (p + 1) (nextPair p s w)).trans (coin_keeps p s w r a b c)

private theorem with_mem_reg (s : MachineState) (M : Word → Word) (r : Reg) : (withMem s M).getReg r = s.getReg r := rfl

theorem sampled_saved (m : Message) (ws : List Draw40) : Saved (sampled m ws) := by
  obtain ⟨a,b,c,d,e,f⟩ := actual_fixed m (offsetOf ws)
  have k (r : Reg) : (prepared m (offsetOf ws)).getReg r = (actualStart m (offsetOf ws)).getReg r := with_mem_reg _ _ r
  constructor
  · exact (tape_keeps ws 0 _ _ (by decide) (by decide) (by decide)).trans ((k _).trans a)
  · exact (tape_keeps ws 0 _ _ (by decide) (by decide) (by decide)).trans ((k _).trans b)
  · exact (tape_keeps ws 0 _ _ (by decide) (by decide) (by decide)).trans ((k _).trans c)
  · exact (tape_keeps ws 0 _ _ (by decide) (by decide) (by decide)).trans ((k _).trans d)
  · exact (tape_keeps ws 0 _ _ (by decide) (by decide) (by decide)).trans ((k _).trans e)
  · exact (tape_keeps ws 0 _ _ (by decide) (by decide) (by decide)).trans ((k _).trans f)

/-- Fifteen instructions between the sampler and the first leaf (the last is a no-op).
The message, row, and node cursors sit 2048 bytes above their bases, so the leaf
immediates can use the signed 12-bit range. -/
def leafOps : List Instr :=
  [.ADDI .x5 .x0 0, .ADDI .x11 .x0 96, .ADDI .x13 .x0 0, .LUI .x6 1, .ADDI .x6 .x6 2048,
   .ADD .x21 .x8 .x6, .ADD .x22 .x19 .x6, .ADD .x23 .x18 .x6, .ADDI .x6 .x6 1024, .LUI .x25 1,
   .LUI .x26 1, .ADDI .x26 .x26 2944, .LUI .x20 196608, .ADD .x20 .x20 .x23, .ADDI .x0 .x0 0]

def prepareLeaves (s : MachineState) := leafOps.foldl execInstrBr s

private theorem leaf_header : ∀ i : Fin 15,
    decodeInstruction (atWord .commit ⟨4111 + i.val, by change 4111 + i.val < 12961; omega⟩) =
      some (.base (leafOps.get ⟨i.val, i.isLt⟩)) := by
  decide +kernel

theorem leaf_entry_run (s : MachineState) (pc : s.pc = pcAt 4111) (fuel : Nat) :
    execute commitImage (fuel + 15) s true =
      (do let r ← execute commitImage fuel (prepareLeaves s) true
          return r.charge 15 0) := by
  apply execute_linear .commit true leafOps 4111 s fuel pc
  · intro op member
    simp only [leafOps, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> intro s <;> exact ⟨rfl, rfl, rfl⟩
  · intro i hi
    change i < 15 at hi
    apply site (by change 4111 + i < 12961; omega)
    exact leaf_header ⟨i, hi⟩

/-- Cursor state at the first instruction of the 128-leaf tile. -/
structure AtLeaves (s : MachineState) : Prop where
  pc : s.pc = pcAt 4126
  mode : s.getReg .x5 = 0
  len : s.getReg .x11 = 96
  kind : s.getReg .x13 = 0
  msg : s.getReg .x8 = 4096
  root : s.getReg .x9 = 4294971392
  td : s.getReg .x18 = 4294975488
  rows : s.getReg .x19 = 5905588224
  scratch : s.getReg .x24 = 7516200960
  curMsg : s.getReg .x21 = 6144
  curRow : s.getReg .x22 = 5905590272
  curNode : s.getReg .x23 = 4294977536
  strideMsg : s.getReg .x25 = 4096
  strideRow : s.getReg .x26 = 2944
  tiles : s.getReg .x20 = 5100283904
  spare : s.getReg .x27 = 0
  stride3 : s.getReg .x6 = 3072

private theorem leaf_prepared (s : MachineState) (pc : s.pc = pcAt 4111) (v : Saved s) :
    AtLeaves (prepareLeaves s) := by
  have m : s.regs .x8 = 4096 := v.msg
  have r : s.regs .x9 = 4294971392 := v.root
  have t : s.regs .x18 = 4294975488 := v.td
  have rows : s.regs .x19 = 5905588224 := v.rows
  have scratch : s.regs .x24 = 7516200960 := v.scratch
  have spare : s.regs .x27 = 0 := v.spare
  constructor <;> simp [prepareLeaves, leafOps, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setPC, signExtend12, m, r, t, rows, scratch, spare,
    pc, pcAt] <;> rfl

theorem sampled_pc (m : Message) (ws : List Draw40) (len : ws.length = pairCount) :
    (sampled m ws).pc = pcAt 4111 := by
  have v := apply_pairs_invariant ws 0 (prepared m (offsetOf ws)) (ready m _) (by rw [len]; omega)
  rw [Nat.zero_add, len] at v
  exact v.pc.trans (by rw [if_neg (Nat.lt_irrefl _)])

theorem leaf_initial (m : Message) (ws : List Draw40) (len : ws.length = pairCount) :
    AtLeaves (prepareLeaves (sampled m ws)) :=
  leaf_prepared _ (sampled_pc m ws len) (sampled_saved m ws)

end CommitGolfCandidate.Chained.BinaryMachine
