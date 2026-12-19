import CommitGolfCandidate.PentaGroupedInvariant
import CommitGolfCandidate.TwoPermutationCommitSetup

namespace TwoPermutationPrototype.PentaGrouped
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Quad.Commit
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000

abbrev Key := BitVec 192

def keyOps : List Instr :=
  [.ADDI .x8 .x11 0, .ADDI .x9 .x12 0, .ADDI .x18 .x10 (-1088),
   .ADD .x20 .x10 .x18, .ADDI .x21 .x20 (-848), .ADD .x20 .x9 .x20,
   .LUI .x24 442369, .ADD .x24 .x9 .x24, .ADDI .x28 .x8 (-256),
   .ADDI .x5 .x0 2, .ADDI .x10 .x24 8, .ADDI .x11 .x0 24]

def readyOps : List Instr :=
  [.ADDI .x5 .x0 0, .ADDI .x11 .x0 200, .ADDI .x13 .x0 1, .ADDI .x10 .x18 1144,
   .ADDI .x1 .x18 (-32),
   .ADDI .x2 .x18 (-64),
   .ADDI .x3 .x18 (-96),
   .ADDI .x4 .x18 (-128),
   .ADDI .x6 .x18 (-368),
   .ADDI .x7 .x18 (-400),
   .ADDI .x19 .x18 (-432),
   .ADDI .x22 .x18 (-464),
   .ADDI .x23 .x18 (-496),
   .ADDI .x25 .x18 (-736),
   .ADDI .x26 .x18 (-768),
   .ADDI .x27 .x18 (-800),
   .ADDI .x29 .x18 (-832),
   .ADDI .x30 .x18 (-864)]

def keySetup (s : MachineState) := keyOps.foldl execInstrBr s
def keyWritten (s : MachineState) (k : BitVec 192) := writeBits (keySetup s) (wordAddress (keyWord + 1)) k
def keyReady (s : MachineState) (k : BitVec 192) := readyOps.foldl execInstrBr (keyWritten s k)

theorem key_run (s : MachineState) (pc : s.pc = 4096) (fuel : Nat) :
    execute image (12 + fuel) s true =
      (do let result ← execute image fuel (keySetup s) true
          return result.charge 12 0) := by
  unfold keySetup
  apply execute_unit_steps (states := fun i => (keyOps.take i).foldl execInstrBr s)
  intro i hi
  refine ⟨.base ((keyOps[i]?).getD .EBREAK), ?_, ?_, ?_⟩
  · apply fetch_decoded _ i (by omega)
    · interval_cases i <;>
        simp only [keyOps, List.take, List.foldl, execInstrBr, MachineState.setPC, pc] <;> rfl
    · interval_cases i <;> decide +kernel
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

theorem ready_run (s : MachineState) (pc : s.pc = 4148) (fuel : Nat) :
    execute image (18 + fuel) s true =
      (do let result ← execute image fuel (readyOps.foldl execInstrBr s) true
          return result.charge 18 0) := by
  apply execute_unit_steps (states := fun i => (readyOps.take i).foldl execInstrBr s)
  intro i hi
  refine ⟨.base ((readyOps[i]?).getD .EBREAK), ?_, ?_, ?_⟩
  · apply fetch_decoded _ (13 + i) (by omega)
    · interval_cases i <;>
        simp only [readyOps, List.take, List.foldl, execInstrBr, MachineState.setPC, pc] <;> rfl
    · interval_cases i <;> decide +kernel
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

structure KeyRegisters (s : MachineState) : Prop where
  out : s.getReg .x8 = 4294971392
  heap : s.getReg .x9 = 4294971424
  source : s.getReg .x18 = 3008
  stride : s.getReg .x21 = 6256
  leaves : s.getReg .x20 = wordAddress (cursor 0)
  key : s.getReg .x24 = wordAddress keyWord
  stop : s.getReg .x28 = wordAddress (msgWord N_loop)
  target : s.getReg .x10 = wordAddress (keyWord + 1)
  size : s.getReg .x11 = 24
  selector : s.getReg .x5 = 2

theorem key_registers (s : MachineState) (entry : CommitEntry s) : KeyRegisters (keySetup s) := by
  constructor <;>
    dsimp [keySetup, keyOps, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg]
  all_goals try simp only [show s.regs .x10 = 4096 from entry.message,
    show s.regs .x11 = 4294971392 from entry.commitment, show s.regs .x12 = 4294971424 from entry.heap]
  all_goals rfl

theorem key_pc (s : MachineState) (pc : s.pc = 4096) : (keySetup s).pc = 4144 := by
  change s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 = _
  rw [pc]; rfl

theorem key_draw (s : MachineState) (e : CommitEntry s) (fuel : Nat) :
    execute image (1 + fuel) (keySetup s) true =
      (do let k ← liftM ($ᵗ BitVec 192 : ProbComp (BitVec 192))
          let result ← execute image fuel (keyWritten s k) true
          return result.charge 4 0) := by
  have r := key_registers s e
  have pc' : (keySetup s).pc = BitVec.ofNat 64 (4096 + 4 * 12) := key_pc s e.pc
  have fetched := fetch_decoded (keySetup s) 12 (by decide) pc' .ECALL (by decide +kernel)
  have valid : randomArgumentsValid (keySetup s) = true := by
    rw [randomArgumentsValid, r.target, r.size]; decide
  have raw :
      execute image (1 + fuel) (keySetup s) true =
        (do let k ← liftM ($ᵗ BitVec (8 * ((keySetup s).getReg .x11).toNat) :
              ProbComp (BitVec (8 * ((keySetup s).getReg .x11).toNat)))
            let result ← execute image fuel
              (writeBits (keySetup s) ((keySetup s).getReg .x10) k) true
            return result.charge (1 + (((keySetup s).getReg .x11).toNat + 7) / 8) 0) := by
    rw [Nat.add_comm 1 fuel, execute, fetched]
    simp only [r.selector, valid]
    rfl
  rw [r.size, r.target] at raw
  exact raw

theorem prologue_run (s : MachineState) (e : CommitEntry s) (fuel : Nat) :
    execute image (31 + fuel) s true =
      (do let k ← liftM ($ᵗ BitVec 192 : ProbComp (BitVec 192))
          let result ← execute image fuel (keyReady s k) true
          return result.charge 34 0) := by
  rw [show 31 + fuel = 12 + (1 + (18 + fuel)) by omega, key_run s e.pc, key_draw s e]
  simp only [bind_assoc]
  apply bind_congr; intro k
  have wpc : (keyWritten s k).pc = 4148 := by
    rw [keyWritten, written_pc, key_pc s e.pc]; rfl
  rw [ready_run _ wpc]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro r
  cases r; simp [Execution.charge]; omega

private theorem ready_reg (t : MachineState) :
    (readyOps.foldl execInstrBr t).getReg .x10 = t.getReg .x18 + 1144 ∧
    (readyOps.foldl execInstrBr t).getReg .x5 = 0 ∧
    (readyOps.foldl execInstrBr t).getReg .x11 = 200 ∧
    (readyOps.foldl execInstrBr t).getReg .x13 = 1 ∧
    (readyOps.foldl execInstrBr t).pc = t.pc + 72 ∧
    ∀ reg ∈ [Reg.x8, .x9, .x20, .x24, .x28, .x18, .x21], (readyOps.foldl execInstrBr t).getReg reg = t.getReg reg := by
  refine ⟨?_, rfl, rfl, rfl, ?_, ?_⟩
  · rfl
  · change t.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 = _; bv_omega
  · intro reg member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem ready_pins (t : MachineState) (source : t.getReg .x18 = 3008) :
    Pinned (readyOps.foldl execInstrBr t) := by
  intro j
  fin_cases j
  · exact source
  · change t.getReg .x18 + signExtend12 4064#12 = 2976#64
    rw [source]
    decide
  · change t.getReg .x18 + signExtend12 4032#12 = 2944#64
    rw [source]
    decide
  · change t.getReg .x18 + signExtend12 4000#12 = 2912#64
    rw [source]
    decide
  · change t.getReg .x18 + signExtend12 3968#12 = 2880#64
    rw [source]
    decide
  · change t.getReg .x18 + signExtend12 3728#12 = 2640#64
    rw [source]
    decide
  · change t.getReg .x18 + signExtend12 3696#12 = 2608#64
    rw [source]
    decide
  · change t.getReg .x18 + signExtend12 3664#12 = 2576#64
    rw [source]
    decide
  · change t.getReg .x18 + signExtend12 3632#12 = 2544#64
    rw [source]
    decide
  · change t.getReg .x18 + signExtend12 3600#12 = 2512#64
    rw [source]
    decide
  · change t.getReg .x18 + signExtend12 3360#12 = 2272#64
    rw [source]
    decide
  · change t.getReg .x18 + signExtend12 3328#12 = 2240#64
    rw [source]
    decide
  · change t.getReg .x18 + signExtend12 3296#12 = 2208#64
    rw [source]
    decide
  · change t.getReg .x18 + signExtend12 3264#12 = 2176#64
    rw [source]
    decide
  · change t.getReg .x18 + signExtend12 3232#12 = 2144#64
    rw [source]
    decide

theorem ready_live (s : MachineState) (e : CommitEntry s) (k : BitVec 192) : Live (keyReady s k) 0 := by
  have r := key_registers s e
  have w (reg : Reg) : (keyWritten s k).getReg reg = (keySetup s).getReg reg := writeBits_register ..
  have wpc : (keyWritten s k).pc = 4148 := by rw [keyWritten, written_pc, key_pc s e.pc]; rfl
  obtain ⟨x10, x5, x11, x13, pc, keep⟩ := ready_reg (keyWritten s k)
  change (readyOps.foldl execInstrBr (keyWritten s k)).getReg _ = _ at x10
  refine ⟨⟨?_, ?_, ?_, x5, x11, x13, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [show keyReady s k = readyOps.foldl execInstrBr (keyWritten s k) from rfl, x10, w, r.source]; rfl
  · rw [show keyReady s k = readyOps.foldl execInstrBr (keyWritten s k) from rfl, keep .x20 (by simp), w, r.leaves]
  · rw [show keyReady s k = readyOps.foldl execInstrBr (keyWritten s k) from rfl, keep .x24 (by simp), w, r.key]
  · exact ready_pins _ ((w .x18).trans r.source)
  · rw [show keyReady s k = readyOps.foldl execInstrBr (keyWritten s k) from rfl, keep .x21 (by simp), w, r.stride]
  · rw [show keyReady s k = readyOps.foldl execInstrBr (keyWritten s k) from rfl, pc, wpc]; rfl
  · rw [show keyReady s k = readyOps.foldl execInstrBr (keyWritten s k) from rfl, keep .x28 (by simp), w, r.stop]
  · rw [show keyReady s k = readyOps.foldl execInstrBr (keyWritten s k) from rfl, keep .x8 (by simp), w, r.out]
  · rw [show keyReady s k = readyOps.foldl execInstrBr (keyWritten s k) from rfl, keep .x9 (by simp), w, r.heap]

end TwoPermutationPrototype.PentaGrouped
