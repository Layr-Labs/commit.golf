import CommitGolfCandidate.W64C7HonestBounds

namespace CommitGolfCandidate.W64C7.Honest
open TwoPermutationPrototype.Sampling (CompleteSaltTape)
open CommitGolfCandidate.W64C7.CheckLoop3
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedParent
open TwoPermutationPrototype.Grouped (wordPC)
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open CommitGolfCandidate.W64C7.Format CommitGolfCandidate.W64C7.FormatReal
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckRec
open CommitGolfCandidate.W64C7.CheckCompose CommitGolfCandidate.W64C7.CheckRecord
open CommitGolfCandidate.W64C7.CheckLoop CommitGolfCandidate.W64C7.CheckLoop2

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

open scoped Classical in
def LoopLaw : Prop := ∀ (oracle : Oracle) (m : Message) (salts : TwoPermutationPrototype.Sampling.CompleteSaltTape) (ordered : List Index) (rem : Nat),
    ∀ (s : MachineState) (idx recPtr streamBase startBit proofLen : Nat) (origX1 : Word)
      (positions : Nat → Index) (values : Nat → Entry) (streamBytes : List Byte) (fuel : Nat),
      1 ≤ rem → rem < 2 ^ 64 → idx + rem ≤ LENGTH →
      s.pc = wordPC 1306 →
      s.getReg .x1 = origX1 →
      s.getReg .x3 = BitVec.ofNat 64 TAG_OFF_BASE →
      s.getReg .x4 = BitVec.ofNat 64 SALT_BUF →
      s.getReg .x5 = 0 →
      s.getReg .x8 = BitVec.ofNat 64 (IND_B + 8 * idx) →
      s.getReg .x15 = BitVec.ofNat 64 PRF_B →
      s.getReg .x17 = BitVec.ofNat 64 proofLen →
      s.getReg .x18 = BitVec.ofNat 64 rem →
      s.getReg .x19 = BitVec.ofNat 64 (VAL_B + 256 * idx - 40) →
      s.getReg .x20 = BitVec.ofNat 64 QUART_BASE →
      s.getReg .x23 = BitVec.ofNat 64 OUT_BUF →
      s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF →
      s.getReg .x25 = BitVec.ofNat 64 NODE_BUF →
      s.getReg .x26 = BitVec.ofNat 64 MARK_BUF →
      (∀ j, idx ≤ j → j < idx + rem →
        s.getMem (BitVec.ofNat 64 (IND_B + 8 * j)) = BitVec.ofNat 64 (positions j).val ∧
        readEntry s (VAL_B + 256 * j) = values j) →
      s.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 recPtr →
      s.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase →
      s.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 startBit →
      PRF_B + proofLen = streamBase + streamBytes.length →
      (∀ k < streamBytes.length, s.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0) →
      recPtr % 8 = 0 → recPtr + 488 * rem ≤ MEM_CAP →
      (recPtr + 488 * rem ≤ REC_B ∨ REC_B + 560 ≤ recPtr) →
      (recPtr + 488 * rem ≤ STATE_BUF ∨ STATE_BUF + 32 ≤ recPtr) →
      STATE_BUF + 32 ≤ streamBase →
      VAL_B + 256 * LENGTH ≤ streamBase →
      (streamBase + streamBytes.length ≤ REC_B ∨ REC_B + 560 ≤ streamBase) →
      PRF_B + proofLen + 8 ≤ MEM_CAP →
      startBit + 334 * rem + 7 < 2 ^ 64 →
      startBit ≤ 8 * streamBytes.length →
      (∀ j < 72, s.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0) →
      (∀ g, 256 ≤ g → g < 512 →
        s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 0 ∨
        s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 1) →
      idx + rem ≤ ordered.length →
      startBit = 334 * idx →
      streamBytes = stream oracle m salts ordered →
      (∀ j, idx ≤ j → j < idx + rem → ∀ hj : j < ordered.length,
        positions j = ordered[j] ∧ values j = m (positions j)) →
      (∀ j, idx ≤ j → j < idx + rem → ∀ k < 488,
        s.getByte (BitVec.ofNat 64 (PRF_B + (488 * j + k))) =
          (recBytes oracle m salts (positions j)).getD k 0) →
      recPtr = PRF_B + 488 * idx →
      (∀ g, 256 ≤ g → g < 512 → s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) ≠ 0 →
        readBuf32 s (NODE_BUF + 32 * g) = tree oracle m salts g) →
      (startBit + 334 * rem ≤ 8 * streamBytes.length ∧
        ∃ (t : MachineState) (rows : List PublicRow) (cy : Nat),
          t.pc = wordPC 1828 ∧
          t.getReg .x1 = origX1 ∧
          t.getReg .x9 = s.getReg .x9 ∧
          t.getReg .x15 = BitVec.ofNat 64 PRF_B ∧
          t.getReg .x17 = BitVec.ofNat 64 proofLen ∧
          t.getReg .x25 = BitVec.ofNat 64 NODE_BUF ∧
          t.getReg .x26 = BitVec.ofNat 64 MARK_BUF ∧
          t.getReg .x27 = s.getReg .x27 ∧
          readBuf32 t 4294971392 = readBuf32 s 4294971392 ∧
          t.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 (recPtr + 488 * rem) ∧
          t.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase ∧
          t.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (startBit + 334 * rem) ∧
          (∀ k < streamBytes.length, t.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0) ∧
          (∀ g, 256 ≤ g → g < 512 →
            let hit := ∃ j, idx ≤ j ∧ j < idx + rem ∧ 256 + (positions j).val / 65536 = g
            t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) =
              (if hit then 1 else s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g))) ∧
            (¬ hit → readBuf32 t (NODE_BUF + 32 * g) = readBuf32 s (NODE_BUF + 32 * g)) ∧
            (s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) ≠ 0 →
              readBuf32 t (NODE_BUF + 32 * g) = readBuf32 s (NODE_BUF + 32 * g)) ∧
            (hit → s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 0 →
              GradedParent.C2.T.Rows.Canonical (readBuf32 t (NODE_BUF + 32 * g)))) ∧
          (∀ n, 1 ≤ n → n < 256 →
            readBuf32 t (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n)) ∧
          (∀ j, idx ≤ j → j < idx + rem →
            C7PartialOpening oracle (positions j) (values j)
              (readBuf32 t (NODE_BUF + 32 * (256 + (positions j).val / 65536))) rows) ∧
          (∀ g, 256 ≤ g → g < 512 → t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) ≠ 0 →
        readBuf32 t (NODE_BUF + 32 * g) = tree oracle m salts g) ∧
          cy ≤ LOOP_CYC_BOUND * rem ∧
          (∃ slack : Nat,
            let rest := checkEvaluation oracle (recordRows (execute cimg (fuel + slack) t false))
            checkEvaluation oracle (recordRows (execute cimg (LOOP_STEP_BOUND * rem + fuel) s false)) =
              ((rest.1.1.charge cy (92 * rem), rows ++ rest.1.2), 92 * rem + rest.2)))

end CommitGolfCandidate.W64C7.Honest
