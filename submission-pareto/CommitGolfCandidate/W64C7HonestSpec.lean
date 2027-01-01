import CommitGolfCandidate.W64C7HonestBounds
import CommitGolfCandidate.W64C7HonestUnpackSpec

namespace CommitGolfCandidate.W64C7.Honest
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.Grouped (wordPC)
open GradedParent.C2.T
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open CommitGolfCandidate.W64C7
open CommitGolfCandidate.W64C7.Check
open CommitGolfCandidate.W64C7.CheckCode (cimg)
open CommitGolfCandidate.W64C7.CheckBits (STATE_BUF PROOF_BASE MEM_CAP)
open CommitGolfCandidate.W64C7.CheckUnpack (REC_BUF)
open CommitGolfCandidate.W64C7.CheckHard (OUT_BUF PAIR_BUF readBuf32)
open CommitGolfCandidate.W64C7.CheckCap (MARK_BUF NODE_BUF)
open CommitGolfCandidate.W64C7.CheckRec (SCRATCH_A SALT_BUF QUART_BUF QUART_BASE TAG_OFF_BASE
  INDICES_BASE VALUES_BASE C7Step readEntry readNonce2 entryWords)
open CommitGolfCandidate.W64C7.CheckCompose (level_setup_run climb_loop_run levelCallsSum)
open CommitGolfCandidate.W64C7.CheckRecord
def RecordLaw : Prop := ∀ (oracle : Oracle) (m : Message) (salts : TwoPermutationPrototype.Sampling.CompleteSaltTape) (s : MachineState) (posPtr idx : Nat) (pos : Index)
    (fuel : Nat)
    (hidx : idx < LENGTH)
    (hpc : s.pc = wordPC 494)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 TAG_OFF_BASE)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 SALT_BUF)
    (hx5 : s.getReg .x5 = 0)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 posPtr)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx - 40))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 QUART_BASE)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 REC_BUF)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hpos_mem : s.getMem (BitVec.ofNat 64 posPtr) = BitVec.ofNat 64 pos.val)
    (hpos_al : posPtr % 8 = 0) (hpos_fit : posPtr + 8 ≤ MEM_CAP)
    (hval : readEntry s (VALUES_BASE + 256 * idx) = m pos)
    (hqzero : ∀ j < 72, s.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0)
    (_ : HonestUnpack.Contents s (leaves oracle m salts) (tree oracle m salts) pos (salts pos)),
    let nonce := readNonce2 s REC_BUF
    let r1 := CheckRecord.pinnedFirstRow oracle.permutation pos (CheckRec.entryWords (m pos))
    let r2 := CheckRecord.pinnedSecondRow oracle.permutation pos nonce r1.2 (CheckRec.entryWords (m pos))
    let qNode := QUART_BASE + (pos.val / 4 ^^^ 1)
    ∃ (t : MachineState) (qPayload : BitVec 1024) (qReply : Block) (rows_c : List PublicRow)
      (steps cyc : Nat),
      t.pc = wordPC 240 ∧
      t.getReg .x6 = BitVec.ofNat 64 (256 + pos.val / 65536) ∧
      qPayload.extractLsb' (256 * (pos.val % 4)) 256 = CheckRecord.outputDigest r2.2 ∧
      GradedParent.C2.T.Rows.Path (CheckRec.C7Step rows_c) qNode 0 14
        (CheckRecord.quartetNode (pos.val / 4) qReply) (readBuf32 t OUT_BUF) ∧
      GradedParent.C2.T.Rows.Canonical (readBuf32 t OUT_BUF) ∧
      readBuf32 t OUT_BUF = tree oracle m salts (256 + pos.val / 65536) ∧
      (∀ j < 72, t.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0) ∧
      steps ≤ 7489 ∧ cyc ≤ 8636 ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
            r ≠ .x21 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64, (b < SCRATCH_A ∨ SCRATCH_A + 344 ≤ b) →
        (b < 12120 ∨ QUART_BUF + 200 ≤ b) →
        (b < VALUES_BASE + 256 * idx - 32 ∨ VALUES_BASE + 256 * idx + 168 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (steps + fuel) s false)) =
         ((rest.1.1.charge cyc 92,
           PublicRow.permutation r1.1 r1.2 :: PublicRow.permutation r2.1 r2.2 ::
           PublicRow.permutation (CheckRecord.quartetEncode qPayload) qReply :: (rows_c ++ rest.1.2)),
          92 + rest.2))

end CommitGolfCandidate.W64C7.Honest

namespace CommitGolfCandidate.W64C7.HonestUnpack
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.Sampling.Quartet
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckUnpack
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.CheckBits (natOfBits MEM_CAP)
open CommitGolfCandidate.W64C7.CheckCap (capNodeBits)
open CommitGolfCandidate.W64C7.OpenLaw (c7RecPrefixPhys)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def ParseLaw : Prop := ∀ (s t : MachineState) (recPtr : Nat)
    (leaves : DigestTape) (heap : Nat → BitVec 256) (pos : Index) (salt : BitVec 128)
    (ordered : List Index) (i : Nat) (hi : i < ordered.length) (hpos : pos = ordered[i])
    (hal : recPtr % 8 = 0) (hfit : recPtr + 488 ≤ MEM_CAP)
    (hrec : ∀ j < 488, s.getByte (BitVec.ofNat 64 (recPtr + j)) = (c7RecPrefixPhys leaves heap pos salt).getD j 0)
    (hbound : ∀ j, 2 ≤ j → j < 14 → (heap (((4194304 + pos.val / 4) / 2 ^ j) ^^^ 1)).toNat <
      2 ^ (192 + if j < 6 then 48 else tailW.getD (j - 6) 0))
    (hpre : ∀ p ∈ prePairs, t.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1)))
    (hqmap : ∀ p ∈ qmapPairs (pos.val % 4), t.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1)))
    (hbandA : ∀ p ∈ bandAPairs, t.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1)))
    (hbandB : ∀ p ∈ bandBPairs, t.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1)))
    (hd0 : t.getMem (BitVec.ofNat 64 (REC_BUF + 200)) = (s.getMem (BitVec.ofNat 64 (recPtr + 272)) <<< 16) >>> 16)
    (hd1 : t.getMem (BitVec.ofNat 64 (REC_BUF + 232)) = ((s.getMem (BitVec.ofNat 64 (recPtr + 272)) >>> 48) ||| (s.getMem (BitVec.ofNat 64 (recPtr + 280)) <<< 16)) <<< 16 >>> 16)
    (hd2 : t.getMem (BitVec.ofNat 64 (REC_BUF + 264)) = ((s.getMem (BitVec.ofNat 64 (recPtr + 280)) >>> 32) ||| (s.getMem (BitVec.ofNat 64 (recPtr + 288)) <<< 32)) <<< 16 >>> 16)
    (hd3 : t.getMem (BitVec.ofNat 64 (REC_BUF + 296)) = s.getMem (BitVec.ofNat 64 (recPtr + 288)) >>> 16)
    (htail : ∀ idx, idx < 8 →
          t.getMem (BitVec.ofNat 64 (REC_BUF + 304 + 32 * idx + 24)) =
            BitVec.ofNat 64 (natOfBits (capNodeBits (packBitsLE (c7StreamBits heap ordered)) (334 * i + tailOffset idx) (tailW.getD idx 0))))
    , Contents t leaves heap pos salt

end CommitGolfCandidate.W64C7.HonestUnpack
