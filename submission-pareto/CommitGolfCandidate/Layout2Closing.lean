import CommitGolfCandidate.Layout2Full
import CommitGolfCandidate.Layout2V2Bridge
import CommitGolfCandidate.Layout2Abstract
import CommitGolfCandidate.Layout2CapBridge
import CommitGolfCandidate.GroupedPhysicalBase
import CommitGolfCandidate.K3GRBridge
import CommitGolfCandidate.QuartetRVModel
import CommitGolfCandidate.TwoPermutationBindingLeaf
import CommitGolfCandidate.TwoPermutationRootBytes
import CommitGolfCandidate.K3CBDefs
import CommitGolfCandidate.Layout2CapRoundtrip
import CommitGolfCandidate.CapBHonest

namespace TwoPermutationPrototype.GroupedOpening.Layout2V2
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64
open TwoPermutationPrototype.GroupedOpening TwoPermutationPrototype.GroupedOpening.Layout2
open Sampling
open CommitGolfCandidate.Layout2 (convert encTables decTables)
open CommitGolfCandidate.Layout2CapStage (CapStage frontierDigests)
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2048

abbrev l2Enc := CommitGolfCandidate.Layout2.Quartet.encoder
abbrev l2bEnc := CommitGolfCandidate.Layout2.Cap.encoder
abbrev obEnc (p : Positions) (P : Proof) : Proof :=
  if p.card=128 ∧ (l2bEnc p P).length=72160 then (l2bEnc p P).take 72159 else l2bEnc p P

theorem end_seen (o : Oracle) (td : BitVec (8*actual.sizes.trapdoor)) (p : Positions) :
    Seen o (keyOf td) td p (passEnd o td p) p.card :=
  pass_end_facts o td p

theorem records_length (loaded pass : MachineState) (p : Positions) (k : Nat) :
    ((List.range k).flatMap (physRecord2 loaded pass p)).length=destOf k-proofBase := by
  induction k with
  | zero => simp [dest_zero]
  | succ k ih =>
    have step := dest_next k
    have lo := (dest_bound k).1
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton]
    simp only [physRecord2, List.length_map, List.length_range]
    omega

/-- The V2a record part (records and flush) of a position set has `534 k` bytes. -/
theorem prefix_length (loaded pass : MachineState) (p : Positions) :
    ((List.range p.card).flatMap (physRecord2 loaded pass p) ++ physFlush loaded p).length=534*p.card := by
  have lo := (dest_bound p.card).1
  have e := dest_end p.card
  rw [List.length_append, records_length]
  simp only [physFlush, List.length_map, List.length_range]
  omega

theorem cap_encoder_length (p : Positions) (P : Proof) : (l2bEnc p P).length=P.length := by
  simp [l2bEnc, CommitGolfCandidate.Layout2.Cap.encoder]

end TwoPermutationPrototype.GroupedOpening.Layout2V2
