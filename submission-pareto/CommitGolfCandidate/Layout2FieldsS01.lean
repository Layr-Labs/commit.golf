import CommitGolfCandidate.Layout2FieldsA

/-! Layout 2 opener, part 2b: the band-B stream of phases 0 and 1. -/
namespace TwoPermutationPrototype.GroupedOpening.Layout2
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate Sampling
open CommitGolfCandidate.Layout2Phase (stride writerByte writerCarry streamRun streamStep tailA tailB dwordOf
  bandATails carryIn)
open CommitGolfCandidate.Layout2 (RecordFields BandBClean leBytes wordBytes newPhaseFixedBytes newPhaseBytes
  newPartialFlush newBlockBytes newProofBytes phaseStreamCount phaseStreamStart bandATailWord bandBStreamDword
  streamCarry bandBTailWord46 trapdoorRecordFields recordFieldsOf convert encTables newPhaseFixedBytes_salt
  newPhaseFixedBytes_mate0 newPhaseFixedBytes_mate1 newPhaseFixedBytes_mate2 newPhaseFixedBytes_sib0
  newPhaseFixedBytes_sib1 newPhaseFixedBytes_bandA0 newPhaseFixedBytes_bandA1 newPhaseFixedBytes_bandA2
  newPhaseFixedBytes_bandA3 newPhaseFixedBytes_bandATail0 newPhaseFixedBytes_bandATail1 newPhaseFixedBytes_bandATail2
  newPhaseFixedBytes_bandB_body newPhaseFixedBytes_length newPhaseBytes_length newPhaseBytes_stream_dword
  streamCarry_one streamCarry_step_lt streamCarry_step_gt streamCarry_step_eq streamCarry_flush_r1
  streamCarry_flush_r2 streamCarry_flush_r3)
open Opening (openingNodes)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem fields_stream_tails (p : Nat) (src : Nat → Byte) (c : Word) :
    streamRun p src c=[tailB src 0, tailB src 1, tailB src 2, tailB src 3, tailB src 4, tailB src 5, tailB src 6,
      tailB src 7].foldl streamStep (c, carryIn p, []) := rfl

set_option maxHeartbeats 4000000 in
/-- `stream_phase` for phase 0. -/
theorem fields_stream_phase0 (block : Nat → RecordFields) (src : Nat → Byte) (c : Word)
    (tails : ∀ b<8, tailB src b=bandBTailWord46 block (8*0+b))
    (carry : (0:Nat) ≠ 0 → c=streamCarry block (8*0)) :
    (streamRun 0 src c).2.2=(List.range (phaseStreamCount 0)).map (fun d => bandBStreamDword block (phaseStreamStart 0+d)) ∧
      (0<3 → (streamRun 0 src c).1=streamCarry block (8*(0+1))) := by
  rw [fields_stream_tails, tails 0 (by omega), tails 1 (by omega), tails 2 (by omega), tails 3 (by omega), tails 4 (by omega),
    tails 5 (by omega), tails 6 (by omega), tails 7 (by omega)]
  have g1 := streamCarry_step_gt block 1 (by decide)
  have g2 := streamCarry_step_gt block 2 (by decide)
  have l3 := streamCarry_step_lt block 3 (by decide)
  have g4 := streamCarry_step_gt block 4 (by decide)
  have g5 := streamCarry_step_gt block 5 (by decide)
  have g6 := streamCarry_step_gt block 6 (by decide)
  have l7 := streamCarry_step_lt block 7 (by decide)
  simp only [Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub, Nat.reduceAdd] at g1 g2 l3 g4 g5 g6 l7
  simp (config := {decide := true}) only [List.foldl_cons, List.foldl_nil, streamStep, carryIn, Nat.reduceMul,
    Nat.reduceAdd, Nat.reduceSub, ite_true, ite_false, List.nil_append, List.cons_append]
  rw [streamCarry_one, g1.1, g1.2, g2.1, g2.2, l3, g4.1, g4.2, g5.1, g5.2, g6.1, g6.2, l7]
  refine ⟨rfl, ?_⟩
  first | trivial | rfl | (intro _; rfl)

set_option maxHeartbeats 4000000 in
/-- `stream_phase` for phase 1. -/
theorem fields_stream_phase1 (block : Nat → RecordFields) (src : Nat → Byte) (c : Word)
    (tails : ∀ b<8, tailB src b=bandBTailWord46 block (8*1+b))
    (carry : (1:Nat) ≠ 0 → c=streamCarry block (8*1)) :
    (streamRun 1 src c).2.2=(List.range (phaseStreamCount 1)).map (fun d => bandBStreamDword block (phaseStreamStart 1+d)) ∧
      (1<3 → (streamRun 1 src c).1=streamCarry block (8*(1+1))) := by
  rw [fields_stream_tails, tails 0 (by omega), tails 1 (by omega), tails 2 (by omega), tails 3 (by omega), tails 4 (by omega),
    tails 5 (by omega), tails 6 (by omega), tails 7 (by omega)]
  have c8 := carry (by decide)
  have g8 := streamCarry_step_gt block 8 (by decide)
  have g9 := streamCarry_step_gt block 9 (by decide)
  have l10 := streamCarry_step_lt block 10 (by decide)
  have g11 := streamCarry_step_gt block 11 (by decide)
  have g12 := streamCarry_step_gt block 12 (by decide)
  have g13 := streamCarry_step_gt block 13 (by decide)
  have l14 := streamCarry_step_lt block 14 (by decide)
  have g15 := streamCarry_step_gt block 15 (by decide)
  simp only [Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub, Nat.reduceAdd] at c8 g8 g9 l10 g11 g12 g13 l14 g15
  simp (config := {decide := true}) only [List.foldl_cons, List.foldl_nil, streamStep, carryIn, Nat.reduceMul,
    Nat.reduceAdd, Nat.reduceSub, ite_true, ite_false, List.nil_append, List.cons_append]
  rw [c8, g8.1, g8.2, g9.1, g9.2, l10, g11.1, g11.2, g12.1, g12.2, g13.1, g13.2, l14, g15.1, g15.2]
  refine ⟨rfl, ?_⟩
  first | trivial | rfl | (intro _; rfl)

end TwoPermutationPrototype.GroupedOpening.Layout2
