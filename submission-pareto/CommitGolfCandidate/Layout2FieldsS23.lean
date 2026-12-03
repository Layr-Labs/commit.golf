import CommitGolfCandidate.Layout2FieldsS01

/-! Layout 2 opener, part 2c: the band-B stream of phases 2 and 3. -/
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

set_option maxHeartbeats 4000000 in
/-- `stream_phase` for phase 2. -/
theorem fields_stream_phase2 (block : Nat → RecordFields) (src : Nat → Byte) (c : Word)
    (tails : ∀ b<8, tailB src b=bandBTailWord46 block (8*2+b))
    (carry : (2:Nat) ≠ 0 → c=streamCarry block (8*2)) :
    (streamRun 2 src c).2.2=(List.range (phaseStreamCount 2)).map (fun d => bandBStreamDword block (phaseStreamStart 2+d)) ∧
      (2<3 → (streamRun 2 src c).1=streamCarry block (8*(2+1))) := by
  rw [fields_stream_tails, tails 0 (by omega), tails 1 (by omega), tails 2 (by omega), tails 3 (by omega), tails 4 (by omega),
    tails 5 (by omega), tails 6 (by omega), tails 7 (by omega)]
  have c16 := carry (by decide)
  have g16 := streamCarry_step_gt block 16 (by decide)
  have l17 := streamCarry_step_lt block 17 (by decide)
  have g18 := streamCarry_step_gt block 18 (by decide)
  have g19 := streamCarry_step_gt block 19 (by decide)
  have g20 := streamCarry_step_gt block 20 (by decide)
  have l21 := streamCarry_step_lt block 21 (by decide)
  have g22 := streamCarry_step_gt block 22 (by decide)
  have g23 := streamCarry_step_gt block 23 (by decide)
  simp only [Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub, Nat.reduceAdd] at c16 g16 l17 g18 g19 g20 l21 g22 g23
  simp (config := {decide := true}) only [List.foldl_cons, List.foldl_nil, streamStep, carryIn, Nat.reduceMul,
    Nat.reduceAdd, Nat.reduceSub, ite_true, ite_false, List.nil_append, List.cons_append]
  rw [c16, g16.1, g16.2, l17, g18.1, g18.2, g19.1, g19.2, g20.1, g20.2, l21, g22.1, g22.2, g23.1, g23.2]
  refine ⟨rfl, ?_⟩
  first | trivial | rfl | (intro _; rfl)

set_option maxHeartbeats 4000000 in
/-- `stream_phase` for phase 3. -/
theorem fields_stream_phase3 (block : Nat → RecordFields) (src : Nat → Byte) (c : Word)
    (tails : ∀ b<8, tailB src b=bandBTailWord46 block (8*3+b))
    (carry : (3:Nat) ≠ 0 → c=streamCarry block (8*3)) :
    (streamRun 3 src c).2.2=(List.range (phaseStreamCount 3)).map (fun d => bandBStreamDword block (phaseStreamStart 3+d)) ∧
      (3<3 → (streamRun 3 src c).1=streamCarry block (8*(3+1))) := by
  rw [fields_stream_tails, tails 0 (by omega), tails 1 (by omega), tails 2 (by omega), tails 3 (by omega), tails 4 (by omega),
    tails 5 (by omega), tails 6 (by omega), tails 7 (by omega)]
  have c24 := carry (by decide)
  have l24 := streamCarry_step_lt block 24 (by decide)
  have g25 := streamCarry_step_gt block 25 (by decide)
  have g26 := streamCarry_step_gt block 26 (by decide)
  have g27 := streamCarry_step_gt block 27 (by decide)
  have l28 := streamCarry_step_lt block 28 (by decide)
  have g29 := streamCarry_step_gt block 29 (by decide)
  have g30 := streamCarry_step_gt block 30 (by decide)
  have e31 := streamCarry_step_eq block 31 (by decide)
  simp only [Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub, Nat.reduceAdd] at c24 l24 g25 g26 g27 l28 g29 g30 e31
  simp (config := {decide := true}) only [List.foldl_cons, List.foldl_nil, streamStep, carryIn, Nat.reduceMul,
    Nat.reduceAdd, Nat.reduceSub, ite_true, ite_false, List.nil_append, List.cons_append]
  rw [c24, l24, g25.1, g25.2, g26.1, g26.2, g27.1, g27.2, l28, g29.1, g29.2, g30.1, g30.2, e31.1]
  refine ⟨rfl, ?_⟩
  first | trivial | (intro h; contradiction) | (intro h; exact absurd h (by decide)) | (intro h; omega)

end TwoPermutationPrototype.GroupedOpening.Layout2
