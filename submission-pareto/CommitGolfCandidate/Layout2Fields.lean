import CommitGolfCandidate.Layout2FieldsS23

/-! Layout 2 opener, part 2: the machine's record area is Neon's V1 layout. On clean digests (band A bits
`240..255` and band B bits `238..255` zero, as on every honest heap), record `j`'s block
`writerByte (j%4) (srcAt j) (carryAt j)` is `newPhaseBytes (j%4)` of its 4-record block, the physical carry
`carryAt j` is `streamCarry` of the block, the flush is `newPartialFlush`, so `l2Proof = newProofBytes`, and with
Neon's `convert_enc_proofFromTrapdoor` the opener's proof is `convert encTables k` of today's proof. -/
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

/-! ### The band-B stream of a phase -/

private theorem or_zero (w : Word) : 0 ||| (w <<< 0)=w := by simp

set_option maxHeartbeats 4000000 in
/-- The stream of phase `p`: its emitted dwords are the block's stream dwords `phaseStreamStart p ..`, and the
physical carry it leaves is `streamCarry` (phases 0..2). -/
theorem stream_phase (p : Nat) (hp : p<4) (block : Nat → RecordFields) (src : Nat → Byte) (c : Word)
    (tails : ∀ b<8, tailB src b=bandBTailWord46 block (8*p+b))
    (carry : p ≠ 0 → c=streamCarry block (8*p)) :
    (streamRun p src c).2.2=(List.range (phaseStreamCount p)).map (fun d => bandBStreamDword block (phaseStreamStart p+d)) ∧
      (p<3 → (streamRun p src c).1=streamCarry block (8*(p+1))) := by
  interval_cases p
  · exact fields_stream_phase0 block src c tails carry
  · exact fields_stream_phase1 block src c tails carry
  · exact fields_stream_phase2 block src c tails carry
  · exact fields_stream_phase3 block src c tails carry

/-! ### One record -/

theorem ext_getD {l1 l2 : List Byte} (hl : l1.length=l2.length) (h : ∀ i<l1.length, l1[i]?.getD 0=l2[i]?.getD 0) :
    l1=l2 := by
  apply List.ext_getElem hl
  intro i h1 h2
  have e := h i h1
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at e
  simpa using e

/-- Record block and outgoing carry of phase `p` on clean fields. -/
theorem record_bridge (p : Nat) (hp : p<4) (block : Nat → RecordFields) (src : Nat → Byte) (c : Word)
    (agree : ∀ k<560, src k=fieldByte (block p) k)
    (cleanA : ∀ a : Fin 4, ((block p).bandA a).extractLsb' 240 16=0)
    (cleanB : ∀ b : Fin 8, ((block p).bandB b).extractLsb' 238 18=0)
    (carry : p ≠ 0 → c=streamCarry block (8*p)) :
    (List.range (stride p)).map (writerByte p src c)=newPhaseBytes p block ∧
      (p<3 → writerCarry p src c=streamCarry block (8*(p+1))) := by
  obtain ⟨hs, hc⟩ := stream_phase p hp block src c (tails_field block p src agree cleanB) carry
  refine ⟨?_, hc⟩
  have count : stride p=488+8*phaseStreamCount p := by
    unfold Layout2Phase.stride phaseStreamCount; split_ifs <;> omega
  apply ext_getD
  · rw [List.length_map, List.length_range, newPhaseBytes_length]; unfold Layout2Phase.stride; split_ifs <;> rfl
  · intro i hi
    rw [List.length_map, List.length_range] at hi
    rw [map_range_get _ _ _ hi]
    by_cases fixed : i<488
    · rw [fixed_byte p src c (block p) agree cleanA i fixed]
      unfold newPhaseBytes
      rw [List.getElem?_append_left (by rw [newPhaseFixedBytes_length]; exact fixed)]
    · have hd : (i-488)/8<phaseStreamCount p := by omega
      rw [writer_stream p src c i (by omega), hs, map_range_getD _ _ _ hd,
        slice_get (newPhaseBytes_stream_dword p block _ hd) i (by omega) (by omega), word_get _ _ (by omega)]
      exact ext_idx _ _ _ (by omega)

end TwoPermutationPrototype.GroupedOpening.Layout2
