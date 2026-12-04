import CommitGolfCandidate.QuadOpeningCopy
import CommitGolfCandidate.QuadOpeningCapSubtree

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open QOpening (capDigestAddress cap_digest_bounds proofBase markBase trapdoorBase)

theorem ByteCopy.move {before after before' after' : MachineState} {source dest count : Nat}
    (copy : ByteCopy before after source dest count) (start : before'.mem = before.mem)
    (finish : after'.mem = after.mem) :
    ByteCopy before' after' source dest count := by
  constructor
  · intro i inside
    simpa only [MachineState.getByte, MachineState.getMem, start, finish] using copy.copied i inside
  · intro address outside
    simpa only [MachineState.getByte, MachineState.getMem, start, finish] using copy.frame address outside

private theorem cap_shift_low (m : Nat) (small : m < 8) :
    BitVec.ofNat 64 m <<< (7 : BitVec 6).toNat + BitVec.ofNat 64 capTable =
      BitVec.ofNat 64 (blockPtr m) := by
  unfold capTable blockPtr tableWord
  interval_cases m <;> decide

theorem cap_path_register (state : MachineState) (dest : Nat) (fit : dest < 2^64)
    (target : state.getReg .x21 = BitVec.ofNat 64 dest)
    (table : state.getReg .x17 = BitVec.ofNat 64 capTable) :
    (capSource state).getReg .x14 = BitVec.ofNat 64 (blockPtr dest) := by
  rw [(cap_source_post state).2.2.2.1, low_bits _ dest fit target, table, cap_shift_low _ (Nat.mod_lt _ (by decide))]
  unfold blockPtr
  rw [Nat.mod_mod]

theorem emit_cap : EmitCap := by
  intro groups state node dest bounded position pc separate aligned fits
  let src := capDigestAddress node
  let setup := capSource state
  let copied := copyState .cap setup
  let after := capAdvance copied
  have initial := cap_source_post state
  have final := cap_advance_post copied
  have source : setup.getReg .x7 = BitVec.ofNat 64 src := by
    rw [initial.2.2.1, position.context.heap, position.nodeWord, BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 trapdoorBase + BitVec.ofNat 64 node * BitVec.ofNat 64 32 = _
    rw [← BitVec.ofNat_mul, Nat.mul_comm node, ← BitVec.ofNat_add]
    rfl
  have fit64 : dest < 2^64 := by unfold MEMORY_BYTES at fits; omega
  have destination := (initial.2.2.2.2 .x21 (by decide) (by decide)).trans position.destWord
  have pathReg : setup.getReg .x14 = BitVec.ofNat 64 (blockPtr dest) :=
    cap_path_register state dest fit64 position.destWord position.table
  have place : FieldInputs .cap setup src dest := by
    have ⟨sourceAlign, beforeProof⟩ := cap_digest_bounds _ bounded
    refine ⟨by rw [initial.1, pc]; rfl, source, destination, ?_, fits, ?_, aligned, fun _ => sourceAlign,
      fun _ _ => ?_⟩
    · have bound := beforeProof.trans separate
      change src+30 ≤ dest
      change src+32 ≤ dest at bound
      omega
    · change src%2=0
      change src%8=0 at sourceAlign
      omega
    · obtain ⟨B, j, word, small, lane, entry⟩ := block_hit .cap dest 0 aligned (by decide) (by decide)
      exact ⟨B, j, pathReg.trans word, small, by simpa using lane, entry⟩
  have finishPC : copied.pc = 0x1be0 := place.final_pc
  have setupRun : RunsOpeningBlock state setup 5 := fun fuel coins => execute_cap_source state pc fuel coins
  have advanceRun : RunsOpeningBlock copied after 1 := fun fuel coins => execute_cap_advance copied finishPC fuel coins
  have sameRegister (reg : Reg) (temp : reg ≠ .x7) (destReg : reg ≠ .x21) (scratch : reg ≠ .x31)
      (link : reg ≠ .x10) (eleven : reg ≠ .x11) (path : reg ≠ .x14) : after.getReg reg = state.getReg reg :=
    (final.2.2.2 reg destReg).trans
      ((copy_register .cap setup reg scratch (Or.inr link) eleven).trans (initial.2.2.2.2 reg temp path))
  have proofCopy : ByteCopy state after src dest 30 := place.bytes.move initial.2.1.symm final.2.1
  have cost : 5+siteCost .cap dest+1 = 6+cost30d dest := by
    simp only [siteCost, wideCost, cost30d, CopySite.narrow, CopySite.size, CopySite.direct]
    simp; omega
  refine ⟨after, cost ▸ (setupRun.next place.run).next advanceRun, ?_, ?_,
    proofCopy.cap_writes (fits.trans (by decide))⟩
  · rw [final.1, finishPC]
    rfl
  · refine ⟨?_, (sameRegister .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans position.nodeWord, ?_, ?_⟩
    · apply position.context.of_preserved
      · intro reg member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl <;> exact sameRegister _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · intro n _ inside
        have before : markDword n < proofBase := by
          have small := mark_dword_before_trapdoor n inside
          have heap : trapdoorBase ≤ proofBase := by decide
          omega
        have stable := place.words_before proofBase (markDword n) before separate (by decide)
        have saved : after.mem = copied.mem := final.2.1
        have reads : setup.mem = state.mem := initial.2.1
        apply marks_of_dword n (by omega)
        simpa only [MachineState.getMem, saved, reads] using stable
    · rw [final.2.2.1, copy_register .cap setup .x21 (by decide) (Or.inr (by decide)) (by decide), destination]
      exact (BitVec.ofNat_add (n := 64) dest 30).symm
    · exact (sameRegister .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans position.table

theorem cap_subtree (groups : List Nat) (state : MachineState) (node height dest : Nat)
    (span : QOpening.CapSpan node height) (position : CapPosition groups state node dest)
    (room : height ≤ 8) (pc : state.pc = chainPC 0) (separate : proofBase ≤ dest) (aligned : dest % 2 = 0)
    (fits : dest+30*(Sampling.capFrontierNodes groups node height).length ≤ MEMORY_BYTES) :
    ∃ after, RunsOpeningBlock state after (capSubtreeCycles groups node height dest) ∧
      Finished after ∧
      CapPosition groups after node (dest+30*(Sampling.capFrontierNodes groups node height).length) ∧
      CapWrites state after dest (Sampling.capFrontierNodes groups node height) :=
  execute_cap_subtree emit_cap groups state node height dest 0 (by omega) span position pc separate aligned fits

end TwoPermutationPrototype.QuadOpening
