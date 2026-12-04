import CommitGolfCandidate.QuadOpeningCapMoves
import CommitGolfCandidate.QuadOpeningCapWrites
import CommitGolfCandidate.QuadOpeningSchedule

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate TwoPermutationPrototype.Sampling
  RiscvZkvm.Rv64

open QOpening (CapSpan proofBase cap_span_node cap_span_children cap_frontier_nodes_small)

def EmitCap : Prop :=
  ∀ (groups : List Nat) (state : MachineState) (node dest : Nat),
    node < 512 → CapPosition groups state node dest →
    state.pc = 0x1c28 → proofBase ≤ dest → dest % 2 = 0 → dest+30 ≤ MEMORY_BYTES →
    ∃ after, RunsOpeningBlock state after (6+cost30d dest) ∧ after.pc = 0x1cb8 ∧
      CapPosition groups after node (dest+30) ∧ CapWrites state after dest [node]

private theorem lookup_block (k : Nat) (hk : k < 9) (groups : List Nat) (state : MachineState) (node height dest : Nat)
    (span : CapSpan node height) (position : CapPosition groups state node dest)
    (pc : state.pc = chainPC k) :
    let after := cursorVisitPrefix k state 4
    RunsOpeningBlock state after 4 ∧
    after.pc = (if capIsMarked groups node height then chainKnownPC k else 0x1c28) ∧
    CapPosition groups after node dest ∧ after.mem = state.mem := by
  obtain ⟨_, target, nextNode, nextDest, memory, context⟩ :=
    cap_lookup k hk state groups node height 0 false span position.context pc position.nodeWord
  refine ⟨fun fuel coins => (cap_lookup k hk state groups node height fuel coins span position.context pc
    position.nodeWord).1, target, ⟨context, nextNode.trans position.nodeWord, nextDest.trans position.destWord, ?_⟩, memory⟩
  exact (cap_lookup_x17 k state).trans position.table

private theorem walk_unmarked (emitCap : EmitCap) (k : Nat) (hk : k < 9) (groups : List Nat) (state : MachineState) (node height dest : Nat)
    (span : CapSpan node height) (position : CapPosition groups state node dest)
    (pc : state.pc = chainPC k) (mark : capIsMarked groups node height = false)
    (separate : proofBase ≤ dest) (aligned : dest % 2 = 0) (fits : dest+30 ≤ MEMORY_BYTES) :
    ∃ after, RunsOpeningBlock state after (10+cost30d dest) ∧ Finished after ∧
      CapPosition groups after node (dest+30) ∧ CapWrites state after dest [node] := by
  obtain ⟨lookup, branch, looked, stable⟩ := lookup_block k hk groups state node height dest span position pc
  have target : (cursorVisitPrefix k state 4).pc = 0x1c28 := by simpa [mark] using branch
  obtain ⟨after, emit, next, final, writes⟩ := emitCap groups _ node dest (cap_span_node node height span).2
    looked target separate aligned fits
  exact ⟨_, (show 4+(6+cost30d dest) = 10+cost30d dest by omega) ▸ lookup.next emit, Or.inl next, final,
    writes.move stable.symm rfl⟩

/-- The stackless cap cursor emits the recursively specified frontier in left-to-right order.
A subtree entered at lookup copy `k` (with room for its descents) finishes with the cursor on its
own root, and preserves memory outside the appended proof bytes. -/
theorem execute_cap_subtree (emitCap : EmitCap) (groups : List Nat) (state : MachineState) (node height dest : Nat)
    (k : Nat) (room : k + height ≤ 8)
    (span : CapSpan node height) (position : CapPosition groups state node dest)
    (pc : state.pc = chainPC k) (separate : proofBase ≤ dest) (aligned : dest % 2 = 0)
    (fits : dest + 30 * (capFrontierNodes groups node height).length ≤ MEMORY_BYTES) :
    ∃ after, RunsOpeningBlock state after (capSubtreeCycles groups node height dest) ∧
      Finished after ∧
      CapPosition groups after node (dest + 30 * (capFrontierNodes groups node height).length) ∧
      CapWrites state after dest (capFrontierNodes groups node height) := by
  induction height generalizing state node dest k with
  | zero =>
    have hk : k < 9 := by omega
    cases mark : capIsMarked groups node 0
    · have small : dest+30 ≤ MEMORY_BYTES := by simpa [capFrontierNodes, mark] using fits
      simpa [capSubtreeCycles, capFrontierNodes, mark] using
        walk_unmarked emitCap k hk groups state node 0 dest span position pc mark separate aligned small
    · obtain ⟨lookup, branch, looked, mem⟩ := lookup_block k hk groups state node 0 dest span position pc
      have target : (cursorVisitPrefix k state 4).pc = chainKnownPC k := by simpa [mark] using branch
      obtain ⟨prune, next, final, memAfter⟩ := cap_prune_step k hk groups _ node dest looked span target
      have bytes := cap_writes_empty state (cursorKnownPrefix k (cursorVisitPrefix k state 4) 1) dest (memAfter.trans mem)
      simpa [capFrontierNodes, capSubtreeCycles, mark] using
        (show ∃ after, RunsOpeningBlock state after 5 ∧ Finished after ∧
          CapPosition groups after node dest ∧ CapWrites state after dest [] from
            ⟨_, lookup.next prune, Or.inl next, final, bytes⟩)
  | succ height ih =>
    have hk : k < 9 := by omega
    cases mark : capIsMarked groups node (height+1)
    · have small : dest+30 ≤ MEMORY_BYTES := by simpa [capFrontierNodes, mark] using fits
      simpa [capSubtreeCycles, capFrontierNodes, mark] using
        walk_unmarked emitCap k hk groups state node (height+1) dest span position pc mark separate aligned small
    · let left := capFrontierNodes groups (2*node) height
      let right := capFrontierNodes groups (2*node+1) height
      let midway := dest + 30*left.length
      have allFits : dest + 30 * (left ++ right).length ≤ MEMORY_BYTES := by
        simpa [capFrontierNodes, mark, left, right] using fits
      have leftFits : dest + 30 * left.length ≤ MEMORY_BYTES := by
        simp only [List.length_append, Nat.mul_add] at allFits
        omega
      have rightFits : midway + 30 * right.length ≤ MEMORY_BYTES := by
        simp only [midway, List.length_append, Nat.mul_add] at *
        omega
      obtain ⟨lookup, branch, looked, mem⟩ := lookup_block k hk groups state node (height+1) dest span position pc
      have target : (cursorVisitPrefix k state 4).pc = chainKnownPC k := by simpa [mark] using branch
      obtain ⟨descend, leftPC, leftPos, memLeft⟩ := cap_descend_step k hk groups _ node height dest looked span target
      obtain ⟨leftSpan, rightSpan⟩ := cap_span_children node height span
      obtain ⟨leftEnd, ranLeft, leftDone, fromLeft, leftBytes⟩ :=
        ih _ (2*node) dest (k+1) (by omega) leftSpan leftPos leftPC separate aligned leftFits
      have positive := (cap_span_node node (height+1) span).1
      obtain ⟨rightStart, across, rightPC, rightPos, memRight⟩ := finish_left groups leftEnd node midway
        positive (cap_span_node _ _ leftSpan).2 fromLeft leftDone
      obtain ⟨rightEnd, ranRight, rightDone, fromRight, rightBytes⟩ :=
        ih _ (2*node+1) midway 0 (by omega) rightSpan rightPos rightPC (by unfold midway; omega)
          (by unfold midway; omega) rightFits
      obtain ⟨upEnd, up, finalPC, finalPos, memUp⟩ := finish_right groups rightEnd node
        (midway + 30*right.length) (cap_span_node _ _ rightSpan).2 fromRight rightDone
      have leftWrites : CapWrites state rightStart dest left :=
        leftBytes.move ((memLeft.trans mem).symm) memRight
      have rightWrites : CapWrites rightStart upEnd midway right :=
        rightBytes.move rfl memUp
      have bytes := leftWrites.join rightWrites separate
        (cap_frontier_nodes_small groups _ _ rightSpan) allFits
      have trace := ((((lookup.next descend).next ranLeft).next across).next ranRight).next up
      refine ⟨upEnd, ?_, Or.inr finalPC, ?_, ?_⟩
      · simp only [capSubtreeCycles, mark, ite_true]
        convert trace using 1
        simp only [midway, left]
        omega
      · simpa only [capFrontierNodes, mark, ite_true, List.length_append, Nat.mul_add,
          ← Nat.add_assoc, left, right, midway] using finalPos
      · simpa only [capFrontierNodes, mark, ite_true, left, right] using bytes

end TwoPermutationPrototype.QuadOpening
