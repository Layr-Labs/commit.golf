import CommitGolfCandidate.W64UpperMeaning
import CommitGolfCandidate.W64BlockEntry
import CommitGolfCandidate.W64GroupProgram

namespace CommitGolfCandidate.W64.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open Seg Straight
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

theorem word_site (i : Nat) (op : Instr) (h : i < 262068) (dec : Manifest.decodeBase (raw i) = some op)
    (s : MachineState) (pc : s.pc = wordPC i) : fetch Group.img s = some (.base op) := by
  have same := W64.fetched Group.img Artifact.commitCode rfl s i h (by omega) pc
  apply same.trans
  unfold raw Manifest.decodeBase at dec
  simp only [dite_eq_left h] at dec
  cases e : decodeInstruction (Artifact.commitCode.get 32 ⟨i, h⟩) with
  | none => simp [e] at dec
  | some v => cases v <;> simp_all

theorem entry_fetch (s : MachineState) (pc : s.pc = wordPC entryWord) :
    fetch Group.img s = some (.base (.JAL .x0 entryImm)) :=
  word_site entryWord _ (by decide) entry_site s pc

theorem entry_target : wordPC entryWord + signExtend21 entryImm = wordPC headWord := by
  decide +kernel

theorem base_cursor_row (s : MachineState) {n : Nat} (r : BaseRegs s) (cur : Cursor s n) :
    RowRegs s false n 0 :=
  { toBaseRegs := r
    source := cur.source
    target := cur.target
    selector := r.h0
    size := r.width
    primitive := r.kind
    counter := fun hf => by cases hf }

def passEndState (left : Nat) (s : MachineState) :=
  s.setPC (wordPC (if left = 1 then exitWord else headWord))

theorem edge_fetch_0 (s : MachineState) (pc : s.pc = wordPC (headWord + 6 * uWidth)) :
    fetch Group.img s = some (.base (.BEQ .x10 .x9 8)) :=
  word_site (headWord + 6 * uWidth) _ (by decide) edge_site_0 s pc

theorem edge_fetch_1 (s : MachineState) (pc : s.pc = wordPC (headWord + 6 * uWidth + 1)) :
    fetch Group.img s = some (.base (.JAL .x0 backImm)) :=
  word_site (headWord + 6 * uWidth + 1) _ (by decide) edge_site_1 s pc

end CommitGolfCandidate.W64.Upper
