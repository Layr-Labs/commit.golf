import CommitGolfCandidate.TwoPermutationPackedOpeningLowerRun

namespace TwoPermutationPrototype.PackedOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open Opening (OpeningLayout proofBase sortedIndex SameOpeningInput trapdoorBase)

/-- The class of a state's record base: `x21` modulo 8, halved. -/
def classOf (s : MachineState) : Fin 4 := ⟨(s.getReg .x21).toNat % 8 / 2, by omega⟩

def recordData (state : MachineState) :=
  compactLower (classOf (nonceBlock state)) (dispatchStep (classOf (nonceBlock state)) (nonceBlock state))

/-- Nonce setup and jump (4), dispatch (5) and the class's block. -/
def bodyCost (ordinal : Nat) : Nat :=
  if ordinal % 4 = 0 then 261 else if ordinal % 4 = 1 then 388 else if ordinal % 4 = 2 then 337 else 394

theorem class_record (s : MachineState) (ordinal : Nat) (bounded : ordinal < LENGTH)
    (dest : s.getReg .x21 = BitVec.ofNat 64 (recordBase ordinal)) :
    recordBase ordinal % 8 = 2*(classOf s).val := by
  have fit := record_fit ordinal bounded
  have pa : proofBase % 8 = 0 := by decide
  have even : recordBase ordinal % 2 = 0 := by unfold recordBase recordBytes; omega
  unfold classOf
  simp only [dest, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  omega

theorem body_cost (s : MachineState) (ordinal : Nat) (bounded : ordinal < LENGTH)
    (dest : s.getReg .x21 = BitVec.ofNat 64 (recordBase ordinal)) :
    4 + 5 + compactTotal (classOf s) = bodyCost ordinal := by
  have h := class_record s ordinal bounded dest
  have pa : proofBase % 8 = 0 := by decide
  have r8 : recordBase ordinal % 8 = (0 + 2 * (ordinal % 4)) % 8 := by
    unfold recordBase recordBytes; omega
  generalize classOf s = c at h
  have hc : c.val = recordBase ordinal % 8 / 2 := by omega
  rcases (show ordinal % 4 = 0 ∨ ordinal % 4 = 1 ∨ ordinal % 4 = 2 ∨ ordinal % 4 = 3 by omega) with h0 | h1 | h2 | h3
  · have e : c = ⟨0, by decide⟩ := Fin.ext (by simp only [hc]; omega)
    subst e
    simp only [bodyCost, h0]
    decide
  · have e : c = ⟨1, by decide⟩ := Fin.ext (by simp only [hc]; omega)
    subst e
    simp only [bodyCost, h1]
    decide
  · have e : c = ⟨2, by decide⟩ := Fin.ext (by simp only [hc]; omega)
    subst e
    simp only [bodyCost, h2]
    decide
  · have e : c = ⟨3, by decide⟩ := Fin.ext (by simp only [hc]; omega)
    subst e
    simp only [bodyCost, h3]
    decide

structure RecordData (state after : MachineState) (index : Index) (ordinal : Nat) : Prop where
  run : RunsOpeningBlock state after (bodyCost ordinal)
  cursor : LowerCursor after index ordinal 16
  register : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x21 → reg ≠ .x31 → reg ≠ .x1 → reg ≠ .x2 →
    after.getReg reg = state.getReg reg
  input : ∀ address < proofBase,
    after.getMem (BitVec.ofNat 64 address) = state.getMem (BitVec.ofNat 64 address)
  frame : ∀ address < 2^64, address < recordBase ordinal ∨ recordBase (ordinal+1) ≤ address →
    after.getByte (BitVec.ofNat 64 address) = state.getByte (BitVec.ofNat 64 address)
  nonce : ∀ byte < 16, after.getByte (BitVec.ofNat 64 (recordBase ordinal+byte)) =
    state.getByte (BitVec.ofNat 64 (nonceAddress index+byte))
  sibling : ∀ level < 16, ∀ byte < siblingWidth level,
    after.getByte (BitVec.ofNat 64 (siblingDestination ordinal level+byte)) =
      state.getByte (BitVec.ofNat 64 (siblingAddress index level+byte))

theorem execute_record_data (s : Submission) (layout : OpeningLayout s)
    (trapdoor : BitVec (8*s.sizes.trapdoor)) (positions : Positions)
    (state : MachineState) (ordinal : Nat) (present : ordinal < positions.card)
    (ready : RecordStart s trapdoor positions state ordinal) :
    RecordData state (recordData state) (sortedIndex positions ordinal present) ordinal := by
  let index := sortedIndex positions ordinal present
  let middle := nonceBlock state
  let final := recordData state
  have card : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have n := execute_ordinal_nonce s layout trapdoor positions state ordinal present ready
  have cls := class_record middle ordinal (by omega) n.next.dest
  obtain ⟨dRun, dStart, dReg, dMem⟩ := execute_dispatch (classOf middle) middle index ordinal (by omega) cls n.next
  obtain ⟨lowRun, lowNext, lowRegister, lowInput, lowFrame, lowNonce, lowFields⟩ :=
    execute_compact (classOf middle) (dispatchStep (classOf middle) middle) index ordinal (by omega) cls dStart
  have cost := body_cost middle ordinal (by omega) n.next.dest
  have m2 : (dispatchStep (classOf middle) middle).mem = state.mem := dMem.trans n.memory
  have same (address : BitVec 64) : (dispatchStep (classOf middle) middle).getByte address = state.getByte address := by
    simp only [MachineState.getByte, MachineState.getMem, m2]
  have sameW (address : BitVec 64) : (dispatchStep (classOf middle) middle).getMem address = state.getMem address := by
    simp only [MachineState.getMem, m2]
  have whole : RunsOpeningBlock state final (bodyCost ordinal) := by
    rw [← cost]
    exact (n.run.next dRun).next lowRun
  refine ⟨whole, lowNext,
    fun r a b c d e f => (lowRegister r a b c d e f).trans ((dReg r d).trans (n.register r a b)),
    fun address valid => (lowInput address valid).trans (sameW _), ?_, ?_, ?_⟩
  · intro address fit outside
    exact (lowFrame address fit outside).trans (same _)
  · intro byte inside
    exact (lowNonce byte inside).trans (same _)
  · intro level levelBound byte inside
    exact (lowFields level levelBound byte inside).trans (same _)

end TwoPermutationPrototype.PackedOpening
