import CommitGolfCandidate.QuadOpeningCapEmit
import CommitGolfCandidate.QuadOpeningGeometry

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open QOpening (trapdoorBase proofBase)

/-- The record code's lower half: word 403 enters the chain (`jalr x0,88(x14)`), word 755 is the
record tail the chain returns to. -/
def lowerPC (level : Nat) : Word :=
  if level = 0 then BitVec.ofNat 64 (4096+4*403) else 0x1bcc

structure LowerCursor (state : MachineState) (index : Index) (ordinal level : Nat) : Prop where
  pc : state.pc = lowerPC level
  heap : state.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  node : state.getReg .x6 = BitVec.ofNat 64 (lowerNode index level)
  dest : state.getReg .x21 = BitVec.ofNat 64 (siblingDestination ordinal level)
  path : state.getReg .x14 = BitVec.ofNat 64 (blockPtr (recordBase ordinal))

/-- The chain serving record `ordinal`: its base's alignment over two. -/
def chainClass (ordinal : Nat) : Fin 4 := ⟨recordBase ordinal % 8 / 2, by omega⟩

def siblingPC (ordinal level : Nat) : Word := BitVec.ofNat 64 (4096+4*chainHead (chainClass ordinal) level)

structure ChainCursor (state : MachineState) (index : Index) (ordinal level : Nat) : Prop where
  pc : state.pc = siblingPC ordinal level
  heap : state.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  node : state.getReg .x6 = BitVec.ofNat 64 (lowerNode index level)
  dest : state.getReg .x21 = BitVec.ofNat 64 (recordBase ordinal)
  path : state.getReg .x14 = BitVec.ofNat 64 (blockPtr (recordBase ordinal))

def siblingBlock (level : Fin 10) (state : MachineState) : MachineState :=
  tailPrefix (bodyStateO (siblingOffset level.val) (siblingBig level.val) (headPrefix state 3)) level 1

theorem record_base_even (ordinal : Nat) : recordBase ordinal % 2 = 0 := by
  have base : QOpening.proofBase % 2 = 0 := by decide
  unfold recordBase recordBytes; omega

theorem record_base_class (ordinal : Nat) (level : Nat) :
    (2*(chainClass ordinal).val+siblingOffset level) % 8 = siblingDestination ordinal level % 8 := by
  have even := record_base_even ordinal
  unfold chainClass siblingDestination
  simp only
  omega

theorem record_class_mod (ordinal o : Nat) :
    (2*(chainClass ordinal).val+o) % 8 = (recordBase ordinal+o) % 8 := by
  have even := record_base_even ordinal
  unfold chainClass
  simp only
  omega

theorem sibling_address_aligned (index : Index) (level : Nat) : siblingAddress index level % 8 = 0 := by
  have base : trapdoorBase % 8 = 0 := by decide
  unfold siblingAddress; omega

/-- Cycles of chain level `level` of record `ordinal`. -/
def siblingCost (ordinal level : Nat) : Nat :=
  if level < 10 then 3+bodyCost (siblingBig level) (siblingDestination ordinal level)+1 else 0

theorem body_cost_mod (big : Bool) (T : Nat) : bodyCost big (T % 8) = bodyCost big T := by
  unfold bodyCost; simp [Nat.mod_mod]

structure SiblingTrace (state : MachineState) (index : Index) (ordinal : Nat) (level : Fin 10) : Prop where
  run : RunsOpeningBlock state (siblingBlock level state) (siblingCost ordinal level.val)
  next : ChainCursor (siblingBlock level state) index ordinal (level.val+1)
  bytes : ByteCopy state (siblingBlock level state) (siblingAddress index level.val)
    (siblingDestination ordinal level.val) (siblingWidth level.val)
  register : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x21 → reg ≠ .x31 → reg ≠ .x10 → reg ≠ .x11 →
    (siblingBlock level state).getReg reg = state.getReg reg
  input : ∀ address < proofBase,
    (siblingBlock level state).getMem (BitVec.ofNat 64 address) = state.getMem (BitVec.ofNat 64 address)

theorem execute_sibling (state : MachineState) (index : Index) (ordinal : Nat) (bounded : ordinal < LENGTH)
    (level : Fin 10) (cursor : ChainCursor state index ordinal level.val) :
    SiblingTrace state index ordinal level := by
  let b := chainClass ordinal
  let big := siblingBig level.val
  let prepared := headPrefix state 3
  let copied := bodyStateO (siblingOffset level.val) big prepared
  let done := siblingBlock level state
  have layout := chain_layout b level
  have head := sibling_head_post state
  have tail := sibling_tail_post copied level
  have ordinalFit := all_sibling_copies_fit index ordinal level.val bounded level.isLt
  have start : state.pc = BitVec.ofNat 64 (4096+4*chainHead b level) := cursor.pc
  have before : prepared.pc = BitVec.ofNat 64 (4096+4*(chainHead b level+3)) := by
    rw [head.1, start]
    change BitVec.ofNat 64 _+BitVec.ofNat 64 12 = _
    rw [← BitVec.ofNat_add]
    congr 1
  have srcReg : prepared.getReg .x7 = BitVec.ofNat 64 (siblingAddress index level.val) :=
    physical_sibling_source state index _ cursor.heap cursor.node
  have dstBase : prepared.getReg .x21 = BitVec.ofNat 64 (recordBase ordinal) :=
    (head.2.2.2 .x21 (by decide)).trans cursor.dest
  have dstReg : prepared.getReg .x21 + BitVec.ofNat 64 (siblingOffset level.val) =
      BitVec.ofNat 64 (siblingDestination ordinal level.val) := by
    rw [dstBase, ← BitVec.ofNat_add]; rfl
  have ram : MEMORY_BYTES < 2^64 := by decide
  have code : BodyAtO (siblingOffset level.val) (chainHead b level+3) big (siblingDestination ordinal level.val % 8) := by
    have c := chain_body_code b level
    rw [record_base_class] at c
    exact c
  have cost : chainHead b level+3+bodyCost big (siblingDestination ordinal level.val) = chainTail b level := by
    have l := layout.1
    rw [← body_cost_mod, ← record_base_class, body_cost_mod]
    exact l
  have small : bodyCost big (siblingDestination ordinal level.val) ≤ 21 := by
    unfold bodyCost; split_ifs <;> omega
  have body := body_doneO (siblingOffset level.val) big (chainHead b level+3) prepared (siblingAddress index level.val)
    (siblingDestination ordinal level.val) (by have := layout.2.1; have := layout.2.2; omega) before srcReg dstReg
    (by unfold siblingOffset; split <;> omega)
    (sibling_address_aligned index level.val) ordinalFit.2.1 (by omega) code
    (by rw [sibling_big_size]; exact ordinalFit.2.2.1) (by rw [sibling_big_size]; exact ordinalFit.2.2.2)
  have tailPC : copied.pc = BitVec.ofNat 64 (4096+4*chainTail b level) := by
    rw [body.pc, cost]
  have ranHead : RunsOpeningBlock state prepared 3 :=
    fun fuel coins => execute_sibling_head state b level start fuel coins
  have ranTail : RunsOpeningBlock copied done 1 :=
    fun fuel coins => execute_sibling_tail copied b level tailPC fuel coins
  have trace := (ranHead.next body.run).next ranTail
  have kept (reg : Reg) (a : reg ≠ .x6) (b' : reg ≠ .x7) (c : reg ≠ .x21) (d : reg ≠ .x31) (_e : reg ≠ .x10)
      (f : reg ≠ .x11) : done.getReg reg = state.getReg reg :=
    (tail.2.2.2 reg a).trans ((body.post.regs reg d f).trans (head.2.2.2 reg b'))
  refine ⟨?_, ⟨?_, (kept .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cursor.heap, ?_, ?_,
    (kept .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cursor.path⟩,
    ?_, kept, ?_⟩
  · have e : siblingCost ordinal level.val = 3+bodyCost big (siblingDestination ordinal level.val)+1 := by
      simp [siblingCost, level.isLt, big]
    rw [e]
    exact trace
  · have final : done.pc = BitVec.ofNat 64 (4096+4*(chainTail b level+1)) := by
      change (tailPrefix copied level 1).pc = _
      rw [tail.1, tailPC]
      change BitVec.ofNat 64 _+BitVec.ofNat 64 4 = _
      rw [← BitVec.ofNat_add]
      congr 1
    rw [final, layout.2.1]
    rfl
  · apply physical_sibling_parent
    exact (body.post.regs .x6 (by decide) (by decide)).trans
      ((head.2.2.2 .x6 (by decide)).trans cursor.node)
  · change (tailPrefix copied level 1).getReg .x21 = _
    rw [tail.2.2.2 .x21 (by decide), body.post.regs .x21 (by decide) (by decide), dstBase]
  · change ByteCopy state (tailPrefix copied level 1) _ _ _
    rw [← sibling_big_size]
    exact body.post.bytes.move head.2.1.symm tail.2.1
  · intro address below
    have above : proofBase+304 ≤ siblingDestination ordinal level.val := by
      unfold siblingDestination recordBase siblingOffset; split <;> omega
    have aligned : proofBase % 8 = 0 := by decide
    have stable := body.post.below (BitVec.ofNat 64 address) (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have : proofBase < 2^64 := (by decide); omega)]
      omega)
    have saved : done.mem = copied.mem := tail.2.1
    have reads : prepared.mem = state.mem := head.2.1
    change done.getMem _ = _
    simpa only [MachineState.getMem, saved, reads] using stable

end TwoPermutationPrototype.QuadOpening
