import CommitGolfCandidate.QuadOpeningCapFlow

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate TwoPermutationPrototype.Sampling
  RiscvZkvm.Rv64 OracleComp

open QOpening (CapSpan markBase cap_span_is_leaf cap_span_node cap_span_is_internal nat_address_injective)

attribute [local simp] QOpening.getReg_setReg QOpening.getReg_setMem

@[local simp] private theorem moves_pc_set (state : MachineState) (pc : Word) :
    (state.setPC pc).pc = pc := rfl

@[local simp] private theorem moves_reg_zero (state : MachineState) : state.getReg .x0 = 0#64 := rfl

private theorem mem_setReg (state : MachineState) (reg : Reg) (value : Word) :
    (state.setReg reg value).mem = state.mem := by cases reg <;> rfl

attribute [local simp] mem_setReg

def RunsOpeningBlock (before after : MachineState) (cycles : Nat) : Prop :=
  ∀ fuel allowCoins, execute openingImage (cycles + fuel) before allowCoins =
    (do let result ← execute openingImage fuel after allowCoins
        return result.charge cycles 0)

attribute [local irreducible] execute

theorem RunsOpeningBlock.next {first middle last : MachineState} {a b : Nat}
    (head : RunsOpeningBlock first middle a) (tail : RunsOpeningBlock middle last b) :
    RunsOpeningBlock first last (a + b) := by
  intro fuel coins
  rw [Nat.add_assoc, head (b+fuel) coins, tail fuel coins]
  simp [Execution.charge, ← Nat.add_assoc]

/-- A block that charges `cycles` but may retire fewer instructions (a `mul` costs four
cycles in one step), so it hands `slack` unused fuel on to the rest of the run. -/
def RunsSlack (before after : MachineState) (cycles : Nat) : Prop :=
  ∃ slack, ∀ fuel allowCoins, execute openingImage (cycles + fuel) before allowCoins =
    (do let result ← execute openingImage (slack + fuel) after allowCoins
        return result.charge cycles 0)

theorem RunsOpeningBlock.slack {before after : MachineState} {cycles : Nat}
    (run : RunsOpeningBlock before after cycles) : RunsSlack before after cycles :=
  ⟨0, fun fuel coins => by rw [Nat.zero_add]; exact run fuel coins⟩

theorem RunsSlack.next {first middle last : MachineState} {a b : Nat}
    (head : RunsSlack first middle a) (tail : RunsSlack middle last b) :
    RunsSlack first last (a + b) := by
  obtain ⟨sa, h⟩ := head
  obtain ⟨sb, t⟩ := tail
  refine ⟨sa+sb, fun fuel coins => ?_⟩
  rw [Nat.add_assoc, h (b+fuel) coins, show sa+(b+fuel) = b+(sa+fuel) by omega, t (sa+fuel) coins,
    show sb+(sa+fuel) = sa+sb+fuel by omega]
  simp [Execution.charge, ← Nat.add_assoc]

theorem RunsSlack.nextExact {first middle last : MachineState} {a b : Nat}
    (head : RunsSlack first middle a) (tail : RunsOpeningBlock middle last b) :
    RunsSlack first last (a + b) := head.next tail.slack

theorem RunsOpeningBlock.nextSlack {first middle last : MachineState} {a b : Nat}
    (head : RunsOpeningBlock first middle a) (tail : RunsSlack middle last b) :
    RunsSlack first last (a + b) := head.slack.next tail

/-- The opener's path table address, held in `x17` from the setup on. -/
def capTable : Nat := 4096+4*943

/-- The emission block address for destination `dest`: `x14` while the cap cursor runs. -/
def capPath (dest : Nat) : Nat := capTable+128*(dest%8)

structure CapPosition (groups : List Nat) (state : MachineState) (node dest : Nat) : Prop where
  context : CapContext groups state
  nodeWord : state.getReg .x6 = BitVec.ofNat 64 node
  destWord : state.getReg .x21 = BitVec.ofNat 64 dest
  path : state.getReg .x14 = BitVec.ofNat 64 (capPath dest)

theorem context_memory {groups : List Nat} {before after : MachineState}
    (context : CapContext groups before)
    (register : ∀ r, r ∈ ([.x25,.x26,.x27,.x20] : List Reg) → after.getReg r = before.getReg r)
    (memory : after.mem = before.mem) : CapContext groups after :=
  context.of_preserved register (fun n _ _ => marks_of_mem memory n)

/-- A finished cap node: odd nodes wait at the climb loop, even nodes at the right step. -/
def Finished (state : MachineState) (node : Nat) : Prop :=
  state.pc = BitVec.ofNat 64 (4096+4*(if node % 2 = 1 then shiftWord else rightWord))

theorem node_parity_word (node : Nat) (bounded : node < 512) :
    (BitVec.ofNat 64 node &&& 1#64) = 0#64 ↔ node % 2 = 0 := by
  have lowBits : (BitVec.ofNat 64 node &&& 1#64) = BitVec.ofNat 64 (node % 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : node < 2 ^ 64)]
    have small : node % 2 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt small]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  rw [lowBits]
  constructor
  · exact nat_address_injective (left := node%2) (right := 0) (by omega) (by decide)
  · intro h
    rw [h]

theorem parent_word (parent : Nat) (bounded : 2 * parent + 1 < 512) :
    BitVec.ofNat 64 (2*parent+1) >>> 1 = BitVec.ofNat 64 parent := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 2*parent+1 < 2^64), Nat.mod_eq_of_lt (by omega : parent < 2^64)]
  omega

end TwoPermutationPrototype.QuadOpening
