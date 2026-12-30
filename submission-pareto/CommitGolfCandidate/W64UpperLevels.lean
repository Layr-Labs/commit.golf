import CommitGolfCandidate.W64UpperPasses

namespace CommitGolfCandidate.W64.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Seg Straight
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 750000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode QuartetCommit.physicalHeap

structure Retains (heap : Nat → BitVec 256) (before : Memory) (k : Nat) (s : MachineState) : Prop where
  nodes : ∀ j, 2 ^ k ≤ j → j < 131072 → nodeDigest s j = heap j
  high : ∀ w, 537133572 ≤ w → w < 2 ^ 33 → memoryView s w = before w

def levels (_ : Nat) (s : MachineState) : Trace :=
  passes uTotal uGroups (s.setPC (wordPC headWord))

def finalState (o : Oracle) (_ : Nat) (s : MachineState) : MachineState :=
  fixedPasses o uTotal uGroups (s.setPC (wordPC headWord))

def stepTotal (_ : Nat) : Nat := 1 + passSteps uGroups
def callTotal (_ : Nat) : Nat := uGroups * uWidth

theorem totals : stepTotal 16 = 393240 ∧ callTotal 16 = 65535 := by decide +kernel

private theorem jumped_entry (s : MachineState) (r : BaseRegs s) (cur : Cursor s 65535) :
    PassEntry uTotal uGroups (s.setPC (wordPC headWord)) := by
  let t := s.setPC (wordPC headWord)
  have keep (q : Reg) : t.getReg q = s.getReg q := MachineState.getReg_setPC
  have base : BaseRegs t :=
    ⟨(keep _).trans r.h0, (keep _).trans r.width, (keep _).trans r.kind,
     (keep _).trans r.heap, (keep _).trans r.out, (keep _).trans r.mask⟩
  have c : Cursor t uTotal := ⟨(keep _).trans cur.source, (keep _).trans cur.target⟩
  exact ⟨base, rfl, c⟩

private theorem total_inv : uTotal = uGroups * uWidth := by decide

theorem run_all (_k : Nat) (s : MachineState) (_small : _k ≤ 16) (r : BaseRegs s)
    (cur : 0 < 16 → Cursor s (2 ^ 16 - 1)) (pc : s.pc = wordPC entryWord) :
    Runs Group.img s (levels 16 s) (stepTotal 16) (callTotal 16) := by
  have j := entry_run s pc
  have c65 : Cursor s 65535 := cur (by decide)
  have p := passes_run uTotal uGroups (s.setPC (wordPC headWord)) (le_refl _) total_inv (jumped_entry s r c65)
  have all := compose (next := passes uTotal uGroups) j (by
    intro v hit; simp only [support_pure, Set.mem_singleton_iff] at hit; subst v; exact p)
  simpa only [levels, stepTotal, callTotal, pure_bind, Nat.zero_add] using all

theorem post_all (_k : Nat) (s t : MachineState) (_small : _k ≤ 16) (r : BaseRegs s)
    (cur : 0 < 16 → Cursor s (2 ^ 16 - 1)) (_pc : s.pc = wordPC entryWord)
    (hit : t ∈ support (levels 16 s)) : BaseRegs t ∧ t.pc = wordPC 262057 := by
  have c65 : Cursor s 65535 := cur (by decide)
  obtain ⟨base, _, pt⟩ := passes_post uTotal uGroups (s.setPC (wordPC headWord)) t (le_refl _)
    total_inv (jumped_entry s r c65) hit
  exact ⟨base, pt⟩

theorem counted_all (o : Oracle) (_k : Nat) (s : MachineState) (_hi : _k ≤ 16) :
    o.run (levels 16 s) = pure (finalState o 16 s, callTotal 16) := by
  simpa only [levels, finalState, callTotal] using counted_passes o uTotal uGroups (s.setPC (wordPC headWord))

theorem content_all (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (before : Memory)
    (_k : Nat) (s : MachineState) (_small : _k ≤ 16) (r : BaseRegs s)
    (cur : 0 < 16 → Cursor s (2 ^ 16 - 1)) (_pc : s.pc = wordPC entryWord)
    (content : Retains (QuartetCommit.physicalHeap o msg salts) before 16 s) :
    Retains (QuartetCommit.physicalHeap o msg salts) before 0 (finalState o 16 s) := by
  have c65 : Cursor s 65535 := cur (by decide)
  let t := s.setPC (wordPC headWord)
  have m : LevelMem (QuartetCommit.physicalHeap o msg salts) before uTotal t := by
    refine ⟨?_, ?_⟩
    · intro j lo hi
      have eqm : t.mem = s.mem := rfl
      exact (read_buffer_memory_congr t s eqm _ _).trans (content.nodes j (by unfold uTotal at lo; omega) hi)
    · intro w lo hi
      exact content.high w lo hi
  have res := passes_content o msg salts before uTotal uGroups t (jumped_entry s r c65)
    (le_refl _) total_inv m
  exact ⟨fun j lo hi => res.nodes j (by change 1 ≤ j at lo; omega) hi, res.high⟩

end CommitGolfCandidate.W64.Upper
