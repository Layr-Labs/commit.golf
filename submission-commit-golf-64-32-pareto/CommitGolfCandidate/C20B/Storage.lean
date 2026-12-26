import CommitGolfCandidate.C19B.Semantics
import CommitGolfCandidate.C20B.Memory

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- The opening ABI has one large little-endian bit vector. This invariant
relates the loaded region to that exact vector, including unused storage. -/
def Stored (d : TD) (s : MachineState) : Prop :=
  ∀ off : Nat, off % 8 = 0 → off+8 ≤ 12616466432 →
    wordAt s (4311744512+off) = d.extractLsb' (8*off) 64

theorem stored_init (d : TD) (p : Positions) : Stored d (init d p) := by
  intro off al room
  apply word_eq_of_bytes
  intro j hj
  have byte := byte_aligned (init d p) (4311744512+off) j (by omega)
  rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.mul_zero, Nat.add_zero] at byte
  rw [← byte, extract_extract _ (by omega : 8*j+8 ≤ 64)]
  unfold init
  erw [initial_input_byte Artifact.submission .opening (d,p) _ (by omega)]
  have inside : Artifact.submission.layout.trapdoor ≤ 4311744512 + off + j ∧
      4311744512 + off + j < Artifact.submission.layout.trapdoor +
        (8 * Artifact.submission.sizes.trapdoor + 7)/8 := by
    change 4311744512 ≤ _ ∧ _ < 4311744512 + 12616466432
    omega
  simp only [inputByte, Submission.inputBuffers, List.find?_cons, fixedBuffer, inside,
    and_self, decide_true]
  rw [show 4311744512+off+j-Artifact.submission.layout.trapdoor=off+j by
    change 4311744512+off+j-4311744512=off+j
    omega, Nat.mul_add]

theorem Stored.read {d : TD} {s : MachineState} (h : Stored d s) (off n : Nat)
    (al : off%8=0) (room : off+n ≤ 12616466432) :
    readBuffer s (4311744512+off) n = d.extractLsb' (8*off) (8*n) := by
  apply read_serialized_slice
  intro j hj
  rw [byte_aligned _ _ _ (by omega), Nat.add_assoc, h _ (by omega) (by omega),
    extract_extract _ (by omega : 8*(j%8)+8 ≤ 64)]
  congr 1
  omega

theorem Stored.frame {s t : MachineState} {d : TD} (h : Stored d s)
    (same : ∀ x : Word, 4311744512 ≤ x.toNat → x.toNat < 17179869184 → t.mem x = s.mem x) :
    Stored d t := by
  intro off al room
  refine Eq.trans (same (bv (4311744512+off)) ?_ ?_) (h off al room)
  all_goals rw [bv, BitVec.toNat_ofNat]; omega

theorem Stored.digest {d : TD} {s : MachineState} (h : Stored d s) (i : Index) :
    readBuffer s (4311744512+digestAt i) 32 = leaves (sparse d) i := by
  rw [leaves_window]
  have hi : i.val < 16777216 := i.isLt
  exact h.read _ _ (by unfold digestAt pairAt; omega) (by unfold digestAt pairAt; omega)

theorem Stored.heapAt {d : TD} {s : MachineState} (h : Stored d s) (c : Compression)
    (n : Nat) (small : n < 524288) (live : n < 131072 ∨ 262144 ≤ n) :
    readBuffer s (4311744512+nodeOff n) 32 = nodes (sparse d) c n := by
  rw [nodes, ite_eq_left ⟨small,live⟩]
  exact h.read _ _ (by unfold nodeOff; omega) (by unfold nodeOff; omega)

theorem Stored.heap {d : TD} {s : MachineState} (h : Stored d s) (c : Compression)
    (n : Nat) (small : n < 131072) :
    readBuffer s (4311744512+32*n) 32 = nodes (sparse d) c n := by
  rw [← nodeOff_low (show n < 262144 by omega)]
  exact h.heapAt c n (by omega) (by omega)

theorem Stored.feed {d : TD} {s : MachineState} (h : Stored d s) (i : Index) :
    wordAt s (4311744512+extraAt i) = (sparse d).lowWord i := by
  have hi : i.val < 16777216 := i.isLt
  exact h _ (by unfold extraAt pairAt; omega) (by unfold extraAt pairAt; omega)

theorem Stored.inverse_input {d : TD} {s : MachineState} (h : Stored d s) (i : Index) :
    readBuffer s (4311744512+replyAt i) 200 = raw (sparse d) i := by
  have hi : i.val < 16777216 := i.isLt
  have al : replyAt i % 8 = 0 := by unfold replyAt pairAt; omega
  have hi' : replyAt i+200 ≤ 12616466432 := by unfold replyAt pairAt; omega
  exact h.read _ 200 al hi'

end C20B
