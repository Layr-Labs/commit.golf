import CommitGolfCandidate.C19B.Semantics
import CommitGolfCandidate.C20B.Toggle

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
  ∀ off : Nat, off % 8 = 0 → off+8 ≤ 4026531840 →
    wordAt s (8589934592+off) = d.extractLsb' (8*off) 64

theorem stored_init (d : TD) (p : Positions) : Stored d (init d p) := by
  intro off al room
  apply word_eq_of_bytes
  intro j hj
  have byte := byte_aligned (init d p) (8589934592+off) j (by omega)
  rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.mul_zero, Nat.add_zero] at byte
  rw [← byte, extract_extract _ (by omega : 8*j+8 ≤ 64)]
  unfold init
  erw [initial_input_byte Artifact.submission .opening (d,p) _ (by omega)]
  have inside : Artifact.submission.layout.trapdoor ≤ 8589934592 + off + j ∧
      8589934592 + off + j < Artifact.submission.layout.trapdoor +
        (8 * Artifact.submission.sizes.trapdoor + 7)/8 := by
    change 8589934592 ≤ _ ∧ _ < 8589934592 + 4026531840
    omega
  simp only [inputByte, Submission.inputBuffers, List.find?_cons, fixedBuffer, inside,
    and_self, decide_true]
  rw [show 8589934592+off+j-Artifact.submission.layout.trapdoor=off+j by
    change 8589934592+off+j-8589934592=off+j
    omega, Nat.mul_add]

theorem Stored.read {d : TD} {s : MachineState} (h : Stored d s) (off n : Nat)
    (al : off%8=0) (room : off+n ≤ 4026531840) :
    readBuffer s (8589934592+off) n = d.extractLsb' (8*off) (8*n) := by
  apply read_serialized_slice
  intro j hj
  rw [byte_aligned _ _ _ (by omega), Nat.add_assoc, h _ (by omega) (by omega),
    extract_extract _ (by omega : 8*(j%8)+8 ≤ 64)]
  congr 1
  omega

theorem Stored.frame {s t : MachineState} {d : TD} (h : Stored d s)
    (same : ∀ x : Word, 8589934592 ≤ x.toNat → x.toNat < 17179869184 → t.mem x = s.mem x) :
    Stored d t := by
  intro off al room
  refine Eq.trans (same (bv (8589934592+off)) ?_ ?_) (h off al room)
  all_goals rw [bv, BitVec.toNat_ofNat]; omega

theorem Stored.digest {d : TD} {s : MachineState} (h : Stored d s) (i : Index) :
    readBuffer s (8589934592+digestAt i) 32 = leaves (sparse d) i := by
  rw [window]
  have hi : i.val < 16777216 := i.isLt
  exact h.read _ _ (by unfold digestAt pairAt; omega) (by unfold digestAt pairAt; omega)

theorem Stored.heap {d : TD} {s : MachineState} (h : Stored d s) (c : Compression)
    (n : Nat) (small : n < 524288) :
    readBuffer s (8589934592+32*n) 32 = nodes (sparse d) c n := by
  rw [nodes, ite_eq_left small]
  exact h.read _ _ (by omega) (by omega)

theorem Stored.feed {d : TD} {s : MachineState} (h : Stored d s) (i : Index) :
    wordAt s (8589934592+extraAt i) = (sparse d).lowWord i := by
  have hi : i.val < 16777216 := i.isLt
  exact h _ (by unfold extraAt pairAt; omega) (by unfold extraAt pairAt; omega)

theorem slot_address (i : Index) :
    8589934592+replyAt i+8*feedSlot i = 8589934592+digestAt i := by
  unfold feedSlot c3pEven replyAt digestAt
  split <;> omega

theorem Stored.inverse_input {d : TD} {s : MachineState} (h : Stored d s) (i : Index) :
    let addr := 8589934592+digestAt i
    readBuffer (s.setMem (bv addr) (wordAt s addr ^^^ (sparse d).lowWord i))
      (8589934592+replyAt i) 200 = raw (sparse d) i := by
  dsimp only
  have hi : i.val < 16777216 := i.isLt
  have al : replyAt i % 8 = 0 := by unfold replyAt pairAt; omega
  have hi' : replyAt i+200 ≤ 4026531840 := by unfold replyAt pairAt; omega
  rw [← slot_address]
  exact load_toggled_reply s (8589934592+replyAt i) i _ _ (by omega) (by omega)
    (h.read _ 200 al hi')

end C20B
