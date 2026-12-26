import CommitGolfCandidate.C20B.ReferenceBits
import CommitGolfCandidate.C20B.FieldValues
import CommitGolfCandidate.C18.Codec

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def fastBits (fs : Fields) := fs.flatMap fun f => wordPart f.1 f.2
def slowBits (fs : Fields) := fs.flatMap fun f => restPart f.1 f.2

abbrev proofBase : Nat := 34359738368
def slowBase (fs : Fields) := proofBase + 8 * widths (· / 64) fs
def cursorAt (base : Nat) (bs : List Bool) := base + 8*(bs.length/64)
def remainder (bs : List Bool) := bs.drop (64*(bs.length/64))

/-- Only complete words are present in memory before the final store. -/
def Written (s : MachineState) (base : Nat) (bs : List Bool) : Prop :=
  ∀ k, k < bs.length / 64 → WordBits (wordAt s (base+8*k)) (bs.drop (64*k))

def Complete (s : MachineState) (base : Nat) (bs : List Bool) : Prop :=
  ∀ k, 64*k < bs.length → WordBits (wordAt s (base+8*k)) (bs.drop (64*k))

/-- Both streams after `fs`. The fast cursor `x15` lags the logical end of the full-word
stream by `lag` bytes: a record stores every field at a fixed offset from its start and
advances `x15` only once, in the record tail. -/
structure StreamsL (lag : Nat) (s : MachineState) (base : Nat) (fs : Fields) : Prop where
  fast : Written s proofBase (fastBits fs)
  slow : Written s base (slowBits fs)
  carry : WordBits (s.getReg .x24) (remainder (slowBits fs))
  cursor : Cursor (cursorAt proofBase (fastBits fs) - lag) (cursorAt base (slowBits fs))
    ((slowBits fs).length % 64) s

abbrev Streams := StreamsL 0

theorem fast_length (fs : Fields) : (fastBits fs).length = 64 * widths (· / 64) fs :=
  (sections fs).1

theorem fast_cursor (fs : Fields) : cursorAt proofBase (fastBits fs) = slowBase fs := by
  simp [cursorAt, fast_length, slowBase]

theorem Written.move {s t : MachineState} {a : Nat} {bs : List Bool}
    (h : Written s a bs) (eq : ∀ x, a ≤ x → x < cursorAt a bs → wordAt t x = wordAt s x) :
    Written t a bs := by
  intro k hk
  rw [eq _ (by omega) (by unfold cursorAt; omega)]
  exact h k hk

theorem flush_streams {s : MachineState} {fs : Fields}
    (h : Streams s (slowBase fs) fs) (bound : cursorAt (slowBase fs) (slowBits fs) < 2^64)
    {len : Nat} (reported : s.getReg .x25 = bv len) :
    Complete (seq s flush) proofBase (fastBits fs) ∧
    Complete (seq s flush) (slowBase fs) (slowBits fs) := by
  let b := cursorAt (slowBase fs) (slowBits fs)
  have mem := (flush_values h.cursor.slow reported).1
  have untouched (x : Nat) (hx : x < b) : wordAt (seq s flush) x = wordAt s x := by
    unfold wordAt MachineState.getMem
    rw [mem]
    exact memFar _ _ (address_ne (hx.trans bound) bound hx.ne)
  constructor
  · intro k hk
    rw [fast_length] at hk
    have lt : proofBase+8*k < slowBase fs := by unfold slowBase; omega
    rw [untouched _ (by unfold b cursorAt; omega)]
    exact h.fast k (by rw [fast_length]; omega)
  · intro k hk
    by_cases full : k < (slowBits fs).length/64
    · rw [untouched _ (by unfold b cursorAt; omega)]
      exact h.slow k full
    · have eq : k = (slowBits fs).length/64 := by omega
      rw [eq]
      have last : wordAt (seq s flush) b = s.getReg .x24 := by
        unfold wordAt MachineState.getMem
        rw [mem]
        exact MachineState.getMem_setMem_eq
      rw [show slowBase fs + 8*((slowBits fs).length/64) = b from rfl, last]
      exact h.carry

theorem Complete.byte {s : MachineState} {base : Nat} {bits : List Bool}
    (h : Complete s base bits) (al : base%8=0) (j : Nat) (hj : j < (bitsToBytes bits).length) :
    s.getByte (bv (base+j)) = (bitsToBytes bits)[j] := by
  simp only [bitsToBytes, List.length_map, List.length_range] at hj
  rw [byte_aligned _ _ _ al, carry_byte (h (j/8) (by omega)) _ (by omega), List.drop_drop]
  simp only [bitsToBytes, List.getElem_map, List.getElem_range]
  rw [show 64*(j/8)+8*(j%8)=8*j by omega]


/-- Equality with the trusted readout on two adjacent physical streams.
Only the reported bytes are observed, even when the last store was redundant. -/
theorem read_proof {e : Execution} {fs : Fields}
    (ok : Artifact.submission.openingSucceeded e = true)
    (size : (e.state.getReg .x11).toNat = (encodeFields fs).length)
    (a : Complete e.state proofBase (fastBits fs))
    (b : Complete e.state (slowBase fs) (slowBits fs)) :
    Artifact.submission.readProof e = encodeFields fs := by
  rw [Submission.readProof, ite_eq_left ok, size]
  change (List.range (bitsToBytes (fastBits fs) ++ bitsToBytes (slowBits fs)).length).map
    (fun j => e.state.getByte (bv (proofBase+j))) =
      bitsToBytes (fastBits fs) ++ bitsToBytes (slowBits fs)
  apply List.ext_getElem
  · simp
  intro j _ hj
  rw [List.getElem_map, List.getElem_range]
  by_cases small : j < (bitsToBytes (fastBits fs)).length
  · rw [List.getElem_append_left small]
    exact a.byte (by decide) j small
  · have ge := Nat.le_of_not_gt small
    rw [List.getElem_append_right ge]
    have start : slowBase fs = proofBase + (bitsToBytes (fastBits fs)).length := by
      simp only [bitsToBytes,List.length_map,List.length_range,fast_length,slowBase]
      omega
    rw [show proofBase+j = slowBase fs + (j-(bitsToBytes (fastBits fs)).length) by omega]
    exact b.byte (by unfold slowBase proofBase; omega) _ _

end C20B
