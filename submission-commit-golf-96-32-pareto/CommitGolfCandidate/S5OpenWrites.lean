import CommitGolfCandidate.S5OpenMemory
import CommitGolfCandidate.LateModel

namespace CommitGolfCandidate.S5Machine.Open
open CommitGolfCandidate.Late (bytes)
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

def AddrOK (a n : Nat) := a%8=0 ∧ a+n≤MEMORY_BYTES

structure Copied (s t : MachineState) (src dst n : Nat) : Prop where
  outside : Outside s t dst (8*n)
  words : ∀ j<n, wordAt t (dst+8*j)=wordAt s (src+8*j)

private theorem aligned_read (s : MachineState) (a k : Nat) (align : a%8=0) :
    byteAt s (a+k) = extractByte (wordAt s (a+8*(k/8))) (k%8) := by
  rw [byte_word,show 8*((a+k)/8)=a+8*(k/8) by omega,show (a+k)%8=k%8 by omega]

theorem Copied.data {s t : MachineState} {src dst n : Nat} (copy : Copied s t src dst n)
    (sa : src%8=0) (da : dst%8=0) (k : Nat) (hi : k<8*n) :
    byteAt t (dst+k)=byteAt s (src+k) := by
  rw [aligned_read _ _ _ da,aligned_read _ _ _ sa,copy.words (k/8) (by omega)]

theorem copied_bytes {s t : MachineState} {src dst n : Nat} (copy : Copied s t src dst n)
    (sa : src%8=0) (da : dst%8=0) (v : BitVec (8*(8*n))) (read : readBuffer s src (8*n)=v) :
    Written s t dst (bytes (n:=8*n) v) := by
  have len : (bytes (n:=8*n) v).length=8*n := by simp only [bytes,List.length_ofFn]
  refine ⟨?_,?_⟩
  · rw [len];exact copy.outside
  · intro j hj
    have bounded : j<8*n := len ▸ hj
    exact (copy.data sa da j bounded).trans ((read_bytes s src (8*n) v read) j hj)

end CommitGolfCandidate.S5Machine.Open
