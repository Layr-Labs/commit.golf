import CommitGolfCandidate.S5MaskMemory
import CommitGolfCandidate.MemoryCore
import CommitGolfCandidate.S5TreeFrame
namespace CommitGolfCandidate.S5Machine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
theorem read_word (s : MachineState) (a : Nat) (aligned : a%8=0) :
    readBuffer s a 8=s.getMem (BitVec.ofNat 64 a) := by
  have slice:=read_buffer_slice s a 32 0 8 (by decide)
  have word:=read_digest_word s a 0 aligned (by decide)
  simpa only [Nat.mul_zero,Nat.add_zero] using slice.symm.trans word

theorem read_after_store_outside (s : MachineState) (a : Nat) (v : Word) (b n : Nat)
    (aligned : a%8=0) (aFit : a+8≤2^64) (bFit : b+n≤2^64) (apart : b+n≤a ∨ a+8≤b) :
    readBuffer (s.setMem (BitVec.ofNat 64 a) v) b n=readBuffer s b n := by
  unfold readBuffer;congr 1
  apply Finset.sum_congr rfl;intro j hj
  have inRange:=Finset.mem_range.mp hj
  have wordNe : alignToDword (BitVec.ofNat 64 (b+j))≠BitVec.ofNat 64 a := by
    intro eq
    have pieces:=split_address (BitVec.ofNat 64 (b+j))
    rw [eq,byte_offset,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : b+j<2^64),←BitVec.ofNat_add] at pieces
    have num:=congrArg BitVec.toNat pieces
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a+(b+j)%8<2^64),Nat.mod_eq_of_lt (by omega : b+j<2^64)] at num
    omega
  simp only [MachineState.getByte,MachineState.getMem_setMem_ne wordNe]
end CommitGolfCandidate.S5Machine
