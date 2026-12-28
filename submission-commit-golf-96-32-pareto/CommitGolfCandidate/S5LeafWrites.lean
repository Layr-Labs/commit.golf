import CommitGolfCandidate.S5LeafMemory
import CommitGolfCandidate.S5Layout

namespace CommitGolfCandidate.S5Machine
open CommitGolfCandidate.Late
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

def msgAddr (i : Nat) := 4096 + 256*i
def rowAddr (i : Nat) := rowBase + 96*i
def contentAddr (i : Nat) := rowAddr i + 32*(i%2)
def padAddr (i : Nat) := rowAddr i + (if i%2 = 0 then 64 else 24)

def store (s : MachineState) (a : Nat) (w : Digest) :=
  writeBits s (BitVec.ofNat 64 a) w

theorem store_read (s : MachineState) (a : Nat) (w : Digest) : readBuffer (store s a w) a 32 = w := by
  have slice := read_serialized_slice (store s a w) w a 0 32 (by
    intro j hj
    simpa only [store, Nat.zero_add, BitVec.ofNat_add] using
      write_bits_byte s (BitVec.ofNat 64 a) w j (by omega) (by decide))
  exact slice.trans BitVec.extractLsb'_eq_self

theorem store_away (s : MachineState) (a : Nat) (w : Digest) (r n : Nat)
    (ha : a+32 ≤ 2^64) (hr : r+n ≤ 2^64) (disjoint : r+n ≤ a ∨ a+32 ≤ r) :
    readBuffer (store s a w) r n = readBuffer s r n :=
  write_bits_read_outside s w a r n ha hr disjoint

def compressAt (h : Compression) (s : MachineState) (src dst : Nat) :=
  store s dst (h (readBuffer s src 96))

end CommitGolfCandidate.S5Machine
