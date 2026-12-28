import CommitGolfCandidate.C19B.Commit
import CommitGolfCandidate.C19B.Bytes
import CommitGolfCandidate.GradedReference.WriteMemory

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! The architectural memory below the physical limit, indexed by bit.
Addresses of reads and writes are still byte offsets. -/
abbrev Mem := Nat → Bool
def rd (m : Mem) (a w : Nat) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn fun j : Fin w => m (8*a+j.val))).cast (by simp)

def put {w : Nat} (m : Mem) (a : Nat) (v : BitVec w) : Mem :=
  fun k => if 8*a ≤ k ∧ k < 8*a+w then v.getLsbD (k-8*a) else m k

theorem bit_rd {w j : Nat} (m : Mem) (a : Nat) (h : j < w) :
    (rd m a w).getLsbD j = m (8*a+j) := by
  simp only [rd,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  simp [List.getD,h]

theorem slice {w l : Nat} (m : Mem) (a d : Nat) (h : 8*d+l ≤ w) :
    (rd m a w).extractLsb' (8*d) l = rd m (a+d) l := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb',decide_eq_true hj,Bool.true_and,bit_rd _ _ (by omega),bit_rd _ _ hj,
    show 8*a+(8*d+j)=8*(a+d)+j by omega]

theorem inside {w l : Nat} (m : Mem) {a b : Nat} (v : BitVec w)
    (lo : a ≤ b) (hi : 8*b+l ≤ 8*a+w) :
    rd (put m a v) b l = v.extractLsb' (8*(b-a)) l := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_rd _ _ hj,put,ite_eq_left (by omega),BitVec.getLsbD_extractLsb',
      decide_eq_true hj,Bool.true_and,show 8*b+j-8*a=8*(b-a)+j by omega]

@[simp] theorem selfRead {w : Nat} (m : Mem) (a : Nat) (v : BitVec w) : rd (put m a v) a w = v := by
  rw [inside _ _ le_rfl le_rfl];simp

theorem far {w l : Nat} (m : Mem) {a b : Nat} (v : BitVec w)
    (dis : 8*b+l ≤ 8*a ∨ 8*a+w ≤ 8*b) : rd (put m a v) b l = rd m b l := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_rd _ _ hj,put,ite_eq_right (by omega),bit_rd _ _ hj]

theorem concatRead (m : Mem) (a d w : Nat) :
    rd m a (w+8*d) = rd m (a+d) w ++ rd m a (8*d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_rd _ _ hj,BitVec.getLsbD_append]
  split
  · exact (bit_rd _ _ (by omega)).symm
  · rw [bit_rd _ _ (by omega),show 8*(a+d)+(j-8*d)=8*a+j by omega]

def view (s : MachineState) : Mem := fun k =>
  if k < 549755813888 then (mb s (k/8)).getLsbD (k%8) else false

theorem read_view (s : MachineState) (a n : Nat) (h : a+n ≤ 68719476736) :
    readBuffer s a n = rd (view s) a (8*n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e := congrArg (fun v : BitVec 8 => v.getLsbD (j%8))
    (GradedParent.read_buffer_byte s a n (j/8) (by omega))
  simp only [BitVec.getLsbD_extractLsb',decide_eq_true (show j%8<8 by omega),Bool.true_and,
    show 8*(j/8)+j%8=j by omega] at e
  rw [bit_rd _ _ hj,view,ite_eq_left (by omega),show (8*a+j)/8=a+j/8 by omega,
      show (8*a+j)%8=j%8 by omega]
  exact e

theorem write_view {w : Nat} (s : MachineState) (a : Word) (v : BitVec w)
    (hw : w%8=0) (bound : 8*a.toNat+w ≤ 549755813888) :
    view (writeBits s a v) = put (view s) a.toNat v := by
  funext k
  unfold put view mb
  by_cases hit : 8*a.toNat ≤ k ∧ k < 8*a.toNat+w
  · rw [ite_eq_left (by omega),ite_eq_left hit]
    have e : BitVec.ofNat 64 (k/8) = a + BitVec.ofNat 64 (k/8-a.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,two_pow_64];omega
    rw [e,GradedParent.write_bits_byte _ _ _ _ (by omega) (by rw [two_pow_64];omega),
      BitVec.getLsbD_extractLsb',decide_eq_true (show k%8<8 by omega),Bool.true_and,
      show 8*(k/8-a.toNat)+k%8 = k-8*a.toNat by omega]
  · rw [ite_eq_right hit]
    split
    · rw [GradedParent.write_bits_byte_outside]
      intro i hi e
      have h := congrArg BitVec.toNat e
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,two_pow_64] at h;omega
    · rfl

theorem view_word (s : MachineState) (k : Nat) (h : k < 549755813888) :
    view s k = (s.getMem (BitVec.ofNat 64 (k/64*8))).getLsbD (k%64) := by
  have t : k/8 < 18446744073709551616 := by omega
  rw [view,ite_eq_left h,mb,MachineState.getByte,align_ofNat t,byteOffset_ofNat t,
    show k/8-k/8%8=k/64*8 by omega,extractByte,BitVec.truncate,BitVec.getLsbD_setWidth,
    decide_eq_true (show k%8 < 8 by omega),Bool.true_and,BitVec.getLsbD_ushiftRight]
  simp [show k/8%8*8+k%8=k%64 by omega]

theorem load64 (s : MachineState) (a : Word) (al : a.toNat%8=0) (hi : a.toNat+8 ≤ 68719476736) :
    s.getMem a = rd (view s) a.toNat 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_rd _ _ hj,view_word _ _ (by omega),show (8*a.toNat+j)/64*8=a.toNat by omega,
    show (8*a.toNat+j)%64=j by omega,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem load16 (s : MachineState) (a : Word) (al : a.toNat%2=0) (hi : a.toNat+2 ≤ 68719476736) :
    s.getHalfword a = rd (view s) a.toNat 16 := by
  have t : a.toNat < 18446744073709551616 := by omega
  have eq := align_ofNat t
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_rd _ _ hj,view_word _ _ (by omega),MachineState.getHalfword,eq,byteOffset_mod,
    show (8*a.toNat+j)/64*8=a.toNat-a.toNat%8 by omega,extractHalfword,BitVec.truncate,
    BitVec.getLsbD_setWidth,decide_eq_true hj,Bool.true_and,BitVec.getLsbD_ushiftRight]
  simp [show a.toNat%8/2*16+j=(8*a.toNat+j)%64 by omega]

end C20A
