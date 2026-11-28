import CommitGolfCandidate.S16UpperMemory
import CommitGolfCandidate.S16Exit
import CommitGolfCandidate.InputMemory
namespace CommitGolfCandidate.S16
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open RungA (Tape tdAddress)
set_option Elab.async false
set_option maxHeartbeats 500000
attribute [local irreducible] readBuffer execute
structure FusedTrapdoor (o : Oracle) (m : Message) (r : Tape) (td : Late.Trapdoor) : Prop where
  rows : ∀ i : Index,Late.slice td (RungA.finalRowAddress i.val) 96=RungA.finalRow o m r i
  salts : ∀ i : Index,Late.slice td (Late.sharedSaltAddr i.val) 24=R4.pairSalts r i
  slots : ∀ u : Slot,Late.slice td u.address 32=Upper.expected (Fusion.reference o m r) 22 0 u

def Final (o : Oracle) (m : Message) (r : Tape) (s : MachineState) :=
  readBuffer s 4294971392 32=Late.node (Fusion.reference o m r) top 0 ∧ FusedTrapdoor o m r (readBuffer s tdAddress 3355443200)

theorem sliceRead (s : MachineState) (a n : Nat) (lo : tdAddress≤a) (hi : a+n≤7650414624) :
    Late.slice (readBuffer s tdAddress 3355443200) a n=readBuffer s a n := by
  unfold Late.slice
  exact (read_buffer_slice s tdAddress 3355443200 (a-tdAddress) n (by dsimp [tdAddress] at *;omega)).trans
    (congrArg (fun x=>readBuffer s x n) (show tdAddress+(a-tdAddress)=a by omega))
private theorem byteEq (s : MachineState) (a : Nat) :
    s.getByte (Z a)=extractByte (s.getMem (Z (8*(a/8)))) (a%8) := by
  have same:=aligned_byte s (a/8) (a%8) (by omega)
  simpa only [Nat.div_add_mod a 8,Nat.div_eq_of_lt (Nat.mod_lt a (by decide : 0<8)),
    Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (Nat.mod_lt a (by decide : 0<8))] using same

theorem exitContents {o m r s} (cache : Upper.Memory o m r 22 0 s) (src : s.getReg .x7=Z Exit.rootSource)
    (dst : s.getReg .x9=Z Exit.rootDestination) : Final o m r (Exit.haltState (Exit.rootCopy s)) := by
  let t:=Exit.haltState (Exit.rootCopy s)
  have keep (a n : Nat) (lo : tdAddress≤a) (hi : a+n≤7650414624) :
      Late.slice (readBuffer t tdAddress 3355443200) a n=readBuffer s a n := by
    apply (sliceRead t a n lo hi).trans
    apply R4.readBuffer_congr;intro j hj
    have lower : tdAddress≤8*((a+j)/8):=by dsimp [tdAddress] at *;omega
    have q:=Exit.root_copy_away s src dst (Z (8*((a+j)/8)))
      (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 8*((a+j)/8)<2^64)];exact lower)
    rw [byteEq t,byteEq s];exact congrArg (fun w=>extractByte w ((a+j)%8)) q
  let root:=indexSlot (21:Fin 22) 0 (by decide)
  have real : Upper.done 22 0 root:=⟨indexSlot_real _,by decide,Or.inl (by decide)⟩
  have rootRead:=cache.slots root
  rw [Upper.expected,if_pos real] at rootRead
  refine ⟨(Exit.root_copy_contents s src dst).trans rootRead,⟨?_,?_,?_⟩⟩
  · intro i;apply Eq.trans _ (cache.rows i);apply keep <;> have b:i.val<16777216:=i.isLt
    all_goals dsimp [RungA.finalRowAddress,Late.rowBase,tdAddress];omega
  · intro i;apply Eq.trans _ (cache.salt i);apply keep <;> have b:i.val<16777216:=i.isLt
    all_goals dsimp [Late.sharedSaltAddr,Late.rowBase,tdAddress];omega
  · intro u;have ub:=bounds u;exact (keep _ _ ub.1 (by omega)).trans (cache.slots u)
end CommitGolfCandidate.S16
