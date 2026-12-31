import CommitGolfCandidate.RungCInterface
import CommitGolfCandidate.RungAReference
set_option Elab.async false
set_option maxHeartbeats 600000
namespace CommitGolfCandidate.RungC
open CommitGolf
open Late (Digest levelCount)
open S5Machine (treeNode nodeHash)
set_option exponentiation.threshold 800
theorem levelCount_eq (h : Nat) : Late.levelCount h = S5Machine.levelCount h := rfl
theorem nodeAddress_eq (h i : Nat) : Late.nodeAddress h i = S5Machine.nodeAddress h i := rfl
theorem saltAddress_eq (i : Nat) : Late.sharedSaltAddr i = S5Machine.saltAddress i := rfl
theorem unused_eq (h p k : Nat) : Late.unusedSlotAddr h p k = S5Machine.unusedSlotAddr h p k := rfl

private theorem mask (v : BitVec 256) :
    BitVec.ofNat 256 (v.toNat % 2^240)=(0#16 ++ v.extractLsb' 0 240) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_append,BitVec.toNat_zero,Nat.zero_shiftLeft,Nat.zero_or,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt v.toNat (by decide : 0<2^240)).trans (by decide : 2^240<2^256))

private theorem plain_pack (a b : BitVec 256) :
    Chained.pack (.inl (⟨0,by decide⟩,b++a))=(0#256 ++ b ++ a) := by
  apply BitVec.eq_of_toNat_eq
  rw [Chained.pack_value]
  change 2^512*0+(b++a).toNat=((0#256++b)++a).toNat
  rw [Nat.mul_zero,Nat.zero_add,BitVec.toNat_append b a,BitVec.toNat_append,BitVec.toNat_append,BitVec.toNat_zero,Nat.zero_shiftLeft,Nat.zero_or]

private theorem lowHash (H : Compression) (d : Nat) (small:d<3) (a b c : Digest) :
    S5Machine.nodeHash H d a b c=S4.retained S4.active (d+1) (H (S4.row d a b c)) := by
  interval_cases d
  · rfl
  all_goals
    change BitVec.ofNat 256 ((H (Chained.pack (.inl (⟨0,by decide⟩,b++a)))).toNat%2^240)=
      (0#16++(H ((0 : Digest)++b++a)).extractLsb' 0 240)
    rw [plain_pack a b];exact mask _

theorem low_node (H : Compression) (base : Nat→Digest) (h j : Nat) (bh:h<4) :
    Late.treeNode H base h j=S5Machine.treeNode H base h j := by
  induction h generalizing j with
  | zero=>rfl
  | succ h ih=>
    rw [RungA.tn,S5Machine.treeNode]
    change (if j<Late.levelCount (h+1) then _ else _)=(if j<Late.levelCount (h+1) then _ else _)
    split
    · rw [lowHash H h (by omega)]
      simp only [ih _ (by omega)]
    · rfl

theorem refNode (o : Oracle) (m : Message) (r : Tape) (h j : Nat) (b : h≤24) :
    Late.node (tree o m r) h j=S5Machine.treeNode o.compression (RungA.leafAt o m r) h j :=
  S5Machine.fixed_tree_node_all o.compression m (R4.pairSalts r) h j b

theorem honestDigest {o m r td} (f : FusedTrapdoor o m r td) (h j : Nat) (bh:h<4) :
    RungA.rebuildDigest o.compression td h j=Late.node (tree o m r) h j := by
  have base:=RungA.honestCalc o.compression td (RungA.leafAt o m r)
    (fun i=>(congrArg o.compression (f.rows i)).trans (RungA.leafAt_eq o m r i).symm) f.gaps h j (by omega)
  exact base.trans ((low_node o.compression _ h j (by omega)).trans (refNode o m r h j (by omega)).symm)
end CommitGolfCandidate.RungC
