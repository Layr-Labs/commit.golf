import CommitGolfCandidate.S5TreeFrame
import CommitGolfCandidate.LateTreeMemory
set_option Elab.async false
set_option maxHeartbeats 600000
namespace CommitGolfCandidate.R5
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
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

private theorem mask238 (v : BitVec 256) :
    BitVec.ofNat 256 (v.toNat % 2^238)=(0#18 ++ v.extractLsb' 0 238) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_append,BitVec.toNat_zero,Nat.zero_shiftLeft,Nat.zero_or,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt v.toNat (by decide : 0<2^238)).trans (by decide : 2^238<2^256))

private theorem plain_pack (a b : BitVec 256) :
    Chained.pack (.inl (⟨0,by decide⟩,b++a))=(0#256 ++ b ++ a) := by
  apply BitVec.eq_of_toNat_eq
  rw [Chained.pack_value]
  change 2^512*0+(b++a).toNat=((0#256++b)++a).toNat
  rw [Nat.mul_zero,Nat.zero_add,BitVec.toNat_append b a,BitVec.toNat_append,BitVec.toNat_append,BitVec.toNat_zero,Nat.zero_shiftLeft,Nat.zero_or]

private theorem lowHash (H : Compression) (d : Nat) (small:d<8) (a b c : Digest) :
    S5Machine.nodeHash H d a b c=S4.retained S4.active (d+1) (H (S4.row d a b c)) := by
  interval_cases d
  · rfl
  · change BitVec.ofNat 256 ((H (Chained.pack (.inl (⟨0,by decide⟩,b++a)))).toNat%2^240)=
      (0#16++(H ((0 : Digest)++b++a)).extractLsb' 0 240)
    rw [plain_pack a b];exact mask _

  · change BitVec.ofNat 256 ((H (Chained.pack (.inl (⟨0,by decide⟩,b++a)))).toNat%2^240)=
      (0#16++(H ((0 : Digest)++b++a)).extractLsb' 0 240)
    rw [plain_pack a b];exact mask _

  · change BitVec.ofNat 256 ((H (Chained.pack (.inl (⟨0,by decide⟩,b++a)))).toNat%2^240)=
      (0#16++(H ((0 : Digest)++b++a)).extractLsb' 0 240)
    rw [plain_pack a b];exact mask _

  · change BitVec.ofNat 256 ((H (Chained.pack (.inl (⟨0,by decide⟩,b++a)))).toNat%2^240)=
      (0#16++(H ((0 : Digest)++b++a)).extractLsb' 0 240)
    rw [plain_pack a b];exact mask _

  · change BitVec.ofNat 256 ((H (Chained.pack (.inl (⟨0,by decide⟩,b++a)))).toNat%2^238)=
      (0#18++(H ((0 : Digest)++b++a)).extractLsb' 0 238)
    rw [plain_pack a b];exact mask238 _

  · change BitVec.ofNat 256 ((H (Chained.pack (.inl (⟨0,by decide⟩,b++a)))).toNat%2^238)=
      (0#18++(H ((0 : Digest)++b++a)).extractLsb' 0 238)
    rw [plain_pack a b];exact mask238 _

  · change BitVec.ofNat 256 ((H (Chained.pack (.inl (⟨0,by decide⟩,b++a)))).toNat%2^238)=
      (0#18++(H ((0 : Digest)++b++a)).extractLsb' 0 238)
    rw [plain_pack a b];exact mask238 _

private theorem tn (H : Compression) (base : Nat→Late.Digest) (h j : Nat) :
    Late.treeNode H base (h+1) j=(if j<levelCount (h+1) then S4.retained S4.active (h+1) (H
      (S4.row h (Late.treeNode H base h (S4.radix h*j)) (Late.treeNode H base h (S4.radix h*j+1))
         (Late.treeNode H base h (S4.radix h*j+2)))) else 0):=rfl

theorem low_node (H : Compression) (base : Nat→Digest) (h j : Nat) (bh:h≤8) :
    Late.treeNode H base h j=S5Machine.treeNode H base h j := by
  induction h generalizing j with
  | zero=>rfl
  | succ h ih=>
    rw [tn,S5Machine.treeNode]
    change (if j<Late.levelCount (h+1) then _ else _)=(if j<Late.levelCount (h+1) then _ else _)
    split
    · rw [lowHash H h (by omega)]
      simp only [ih _ (by omega)]
    · rfl

theorem gaps_at (s : MachineState) (g : Late.Gaps s) : S5Machine.gaps s := by
  intro h p k pad
  have late : Late.Padding h p k := ⟨pad.height, pad.within, pad.lane, pad.missing⟩
  have z := g h p k late
  rw [unused_eq] at z
  have high := read_buffer_slice s (S5Machine.unusedSlotAddr h p k) 32 8 24 (by omega)
  have low := read_buffer_slice s (S5Machine.unusedSlotAddr h p k) 32 0 8 (by omega)
  rw [z] at high low
  have zh : ((0 : BitVec 256).extractLsb' 64 192) = 0 := by decide
  have zl : ((0 : BitVec 256).extractLsb' 0 64) = 0 := by decide
  refine ⟨(zh.symm.trans high).symm, fun _ => (zl.symm.trans low).symm⟩

end CommitGolfCandidate.R5
