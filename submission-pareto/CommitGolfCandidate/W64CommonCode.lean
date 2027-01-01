import CommitGolf.Artifact
import CommitGolfCandidate.GroupedImageBase

namespace CommitGolfCandidate.W64
open CommitGolf ArtifactEncoding CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.Grouped
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
attribute [local irreducible] ArtifactEncoding.decode

private def Same {n m : Nat} (lo hi off : Nat) (a : Packed n) (b : Packed m) : Prop :=
  ∀ i : Fin n, lo ≤ off + i.val → off + i.val < hi →
    ∀ h : i.val < m, a.get 32 i = b.get 32 ⟨i.val,h⟩

private theorem identical {lo hi off n : Nat} (a : Packed n) : Same lo hi off a a :=
  fun _ _ _ _ => rfl

private theorem beyond {lo hi off n m : Nat} {a : Packed n} {b : Packed m}
    (out : hi ≤ off) : Same lo hi off a b := by
  intro i _ stop
  omega

private theorem joined {lo hi off l n m : Nat} {a b : Packed l} {c : Packed n} {d : Packed m}
    (left : Same lo hi off a b) (right : Same lo hi (off+l) c d) :
    Same lo hi off (.join a c) (.join b d) := by
  intro i start stop bound
  by_cases small : i.val < l
  · rw [get_join_left 32 a c i small, get_join_left 32 b d ⟨i.val,bound⟩ small]
    exact left ⟨i.val,small⟩ start stop small
  · rw [get_join_right 32 a c i small, get_join_right 32 b d ⟨i.val,bound⟩ small]
    exact right ⟨i.val-l,by have := i.isLt; omega⟩ (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)

private theorem left_only {lo hi off l n m : Nat} {a : Packed l} {c : Packed n} {b : Packed m}
    (left : Same lo hi off a b) (out : hi ≤ off+l) : Same lo hi off (.join a c) b := by
  intro i start stop bound
  have small : i.val < l := by omega
  rw [get_join_left 32 a c i small]
  exact left ⟨i.val,small⟩ start stop bound

private instance {lo hi off n m : Nat} (a : Packed n) (b : Packed m) :
    Decidable (Same lo hi off a b) := by unfold Same; infer_instance

private theorem commitShared : Same 38 181038 0 Artifact.commitCode K1Artifact.commitCode :=
  joined (joined (joined (joined (joined (joined (joined (joined (joined (joined (joined (joined (by decide +kernel) (identical _)) (identical _)) (identical _)) (identical _)) (identical _)) (identical _)) (identical _)) (identical _)) (identical _)) (identical _)) (identical _)) (joined (joined (identical _) (joined (identical _) (joined (joined (joined (joined (joined (identical _) (joined (identical _) (joined (joined (by decide +kernel) (beyond (by decide))) (beyond (by decide))))) (beyond (by decide))) (beyond (by decide))) (beyond (by decide))) (beyond (by decide))))) (beyond (by decide)))

theorem commitWord_eq (i : Nat) (lo : 38 ≤ i) (hi : i < 181038) :
    Artifact.commitCode.get 32 ⟨i,by omega⟩ = K1Artifact.commitCode.get 32 ⟨i,by omega⟩ :=
  commitShared ⟨i,by omega⟩ (by simpa using lo) (by simpa using hi) (by dsimp;omega)


private theorem left_only_r {lo hi off l n m : Nat} {b : Packed m} {a : Packed l} {c : Packed n}
    (left : Same lo hi off b a) (out : hi ≤ off+l) : Same lo hi off b (.join a c) := by
  intro i start stop bound
  have small : i.val < l := by omega
  rw [get_join_left 32 a c ⟨i.val, bound⟩ small]
  exact left ⟨i.val, i.isLt⟩ start stop small

private theorem openingShared : Same 1 4098 0 Artifact.openingCode K1Artifact.openingCode := by
  unfold Artifact.openingCode K1Artifact.openingCode
  apply left_only _ (by decide)
  apply left_only _ (by decide)
  apply left_only_r _ (by decide)
  apply joined
  · unfold Artifact.openingCode_1_0 K1Artifact.openingCode_1_0
    exact joined (joined (joined (by decide +kernel) (identical _)) (identical _)) (identical _)
  · unfold Artifact.openingCode_1_1 K1Artifact.openingCode_1_1
    apply left_only _ (by decide)
    apply left_only _ (by decide)
    apply left_only _ (by decide)
    apply left_only_r _ (by decide)
    apply left_only_r _ (by decide)
    apply left_only_r _ (by decide)
    decide +kernel

theorem openingWord_eq (i : Nat) (lo : 1 ≤ i) (hi : i < 4098) :
    Artifact.openingCode.get 32 ⟨i,by omega⟩ = K1Artifact.openingCode.get 32 ⟨i,by omega⟩ :=
  openingShared ⟨i,by omega⟩ (by simpa using lo) (by simpa using hi) (by dsimp;omega)


theorem fetched {n : Nat} (im : Image) (a : Packed n) (hc : im.code = decode 32 a)
    (s : MachineState) (i : Nat) (hi : i<n) (fit : i<2^32) (pc : s.pc=wordPC i) :
    fetch im s = decodeInstruction (a.get 32 ⟨i,hi⟩) := by
  have addr : s.pc.toNat=4096+4*i := by rw [pc,wordPC,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have h : i < im.code.length := by rw [hc,length_decode];exact hi
  rw [fetch,addr,ite_eq_left (by omega),show (4096+4*i-4096)/4=i by omega,
    List.getElem?_eq_getElem h,← List.getD_eq_getElem _ _ h,hc,getD_decode _ _ _ hi]

theorem commitFetch_eq (s : MachineState) (i : Nat) (lo : 38 ≤ i) (hi : i<181038) (pc : s.pc=wordPC i) :
    fetch (Artifact.submission.image .commit) s = fetch image s := by
  rw [fetched (Artifact.submission.image .commit) Artifact.commitCode rfl _ i (by omega) (by omega) pc,
      fetched image K1Artifact.commitCode rfl _ i (by omega) (by omega) pc,
      commitWord_eq i lo hi]

theorem openingFetch_eq (s : MachineState) (i : Nat) (lo : 1 ≤ i) (hi : i<4098) (pc : s.pc=wordPC i) :
    fetch (Artifact.submission.image .opening) s = fetch (K1Artifact.submission.image .opening) s := by
  rw [fetched (Artifact.submission.image .opening) Artifact.openingCode rfl _ i (by omega) (by omega) pc,
      fetched (K1Artifact.submission.image .opening) K1Artifact.openingCode rfl _ i (by omega) (by omega) pc,
      openingWord_eq i lo hi]

end CommitGolfCandidate.W64
