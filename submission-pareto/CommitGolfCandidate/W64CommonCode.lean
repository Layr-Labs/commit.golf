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


/-- Regrouping a tree does not change the words it holds. -/
private theorem transfer {lo hi off n m p : Nat} {x : Packed n} {y : Packed m} {d : Packed p} (hn : n=m)
    (e : ∀ i (h : i<n) (h' : i<m), x.get 32 ⟨i,h⟩=y.get 32 ⟨i,h'⟩) (same : Same lo hi off y d) : Same lo hi off x d := by
  intro i start stop bound
  rw [e i.val i.isLt (by omega)]
  exact same ⟨i.val,by omega⟩ start stop bound

private theorem assoc_get {l m k : Nat} (a : Packed l) (b : Packed m) (c : Packed k) (i : Nat)
    (h : i<l+(m+k)) (h' : i<l+m+k) :
    (Packed.join a (.join b c)).get 32 ⟨i,h⟩=(Packed.join (.join a b) c).get 32 ⟨i,h'⟩ := by
  by_cases hl : i<l
  · rw [get_join_left 32 _ _ _ hl,get_join_left 32 _ _ _ (show i<l+m by omega),get_join_left 32 _ _ _ hl]
  · rw [get_join_right 32 _ _ _ hl]
    by_cases hm : i<l+m
    · rw [get_join_left 32 _ _ _ (show i-l<m by omega),get_join_left 32 _ _ _ hm,get_join_right 32 _ _ _ hl]
    · rw [get_join_right 32 _ _ _ (show ¬ i-l<m by omega),get_join_right 32 _ _ _ hm]
      congr 1;apply Fin.ext;simp only [Fin.val_mk];omega

private theorem assoc_right {lo hi off l m k p : Nat} {a : Packed l} {b : Packed m} {c : Packed k} {d : Packed p}
    (same : Same lo hi off (.join (.join a b) c) d) : Same lo hi off (.join a (.join b c)) d :=
  transfer (by omega) (assoc_get a b c) same

private theorem assoc_left {lo hi off l m k p : Nat} {a : Packed l} {b : Packed m} {c : Packed k} {d : Packed p}
    (same : Same lo hi off (.join a (.join b c)) d) : Same lo hi off (.join (.join a b) c) d :=
  transfer (by omega) (fun i h h' => (assoc_get a b c i h' h).symm) same

private theorem nested {lo hi off l r q p : Nat} {x : Packed l} {y : Packed r} {z : Packed q} {d : Packed p}
    (same : Same lo hi off (.join y z) d) (e : ∀ i (h : i<l) (h' : i<r), x.get 32 ⟨i,h⟩=y.get 32 ⟨i,h'⟩) (hn : l=r) :
    Same lo hi off (.join x z) d := by
  apply transfer (by omega) _ same
  intro i h h'
  by_cases hl : i<l
  · rw [get_join_left 32 _ _ _ hl,get_join_left 32 _ _ _ (show i<r by omega)];exact e i hl _
  · rw [get_join_right 32 _ _ _ hl,get_join_right 32 _ _ _ (show ¬ i<r by omega)];congr 1;apply Fin.ext;simp only [Fin.val_mk];omega

private theorem openingShared : Same 1 12329 0 Artifact.openingCode K1Artifact.openingCode := by
  unfold Artifact.openingCode K1Artifact.openingCode
  apply nested (y:=.join (.join Artifact.openingCode_1_0 Artifact.openingCode_1_1) Artifact.openingCode_1_2) _
    (fun i h h' => assoc_get _ _ _ i h h') rfl
  apply assoc_left
  apply joined
  · unfold Artifact.openingCode_1_0 Artifact.openingCode_1_1 K1Artifact.openingCode_1_0 K1Artifact.openingCode_1_1
    exact joined (joined (joined (joined (joined (by decide +kernel) (identical _)) (identical _)) (identical _)) (identical _))
      (identical _)
  · unfold Artifact.openingCode_1_3 K1Artifact.openingCode_1_3
    exact joined (identical _) (left_only (left_only (left_only (left_only (by decide +kernel) (by decide)) (by decide)) (by decide)) (by decide))

theorem openingWord_eq (i : Nat) (lo : 1 ≤ i) (hi : i < 12329) :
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

theorem openingFetch_eq (s : MachineState) (i : Nat) (lo : 1 ≤ i) (hi : i<12329) (pc : s.pc=wordPC i) :
    fetch (Artifact.submission.image .opening) s = fetch (K1Artifact.submission.image .opening) s := by
  rw [fetched (Artifact.submission.image .opening) Artifact.openingCode rfl _ i (by omega) (by omega) pc,
      fetched (K1Artifact.submission.image .opening) K1Artifact.openingCode rfl _ i (by omega) (by omega) pc,
      openingWord_eq i lo hi]

end CommitGolfCandidate.W64
