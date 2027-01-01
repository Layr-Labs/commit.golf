import CommitGolf.Artifact
import CommitGolfCandidate.GroupedImageBase
import CommitGolfCandidate.W64CommonCode

/-! # Code-equality bridges between `W64-C7+d14+d8` (`Artifact`) and `W64` (`K1Artifact`)

Standalone module (leaves `W64CommonCode.lean` untouched so no `W64*` rebuilds are triggered).
- `openingWord_eq_ok` / `openingFetch_eq_ok`: `[1..12329) \ ({4098, 4235} ∪ [4400..4785))`
- `checkWord_eq_ok` / `checkFetch_eq_ok`: `[1..1221) \ {22, 65, 273, 294, 587, 588, 620}`
-/
namespace CommitGolfCandidate.W64C7.Code
open CommitGolf ArtifactEncoding CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.Grouped
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] ArtifactEncoding.decode

private def Same {n m : Nat} (lo hi off : Nat) (a : Packed n) (b : Packed m) : Prop :=
  ∀ i : Fin n, lo ≤ off + i.val → off + i.val < hi →
    ∀ h : i.val < m, a.get 32 i = b.get 32 ⟨i.val, h⟩

private theorem identical {lo hi off n : Nat} (a : Packed n) : Same lo hi off a a :=
  fun _ _ _ _ => rfl

private theorem beyond {lo hi off n m : Nat} {a : Packed n} {b : Packed m}
    (out : hi ≤ off) : Same lo hi off a b := by
  intro i _ stop; omega

private theorem below {lo hi off n m : Nat} {a : Packed n} {b : Packed m}
    (pre : off + n ≤ lo) : Same lo hi off a b := by
  intro i start _; omega

private theorem joined {lo hi off l n m : Nat} {a b : Packed l} {c : Packed n} {d : Packed m}
    (left : Same lo hi off a b) (right : Same lo hi (off + l) c d) :
    Same lo hi off (.join a c) (.join b d) := by
  intro i start stop bound
  by_cases small : i.val < l
  · rw [get_join_left 32 a c i small, get_join_left 32 b d ⟨i.val, bound⟩ small]
    exact left ⟨i.val, small⟩ start stop small
  · rw [get_join_right 32 a c i small, get_join_right 32 b d ⟨i.val, bound⟩ small]
    exact right ⟨i.val - l, by have := i.isLt; omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)

private theorem left_only {lo hi off l n m : Nat} {a : Packed l} {c : Packed n} {b : Packed m}
    (left : Same lo hi off a b) (out : hi ≤ off + l) : Same lo hi off (.join a c) b := by
  intro i start stop bound
  have small : i.val < l := by omega
  rw [get_join_left 32 a c i small]
  exact left ⟨i.val, small⟩ start stop bound

private theorem left_only_r {lo hi off l n m : Nat} {b : Packed m} {a : Packed l} {c : Packed n}
    (left : Same lo hi off b a) (out : hi ≤ off + l) : Same lo hi off b (.join a c) := by
  intro i start stop bound
  have small : i.val < l := by omega
  rw [get_join_left 32 a c ⟨i.val, bound⟩ small]
  exact left ⟨i.val, i.isLt⟩ start stop small

private instance {lo hi off n m : Nat} (a : Packed n) (b : Packed m) :
    Decidable (Same lo hi off a b) := by unfold Same; infer_instance

private theorem same_eq_chunks {lo hi off n : Nat} {a b : Packed n} (heq : a = b) :
    Same lo hi off a b := heq ▸ identical a

private theorem opening_0_8_mid1 : Same 4099 4235 4096 Artifact.openingCode_0_8 K1Artifact.openingCode_0_8 := by
  decide +kernel

private theorem opening_0_8_mid2 : Same 4236 4400 4096 Artifact.openingCode_0_8 K1Artifact.openingCode_0_8 := by
  decide +kernel

private theorem opening_0_9_hi : Same 4785 12329 4608 Artifact.openingCode_0_9 K1Artifact.openingCode_0_9 := by
  decide +kernel

private theorem openingShared_mid1 : Same 4099 4235 0 Artifact.openingCode K1Artifact.openingCode := by
  unfold Artifact.openingCode K1Artifact.openingCode
  apply left_only _ (by decide)
  apply left_only _ (by decide); apply left_only_r _ (by decide)
  apply joined (below (by decide))
  unfold Artifact.openingCode_1_1 K1Artifact.openingCode_1_1
  apply left_only _ (by decide); apply left_only_r _ (by decide)
  apply left_only _ (by decide); apply left_only_r _ (by decide)
  apply left_only _ (by decide); apply left_only_r _ (by decide)
  exact opening_0_8_mid1

private theorem openingShared_mid2 : Same 4236 4400 0 Artifact.openingCode K1Artifact.openingCode := by
  unfold Artifact.openingCode K1Artifact.openingCode
  apply left_only _ (by decide)
  apply left_only _ (by decide); apply left_only_r _ (by decide)
  apply joined (below (by decide))
  unfold Artifact.openingCode_1_1 K1Artifact.openingCode_1_1
  apply left_only _ (by decide); apply left_only_r _ (by decide)
  apply left_only _ (by decide); apply left_only_r _ (by decide)
  apply left_only _ (by decide); apply left_only_r _ (by decide)
  exact opening_0_8_mid2

private theorem opening_1_3_prefix :
    Same 4785 12329 12288 Artifact.openingCode_1_3 K1Artifact.openingCode_1_3 := by
  decide +kernel

private theorem openingShared_hi_1_1 : Same 4785 12329 4096 Artifact.openingCode_1_1 K1Artifact.openingCode_1_1 := by
  unfold Artifact.openingCode_1_1 K1Artifact.openingCode_1_1
  apply joined
  · apply joined
    · exact joined (below (by decide)) opening_0_9_hi
    · exact joined (same_eq_chunks rfl) (same_eq_chunks rfl)
  · exact joined (joined (same_eq_chunks rfl) (same_eq_chunks rfl))
      (joined (same_eq_chunks rfl) (same_eq_chunks rfl))

private theorem openingShared_hi : Same 4785 12329 0 Artifact.openingCode K1Artifact.openingCode := by
  unfold Artifact.openingCode K1Artifact.openingCode
  apply left_only _ (by decide)
  apply joined
  · exact joined (below (by decide)) openingShared_hi_1_1
  · exact joined (same_eq_chunks rfl) opening_1_3_prefix

theorem openingWord_eq_ok (i : Nat) (lo : 1 ≤ i) (hi : i < 12329)
    (h1 : i ≠ 4098) (h2 : i ≠ 4235) (h3 : ¬ (4400 ≤ i ∧ i < 4785)) :
    Artifact.openingCode.get 32 ⟨i, by omega⟩ = K1Artifact.openingCode.get 32 ⟨i, by omega⟩ := by
  by_cases a : i < 4098
  · exact CommitGolfCandidate.W64.openingWord_eq i lo a
  · by_cases b : i < 4235
    · exact openingShared_mid1 ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    · by_cases c : i < 4400
      · exact openingShared_mid2 ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      · exact openingShared_hi ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)

private theorem check_0_0_eq :
    ∀ i : Fin 512, i.val ≠ 0 → i.val ≠ 22 → i.val ≠ 65 → i.val ≠ 273 → i.val ≠ 294 →
      Artifact.checkCode_0_0.get 32 i = K1Artifact.checkCode_0_0.get 32 i := by
  decide +kernel

private theorem check_0_1_eq :
    ∀ i : Fin 512, i.val ≠ 75 → i.val ≠ 76 → i.val ≠ 108 →
      Artifact.checkCode_0_1.get 32 i = K1Artifact.checkCode_0_1.get 32 i := by
  decide +kernel

private theorem check_0_2_eq :
    ∀ i : Fin 197,
      Artifact.checkCode_0_2.get 32 ⟨i.val, by omega⟩ = K1Artifact.checkCode_0_2.get 32 i := by
  decide +kernel

theorem checkWord_eq_ok (i : Nat) (hi : i < 1221)
    (h0 : i ≠ 0) (h22 : i ≠ 22) (h65 : i ≠ 65) (h273 : i ≠ 273) (h294 : i ≠ 294)
    (h587 : i ≠ 587) (h588 : i ≠ 588) (h620 : i ≠ 620) :
    Artifact.checkCode.get 32 ⟨i, by omega⟩ = K1Artifact.checkCode.get 32 ⟨i, hi⟩ := by
  unfold Artifact.checkCode K1Artifact.checkCode
  by_cases c0 : i < 512
  · rw [get_join_left 32 _ _ ⟨i, by omega⟩ (by omega : i < 1024),
        get_join_left 32 _ _ ⟨i, by omega⟩ c0,
        get_join_left 32 _ _ ⟨i, hi⟩ c0]
    exact check_0_0_eq ⟨i, c0⟩ h0 h22 h65 h273 h294
  · by_cases c1 : i < 1024
    · rw [get_join_left 32 _ _ ⟨i, by omega⟩ c1,
          get_join_right 32 _ _ ⟨i, by omega⟩ c0,
          get_join_right 32 _ _ ⟨i, hi⟩ c0,
          get_join_left 32 _ _ ⟨i - 512, by omega⟩ (by dsimp; omega)]
      exact check_0_1_eq ⟨i - 512, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    · rw [get_join_right 32 _ _ ⟨i, by omega⟩ c1,
          get_join_left 32 _ _ ⟨i - 1024, by omega⟩ (by dsimp; omega),
          get_join_right 32 _ _ ⟨i, hi⟩ c0,
          get_join_right 32 _ _ ⟨i - 512, by omega⟩ (by dsimp; omega)]
      exact check_0_2_eq ⟨i - 1024, by omega⟩

theorem fetched {n : Nat} (im : Image) (a : Packed n) (hc : im.code = decode 32 a)
    (s : MachineState) (i : Nat) (hi : i < n) (fit : i < 2^32) (pc : s.pc = wordPC i) :
    fetch im s = decodeInstruction (a.get 32 ⟨i, hi⟩) := by
  have addr : s.pc.toNat = 4096 + 4 * i := by rw [pc, wordPC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h : i < im.code.length := by rw [hc, length_decode]; exact hi
  rw [fetch, addr, ite_eq_left (by omega), show (4096 + 4 * i - 4096) / 4 = i by omega,
    List.getElem?_eq_getElem h, ← List.getD_eq_getElem _ _ h, hc, getD_decode _ _ _ hi]

theorem openingFetch_eq_ok (s : MachineState) (i : Nat) (lo : 1 ≤ i) (hi : i < 12329)
    (h1 : i ≠ 4098) (h2 : i ≠ 4235) (h3 : ¬ (4400 ≤ i ∧ i < 4785)) (pc : s.pc = wordPC i) :
    fetch (Artifact.submission.image .opening) s = fetch (K1Artifact.submission.image .opening) s := by
  rw [fetched (Artifact.submission.image .opening) Artifact.openingCode rfl _ i (by omega) (by omega) pc,
      fetched (K1Artifact.submission.image .opening) K1Artifact.openingCode rfl _ i (by omega) (by omega) pc,
      openingWord_eq_ok i lo hi h1 h2 h3]

theorem checkFetch_eq_ok (s : MachineState) (i : Nat) (hi : i < 1221)
    (h0 : i ≠ 0) (h22 : i ≠ 22) (h65 : i ≠ 65) (h273 : i ≠ 273) (h294 : i ≠ 294)
    (h587 : i ≠ 587) (h588 : i ≠ 588) (h620 : i ≠ 620) (pc : s.pc = wordPC i) :
    fetch (Artifact.submission.image .check) s = fetch (K1Artifact.submission.image .check) s := by
  rw [fetched (Artifact.submission.image .check) Artifact.checkCode rfl _ i (by omega) (by omega) pc,
      fetched (K1Artifact.submission.image .check) K1Artifact.checkCode rfl _ i hi (by omega) pc,
      checkWord_eq_ok i hi h0 h22 h65 h273 h294 h587 h588 h620]

end CommitGolfCandidate.W64C7.Code
