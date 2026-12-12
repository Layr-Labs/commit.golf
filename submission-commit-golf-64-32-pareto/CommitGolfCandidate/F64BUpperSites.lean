import CommitGolfCandidate.F64BTemplate
import CommitGolfCandidate.C3PAdmission

namespace CommitGolfCandidate.F64.BUpperSites
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
attribute [local irreducible] ArtifactEncoding.decode

abbrev P := ArtifactEncoding.Packed

def RangeEq (lo hi : Nat) {n : Nat} (off : Nat) (x y : P n) : Prop :=
  ∀ i : Fin n, lo ≤ off + i.val → off + i.val < hi → x.get 32 i = y.get 32 i

instance {lo hi n off} {x y : P n} : Decidable (RangeEq lo hi off x y) := by
  unfold RangeEq; infer_instance

private theorem outside {lo hi n off} {x y : P n} (apart : off + n ≤ lo ∨ hi ≤ off) :
    RangeEq lo hi off x y := by
  intro i h1 h2; have := i.isLt; omega

private theorem fromEq {lo hi n off} {x y : P n} (h : x = y) : RangeEq lo hi off x y := by
  subst h; intro _ _ _; rfl

private theorem matchJoin {lo hi off l r} {x1 y1 : P l} {x2 y2 : P r}
    (h1 : RangeEq lo hi off x1 y1) (h2 : RangeEq lo hi (off + l) x2 y2) :
    RangeEq lo hi off (.join x1 x2) (.join y1 y2) := by
  intro i hlo hhi
  by_cases left : i.val < l
  · rw [ArtifactEncoding.get_join_left _ _ _ _ left, ArtifactEncoding.get_join_left _ _ _ _ left]
    exact h1 ⟨i.val, left⟩ hlo hhi
  · rw [ArtifactEncoding.get_join_right _ _ _ _ left, ArtifactEncoding.get_join_right _ _ _ _ left]
    have eq : off + l + (i.val - l) = off + i.val := by omega
    simpa only [eq] using h2 ⟨i.val - l, by have := i.isLt; omega⟩ (by simpa only [eq] using hlo) (by simpa only [eq] using hhi)

private theorem eq8 : F64BImage.commitCode_0_8 = F64BDonor.commitCode_0_8 := rfl
private theorem eq9 : F64BImage.commitCode_0_9 = F64BDonor.commitCode_0_9 := rfl
private theorem eq10 : F64BImage.commitCode_0_10 = F64BDonor.commitCode_0_10 := rfl
private theorem eq11 : F64BImage.commitCode_0_11 = F64BDonor.commitCode_0_11 := rfl
private theorem eq12 : F64BImage.commitCode_0_12 = F64BDonor.commitCode_0_12 := rfl
private theorem eq13 : F64BImage.commitCode_0_13 = F64BDonor.commitCode_0_13 := rfl
private theorem eq14 : F64BImage.commitCode_0_14 = F64BDonor.commitCode_0_14 := rfl
private theorem eq15 : F64BImage.commitCode_0_15 = F64BDonor.commitCode_0_15 := rfl
private theorem eq16 : F64BImage.commitCode_0_16 = F64BDonor.commitCode_0_16 := rfl
private theorem eq17 : F64BImage.commitCode_0_17 = F64BDonor.commitCode_0_17 := rfl
private theorem eq18 : F64BImage.commitCode_0_18 = F64BDonor.commitCode_0_18 := rfl
private theorem eq19 : F64BImage.commitCode_0_19 = F64BDonor.commitCode_0_19 := rfl
private theorem eq511 : F64BImage.commitCode_0_511 = F64BDonor.commitCode_0_511 := rfl
private theorem edge20 : RangeEq 4125 10272 10240 F64BImage.commitCode_0_20 F64BDonor.commitCode_0_20 := by decide +kernel

private theorem checkedUpper : RangeEq 4125 10272 0 F64BImage.commitCode F64BDonor.commitCode :=
  (matchJoin (matchJoin (matchJoin (matchJoin (matchJoin (matchJoin (outside (by decide)) (matchJoin (matchJoin (matchJoin (fromEq eq8) (fromEq eq9)) (matchJoin (fromEq eq10) (fromEq eq11))) (matchJoin (matchJoin (fromEq eq12) (fromEq eq13)) (matchJoin (fromEq eq14) (fromEq eq15))))) (matchJoin (matchJoin (matchJoin (matchJoin (fromEq eq16) (fromEq eq17)) (matchJoin (fromEq eq18) (fromEq eq19))) (matchJoin (matchJoin edge20 (outside (by decide))) (outside (by decide)))) (outside (by decide)))) (outside (by decide))) (outside (by decide))) (outside (by decide))) (outside (by decide)))

private theorem checkedRoot : RangeEq 262060 262071 0 F64BImage.commitCode F64BDonor.commitCode :=
  (matchJoin (outside (by decide)) (matchJoin (outside (by decide)) (matchJoin (outside (by decide)) (matchJoin (outside (by decide)) (matchJoin (outside (by decide)) (matchJoin (outside (by decide)) (matchJoin (outside (by decide)) (matchJoin (outside (by decide)) (matchJoin (outside (by decide)) (fromEq eq511))))))))))

private theorem donorFetched {n : Nat} (hn : n < 262071) {st : MachineState} (atPC : BSites.site n st) :
    fetch packedWideCommitImage st = decodeInstruction (F64BDonor.commitCode.get 32 ⟨n, hn⟩) := by
  rw [packed_manifest_image]
  have hc : (F64BDonor.submission.image .commit).code = ArtifactEncoding.decode 32 F64BDonor.commitCode := rfl
  exact BSites.fetchedAt F64BDonor.commitCode (F64BDonor.submission.image .commit) hc hn st atPC (by decide)

theorem upperFetchEq (n : Nat) (lo : 4125 ≤ n) (hi : n < 10272) (st : MachineState) (atPC : BSites.site n st) :
    fetch (F64BImage.submission.image .commit) st = fetch packedWideCommitImage st := by
  have hn : n < 262071 := by omega
  rw [BSites.fetched hn atPC, BSites.actual, dif_pos hn, donorFetched hn atPC]
  exact congrArg decodeInstruction (checkedUpper ⟨n, hn⟩ (by simpa using lo) (by simpa using hi))

theorem rootFetchEq (n : Nat) (lo : 262060 ≤ n) (hi : n < 262071) (st : MachineState) (atPC : BSites.site n st) :
    fetch (F64BImage.submission.image .commit) st = fetch packedWideCommitImage st := by
  rw [BSites.fetched hi atPC, BSites.actual, dif_pos hi, donorFetched hi atPC]
  exact congrArg decodeInstruction (checkedRoot ⟨n, hi⟩ (by simpa using lo) (by simpa using hi))

end CommitGolfCandidate.F64.BUpperSites
