import CommitGolfCandidate.GradedReference.C9OBytes
import CommitGolfCandidate.GradedFusion.FusionSeedMemory

namespace GradedParent.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedParent
open GradedTwoPermutation GradedTwoPermutation.RV64 GradedTwoPermutation.Sampling
open GradedParent.C7 GradedParent.ShortTree GradedParent.C2.T GradedParent.C2.T.Rows
open GradedParent.C9O (bitsOf bitsOf_length read_regions catC catC_lt flatMap_bitsOf catC_append restPart_eq)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

theorem fusion_opening_tdProof (oracle : Oracle) (td : C8.TD) (P : Positions) (seed : MachineState) (hs : Sim seed (C8.oa0 td P)) (hp : seed.pc.toNat = 4096) (fuel : Nat) (enough : C8.oCyc P ≤ fuel) (hK : 1 ≤ P.card) (hc : C8.Canon td P) :
    fixedOracleRun oracle (GradedReferenceImage.submission.readProof <$> execute C8.oimg fuel seed true) =
      pure (C8.tdProof (mNode (C8.oM0 td P)) (mReply (C8.oM0 td P)) oracle.permutation.symm P) := by
  obtain ⟨st, cy, k, hrun, h11, M, hM, hFF⟩ := C8.fusion_opening_memory oracle td P seed hs hp fuel enough hK hc
  rw [fixed_oracle_run_map, hrun, map_pure, tdProof_c4, c4Proof_hF _ _ _ (by omega)]
  congr 1
  generalize hM0 : C8.oM0 td P = M0 at hFF ⊢
  have hchB : C8.chB td P = C8.recPre M0 P P.card ++ C8.frPre M0 P (C8.FC P) := by rw [← hM0]; rfl
  generalize hS : mSalts M0 oracle.permutation.symm P = S
  have hK' := C8.cardO_le P
  have hFCle := C8.FC_le P
  have hT := C8.fT_full_le P
  have hFL := flL_FL P hK
  have hFC : (FL P).length = C8.FC P := by rw [← hFL, C8.flL_length]
  have hA := aBits_hF_len (mHeap M0) P S
  rw [hFC] at hA
  have hBb := secB_bits M0 P S hK
  rw [flatMap_bitsOf] at hBb
  have hfst : (catC (C8.recPre M0 P P.card ++ C8.frPre M0 P (C8.FC P))).1 = C8.oT P := by
    rw [catC_append, C8.recPre_fst, C8.frPre_fst]; rfl
  have hBlen : (bBits (hF (mHeap M0) P S)).length = C8.oT P := by
    rw [← hBb, bitsOf_length, hfst]
  have hBval : (catC (C8.chB td P)).2 = bval (bBits (hF (mHeap M0) P S)) := by
    have e := congrArg bval hBb
    rw [bval_bitsOf, Nat.mod_eq_of_lt (catC_lt _), ← hchB] at e
    exact e
  have hL := C8.oLen_le P
  have h11n : (st.getReg .x11).toNat = C8.oLen P := by
    rw [h11]; exact C7.ofNat_toNat_lt _ (by omega)
  have hs : GradedReferenceImage.submission.openingSucceeded ⟨.success, st, cy, k⟩ = true := by
    unfold Submission.openingSucceeded
    simp only [h11n, C8.osizes]
    simp [hL]
  have hlen : C8.oLen P = (aBits (hF (mHeap M0) P S)).length / 8 + ((bBits (hF (mHeap M0) P S)).length + 7) / 8 := by
    rw [hA, hBlen]
    unfold C8.oLen
    rw [ite_eq_right (by omega)]
    omega
  have hPR : C8.PRw = 1577059340 := rfl
  have hoT : C8.oT P ≤ 610 * 2 ^ 24 + 46 * 255 := by unfold C8.oT; omega
  have memA : ∀ t, 64 * t < (aBits (hF (mHeap M0) P S)).length →
      memoryView st (C8.PRw + t) = BitVec.ofNat 64 (bval (aBits (hF (mHeap M0) P S)) / 2 ^ (64 * t)) := by
    intro t ht
    rw [hA] at ht
    rw [hM _ (by omega), hFF.1 t (by omega), ← ofNat_mod64, hM0]
    unfold C8.wA
    by_cases h : t < 52 * P.card
    · rw [ite_eq_left h]
      have e := rec_word oracle M0 P (j := t / 52) (k := t % 52) (by omega) (by omega)
      rw [show 52 * (t / 52) + t % 52 = t by omega, hS] at e
      rw [← e]
    · rw [ite_eq_right h]
      have e := fr_word M0 P S hK (i := (t - 52 * P.card) / 3) (k := (t - 52 * P.card) % 3) (by omega) (by omega)
      rw [show 52 * P.card + 3 * ((t - 52 * P.card) / 3) + (t - 52 * P.card) % 3 = t by omega] at e
      rw [← e]
  have memB : ∀ t, 64 * t < (bBits (hF (mHeap M0) P S)).length →
      memoryView st (C8.PRw + (aBits (hF (mHeap M0) P S)).length / 64 + t) =
        BitVec.ofNat 64 (bval (bBits (hF (mHeap M0) P S)) / 2 ^ (64 * t)) := by
    intro t ht
    rw [hBlen] at ht
    have hSB : C8.SB P / 8 = C8.PRw + 52 * P.card + 3 * C8.FC P := by unfold C8.SB; omega
    rw [hA, show C8.PRw + 64 * (52 * P.card + 3 * C8.FC P) / 64 + t = C8.SB P / 8 + t by omega,
      hM _ (by omega), hFF.2 t ht, hBval]
  unfold Submission.readProof
  rw [ite_eq_left hs]
  dsimp only
  rw [h11n, layout_proof, hlen]
  have rr := read_regions st C8.PRw _ _ _ _ (by rw [hA]; omega) (bval_lt _) (bval_lt _) memA memB
  rw [bitsOf_bval, bitsOf_bval] at rr
  exact rr

end GradedParent.C9
