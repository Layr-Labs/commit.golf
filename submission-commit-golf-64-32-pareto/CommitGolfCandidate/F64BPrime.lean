import CommitGolfCandidate.C3PTranscript
import CommitGolfCandidate.F64BRebuilt

namespace CommitGolfCandidate.F64
open TwoPermutationPrototype TwoPermutationPrototype.PackedOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3Leaves TwoPermutationPrototype.Sampling
open Prepass
open Opening (OpeningLayout trapdoorBase trapdoorHeap trapdoorSalt sortedIndex)
open TwoPermutationPrototype.RV64.C3P (commitEnd pInput pLeaves commit_end_facts PairedCommitLayout
  paired_commit_distribution slice_digest replyW)
-- Sequential elaboration, as in C3PAdmission (the verifier builds with parallel elaboration on two CPUs).
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
set_option autoImplicit false

local instance transcriptDiscreteSpace {α : Type} : MeasurableSpace α := ⊤


theorem readableBounds (ps : Positions) (n : Nat) (r : BReader.readable ps n) :
    0<n ∧ n<LENGTH := by
  rcases r with h | ⟨h,j,sel,rfl⟩
  · change _ ∧ n<16777216
    omega
  · have bound:=selectedBound ps sel
    obtain ⟨lo,hi,_⟩:=sel
    interval_cases h <;> norm_num [LENGTH,LOG_LENGTH] at bound ⊢ <;> omega

theorem trapdoorPrime (s : Submission) (abi : OpeningABI s) (oracle : Oracle) (msg : Message)
    (salts : CompleteSaltTape) (R : MachineState) (positions : Positions)
    (nodes : ∀ n, BReader.readable positions n →
      readBuffer R (8 * treeWord n) 32 = Hybrid.heap oracle.compression (pLeaves oracle msg salts) n)
    (replies : ∀ j (hj : j < 2 ^ 24), (window (memoryView R) (replyW + 25 * j) : Words 25) =
      replyWords (oracle.permutation (pInput oracle msg salts ⟨j, hj⟩)))
    (positive : 0 < positions.card) (P : MachineState)
    (ended : PreEnd (setupPrefix (s.initialState .opening (readBuffer R trapdoorBase s.sizes.trapdoor, positions)) 12)
      positions.card (preIdx positions)
      (honestYs oracle (memoryView (setupPrefix (s.initialState .opening
        (readBuffer R trapdoorBase s.sizes.trapdoor, positions)) 12)) (preIdx positions)) P) :
    let heap := Hybrid.heap oracle.compression (pLeaves oracle msg salts)
    (∀ n, BReader.readable positions n → trapdoorHeap (s := s) (trapdoorOf s P) n = heap n) ∧
    (∀ i ∈ positions, trapdoorHeap (s := s) (trapdoorOf s P) (LENGTH + (i.val ^^^ 1)) = heap (LENGTH + (i.val ^^^ 1))) ∧
    (∀ i ∈ positions, trapdoorSalt (s := s) (trapdoorOf s P) i = salts i) := by
  intro heap
  let initial := s.initialState .opening (readBuffer R trapdoorBase s.sizes.trapdoor, positions)
  let Q := setupPrefix initial 12
  have hL : LENGTH = 16777216 := rfl
  have tbytes := trapdoor_bytes
  have cardinal : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have ready := pre_ready s abi.toOpeningLayout (readBuffer R trapdoorBase s.sizes.trapdoor) positions positive
  have nonempty : initial.getReg .x16 ≠ 0#64 :=
    (show initial.getReg .x16 = BitVec.ofNat 64 positions.card from rfl) ▸ nonempty_count positions positive
  have setupMem := (setup12_registers initial nonempty).2.2.2.2.2.2.2.2.2.2.2
  have mQ : ∀ w, TDw ≤ w → w + 1 ≤ TDw + Opening.trapdoorBytes / 8 → memoryView Q w = memoryView R w := by
    intro w lo hi
    rw [show memoryView Q = memoryView initial from memoryView_congr setupMem]
    exact opening_input_word s abi.toOpeningLayout R positions w lo hi
  have rw' : Rw = replyW := rfl
  have idxB : ∀ j < positions.card, preIdx positions j < LENGTH := fun j hj => ready.idxSmall j hj
  -- the honest answers are the leaves' inputs
  have ys : ∀ j (hj : j < positions.card), honestYs oracle (memoryView Q) (preIdx positions) j =
      pInput oracle msg salts ⟨preIdx positions j, idxB j hj⟩ := by
    intro j hj
    have small := ready.idxSmall j hj
    unfold honestYs
    have win : (window (memoryView Q) (Rw + 25 * preIdx positions j) : Words 25) =
        replyWords (oracle.permutation (pInput oracle msg salts ⟨preIdx positions j, idxB j hj⟩)) := by
      rw [← replies _ (idxB j hj)]
      funext ⟨k, hk⟩
      simp only [window]
      rw [rw']
      exact mQ _ (by unfold replyW TDw; omega) (by rw [tbytes]; unfold replyW TDw; omega)
    rw [win, pack_reply_block, inverse_answer, Equiv.symm_apply_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro n hread
    obtain ⟨lo,hi⟩:=readableBounds positions n hread
    show _ = Hybrid.heap oracle.compression (pLeaves oracle msg salts) n
    rw [heap_slot s abi.toOpeningLayout P n (by rw [tbytes]; omega), ← nodes n hread,
      show 8 * treeWord n = 8 * (TDw + 4 * n) by unfold treeWord TDw; omega, c3_read_digest]
    congr 1
    funext ⟨k, hk⟩
    simp only [window]
    have wv : TDw + 4 * n + k < HW := by unfold HW; omega
    rw [ended.frame _ (by unfold TDw at *; omega) (Or.inr (by unfold scratchW TDw; omega))
      (Or.inr (by unfold Lw TDw; omega))
      (fun j hj => by have := ready.idxSmall j hj; unfold NW HW at *; omega)
      (fun j hj t ht => by unfold HW at wv ⊢; omega)]
    exact mQ _ (by omega) (by rw [tbytes]; unfold HW TDw at wv; omega)
  · intro i hi
    obtain ⟨j, hj, hij⟩ := opened_ordinal positions i hi
    have small := i.isLt
    rw [heap_slot s abi.toOpeningLayout P _ (by rw [tbytes]; have := xor_one_small i.val small; omega),
      show TDw + 4 * (LENGTH + (i.val ^^^ 1)) = HW + 4 * (i.val ^^^ 1) by unfold HW; have := hL; omega]
    have mateW : ∀ t < 4, memoryView P (HW + 4 * (i.val ^^^ 1) + t) = memoryView R (mateWord i.val + t) := by
      intro t ht
      have e := ended.mate j hj t ht
      rw [hij] at e
      rw [e]
      unfold listVal
      rw [dif_neg (by omega), show 2 + t - 2 = t by omega]
      exact mQ _ (by unfold mateWord Rw TDw; split <;> omega) (by rw [tbytes]; unfold mateWord Rw TDw; split <;> omega)
    by_cases ev : i.val % 2 = 0
    · have hx : i.val ^^^ 1 = i.val + 1 := xor_one_even ev
      have hm : i.val + 1 < 2 ^ 24 := by omega
      have y := replies (i.val + 1) hm
      rw [show (packDigestWords (window (memoryView P) (HW + 4 * (i.val ^^^ 1))) : BitVec 256) =
          packDigestWords (fun k => replyWords (oracle.permutation (pInput oracle msg salts ⟨i.val + 1, hm⟩))
            ⟨0 + k.val, by omega⟩) by
        congr 1; funext ⟨k, hk⟩; simp only [window]
        rw [mateW k hk, show mateWord i.val + k = replyW + 25 * (i.val + 1) + k by
          unfold mateWord replyW Rw TDw; rw [if_pos ev]; omega, ← y]
        simp only [window, Nat.zero_add]]
      rw [← slice_digest_block _ 0 (by decide), hx]
      show _ = Hybrid.heap oracle.compression (pLeaves oracle msg salts) (LENGTH + (i.val + 1))
      rw [show LENGTH + (i.val + 1) = LENGTH + (⟨i.val + 1, hm⟩ : Index).val from rfl, Hybrid.heap_leaf]
      simp only [pLeaves, c3pFullLeafDigests, c3pLeafDigest, c3pDigestWindow]
      rw [if_neg (show ¬ c3pEven ⟨i.val + 1, hm⟩ by unfold c3pEven; simp only; omega)]
      rfl
    · have hx : i.val ^^^ 1 = i.val - 1 := xor_one_odd (by omega)
      have hm : i.val - 1 < 2 ^ 24 := by omega
      have y := replies (i.val - 1) hm
      rw [show (packDigestWords (window (memoryView P) (HW + 4 * (i.val ^^^ 1))) : BitVec 256) =
          packDigestWords (fun k => replyWords (oracle.permutation (pInput oracle msg salts ⟨i.val - 1, hm⟩))
            ⟨21 + k.val, by omega⟩) by
        congr 1; funext ⟨k, hk⟩; simp only [window]
        rw [mateW k hk, show mateWord i.val + k = replyW + 25 * (i.val - 1) + (21 + k) by
          unfold mateWord replyW Rw TDw; rw [if_neg ev]; omega]
        have e := congrFun y ⟨21 + k, by omega⟩
        simp only [window] at e
        exact e]
      rw [← slice_digest_block _ 21 (by decide), hx]
      show _ = Hybrid.heap oracle.compression (pLeaves oracle msg salts) (LENGTH + (i.val - 1))
      rw [show LENGTH + (i.val - 1) = LENGTH + (⟨i.val - 1, hm⟩ : Index).val from rfl, Hybrid.heap_leaf]
      simp only [pLeaves, c3pFullLeafDigests, c3pLeafDigest, c3pDigestWindow]
      rw [if_pos (show c3pEven ⟨i.val - 1, hm⟩ by unfold c3pEven; simp only; omega)]
      rfl
  · intro i hi
    obtain ⟨j, hj, hij⟩ := opened_ordinal positions i hi
    obtain ⟨s0, s1⟩ := salt_slot s abi.toOpeningLayout P i
    have saltW : ∀ t (ht : t < 2), memoryView P (NW + 2 * i.val + t) = saltWords (salts i) ⟨t, ht⟩ := by
      intro t ht
      have e := ended.salt j hj t ht
      rw [hij] at e
      rw [e]
      unfold listVal
      rw [dif_pos ht, ys j hj]
      have ie : (⟨preIdx positions j, idxB j hj⟩ : Index) = i := Fin.ext hij
      unfold pInput c3pPermInput
      rw [reply_pack, ie]
      exact perm_window_salt oracle.compression i (saltWords (salts i)) (messageWords msg i) t ht
    apply halves_eq
    · rw [s0, show NW + 2 * i.val = NW + 2 * i.val + 0 from rfl, saltW 0 (by decide)]; rfl
    · rw [s1, saltW 1 (by decide)]; rfl


end CommitGolfCandidate.F64
