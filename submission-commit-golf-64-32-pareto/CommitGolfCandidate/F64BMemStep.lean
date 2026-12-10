import CommitGolfCandidate.F64BBottomState
import CommitGolfCandidate.F64BLeafPost

namespace CommitGolfCandidate.F64.BBottom
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.RV64.C3Leaves (memoryView_congr)
open CommitGolfCandidate (read_buffer_memory_congr read_buffer_slice initial_input_byte inputByte aligned_byte)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 280000
set_option pp.maxSteps 1000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

private theorem saltFromTile (w : List (List PairWord)) (gw : GoodDraws w) (m j slot : Nat)
    (hm : m < w.length) (hs : slot < (w[m]'hm).length) (hj : j < 2^24)
    (block : j/8192=m) (atSlot : (j/2)%4096=slot) :
    pairedSaltTape w.flatten ⟨j,hj⟩ = pairSalt ((w[m]'hm)[slot]'hs) (j.testBit 0) := by
  subst m
  subst slot
  exact paired_salt_at_4096 w gw j hj

theorem memInv_step_from (o : Oracle) (msg : Message) (w : List (List PairWord)) (gw : GoodDraws w)
    (m : Nat) (hm : m < 2048) (s : MachineState) (inv : MemInv o msg w m s) (u : MachineState) :
    let ws := w[m]'(by have := gw.1; omega)
    ∀ hwsLen : ws.length=4096, BFirstPairs.LeafPost o m s ws hwsLen u →
      MemInv o msg w (m+1) (postStep o m u) := by
  intro ws hwsLen lf
  let salts := pairedSaltTape w.flatten
  let fullLeaves : DigestTape := c3pFullLeafDigests o.compression (BiPermutation.equiv Block o.permutation) msg salts
  let blockLeaves : Nat → BitVec 256 := fun r =>
    if hr : 8192 * m + r < LENGTH then fullLeaves ⟨8192 * m + r, hr⟩ else 0
  -- Every leaf reply in macroblock m is written accurately into u
  have uRepNew : ∀ j (hj : j < 2 ^ 24), 8192 * m ≤ j → j < 8192 * (m + 1) →
      readBuffer u (tdBase + replyOffset + 200 * j) 200 = reply o msg salts ⟨j, hj⟩ := by
    intro j hj hlo hhi
    let rel := j - 8192 * m
    let k := rel / 2048
    let p := (rel % 2048) / 2
    have hk : k < 4 := by omega
    have hp : p < 1024 := by omega
    have hD : D0 (4 * m + k) + 50 * p = replyW + 50 * (j / 2) := by unfold D0; omega
    have hE : E0 (4 * m + k) + 64 * p = 512 + 64 * (j / 2) := by unfold E0; omega
    have hsep : E0 (4 * m + k) + 64 * p + 64 ≤ D0 (4 * m + k) + 50 * p := by rw [hE, hD]; unfold replyW; omega
    have hidx : 1024 * k + p = (j / 2) % 4096 := by omega
    have hmj : j / 8192 = m := by omega
    have blockBound : m < w.length := by rw [gw.1]; exact hm
    have hsalt : salts ⟨j,hj⟩ = pairSalt (ws[1024*k+p]'(by omega)) (j.testBit 0) :=
      saltFromTile w gw m j (1024*k+p) blockBound (by change _ < ws.length; omega) hj hmj hidx.symm
    have hwin : (window (memoryView u) (replyW + 25 * j) : Words 25) = replyWords (reply o msg salts ⟨j, hj⟩) := by
      have pt : ∀ t < 25, memoryView u (replyW + 25 * j + t) =
          pairMem o.compression (fun x => o.permutation x)
            (E0 (4 * m + k) + 64 * p) (D0 (4 * m + k) + 50 * p) (ws[1024 * k + p]'(by omega))
            (memoryView s) (replyW + 25 * j + t) := by
        intro t ht
        exact lf.2.2.2.2.2.2.1 k hk p hp (replyW + 25 * j + t) (Or.inr ⟨by omega, by omega⟩)
      by_cases ev : j % 2 = 0
      · have tb : j.testBit 0 = false := by rw [Nat.testBit_zero]; simp [ev]
        have hE' : E0 (4 * m + k) + 64 * p = 512 + 32 * j := by omega
        have pr := pair_reply_even o.compression (fun x => o.permutation x) (ws[1024 * k + p]'(by omega))
          (memoryView s) (E0 (4 * m + k) + 64 * p) (D0 (4 * m + k) + 50 * p) j hj hE' ev hsep
        have wq : (window (memoryView u) (replyW + 25 * j) : Words 25) =
            window (pairMem o.compression (fun x => o.permutation x)
              (E0 (4 * m + k) + 64 * p) (D0 (4 * m + k) + 50 * p) (ws[1024 * k + p]'(by omega))
              (memoryView s)) (D0 (4 * m + k) + 50 * p) := by
          funext ⟨t, ht⟩; simp only [window]
          rw [show D0 (4 * m + k) + 50 * p + t = replyW + 25 * j + t by omega]; exact pt t ht
        rw [wq, pr, hE', inv.msgs j hj hlo]
        unfold reply
        rw [show salts ⟨j, hj⟩ = pairSalt (ws[1024 * k + p]'(by omega)) false by rw [hsalt, tb]]
      · have tb : j.testBit 0 = true := by rw [Nat.testBit_zero]; simp; omega
        have od : j % 2 = 1 := by omega
        have hE' : E0 (4 * m + k) + 64 * p + 32 = 512 + 32 * j := by omega
        have pr := pair_reply_odd o.compression (fun x => o.permutation x) (ws[1024 * k + p]'(by omega))
          (memoryView s) (E0 (4 * m + k) + 64 * p) (D0 (4 * m + k) + 50 * p) j hj hE' od hsep
        have wq : (window (memoryView u) (replyW + 25 * j) : Words 25) =
            window (pairMem o.compression (fun x => o.permutation x)
              (E0 (4 * m + k) + 64 * p) (D0 (4 * m + k) + 50 * p) (ws[1024 * k + p]'(by omega))
              (memoryView s)) (D0 (4 * m + k) + 50 * p + 25) := by
          funext ⟨t, ht⟩; simp only [window]
          rw [show D0 (4 * m + k) + 50 * p + 25 + t = replyW + 25 * j + t by omega]; exact pt t ht
        rw [wq, pr, hE', inv.msgs j hj hlo]
        unfold reply
        rw [show salts ⟨j, hj⟩ = pairSalt (ws[1024 * k + p]'(by omega)) true by rw [hsalt, tb]]
    have haddr : tdBase + replyOffset + 200 * j = 8 * (replyW + 25 * j) := by unfold tdBase replyOffset replyW; omega
    rw [haddr]
    exact reply_readBuffer_of_window u (replyW + 25 * j) (reply o msg salts ⟨j, hj⟩) hwin
  -- Contiguous 64-byte pair inputs for postorder in u
  have uGroupInputs : ∀ g < 128, ∀ i < 32,
      readBuffer u (BPostorder.groupRep m g + 400 * i) 64 =
        blockLeaves (64 * g + 2 * i + 1) ++ blockLeaves (64 * g + 2 * i) := by
    intro g hg i hi
    let j0 := 8192 * m + 64 * g + 2 * i
    have hj0 : j0 < 2 ^ 24 := by omega
    have hj1 : j0 + 1 < 2 ^ 24 := by omega
    have ha0 : BPostorder.groupRep m g + 400 * i = (tdBase + replyOffset + 200 * j0) + 168 := by
      unfold BPostorder.groupRep tdBase replyOffset; omega
    have ha1 : (BPostorder.groupRep m g + 400 * i) + 32 = tdBase + replyOffset + 200 * (j0 + 1) := by
      unfold BPostorder.groupRep tdBase replyOffset; omega
    rw [pairRead, ha1, ha0]
    have hlo : readBuffer u ((tdBase + replyOffset + 200 * j0) + 168) 32 = blockLeaves (64 * g + 2 * i) := by
      have hs := read_buffer_slice u (tdBase + replyOffset + 200 * j0) 200 168 32 (by decide)
      rw [← hs, uRepNew j0 hj0 (by omega) (by omega)]
      simp only [blockLeaves, show 8192 * m + (64 * g + 2 * i) = j0 by omega,
        show j0 < LENGTH from hj0, dite_true, fullLeaves, c3pFullLeafDigests, c3pLeafDigest, c3pDigestWindow]
      rw [if_pos (show c3pEven ⟨j0, hj0⟩ by unfold c3pEven; simp only; omega)]
      rfl
    have hhi : readBuffer u (tdBase + replyOffset + 200 * (j0 + 1)) 32 = blockLeaves (64 * g + 2 * i + 1) := by
      have hs := read_buffer_slice u (tdBase + replyOffset + 200 * (j0 + 1)) 200 0 32 (by decide)
      simp only [Nat.add_zero, Nat.mul_zero] at hs
      rw [← hs, uRepNew (j0 + 1) hj1 (by omega) (by omega)]
      simp only [blockLeaves, show 8192 * m + (64 * g + 2 * i + 1) = j0 + 1 by omega,
        show j0 + 1 < LENGTH from hj1, dite_true, fullLeaves, c3pFullLeafDigests, c3pLeafDigest, c3pDigestWindow]
      rw [if_neg (show ¬ c3pEven ⟨j0 + 1, hj1⟩ by unfold c3pEven; simp only; omega)]
      rfl
    rw [hlo, hhi]
  -- Apply postStep_spec
  have ps := postStep_spec o m hm blockLeaves u lf.1 lf.2.1
    ((lf.2.2.2.2.2.1 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.regs.x8)
    ((lf.2.2.2.2.2.1 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.regs.x9)
    lf.2.2.2.2.1
    ((lf.2.2.2.2.2.1 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.regs.x17)
    lf.2.2.1 lf.2.2.2.1
    ((lf.2.2.2.2.2.1 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.regs.x21)
    ((lf.2.2.2.2.2.1 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.regs.x22)
    ((lf.2.2.2.2.2.1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.regs.x27)
    uGroupInputs
  let t := postStep o m u
  have frT := ps.2.2.2.2.2.1
  have rootsT := ps.2.2.2.2.2.2
  refine ⟨ps.2.1, fun _ => ⟨ps.2.2.1, ps.2.2.2.1, ps.2.2.2.2.1⟩, ?_, ?_, ?_, ?_⟩
  · -- Untouched future messages
    intro j hj hge
    funext ⟨idx, hidx⟩
    let word := 512 + 32*j + idx
    have framed : readBuffer t (8*word) 8 = readBuffer u (8*word) 8 := frT _ _ (by dsimp [word]; omega)
      (Or.inl (by unfold BPostorder.groupArena tdBase; dsimp [word]; omega))
    have freeWord : memoryView u word = memoryView s word := lf.2.2.2.2.2.2.2 word (by dsimp [word]; omega)
      (fun k hk p hp h => by unfold pairR msgR E0 D0 replyW at h; dsimp [word] at h; omega)
    exact (read_word t word).symm.trans (framed.trans ((read_word u word).trans
      (freeWord.trans (congrFun (inv.msgs j hj (by omega)) ⟨idx,hidx⟩))))
  · -- Completed replies
    intro j hj hlt
    rw [frT (tdBase + replyOffset + 200 * j) 200 (by unfold tdBase replyOffset; omega)
        (Or.inr (by unfold BPostorder.groupArena tdBase replyOffset; omega))]
    by_cases hcur : 8192 * m ≤ j
    · exact uRepNew j hj hcur hlt
    · rw [readBuffer_eq_of_memView (by unfold tdBase replyOffset; omega) (fun d hd =>
        lf.2.2.2.2.2.2.2 _ (by unfold tdBase replyOffset; omega) (fun k hk p hp h => by
          unfold pairR msgR E0 D0 replyW tdBase replyOffset at h; omega))]
      exact inv.reps j hj (by omega)
  · -- Completed L6 roots
    intro q hq
    by_cases hcur : 128 * m ≤ q
    · let g := q - 128 * m
      have hg : g < 128 := by omega
      have haddr : tdBase + 32 * (2 ^ 18 + q) = BPostorder.groupArena m g := by
        unfold BPostorder.groupArena; omega
      rw [haddr, rootsT g hg]
      have hshift : node (parent .B o.compression) (fun i => blockLeaves (64 * g + i)) 6 0 =
          node (parent .B o.compression) (fun i => if hi : i < LENGTH then fullLeaves ⟨i, hi⟩ else 0) 6 (128 * m + g) := by
        have hfn : (fun i => blockLeaves (64 * g + i)) =
            (fun i => (fun idx => if hidx : idx < LENGTH then fullLeaves ⟨idx, hidx⟩ else 0) (2 ^ 6 * (128 * m + g) + i)) := by
          funext i; dsimp [blockLeaves]
          have : 8192 * m + (64 * g + i) = 2 ^ 6 * (128 * m + g) + i := by omega
          simp only [this] <;> rfl
        exact (congrArg (fun f => node (parent .B o.compression) f 6 0) hfn).trans
          (node_shift (parent .B o.compression) (fun idx => if hi : idx < LENGTH then fullLeaves ⟨idx,hi⟩ else 0)
            6 (128*m+g) 0)
      rw [hshift, node_heap_B o.compression fullLeaves 6 (by decide) (128 * m + g) (by omega)]
      have hqEq : 128 * m + g = q := by omega
      rw [hqEq]; rfl
    · rw [frT (tdBase + 32 * (2 ^ 18 + q)) 32 (by unfold tdBase; omega)
          (Or.inl (by unfold BPostorder.groupArena; omega)),
          readBuffer_eq_of_memView (by unfold tdBase; omega) (fun d hd =>
            lf.2.2.2.2.2.2.2 _ (by unfold tdBase; omega) (fun k hk p hp h => by
              unfold pairR msgR E0 D0 replyW tdBase at h; omega))]
      exact inv.roots q (by omega)
  · -- Untouched zero regions
    intro a ha hor
    have outT : (tdBase + a) + 1 ≤ BPostorder.groupArena m 0 ∨ BPostorder.groupArena m 0 + 32 * 145 ≤ tdBase + a := by
      unfold BPostorder.groupArena
      rcases hor with h1 | ⟨h2, h3⟩ | h4
      · left; omega
      · right; omega
      · right; unfold replyOffset LENGTH LOG_LENGTH at h4; omega
    rw [frT (tdBase + a) 1 (by unfold tdBase tdBytes at *; omega) outT]
    rw [readBuffer_eq_of_memView (by unfold tdBase tdBytes at *; omega) (fun d hd =>
      lf.2.2.2.2.2.2.2 _ (by unfold tdBase tdBytes at *; omega) (fun k hk p hp h => by
        unfold pairR msgR E0 D0 replyW tdBase at h
        rcases hor with h1 | ⟨h2, h3⟩ | h4
        · omega
        · unfold replyOffset at h3; omega
        · unfold replyOffset LENGTH LOG_LENGTH at h4; omega))]
    apply inv.zeros a ha
    rcases hor with h1 | ⟨h2, h3⟩ | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨by omega, h3⟩)
    · exact Or.inr (Or.inr h4)

end CommitGolfCandidate.F64.BBottom
