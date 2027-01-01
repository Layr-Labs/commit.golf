import CommitGolfCandidate.GT.Drive
import CommitGolfCandidate.GT.RefTree
import CommitGolfCandidate.Graft.TreeBridge

/-! Build A: from the C20A-style `Runs` of the tree phase to `TreeRuns`. -/
namespace GT
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem follow_mono (o : Oracle) (w : Salts) :
    ∀ f s q q' m, follow o w f s q = some (q',m) → q ≤ q' := by
  intro f
  induction f with
  | zero => intro s q q' m h; simp [follow] at h
  | succ f ih =>
    intro s q q' m h
    simp only [follow] at h
    split at h
    · simp at h
    · split at h
      · split at h
        · simp at h
        · exact ih _ _ _ _ h
      · split at h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
          · simp at h
        · split at h
          · split at h
            · have := ih _ _ _ _ h; omega
            · simp at h
          · simp at h
    · split at h
      · simp at h
      · exact ih _ _ _ _ h

theorem follow_run0 (o : Oracle) (w : Salts) :
    ∀ f s q q' m, follow o w f s q = some (q',m) → q' = q →
      ∃ fin, CommitGolfCandidate.Graft.run0 o img f s = some fin ∧ view fin = m := by
  intro f
  induction f with
  | zero => intro s q q' m h; simp [follow] at h
  | succ f ih =>
    intro s q q' m h e
    simp only [follow] at h
    simp only [CommitGolfCandidate.Graft.run0]
    split at h
    · simp at h
    · rename_i hf
      rw [hf]
      split at h
      · rename_i z
        simp only [z, if_true]
        split at h
        · simp at h
        · rename_i u hu
          simp only [hu]
          exact ih _ _ _ _ h e
      · rename_i z
        simp only [z, if_false]
        split at h
        · rename_i one
          simp only [one, if_true]
          split at h
          · rename_i z10
            simp only [z10, if_true]
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            exact ⟨s, rfl, h.2⟩
          · simp at h
        · rename_i one
          simp only [one, if_false]
          split at h
          · split at h
            · have := follow_mono o w _ _ _ _ _ h; omega
            · simp at h
          · simp at h
    · rename_i ins hne hf
      split
      · rename_i hg; rw [hf] at hg; cases hg
      · rename_i hg; rw [hf] at hg; cases hg; first | exact (hne rfl).elim | exact (hne _ rfl).elim | simp at hne
      · rename_i ins' hne' hg
        rw [hf] at hg; cases hg
        split at h
        · simp at h
        · rename_i n hn
          simp only [hn]
          exact ih _ _ _ _ h e

open CommitGolfCandidate.Graft in
open CommitGolfCandidate.Permutation.NonceChain (Key) in
theorem ready_of_good {o : Oracle} {m : Message} {k : Key} {st : MachineState}
    (good : LeafGood o m k st) : Ready gPre 0 0 st := by
  refine ⟨?_, ?_⟩
  · unfold At; rw [good.pc]; simp [groupPrepathWord, gPre]
  · intro r v hv
    cases r <;> simp [gPre, Prover.get, Prover.lookup] at hv <;> subst hv <;>
      first
      | (simp [regs, F.val, F.raw, con, modulus, good.selector, good.out, good.heap, trapdoorBase]; done)
      | rfl

attribute [local irreducible] rd in
open CommitGolfCandidate.Graft in
open CommitGolfCandidate.Permutation.NonceChain (Key) in
/-- **Tree phase of build A** for any image equal to the commit image and enough fuel. -/
theorem tree_runs_of (image : Image) (himg : image = img) (fuel : Nat) (hf : 172418332 ≤ fuel) :
    TreeRuns Artifact.submission image fuel := by
  subst himg
  intro o m k st good
  let D := graftDigests o m k
  let msg := msgOf D k
  let b0 : Ctx := ⟨o, fun _ => 0, fun _ => True⟩
  let tree := tr b0 D
  let b : Ctx := ⟨o, fun _ => 0, fun v => ∃ j, Final b0 msg tree v j⟩
  have low : Bottom b msg tree := trBottom b D k
  have high : Upper b tree := refUpper b D
  have post : ∀ v j, Final b msg tree v j → b.post v := fun v j h =>
    ⟨j, ⟨⟨h.1.endTape, h.1.pad, fun i hi => h.1.saved i hi, h.1.heap⟩, h.2⟩⟩
  have init : pass4D b msg tree 16777216 0 0 (view st) 16777216 := by
    refine ⟨rfl, ⟨?_, fun i h1 h2 => by omega, ?_, fun i hi => by omega⟩⟩
    · have e := (read_view st 32 32 (by decide)).symm.trans good.pad
      exact e
    · intro i hi
      refine ⟨?_, ?_⟩
      · rw [msgOf_dig]
        unfold dgAt; rw [dif_pos hi]
        have e := (read_view st (rowAddr i) 32 (by unfold rowAddr rowOffset trapdoorBase; omega)).symm.trans
          (good.row ⟨i, hi⟩)
        rw [show rowAddr i = spanAt i by unfold rowAddr rowOffset trapdoorBase spanAt; omega] at e
        exact e
      · rw [msgOf_key]
        have e := (read_view st keyAddr 24 (by decide)).symm.trans good.key
        exact e
  obtain ⟨v, hv, hp⟩ := treeMachine low high post st (ready_of_good good) 16777216 init fuel hf
  obtain ⟨fin, run, vf⟩ := follow_run0 o _ fuel st _ _ v hv rfl
  obtain ⟨j, fv⟩ := hp
  subst vf
  have saved (i : Nat) (hi : i < 16777216) := fv.1.saved i hi
  have tdEq : (Artifact.submission.readCommit ⟨.success, fin, 0, 0⟩).2 =
      rd (view fin) 8589934592 (8*4026531840) := read_view fin 8589934592 4026531840 (by decide)
  have slot (d l : Nat) (h : 8*d+l ≤ 8*4026531840) :
      (Artifact.submission.readCommit ⟨.success, fin, 0, 0⟩).2.extractLsb' (8*d) l =
        rd (view fin) (8589934592+d) l := by
    rw [tdEq]; exact slice _ _ _ h
  refine ⟨fin, run, ?_, ?_⟩
  · have e : (Artifact.submission.readCommit ⟨.success, fin, 0, 0⟩).1 = rd (view fin) 4294971392 256 :=
      read_view fin 4294971392 32 (by decide)
    rw [e]
    have r := fv.2
    have kn := (fv.1.heap 1 le_rfl (by decide)).1
    simp only [show ¬ TagC 1 by decide, if_false] at kn
    exact r.trans kn
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have hi : i.val < 16777216 := i.isLt
      rw [slot _ _ (by unfold rowOffset; omega)]
      have e := (saved i.val hi).1
      rw [msgOf_dig] at e
      unfold dgAt at e; rw [dif_pos hi] at e
      rw [show 8589934592 + rowOffset i.val = spanAt i.val by unfold rowOffset spanAt; omega]
      exact e
    · intro n hn hi nt
      rw [slot _ _ (by omega)]
      have kn := (fv.1.heap n hn hi).1
      have nt' : ¬ TagC n := by unfold TagC; unfold GradedTwoPermutation.Sampling.C18.TagClass at nt; exact nt
      simp only [nt', if_false] at kn
      rw [show 8589934592 + 32*n = nodeAt n by unfold nodeAt; omega]
      exact kn
    · intro n hn hi
      rw [slot _ _ (by omega), show 8589934592 + 32*n = nodeAt n by unfold nodeAt; omega]
      have kk := (fv.1.heap n hn hi).1
      have treeEq : tree n = graftHeap o m k n := rfl
      rw [treeEq] at kk
      by_cases t : TagC n
      · simp only [t, ite_true] at kk
        obtain ⟨kLo, kHi⟩ := kk
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        rw [GradedParent.C2.T.drop240, GradedParent.C2.T.drop240,
          BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
        simp only [hj, decide_true, Bool.true_and, Nat.zero_add]
        rw [GradedParent.C2.T.swapW23_getLsbD _ j (by omega),
          GradedParent.C2.T.swapW23_getLsbD _ j (by omega)]
        by_cases h1 : j < 128
        · simp only [h1, ↓reduceIte]
          have e := part (m := view fin) (a := nodeAt n) (v := rd (view fin) (nodeAt n) 256) rfl 0 (l := 176) (by decide)
          rw [Nat.add_zero] at e
          have hbit := congrArg (fun u : BitVec 176 => u.getLsbD j) (e.symm.trans kLo)
          simpa [BitVec.getLsbD_extractLsb', show j < 176 by omega] using hbit
        · by_cases h2 : j < 192
          · simp only [h1, h2, ↓reduceIte]
            have e := part (m := view fin) (a := nodeAt n) (v := rd (view fin) (nodeAt n) 256) rfl 24 (l := 64) (by decide)
            have hbit := congrArg (fun u : BitVec 64 => u.getLsbD (j - 128)) (e.symm.trans kHi)
            simpa [BitVec.getLsbD_extractLsb', show j - 128 < 64 by omega,
              show 192 + (j - 128) = j + 64 by omega] using hbit
          · simp only [h1, h2, ↓reduceIte]
            have e := part (m := view fin) (a := nodeAt n) (v := rd (view fin) (nodeAt n) 256) rfl 0 (l := 176) (by decide)
            rw [Nat.add_zero] at e
            have hbit := congrArg (fun u : BitVec 176 => u.getLsbD (j - 64)) (e.symm.trans kLo)
            simpa [BitVec.getLsbD_extractLsb', show j - 64 < 176 by omega] using hbit
      · simp only [t, ite_false] at kk
        rw [kk]; rfl
    · rw [slot _ _ (by unfold keyOffset; omega)]
      have e := (saved 0 (by decide)).2
      rw [msgOf_key] at e
      rw [show 8589934592 + keyOffset = keyAt by unfold keyOffset keyAt; omega]
      exact e

end GT
