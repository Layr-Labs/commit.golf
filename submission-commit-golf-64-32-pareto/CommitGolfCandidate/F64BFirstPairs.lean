import CommitGolfCandidate.F64BWordsOne
import CommitGolfCandidate.F64BWordsTwo
import CommitGolfCandidate.F64BWordsThree
namespace CommitGolfCandidate.F64.BFirstPairs
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.RV64.C3Leaves (address_up address_down addi_mem addi_pc word_access memoryView_congr)
open TwoPermutationPrototype (writeWindow)
open Relocate (Plain Listed move)
open PairedLeaf
open BLeaf (pat1 stream1 listedOld1 pass1 pat2 stream2 listedOld2 pass2 pat3 stream3 listedOld3 pass3)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode pass1Det pass2Det pass3Det
set_option pp.maxSteps 950

theorem leafBlockDet_facts (o : Oracle) (m : Nat) (hm : m < 2048) (s : MachineState) (ws : List PairWord)
    (hlen : ws.length = 4096) (hx10 : s.getReg .x10 = wordAddress (E0 (4 * m)))
    (hx20 : s.getReg .x20 = wordAddress (D0 (4 * m) - 25)) :
    let u := leafBlockDet o m s ws
    u.pc = cpc 116796 ∧
    u.getReg .x5 = 0 ∧
    u.getReg .x18 = wordAddress (E0 (4 * m)) ∧
    u.getReg .x20 = wordAddress (D0 (4 * m) - 25) ∧
    u.getReg .x12 = wordAddress (D0 (4 * (m + 1)) - 25) ∧
    (∀ r : Reg, r ≠ .x5 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x18 → u.getReg r = s.getReg r) ∧
    (∀ k (hk : k < 4), ∀ p (hp : p < 1024), ∀ w,
      pairR (E0 (4 * m + k) + 64 * p) (D0 (4 * m + k) + 50 * p) w →
      memoryView u w = pairMem o.compression (fun x => o.permutation x)
        (E0 (4 * m + k) + 64 * p) (D0 (4 * m + k) + 50 * p) (ws[1024 * k + p]'(by omega)) (memoryView s) w) ∧
    (∀ w < 2 ^ 33, (∀ k < 4, ∀ p < 1024, ¬ pairR (E0 (4 * m + k) + 64 * p) (D0 (4 * m + k) + 50 * p) w) →
      memoryView u w = memoryView s w) := by
  intro u
  let s1 := Entry.runOpsC s prologueOpsB
  let t1 := pass1Det4 o.compression m s1
  let s2 := Entry.runOpsC t1 p12OpsB
  let t2 := pass2Det4 m ws s2
  let s3 := Entry.runOpsC t2 p23OpsB
  let P := fun x => o.permutation x
  obtain ⟨s1K, s1_18, t1K, t1In, t1Out⟩ := meaningOne o m hm s hx10
  obtain ⟨s2K, t2K, t2In, t2Out⟩ := meaningTwo m hm t1 ws hlen
  obtain ⟨s3K, uK, uIn3, uOut3, selector, target⟩ := meaningThree o m hm t2
  refine ⟨rfl, selector, ?_, ?_, target, ?_, ?_, ?_⟩
  · exact (uK .x18 (by decide) (by decide)).trans ((s3K .x18 (by decide) (by decide) (by decide)).trans
      ((t2K .x18 (by decide)).trans ((s2K .x18 (by decide) (by decide)).trans
        ((t1K .x18 (by decide) (by decide)).trans s1_18))))
  · exact (uK .x20 (by decide) (by decide)).trans ((s3K .x20 (by decide) (by decide) (by decide)).trans
      ((t2K .x20 (by decide)).trans ((s2K .x20 (by decide) (by decide)).trans
        ((t1K .x20 (by decide) (by decide)).trans ((s1K .x20 (by decide) (by decide) (by decide) (by decide)).trans hx20)))))
  · intro r h5 h10 h11 h12 h13 h18
    exact (uK r h10 h12).trans ((s3K r h5 h11 h13).trans
      ((t2K r h10).trans ((s2K r h5 h11).trans ((t1K r h10 h12).trans (s1K r h5 h11 h13 h18)))))
  · intro k hk p hp w hw
    apply (uIn3 k hk p hp w hw).trans
    unfold pairMem
    apply p3_mem_local P _ _ _ _ (fun v hv => ?_) w hw
    have vb : v < 2 ^ 33 := by unfold pairR msgR E0 D0 replyW at hv; omega
    rcases hv with hmsg | hrep
    · exact (t2In k hk p hp v hmsg).trans (write_window_pt _ _ (t1In k hk p hp v hmsg))
    · have notMsg : ∀ k' < 4, ∀ q < 1024, ¬ msgR (E0 (4 * m + k') + 64 * q) v := by
        intro k' hk' q hq h
        unfold msgR E0 at h
        unfold D0 replyW at hrep
        omega
      apply (t2Out v vb notMsg).trans
      apply (t1Out v vb notMsg).trans
      rw [write_window_off _ _ _ _ (by simp only [msgR, E0, D0, replyW] at hrep ⊢; omega),
          p1_mem_frame _ _ _ _ (by simp only [msgR, E0, D0, replyW] at hrep ⊢; omega)]
  · intro w wb out
    have notMsg : ∀ k < 4, ∀ p < 1024, ¬ msgR (E0 (4 * m + k) + 64 * p) w :=
      fun k hk p hp h => out k hk p hp (Or.inl h)
    exact (uOut3 w wb out).trans ((t2Out w wb notMsg).trans (t1Out w wb notMsg))

end CommitGolfCandidate.F64.BFirstPairs
