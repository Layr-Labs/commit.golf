import CommitGolfCandidate.W64C7HonestRecordHeap

namespace CommitGolfCandidate.W64C7.HonestRecord
open CommitGolfCandidate.W64C7.Honest (tree)
open TwoPermutationPrototype.Sampling (CompleteSaltTape)
open CommitGolfCandidate.W64C7.CheckCompose (levelCallsSum)
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.Grouped (wordPC)
open GradedParent.C2.T
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open CommitGolfCandidate.W64C7
open CommitGolfCandidate.W64C7.Check
open CommitGolfCandidate.W64C7.CheckCode (cimg)
open CommitGolfCandidate.W64C7.CheckBits (STATE_BUF PROOF_BASE skipL2Post se12_ofNat_lt)
open CommitGolfCandidate.W64C7.CheckUnpack (REC_BUF)
open CommitGolfCandidate.W64C7.CheckHard (OUT_BUF PAIR_BUF readBuf32)
open CommitGolfCandidate.W64C7.CheckCap (MARK_BUF NODE_BUF)
open CommitGolfCandidate.W64C7.CheckRec (SCRATCH_A SALT_BUF QUART_BUF QUART_BASE TAG_OFF_BASE
  INDICES_BASE VALUES_BASE path_append levelCalls)
open CommitGolfCandidate.W64C7.CheckBits (exec_step_one ord_addi)
abbrev Canonical := GradedParent.C2.T.Rows.Canonical

set_option Elab.async false
set_option autoImplicit false
attribute [local irreducible] execute

private theorem path_mono_local {s1 s2 : Nat → Nat → State → State → Prop}
    (h : ∀ n ht a b, s1 n ht a b → s2 n ht a b)
    {n ht len : Nat} {a b : State}
    (p : GradedParent.C2.T.Rows.Path s1 n ht len a b) :
    GradedParent.C2.T.Rows.Path s2 n ht len a b := by
  induction p with
  | done n ht v => exact GradedParent.C2.T.Rows.Path.done n ht v
  | next st _ ih => exact GradedParent.C2.T.Rows.Path.next (h _ _ _ _ st) ih

private theorem check_eval_compose_charge (oracle : Oracle) (s t u : MachineState)
    (n1 c1 n2 c2 fuel : Nat) (r1 r2 : List PublicRow) (k1 k2 : Nat)
    (h1 : ∀ f,
      let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
      checkEvaluation oracle (recordRows (execute cimg (n1 + f) s false)) =
        ((rest.1.1.charge c1 k1, r1 ++ rest.1.2), k1 + rest.2))
    (h2 : ∀ f,
      let rest := checkEvaluation oracle (recordRows (execute cimg f u false))
      checkEvaluation oracle (recordRows (execute cimg (n2 + f) t false)) =
        ((rest.1.1.charge c2 k2, r2 ++ rest.1.2), k2 + rest.2)) :
    let rest := checkEvaluation oracle (recordRows (execute cimg fuel u false))
    checkEvaluation oracle (recordRows (execute cimg ((n1 + n2) + fuel) s false)) =
      ((rest.1.1.charge (c1 + c2) (k1 + k2), (r1 ++ r2) ++ rest.1.2), (k1 + k2) + rest.2) := by
  intro rest
  rw [Nat.add_assoc, h1 (n2 + fuel), h2 fuel]
  rcases hres : checkEvaluation oracle (recordRows (execute cimg fuel u false)) with ⟨⟨ex, rows⟩, calls⟩
  cases ex
  simp only [rest, hres, Execution.charge, List.append_assoc, Nat.add_assoc]

set_option maxHeartbeats 900000 in
theorem climb_loop_value (oracle : Oracle) (m : Message) (salts : TwoPermutationPrototype.Sampling.CompleteSaltTape) (pos : Index) (n : Nat) :
    ∀ (s : MachineState) (node : Nat),
      1 ≤ n → n ≤ 14 →
      (n ≤ 8 → Canonical (readBuf32 s OUT_BUF)) →
      (n = 9 → (readBuf32 s OUT_BUF).extractLsb' 240 16 = 0) →
      s.pc = wordPC 63 →
      s.getReg .x5 = 0 →
      s.getReg .x6 = BitVec.ofNat 64 node →
      s.getReg .x11 = BitVec.ofNat 64 64 →
      s.getReg .x13 = 0 →
      s.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112 + 32 * (14 - n)) →
      s.getReg .x23 = BitVec.ofNat 64 OUT_BUF →
      s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF →
      s.getReg .x29 = BitVec.ofNat 64 n →
      node < 2 ^ 23 →
      node = address pos n →
      readBuf32 s OUT_BUF = tree oracle m salts node →
      (∀ i, 1 ≤ i → i ≤ n → readBuf32 s (REC_BUF + 112 + 32 * (14 - i)) =
        tree oracle m salts (address pos i ^^^ 1)) →
      ∃ (t : MachineState) (rows_c : List PublicRow) (steps cyc : Nat),
        t.pc = wordPC 240 ∧
        t.getReg .x6 = BitVec.ofNat 64 (node / 2 ^ n) ∧
        t.getReg .x29 = 0 ∧
        GradedParent.C2.T.Rows.Path (CheckRec.C7Step rows_c) node (14 - n) n
          (readBuf32 s OUT_BUF) (readBuf32 t OUT_BUF) ∧
        Canonical (readBuf32 t OUT_BUF) ∧
        readBuf32 t OUT_BUF = tree oracle m salts (address pos 0) ∧
        steps ≤ 520 * n ∧ cyc ≤ 600 * n ∧
        (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x21 → r ≠ .x28 → r ≠ .x29 →
              r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
        (∀ b < 2 ^ 64, (b < OUT_BUF ∨ PAIR_BUF + 64 ≤ b) →
          t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
        (∀ f : Nat,
          let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
          checkEvaluation oracle (recordRows (execute cimg (steps + f) s false)) =
            ((rest.1.1.charge cyc (levelCallsSum n), rows_c ++ rest.1.2),
             levelCallsSum n + rest.2)) := by
  induction n with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro s node _ hhi hcan h9 hpc hx5 hx6 hx11 hx13 hx21 hx23 hx24 hx29 hnode heq hv hsib
    obtain ⟨t1, rows1, st1, cy1, hp1, h6_1, h21_1, h29_1, hstep1, hval1, h10_1, hcan_1,
            hst1, hcy1, hreg1, hmem1, hex1⟩ :=
      HonestSteps.level_step_value oracle s (k + 1) node (by omega) hhi hcan h9
        hpc hx5 hx6 hx11 hx13 hx21 hx23 hx24 hx29 hnode
    have hnext : readBuf32 t1 OUT_BUF = tree oracle m salts (address pos k) := by
      dsimp only at hval1
      rw [hsib (k+1) (by omega) le_rfl, hv, heq] at hval1
      exact (hval1 (address_width oracle m salts pos _ (by omega) hhi)).trans
        (step_tree oracle m salts pos _ (by omega) hhi)
    cases k with
    | zero =>
      simp only [ite_true, Nat.sub_self] at hp1 h29_1
      refine ⟨t1, rows1, st1, cy1, hp1, by simpa using h6_1, h29_1, ?_, hcan_1 (by omega), hnext,
        by simpa using hst1, by simpa using hcy1, hreg1, hmem1, ?_⟩
      · exact GradedParent.C2.T.Rows.Path.next hstep1
          (by simpa using GradedParent.C2.T.Rows.Path.done (node / 2) 14 (readBuf32 t1 OUT_BUF))
      · intro f
        simpa [levelCallsSum] using hex1 f
    | succ k' =>
      have hne1 : k' + 1 + 1 ≠ 1 := by omega
      simp only [hne1, ite_false] at hp1
      have h21_next : t1.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112 + 32 * (14 - (k' + 1))) := by
        rw [h21_1]; congr 1; exact (by omega : REC_BUF + 112 + 32 * (14 - (k' + 1 + 1) + 1) = REC_BUF + 112 + 32 * (14 - (k' + 1)))
      have h29_next : t1.getReg .x29 = BitVec.ofNat 64 (k' + 1) := by
        rw [h29_1]; congr 1
      have hcan_next : k' + 1 ≤ 8 → Canonical (readBuf32 t1 OUT_BUF) := fun h =>
        hcan_1 (by omega)
      have h9_next : k' + 1 = 9 → (readBuf32 t1 OUT_BUF).extractLsb' 240 16 = 0 := fun h =>
        h10_1 (by omega)
      have hnode2 : node / 2 = address pos (k' + 1) := by
        rw [heq, address_step _ _ (by omega) hhi]
        rfl
      have hsib2 : ∀ i, 1 ≤ i → i ≤ k' + 1 → readBuf32 t1 (REC_BUF + 112 + 32 * (14 - i)) =
          tree oracle m salts (address pos i ^^^ 1) := by
        intro i hi hi'
        rw [← hsib i hi (by omega)]
        apply CheckHard.readBuffer_congr
        intro j hj
        exact hmem1 _ (by unfold REC_BUF; omega) (Or.inr (by unfold REC_BUF HonestSteps.PAIR_BUF PAIR_BUF; omega))
      obtain ⟨t2, rows2, st2, cy2, hp2, h6_2, h29_2, hpath2, hcan2, hval2, hst2, hcy2, hreg2, hmem2, hex2⟩ :=
        ih t1 (node / 2) (by omega) (by omega) hcan_next h9_next hp1
          ((hreg1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hx5)
          h6_1
          ((hreg1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hx11)
          ((hreg1 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hx13)
          h21_next
          ((hreg1 .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hx23)
          ((hreg1 .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hx24)
          h29_next
          (by omega) hnode2 (by rw [hnode2]; exact hnext) hsib2
      refine ⟨t2, rows1 ++ rows2, st1 + st2, cy1 + cy2, hp2, ?_, h29_2, ?_, hcan2, hval2,
        by omega, by omega,
        fun r h6 h7 h10 h12 h21 h28 h29 h30 h31 =>
          (hreg2 r h6 h7 h10 h12 h21 h28 h29 h30 h31).trans
            (hreg1 r h6 h7 h10 h12 h21 h28 h29 h30 h31),
        fun b hb hdis => (hmem2 b hb hdis).trans (hmem1 b hb hdis),
        fun f => ?_⟩
      · rw [h6_2]; congr 1
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      · have hs1 : CheckRec.C7Step (rows1 ++ rows2) node (14 - (k' + 1 + 1))
            (readBuf32 s OUT_BUF) (readBuf32 t1 OUT_BUF) :=
          CheckRec.c7Step_mono (fun _ h => List.mem_append_left rows2 h) hstep1
        have hp2' : GradedParent.C2.T.Rows.Path (CheckRec.C7Step (rows1 ++ rows2)) (node / 2)
            (14 - (k' + 1 + 1) + 1) (k' + 1) (readBuf32 t1 OUT_BUF) (readBuf32 t2 OUT_BUF) := by
          have heq_h : 14 - (k' + 1 + 1) + 1 = 14 - (k' + 1) := by omega
          rw [heq_h]
          exact path_mono_local
            (fun _ _ _ _ st => CheckRec.c7Step_mono (fun _ h => List.mem_append_right rows1 h) st)
            hpath2
        exact GradedParent.C2.T.Rows.Path.next hs1 hp2'
      · have hcomp := check_eval_compose_charge oracle s t1 t2 st1 cy1 st2 cy2 f rows1 rows2
          (levelCalls (k' + 1 + 1)) (levelCallsSum (k' + 1)) hex1 hex2
        simpa [levelCallsSum, Nat.add_assoc] using hcomp


end CommitGolfCandidate.W64C7.HonestRecord
