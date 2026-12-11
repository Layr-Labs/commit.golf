import CommitGolfCandidate.GradedReference.C9OCtl
import CommitGolfCandidate.GradedFusion.FusionSeedResources

namespace GradedParent.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedTwoPermutation GradedTwoPermutation.RV64
open GradedTwoPermutation.Sampling
open GradedParent.C7 (AS Sim MEq arun AValid IDXw ww_same ww_ne arun_append arun_get_of_not_mem sim_setPC
  wwin_out)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

theorem fusion_open_front_x (td : TD) (P : Positions) (seed : MachineState) (hs : Sim seed (oa0 td P)) (hp : seed.pc.toNat = 4096) (hK : 1 ≤ P.card) (ans : Ans) (cs : Coins) :
    ORuns ⟨seed, ans, cs⟩ (fun c' cy k => k = 0 ∧ cy = 4630 + 6 * P.card ∧ c'.ans = ans ∧ c'.cs = cs ∧
      ∃ a, Sim c'.st a ∧ c'.st.pc.toNat = 4096 + 4 * 4637 ∧ RI td P 0 a ∧ a.get .x23 = 0) := by
  obtain ⟨fo, -⟩ := s0_facts td P
  have hK2 := cardO_le P
  have c0 : OCodeAt 0 s0 := OCodeAt.sub (k := 0) (m := 0) codeAt_oFront (by decide) (by decide)
  have c6 : oprog.getD 6 .ECALL = .BNE .x18 .x0 20#13 := codeAt_oFront 6 (by decide)
  have c11 : OCodeAt 11 s1 := OCodeAt.sub (k := 0) (m := 11) codeAt_oFront (by decide) (by decide)
  refine oruns_straight_then hs hp (ovalid_of_avalid _ s0 rfl ⟨trivial, trivial, trivial, trivial,
    trivial, trivial, trivial⟩) rfl c0 (by decide) ?_
  intro st1 hs1 hpc1
  rw [← orun_arun _ s0 rfl] at fo
  refine ORuns.step0 (gstep_bne hs1 hpc1 (by decide) c6) ?_
  have hb : ((orun (oa0 td P) s0).get .x18 != (orun (oa0 td P) s0).get .x0) = true := by
    rw [fo.x18, AS.get_x0, bne_iff_ne]
    intro e
    have h1 := congrArg BitVec.toNat e
    have h0 : (0 : BitVec 64).toNat = 0 := rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h0] at h1
    omega
  simp only [hb, ↓reduceIte]
  have hpc2 : (st1.setPC (st1.pc + signExtend13 20#13)).pc.toNat = 4096 + 4 * 11 := by
    show (st1.pc + signExtend13 20#13).toNat = _
    exact (opc_fwd hpc1 (d := 5) (by decide) (by decide)).trans (by decide)
  refine oruns_straight_then (sim_setPC hs1 _) hpc2 (ovalid_of_avalid _ s1 rfl ⟨trivial, trivial, trivial, trivial,
    trivial⟩) rfl c11 (by decide) ?_
  intro st2 hs2 hpc3
  have ol := front_ol td P hK
  rw [← orun_arun _ s0 rfl, ← orun_arun _ s1 rfl] at ol
  refine (ml_loop td P ans cs P.card 0 st2 _ (by omega) hs2 hpc3 ol).bind ?_
  rintro ⟨c3st, c3ans, c3cs⟩ cy3 k3 ⟨hk3, hcy3, ha3, hcs3, a3, hs3, hpc4, ms⟩
  obtain ⟨v, ri⟩ := front_RI td P hK ms
  rw [← orun_arun a3 frontS frontS_straight] at ri
  change c3ans = ans at ha3
  change c3cs = cs at hcs3
  change Sim c3st a3 at hs3
  change c3st.pc.toNat = 4096 + 4 * 21 at hpc4
  subst ha3 hcs3
  refine oruns_straight hs3 hpc4 (ovalid_of_avalid a3 frontS frontS_straight v) (ostraight_all frontS_straight)
    codeAt_frontS (by rw [frontS_length]; omega) ?_
  intro st4 hs4 hpc5
  refine ⟨by omega, ?_, rfl, rfl, _, hs4, by rw [hpc5, frontS_length], ri, frontS_x23 a3⟩
  rw [frontS_cost, hcy3, show ocost s0 = 6 from rfl, show ocost s1 = 4 from rfl]
  omega

set_option maxRecDepth 65536 in

theorem fusion_open_all_x (td : TD) (P : Positions) (seed : MachineState) (hs : Sim seed (oa0 td P)) (hp : seed.pc.toNat = 4096) (hK : 1 ≤ P.card) (ans : Ans) (hA : (fun i => ans (i + 1)) = ans)
    (cs : Coins) (Q Qf : Nat → AS → Prop) (F : Memory → Prop)
    (q0 : ∀ a, RI td P 0 a → a.get .x23 = 0 → Q 0 a)
    (qs : ∀ j a, RI td P j a → Q j a → Q (j + 1) (rOut (ans 0 (invQ (arun a s1R).m (recQ a))) a))
    (qe : ∀ a, RE P a → Q P.card a → Qf 0 (arun a [.ADDI .x6 .x20 2560#12]))
    (qf : ∀ i a, FI P i a → Qf i a → Qf (i + 1) (frOut a))
    (qF : ∀ a, FE P a → Qf (FC P) a → F (fM P a)) :
    ORuns ⟨seed, ans, cs⟩ (fun c' cy k => k = P.card ∧ cy + 1 = oCyc P ∧
      fetch oimg c'.st = some (.base .ECALL) ∧ c'.st.getReg .x5 = 1 ∧ c'.st.getReg .x10 = 0 ∧
      c'.st.getReg .x11 = BitVec.ofNat 64 (oLen P) ∧ ∃ M, MEq c'.st M ∧ F M) := by
  have hK0 : ¬ P.card = 0 := by omega
  have cE : oprog.getD 5011 .ECALL = .ECALL := (codeAt_oTail 399 (by decide)).trans (by decide)
  have hoT : oT P = 610 * P.card + fT P (FC P) := rfl
  refine (fusion_open_front_x td P seed hs hp hK ans cs).bind ?_
  rintro ⟨st0', ans0, cs0⟩ cy0 k0 ⟨hk0, hcy0, ha0, hcs0, a0, hs0, hpc0, ri0, z0⟩
  change ans0 = ans at ha0
  change cs0 = cs at hcs0
  subst ha0 hcs0
  refine (rec_loop_x td P ans0 hA Q qs P.card 0 cs0 st0' a0 (by omega) hs0 hpc0 ri0 (q0 a0 ri0 z0)).bind ?_
  rintro ⟨st1, ans1, cs1⟩ cy1 k1 ⟨hk1, hcy1, ha1, hcs1, a1, hs1, hpc1, re, q1⟩
  change ans1 = ans0 at ha1
  change cs1 = cs0 at hcs1
  subst ha1 hcs1
  refine (fr_entry_x P ans1 cs1 hs1 hpc1 re).bind ?_
  rintro ⟨st2, ans2, cs2⟩ cy2 k2 ⟨hk2, hcy2, ha2, hcs2, a2, hs2, e2, h⟩
  change ans2 = ans1 at ha2
  change cs2 = cs1 at hcs2
  subst ha2 hcs2
  have qe2 : Qf 0 a2 := by rw [e2]; exact qe a1 re q1
  rcases h with ⟨h0, hpc2, fe⟩ | ⟨hpos, hpc2, fi⟩
  · refine (flush_x P ans2 cs2 hs2 hpc2 fe).mono ?_
    rintro c' cy k ⟨hk, hcy, hpc, h5, h10, h11, -, -, hm⟩
    refine ⟨by omega, ?_, fetch_oat hpc (by decide) cE, h5, h10, by rw [h11, oLen, ite_eq_right hK0], _, hm,
      qF a2 fe (by rw [h0]; exact qe2)⟩
    have e0 : fT P (FC P) = 0 := by rw [h0]; exact fT_zero P
    rw [oCyc, ite_eq_right hK0]
    generalize (if oT P % 64 = 0 then 0 else 1) = e at hcy ⊢
    omega
  · refine (fr_loop_x P Qf qf (FC P) 0 ans2 cs2 st2 a2 (by omega) hs2 hpc2 fi qe2).bind ?_
    rintro ⟨st3, ans3, cs3⟩ cy3 k3 ⟨hk3, hcy3, ha3, hcs3, a3, hs3, hpc3, fe, q3⟩
    change ans3 = ans2 at ha3
    change cs3 = cs2 at hcs3
    subst ha3 hcs3
    refine (flush_x P ans3 cs3 hs3 hpc3 fe).mono ?_
    rintro c' cy k ⟨hk, hcy, hpc, h5, h10, h11, -, -, hm⟩
    refine ⟨by omega, ?_, fetch_oat hpc (by decide) cE, h5, h10, by rw [h11, oLen, ite_eq_right hK0], _, hm,
      qF a3 fe q3⟩
    rw [fT_zero] at hcy3
    rw [oCyc, ite_eq_right hK0]
    generalize (if oT P % 64 = 0 then 0 else 1) = e at hcy ⊢
    omega

theorem fusion_opening_fixed_x (oracle : Oracle) (td : TD) (P : Positions) (seed : MachineState) (hs : Sim seed (oa0 td P)) (hp : seed.pc.toNat = 4096) (fuel : Nat) (enough : oCyc P ≤ fuel) (hK : 1 ≤ P.card)
    (Q Qf : Nat → AS → Prop) (F : Memory → Prop)
    (q0 : ∀ a, RI td P 0 a → a.get .x23 = 0 → Q 0 a)
    (qs : ∀ j a, RI td P j a → Q j a → Q (j + 1) (rOut (oracleAns oracle 0 (invQ (arun a s1R).m (recQ a))) a))
    (qe : ∀ a, RE P a → Q P.card a → Qf 0 (arun a [.ADDI .x6 .x20 2560#12]))
    (qf : ∀ i a, FI P i a → Qf i a → Qf (i + 1) (frOut a))
    (qF : ∀ a, FE P a → Qf (FC P) a → F (fM P a)) :
    ∃ (st : MachineState) (cy k : Nat), fixedOracleRun oracle (execute oimg fuel seed true) =
      pure ⟨.success, st, cy, k⟩ ∧ st.getReg .x11 = BitVec.ofNat 64 (oLen P) ∧ ∃ M, MEq st M ∧ F M := by
  obtain ⟨m, c', cy, k, g, hk, hcy, hf, h5, h10, h11, M, hM, hF⟩ :=
    fusion_open_all_x td P seed hs hp hK (oracleAns oracle) rfl (fun _ => 0) Q Qf F q0 qs qe qf qF
  have hm := GRun.steps_le g
  have hb := enough
  rw [show fuel = m + ((fuel - m - 1) + 1) by omega]
  have e := gexec_of_run g (fuel - m - 1) true hf h5
  rw [fixed_gexec oracle oimg _ _ true (fun _ => 0) (by rw [e])]
  rw [e]
  refine ⟨c'.st, 1 + cy, 0 + k, ?_, h11, M, hM, hF⟩
  simp [h10, Execution.charge]
  try omega

end GradedParent.C8
