import CommitGolfCandidate.GradedReference.C8Setup

namespace GradedParent.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedTwoPermutation GradedTwoPermutation.RV64
open GradedParent.C7 (AS Sim MEq arun AValid mbA IDXw ww_same ww_ne arun_append flPre flPre_length
  arun_get_of_not_mem sim_setPC)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

theorem fusion_open_empty (td : TD) (P : Positions) (seed : MachineState) (hs : Sim seed (oa0 td P)) (hp : seed.pc.toNat = 4096) (hK : P.card = 0) (ans : Ans) (cs : Coins) :
    ORuns ⟨seed, ans, cs⟩ (fun c' cy k => k = 0 ∧ cy = 10 ∧ c'.ans = ans ∧ c'.cs = cs ∧
      c'.st.pc.toNat = 4096 + 4 * 10 ∧ c'.st.getReg .x5 = 1 ∧ c'.st.getReg .x10 = 0 ∧ c'.st.getReg .x11 = 0) := by
  obtain ⟨fo, -⟩ := s0_facts td P
  have c0 : OCodeAt 0 s0 := OCodeAt.sub (k := 0) (m := 0) codeAt_oFront (by decide) (by decide)
  have c6 : oprog.getD 6 .ECALL = .BNE .x18 .x0 20#13 := codeAt_oFront 6 (by decide)
  have c7 : OCodeAt 7 sE := OCodeAt.sub (k := 0) (m := 7) codeAt_oFront (by decide) (by decide)
  refine oruns_straight_then hs hp (ovalid_of_avalid _ s0 rfl ⟨trivial, trivial, trivial, trivial,
    trivial, trivial, trivial⟩) rfl c0 (by decide) ?_
  intro st1 hs1 hpc1
  rw [← orun_arun _ s0 rfl] at fo
  refine ORuns.step0 (gstep_bne hs1 hpc1 (by decide) c6) ?_
  have hb : ((orun (oa0 td P) s0).get .x18 != (orun (oa0 td P) s0).get .x0) = false := by
    rw [fo.x18, hK, AS.get_x0]; rfl
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  refine oruns_straight (sim_setPC hs1 _) (by show (st1.pc + 4).toNat = _; exact opc_next hpc1 (by decide))
    (ovalid_of_avalid _ sE rfl ⟨trivial, trivial, trivial, trivial⟩) rfl c7 (by decide) ?_
  intro st2 hs2 hpc2
  refine ⟨rfl, rfl, rfl, rfl, hpc2, ?_, ?_, ?_⟩
  · rw [hs2.1]; rfl
  · rw [hs2.1]; rfl
  · rw [hs2.1]; rfl

theorem fusion_open_front (td : TD) (P : Positions) (seed : MachineState) (hs : Sim seed (oa0 td P)) (hp : seed.pc.toNat = 4096) (hK : 1 ≤ P.card) (ans : Ans) (cs : Coins) :
    ORuns ⟨seed, ans, cs⟩ (fun c' cy k => k = 0 ∧ cy = 4630 + 6 * P.card ∧ c'.ans = ans ∧ c'.cs = cs ∧
      ∃ a, Sim c'.st a ∧ c'.st.pc.toNat = 4096 + 4 * 4637 ∧ RI td P 0 a) := by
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
  refine ⟨by omega, ?_, rfl, rfl, _, hs4, by rw [hpc5, frontS_length], ri⟩
  rw [frontS_cost, hcy3, show ocost s0 = 6 from rfl, show ocost s1 = 4 from rfl]
  omega

end GradedParent.C8
