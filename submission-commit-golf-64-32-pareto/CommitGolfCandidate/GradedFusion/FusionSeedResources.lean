import CommitGolfCandidate.GradedReference.C8Open
import CommitGolfCandidate.GradedFusion.FusionSeedFront

namespace GradedParent.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedTwoPermutation GradedTwoPermutation.RV64
open GradedTwoPermutation.Sampling
open GradedParent.C7 (AS Sim arun AValid IDXw ww_same ww_ne arun_append arun_get_of_not_mem sim_setPC)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

theorem fusion_open_all (td : TD) (P : Positions) (seed : MachineState) (hs : Sim seed (oa0 td P)) (hp : seed.pc.toNat = 4096) (ans : Ans) (cs : Coins) :
    ORuns ⟨seed, ans, cs⟩ (fun c' cy k => k = P.card ∧ cy + 1 = oCyc P ∧
      fetch oimg c'.st = some (.base .ECALL) ∧ c'.st.getReg .x5 = 1 ∧ c'.st.getReg .x10 = 0 ∧
      c'.st.getReg .x11 = BitVec.ofNat 64 (oLen P)) := by
  by_cases hK : P.card = 0
  · refine (fusion_open_empty td P seed hs hp hK ans cs).mono ?_
    rintro c' cy k ⟨hk, hcy, -, -, hpc, h5, h10, h11⟩
    refine ⟨by omega, ?_, fetch_oat hpc (by decide) ((codeAt_oFront 10 (by decide)).trans (by decide)), h5, h10, ?_⟩
    · rw [oCyc, ite_eq_left hK]; omega
    · rw [h11, oLen, ite_eq_left hK]; decide
  · have hK1 : 1 ≤ P.card := by omega
    have cE : oprog.getD 5011 .ECALL = .ECALL := (codeAt_oTail 399 (by decide)).trans (by decide)
    have hoT : oT P = 610 * P.card + fT P (FC P) := rfl
    refine (fusion_open_front td P seed hs hp hK1 ans cs).bind ?_
    rintro ⟨st0', ans0, cs0⟩ cy0 k0 ⟨hk0, hcy0, -, -, a0, hs0, hpc0, ri0⟩
    refine (rec_loop td P P.card 0 ans0 cs0 st0' a0 (by omega) hs0 hpc0 ri0).bind ?_
    rintro ⟨st1, ans1, cs1⟩ cy1 k1 ⟨hk1, hcy1, a1, hs1, hpc1, re⟩
    refine (fr_entry P ans1 cs1 hs1 hpc1 re).bind ?_
    rintro ⟨st2, ans2, cs2⟩ cy2 k2 ⟨hk2, hcy2, a2, hs2, h⟩
    rcases h with ⟨h0, hpc2, fe⟩ | ⟨hpos, hpc2, fi⟩
    · refine (flush P ans2 cs2 hs2 hpc2 fe).mono ?_
      rintro c' cy k ⟨hk, hcy, hpc, h5, h10, h11⟩
      refine ⟨by omega, ?_, fetch_oat hpc (by decide) cE, h5, h10, by rw [h11, oLen, ite_eq_right hK]⟩
      have e0 : fT P (FC P) = 0 := by rw [h0]; exact fT_zero P
      rw [oCyc, ite_eq_right hK]
      generalize (if oT P % 64 = 0 then 0 else 1) = e at hcy ⊢
      omega
    · refine (fr_loop P (FC P) 0 ans2 cs2 st2 a2 (by omega) hs2 hpc2 fi).bind ?_
      rintro ⟨st3, ans3, cs3⟩ cy3 k3 ⟨hk3, hcy3, a3, hs3, hpc3, fe⟩
      refine (flush P ans3 cs3 hs3 hpc3 fe).mono ?_
      rintro c' cy k ⟨hk, hcy, hpc, h5, h10, h11⟩
      refine ⟨by omega, ?_, fetch_oat hpc (by decide) cE, h5, h10, by rw [h11, oLen, ite_eq_right hK]⟩
      rw [fT_zero] at hcy3
      rw [oCyc, ite_eq_right hK]
      generalize (if oT P % 64 = 0 then 0 else 1) = e at hcy ⊢
      omega

theorem fusion_opening_exec (td : TD) (P : Positions) (seed : MachineState) (hs : Sim seed (oa0 td P)) (hp : seed.pc.toNat = 4096) (fuel : Nat) (enough : oCyc P ≤ fuel) (r : Execution)
    (hr : r ∈ support (execute oimg fuel seed true)) :
    r.exit = .success ∧ r.oracleCalls = P.card ∧ r.cycles = oCyc P ∧
      r.state.getReg .x11 = BitVec.ofNat 64 (oLen P) := by
  obtain ⟨ans, cs, hg⟩ := support_gexec oimg _ _ _ r hr
  obtain ⟨m, c', cy, k, g, hk, hcy, hf, h5, h10, h11⟩ := fusion_open_all td P seed hs hp ans cs
  have hm := GRun.steps_le g
  have hb := enough
  rw [show fuel = m + ((fuel - m - 1) + 1) by omega] at hg
  have e : gexec oimg ans cs (m + ((fuel - m - 1) + 1)) (seed) true =
      ((⟨if c'.st.getReg .x10 = 0 then .success else .failure, c'.st, 1, 0⟩ : Execution).charge cy k, false) :=
    gexec_of_run g _ true hf h5
  rw [e] at hg
  have hr' : r = ⟨.success, c'.st, cy + 1, k⟩ := by
    rw [← hg]; simp [h10, Execution.charge]
  subst hr'
  exact ⟨rfl, hk, by omega, h11⟩

end GradedParent.C8
