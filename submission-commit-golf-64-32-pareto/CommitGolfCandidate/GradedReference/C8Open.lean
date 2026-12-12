import CommitGolfCandidate.GradedReference.C8Fr
import CommitGolfCandidate.GradedReference.C8Cap

/-! # C8: every opening run of the frozen opener

* `fr_loop`, `fr_entry`, `flush`: the frontier loop, its entry and the final flush;
* `open_all`: from the initial state, exactly `k` calls and `oCyc P − 1` cycles to the halting
  `ECALL` with `a0 = 0` and `a1 = oLen P`;
* `opening_exec`: **every execution in the support** of the official opening run succeeds, makes
  exactly `k` calls, spends exactly `oCyc P` cycles and reports `oLen P` bytes;
* `oLen_split`: `oLen P = C4.splitLength k groups` for non-empty `P` — the executable output
  length is the split-codec length of the specification;
* `opening_runs`: success, `openingSucceeded`, the call budget, and for `k = BATCH` at most
  52,448 cycles and at most 66,760 proof bytes. -/

namespace GradedParent.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedTwoPermutation GradedTwoPermutation.RV64
open GradedTwoPermutation.Sampling
open GradedParent.C7 (AS Sim arun AValid IDXw ww_same ww_ne arun_append arun_get_of_not_mem sim_setPC)

set_option autoImplicit false

theorem fT_zero (P : Positions) : fT P 0 = 0 := by simp [fT]

theorem fT_le_succ (P : Positions) (i : Nat) : fT P i ≤ fT P (i + 1) := by
  unfold fT
  rw [List.take_add_one, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

theorem fT_mono (P : Positions) {i j : Nat} (h : i ≤ j) : fT P i ≤ fT P j := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (fT_le_succ P _)

theorem fT_full_le (P : Positions) : fT P (FC P) ≤ 46 * 255 :=
  (fT_le P _).trans (by have := FC_le P; omega)

/-- Total section-B bits. -/
def oT (P : Positions) : Nat := 610 * P.card + fT P (FC P)

/-! ### The frontier loop -/

theorem fr_loop (P : Positions) :
    ∀ d i (ans : Ans) (cs : Coins) (st : MachineState) (a : AS), i + d = FC P → Sim st a →
      st.pc.toNat = 4096 + 4 * 4977 → FI P i a →
      ORuns ⟨st, ans, cs⟩ (fun c' cy k => k = 0 ∧
        cy = 21 * d + 5 * ((610 * P.card + fT P (FC P)) / 64 - (610 * P.card + fT P i) / 64) ∧
        ∃ a', Sim c'.st a' ∧ c'.st.pc.toNat = 4096 + 4 * 5003 ∧ FE P a')
  | 0, i, _, _, _, _, hd, _, _, fi => absurd fi.il (by omega)
  | d + 1, i, ans, cs, st, a, hd, hs, hpc, fi => by
    refine (fr_step P i ans cs hs hpc fi).bind ?_
    rintro ⟨st1, ans1, cs1⟩ cy1 k1 ⟨hk1, hcy1, -, -, a1, hs1, h⟩
    have m1 : (610 * P.card + fT P i) / 64 ≤ (610 * P.card + fT P (i + 1)) / 64 :=
      Nat.div_le_div_right (by have := fT_le_succ P i; omega)
    rcases h with ⟨hlast, hpc1, fe⟩ | ⟨hmore, hpc1, fi1⟩
    · have hd0 : d = 0 := by omega
      subst hd0
      have e : fT P (FC P) = fT P (i + 1) := by rw [hlast]
      exact ORuns.refl ⟨by omega, by omega, a1, hs1, hpc1, fe⟩
    · refine (fr_loop P d (i + 1) ans1 cs1 st1 a1 (by omega) hs1 hpc1 fi1).mono ?_
      rintro c' cy k ⟨hk, hcy, rest⟩
      refine ⟨by omega, ?_, rest⟩
      have m2 : (610 * P.card + fT P (i + 1)) / 64 ≤ (610 * P.card + fT P (FC P)) / 64 :=
        Nat.div_le_div_right (by have := fT_mono P (show i + 1 ≤ FC P by omega); omega)
      omega

set_option maxRecDepth 65536 in
/-- Words 4975–4976: the frontier pointer, and the skip when there is no frontier node. -/
theorem fr_entry (P : Positions) (ans : Ans) (cs : Coins) {st : MachineState} {a : AS}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 4975) (re : RE P a) :
    ORuns ⟨st, ans, cs⟩ (fun c' cy k => k = 0 ∧ cy = 2 ∧ ∃ a', Sim c'.st a' ∧
      ((FC P = 0 ∧ c'.st.pc.toNat = 4096 + 4 * 5003 ∧ FE P a') ∨
       (0 < FC P ∧ c'.st.pc.toNat = 4096 + 4 * 4977 ∧ FI P 0 a'))) := by
  have hK := cardO_le P
  have hF := FC_le P
  have hPR : PRw = 1577059340 := rfl
  have c1 : OCodeAt 4975 [.ADDI .x6 .x20 2560#12] :=
    OCodeAt.sub (k := 4612) (m := 363) codeAt_oTail (by decide) (by decide)
  have cB : oprog.getD 4976 .ECALL = .BEQ .x6 .x3 108#13 := (codeAt_oTail 364 (by decide)).trans (by decide)
  refine oruns_straight_then hs hpc (ovalid_of_avalid a [.ADDI .x6 .x20 2560#12] rfl ⟨trivial, trivial⟩) rfl c1
    (by decide) ?_
  intro st1 hs1 hpc1
  rw [orun_arun _ _ rfl] at hs1
  set a1 := arun a [.ADDI .x6 .x20 2560#12] with ha1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 4976 := hpc1
  have a1x6 : a1.get .x6 = BitVec.ofNat 64 (8 * (64 + 0)) := by
    simp (disch := decide) only [ha1, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self]
    rw [re.x20]; decide
  have a1o : ∀ g, g ≠ .x6 → a1.get g = a.get g := fun g hg => by
    simp only [ha1, C7.arun_cons, C7.arun_nil, C7.astep]; exact AS.get_set_ne _ _ hg
  have a1m : a1.m = a.m := by simp only [ha1, C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set]
  have ba : BA (SB P) (610 * P.card + fT P 0) a1 := by
    rw [fT_zero, Nat.add_zero]
    exact ⟨(a1o _ (by decide)).trans (re.x22.trans (congrArg _ (by unfold SB; ring))),
      (a1o _ (by decide)).trans re.x24, (a1o _ (by decide)).trans re.x25⟩
  have cst : ocost [Instr.ADDI .x6 .x20 2560#12] = 1 := rfl
  refine ORuns.step0 (gstep_beq hs1 hpc1' (by decide) cB) ?_
  rw [a1x6, (a1o _ (by decide)).trans re.x3]
  by_cases h0 : FC P = 0
  · have hb : (BitVec.ofNat 64 (8 * (64 + 0)) == BitVec.ofNat 64 (8 * (64 + FC P))) = true := by
      rw [h0]; simp
    simp only [hb, ↓reduceIte]
    refine ORuns.refl ⟨by omega, by omega, a1, sim_setPC hs1 _, Or.inl ⟨h0, ?_, ?_⟩⟩
    · show (st1.pc + signExtend13 108#13).toNat = _
      exact (opc_fwd hpc1' (d := 27) (by decide) (by decide)).trans (by decide)
    · refine ⟨(a1o _ (by decide)).trans re.x5, (a1o _ (by decide)).trans re.x19, ?_⟩
      rw [h0]; exact ba
  · have hb : (BitVec.ofNat 64 (8 * (64 + 0)) == BitVec.ofNat 64 (8 * (64 + FC P))) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine ORuns.refl ⟨by omega, by omega, a1, sim_setPC hs1 _, Or.inr ⟨by omega, ?_, ?_⟩⟩
    · show (st1.pc + 4).toNat = _
      exact opc_next hpc1' (by decide)
    · refine ⟨by omega, (a1o _ (by decide)).trans re.x3, (a1o _ (by decide)).trans re.x5, a1x6,
        (a1o _ (by decide)).trans re.x8, (a1o _ (by decide)).trans re.x19, ?_, ba, ?_⟩
      · rw [(a1o _ (by decide)).trans re.x21]; exact congrArg _ (by ring)
      · intro i' hi'; rw [a1m]; exact re.fl i' hi'

/-! ### The flush -/

def fL : List Instr := [.ADDI .x28 .x24 7#12, .SRLI .x28 .x28 3#6, .SUB .x11 .x22 .x19, .ADD .x11 .x11 .x28,
  .ADDI .x5 .x0 1#12, .ADDI .x10 .x0 0#12]

set_option maxRecDepth 65536 in
/-- Words 5003–5010: store the partial word if any, then `a1 = (x22 − x19) + ⌈x24/8⌉`, `t0 = 1`,
`a0 = 0`, to the halting `ECALL` at word 5011. -/
theorem flush (P : Positions) (ans : Ans) (cs : Coins) {st : MachineState} {a : AS}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 5003) (fe : FE P a) :
    ORuns ⟨st, ans, cs⟩ (fun c' cy k => k = 0 ∧ cy = 7 + (if oT P % 64 = 0 then 0 else 1) ∧
      c'.st.pc.toNat = 4096 + 4 * 5011 ∧ c'.st.getReg .x5 = 1 ∧ c'.st.getReg .x10 = 0 ∧
      c'.st.getReg .x11 = BitVec.ofNat 64 (416 * P.card + 24 * FC P + (oT P + 7) / 8)) := by
  have hK := cardO_le P
  have hF := FC_le P
  have hT := fT_full_le P
  have hPR : PRw = 1577059340 := rfl
  have hoT : oT P = 610 * P.card + fT P (FC P) := rfl
  obtain ⟨x22, x24, x25⟩ := fe.ba
  change a.get .x22 = BitVec.ofNat 64 (SB P + 8 * (oT P / 64)) at x22
  change a.get .x24 = BitVec.ofNat 64 (oT P % 64) at x24
  have cB : oprog.getD 5003 .ECALL = .BEQ .x24 .x0 8#13 := (codeAt_oTail 391 (by decide)).trans (by decide)
  have cS : OCodeAt 5004 [.SD .x22 .x23 0#12] :=
    OCodeAt.sub (k := 4612) (m := 392) codeAt_oTail (by decide) (by decide)
  have cL : OCodeAt 5005 fL := OCodeAt.sub (k := 4612) (m := 393) codeAt_oTail (by decide) (by decide)
  have tail : ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * 5005 →
      a'.get .x22 = BitVec.ofNat 64 (SB P + 8 * (oT P / 64)) → a'.get .x24 = BitVec.ofNat 64 (oT P % 64) →
      a'.get .x19 = BitVec.ofNat 64 (8 * PRw) →
      ORuns ⟨st', ans, cs⟩ (fun c' cy k => k = 0 ∧ cy = 6 ∧ c'.st.pc.toNat = 4096 + 4 * 5011 ∧
        c'.st.getReg .x5 = 1 ∧ c'.st.getReg .x10 = 0 ∧
        c'.st.getReg .x11 = BitVec.ofNat 64 (416 * P.card + 24 * FC P + (oT P + 7) / 8)) := by
    intro st' a' hs' hpc' y22 y24 y19
    refine oruns_straight hs' hpc' (ovalid_of_avalid a' fL rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) rfl cL (by decide) ?_
    intro st2 hs2 hpc2
    rw [orun_arun _ _ rfl] at hs2
    refine ⟨rfl, rfl, hpc2, ?_, ?_, ?_⟩
    · rw [hs2.1]
      simp (disch := decide) only [fL, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
        AS.get_x0]
      decide
    · rw [hs2.1]
      simp (disch := decide) only [fL, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
        AS.get_x0]
      decide
    · rw [hs2.1]
      simp (disch := decide) only [fL, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne]
      rw [y22, y19, y24, add_ofNat12 _ 7 (by norm_num), show (3#6 : BitVec 6).toNat = 3 from rfl,
        C7.shr_ofNat _ _ (by omega), C7.sub_ofNat _ _ (by unfold SB; omega) (by unfold SB; omega),
        BitVec.ofNat_add_ofNat]
      exact congrArg _ (by unfold SB; omega)
  refine ORuns.step0 (gstep_beq hs hpc (by decide) cB) ?_
  rw [x24, AS.get_x0]
  by_cases h0 : oT P % 64 = 0
  · have hb : (BitVec.ofNat 64 (oT P % 64) == (0 : Word)) = true := by rw [h0]; simp
    simp only [hb, ↓reduceIte]
    have hpc5 : (st.setPC (st.pc + signExtend13 8#13)).pc.toNat = 4096 + 4 * 5005 :=
      (opc_fwd hpc (d := 2) (by decide) (by decide)).trans (by decide)
    refine (tail _ a (sim_setPC hs _) hpc5 x22 x24 fe.x19).mono ?_
    rintro c' cy k ⟨hk, hcy, rest⟩
    refine ⟨hk, ?_, rest⟩
    rw [ite_eq_left h0]; omega
  · have hb : (BitVec.ofNat 64 (oT P % 64) == (0 : Word)) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact h0 (by simpa using this)
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hpc4 : (st.setPC (st.pc + 4)).pc.toNat = 4096 + 4 * 5004 := opc_next hpc (by decide)
    have vS : AValid a [.SD .x22 .x23 0#12] := by
      refine ⟨⟨?_, ?_⟩, trivial⟩
      · rw [ea_ofNat x22 (by norm_num) (by unfold SB; omega)]; unfold SB; omega
      · rw [ea_ofNat x22 (by norm_num) (by unfold SB; omega)]; unfold SB; omega
    refine oruns_straight_then (sim_setPC hs _) hpc4 (ovalid_of_avalid a _ rfl vS) rfl cS (by decide) ?_
    intro st5 hs5 hpc5
    rw [orun_arun _ _ rfl] at hs5
    have so : ∀ g, (arun a [.SD .x22 .x23 0#12]).get g = a.get g := fun g =>
      get_of_not_mem (by simp [C7.Dsts, C7.dst])
    refine (tail st5 _ hs5 hpc5 ((so _).trans x22) ((so _).trans x24) ((so _).trans fe.x19)).mono ?_
    rintro c' cy k ⟨hk, hcy, rest⟩
    refine ⟨hk, ?_, rest⟩
    have h1 : ocost [Instr.SD .x22 .x23 0#12] = 1 := rfl
    rw [ite_eq_right h0]; omega

/-! ### The whole opening -/

/-- Exact opening cycles, including the halting `ECALL`. -/
def oCyc (P : Positions) : Nat :=
  if P.card = 0 then 11 else
    4639 + 292 * P.card + 6 * (610 * P.card / 64) + 21 * FC P + 5 * (oT P / 64 - 610 * P.card / 64) +
      (if oT P % 64 = 0 then 0 else 1)

/-- Exact opening-proof byte length reported in `a1`. -/
def oLen (P : Positions) : Nat := if P.card = 0 then 0 else 416 * P.card + 24 * FC P + (oT P + 7) / 8

set_option maxRecDepth 65536 in
theorem open_all (td : TD) (P : Positions) (ans : Ans) (cs : Coins) :
    ORuns ⟨ost0 td P, ans, cs⟩ (fun c' cy k => k = P.card ∧ cy + 1 = oCyc P ∧
      fetch oimg c'.st = some (.base .ECALL) ∧ c'.st.getReg .x5 = 1 ∧ c'.st.getReg .x10 = 0 ∧
      c'.st.getReg .x11 = BitVec.ofNat 64 (oLen P)) := by
  by_cases hK : P.card = 0
  · refine (open_empty td P hK ans cs).mono ?_
    rintro c' cy k ⟨hk, hcy, -, -, hpc, h5, h10, h11⟩
    refine ⟨by omega, ?_, fetch_oat hpc (by decide) ((codeAt_oFront 10 (by decide)).trans (by decide)), h5, h10, ?_⟩
    · rw [oCyc, ite_eq_left hK]; omega
    · rw [h11, oLen, ite_eq_left hK]; decide
  · have hK1 : 1 ≤ P.card := by omega
    have cE : oprog.getD 5011 .ECALL = .ECALL := (codeAt_oTail 399 (by decide)).trans (by decide)
    have hoT : oT P = 610 * P.card + fT P (FC P) := rfl
    refine (open_front td P hK1 ans cs).bind ?_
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

theorem ostep_count : GradedReferenceImage.submission.steps .opening = 17179934720 := rfl

theorem osizes : GradedReferenceImage.submission.sizes.proof = 8388615680 := rfl

theorem oCyc_le (P : Positions) : oCyc P ≤ 7000000000 := by
  have hK := cardO_le P
  have hF := FC_le P
  have hT := fT_full_le P
  unfold oCyc oT
  split_ifs <;> omega

theorem oLen_le (P : Positions) : oLen P ≤ 8388615680 := by
  have hK := cardO_le P
  have hF := FC_le P
  have hT := fT_full_le P
  unfold oLen oT
  split_ifs <;> omega

theorem orun_eq (td : TD) (P : Positions) : GradedReferenceImage.submission.run .opening (td, P) =
    Riscv.execute oimg (GradedReferenceImage.submission.steps .opening) (ost0 td P) true := by
  unfold Submission.run
  simp only [↓reduceIte]
  rfl

/-- **Every opening execution** in the support of the official run of the frozen image. -/
theorem opening_exec (td : TD) (P : Positions) (r : Execution)
    (hr : r ∈ support (GradedReferenceImage.submission.run .opening (td, P))) :
    r.exit = .success ∧ r.oracleCalls = P.card ∧ r.cycles = oCyc P ∧
      r.state.getReg .x11 = BitVec.ofNat 64 (oLen P) := by
  rw [orun_eq] at hr
  obtain ⟨ans, cs, hg⟩ := support_gexec oimg _ _ _ r hr
  obtain ⟨m, c', cy, k, g, hk, hcy, hf, h5, h10, h11⟩ := open_all td P ans cs
  have hm := GRun.steps_le g
  have hb := oCyc_le P
  rw [show GradedReferenceImage.submission.steps .opening = m + ((17179934720 - m - 1) + 1) by rw [ostep_count]; omega] at hg
  have e : gexec oimg ans cs (m + ((17179934720 - m - 1) + 1)) (ost0 td P) true =
      ((⟨if c'.st.getReg .x10 = 0 then .success else .failure, c'.st, 1, 0⟩ : Execution).charge cy k, false) :=
    gexec_of_run g _ true hf h5
  rw [e] at hg
  have hr' : r = ⟨.success, c'.st, cy + 1, k⟩ := by
    rw [← hg]; simp [h10, Execution.charge]
  subst hr'
  exact ⟨rfl, hk, by omega, h11⟩

/-! ### Length and cycle bounds -/

theorem fT_full (P : Positions) (hK : 1 ≤ P.card) :
    fT P (FC P) = ((capFrontierNodes (grpL P) 1 8).map (C4.nodeWidth 39 46)).sum := by
  unfold fT
  rw [List.take_of_length_le (by rw [flL_length]), flL_eq P hK _ (grpL_mem P)]

/-- **The executable output length is the split-codec length** of the specification. -/
theorem oLen_split (P : Positions) (hK : 1 ≤ P.card) : oLen P = C4.splitLength P.card (grpL P) := by
  unfold oLen C4.splitLength oT
  rw [ite_eq_right (by omega), fT_full P hK, FC_eq P hK]
  omega

theorem oLen_batch (P : Positions) (hB : P.card = BATCH) : oLen P ≤ 66760 := by
  have hB' : P.card = 128 := hB
  rw [oLen_split P (by omega), hB']
  exact C4.splitLength_le _

theorem oCyc_batch (P : Positions) (hB : P.card = BATCH) : oCyc P ≤ 52448 := by
  have hB' : P.card = 128 := hB
  have hF := FC_le128 P (by omega)
  have hT : fT P (FC P) ≤ 5440 := by rw [fT_full P (by omega)]; exact C4.frontier_rem_le _
  unfold oCyc oT
  rw [ite_eq_right (by omega), hB']
  split_ifs <;> omega

/-- **The opening facts of the frozen opener**, in the shape of the leader's `OpeningFacts.runs`
with the candidate's constants: every opening execution succeeds, reports a readable proof,
makes at most `OPEN_BUDGET k` calls (exactly `k`), and a `BATCH` opening spends at most 52,448
cycles and outputs at most 66,760 bytes. -/
theorem opening_runs (td : TD) (P : Positions) (r : Execution)
    (hr : r ∈ support (GradedReferenceImage.submission.run .opening (td, P))) :
    r.exit = .success ∧ GradedReferenceImage.submission.openingSucceeded r = true ∧ r.oracleCalls ≤ OPEN_BUDGET P.card ∧
      (P.card = BATCH → r.cycles ≤ 52448 ∧ (GradedReferenceImage.submission.readProof r).length ≤ 66760) := by
  obtain ⟨he, hk, hc, h11⟩ := opening_exec td P r hr
  have hL := oLen_le P
  have h11n : (r.state.getReg .x11).toNat = oLen P := by
    rw [h11]; exact C7.ofNat_toNat_lt _ (by omega)
  have hs : GradedReferenceImage.submission.openingSucceeded r = true := by
    unfold Submission.openingSucceeded
    rw [he, h11n, osizes]
    simp [hL]
  refine ⟨he, hs, by rw [hk]; unfold OPEN_BUDGET; omega, fun hB => ⟨by rw [hc]; exact oCyc_batch P hB, ?_⟩⟩
  simp only [Submission.readProof, hs, ↓reduceIte, List.length_map, List.length_range, h11n]
  exact oLen_batch P hB

end GradedParent.C8
