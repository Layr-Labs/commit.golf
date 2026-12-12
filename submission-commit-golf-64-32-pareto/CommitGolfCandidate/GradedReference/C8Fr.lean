import CommitGolfCandidate.GradedReference.C8Rec
import CommitGolfCandidate.GradedReference.C4ProofSize

/-! # C8: the record loop, the frontier loop and the flush of the opener

* `rec_loop`: all records, `286·k − 1` cycles plus 6 per completed section-B word, `k` calls;
* `fr_step`/`fr_loop`: the cap-frontier nodes (words 4977–5002), 21 cycles each plus 5 per
  completed section-B word, no call; the field width is `nodeWidth 39 46` of the node;
* `flush`: words 5003–5010, the partial word and the byte length in `a1`. -/

namespace GradedParent.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedTwoPermutation GradedTwoPermutation.RV64
open GradedParent.C7 (AS Sim arun AValid IDXw ww_same ww_ne arun_append arun_get_of_not_mem sim_setPC)

set_option autoImplicit false

/-! ### The record loop -/

theorem rec_loop (td : TD) (P : Positions) :
    ∀ d j (ans : Ans) (cs : Coins) (st : MachineState) (a : AS), j + d = P.card → Sim st a →
      st.pc.toNat = 4096 + 4 * 4637 → RI td P j a →
      ORuns ⟨st, ans, cs⟩ (fun c' cy k => k = d ∧ cy + 1 = 286 * d + 6 * (610 * P.card / 64 - 610 * j / 64) ∧
        ∃ a', Sim c'.st a' ∧ c'.st.pc.toNat = 4096 + 4 * 4975 ∧ RE P a')
  | 0, j, _, _, _, _, hd, _, _, ri => absurd ri.jl (by omega)
  | d + 1, j, ans, cs, st, a, hd, hs, hpc, ri => by
    refine (rec_step td P j ans cs hs hpc ri).bind ?_
    rintro ⟨st1, ans1, cs1⟩ cy1 k1 ⟨hk1, hcy1, a1, hs1, h⟩
    have h1 : 610 * j / 64 ≤ 610 * (j + 1) / 64 := Nat.div_le_div_right (by omega)
    rcases h with ⟨hlast, hpc1, re⟩ | ⟨hmore, hpc1, ri1⟩
    · have hd0 : d = 0 := by omega
      subst hd0
      refine ORuns.refl ⟨by omega, ?_, a1, hs1, hpc1, re⟩
      rw [ite_eq_left hlast] at hcy1
      rw [← hlast]
      omega
    · refine (rec_loop td P d (j + 1) ans1 cs1 st1 a1 (by omega) hs1 hpc1 ri1).mono ?_
      rintro c' cy k ⟨hk, hcy, rest⟩
      refine ⟨by omega, ?_, rest⟩
      rw [ite_eq_right (by omega)] at hcy1
      have h2 : 610 * (j + 1) / 64 ≤ 610 * P.card / 64 := Nat.div_le_div_right (by omega)
      omega

/-! ### Frontier nodes -/

/-- Section-B bits of the first `i` frontier nodes. -/
def fT (P : Positions) (i : Nat) : Nat := (((flL P).take i).map (C4.nodeWidth 39 46)).sum

theorem flL_length (P : Positions) : (flL P).length = FC P := C7.flPre_length _ _

theorem flL_lt (P : Positions) {i : Nat} (hi : i < FC P) : (flL P).getD i 0 < 512 := by
  have hl : i < (flL P).length := by rw [flL_length]; exact hi
  have hmem : (flL P).getD i 0 ∈ flL P := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    exact List.getElem_mem hl
  rw [flL, C7.flPre, List.mem_filter] at hmem
  exact (C6.fsOrder_spec.2.2 _ (List.mem_of_mem_take hmem.1)).2

theorem fT_succ (P : Positions) {i : Nat} (hi : i < FC P) :
    fT P (i + 1) = fT P i + C4.nodeWidth 39 46 ((flL P).getD i 0) := by
  have hl : i < (flL P).length := by rw [flL_length]; exact hi
  unfold fT
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hl]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  simp

theorem nodeWidth_le (n : Nat) : C4.nodeWidth 39 46 n ≤ 46 := by unfold C4.nodeWidth; split <;> omega

theorem fT_le (P : Positions) : ∀ i, fT P i ≤ 46 * i := by
  intro i
  unfold fT
  calc (((flL P).take i).map (C4.nodeWidth 39 46)).sum ≤ (((flL P).take i).map (fun _ => 46)).sum :=
        List.sum_le_sum (fun n _ => nodeWidth_le n)
    _ = 46 * ((flL P).take i).length := by simp [mul_comm]
    _ ≤ 46 * i := Nat.mul_le_mul_left _ (List.length_take_le _ _)

/-- Base byte address of section B. -/
def SB (P : Positions) : Nat := 8 * PRw + 416 * P.card + 24 * FC P

/-- Frontier-loop state at word 4977, before node `i`. -/
structure FI (P : Positions) (i : Nat) (a : AS) : Prop where
  il : i < FC P
  x3 : a.get .x3 = BitVec.ofNat 64 (8 * (64 + FC P))
  x5 : a.get .x5 = 0
  x6 : a.get .x6 = BitVec.ofNat 64 (8 * (64 + i))
  x8 : a.get .x8 = BitVec.ofNat 64 (8 * TDw)
  x19 : a.get .x19 = BitVec.ofNat 64 (8 * PRw)
  x21 : a.get .x21 = BitVec.ofNat 64 (8 * PRw + 416 * P.card + 24 * i)
  ba : BA (SB P) (610 * P.card + fT P i) a
  fl : ∀ i' < FC P, a.m (64 + i') = BitVec.ofNat 64 ((flL P).getD i' 0)

/-- State at word 5003, after the frontier. -/
structure FE (P : Positions) (a : AS) : Prop where
  x5 : a.get .x5 = 0
  x19 : a.get .x19 = BitVec.ofNat 64 (8 * PRw)
  ba : BA (SB P) (610 * P.card + fT P (FC P)) a

def fB : List Instr := [.LD .x7 .x6 0#12, .SLLI .x28 .x7 5#6, .ADD .x28 .x28 .x8, .LD .x29 .x28 0#12,
  .SD .x21 .x29 0#12, .LD .x29 .x28 8#12, .SD .x21 .x29 8#12, .LD .x29 .x28 16#12, .SD .x21 .x29 16#12,
  .ADDI .x21 .x21 24#12, .LD .x29 .x28 24#12, .SLTIU .x30 .x7 256#12, .SLLI .x31 .x30 3#6, .SUB .x31 .x31 .x30,
  .ADDI .x31 .x31 39#12, .SLL .x28 .x29 .x24, .OR .x23 .x23 .x28, .ADD .x24 .x24 .x31]

def fS : List Instr := [.SD .x22 .x23 0#12, .ADDI .x22 .x22 8#12, .ADDI .x24 .x24 4032#12, .SUB .x28 .x31 .x24,
  .SRL .x23 .x29 .x28]

theorem width_bv (n : Nat) (hn : n < 512) :
    ((if BitVec.ult (BitVec.ofNat 64 n) (signExtend12 256#12) then (1 : Word) else 0) <<< (3#6 : BitVec 6).toNat -
        (if BitVec.ult (BitVec.ofNat 64 n) (signExtend12 256#12) then (1 : Word) else 0)) + signExtend12 39#12 =
      BitVec.ofNat 64 (C4.nodeWidth 39 46 n) := by
  rw [show signExtend12 256#12 = BitVec.ofNat 64 256 from rfl, ult_ofNat _ _ (by omega) (by norm_num)]
  unfold C4.nodeWidth
  by_cases h : n < 256
  · simp only [h, decide_true, ↓reduceIte]
    rw [ite_eq_right (show ¬ 256 ≤ n by omega)]; decide
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_left (show 256 ≤ n by omega)]; decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
/-- **One frontier node**, for every heap content. -/
theorem fr_step (P : Positions) (i : Nat) (ans : Ans) (cs : Coins) {st : MachineState} {a : AS}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 4977) (fi : FI P i a) :
    ORuns ⟨st, ans, cs⟩ (fun c' cy k => k = 0 ∧
      cy = 21 + 5 * ((610 * P.card + fT P (i + 1)) / 64 - (610 * P.card + fT P i) / 64) ∧
      c'.ans = ans ∧ c'.cs = cs ∧ ∃ a', Sim c'.st a' ∧ ((i + 1 = FC P ∧ c'.st.pc.toNat = 4096 + 4 * 5003 ∧ FE P a') ∨
        (i + 1 < FC P ∧ c'.st.pc.toNat = 4096 + 4 * 4977 ∧ FI P (i + 1) a'))) := by
  have hK := cardO_le P
  have hF := FC_le P
  have il := fi.il
  have hTD : TDw = 536871428 := rfl
  have hPR : PRw = 1577059340 := rfl
  have hn := flL_lt P il
  have hT := fT_le P i
  have hw := nodeWidth_le ((flL P).getD i 0)
  generalize hnd : (flL P).getD i 0 = n at hn hw
  have hsucc : fT P (i + 1) = fT P i + C4.nodeWidth 39 46 n := by rw [fT_succ P il, hnd]
  set S := 610 * P.card + fT P i with hS
  set w := C4.nodeWidth 39 46 n with hwd
  obtain ⟨x22, x24, x25⟩ := fi.ba
  have c1 : OCodeAt 4977 fB := OCodeAt.sub (k := 4612) (m := 365) codeAt_oTail (by decide) (by decide)
  have cB : oprog.getD 4995 .ECALL = .BLTU .x24 .x25 24#13 := (codeAt_oTail 383 (by decide)).trans (by decide)
  have c2 : OCodeAt 4996 fS := OCodeAt.sub (k := 4612) (m := 384) codeAt_oTail (by decide) (by decide)
  have c3 : OCodeAt 5001 [.ADDI .x6 .x6 8#12] := OCodeAt.sub (k := 4612) (m := 389) codeAt_oTail (by decide) (by decide)
  have cN : oprog.getD 5002 .ECALL = .BNE .x6 .x3 8092#13 := (codeAt_oTail 390 (by decide)).trans (by decide)
  have hm : a.m (64 + i) = BitVec.ofNat 64 n := by rw [fi.fl i il, hnd]
  have k28 : BitVec.ofNat 64 n <<< (5#6 : BitVec 6).toNat + BitVec.ofNat 64 (8 * TDw) =
      BitVec.ofNat 64 (32 * n + 8 * TDw) := by
    rw [show (5#6 : BitVec 6).toNat = 5 from rfl, C7.shl_ofNat, BitVec.ofNat_add_ofNat]
    exact congrArg (BitVec.ofNat 64) (by ring)
  have kld : a.m ((BitVec.ofNat 64 (8 * (64 + i)) + signExtend12 0#12).toNat / 8) = BitVec.ofNat 64 n := by
    rw [add_ofNat12 _ _ (by norm_num), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (8 * (64 + i) + 0) / 8 = 64 + i by omega]
    exact hm
  have kld2 : a.m ((8 * (64 + i) + 0) / 8) = BitVec.ofNat 64 n := by
    rw [show (8 * (64 + i) + 0) / 8 = 64 + i by omega]; exact hm
  have kw := width_bv n hn
  have v1 : AValid a fB := by
    simp (disch := first | decide | omega) only [fB, C7.AValid, C7.avalid, C7.astep, C7.ea,
      AS.get_set_self, AS.get_set_ne, AS.get_st8, AS.m_set, fi.x6, fi.x8, fi.x21, kld2, k28, add_ofNat12,
      C7.ofNat_toNat_lt]
    refine ⟨?_, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial⟩ <;> (constructor <;> omega)
  set a1 := arun a fB with ha1
  have hea6 : (C7.ea a .x6 0#12).toNat / 8 = 64 + i := by
    rw [ea_ofNat fi.x6 (by norm_num) (by omega)]; omega
  have a1x24 : a1.get .x24 = BitVec.ofNat 64 (S % 64 + w) := by
    simp (disch := decide) only [ha1, fB, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
      AS.get_st8, AS.m_set, AS.m_st8]
    rw [hea6, hm, kw, x24, BitVec.ofNat_add_ofNat]
  have a1x31 : a1.get .x31 = BitVec.ofNat 64 w := by
    simp (disch := decide) only [ha1, fB, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
      AS.get_st8, AS.m_set, AS.m_st8]
    rw [hea6, hm, kw]
  have a1x21 : a1.get .x21 = BitVec.ofNat 64 (8 * PRw + 416 * P.card + 24 * (i + 1)) := by
    simp (disch := decide) only [ha1, fB, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
      AS.get_st8]
    rw [fi.x21, add_ofNat12 _ _ (by norm_num)]
    exact congrArg _ (by ring)
  have a1o : ∀ g, g ∉ [Reg.x7, .x21, .x23, .x24, .x28, .x29, .x30, .x31] → a1.get g = a.get g := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    exact get_of_not_mem (by simp [fB, C7.Dsts, C7.dst]; tauto)
  have a1m : ∀ X, X < PRw → a1.m X = a.m X := by
    intro X hX
    simp (disch := first | decide | omega) only [ha1, fB, C7.arun_cons, C7.arun_nil, C7.astep, C7.ea, AS.m_set,
      AS.m_st8, AS.get_st8, AS.get_set_ne, AS.get_set_self, fi.x21, add_ofNat12, C7.ofNat_toNat_lt, ww_ne]
  have a1x22 : a1.get .x22 = BitVec.ofNat 64 (SB P + 8 * (S / 64)) := (a1o .x22 (by decide)).trans x22
  have a1x25 : a1.get .x25 = BitVec.ofNat 64 64 := (a1o .x25 (by decide)).trans x25
  -- words 4977–5000: the node and its remainder bits, to word 5001
  have hSB : SB P + 8 * ((S + w) / 64) + 8 ≤ 2 ^ 36 := by unfold SB; omega
  have mid : ORuns ⟨st, ans, cs⟩ (fun c' cy k => k = 0 ∧ cy = 19 + 5 * ((S + w) / 64 - S / 64) ∧ c'.ans = ans ∧
      c'.cs = cs ∧ ∃ a', Sim c'.st a' ∧ c'.st.pc.toNat = 4096 + 4 * 5001 ∧ BA (SB P) (S + w) a' ∧
      a'.get .x21 = BitVec.ofNat 64 (8 * PRw + 416 * P.card + 24 * (i + 1)) ∧
      (∀ g, g ∉ [Reg.x7, .x21, .x22, .x23, .x24, .x28, .x29, .x30, .x31] → a'.get g = a.get g) ∧
      (∀ X, X < PRw → a'.m X = a.m X)) := by
    refine oruns_straight_then hs hpc (ovalid_of_avalid _ _ rfl v1) (ostraight_all rfl) c1 (by decide) ?_
    intro st1 hs1 hpc1
    rw [orun_arun _ _ rfl] at hs1
    have hpc1' : st1.pc.toNat = 4096 + 4 * 4995 := hpc1
    refine ORuns.step0 (gstep_bltu hs1 hpc1' (by decide) cB) ?_
    rw [a1x24, a1x25, ult_ofNat _ _ (by omega) (by omega)]
    have hfr : ∀ g, g ∉ [Reg.x7, .x21, .x22, .x23, .x24, .x28, .x29, .x30, .x31] → a1.get g = a.get g :=
      fun g hg => a1o g (fun h => hg (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto))
    by_cases hf : S % 64 + w < 64
    · simp only [hf, decide_true, ↓reduceIte]
      refine ORuns.refl ⟨rfl, ?_, rfl, rfl, a1, sim_setPC hs1 _, ?_, ⟨?_, ?_, a1x25⟩, a1x21, hfr, a1m⟩
      · rw [show ocost fB = 18 from rfl]; omega
      · show (st1.pc + signExtend13 24#13).toNat = _
        exact (opc_fwd hpc1' (d := 6) (by decide) (by decide)).trans (by decide)
      · rw [a1x22]; exact congrArg _ (by omega)
      · rw [a1x24]; exact congrArg _ (by omega)
    · have hf' : decide (S % 64 + w < 64) = false := by simp [hf]
      simp only [hf', Bool.false_eq_true, ↓reduceIte]
      have h64 : 64 ≤ S % 64 + w := Nat.le_of_not_lt hf
      have h128 : S % 64 + w < 128 := by have := Nat.mod_lt S (show 64 > 0 by norm_num); omega
      have hpc2 : (st1.setPC (st1.pc + 4)).pc.toNat = 4096 + 4 * 4996 := by
        show (st1.pc + 4).toNat = _
        exact opc_next hpc1' (by decide)
      have v2 : AValid a1 fS := by
        refine ⟨⟨?_, ?_⟩, trivial, trivial, trivial, trivial, trivial⟩
        · rw [ea_ofNat a1x22 (by norm_num) (by unfold SB; omega)]; unfold SB; omega
        · rw [ea_ofNat a1x22 (by norm_num) (by unfold SB; omega)]; unfold SB; omega
      have b22 : (arun a1 fS).get .x22 = BitVec.ofNat 64 (SB P + 8 * ((S + w) / 64)) := by
        simp (disch := decide) only [fS, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
          AS.get_st8]
        rw [a1x22, add_ofNat12 (SB P + 8 * (S / 64)) 8 (by norm_num)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have b24 : (arun a1 fS).get .x24 = BitVec.ofNat 64 ((S + w) % 64) := by
        simp (disch := decide) only [fS, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
          AS.get_st8]
        rw [a1x24, add_m64 (S % 64 + w) h64 h128]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have bo : ∀ g, g ∉ [Reg.x22, .x23, .x24, .x28] → (arun a1 fS).get g = a1.get g := by
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
        exact get_of_not_mem (by simp [fS, C7.Dsts, C7.dst]; tauto)
      have bm : ∀ X, X < PRw → (arun a1 fS).m X = a.m X := by
        intro X hX
        simp only [fS, C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set, AS.m_st8]
        rw [ea_ofNat a1x22 (by norm_num) (by unfold SB; omega), ww_ne _ _ (by unfold SB; omega), a1m X hX]
      refine oruns_straight (sim_setPC hs1 _) hpc2 (ovalid_of_avalid _ _ rfl v2) rfl c2 (by decide) ?_
      intro st2 hs2 hpc3
      rw [orun_arun _ _ rfl] at hs2
      refine ⟨rfl, ?_, rfl, rfl, _, hs2, hpc3, ⟨b22, b24, (bo .x25 (by decide)).trans a1x25⟩,
        (bo .x21 (by decide)).trans a1x21, fun g hg => ?_, bm⟩
      · rw [show ocost fS = 5 from rfl, show ocost fB = 18 from rfl]; omega
      · have hg' := hg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg'
        rw [bo g (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto), hfr g hg]
  refine mid.bind ?_
  rintro ⟨st3, ans3, cs3⟩ cy3 k3 ⟨hk3, hcy3, ha3, hcs3, a3, hs3, hpc3, ba3, x21b, f3, m3⟩
  change ans3 = ans at ha3
  change cs3 = cs at hcs3
  subst ha3 hcs3
  change Sim st3 a3 at hs3
  change st3.pc.toNat = 4096 + 4 * 5001 at hpc3
  refine oruns_straight_then hs3 hpc3 (ovalid_of_avalid a3 [.ADDI .x6 .x6 8#12] rfl ⟨trivial, trivial⟩) rfl c3
    (by decide) ?_
  intro st4 hs4 hpc4
  rw [orun_arun _ _ rfl] at hs4
  set a4 := arun a3 [.ADDI .x6 .x6 8#12] with ha4
  have hpc4' : st4.pc.toNat = 4096 + 4 * 5002 := hpc4
  have a4x6 : a4.get .x6 = BitVec.ofNat 64 (8 * (64 + (i + 1))) := by
    simp (disch := decide) only [ha4, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self]
    rw [f3 .x6 (by decide), fi.x6, add_ofNat12 _ _ (by norm_num)]
    exact congrArg _ (by ring)
  have a4o : ∀ g, g ≠ .x6 → a4.get g = a3.get g := fun g hg => by
    simp only [ha4, C7.arun_cons, C7.arun_nil, C7.astep]; exact AS.get_set_ne _ _ hg
  have a4m : a4.m = a3.m := by simp only [ha4, C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set]
  have a4x3 : a4.get .x3 = BitVec.ofNat 64 (8 * (64 + FC P)) := (a4o _ (by decide)).trans ((f3 _ (by decide)).trans fi.x3)
  refine ORuns.step0 (gstep_bne hs4 hpc4' (by decide) cN) ?_
  rw [a4x6, a4x3]
  have ba4 : BA (SB P) (610 * P.card + fT P (i + 1)) a4 := by
    rw [hsucc, ← Nat.add_assoc]
    exact ⟨(a4o _ (by decide)).trans ba3.x22, (a4o _ (by decide)).trans ba3.x24, (a4o _ (by decide)).trans ba3.x25⟩
  have cyE : 19 + 5 * ((S + w) / 64 - S / 64) =
      19 + 5 * ((610 * P.card + fT P (i + 1)) / 64 - (610 * P.card + fT P i) / 64) := by
    rw [hsucc, hS, Nat.add_assoc]
  by_cases hlast : i + 1 = FC P
  · have hb : (BitVec.ofNat 64 (8 * (64 + (i + 1))) != BitVec.ofNat 64 (8 * (64 + FC P))) = false := by
      rw [hlast]; simp
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine ORuns.refl ⟨by omega, ?_, rfl, rfl, a4, sim_setPC hs4 _, Or.inl ⟨hlast, ?_, ?_⟩⟩
    · rw [hcy3, cyE, show ocost [Instr.ADDI .x6 .x6 8#12] = 1 from rfl]; omega
    · show (st4.pc + 4).toNat = _
      exact opc_next hpc4' (by decide)
    · refine ⟨(a4o _ (by decide)).trans ((f3 _ (by decide)).trans fi.x5),
        (a4o _ (by decide)).trans ((f3 _ (by decide)).trans fi.x19), ?_⟩
      rw [← hlast]; exact ba4
  · have hb : (BitVec.ofNat 64 (8 * (64 + (i + 1))) != BitVec.ofNat 64 (8 * (64 + FC P))) = true := by
      rw [bne_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    simp only [hb, ↓reduceIte]
    refine ORuns.refl ⟨by omega, ?_, rfl, rfl, a4, sim_setPC hs4 _, Or.inr ⟨by omega, ?_, ?_⟩⟩
    · rw [hcy3, cyE, show ocost [Instr.ADDI .x6 .x6 8#12] = 1 from rfl]; omega
    · show (st4.pc + signExtend13 8092#13).toNat = _
      exact (opc_back hpc4' (d := 25) (by decide) (by decide) (by decide)).trans (by decide)
    · refine ⟨by omega, (a4o _ (by decide)).trans ((f3 _ (by decide)).trans fi.x3),
        (a4o _ (by decide)).trans ((f3 _ (by decide)).trans fi.x5), a4x6,
        (a4o _ (by decide)).trans ((f3 _ (by decide)).trans fi.x8),
        (a4o _ (by decide)).trans ((f3 _ (by decide)).trans fi.x19), (a4o _ (by decide)).trans x21b, ba4, ?_⟩
      intro i' hi'
      rw [a4m, m3 _ (by omega)]
      exact fi.fl i' hi'

end GradedParent.C8
