import CommitGolfCandidate.C8Front

/-! # C8: the opener from its initial state to the record loop

* `open_empty`: with no positions, ten cycles to the halting `ECALL` with `a1 = 0`;
* `open_front`: otherwise `4630 + 6k` cycles, no call, to word 4637 with `RI td P 0`. -/

namespace CommitGolfCandidate.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec TwoPermutationPrototype TwoPermutationPrototype.RV64
open CommitGolfCandidate.C7 (AS Sim MEq arun AValid mbA IDXw ww_same ww_ne arun_append flPre flPre_length
  arun_get_of_not_mem sim_setPC)

set_option autoImplicit false

/-- Number of frontier nodes and the frontier list of a position set. -/
def FC (P : Positions) : Nat := C6.cntP (grpO P) 510
def flL (P : Positions) : List Nat := flPre (grpO P) 510

theorem FC_le (P : Positions) : FC P ≤ 255 := C6.cntP_le _ _

/-- **Record-loop invariant** at word 4637, before position `j`. -/
structure RI (td : TD) (P : Positions) (j : Nat) (a : AS) : Prop where
  jl : j < P.card
  x1 : a.get .x1 = BitVec.ofNat 64 16777216
  x3 : a.get .x3 = BitVec.ofNat 64 (8 * (64 + FC P))
  x5 : a.get .x5 = 0
  x8 : a.get .x8 = BitVec.ofNat 64 (8 * TDw)
  x9 : a.get .x9 = BitVec.ofNat 64 (8 * IDXw)
  x11 : a.get .x11 = BitVec.ofNat 64 200
  x12 : a.get .x12 = BitVec.ofNat 64 2560
  x13 : a.get .x13 = BitVec.ofNat 64 2
  x14 : a.get .x14 = BitVec.ofNat 64 (8 * (IDXw + j))
  x15 : a.get .x15 = BitVec.ofNat 64 (8 * (IDXw + P.card))
  x19 : a.get .x19 = BitVec.ofNat 64 (8 * PRw)
  x20 : a.get .x20 = 2048#64
  x21 : a.get .x21 = BitVec.ofNat 64 (8 * PRw + 416 * j)
  x22 : a.get .x22 = BitVec.ofNat 64 (8 * PRw + 416 * P.card + 24 * FC P + 8 * (610 * j / 64))
  x24 : a.get .x24 = BitVec.ofNat 64 (610 * j % 64)
  x25 : a.get .x25 = BitVec.ofNat 64 64
  x26 : a.get .x26 = BitVec.ofNat 64 (8 * TDw + 536871080)
  x27 : a.get .x27 = BitVec.ofNat 64 400
  fl : ∀ i < FC P, a.m (64 + i) = BitVec.ofNat 64 ((flL P).getD i 0)
  mem : ∀ X, 345 ≤ X → X < PRw → a.m X = memoryView (ost0 td P) X

/-! ### Words 0–5 -/

def s0 : List Instr := [.ADDI .x8 .x12 0#12, .ADDI .x9 .x13 0#12, .ADDI .x18 .x16 0#12, .ADDI .x19 .x15 0#12,
  .LUI .x20 1#20, .ADDI .x20 .x20 2048#12]

theorem s0_facts (td : TD) (P : Positions) :
    FO P (arun (oa0 td P) s0) ∧ (arun (oa0 td P) s0).m = memoryView (ost0 td P) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [s0, C7.arun_cons, C7.arun_nil, C7.astep]
    rw [AS.get_set_ne _ _ (by decide), AS.get_set_ne _ _ (by decide), AS.get_set_ne _ _ (by decide),
      AS.get_set_ne _ _ (by decide), AS.get_set_ne _ _ (by decide), AS.get_set_self _ _ (by decide), oa0_x12]
    rfl
  · simp only [s0, C7.arun_cons, C7.arun_nil, C7.astep]
    rw [AS.get_set_ne _ _ (by decide), AS.get_set_ne _ _ (by decide), AS.get_set_ne _ _ (by decide),
      AS.get_set_ne _ _ (by decide), AS.get_set_self _ _ (by decide), AS.get_set_ne _ _ (by decide), oa0_x13]
    rfl
  · simp only [s0, C7.arun_cons, C7.arun_nil, C7.astep]
    rw [AS.get_set_ne _ _ (by decide), AS.get_set_ne _ _ (by decide), AS.get_set_ne _ _ (by decide),
      AS.get_set_self _ _ (by decide), AS.get_set_ne _ _ (by decide), AS.get_set_ne _ _ (by decide), oa0_x16]
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  · simp only [s0, C7.arun_cons, C7.arun_nil, C7.astep]
    rw [AS.get_set_ne _ _ (by decide), AS.get_set_ne _ _ (by decide), AS.get_set_self _ _ (by decide),
      AS.get_set_ne _ _ (by decide), AS.get_set_ne _ _ (by decide), AS.get_set_ne _ _ (by decide), oa0_x15]
    rfl
  · simp only [s0, C7.arun_cons, C7.arun_nil, C7.astep]
    rw [AS.get_set_self _ _ (by decide), AS.get_set_self _ _ (by decide)]
    rfl
  · simp only [s0, C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set]
    rfl

/-! ### The empty opening -/

def sE : List Instr := [.ADDI .x11 .x0 0#12, .ADDI .x5 .x0 1#12, .ADDI .x10 .x0 0#12]

/-- **No positions**: ten cycles, no call, to the halting `ECALL` with `a0 = 0`, `a1 = 0`, `t0 = 1`. -/
theorem open_empty (td : TD) (P : Positions) (hK : P.card = 0) (ans : Ans) (cs : Coins) :
    ORuns ⟨ost0 td P, ans, cs⟩ (fun c' cy k => k = 0 ∧ cy = 10 ∧ c'.ans = ans ∧ c'.cs = cs ∧
      c'.st.pc.toNat = 4096 + 4 * 10 ∧ c'.st.getReg .x5 = 1 ∧ c'.st.getReg .x10 = 0 ∧ c'.st.getReg .x11 = 0) := by
  obtain ⟨fo, -⟩ := s0_facts td P
  have c0 : OCodeAt 0 s0 := OCodeAt.sub (k := 0) (m := 0) codeAt_oFront (by decide) (by decide)
  have c6 : oprog.getD 6 .ECALL = .BNE .x18 .x0 20#13 := codeAt_oFront 6 (by decide)
  have c7 : OCodeAt 7 sE := OCodeAt.sub (k := 0) (m := 7) codeAt_oFront (by decide) (by decide)
  refine oruns_straight_then (osim0 td P) (opc0 td P) (ovalid_of_avalid _ s0 rfl ⟨trivial, trivial, trivial, trivial,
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

/-! ### Words 11–14 and the group-marking loop -/

def s1 : List Instr := [.ADDI .x6 .x9 0#12, .SLLI .x7 .x18 3#6, .ADD .x7 .x7 .x9, .ADDI .x30 .x0 1#12]

theorem front_ol (td : TD) (P : Positions) (hK : 1 ≤ P.card) : OL td P 0 (arun (arun (oa0 td P) s0) s1) := by
  obtain ⟨fo, em⟩ := s0_facts td P
  have hK2 := cardO_le P
  set a1 := arun (oa0 td P) s0
  have m2 : (arun a1 s1).m = memoryView (ost0 td P) := by
    simp only [s1, C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set, em]
  refine ⟨fo.of fun g hg => arun_get_of_not_mem _ _ _ (by
      simp only [foRegs, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide), hK, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s1, C7.arun_cons, C7.arun_nil, C7.astep]
    rw [AS.get_set_ne _ _ (by decide), AS.get_set_ne _ _ (by decide), AS.get_set_ne _ _ (by decide),
      AS.get_set_self _ _ (by decide), fo.x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    rfl
  · simp (disch := decide) only [s1, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne]
    rw [fo.x18, fo.x9, show (3#6 : BitVec 6).toNat = 3 from rfl, C7.shl_ofNat, BitVec.ofNat_add_ofNat]
    exact congrArg (BitVec.ofNat 64) (by unfold IDXw; omega)
  · simp only [s1, C7.arun_cons, C7.arun_nil, C7.astep]
    rw [AS.get_set_self _ _ (by decide), AS.get_x0]
    rfl
  · intro X _; rw [m2]
  · intro n hn
    rw [m2, oview_mark0 td P (by omega)]
    simp [GiO, C6.b2]

/-! ### Words 21–4636: propagation, scan and setup -/

theorem setupS_eq : setupS = [.ADDI .x3 .x6 0#12, .ADDI .x28 .x20 2560#12, .SUB .x28 .x6 .x28, .SLLI .x29 .x28 1#6,
    .ADD .x28 .x28 .x29, .ADDI .x29 .x0 416#12, .MUL .x29 .x29 .x18, .ADD .x28 .x28 .x29, .ADDI .x21 .x19 0#12,
    .ADD .x22 .x19 .x28, .ADDI .x23 .x0 0#12, .ADDI .x24 .x0 0#12, .ADDI .x25 .x0 64#12, .LUI .x26 131072#20,
    .ADDI .x26 .x26 168#12, .ADD .x26 .x26 .x8, .ADDI .x27 .x0 400#12, .ADDI .x5 .x0 0#12, .ADDI .x11 .x0 200#12,
    .ADDI .x13 .x0 2#12, .ADDI .x12 .x20 512#12, .ADDI .x14 .x9 0#12, .SLLI .x15 .x18 3#6, .ADD .x15 .x15 .x9,
    .LUI .x1 4096#20] := rfl

def sA8 : List Instr := [.ADDI .x3 .x6 0#12, .ADDI .x28 .x20 2560#12, .SUB .x28 .x6 .x28, .SLLI .x29 .x28 1#6,
    .ADD .x28 .x28 .x29, .ADDI .x29 .x0 416#12, .MUL .x29 .x29 .x18, .ADD .x28 .x28 .x29]

def sB8 : List Instr := [.ADDI .x21 .x19 0#12,
    .ADD .x22 .x19 .x28, .ADDI .x23 .x0 0#12, .ADDI .x24 .x0 0#12, .ADDI .x25 .x0 64#12, .LUI .x26 131072#20,
    .ADDI .x26 .x26 168#12, .ADD .x26 .x26 .x8, .ADDI .x27 .x0 400#12, .ADDI .x5 .x0 0#12, .ADDI .x11 .x0 200#12,
    .ADDI .x13 .x0 2#12, .ADDI .x12 .x20 512#12, .ADDI .x14 .x9 0#12, .SLLI .x15 .x18 3#6, .ADD .x15 .x15 .x9,
    .LUI .x1 4096#20]

theorem setupS_split : setupS = sA8 ++ sB8 := rfl

theorem setup_x28 (b : AS) (F K : Nat) (hF : F ≤ 255)
    (x6 : b.get .x6 = BitVec.ofNat 64 (8 * (64 + F))) (x20 : b.get .x20 = 2048#64)
    (x18 : b.get .x18 = BitVec.ofNat 64 K) :
    (arun b sA8).get .x28 = BitVec.ofNat 64 (24 * F + 416 * K) := by
  have e1 : (2048#64 : Word) + signExtend12 2560#12 = 512#64 := by decide
  have e2 : (0 : Word) + signExtend12 416#12 = 416#64 := by decide
  simp only [sA8, C7.arun_cons, C7.arun_nil, C7.astep]
  simp only [AS.get_set_self _ _ (show Reg.x28 ≠ .x0 by decide), AS.get_set_self _ _ (show Reg.x29 ≠ .x0 by decide),
    AS.get_set_ne _ _ (show Reg.x28 ≠ .x29 by decide),
    AS.get_set_ne _ _ (show Reg.x6 ≠ .x28 by decide), AS.get_set_ne _ _ (show Reg.x6 ≠ .x3 by decide),
    AS.get_set_ne _ _ (show Reg.x20 ≠ .x3 by decide), AS.get_set_ne _ _ (show Reg.x18 ≠ .x28 by decide),
    AS.get_set_ne _ _ (show Reg.x18 ≠ .x29 by decide), AS.get_set_ne _ _ (show Reg.x18 ≠ .x3 by decide),
    AS.get_x0, x6, x20, x18, e1, e2]
  rw [C7.sub_ofNat _ _ (by omega) (by omega), show (1#6 : BitVec 6).toNat = 1 from rfl, C7.shl_ofNat,
    BitVec.ofNat_add_ofNat, BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat]
  exact congrArg (BitVec.ofNat 64) (by omega)

/-- **The straight front** (words 21–4636) from the end of the group-marking loop. -/
theorem front_RI (td : TD) (P : Positions) (hK : 1 ≤ P.card) {a : AS} (ms : MS td P a) :
    AValid a frontS ∧ RI td P 0 (arun a frontS) := by
  have hK2 := cardO_le P
  have hF := FC_le P
  obtain ⟨v1, mk1, mem1, fo1⟩ := mp_run (grpO P) 255 (le_refl _) a ms.fo.x20 ms.marks
  set b1 := arun a (C6.mpCode 255) with hb1
  have f1 : FO P b1 := ms.fo.of fun g hg => fo1 g (fnf hg (by decide)) (fnf hg (by decide))
  set b2 := arun b1 OData.oHead with hb2
  have m2 : b2.m = b1.m := by simp only [hb2, OData.oHead, C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set]
  have g2 : ∀ r, r ≠ .x6 → b2.get r = b1.get r := fun r hr => by
    simp only [hb2, OData.oHead, C7.arun_cons, C7.arun_nil, C7.astep]; exact AS.get_set_ne _ _ hr
  have f2 : FO P b2 := f1.of fun g hg => g2 g (fnf hg (by decide))
  have x6b2 : b2.get .x6 = BitVec.ofNat 64 (8 * (64 + C6.cntP (grpO P) 0)) := by
    simp only [hb2, OData.oHead, C7.arun_cons, C7.arun_nil, C7.astep]
    rw [AS.get_set_self _ _ (by decide), f1.x20, C6.cntP_zero]
    decide
  have fs0 : FS (grpO P) 0 b2 := ⟨f2.x20, fun p hp => by rw [m2]; exact mk1 p hp, x6b2,
    fun i hi => absurd hi (by rw [C6.cntP_zero]; omega)⟩
  obtain ⟨v3, fs3, mem3, fo3⟩ := fs_run (grpO P) 510 0 rfl b2 fs0
  rw [List.drop_zero] at v3 fs3 mem3 fo3
  set b3 := arun b2 (ofsCode C6.fsOrder) with hb3
  have f3 : FO P b3 := f2.of fun g hg => fo3 g (fnf hg (by decide)) (fnf hg (by decide)) (fnf hg (by decide))
    (fnf hg (by decide)) (fnf hg (by decide))
  have e : arun a frontS = arun b3 setupS := by
    simp only [frontS, arun_append, hb1, hb2, hb3]
  have v4 : AValid b3 setupS := by
    rw [setupS_eq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial⟩
  have m4 : (arun b3 setupS).m = b3.m := by
    simp only [setupS_eq, C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set]
  have x28 := setup_x28 b3 (FC P) P.card hF fs3.x6 f3.x20 f3.x18
  have cx : ∀ r, r ≠ .x3 → r ≠ .x28 → r ≠ .x29 → (arun b3 sA8).get r = b3.get r := fun r h3 h28 h29 =>
    arun_get_of_not_mem _ _ _ (by
      simp only [sA8, C7.Dsts, List.filterMap_cons, C7.dst, List.filterMap_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or]
      exact ⟨h3, h28, h28, h29,
        h28, h29, h29, h28⟩)
  have x3c : (arun b3 sA8).get .x3 = BitVec.ofNat 64 (8 * (64 + FC P)) := by
    simp (disch := decide) only [sA8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne]
    rw [fs3.x6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    rfl
  have c19 : (arun b3 sA8).get .x19 = BitVec.ofNat 64 (8 * PRw) := (cx _ (by decide) (by decide) (by decide)).trans f3.x19
  have c8 : (arun b3 sA8).get .x8 = BitVec.ofNat 64 (8 * TDw) := (cx _ (by decide) (by decide) (by decide)).trans f3.x8
  have c9 : (arun b3 sA8).get .x9 = BitVec.ofNat 64 (8 * IDXw) := (cx _ (by decide) (by decide) (by decide)).trans f3.x9
  have c18 : (arun b3 sA8).get .x18 = BitVec.ofNat 64 P.card := (cx _ (by decide) (by decide) (by decide)).trans f3.x18
  have c20 : (arun b3 sA8).get .x20 = 2048#64 := (cx _ (by decide) (by decide) (by decide)).trans f3.x20
  refine ⟨?_, ?_⟩
  · have := AValid.app v1 (AValid.app (show AValid b1 OData.oHead from ⟨trivial, trivial⟩) (AValid.app v3 v4))
    simpa only [frontS] using this
  rw [e, setupS_split, arun_append]
  have mm : (arun (arun b3 sA8) sB8).m = b3.m := by
    rw [← arun_append, ← setupS_split]; exact m4
  refine ⟨hK, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try first
    | (intro i hi; rw [mm]; exact fs3.fl i hi)
    | (intro X h1 h2; rw [mm, mem3 X (by omega), m2, mem1 X (by omega)]; exact ms.mem X (by omega))
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    decide
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    exact x3c
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    decide
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    exact c8
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    exact c9
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    decide
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    rw [c20]; decide
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    decide
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    rw [c9]; decide
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    rw [c18, c9, show (3#6 : BitVec 6).toNat = 3 from rfl, C7.shl_ofNat, BitVec.ofNat_add_ofNat]
    exact congrArg (BitVec.ofNat 64) (by unfold IDXw; omega)
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    exact c19
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    exact c20
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    rw [c19]; decide
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    rw [c19, x28, BitVec.ofNat_add_ofNat]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    decide
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    decide
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    rw [c8]; decide
  · simp (disch := decide) only [sB8, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    decide

/-! ### The whole front -/

/-- **The front of the opener**: with at least one position, `4630 + 6k` cycles and no call from
the official initial state to word 4637 with the record-loop invariant `RI td P 0`. -/
theorem open_front (td : TD) (P : Positions) (hK : 1 ≤ P.card) (ans : Ans) (cs : Coins) :
    ORuns ⟨ost0 td P, ans, cs⟩ (fun c' cy k => k = 0 ∧ cy = 4630 + 6 * P.card ∧ c'.ans = ans ∧ c'.cs = cs ∧
      ∃ a, Sim c'.st a ∧ c'.st.pc.toNat = 4096 + 4 * 4637 ∧ RI td P 0 a) := by
  obtain ⟨fo, -⟩ := s0_facts td P
  have hK2 := cardO_le P
  have c0 : OCodeAt 0 s0 := OCodeAt.sub (k := 0) (m := 0) codeAt_oFront (by decide) (by decide)
  have c6 : oprog.getD 6 .ECALL = .BNE .x18 .x0 20#13 := codeAt_oFront 6 (by decide)
  have c11 : OCodeAt 11 s1 := OCodeAt.sub (k := 0) (m := 11) codeAt_oFront (by decide) (by decide)
  refine oruns_straight_then (osim0 td P) (opc0 td P) (ovalid_of_avalid _ s0 rfl ⟨trivial, trivial, trivial, trivial,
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

end CommitGolfCandidate.C8
