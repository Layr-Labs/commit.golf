import CommitGolfCandidate.GradedReference.C8Open
import CommitGolfCandidate.GradedReference.C9OBits

/-! # C9 (H4): the opener's control flow with explicit final abstract states

Verbatim copies of C8's `unit_run`, `levels_run` and `rec_step` (and, below, the frontier, flush and
whole-run theorems) whose postconditions additionally name the final abstract state as an explicit
function of the initial one (`uOut`, `lOut`, `rOut`, …). The memory content those functions produce
is proved separately (`C9OCont`), by symbolic evaluation of the straight segments. -/

namespace GradedParent.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedTwoPermutation GradedTwoPermutation.RV64
open GradedTwoPermutation.Sampling
open GradedParent.C7 (AS Sim MEq arun AValid IDXw ww_same ww_ne arun_append arun_get_of_not_mem sim_setPC
  wwin_out)

set_option autoImplicit false

/-! ### Explicit final states -/

/-- A level unit's straight part. -/
def uA (l o r : Nat) (a : AS) : AS := arun (orun a (lvH l)) (cpa o r)

/-- A level unit's final abstract state: the straight part, then the word store when the stream fills. -/
def uOut (l o r : Nat) (a : AS) : AS :=
  if ((uA l o r a).get .x24).toNat < 64 then uA l o r a else arun (uA l o r a) (apS r)

/-- The level units of a table, in order. -/
def lOut : List (Nat × Nat × Nat) → AS → AS
  | [], a => a
  | (l, o, r) :: t, a => lOut t (uOut l o r a)

/-- The word index of the reply the record's inverse call reads. -/
def recQ (a : AS) : Nat := ((arun a s1R).get .x10).toNat / 8

/-- One record's final abstract state, given the call's answer `y`. -/
def rOut (y : Nat) (a : AS) : AS :=
  arun (lOut lvTab (orun (orun ⟨(arun a s1R).r, writeWindow (arun a s1R).m 320 (replyWords (BitVec.ofNat 1600 y))⟩
    s2) l1)) tlS

/-- **A level unit** of the record loop, for every heap content and every earlier reply. -/
theorem unit_run_x {w l o r : Nat} (hc : OCodeAt w (lvU l o r)) (hw : w + 22 ≤ 5012) (hl : l < 64)
    (ho : o + 16 < 2048) (ho8 : o % 8 = 0) (hr : r < 64)
    {st : MachineState} {a : AS} {ans : Ans} {cs : Coins} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    {p J B s L : Nat} (hp : p < 2 ^ 24)
    (x8 : a.get .x8 = BitVec.ofNat 64 (8 * TDw)) (x17 : a.get .x17 = BitVec.ofNat 64 (16777216 + p))
    (x21 : a.get .x21 = BitVec.ofNat 64 (8 * J)) (ba : BA B s a)
    (hJ1 : TDw + 2 ^ 27 ≤ J) (hJ2 : 8 * J + 2048 ≤ 2 ^ 36) (hL1 : L ≤ J) (hL2 : 8 * L ≤ B) (hB8 : B % 8 = 0)
    (hBs : B + 8 * (s / 64) + 8 ≤ 2 ^ 36) {R : GC → Nat → Nat → Prop}
    (f : ∀ st' a', Sim st' a' → st'.pc.toNat = 4096 + 4 * (w + 21) → BA B (s + r) a' →
      (∀ g, g ∉ uRegs → a'.get g = a.get g) → (∀ X, X < L → a'.m X = a.m X) → a' = uOut l o r a →
      ∀ cy k, cy = 15 + (if s % 64 + r < 64 then 0 else 6) → k = 0 → R ⟨st', ans, cs⟩ cy k) :
    ORuns ⟨st, ans, cs⟩ R := by
  obtain ⟨x22, x24, x25⟩ := ba
  have hTD : TDw = 536871428 := rfl
  set q := (16777216 + p) / 2 ^ l with hqd
  have hq : q < 2 ^ 25 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  set N := q ^^^ 1 with hNd
  have hN : N < 2 ^ 25 := Nat.xor_lt_two_pow hq (by norm_num)
  -- the sibling index, by `SRLI` and `XORI`
  set a2 := orun a (lvH l) with ha2
  have a2x6 : a2.get .x6 = BitVec.ofNat 64 N := by
    rw [ha2, lvH, orun_cons, orun_cons, orun_nil]
    show ((ostep a _).set .x6 ((ostep a _).get .x6 ^^^ signExtend12 1#12)).get .x6 = _
    rw [AS.get_set_self _ _ (by decide)]
    show ((a.set .x6 (a.get .x17 >>> (BitVec.ofNat 6 l).toNat)).get .x6 ^^^ _) = _
    rw [AS.get_set_self _ _ (by decide), x17, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      C7.shr_ofNat _ _ (by omega), ← hqd, xor1_ofNat _ (by omega)]
  have a2o : ∀ g, g ≠ .x6 → a2.get g = a.get g := by
    intro g hg
    rw [ha2, lvH, orun_cons, orun_cons, orun_nil]
    show ((ostep a _).set .x6 _).get g = _
    rw [AS.get_set_ne _ _ hg]
    show (a.set .x6 _).get g = _
    rw [AS.get_set_ne _ _ hg]
  have a2m : a2.m = a.m := rfl
  have b8 := (a2o .x8 (by decide)).trans x8
  have b21 := (a2o .x21 (by decide)).trans x21
  have b22 := (a2o .x22 (by decide)).trans x22
  have b24 := (a2o .x24 (by decide)).trans x24
  have b25 := (a2o .x25 (by decide)).trans x25
  -- the straight part
  set a3 := arun a2 (cpa o r) with ha3
  have e1 : orun a (lvH l ++ cpa o r) = a3 := by rw [orun_append, orun_arun _ _ rfl]
  have v3 : AValid a2 (cpa o r) := by
    simp only [cpa, C7.AValid, C7.avalid]
    c7sym [b8, b21, b22, b24, a2x6, C7.sx12_small, C7.ea]
    omega
  have a3x24 : a3.get .x24 = BitVec.ofNat 64 (s % 64 + r) := by
    rw [ha3]
    simp only [cpa]
    c7sym [b24, C7.sx12_small]
  have a3o : ∀ g, g ∉ uRegs → a3.get g = a.get g := by
    intro g hg
    simp only [uRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    rw [ha3, get_of_not_mem (by simp [cpa, C7.Dsts, C7.dst]; tauto), a2o g hg.1]
  have a3m : ∀ X, X < J → a3.m X = a.m X := by
    intro X hX
    rw [ha3]
    simp only [cpa]
    c7sym [b8, b21, b22, b24, a2x6, C7.sx12_small, a2m]
  have a3x22 : a3.get .x22 = BitVec.ofNat 64 (B + 8 * (s / 64)) := by
    rw [ha3, get_of_not_mem (by simp [cpa, C7.Dsts, C7.dst])]; exact b22
  have hc1 : OCodeAt w (lvH l ++ cpa o r) := hc.left
  have hc2 : OCodeAt (w + 14) (.BLTU .x24 .x25 28#13 :: apS r) := hc.right
  have cB : oprog.getD (w + 14) .ECALL = .BLTU .x24 .x25 28#13 := hc2 0 (by simp)
  have hc3 : OCodeAt (w + 15) (apS r) := (show OCodeAt (w + 14) ([.BLTU .x24 .x25 28#13] ++ apS r) from hc2).right
  have hv : OValid a (lvH l ++ cpa o r) :=
    OValid.append (a := a) (xs := lvH l) ⟨trivial, trivial, trivial⟩ (ovalid_of_avalid _ _ rfl v3)
  refine oruns_straight_then hs hpc hv rfl hc1 (by simp only [List.length_append]; show w + 14 ≤ 5012; omega) ?_
  intro st1 hs1 hpc1
  rw [e1] at hs1
  have hpc1' : st1.pc.toNat = 4096 + 4 * (w + 14) := hpc1
  refine ORuns.step0 (gstep_bltu hs1 hpc1' (by omega) cB) ?_
  rw [a3x24, (a3o .x25 (by decide)).trans x25, ult_ofNat _ _ (by omega) (by omega)]
  by_cases hf : s % 64 + r < 64
  · -- fast path: skip the word store
    simp only [hf, decide_true, ↓reduceIte]
    refine ORuns.refl ?_
    refine f _ a3 (sim_setPC hs1 _) ?_ ⟨?_, ?_, ?_⟩ a3o (fun X hX => a3m X (by omega)) ?_ _ _ ?_ rfl
    · show (st1.pc + signExtend13 28#13).toNat = _
      exact opc_fwd hpc1' (d := 7) (by decide) (by omega)
    · rw [a3x22]
      exact congrArg (BitVec.ofNat 64) (by omega)
    · rw [a3x24]
      exact congrArg (BitVec.ofNat 64) (by omega)
    · exact (a3o .x25 (by decide)).trans x25
    · show a3 = uOut l o r a
      rw [uOut, ite_eq_left (show ((uA l o r a).get .x24).toNat < 64 by
        rw [show uA l o r a = a3 from rfl, a3x24, C7.ofNat_toNat_lt _ (by omega)]; exact hf)]; rfl
    · rw [ite_eq_left hf]; rfl
  · -- slow path: store the completed word and restart the stream
    have h64 : 64 ≤ s % 64 + r := Nat.le_of_not_lt hf
    have h128 : s % 64 + r < 128 := Nat.add_lt_add (Nat.mod_lt s (by norm_num)) hr
    have hf' : decide (s % 64 + r < 64) = false := by simp [hf]
    simp only [hf', Bool.false_eq_true, ↓reduceIte]
    have hpc2 : (st1.setPC (st1.pc + 4)).pc.toNat = 4096 + 4 * (w + 15) := by
      show (st1.pc + 4).toNat = _
      exact opc_next hpc1' (by omega)
    have v4 : AValid a3 (apS r) := by
      refine ⟨⟨?_, ?_⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩
      · rw [ea_ofNat a3x22 (by norm_num) (by omega)]; omega
      · rw [ea_ofNat a3x22 (by norm_num) (by omega)]; omega
    have hS : ∀ g, g ≠ .x22 → g ≠ .x24 → g ≠ .x28 → g ≠ .x23 → (arun a3 (apS r)).get g = a3.get g := by
      intro g h22 h24 h28 h23
      exact get_of_not_mem (by simp [apS, C7.Dsts, C7.dst]; tauto)
    have a4x22 : (arun a3 (apS r)).get .x22 = BitVec.ofNat 64 (B + 8 * ((s + r) / 64)) := by
      simp (disch := decide) only [apS, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
        AS.get_st8]
      rw [a3x22, add_ofNat12 (B + 8 * (s / 64)) 8 (by norm_num)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have a4x24 : (arun a3 (apS r)).get .x24 = BitVec.ofNat 64 ((s + r) % 64) := by
      simp (disch := decide) only [apS, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
        AS.get_st8, AS.get_x0]
      rw [a3x24, add_m64 (s % 64 + r) h64 h128]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have a4o : ∀ g, g ∉ uRegs → (arun a3 (apS r)).get g = a.get g := by
      intro g hg
      have hg' := hg
      simp only [uRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hg'
      rw [hS g hg'.2.1 hg'.2.2.2.1 hg'.2.2.2.2.1 hg'.2.2.1, a3o g hg]
    have a4m : ∀ X, X < L → (arun a3 (apS r)).m X = a.m X := by
      intro X hX
      simp only [apS, C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set, AS.m_st8]
      rw [ea_ofNat a3x22 (by norm_num) (by omega), ww_ne _ _ (by omega), a3m X (by omega)]
    refine oruns_straight (sim_setPC hs1 _) hpc2 (ovalid_of_avalid _ _ rfl v4) rfl hc3 (by show w + 15 + 6 ≤ 5012; omega) ?_
    intro st2 hs2 hpc3
    rw [orun_arun _ _ rfl] at hs2
    refine f _ _ hs2 ?_ ⟨a4x22, a4x24, (a4o .x25 (by decide)).trans x25⟩ a4o a4m ?_ _ _ ?_ rfl
    · rw [hpc3, show (apS r).length = 6 from rfl]
    · rw [uOut, ite_eq_right (show ¬ ((uA l o r a).get .x24).toNat < 64 by
        rw [show uA l o r a = a3 from rfl, a3x24, C7.ofNat_toNat_lt _ (by omega)]; exact hf)]; rfl
    · rw [ite_eq_right hf]; rfl

/-- **The level units** of one record, for every heap content. -/
theorem levels_run_x (ans : Ans) (cs : Coins) {p J B L : Nat} (hp : p < 2 ^ 24) (hJ1 : TDw + 2 ^ 27 ≤ J)
    (hJ2 : 8 * J + 2048 ≤ 2 ^ 36) (hL1 : L ≤ J) (hL2 : 8 * L ≤ B) (hB8 : B % 8 = 0) :
    ∀ (t : List (Nat × Nat × Nat)) (w s : Nat) (st : MachineState) (a : AS),
    (∀ e ∈ t, e.1 < 64 ∧ e.2.1 + 16 < 2048 ∧ e.2.1 % 8 = 0 ∧ e.2.2 < 64) →
    OCodeAt w (lvCode t) → w + 21 * t.length + 1 ≤ 5012 → B + 8 * ((s + wsum t) / 64) + 8 ≤ 2 ^ 36 →
    Sim st a → st.pc.toNat = 4096 + 4 * w →
    a.get .x8 = BitVec.ofNat 64 (8 * TDw) → a.get .x17 = BitVec.ofNat 64 (16777216 + p) →
    a.get .x21 = BitVec.ofNat 64 (8 * J) → BA B s a →
    ORuns ⟨st, ans, cs⟩ (fun c' cy k => k = 0 ∧ cy = 15 * t.length + 6 * ((s + wsum t) / 64 - s / 64) ∧
      c'.ans = ans ∧ c'.cs = cs ∧ ∃ a', Sim c'.st a' ∧ c'.st.pc.toNat = 4096 + 4 * (w + 21 * t.length) ∧
      BA B (s + wsum t) a' ∧ (∀ g, g ∉ uRegs → a'.get g = a.get g) ∧ (∀ X, X < L → a'.m X = a.m X) ∧ a' = lOut t a)
  | [], w, s, st, a, _, _, _, _, hs, hpc, _, _, _, ba =>
    ORuns.refl ⟨rfl, by simp [wsum], rfl, rfl, a, hs, by simpa using hpc, by simpa [wsum] using ba,
      fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | (l, o, r) :: t, w, s, st, a, ht, hc, hw, hb, hs, hpc, x8, x17, x21, ba => by
    obtain ⟨h1, h2, h3, h4⟩ := ht (l, o, r) (List.mem_cons_self ..)
    change l < 64 at h1
    change o + 16 < 2048 at h2
    change o % 8 = 0 at h3
    change r < 64 at h4
    have hcU : OCodeAt w (lvU l o r) := (show OCodeAt w (lvU l o r ++ lvCode t) from hc).left
    have hcT : OCodeAt (w + 21) (lvCode t) := (show OCodeAt w (lvU l o r ++ lvCode t) from hc).right
    have hwl : (((l, o, r) :: t) : List (Nat × Nat × Nat)).length = t.length + 1 := rfl
    have hws : wsum ((l, o, r) :: t) = r + wsum t := rfl
    rw [hwl] at hw
    rw [hws] at hb
    refine (unit_run_x (R := fun c' cy k => k = 0 ∧ cy = 15 + (if s % 64 + r < 64 then 0 else 6) ∧ c'.ans = ans ∧
        c'.cs = cs ∧ ∃ a', Sim c'.st a' ∧ c'.st.pc.toNat = 4096 + 4 * (w + 21) ∧ BA B (s + r) a' ∧
        (∀ g, g ∉ uRegs → a'.get g = a.get g) ∧ (∀ X, X < L → a'.m X = a.m X) ∧ a' = uOut l o r a)
      hcU (by omega) h1 h2 h3 h4 hs hpc hp x8 x17 x21 ba hJ1 hJ2 hL1 hL2 hB8 (by omega)
      (fun st' a' hs' hpc' ba' fo' fm' eu cy k hcy hk => ⟨hk, hcy, rfl, rfl, a', hs', hpc', ba', fo', fm', eu⟩)).bind ?_
    rintro ⟨st1, ans1, cs1⟩ cy1 k1 ⟨hk1, hcy1, ha1, hcs1, a1, hs1, hpc1, ba1, fo1, fm1, eu1⟩
    change ans1 = ans at ha1
    change cs1 = cs at hcs1
    subst ha1 hcs1
    have IH := levels_run_x ans1 cs1 hp hJ1 hJ2 hL1 hL2 hB8 t (w + 21) (s + r) st1 a1
      (fun e he => ht e (List.mem_cons_of_mem _ he)) hcT (by omega) (by simpa only [Nat.add_assoc] using hb) hs1 hpc1
      ((fo1 .x8 (by decide)).trans x8) ((fo1 .x17 (by decide)).trans x17) ((fo1 .x21 (by decide)).trans x21) ba1
    refine IH.mono ?_
    rintro c' cy k ⟨hk, hcy, ha, hcs, a', hs', hpc', ba', fo', fm', el⟩
    refine ⟨by omega, ?_, ha, hcs, a', hs', by rw [hpc', hwl]; ring, by rw [hws, ← Nat.add_assoc]; exact ba',
      fun g hg => (fo' g hg).trans (fo1 g hg), fun X hX => (fm' X hX).trans (fm1 X hX), by rw [el, eu1]; rfl⟩
    rw [hcy, hcy1, hwl, hws]
    split <;> omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
/-- **One record**: from `RI j` at word 4637, `285` cycles (`+1` for the back jump) plus 6 per
completed section-B word, exactly one call, to `RI (j+1)` at word 4637 or `RE` at word 4975. -/
theorem rec_step_x (td : TD) (P : Positions) (j : Nat) (ans : Ans) (cs : Coins) {st : MachineState} {a : AS}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 4637) (ri : RI td P j a) :
    ORuns ⟨st, ans, cs⟩ (fun c' cy k => k = 1 ∧ c'.ans = (fun i => ans (i + 1)) ∧ c'.cs = cs ∧
      cy = 285 + (if j + 1 = P.card then 0 else 1) + 6 * (610 * (j + 1) / 64 - 610 * j / 64) ∧
      ∃ a', Sim c'.st a' ∧ a' = rOut (ans 0 (invQ (arun a s1R).m (recQ a))) a ∧ ((j + 1 = P.card ∧ c'.st.pc.toNat = 4096 + 4 * 4975 ∧ RE P a') ∨
        (j + 1 < P.card ∧ c'.st.pc.toNat = 4096 + 4 * 4637 ∧ RI td P (j + 1) a'))) := by
  have hK := cardO_le P
  have jl := ri.jl
  have hF := FC_le P
  have hIDX : IDXw = 1023411204 := rfl
  have hTD : TDw = 536871428 := rfl
  have hPR : PRw = 1577059340 := rfl
  have hp : (posO P j).val < 16777216 := posO_lt P j
  generalize hpd : (posO P j).val = p at hp
  have c1 : OCodeAt 4637 s1R := OCodeAt.sub (k := 4612) (m := 25) codeAt_oTail (by decide) (by decide)
  have cE : oprog.getD 4645 .ECALL = .ECALL := (codeAt_oTail 33 (by decide)).trans (by decide)
  have c2 : OCodeAt 4646 s2 := OCodeAt.sub (k := 4612) (m := 34) codeAt_oTail (by decide) (by decide)
  have cL : OCodeAt 4665 l1 := OCodeAt.sub (k := 4612) (m := 53) codeAt_oTail (by decide) (by decide)
  have cV : OCodeAt 4677 (lvCode lvTab) := OCodeAt.sub (k := 4612) (m := 65) codeAt_oTail (by decide) (by decide)
  have cT : OCodeAt 4971 tlS := OCodeAt.sub (k := 4612) (m := 359) codeAt_oTail (by decide) (by decide)
  have cB : oprog.getD 4973 .ECALL = .BEQ .x14 .x15 8#13 := (codeAt_oTail 361 (by decide)).trans (by decide)
  have cJ : oprog.getD 4974 .ECALL = .JAL .x0 2095804#21 := (codeAt_oTail 362 (by decide)).trans (by decide)
  -- segment 1
  have hm : a.m (IDXw + j) = BitVec.ofNat 64 p := by
    rw [← hpd]; exact (ri.mem _ (by omega) (by omega)).trans (oview_pos td P jl)
  obtain ⟨v1, s10, s16, s7, s6, s1m, s1o⟩ := s1_facts a (X := IDXw + j) hp ri.x14 (by omega) hm ri.x26 ri.x27
  have hq : recQ a = TDw + 67108885 + 25 * p := by
    have e : ((arun a s1R).get .x10).toNat = 8 * (TDw + 67108885 + 25 * p) := by
      rw [s10, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by rw [hTD]; omega)
    show ((arun a s1R).get .x10).toNat / 8 = _
    rw [e]
    omega
  refine oruns_straight_then hs hpc (ovalid_of_avalid _ _ rfl v1) (ostraight_all rfl) c1 (by decide) ?_
  intro st1 hs1 hpc1
  rw [orun_arun _ _ rfl] at hs1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 4645 := hpc1
  -- the inverse-permutation call
  obtain ⟨st2, hg, hs2, hpc2⟩ := gstep_inv (ans := ans) (cs := cs) (src := TDw + 67108885 + 25 * p) (dst := 320)
    hs1 hpc1' (by decide) cE ((s1o .x5 (by decide)).trans ri.x5) s10 ((s1o .x11 (by decide)).trans ri.x11)
    ((s1o .x12 (by decide)).trans ri.x12) ((s1o .x13 (by decide)).trans ri.x13) (by omega) (by norm_num)
  refine ORuns.step hg ?_
  set a1 := arun a s1R with ha1
  set a2 : AS := ⟨a1.r, writeWindow a1.m 320 (replyWords (BitVec.ofNat 1600 (ans 0 (invQ a1.m (TDw + 67108885 + 25 * p)))))⟩
    with ha2
  have a2g : ∀ g, a2.get g = a1.get g := fun _ => rfl
  have hpc2' : st2.pc.toNat = 4096 + 4 * 4646 := hpc2
  -- segment 2
  have x21a : a.get .x21 = BitVec.ofNat 64 (8 * (PRw + 52 * j)) := ri.x21.trans (congrArg _ (by ring))
  obtain ⟨v2, s2x17, s2o, s2m⟩ := s2_facts a2 (J := PRw + 52 * j) hp ((a2g _).trans s7) ((a2g _).trans s6)
    ((a2g _).trans ((s1o .x12 (by decide)).trans ri.x12)) ((a2g _).trans s16)
    ((a2g _).trans ((s1o .x1 (by decide)).trans ri.x1)) ((a2g _).trans ((s1o .x21 (by decide)).trans x21a))
    (by omega)
  refine oruns_straight_then hs2 hpc2' v2 rfl c2 (by decide) ?_
  intro st3 hs3 hpc3
  set a3 := orun a2 s2 with ha3
  have hpc3' : st3.pc.toNat = 4096 + 4 * 4665 := hpc3
  have f3 : ∀ g, g ∉ [Reg.x6, .x7, .x10, .x16, .x17, .x28, .x29] → a3.get g = a.get g := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    rw [s2o g (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto), a2g,
      s1o g (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto)]
  -- level 1
  obtain ⟨v3, l1o, l1m⟩ := l1_facts a3 (J := PRw + 52 * j) hp ((f3 .x8 (by decide)).trans ri.x8) s2x17
    ((f3 .x21 (by decide)).trans x21a) (by omega)
  refine oruns_straight_then hs3 hpc3' v3 rfl cL (by decide) ?_
  intro st4 hs4 hpc4
  set a4 := orun a3 l1 with ha4
  have hpc4' : st4.pc.toNat = 4096 + 4 * 4677 := hpc4
  have f4 : ∀ g, g ∉ [Reg.x6, .x7, .x10, .x16, .x17, .x28, .x29] → a4.get g = a.get g := by
    intro g hg
    have hg' := hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg'
    rw [l1o g (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto), f3 g hg]
  have a4x17 : a4.get .x17 = BitVec.ofNat 64 (16777216 + p) :=
    (l1o .x17 (by decide)).trans s2x17
  -- the level units
  have hB8 : (8 * PRw + 416 * P.card + 24 * FC P) % 8 = 0 := by omega
  have ba4 : BA (8 * PRw + 416 * P.card + 24 * FC P) (610 * j) a4 :=
    ⟨(f4 .x22 (by decide)).trans ri.x22, (f4 .x24 (by decide)).trans ri.x24, (f4 .x25 (by decide)).trans ri.x25⟩
  refine (levels_run_x (fun i => ans (i + 1)) cs (p := p) (J := PRw + 52 * j) (B := 8 * PRw + 416 * P.card + 24 * FC P)
    (L := PRw) (by omega) (by omega) (by omega) (by omega) (by omega) hB8 lvTab 4677 (610 * j) st4 a4 lvTab_ok cV
    (by decide) (by rw [wsum_tab]; omega) hs4 hpc4' ((f4 .x8 (by decide)).trans ri.x8) a4x17
    ((f4 .x21 (by decide)).trans x21a) ba4).bind ?_
  rintro ⟨st5, ans5, cs5⟩ cy5 k5 ⟨hk5, hcy5, ha5, hcs5, a5, hs5, hpc5, ba5, f5, m5, e5⟩
  change ans5 = (fun i => ans (i + 1)) at ha5
  change cs5 = cs at hcs5
  subst ha5 hcs5
  change Sim st5 a5 at hs5
  change st5.pc.toNat = 4096 + 4 * (4677 + 21 * lvTab.length) at hpc5
  rw [wsum_tab] at ba5 hcy5
  have hpc5' : st5.pc.toNat = 4096 + 4 * 4971 := by rw [hpc5]; rfl
  -- the tail
  refine oruns_straight_then hs5 hpc5' (ovalid_of_avalid a5 tlS rfl ⟨trivial, trivial, trivial⟩) rfl cT (by decide) ?_
  intro st6 hs6 hpc6
  rw [orun_arun _ _ rfl] at hs6
  set a6 := arun a5 tlS with ha6
  have hpc6' : st6.pc.toNat = 4096 + 4 * 4973 := hpc6
  have f6 : ∀ g, g ∉ bRegs → a6.get g = a.get g := by
    intro g hg
    simp only [bRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    rw [ha6, get_of_not_mem (by simp [tlS, C7.Dsts, C7.dst]; tauto),
      f5 g (by simp only [uRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto),
      f4 g (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto)]
  have m6 : ∀ X, (X < 320 ∨ (345 ≤ X ∧ X < PRw)) → a6.m X = a.m X := by
    intro X hX
    have e6 : a6.m = a5.m := by simp only [ha6, tlS, C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set]
    rw [e6, m5 X (by omega), ha4, l1m X (by omega), ha3, s2m X (by omega)]
    show writeWindow a1.m 320 _ X = a.m X
    rw [wwin_out _ _ _ X (by omega), ha1, s1m]
  have x21f : a6.get .x21 = BitVec.ofNat 64 (8 * PRw + 416 * (j + 1)) := by
    simp (disch := decide) only [ha6, tlS, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne]
    rw [(f5 .x21 (by decide)).trans ((f4 .x21 (by decide)).trans x21a), add_ofNat12 _ _ (by norm_num)]
    exact congrArg _ (by ring)
  have x14f : a6.get .x14 = BitVec.ofNat 64 (8 * (IDXw + (j + 1))) := by
    simp (disch := decide) only [ha6, tlS, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne]
    rw [(f5 .x14 (by decide)).trans ((f4 .x14 (by decide)).trans ri.x14), add_ofNat12 _ _ (by norm_num)]
    exact congrArg _ (by ring)
  have x22f : a6.get .x22 = BitVec.ofNat 64 (8 * PRw + 416 * P.card + 24 * FC P + 8 * (610 * (j + 1) / 64)) := by
    rw [ha6, get_of_not_mem (by simp [tlS, C7.Dsts, C7.dst]), ba5.x22]
    exact congrArg _ (by ring_nf)
  have x24f : a6.get .x24 = BitVec.ofNat 64 (610 * (j + 1) % 64) := by
    rw [ha6, get_of_not_mem (by simp [tlS, C7.Dsts, C7.dst]), ba5.x24]
    exact congrArg _ (by ring_nf)
  have x15f : a6.get .x15 = BitVec.ofNat 64 (8 * (IDXw + P.card)) := (f6 .x15 (by decide)).trans ri.x15
  refine ORuns.step0 (gstep_beq hs6 hpc6' (by decide) cB) ?_
  rw [x14f, x15f]
  have cyE : ocost s1R + (30 + (ocost s2 + (ocost l1 + cy5))) = 72 + cy5 := by
    rw [show ocost s1R = 11 from rfl, show ocost s2 = 19 from rfl, show ocost l1 = 12 from rfl]; omega
  by_cases hlast : j + 1 = P.card
  · have hb : (BitVec.ofNat 64 (8 * (IDXw + (j + 1))) == BitVec.ofNat 64 (8 * (IDXw + P.card))) = true := by
      rw [hlast]; simp
    simp only [hb, ↓reduceIte]
    refine ORuns.refl ⟨by omega, rfl, rfl, ?_, a6, sim_setPC hs6 _, by rw [ha6, e5, hq]; rfl, Or.inl ⟨hlast, ?_, ?_⟩⟩
    · rw [ite_eq_left hlast]
      rw [show ocost tlS = 2 from rfl]
      omega
    · show (st6.pc + signExtend13 8#13).toNat = _
      exact (opc_fwd hpc6' (d := 2) (by decide) (by decide)).trans (by decide)
    · refine ⟨(f6 .x3 (by decide)).trans ri.x3, (f6 .x5 (by decide)).trans ri.x5, (f6 .x8 (by decide)).trans ri.x8,
        (f6 .x19 (by decide)).trans ri.x19, (f6 .x20 (by decide)).trans ri.x20, by rw [x21f, hlast],
        by rw [x22f, hlast], by rw [x24f, hlast], (f6 .x25 (by decide)).trans ri.x25, ?_⟩
      intro i hi
      rw [m6 _ (by omega)]
      exact ri.fl i hi
  · have hb : (BitVec.ofNat 64 (8 * (IDXw + (j + 1))) == BitVec.ofNat 64 (8 * (IDXw + P.card))) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hpc7 : (st6.setPC (st6.pc + 4)).pc.toNat = 4096 + 4 * 4974 := by
      show (st6.pc + 4).toNat = _
      exact opc_next hpc6' (by decide)
    refine ORuns.step0 (gstep_jal hpc7 (by decide) cJ) ?_
    refine ORuns.refl ⟨by omega, rfl, rfl, ?_, a6, sim_setPC (sim_setPC hs6 _) _, by rw [ha6, e5, hq]; rfl,
      Or.inr ⟨by omega, ?_, ?_⟩⟩
    · rw [ite_eq_right hlast]
      rw [show ocost tlS = 2 from rfl]
      omega
    · show ((st6.setPC (st6.pc + 4)).pc + signExtend21 2095804#21).toNat = _
      exact (opc_back hpc7 (d := 337) (by decide) (by decide) (by decide)).trans (by decide)
    · refine ⟨by omega, (f6 .x1 (by decide)).trans ri.x1, (f6 .x3 (by decide)).trans ri.x3,
        (f6 .x5 (by decide)).trans ri.x5, (f6 .x8 (by decide)).trans ri.x8, (f6 .x9 (by decide)).trans ri.x9,
        (f6 .x11 (by decide)).trans ri.x11, (f6 .x12 (by decide)).trans ri.x12, (f6 .x13 (by decide)).trans ri.x13,
        x14f, x15f, (f6 .x19 (by decide)).trans ri.x19, (f6 .x20 (by decide)).trans ri.x20, x21f, x22f, x24f,
        (f6 .x25 (by decide)).trans ri.x25, (f6 .x26 (by decide)).trans ri.x26, (f6 .x27 (by decide)).trans ri.x27,
        ?_, ?_⟩
      · intro i hi
        rw [m6 _ (by omega)]
        exact ri.fl i hi
      · intro X h1 h2
        rw [m6 _ (by omega)]
        exact ri.mem X h1 h2

/-- A frontier node's straight part, then the word store when the stream fills. -/
def frMid (a : AS) : AS :=
  if ((arun a fB).get .x24).toNat < 64 then arun a fB else arun (arun a fB) fS

/-- One frontier node's final abstract state. -/
def frOut (a : AS) : AS := arun (frMid a) [.ADDI .x6 .x6 8#12]

/-- The memory after the flush: the partial word stored when the stream is not word-aligned. -/
def fM (P : Positions) (a : AS) : Memory :=
  if oT P % 64 = 0 then a.m else (arun a [.SD .x22 .x23 0#12]).m

theorem frontS_x23 (b : AS) : (orun b frontS).get .x23 = 0 := by
  rw [orun_arun b frontS frontS_straight, frontS, arun_append, arun_append, arun_append, setupS_split, arun_append]
  generalize arun (arun (arun (arun b (C6.mpCode 255)) OData.oHead) (ofsCode C6.fsOrder)) sA8 = Y
  rw [show sB8 = [.ADDI .x21 .x19 0#12, .ADD .x22 .x19 .x28, .ADDI .x23 .x0 0#12] ++ sB8.drop 3 from rfl,
    arun_append, get_of_not_mem (by simp [sB8, C7.Dsts, C7.dst])]
  simp (disch := decide) only [C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_x0]
  decide


/-- **The record loop with a content invariant** `Q`, for a stationary answer stream (the oracle's). -/
theorem rec_loop_x (td : TD) (P : Positions) (ans : Ans) (hA : (fun i => ans (i + 1)) = ans)
    (Q : Nat → AS → Prop)
    (qs : ∀ j a, RI td P j a → Q j a → Q (j + 1) (rOut (ans 0 (invQ (arun a s1R).m (recQ a))) a)) :
    ∀ d j (cs : Coins) (st : MachineState) (a : AS), j + d = P.card → Sim st a →
      st.pc.toNat = 4096 + 4 * 4637 → RI td P j a → Q j a →
      ORuns ⟨st, ans, cs⟩ (fun c' cy k => k = d ∧ cy + 1 = 286 * d + 6 * (610 * P.card / 64 - 610 * j / 64) ∧
        c'.ans = ans ∧ c'.cs = cs ∧ ∃ a', Sim c'.st a' ∧ c'.st.pc.toNat = 4096 + 4 * 4975 ∧ RE P a' ∧ Q P.card a')
  | 0, j, _, _, _, hd, _, _, ri, _ => absurd ri.jl (by omega)
  | d + 1, j, cs, st, a, hd, hs, hpc, ri, q => by
    refine (rec_step_x td P j ans cs hs hpc ri).bind ?_
    rintro ⟨st1, ans1, cs1⟩ cy1 k1 ⟨hk1, ha1, hcs1, hcy1, a1, hs1, e1, h⟩
    change ans1 = (fun i => ans (i + 1)) at ha1
    change cs1 = cs at hcs1
    rw [hA] at ha1
    subst ans1
    subst cs1
    have q1 : Q (j + 1) a1 := by rw [e1]; exact qs j a ri q
    have h1 : 610 * j / 64 ≤ 610 * (j + 1) / 64 := Nat.div_le_div_right (by omega)
    rcases h with ⟨hlast, hpc1, re⟩ | ⟨hmore, hpc1, ri1⟩
    · have hd0 : d = 0 := by omega
      subst hd0
      refine ORuns.refl ⟨by omega, ?_, rfl, rfl, a1, hs1, hpc1, re, by rw [← hlast]; exact q1⟩
      rw [ite_eq_left hlast] at hcy1
      rw [← hlast]
      omega
    · refine (rec_loop_x td P ans hA Q qs d (j + 1) cs st1 a1 (by omega) hs1 hpc1 ri1 q1).mono ?_
      rintro c' cy k ⟨hk, hcy, rest⟩
      refine ⟨by omega, ?_, rest⟩
      rw [ite_eq_right (by omega)] at hcy1
      have h2 : 610 * (j + 1) / 64 ≤ 610 * P.card / 64 := Nat.div_le_div_right (by omega)
      omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
/-- **One frontier node**, for every heap content. -/
theorem fr_step_x (P : Positions) (i : Nat) (ans : Ans) (cs : Coins) {st : MachineState} {a : AS}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 4977) (fi : FI P i a) :
    ORuns ⟨st, ans, cs⟩ (fun c' cy k => k = 0 ∧
      cy = 21 + 5 * ((610 * P.card + fT P (i + 1)) / 64 - (610 * P.card + fT P i) / 64) ∧
      c'.ans = ans ∧ c'.cs = cs ∧ ∃ a', Sim c'.st a' ∧ a' = frOut a ∧ ((i + 1 = FC P ∧ c'.st.pc.toNat = 4096 + 4 * 5003 ∧ FE P a') ∨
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
      (∀ X, X < PRw → a'.m X = a.m X) ∧ a' = frMid a) := by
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
      refine ORuns.refl ⟨rfl, ?_, rfl, rfl, a1, sim_setPC hs1 _, ?_, ⟨?_, ?_, a1x25⟩, a1x21, hfr, a1m, ?_⟩
      · rw [show ocost fB = 18 from rfl]; omega
      · show (st1.pc + signExtend13 24#13).toNat = _
        exact (opc_fwd hpc1' (d := 6) (by decide) (by decide)).trans (by decide)
      · rw [a1x22]; exact congrArg _ (by omega)
      · rw [a1x24]; exact congrArg _ (by omega)
      · show a1 = frMid a
        rw [frMid, ite_eq_left (show ((arun a fB).get .x24).toNat < 64 by
          rw [show arun a fB = a1 from rfl, a1x24, C7.ofNat_toNat_lt _ (by omega)]; exact hf)]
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
        (bo .x21 (by decide)).trans a1x21, fun g hg => ?_, bm, ?_⟩
      · rw [show ocost fS = 5 from rfl, show ocost fB = 18 from rfl]; omega
      · have hg' := hg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg'
        rw [bo g (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto), hfr g hg]
      · rw [frMid, ite_eq_right (show ¬ ((arun a fB).get .x24).toNat < 64 by
          rw [show arun a fB = a1 from rfl, a1x24, C7.ofNat_toNat_lt _ (by omega)]; exact hf)]
  refine mid.bind ?_
  rintro ⟨st3, ans3, cs3⟩ cy3 k3 ⟨hk3, hcy3, ha3, hcs3, a3, hs3, hpc3, ba3, x21b, f3, m3, e3⟩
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
    refine ORuns.refl ⟨by omega, ?_, rfl, rfl, a4, sim_setPC hs4 _, by rw [ha4, e3]; rfl, Or.inl ⟨hlast, ?_, ?_⟩⟩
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
    refine ORuns.refl ⟨by omega, ?_, rfl, rfl, a4, sim_setPC hs4 _, by rw [ha4, e3]; rfl, Or.inr ⟨by omega, ?_, ?_⟩⟩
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

/-- **The frontier loop with a content invariant** `Qf`. -/
theorem fr_loop_x (P : Positions) (Qf : Nat → AS → Prop) (qf : ∀ i a, FI P i a → Qf i a → Qf (i + 1) (frOut a)) :
    ∀ d i (ans : Ans) (cs : Coins) (st : MachineState) (a : AS), i + d = FC P → Sim st a →
      st.pc.toNat = 4096 + 4 * 4977 → FI P i a → Qf i a →
      ORuns ⟨st, ans, cs⟩ (fun c' cy k => k = 0 ∧
        cy = 21 * d + 5 * ((610 * P.card + fT P (FC P)) / 64 - (610 * P.card + fT P i) / 64) ∧
        c'.ans = ans ∧ c'.cs = cs ∧ ∃ a', Sim c'.st a' ∧ c'.st.pc.toNat = 4096 + 4 * 5003 ∧ FE P a' ∧ Qf (FC P) a')
  | 0, i, _, _, _, _, hd, _, _, fi, _ => absurd fi.il (by omega)
  | d + 1, i, ans, cs, st, a, hd, hs, hpc, fi, q => by
    refine (fr_step_x P i ans cs hs hpc fi).bind ?_
    rintro ⟨st1, ans1, cs1⟩ cy1 k1 ⟨hk1, hcy1, ha1, hcs1, a1, hs1, e1, h⟩
    change ans1 = ans at ha1
    change cs1 = cs at hcs1
    subst ans1
    subst cs1
    have q1 : Qf (i + 1) a1 := by rw [e1]; exact qf i a fi q
    have m1 : (610 * P.card + fT P i) / 64 ≤ (610 * P.card + fT P (i + 1)) / 64 :=
      Nat.div_le_div_right (by have := fT_le_succ P i; omega)
    rcases h with ⟨hlast, hpc1, fe⟩ | ⟨hmore, hpc1, fi1⟩
    · have hd0 : d = 0 := by omega
      subst hd0
      have e : fT P (FC P) = fT P (i + 1) := by rw [hlast]
      exact ORuns.refl ⟨by omega, by omega, rfl, rfl, a1, hs1, hpc1, fe, by rw [← hlast]; exact q1⟩
    · refine (fr_loop_x P Qf qf d (i + 1) ans cs st1 a1 (by omega) hs1 hpc1 fi1 q1).mono ?_
      rintro c' cy k ⟨hk, hcy, rest⟩
      refine ⟨by omega, ?_, rest⟩
      have m2 : (610 * P.card + fT P (i + 1)) / 64 ≤ (610 * P.card + fT P (FC P)) / 64 :=
        Nat.div_le_div_right (by have := fT_mono P (show i + 1 ≤ FC P by omega); omega)
      omega

set_option maxRecDepth 65536 in
/-- Words 4975–4976: the frontier pointer, and the skip when there is no frontier node. -/
theorem fr_entry_x (P : Positions) (ans : Ans) (cs : Coins) {st : MachineState} {a : AS}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 4975) (re : RE P a) :
    ORuns ⟨st, ans, cs⟩ (fun c' cy k => k = 0 ∧ cy = 2 ∧ c'.ans = ans ∧ c'.cs = cs ∧ ∃ a', Sim c'.st a' ∧
      a' = arun a [.ADDI .x6 .x20 2560#12] ∧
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
    refine ORuns.refl ⟨by omega, by omega, rfl, rfl, a1, sim_setPC hs1 _, rfl, Or.inl ⟨h0, ?_, ?_⟩⟩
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
    refine ORuns.refl ⟨by omega, by omega, rfl, rfl, a1, sim_setPC hs1 _, rfl, Or.inr ⟨by omega, ?_, ?_⟩⟩
    · show (st1.pc + 4).toNat = _
      exact opc_next hpc1' (by decide)
    · refine ⟨by omega, (a1o _ (by decide)).trans re.x3, (a1o _ (by decide)).trans re.x5, a1x6,
        (a1o _ (by decide)).trans re.x8, (a1o _ (by decide)).trans re.x19, ?_, ba, ?_⟩
      · rw [(a1o _ (by decide)).trans re.x21]; exact congrArg _ (by ring)
      · intro i' hi'; rw [a1m]; exact re.fl i' hi'
set_option maxRecDepth 65536 in
/-- Words 5003–5010: store the partial word if any, then `a1 = (x22 − x19) + ⌈x24/8⌉`, `t0 = 1`,
`a0 = 0`, to the halting `ECALL` at word 5011. -/
theorem flush_x (P : Positions) (ans : Ans) (cs : Coins) {st : MachineState} {a : AS}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 5003) (fe : FE P a) :
    ORuns ⟨st, ans, cs⟩ (fun c' cy k => k = 0 ∧ cy = 7 + (if oT P % 64 = 0 then 0 else 1) ∧
      c'.st.pc.toNat = 4096 + 4 * 5011 ∧ c'.st.getReg .x5 = 1 ∧ c'.st.getReg .x10 = 0 ∧
      c'.st.getReg .x11 = BitVec.ofNat 64 (416 * P.card + 24 * FC P + (oT P + 7) / 8) ∧
      c'.ans = ans ∧ c'.cs = cs ∧ MEq c'.st (fM P a)) := by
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
        c'.st.getReg .x11 = BitVec.ofNat 64 (416 * P.card + 24 * FC P + (oT P + 7) / 8) ∧
        c'.ans = ans ∧ c'.cs = cs ∧ MEq c'.st a'.m) := by
    intro st' a' hs' hpc' y22 y24 y19
    refine oruns_straight hs' hpc' (ovalid_of_avalid a' fL rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) rfl cL (by decide) ?_
    intro st2 hs2 hpc2
    rw [orun_arun _ _ rfl] at hs2
    refine ⟨rfl, rfl, hpc2, ?_, ?_, ?_, rfl, rfl, ?_⟩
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
    · have e : (arun a' fL).m = a'.m := by simp only [fL, C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set]
      exact e ▸ hs2.2
  refine ORuns.step0 (gstep_beq hs hpc (by decide) cB) ?_
  rw [x24, AS.get_x0]
  by_cases h0 : oT P % 64 = 0
  · have hb : (BitVec.ofNat 64 (oT P % 64) == (0 : Word)) = true := by rw [h0]; simp
    simp only [hb, ↓reduceIte]
    have hpc5 : (st.setPC (st.pc + signExtend13 8#13)).pc.toNat = 4096 + 4 * 5005 :=
      (opc_fwd hpc (d := 2) (by decide) (by decide)).trans (by decide)
    refine (tail _ a (sim_setPC hs _) hpc5 x22 x24 fe.x19).mono ?_
    rintro c' cy k ⟨hk, hcy, hp, h5, h10, h11, ha, hc, hm⟩
    refine ⟨hk, ?_, hp, h5, h10, h11, ha, hc, by rw [fM, ite_eq_left h0]; exact hm⟩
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
    rintro c' cy k ⟨hk, hcy, hp, h5, h10, h11, ha, hc, hm⟩
    refine ⟨hk, ?_, hp, h5, h10, h11, ha, hc, by rw [fM, ite_eq_right h0]; exact hm⟩
    have h1 : ocost [Instr.SD .x22 .x23 0#12] = 1 := rfl
    rw [ite_eq_right h0]; omega

/-- **The front of the opener**: with at least one position, `4630 + 6k` cycles and no call from
the official initial state to word 4637 with the record-loop invariant `RI td P 0`. -/
theorem open_front_x (td : TD) (P : Positions) (hK : 1 ≤ P.card) (ans : Ans) (cs : Coins) :
    ORuns ⟨ost0 td P, ans, cs⟩ (fun c' cy k => k = 0 ∧ cy = 4630 + 6 * P.card ∧ c'.ans = ans ∧ c'.cs = cs ∧
      ∃ a, Sim c'.st a ∧ c'.st.pc.toNat = 4096 + 4 * 4637 ∧ RI td P 0 a ∧ a.get .x23 = 0) := by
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
  refine ⟨by omega, ?_, rfl, rfl, _, hs4, by rw [hpc5, frontS_length], ri, frontS_x23 a3⟩
  rw [frontS_cost, hcy3, show ocost s0 = 6 from rfl, show ocost s1 = 4 from rfl]
  omega

set_option maxRecDepth 65536 in
/-- **The whole opening with content invariants**: with at least one position and a stationary answer
stream, the run halts as in `open_all`, and its final memory satisfies `F` whenever the record
invariant `Q` and frontier invariant `Qf` are carried by each segment's explicit final state. -/
theorem open_all_x (td : TD) (P : Positions) (hK : 1 ≤ P.card) (ans : Ans) (hA : (fun i => ans (i + 1)) = ans)
    (cs : Coins) (Q Qf : Nat → AS → Prop) (F : Memory → Prop)
    (q0 : ∀ a, RI td P 0 a → a.get .x23 = 0 → Q 0 a)
    (qs : ∀ j a, RI td P j a → Q j a → Q (j + 1) (rOut (ans 0 (invQ (arun a s1R).m (recQ a))) a))
    (qe : ∀ a, RE P a → Q P.card a → Qf 0 (arun a [.ADDI .x6 .x20 2560#12]))
    (qf : ∀ i a, FI P i a → Qf i a → Qf (i + 1) (frOut a))
    (qF : ∀ a, FE P a → Qf (FC P) a → F (fM P a)) :
    ORuns ⟨ost0 td P, ans, cs⟩ (fun c' cy k => k = P.card ∧ cy + 1 = oCyc P ∧
      fetch oimg c'.st = some (.base .ECALL) ∧ c'.st.getReg .x5 = 1 ∧ c'.st.getReg .x10 = 0 ∧
      c'.st.getReg .x11 = BitVec.ofNat 64 (oLen P) ∧ ∃ M, MEq c'.st M ∧ F M) := by
  have hK0 : ¬ P.card = 0 := by omega
  have cE : oprog.getD 5011 .ECALL = .ECALL := (codeAt_oTail 399 (by decide)).trans (by decide)
  have hoT : oT P = 610 * P.card + fT P (FC P) := rfl
  refine (open_front_x td P hK ans cs).bind ?_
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

/-- **The opening against a fixed oracle** (at least one position): `pure` of one successful execution
whose final memory satisfies `F`, given the content invariants for the oracle's answer stream. -/
theorem opening_fixed_x (oracle : Oracle) (td : TD) (P : Positions) (hK : 1 ≤ P.card)
    (Q Qf : Nat → AS → Prop) (F : Memory → Prop)
    (q0 : ∀ a, RI td P 0 a → a.get .x23 = 0 → Q 0 a)
    (qs : ∀ j a, RI td P j a → Q j a → Q (j + 1) (rOut (oracleAns oracle 0 (invQ (arun a s1R).m (recQ a))) a))
    (qe : ∀ a, RE P a → Q P.card a → Qf 0 (arun a [.ADDI .x6 .x20 2560#12]))
    (qf : ∀ i a, FI P i a → Qf i a → Qf (i + 1) (frOut a))
    (qF : ∀ a, FE P a → Qf (FC P) a → F (fM P a)) :
    ∃ (st : MachineState) (cy k : Nat), fixedOracleRun oracle (GradedReferenceImage.submission.run .opening (td, P)) =
      pure ⟨.success, st, cy, k⟩ ∧ st.getReg .x11 = BitVec.ofNat 64 (oLen P) ∧ ∃ M, MEq st M ∧ F M := by
  rw [orun_eq]
  obtain ⟨m, c', cy, k, g, hk, hcy, hf, h5, h10, h11, M, hM, hF⟩ :=
    open_all_x td P hK (oracleAns oracle) rfl (fun _ => 0) Q Qf F q0 qs qe qf qF
  have hm := GRun.steps_le g
  have hb := oCyc_le P
  rw [show GradedReferenceImage.submission.steps .opening = m + ((17179934720 - m - 1) + 1) by rw [ostep_count]; omega]
  have e := gexec_of_run g (17179934720 - m - 1) true hf h5
  rw [fixed_gexec oracle oimg _ _ true (fun _ => 0) (by rw [e])]
  rw [e]
  refine ⟨c'.st, 1 + cy, 0 + k, ?_, h11, M, hM, hF⟩
  simp [h10, Execution.charge]
  try omega

end GradedParent.C8
