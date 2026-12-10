import CommitGolfCandidate.C8Setup

/-! # C8: one tree level of the opener's record loop

Words `w … w+20` of a level unit copy three words of the level-`l` sibling heap node to the record
(section A) and append the fourth word's `r` remainder bits to the section-B bit stream, writing a
completed 64-bit word when the stream fills. The template is matched against the image by `decide`
for each of the 14 hardened levels. Every access is checked for every heap content and every
oracle reply: the addresses depend only on the position and the counters. -/

namespace CommitGolfCandidate.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec TwoPermutationPrototype TwoPermutationPrototype.RV64
open CommitGolfCandidate.C7 (AS Sim arun AValid IDXw ww_same ww_ne arun_append arun_get_of_not_mem sim_setPC)

set_option autoImplicit false

/-! ### Arithmetic helpers -/

theorem ult_ofNat (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem xor1_ofNat (q : Nat) (h : q < 2 ^ 64) :
    BitVec.ofNat 64 q ^^^ signExtend12 1#12 = BitVec.ofNat 64 (q ^^^ 1) := by
  rw [show signExtend12 1#12 = BitVec.ofNat 64 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  have hx : q ^^^ 1 < 2 ^ 64 := Nat.xor_lt_two_pow h (by norm_num)
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hx]

theorem ea_ofNat {a : AS} {rb : Reg} {v o : Nat} (h : a.get rb = BitVec.ofNat 64 v) (ho : o < 2048)
    (hv : v + o < 2 ^ 64) : (C7.ea a rb (BitVec.ofNat 12 o)).toNat = v + o := by
  unfold C7.ea
  rw [h, show signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 o from C7.sx12_small o ho, BitVec.ofNat_add_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

theorem add_m64 (x : Nat) (h1 : 64 ≤ x) (h2 : x < 128) :
    BitVec.ofNat 64 x + signExtend12 4032#12 = BitVec.ofNat 64 (x - 64) := by
  rw [show signExtend12 4032#12 = BitVec.ofNat 64 18446744073709551552 from rfl, BitVec.ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem add_ofNat12 (x o : Nat) (ho : o < 2048) :
    BitVec.ofNat 64 x + signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 (x + o) := by
  rw [show signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 o from C7.sx12_small o ho, BitVec.ofNat_add_ofNat]

/-! ### The template -/

def lvH (l : Nat) : List Instr := [.SRLI .x6 .x17 (BitVec.ofNat 6 l), .XORI .x6 .x6 1#12]

def cpa (o r : Nat) : List Instr := [.SLLI .x6 .x6 5#6, .ADD .x6 .x6 .x8,
  .LD .x29 .x6 0#12, .SD .x21 .x29 (BitVec.ofNat 12 o), .LD .x29 .x6 8#12, .SD .x21 .x29 (BitVec.ofNat 12 (o + 8)),
  .LD .x29 .x6 16#12, .SD .x21 .x29 (BitVec.ofNat 12 (o + 16)), .LD .x29 .x6 24#12,
  .SLL .x28 .x29 .x24, .OR .x23 .x23 .x28, .ADDI .x24 .x24 (BitVec.ofNat 12 r)]

def apS (r : Nat) : List Instr := [.SD .x22 .x23 0#12, .ADDI .x22 .x22 8#12, .ADDI .x24 .x24 4032#12,
  .ADDI .x28 .x0 (BitVec.ofNat 12 r), .SUB .x28 .x28 .x24, .SRL .x23 .x29 .x28]

/-- One level unit: 21 words. -/
def lvU (l o r : Nat) : List Instr := (lvH l ++ cpa o r) ++ (.BLTU .x24 .x25 28#13 :: apS r)

theorem lvU_length (l o r : Nat) : (lvU l o r).length = 21 := rfl

/-- Section-B stream state: `s` bits written after the base byte address `B`. -/
structure BA (B s : Nat) (a : AS) : Prop where
  x22 : a.get .x22 = BitVec.ofNat 64 (B + 8 * (s / 64))
  x24 : a.get .x24 = BitVec.ofNat 64 (s % 64)
  x25 : a.get .x25 = BitVec.ofNat 64 64

/-- Registers a level unit may change. -/
def uRegs : List Reg := [.x6, .x22, .x23, .x24, .x28, .x29]

theorem get_of_not_mem {a : AS} {ops : List Instr} {g : Reg} (h : g ∉ C7.Dsts ops) : (arun a ops).get g = a.get g :=
  arun_get_of_not_mem ops a g h

/-- **A level unit** of the record loop, for every heap content and every earlier reply. -/
theorem unit_run {w l o r : Nat} (hc : OCodeAt w (lvU l o r)) (hw : w + 22 ≤ 5012) (hl : l < 64)
    (ho : o + 16 < 2048) (ho8 : o % 8 = 0) (hr : r < 64)
    {st : MachineState} {a : AS} {ans : Ans} {cs : Coins} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    {p J B s L : Nat} (hp : p < 2 ^ 24)
    (x8 : a.get .x8 = BitVec.ofNat 64 (8 * TDw)) (x17 : a.get .x17 = BitVec.ofNat 64 (16777216 + p))
    (x21 : a.get .x21 = BitVec.ofNat 64 (8 * J)) (ba : BA B s a)
    (hJ1 : TDw + 2 ^ 27 ≤ J) (hJ2 : 8 * J + 2048 ≤ 2 ^ 36) (hL1 : L ≤ J) (hL2 : 8 * L ≤ B) (hB8 : B % 8 = 0)
    (hBs : B + 8 * (s / 64) + 8 ≤ 2 ^ 36) {R : GC → Nat → Nat → Prop}
    (f : ∀ st' a', Sim st' a' → st'.pc.toNat = 4096 + 4 * (w + 21) → BA B (s + r) a' →
      (∀ g, g ∉ uRegs → a'.get g = a.get g) → (∀ X, X < L → a'.m X = a.m X) →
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
    refine f _ a3 (sim_setPC hs1 _) ?_ ⟨?_, ?_, ?_⟩ a3o (fun X hX => a3m X (by omega)) _ _ ?_ rfl
    · show (st1.pc + signExtend13 28#13).toNat = _
      exact opc_fwd hpc1' (d := 7) (by decide) (by omega)
    · rw [a3x22]
      exact congrArg (BitVec.ofNat 64) (by omega)
    · rw [a3x24]
      exact congrArg (BitVec.ofNat 64) (by omega)
    · exact (a3o .x25 (by decide)).trans x25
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
    refine f _ _ hs2 ?_ ⟨a4x22, a4x24, (a4o .x25 (by decide)).trans x25⟩ a4o a4m _ _ ?_ rfl
    · rw [hpc3, show (apS r).length = 6 from rfl]
    · rw [ite_eq_right hf]; rfl

end CommitGolfCandidate.C8
