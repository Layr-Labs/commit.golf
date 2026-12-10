import CommitGolfCandidate.C8Body

/-! # C8: the fixed segments of one record

* `s1R` (words 4637–4644): load the position, address its stored reply;
* `s2` (words 4646–4664): the salt words (from the inverse-permutation reply), the level-0 sibling
  (from the stored permutation replies), and `x17 = 2^24 + p`;
* `l1` (words 4665–4676): the level-1 sibling heap node.

Each lemma covers every memory content and every oracle reply. -/

namespace CommitGolfCandidate.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec TwoPermutationPrototype TwoPermutationPrototype.RV64
open CommitGolfCandidate.C7 (AS Sim arun AValid IDXw ww_same ww_ne arun_append arun_get_of_not_mem sim_setPC)

set_option autoImplicit false

def s1R : List Instr := [.LD .x16 .x14 0#12, .SRLI .x6 .x16 1#6, .MUL .x6 .x6 .x27, .ADD .x6 .x6 .x26,
  .ANDI .x7 .x16 1#12, .SUB .x28 .x0 .x7, .ANDI .x28 .x28 200#12, .ADD .x10 .x6 .x28]

def s2b : List Instr := [.SUB .x28 .x0 .x28, .ANDI .x28 .x28 184#12, .ADD .x28 .x28 .x12,
  .LD .x29 .x28 0#12, .SD .x21 .x29 0#12, .LD .x29 .x28 8#12, .SD .x21 .x29 8#12, .SLLI .x28 .x7 5#6,
  .SUB .x28 .x6 .x28, .LD .x29 .x28 200#12, .SD .x21 .x29 16#12, .LD .x29 .x28 208#12, .SD .x21 .x29 24#12,
  .LD .x29 .x28 216#12, .SD .x21 .x29 32#12, .LD .x29 .x28 224#12, .SD .x21 .x29 40#12, .OR .x17 .x16 .x1]

def s2 : List Instr := .XORI .x28 .x7 1#12 :: s2b

def cp4 : List Instr := [.SLLI .x6 .x6 5#6, .ADD .x6 .x6 .x8, .LD .x29 .x6 0#12, .SD .x21 .x29 48#12,
  .LD .x29 .x6 8#12, .SD .x21 .x29 56#12, .LD .x29 .x6 16#12, .SD .x21 .x29 64#12, .LD .x29 .x6 24#12,
  .SD .x21 .x29 72#12]

def l1 : List Instr := lvH 1 ++ cp4

def tlS : List Instr := [.ADDI .x21 .x21 416#12, .ADDI .x14 .x14 8#12]

/-! ### Small bit-vector facts -/

theorem negand200 (b : Nat) (hb : b < 2) :
    ((0 : Word) - BitVec.ofNat 64 b) &&& signExtend12 200#12 = BitVec.ofNat 64 (200 * b) := by
  interval_cases b <;> decide

theorem xor_bit (b : Nat) (hb : b < 2) : BitVec.ofNat 64 b ^^^ signExtend12 1#12 = BitVec.ofNat 64 (1 - b) := by
  interval_cases b <;> decide

theorem negand184 (b : Nat) (hb : b < 2) :
    ((0 : Word) - BitVec.ofNat 64 b) &&& signExtend12 184#12 = BitVec.ofNat 64 (184 * b) := by
  interval_cases b <;> decide

theorem or24 (p : Nat) (hp : p < 2 ^ 24) :
    BitVec.ofNat 64 p ||| BitVec.ofNat 64 16777216 = BitVec.ofNat 64 (16777216 + p) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : p ||| 2 ^ 24 = p + 2 ^ 24 := Nat.or_two_pow_eq_add_of_lt hp
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), show (16777216 : Nat) % 2 ^ 64 = 2 ^ 24 by norm_num, h1,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-! ### Segment 1 -/

theorem s1_facts (a : AS) {p X : Nat} (hp : p < 2 ^ 24) (x14 : a.get .x14 = BitVec.ofNat 64 (8 * X))
    (hX : 8 * X + 8 ≤ 2 ^ 36) (hm : a.m X = BitVec.ofNat 64 p)
    (x26 : a.get .x26 = BitVec.ofNat 64 (8 * TDw + 536871080)) (x27 : a.get .x27 = BitVec.ofNat 64 400) :
    AValid a s1R ∧ (arun a s1R).get .x10 = BitVec.ofNat 64 (8 * (TDw + 67108885 + 25 * p)) ∧
      (arun a s1R).get .x16 = BitVec.ofNat 64 p ∧ (arun a s1R).get .x7 = BitVec.ofNat 64 (p % 2) ∧
      (arun a s1R).get .x6 = BitVec.ofNat 64 (8 * TDw + 536871080 + 400 * (p / 2)) ∧ (arun a s1R).m = a.m ∧
      ∀ g, g ∉ [Reg.x6, .x7, .x10, .x16, .x28] → (arun a s1R).get g = a.get g := by
  have hTD : TDw = 536871428 := rfl
  have hea : (C7.ea a .x14 0#12).toNat = 8 * X + 0 := ea_ofNat x14 (by norm_num) (by omega)
  have hld : a.m ((C7.ea a .x14 0#12).toNat / 8) = BitVec.ofNat 64 p := by
    rw [hea, Nat.add_zero, Nat.mul_div_cancel_left _ (by norm_num)]; exact hm
  have h6 : (a.m ((C7.ea a .x14 0#12).toNat / 8) >>> (1#6 : BitVec 6).toNat) * a.get .x27 + a.get .x26 =
      BitVec.ofNat 64 (8 * TDw + 536871080 + 400 * (p / 2)) := by
    rw [hld, x27, x26, show (1#6 : BitVec 6).toNat = 1 from rfl, C7.shr_ofNat _ _ (by omega), BitVec.ofNat_mul_ofNat,
      BitVec.ofNat_add_ofNat]
    exact congrArg (BitVec.ofNat 64) (by rw [pow_one]; ring)
  have h7 : a.m ((C7.ea a .x14 0#12).toNat / 8) &&& signExtend12 1#12 = BitVec.ofNat 64 (p % 2) := by
    rw [hld, show signExtend12 1#12 = 1#64 from rfl, C7.and1_any]
  refine ⟨⟨⟨by rw [hea]; omega, by rw [hea]; omega⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [s1R, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    rw [h6, h7, negand200 _ (Nat.mod_lt _ (by norm_num)), BitVec.ofNat_add_ofNat]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · simp (disch := decide) only [s1R, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    exact hld
  · simp (disch := decide) only [s1R, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    exact h7
  · simp (disch := decide) only [s1R, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne, AS.get_x0]
    exact h6
  · simp only [s1R, C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set]
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    exact get_of_not_mem (by simp [s1R, C7.Dsts, C7.dst]; tauto)

/-! ### Segment 2: salt, level-0 sibling, `x17` -/

theorem s2_facts (a : AS) {p J : Nat} (hp : p < 2 ^ 24) (x7 : a.get .x7 = BitVec.ofNat 64 (p % 2))
    (x6 : a.get .x6 = BitVec.ofNat 64 (8 * TDw + 536871080 + 400 * (p / 2)))
    (x12 : a.get .x12 = BitVec.ofNat 64 2560) (x16 : a.get .x16 = BitVec.ofNat 64 p)
    (x1 : a.get .x1 = BitVec.ofNat 64 16777216) (x21 : a.get .x21 = BitVec.ofNat 64 (8 * J))
    (hJ2 : 8 * J + 2048 ≤ 2 ^ 36) :
    OValid a s2 ∧ (orun a s2).get .x17 = BitVec.ofNat 64 (16777216 + p) ∧
      (∀ g, g ∉ [Reg.x17, .x28, .x29] → (orun a s2).get g = a.get g) ∧ (∀ X, X < J → (orun a s2).m X = a.m X) := by
  have hTD : TDw = 536871428 := rfl
  have hb2 : p % 2 < 2 := Nat.mod_lt _ (by norm_num)
  set a3 := a.set .x28 (a.get .x7 ^^^ signExtend12 1#12) with ha3
  have e3 : orun a s2 = arun a3 s2b := by rw [s2, orun_cons, orun_arun _ _ rfl]; rfl
  have a28 : a3.get .x28 = BitVec.ofNat 64 (1 - p % 2) := by
    rw [ha3, AS.get_set_self _ _ (by decide), x7, xor_bit _ hb2]
  have ao : ∀ g, g ≠ .x28 → a3.get g = a.get g := fun g hg => AS.get_set_ne _ _ hg
  have b6 := (ao .x6 (by decide)).trans x6
  have b7 := (ao .x7 (by decide)).trans x7
  have b12 := (ao .x12 (by decide)).trans x12
  have b16 := (ao .x16 (by decide)).trans x16
  have b1 := (ao .x1 (by decide)).trans x1
  have b21 := (ao .x21 (by decide)).trans x21
  have hc1 : 1 - p % 2 < 2 := by omega
  have k28 : (((0 : Word) - BitVec.ofNat 64 (1 - p % 2)) &&& signExtend12 184#12) + BitVec.ofNat 64 2560 =
      BitVec.ofNat 64 (184 * (1 - p % 2) + 2560) := by
    rw [negand184 _ hc1, BitVec.ofNat_add_ofNat]
  have k6 : BitVec.ofNat 64 (8 * TDw + 536871080 + 400 * (p / 2)) - BitVec.ofNat 64 (p % 2) <<< (5#6 : BitVec 6).toNat =
      BitVec.ofNat 64 (8 * TDw + 536871080 + 400 * (p / 2) - 32 * (p % 2)) := by
    rw [show (5#6 : BitVec 6).toNat = 5 from rfl, C7.shl_ofNat, C7.sub_ofNat _ _ (by omega) (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have v : AValid a3 s2b := by
    simp (disch := first | decide | omega) only [s2b, C7.AValid, C7.avalid, C7.astep, C7.ea, AS.get_x0,
      AS.get_set_self, AS.get_set_ne, AS.get_st8, a28, b12, b21, b6, b7, k28, k6, add_ofNat12, C7.ofNat_toNat_lt]
    refine ⟨trivial, trivial, trivial, ?_, ?_, ?_, ?_, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, trivial⟩ <;>
      (constructor <;> omega)
  have g17 : (arun a3 s2b).get .x17 = BitVec.ofNat 64 (16777216 + p) := by
    simp (disch := decide) only [s2b, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
      AS.get_st8]
    rw [b16, b1, or24 p hp]
  refine ⟨⟨trivial, ovalid_of_avalid _ _ rfl v⟩, by rw [e3]; exact g17, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    rw [e3, get_of_not_mem (by simp [s2b, C7.Dsts, C7.dst]; tauto), ao g hg.2.1]
  · intro X hX
    rw [e3]
    simp (disch := first | decide | omega) only [s2b, C7.arun_cons, C7.arun_nil, C7.astep, C7.ea, AS.m_set,
      AS.m_st8, AS.get_st8, AS.get_set_ne, AS.get_set_self, b21, add_ofNat12, C7.ofNat_toNat_lt, ww_ne]
    rfl

/-! ### The level-1 sibling -/

theorem l1_facts (a : AS) {p J : Nat} (hp : p < 2 ^ 24) (x8 : a.get .x8 = BitVec.ofNat 64 (8 * TDw))
    (x17 : a.get .x17 = BitVec.ofNat 64 (16777216 + p)) (x21 : a.get .x21 = BitVec.ofNat 64 (8 * J))
    (hJ2 : 8 * J + 2048 ≤ 2 ^ 36) :
    OValid a l1 ∧ (∀ g, g ∉ [Reg.x6, .x29] → (orun a l1).get g = a.get g) ∧
      (∀ X, X < J → (orun a l1).m X = a.m X) := by
  have hTD : TDw = 536871428 := rfl
  set q := (16777216 + p) / 2 ^ 1 with hqd
  have hq : q < 2 ^ 25 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  set N := q ^^^ 1 with hNd
  have hN : N < 2 ^ 25 := Nat.xor_lt_two_pow hq (by norm_num)
  set a2 := orun a (lvH 1) with ha2
  have a2x6 : a2.get .x6 = BitVec.ofNat 64 N := by
    rw [ha2, lvH, orun_cons, orun_cons, orun_nil]
    show ((ostep a _).set .x6 ((ostep a _).get .x6 ^^^ signExtend12 1#12)).get .x6 = _
    rw [AS.get_set_self _ _ (by decide)]
    show ((a.set .x6 (a.get .x17 >>> (BitVec.ofNat 6 1).toNat)).get .x6 ^^^ _) = _
    rw [AS.get_set_self _ _ (by decide), x17, show (BitVec.ofNat 6 1).toNat = 1 from rfl,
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
  have k6 : BitVec.ofNat 64 N <<< (5#6 : BitVec 6).toNat + BitVec.ofNat 64 (8 * TDw) =
      BitVec.ofNat 64 (32 * N + 8 * TDw) := by
    rw [show (5#6 : BitVec 6).toNat = 5 from rfl, C7.shl_ofNat, BitVec.ofNat_add_ofNat]
    exact congrArg (BitVec.ofNat 64) (by ring)
  have e : orun a l1 = arun a2 cp4 := by rw [l1, orun_append, orun_arun _ _ rfl]
  have v : AValid a2 cp4 := by
    simp (disch := first | decide | omega) only [cp4, C7.AValid, C7.avalid, C7.astep, C7.ea,
      AS.get_set_self, AS.get_set_ne, AS.get_st8, a2x6, b8, b21, k6, add_ofNat12, C7.ofNat_toNat_lt]
    refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> (constructor <;> omega)
  refine ⟨OValid.append (a := a) (xs := lvH 1) ⟨trivial, trivial, trivial⟩ (ovalid_of_avalid _ _ rfl v), ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    rw [e, get_of_not_mem (by simp [cp4, C7.Dsts, C7.dst]; tauto), a2o g hg.1]
  · intro X hX
    rw [e]
    simp (disch := first | decide | omega) only [cp4, C7.arun_cons, C7.arun_nil, C7.astep, C7.ea, AS.m_set,
      AS.m_st8, AS.get_st8, AS.get_set_ne, AS.get_set_self, b21, add_ofNat12, C7.ofNat_toNat_lt, ww_ne]
    rfl

end CommitGolfCandidate.C8
