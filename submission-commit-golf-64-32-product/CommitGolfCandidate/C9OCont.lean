import CommitGolfCandidate.C9OCtl

/-! # C9 (H4): what the opener writes — the level unit

`SC B s V a`: the section-B stream after `s` bits of value `V` (`V < 2^s`): its completed words are in
memory after byte address `B`, the partial word is `x23`, and `BA` holds. A level unit appends the `r`
low bits of the sibling node's fourth word (canonical: below `2^r`) and copies its first three words
to the record (`uOut_content`). -/

namespace CommitGolfCandidate.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec TwoPermutationPrototype TwoPermutationPrototype.RV64
open CommitGolfCandidate.C7 (AS Sim MEq arun AValid IDXw ww_same ww_ne arun_append arun_get_of_not_mem sim_setPC
  wwin_out)
open CommitGolfCandidate.C9O (catC catC_lt catC_append)

set_option autoImplicit false

/-- The section-B stream state with content. -/
structure SC (B s V : Nat) (a : AS) : Prop where
  ba : BA B s a
  x23 : a.get .x23 = BitVec.ofNat 64 (V / 2 ^ (64 * (s / 64)))
  lt : V < 2 ^ s
  mem : ∀ t, t < s / 64 → a.m (B / 8 + t) = BitVec.ofNat 64 (V / 2 ^ (64 * t))

/-! ### Arithmetic of the stream -/

theorem pow_split64 (s : Nat) : (2 : Nat) ^ s = 2 ^ (64 * (s / 64)) * 2 ^ (s % 64) := by
  rw [← pow_add]; congr 1; omega

theorem part_lt {V s : Nat} (h : V < 2 ^ s) : V / 2 ^ (64 * (s / 64)) < 2 ^ (s % 64) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_split64]; exact h

theorem part_add (V s v : Nat) : (V + 2 ^ s * v) / 2 ^ (64 * (s / 64)) = V / 2 ^ (64 * (s / 64)) + 2 ^ (s % 64) * v := by
  rw [pow_split64 s, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]

theorem low_word (V s v t : Nat) (h : 64 * t + 64 ≤ s) :
    BitVec.ofNat 64 ((V + 2 ^ s * v) / 2 ^ (64 * t)) = BitVec.ofNat 64 (V / 2 ^ (64 * t)) := by
  have e : (2 : Nat) ^ s = 2 ^ (64 * t) * (2 ^ 64 * 2 ^ (s - 64 * t - 64)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [e, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [mul_assoc, Nat.add_mul_mod_self_left]

theorem stream_lt {V s v r : Nat} (hV : V < 2 ^ s) (hv : v < 2 ^ r) : V + 2 ^ s * v < 2 ^ (s + r) := by
  rw [pow_add]
  have h1 : 2 ^ s * v + 2 ^ s ≤ 2 ^ s * 2 ^ r := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv
  omega

theorem high_part {R k v : Nat} (hR : R < 2 ^ k) (hk : k ≤ 64) : (R + 2 ^ k * v) / 2 ^ 64 = v / 2 ^ (64 - k) := by
  rw [show (2 : Nat) ^ 64 = 2 ^ k * 2 ^ (64 - k) by rw [← pow_add]; congr 1; omega, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hR, Nat.zero_add]

theorem or_shift (R k : Nat) (w : Word) (hR : R < 2 ^ k) (hk : k < 64) :
    BitVec.ofNat 64 R ||| (w <<< k) = BitVec.ofNat 64 (R + 2 ^ k * w.toNat) := by
  apply BitVec.eq_of_toNat_eq
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ (64 - k) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.one_le_two_pow
  have e : (2 : Nat) ^ 64 = 2 ^ k * M := by rw [hM, ← pow_add]; congr 1; omega
  have hR64 : R < 2 ^ 64 := by
    rw [e]; exact lt_of_lt_of_le hR (Nat.le_mul_of_pos_right _ hM1)
  have hwM : w.toNat % M < M := Nat.mod_lt _ (by omega)
  have hlt : R + 2 ^ k * (w.toNat % M) < 2 ^ k * M := by
    have : 2 ^ k * (w.toNat % M) + 2 ^ k ≤ 2 ^ k * M := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hwM
    omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hR64,
    Nat.shiftLeft_eq, e, mul_comm w.toNat, Nat.mul_mod_mul_left, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hR]
  conv_rhs => rw [← Nat.mod_add_div w.toNat M]
  rw [Nat.mul_add, ← Nat.add_assoc, ← mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  omega

/-- The sibling node a level unit reads. -/
def sib (l p : Nat) : Nat := ((16777216 + p) / 2 ^ l) ^^^ 1

theorem sib_lt (l p : Nat) (hp : p < 2 ^ 24) : sib l p < 2 ^ 25 :=
  Nat.xor_lt_two_pow (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) (by norm_num)

/-! ### A level unit's content -/

/-- The sibling index after `lvH`. -/
theorem lvH_facts (a : AS) {l p : Nat} (hp : p < 2 ^ 24) (hl : l < 64)
    (x17 : a.get .x17 = BitVec.ofNat 64 (16777216 + p)) :
    (orun a (lvH l)).get .x6 = BitVec.ofNat 64 (sib l p) ∧ (orun a (lvH l)).m = a.m ∧
      ∀ g, g ≠ .x6 → (orun a (lvH l)).get g = a.get g := by
  refine ⟨?_, rfl, ?_⟩
  · rw [lvH, orun_cons, orun_cons, orun_nil]
    show ((ostep a _).set .x6 ((ostep a _).get .x6 ^^^ signExtend12 1#12)).get .x6 = _
    rw [AS.get_set_self _ _ (by decide)]
    show ((a.set .x6 (a.get .x17 >>> (BitVec.ofNat 6 l).toNat)).get .x6 ^^^ _) = _
    rw [AS.get_set_self _ _ (by decide), x17, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      C7.shr_ofNat _ _ (by omega), xor1_ofNat _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    rfl
  · intro g hg
    rw [lvH, orun_cons, orun_cons, orun_nil]
    show ((ostep a _).set .x6 _).get g = _
    rw [AS.get_set_ne _ _ hg]
    show (a.set .x6 _).get g = _
    rw [AS.get_set_ne _ _ hg]

set_option maxRecDepth 65536 in
/-- The copy part `cpa`: the three record words, the frame, the stream word and pointer. -/
theorem cpa_facts (b : AS) {o r N J s : Nat} (hN : N < 2 ^ 25) (ho : o + 16 < 2048) (ho8 : o % 8 = 0)
    (hr : r < 64) (x6 : b.get .x6 = BitVec.ofNat 64 N) (x8 : b.get .x8 = BitVec.ofNat 64 (8 * TDw))
    (x21 : b.get .x21 = BitVec.ofNat 64 (8 * J)) (x24 : b.get .x24 = BitVec.ofNat 64 (s % 64))
    (hJ1 : TDw + 2 ^ 27 ≤ J) (hJ2 : 8 * J + 2048 ≤ 2 ^ 36) :
    (arun b (cpa o r)).m (J + o / 8) = b.m (TDw + 4 * N) ∧
    (arun b (cpa o r)).m (J + o / 8 + 1) = b.m (TDw + 4 * N + 1) ∧
    (arun b (cpa o r)).m (J + o / 8 + 2) = b.m (TDw + 4 * N + 2) ∧
    (∀ X, (X < J + o / 8 ∨ J + o / 8 + 3 ≤ X) → (arun b (cpa o r)).m X = b.m X) ∧
    (arun b (cpa o r)).get .x29 = b.m (TDw + 4 * N + 3) ∧
    (arun b (cpa o r)).get .x23 = b.get .x23 ||| (b.m (TDw + 4 * N + 3) <<< (s % 64)) ∧
    (arun b (cpa o r)).get .x24 = BitVec.ofNat 64 (s % 64 + r) := by
  have hTD : TDw = 536871428 := rfl
  have kk : N * 32 + 8 * TDw = 8 * (TDw + 4 * N) := by ring
  have e1 : J + o / 8 + 1 = J + (o + 8) / 8 := by omega
  have e2 : J + o / 8 + 2 = J + (o + 16) / 8 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [cpa]
    c7sym [x6, x8, x21, x24, kk, C7.sx12_small, Nat.mod_mod]
  · rw [e1]; simp only [cpa]
    c7sym [x6, x8, x21, x24, kk, C7.sx12_small, Nat.mod_mod]
  · rw [e2]; simp only [cpa]
    c7sym [x6, x8, x21, x24, kk, C7.sx12_small, Nat.mod_mod]
  · intro X hX
    simp only [cpa]
    c7sym [x6, x8, x21, x24, kk, C7.sx12_small, Nat.mod_mod]
  · simp only [cpa]
    c7sym [x6, x8, x21, x24, kk, C7.sx12_small, Nat.mod_mod]
  · simp only [cpa]
    c7sym [x6, x8, x21, x24, kk, C7.sx12_small, Nat.mod_mod]
  · simp only [cpa]
    c7sym [x24, C7.sx12_small]


set_option maxRecDepth 65536 in
/-- The word store `apS` when the stream fills. -/
theorem apS_facts (A : AS) {r B s : Nat} (hr : r < 64) (h64 : 64 ≤ s % 64 + r)
    (x22 : A.get .x22 = BitVec.ofNat 64 (B + 8 * (s / 64))) (x24 : A.get .x24 = BitVec.ofNat 64 (s % 64 + r))
    (hB8 : B % 8 = 0) (hBs : B + 8 * (s / 64) + 8 ≤ 2 ^ 36) :
    (arun A (apS r)).m = writeWord A.m (B / 8 + s / 64) (A.get .x23) ∧
    (arun A (apS r)).get .x22 = BitVec.ofNat 64 (B + 8 * ((s + r) / 64)) ∧
    (arun A (apS r)).get .x24 = BitVec.ofNat 64 ((s + r) % 64) ∧
    (arun A (apS r)).get .x23 = BitVec.ofNat 64 ((A.get .x29).toNat / 2 ^ (64 - s % 64)) ∧
    (∀ g, g ∉ uRegs → (arun A (apS r)).get g = A.get g) := by
  have hs1 : 1 ≤ s % 64 := by omega
  have kb : (B + 8 * (s / 64)) / 8 = B / 8 + s / 64 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [apS, C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set, AS.m_st8]
    rw [ea_ofNat x22 (by norm_num) (by omega), Nat.add_zero, kb]
  · simp (disch := decide) only [apS, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
      AS.get_st8]
    rw [x22, add_ofNat12 (B + 8 * (s / 64)) 8 (by norm_num)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · simp (disch := decide) only [apS, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
      AS.get_st8, AS.get_x0]
    rw [x24, add_m64 (s % 64 + r) h64 (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · simp (disch := decide) only [apS, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
      AS.get_st8, AS.get_x0]
    rw [x24, add_m64 (s % 64 + r) h64 (by omega),
      show signExtend12 (BitVec.ofNat 12 r) = BitVec.ofNat 64 r from C7.sx12_small r (by omega),
      show (0 : Word) + BitVec.ofNat 64 r = BitVec.ofNat 64 r from BitVec.eq_of_toNat_eq (by simp),
      C7.sub_ofNat _ _ (by omega) (by omega), C7.ofNat_toNat_lt _ (by omega),
      show (r - (s % 64 + r - 64)) % 64 = 64 - s % 64 by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (BitVec.isLt _))]
  · intro g hg
    simp only [uRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    exact get_of_not_mem (by simp [apS, C7.Dsts, C7.dst]; tauto)

set_option maxRecDepth 65536 in
/-- **A level unit, exactly**: the three record words are the sibling node's first three words, the
stream gains the fourth word's `r` bits (canonical: below `2^r`), nothing else below the stream's next
word changes, and only `uRegs` change. -/
theorem uOut_content (a : AS) {l o r p J B s V : Nat} (hp : p < 2 ^ 24) (hl : l < 64) (ho : o + 16 < 2048)
    (ho8 : o % 8 = 0) (hr : r < 64)
    (x8 : a.get .x8 = BitVec.ofNat 64 (8 * TDw)) (x17 : a.get .x17 = BitVec.ofNat 64 (16777216 + p))
    (x21 : a.get .x21 = BitVec.ofNat 64 (8 * J)) (sc : SC B s V a)
    (hJ1 : TDw + 2 ^ 27 ≤ J) (hJ2 : 8 * J + 2048 ≤ 2 ^ 36) (hJB : 8 * J + o + 24 ≤ B) (hB8 : B % 8 = 0)
    (hBs : B + 8 * (s / 64) + 8 ≤ 2 ^ 36)
    (canon : (a.m (TDw + 4 * sib l p + 3)).toNat < 2 ^ r) :
    (∀ i, i < 3 → (uOut l o r a).m (J + o / 8 + i) = a.m (TDw + 4 * sib l p + i)) ∧
    SC B (s + r) (V + 2 ^ s * (a.m (TDw + 4 * sib l p + 3)).toNat) (uOut l o r a) ∧
    (∀ X, X < B / 8 + s / 64 → (X < J + o / 8 ∨ J + o / 8 + 3 ≤ X) → (uOut l o r a).m X = a.m X) ∧
    (∀ g, g ∉ uRegs → (uOut l o r a).get g = a.get g) := by
  obtain ⟨⟨x22, x24, x25⟩, x23, vlt, smem⟩ := sc
  obtain ⟨h6, hm, ho2⟩ := lvH_facts a hp hl x17
  have b8 := (ho2 .x8 (by decide)).trans x8
  have b21 := (ho2 .x21 (by decide)).trans x21
  have b24 := (ho2 .x24 (by decide)).trans x24
  obtain ⟨c0, c1, c2, cf, c29, c23, c24⟩ :=
    cpa_facts (orun a (lvH l)) (sib_lt l p hp) ho ho8 hr h6 b8 b21 b24 hJ1 hJ2
  have eA : uA l o r a = arun (orun a (lvH l)) (cpa o r) := rfl
  rw [← eA, hm] at c0 c1 c2 c29 c23
  rw [← eA] at cf c24
  rw [ho2 .x23 (by decide), x23] at c23
  generalize a.m (TDw + 4 * sib l p + 3) = v at canon c29 c23 ⊢
  have hR := part_lt vlt
  have hk : s % 64 < 64 := Nat.mod_lt _ (by norm_num)
  rw [or_shift _ _ v hR hk] at c23
  have a3o : ∀ g, g ∉ uRegs → (uA l o r a).get g = a.get g := by
    intro g hg
    have hg' := hg
    simp only [uRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hg'
    rw [eA, get_of_not_mem (by simp [cpa, C7.Dsts, C7.dst]; tauto), ho2 g hg'.1]
  have a3x22 : (uA l o r a).get .x22 = BitVec.ofNat 64 (B + 8 * (s / 64)) := by
    rw [eA, get_of_not_mem (by simp [cpa, C7.Dsts, C7.dst]), ho2 .x22 (by decide), x22]
  have a3x25 : (uA l o r a).get .x25 = BitVec.ofNat 64 64 := (a3o .x25 (by simp [uRegs])).trans x25
  have a3m : ∀ X, (X < J + o / 8 ∨ J + o / 8 + 3 ≤ X) → (uA l o r a).m X = a.m X := by
    intro X hX; rw [cf X hX, hm]
  have hcond : ((uA l o r a).get .x24).toNat = s % 64 + r := by rw [c24, C7.ofNat_toNat_lt _ (by omega)]
  have rec3 : ∀ i, i < 3 → (uA l o r a).m (J + o / 8 + i) = a.m (TDw + 4 * sib l p + i) := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with h | h | h <;> subst h
    · simpa only [Nat.add_zero] using c0
    · exact c1
    · exact c2
  by_cases hf : s % 64 + r < 64
  · have eU : uOut l o r a = uA l o r a := by rw [uOut, ite_eq_left (by rw [hcond]; exact hf)]
    rw [eU]
    refine ⟨rec3, ⟨⟨?_, ?_, a3x25⟩, ?_, stream_lt vlt canon, ?_⟩, fun X _ hX => a3m X hX, a3o⟩
    · rw [a3x22]; exact congrArg _ (by omega)
    · rw [c24]; exact congrArg _ (by omega)
    · rw [c23, show (s + r) / 64 = s / 64 by omega, part_add]
    · intro t ht
      rw [a3m _ (Or.inr (by omega)), smem t (by omega), low_word V s _ t (by omega)]
  · have h64 : 64 ≤ s % 64 + r := Nat.le_of_not_lt hf
    have eU : uOut l o r a = arun (uA l o r a) (apS r) := by
      rw [uOut, ite_eq_right (by rw [hcond]; exact hf)]
    obtain ⟨dm, d22, d24, d23, dO⟩ := apS_facts (uA l o r a) hr h64 a3x22 c24 hB8 hBs
    rw [eU]
    have hBJ : J + o / 8 + 3 ≤ B / 8 := by omega
    refine ⟨?_, ⟨⟨d22, d24, ?_⟩, ?_, stream_lt vlt canon, ?_⟩, ?_, ?_⟩
    · intro i hi
      rw [dm, ww_ne _ _ (by omega), rec3 i hi]
    · exact (dO .x25 (by simp [uRegs])).trans a3x25
    · rw [d23, c29, show 64 * ((s + r) / 64) = 64 * (s / 64) + 64 by omega, pow_add, ← Nat.div_div_eq_div_mul,
        part_add, high_part hR (by omega)]
    · intro t ht
      rw [dm]
      by_cases ht' : t < s / 64
      · rw [ww_ne _ _ (by omega), a3m _ (Or.inr (by omega)), smem t ht', low_word V s _ t (by omega)]
      · have e : t = s / 64 := by omega
        subst e
        rw [ww_same, c23, part_add]
    · intro X hX hX'
      rw [dm, ww_ne _ _ (by omega), a3m X hX']
    · intro g hg
      rw [dO g hg, a3o g hg]


/-! ### Segment 2 and level 1 -/

set_option maxRecDepth 65536 in
/-- Segment 2's stores: the salt words from the answer window, the mate's four reply words. -/
theorem s2_content (b : AS) {p J : Nat} (hp : p < 2 ^ 24) (x7 : b.get .x7 = BitVec.ofNat 64 (p % 2))
    (x6 : b.get .x6 = BitVec.ofNat 64 (8 * TDw + 536871080 + 400 * (p / 2)))
    (x12 : b.get .x12 = BitVec.ofNat 64 2560) (x21 : b.get .x21 = BitVec.ofNat 64 (8 * J))
    (hJ1 : TDw + 2 ^ 29 ≤ J) (hJ2 : 8 * J + 2048 ≤ 2 ^ 36) :
    (orun b s2).m J = b.m (320 + 23 * (1 - p % 2)) ∧
    (orun b s2).m (J + 1) = b.m (321 + 23 * (1 - p % 2)) ∧
    (orun b s2).m (J + 2) = b.m (TDw + 67108910 + 50 * (p / 2) - 4 * (p % 2)) ∧
    (orun b s2).m (J + 3) = b.m (TDw + 67108910 + 50 * (p / 2) - 4 * (p % 2) + 1) ∧
    (orun b s2).m (J + 4) = b.m (TDw + 67108910 + 50 * (p / 2) - 4 * (p % 2) + 2) ∧
    (orun b s2).m (J + 5) = b.m (TDw + 67108910 + 50 * (p / 2) - 4 * (p % 2) + 3) ∧
    (∀ X, (X < J ∨ J + 6 ≤ X) → (orun b s2).m X = b.m X) := by
  have hTD : TDw = 536871428 := rfl
  have hb2 : p % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hc1 : 1 - p % 2 < 2 := by omega
  have e3 : orun b s2 = arun (b.set .x28 (b.get .x7 ^^^ signExtend12 1#12)) s2b := by
    rw [s2, orun_cons, orun_arun _ _ rfl]; rfl
  generalize ha3 : b.set .x28 (b.get .x7 ^^^ signExtend12 1#12) = a3 at e3
  have a28 : a3.get .x28 = BitVec.ofNat 64 (1 - p % 2) := by
    rw [← ha3, AS.get_set_self _ _ (by decide), x7, xor_bit _ hb2]
  have ao : ∀ g, g ≠ .x28 → a3.get g = b.get g := fun g hg => by rw [← ha3]; exact AS.get_set_ne _ _ hg
  have a3m : a3.m = b.m := by rw [← ha3]; rfl
  have b6 := (ao .x6 (by decide)).trans x6
  have b12 := (ao .x12 (by decide)).trans x12
  have b21 := (ao .x21 (by decide)).trans x21
  have k28 : (((0 : Word) - BitVec.ofNat 64 (1 - p % 2)) &&& signExtend12 184#12) + BitVec.ofNat 64 2560 =
      BitVec.ofNat 64 (184 * (1 - p % 2) + 2560) := by
    rw [negand184 _ hc1, BitVec.ofNat_add_ofNat]
  have k6 : BitVec.ofNat 64 (8 * TDw + 536871080 + 400 * (p / 2)) - BitVec.ofNat 64 (p % 2) <<< (5#6 : BitVec 6).toNat =
      BitVec.ofNat 64 (8 * TDw + 536871080 + 400 * (p / 2) - 32 * (p % 2)) := by
    rw [show (5#6 : BitVec 6).toNat = 5 from rfl, C7.shl_ofNat, C7.sub_ofNat _ _ (by omega) (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have b7 := (ao .x7 (by decide)).trans x7
  rw [e3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (intro X hX
       simp (disch := first | decide | omega) only [s2b, C7.arun_cons, C7.arun_nil, C7.astep, C7.ea, AS.m_set,
         AS.m_st8, AS.get_st8, AS.get_set_ne, AS.get_set_self, AS.get_x0, a28, b12, b21, b6, b7, k28, k6,
         add_ofNat12, C7.ofNat_toNat_lt, ww_ne, ww_same, a3m])
    | (simp (disch := first | decide | omega) only [s2b, C7.arun_cons, C7.arun_nil, C7.astep, C7.ea, AS.m_set,
         AS.m_st8, AS.get_st8, AS.get_set_ne, AS.get_set_self, AS.get_x0, a28, b12, b21, b6, b7, k28, k6,
         add_ofNat12, C7.ofNat_toNat_lt, ww_ne, ww_same, a3m, Nat.add_zero, Nat.mul_div_cancel_left,
         Nat.mul_add_div]
       try (congr 1; omega))

set_option maxRecDepth 65536 in
/-- The level-1 copy: four words of the level-1 sibling node. -/
theorem l1_content (b : AS) {p J : Nat} (hp : p < 2 ^ 24) (x8 : b.get .x8 = BitVec.ofNat 64 (8 * TDw))
    (x17 : b.get .x17 = BitVec.ofNat 64 (16777216 + p)) (x21 : b.get .x21 = BitVec.ofNat 64 (8 * J))
    (hJ1 : TDw + 2 ^ 27 ≤ J) (hJ2 : 8 * J + 2048 ≤ 2 ^ 36) :
    (orun b l1).m (J + 6) = b.m (TDw + 4 * sib 1 p) ∧
    (orun b l1).m (J + 7) = b.m (TDw + 4 * sib 1 p + 1) ∧
    (orun b l1).m (J + 8) = b.m (TDw + 4 * sib 1 p + 2) ∧
    (orun b l1).m (J + 9) = b.m (TDw + 4 * sib 1 p + 3) ∧
    (∀ X, (X < J + 6 ∨ J + 10 ≤ X) → (orun b l1).m X = b.m X) := by
  have hTD : TDw = 536871428 := rfl
  obtain ⟨h6, hm, ho2⟩ := lvH_facts b (l := 1) hp (by norm_num) x17
  have hN := sib_lt 1 p hp
  have e : orun b l1 = arun (orun b (lvH 1)) cp4 := by rw [l1, orun_append, orun_arun _ _ rfl]
  generalize orun b (lvH 1) = a2 at e h6 hm ho2
  have b8 := (ho2 .x8 (by decide)).trans x8
  have b21 := (ho2 .x21 (by decide)).trans x21
  have kk : sib 1 p * 32 + 8 * TDw = 8 * (TDw + 4 * sib 1 p) := by ring
  rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (intro X hX
       simp only [cp4]
       c7sym [h6, b8, b21, kk, C7.sx12_small, hm])
    | (simp only [cp4]
       c7sym [h6, b8, b21, kk, C7.sx12_small, hm])

/-- The stream state depends only on `x22`–`x25` and the completed words. -/
theorem SC.transport {B s V : Nat} {a b : AS} (sc : SC B s V a)
    (hr : ∀ g, g ∈ [Reg.x22, .x23, .x24, .x25] → b.get g = a.get g)
    (hm : ∀ t, t < s / 64 → b.m (B / 8 + t) = a.m (B / 8 + t)) : SC B s V b :=
  ⟨⟨(hr .x22 (by simp)).trans sc.ba.x22, (hr .x24 (by simp)).trans sc.ba.x24, (hr .x25 (by simp)).trans sc.ba.x25⟩,
    (hr .x23 (by simp)).trans sc.x23, sc.lt, fun t ht => (hm t ht).trans (sc.mem t ht)⟩

theorem catC_fst_map {α : Type} (f : α → Nat) (g : α → Nat) :
    ∀ l : List α, (catC (l.map fun u => (f u, g u))).1 = (l.map f).sum
  | [] => rfl
  | u :: t => by simp only [List.map_cons, catC, List.sum_cons, catC_fst_map f g t]

/-- One stream chunk of a unit: the fourth word's `r` bits. -/
def uChunk (M : Memory) (p : Nat) (u : Nat × Nat × Nat) : Nat × Nat := (u.2.2, (M (TDw + 4 * sib u.1 p + 3)).toNat)

/-- **The level units, exactly** (by induction over a suffix of the table). -/
theorem lOut_content (p J B : Nat) (hp : p < 2 ^ 24) (hB8 : B % 8 = 0) (hJ1 : TDw + 2 ^ 27 ≤ J)
    (hJ2 : 8 * J + 2048 ≤ 2 ^ 36) :
    ∀ (t : List (Nat × Nat × Nat)) (a : AS) (s V : Nat),
    (∀ u ∈ t, u.1 < 64 ∧ u.2.1 + 16 < 2048 ∧ u.2.1 % 8 = 0 ∧ u.2.2 < 64 ∧ 8 * J + u.2.1 + 24 ≤ B ∧
       (a.m (TDw + 4 * sib u.1 p + 3)).toNat < 2 ^ u.2.2) →
    t.Pairwise (fun u v => u.2.1 + 24 ≤ v.2.1) →
    a.get .x8 = BitVec.ofNat 64 (8 * TDw) → a.get .x17 = BitVec.ofNat 64 (16777216 + p) →
    a.get .x21 = BitVec.ofNat 64 (8 * J) → SC B s V a →
    B + 8 * ((s + (t.map fun u => u.2.2).sum) / 64) + 8 ≤ 2 ^ 36 →
    SC B (s + (t.map fun u => u.2.2).sum) (V + 2 ^ s * (catC (t.map (uChunk a.m p))).2) (lOut t a) ∧
    (∀ u ∈ t, ∀ i, i < 3 → (lOut t a).m (J + u.2.1 / 8 + i) = a.m (TDw + 4 * sib u.1 p + i)) ∧
    (∀ X, X < B / 8 + s / 64 → (∀ u ∈ t, X < J + u.2.1 / 8 ∨ J + u.2.1 / 8 + 3 ≤ X) → (lOut t a).m X = a.m X) ∧
    (∀ g, g ∉ uRegs → (lOut t a).get g = a.get g)
  | [], a, s, V, _, _, _, _, _, sc, _ => by
    refine ⟨?_, fun u hu => absurd hu (by simp), fun X _ _ => rfl, fun g _ => rfl⟩
    simpa [catC, lOut] using sc
  | (l, o, r) :: t, a, s, V, hu, hpw, x8, x17, x21, sc, hBs => by
    obtain ⟨hl, ho, ho8, hr, hJB, canon⟩ := hu (l, o, r) (by simp)
    simp only at hl ho ho8 hr hJB canon
    have hsum : ((l, o, r) :: t).map (fun u => u.2.2) = r :: t.map (fun u => u.2.2) := rfl
    rw [hsum, List.sum_cons] at hBs ⊢
    have hBs1 : B + 8 * (s / 64) + 8 ≤ 2 ^ 36 := by
      have := Nat.div_le_div_right (c := 64) (show s ≤ s + (r + (t.map fun u => u.2.2).sum) by omega)
      omega
    obtain ⟨c3, csc, cfr, crg⟩ := uOut_content a hp hl ho ho8 hr x8 x17 x21 sc hJ1 hJ2 hJB hB8 hBs1 canon
    have hpw' := List.pairwise_cons.mp hpw
    -- the memory at trapdoor addresses is unchanged by the unit
    have tdm : ∀ (N i : Nat), N < 2 ^ 25 → i < 4 → (uOut l o r a).m (TDw + 4 * N + i) = a.m (TDw + 4 * N + i) := by
      intro N i hN hi
      have hTD : TDw = 536871428 := rfl
      exact cfr _ (by omega) (Or.inl (by omega))
    have hu' : ∀ u ∈ t, u.1 < 64 ∧ u.2.1 + 16 < 2048 ∧ u.2.1 % 8 = 0 ∧ u.2.2 < 64 ∧ 8 * J + u.2.1 + 24 ≤ B ∧
        ((uOut l o r a).m (TDw + 4 * sib u.1 p + 3)).toNat < 2 ^ u.2.2 := by
      intro u hu1
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hu u (List.mem_cons_of_mem _ hu1)
      exact ⟨a1, a2, a3, a4, a5, by rw [tdm _ 3 (sib_lt _ p hp) (by norm_num)]; exact a6⟩
    have g8 := (crg .x8 (by simp [uRegs])).trans x8
    have g17 := (crg .x17 (by simp [uRegs])).trans x17
    have g21 := (crg .x21 (by simp [uRegs])).trans x21
    obtain ⟨d1, d2, d3, d4⟩ := lOut_content p J B hp hB8 hJ1 hJ2 t (uOut l o r a) (s + r) _ hu' hpw'.2 g8 g17 g21 csc
      (by simpa only [Nat.add_assoc] using hBs)
    have emap : t.map (uChunk (uOut l o r a).m p) = t.map (uChunk a.m p) := by
      refine List.map_congr_left fun u _ => ?_
      simp only [uChunk]
      rw [tdm _ 3 (sib_lt _ p hp) (by norm_num)]
    rw [emap] at d1
    have ecat : catC (((l, o, r) :: t).map (uChunk a.m p)) =
        (r + (catC (t.map (uChunk a.m p))).1,
          (a.m (TDw + 4 * sib l p + 3)).toNat % 2 ^ r + 2 ^ r * (catC (t.map (uChunk a.m p))).2) := rfl
    have elo : lOut ((l, o, r) :: t) a = lOut t (uOut l o r a) := rfl
    rw [elo, ecat, Nat.mod_eq_of_lt canon]
    refine ⟨?_, ?_, ?_, fun g hg => (d4 g hg).trans (crg g hg)⟩
    · have e1 : s + (r + (t.map fun u => u.2.2).sum) = s + r + (t.map fun u => u.2.2).sum := by omega
      have e2 : V + 2 ^ s * ((a.m (TDw + 4 * sib l p + 3)).toNat + 2 ^ r * (catC (t.map (uChunk a.m p))).2) =
          V + 2 ^ s * (a.m (TDw + 4 * sib l p + 3)).toNat + 2 ^ (s + r) * (catC (t.map (uChunk a.m p))).2 := by
        rw [pow_add]; ring
      rw [e1, e2]; exact d1
    · intro u hu1 i hi
      rcases List.mem_cons.mp hu1 with e | e
      · subst e
        dsimp only
        rw [d3 _ (by
            have := Nat.div_le_div_right (c := 64) (show s ≤ s + r by omega)
            have : 8 * J + o + 24 ≤ B := hJB
            omega) (fun u hu2 => by
            have h1 : o + 24 ≤ u.2.1 := hpw'.1 u hu2
            have h2 : u.2.1 % 8 = 0 := (hu u (List.mem_cons_of_mem _ hu2)).2.2.1
            omega)]
        exact c3 i hi
      · rw [d2 u e i hi, tdm _ i (sib_lt _ p hp) (by omega)]
    · intro X hX hXu
      rw [d3 X (by
          have := Nat.div_le_div_right (c := 64) (show s ≤ s + r by omega)
          omega) (fun u hu2 => hXu u (List.mem_cons_of_mem _ hu2))]
      exact cfr X hX (hXu (l, o, r) (by simp))

end CommitGolfCandidate.C8
