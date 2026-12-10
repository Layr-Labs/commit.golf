import CommitGolfCandidate.C9GFront

/-! # C9 Phase C: the frontier loop (words 5750–5794), forward and exact

For every frontier node `n = FL[i]` the checker copies three section-A words into `CT(n)` and
reads `frW n` stream bits into its top word. When the record words and stream bits encode the
honest node (`FrOK`), `CT(n)` holds the honest heap node afterwards. When the stream is then
exhausted, the cap loop starts at node 255 with every frontier node and every opened group root
holding its honest value. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7 CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false
set_option linter.unusedSimpArgs false

theorem SM.frame {SB Bw : Nat} {m m' : Memory} (h : SM SB Bw m) (f : ∀ X, Bw ≤ X → m' X = m X) : SM SB Bw m' :=
  fun u hu => (f _ (by omega)).trans (h u hu)

/-! ### The two reader paths of the frontier loop -/

set_option maxHeartbeats 1000000 in
theorem frfast_vals (a : AS) {r SB c n : Nat} (hr1 : 39 ≤ r) (hr2 : r ≤ 46) (hrn : r ≤ n) (hn : n < 64)
    (h23 : a.get .x23 = BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ n)) (h24 : a.get .x24 = BitVec.ofNat 64 n)
    (h31 : a.get .x31 = BitVec.ofNat 64 r) (h13 : a.get .x13 = BitVec.ofNat 64 (64 - r)) :
    (arun a frFast).get .x10 = BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ r) ∧
    (arun a frFast).get .x23 = BitVec.ofNat 64 (SB / 2 ^ (c + r) % 2 ^ (n - r)) ∧
    (arun a frFast).get .x24 = BitVec.ofNat 64 (n - r) ∧
    (arun a frFast).m = a.m ∧ (arun a frFast).get .x22 = a.get .x22 := by
  have s13 : (BitVec.ofNat 64 (64 - r)).toNat % 64 = 64 - r := by rw [BitVec.toNat_ofNat]; omega
  have s31 : (BitVec.ofNat 64 r).toNat % 64 = r := by rw [BitVec.toNat_ofNat]; omega
  simp (disch := decide) only [frFast, arun_cons, arun_nil, astep, AS.get_set_self, AS.get_set_ne, AS.m_set, h13,
    h23, h24, h31, s13, s31]
  refine ⟨?_, ?_, ?_, trivial, trivial⟩
  · apply BitVec.eq_of_toNat_eq
    rw [shlr_toNat _ (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega) :
        2 ^ n ≤ 2 ^ 64)), show 64 - (64 - r) = r by omega, mod_mod_pow _ hrn,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega) :
        2 ^ r ≤ 2 ^ 64))]
  · apply BitVec.eq_of_toNat_eq
    have hlt : SB / 2 ^ c % 2 ^ n < 2 ^ 64 :=
      lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      Nat.shiftRight_eq_div_pow, mod_pow_div _ hrn, div_div_pow]
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  · exact sub_ofNat _ _ hrn (by omega)

set_option maxHeartbeats 1000000 in
theorem frslow_vals (a : AS) {r SB c n u Bw : Nat} (hr1 : 39 ≤ r) (hr2 : r ≤ 46) (hnr : n < r)
    (hc : c + n = 64 * u) (hu : Bw + u < 2 ^ 33)
    (h22 : a.get .x22 = BitVec.ofNat 64 (8 * (Bw + u)))
    (h23 : a.get .x23 = BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ n)) (h24 : a.get .x24 = BitVec.ofNat 64 n)
    (h31 : a.get .x31 = BitVec.ofNat 64 r) (h13 : a.get .x13 = BitVec.ofNat 64 (64 - r))
    (hW : a.m (Bw + u) = BitVec.ofNat 64 (SB / 2 ^ (64 * u) % 2 ^ 64)) :
    (arun a frSlow).get .x10 = BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ r) ∧
    (arun a frSlow).get .x23 = BitVec.ofNat 64 (SB / 2 ^ (c + r) % 2 ^ (n + 64 - r)) ∧
    (arun a frSlow).get .x24 = BitVec.ofNat 64 (n + 64 - r) ∧
    (arun a frSlow).m = a.m ∧
    (arun a frSlow).get .x22 = BitVec.ofNat 64 (8 * (Bw + (u + 1))) := by
  have s13 : (BitVec.ofNat 64 (64 - r)).toNat % 64 = 64 - r := by rw [BitVec.toNat_ofNat]; omega
  have e33 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  have hA : (BitVec.ofNat 64 (8 * (Bw + u)) + signExtend12 0#12).toNat / 8 = Bw + u := by
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat]; omega
  have hn64 : n < 64 := by omega
  simp (disch := decide) only [frSlow, arun_cons, arun_nil, astep, AS.get_set_self, AS.get_set_ne,
    AS.m_set, s13, ea, h13, h22, h23, h24, h31, hA, hW]
  refine ⟨?_, ?_, ?_, trivial, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    have hsh : (BitVec.ofNat 64 n).toNat % 64 = n := by rw [BitVec.toNat_ofNat]; omega
    rw [hsh, shlr_toNat _ (by omega), show 64 - (64 - r) = r by omega, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega) :
        2 ^ n ≤ 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity) : SB / 2 ^ (64 * u) % 2 ^ 64 < 2 ^ 64),
      slow_val SB c n u hn64 hc (by omega), BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  · apply BitVec.eq_of_toNat_eq
    have hd : (BitVec.ofNat 64 r - BitVec.ofNat 64 n).toNat % 64 = r - n := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
      rw [this]; omega
    rw [BitVec.toNat_ushiftRight, hd, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity) : SB / 2 ^ (64 * u) % 2 ^ 64 < 2 ^ 64),
      Nat.shiftRight_eq_div_pow, mod_pow_div _ (by omega : r - n ≤ 64), div_div_pow,
      show 64 * u + (r - n) = c + r by omega, show 64 - (r - n) = n + 64 - r by omega]
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show signExtend12 64#12 = BitVec.ofNat 64 64 from rfl, BitVec.toNat_ofNat]
    have : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
    rw [this]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show signExtend12 8#12 = BitVec.ofNat 64 8 from rfl,
      BitVec.toNat_ofNat]
    have : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
    rw [this]; omega

/-! ### The head of the body (words 5754–5769) -/

def frA1 : List Instr := [.LD .x7 .x6 0#12, .SLLI .x28 .x7 5#6, .ADD .x28 .x28 .x9]

def frCopy : List Instr := [.LD .x29 .x21 0#12, .SD .x28 .x29 0#12, .LD .x29 .x21 8#12, .SD .x28 .x29 8#12,
  .LD .x29 .x21 16#12, .SD .x28 .x29 16#12, .ADDI .x21 .x21 24#12]

def frA3 : List Instr := [.SLTIU .x30 .x7 256#12, .SLLI .x31 .x30 3#6, .SUB .x31 .x31 .x30, .ADDI .x31 .x31 39#12,
  .ADDI .x13 .x0 64#12, .SUB .x13 .x13 .x31]

theorem frA_split : frA = frA1 ++ frCopy ++ frA3 := rfl

set_option maxRecDepth 20000 in
theorem frA1_facts (a : AS) {n i : Nat} (hn : n < 512) (hi : i < 256)
    (x6 : a.get .x6 = BitVec.ofNat 64 (8 * (64 + i))) (x9 : a.get .x9 = BitVec.ofNat 64 (8 * CTw 0))
    (hfl : a.m (64 + i) = BitVec.ofNat 64 n) :
    AValid a frA1 ∧ (arun a frA1).get .x7 = BitVec.ofNat 64 n ∧
    (arun a frA1).get .x28 = BitVec.ofNat 64 (8 * CTw n) ∧ (arun a frA1).m = a.m ∧
    (∀ g, g ≠ .x7 → g ≠ .x28 → (arun a frA1).get g = a.get g) := by
  have x9' : a.get .x9 = BitVec.ofNat 64 33548288 := x9
  refine ⟨?_, ?_, ?_, ?_, fun g h1 h2 => arun_get_of_not_mem _ _ _ (by
    simp only [frA1, Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or]
    exact ⟨h1, h2, h2⟩)⟩
  · simp only [frA1, AValid, avalid, ea, x6]
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat]
    exact ⟨⟨by omega, by omega⟩, trivial, trivial, trivial⟩
  · c7run [frA1, arun_cons, arun_nil, x6, hfl]
  · rw [show 8 * CTw n = n * 2 ^ 5 + 33548288 by unfold CTw; omega]
    c7run [frA1, arun_cons, arun_nil, x6, x9', hfl]
  · simp only [frA1, arun_cons, arun_nil, astep, AS.m_set]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem frCopy_facts (b : AS) {C X : Nat} (hC : C + 4 ≤ X) (hX : X + 3 ≤ 2 ^ 33)
    (x28 : b.get .x28 = BitVec.ofNat 64 (8 * C)) (x21 : b.get .x21 = BitVec.ofNat 64 (8 * X)) :
    AValid b frCopy ∧ (∀ j, j < 3 → (arun b frCopy).m (C + j) = b.m (X + j)) ∧
    (∀ Y, Y < C ∨ C + 3 ≤ Y → (arun b frCopy).m Y = b.m Y) ∧
    (arun b frCopy).get .x21 = BitVec.ofNat 64 (8 * (X + 3)) ∧ (arun b frCopy).get .x28 = b.get .x28 ∧
    (∀ g, g ≠ .x29 → g ≠ .x21 → (arun b frCopy).get g = b.get g) := by
  have hX' : X + 3 ≤ 8589934592 := hX
  refine ⟨?_, ?_, ?_, ?_, ?_, fun g h1 h2 => arun_get_of_not_mem _ _ _ (by
    simp only [frCopy, Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or]
    exact ⟨h1, h1, h1, h2⟩)⟩
  · simp only [frCopy, AValid, avalid]
    c7run [x28, x21]
    omega
  · intro j hj
    interval_cases j <;> c7run [frCopy, arun_cons, arun_nil, x28, x21]
  · intro Y hY
    c7run [frCopy, arun_cons, arun_nil, x28, x21]
  · rw [show 8 * (X + 3) = 8 * X + 24 by ring]
    c7run [frCopy, arun_cons, arun_nil, x28, x21]
  · c7run [frCopy, arun_cons, arun_nil]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem frA3_facts (b : AS) {n : Nat} (hn : n < 512) (x7 : b.get .x7 = BitVec.ofNat 64 n) :
    (arun b frA3).get .x31 = BitVec.ofNat 64 (frW n) ∧ (arun b frA3).get .x13 = BitVec.ofNat 64 (64 - frW n) ∧
    (arun b frA3).m = b.m ∧ (∀ g, g ≠ .x30 → g ≠ .x31 → g ≠ .x13 → (arun b frA3).get g = b.get g) := by
  refine ⟨?_, ?_, by simp only [frA3, arun_cons, arun_nil, astep, AS.m_set], fun g h1 h2 h3 =>
    arun_get_of_not_mem _ _ _ (by
      simp only [frA3, Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or]
      exact ⟨h1, h2, h2, h2, h3, h3⟩)⟩
  · unfold frW
    by_cases hlt : n < 256
    · rw [ite_eq_right (by omega)]
      c7run [frA3, arun_cons, arun_nil, x7, BitVec.ult, hlt, BitVec.reduceSub, BitVec.reduceAdd]
    · rw [ite_eq_left (by omega)]
      c7run [frA3, arun_cons, arun_nil, x7, BitVec.ult, hlt, BitVec.reduceSub, BitVec.reduceAdd]
  · unfold frW
    by_cases hlt : n < 256
    · rw [ite_eq_right (by omega)]
      c7run [frA3, arun_cons, arun_nil, x7, BitVec.ult, hlt, BitVec.reduceSub, BitVec.reduceAdd]
    · rw [ite_eq_left (by omega)]
      c7run [frA3, arun_cons, arun_nil, x7, BitVec.ult, hlt, BitVec.reduceSub, BitVec.reduceAdd]

theorem AValid_append : ∀ (a : AS) (xs ys : List Instr), AValid a xs → AValid (arun a xs) ys → AValid a (xs ++ ys)
  | _, [], _, _, h => h
  | a, i :: is, ys, h1, h => ⟨h1.1, AValid_append (astep a i) is ys h1.2 h⟩

/-- Disjoint cap-table entries. -/
theorem ct_frame {m m' : Memory} {n q : Nat} (hq : q ≠ n) (f : ∀ X, X < CTw n ∨ CTw n + 4 ≤ X → m' X = m X) :
    W4 m' (CTw q) = W4 m (CTw q) :=
  W4_congr fun k hk => f _ (by unfold CTw; omega)

/-! ### Loop state -/

/-- **Frontier-loop state** before entry `i`. -/
structure GFL (oracle : Oracle) (hp : Nat → Digest) (c : Ctx) (SB Bw : Nat) (i : Nat) (a : AS) : Prop where
  ile : i ≤ c.cnt
  mf : MF c a.m
  x3 : a.get .x3 = BitVec.ofNat 64 (512 + 8 * c.cnt)
  x4 : a.get .x4 = 16383#64
  x5 : a.get .x5 = 0#64
  x6 : a.get .x6 = BitVec.ofNat 64 (8 * (64 + i))
  x8 : a.get .x8 = BitVec.ofNat 64 (8 * CMw)
  x9 : a.get .x9 = BitVec.ofNat 64 (8 * CTw 0)
  x20 : a.get .x20 = 2048#64
  x21 : a.get .x21 = BitVec.ofNat 64 (8 * (PRFw + 52 * c.K + 3 * i))
  bb : BB SB Bw (610 * c.K + frOff c i) a
  hr : HRec oracle hp c SB Bw a.m
  ct : ∀ j < c.K, W4 a.m (CTw (256 + c.grp j)) = hp (256 + c.grp j)
  fv : ∀ i' < i, W4 a.m (CTw (c.fl i')) = hp (c.fl i')

def GFrAt (oracle : Oracle) (hp : Nat → Digest) (c : Ctx) (SB Bw : Nat) (i : Nat) (d : Cfg) : Prop :=
  ∃ a, Sim d.1 a ∧ GFL oracle hp c SB Bw i a ∧
    ((d.1.pc.toNat = 4096 + 4 * 5754 ∧ i < c.cnt) ∨ (d.1.pc.toNat = 4096 + 4 * 5789 ∧ i = c.cnt))

/-! ### Words 5786–5788: store the top word, advance, loop or leave -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem gfr_st (oracle : Oracle) (hp : Nat → Digest) (c : Ctx) {SB Bw i : Nat} {st : MachineState} {a b : AS}
    {rows : List PublicRow} (hs : Sim st b) (hpc : st.pc.toNat = 4096 + 4 * 5786) (hi : i < c.cnt)
    (gs : GFL oracle hp c SB Bw i a) (x28 : b.get .x28 = BitVec.ofNat 64 (8 * CTw (c.fl i)))
    (x10 : b.get .x10 = BitVec.ofNat 64 (SB / 2 ^ (610 * c.K + frOff c i) % 2 ^ frW (c.fl i)))
    (mv : ∀ j, j < 3 → b.m (CTw (c.fl i) + j) = a.m (PRFw + 52 * c.K + 3 * i + j))
    (mo : ∀ X, X < CTw (c.fl i) ∨ CTw (c.fl i) + 3 ≤ X → b.m X = a.m X)
    (x21 : b.get .x21 = BitVec.ofNat 64 (8 * (PRFw + 52 * c.K + 3 * (i + 1))))
    (bb : BB SB Bw (610 * c.K + frOff c (i + 1)) b)
    (regs : ∀ g, g ∈ [Reg.x3, .x4, .x5, .x6, .x8, .x9, .x20] → b.get g = a.get g) :
    Go oracle (st, rows) (GFrAt oracle hp c SB Bw (i + 1)) := by
  have c0 : CodeAt 5786 [.SD .x28 .x10 24#12, .ADDI .x6 .x6 8#12] := codeAt_A (m := 907) (by rfl) (by decide)
  have cB : C6.prog.getD 5788 .ECALL = .BNE .x6 .x3 8056#13 :=
    (codeAt_A (m := 909) (ops := [.BNE .x6 .x3 8056#13]) (by rfl) (by decide)).head
  obtain ⟨-, hn2, hn5⟩ := gs.mf.flfr i hi
  have hcnt := gs.mf.cnt
  set n := c.fl i with hn
  have hC8 : 8 * CTw n + 32 < 18446744073709551616 := by unfold CTw; omega
  have hv : AValid b [.SD .x28 .x10 24#12, .ADDI .x6 .x6 8#12] := by
    refine ⟨?_, trivial, trivial⟩
    show (ea b .x28 24#12).toNat + 8 ≤ 2 ^ 36 ∧ (ea b .x28 24#12).toNat % 8 = 0
    unfold ea
    rw [x28, show signExtend12 24#12 = BitVec.ofNat 64 24 from rfl, BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat]
    unfold CTw at hC8 ⊢
    omega
  refine go_arun oracle hs hpc rfl c0 (by decide) hv ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 5788 := hpc1
  set b1 := arun b [.SD .x28 .x10 24#12, .ADDI .x6 .x6 8#12] with hb1
  have fr1 : ∀ g, g ≠ .x6 → b1.get g = b.get g := fun g h1 =>
    arun_get_of_not_mem _ _ _ (by
      simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false]
      exact h1)
  have hm1 : b1.m = writeWord b.m (CTw n + 3) (b.get .x10) := by
    rw [hb1]
    generalize CTw n = C at x28 hC8 ⊢
    c7run [arun_cons, arun_nil, x28]
  have x6a : b.get .x6 = BitVec.ofNat 64 (8 * (64 + i)) := (regs _ (by decide)).trans gs.x6
  have e6 : b1.get .x6 = BitVec.ofNat 64 (8 * (64 + (i + 1))) := by
    rw [show 8 * (64 + (i + 1)) = 8 * (64 + i) + 8 by ring, hb1]
    c7run [arun_cons, arun_nil, x6a]
  -- the memory after the store
  have mo1 : ∀ X, X < CTw n ∨ CTw n + 4 ≤ X → b1.m X = a.m X := fun X hX => by
    rw [hm1, ww_ne _ _ (by omega)]
    exact mo X (by omega)
  have hval : W4 b1.m (CTw n) = hp n := by
    rw [← gs.hr.fk i hi]
    unfold W4 sib3
    congr 1
    funext k
    fin_cases k
    · show b1.m (CTw n + 0) = _
      rw [hm1, ww_ne _ _ (by omega)]; exact mv 0 (by decide)
    · show b1.m (CTw n + 1) = _
      rw [hm1, ww_ne _ _ (by omega)]; exact mv 1 (by decide)
    · show b1.m (CTw n + 2) = _
      rw [hm1, ww_ne _ _ (by omega)]; exact mv 2 (by decide)
    · show b1.m (CTw n + 3) = _
      rw [hm1, ww_same, x10]
      rfl
  have hfrA : ∀ X, PRFw ≤ X → b1.m X = a.m X := fun X hX => mo1 X (Or.inr (by unfold CTw PRFw at *; omega))
  have gs1 : GFL oracle hp c SB Bw (i + 1) b1 := by
    refine ⟨by omega, gs.mf.frame fun X hX => mo1 X (by unfold CTw at hX ⊢; omega),
      (fr1 _ (by decide)).trans ((regs _ (by decide)).trans gs.x3),
      (fr1 _ (by decide)).trans ((regs _ (by decide)).trans gs.x4),
      (fr1 _ (by decide)).trans ((regs _ (by decide)).trans gs.x5), e6,
      (fr1 _ (by decide)).trans ((regs _ (by decide)).trans gs.x8),
      (fr1 _ (by decide)).trans ((regs _ (by decide)).trans gs.x9),
      (fr1 _ (by decide)).trans ((regs _ (by decide)).trans gs.x20),
      (fr1 _ (by decide)).trans x21, bb.congr fun g hg => fr1 g (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> decide),
      gs.hr.frame hfrA, fun j hj => ?_, fun i' hi' => ?_⟩
    · rw [ct_frame (fr_ne_root gs.mf hi hj).symm mo1]
      exact gs.ct j hj
    · rcases Nat.lt_or_ge i' i with h | h
      · by_cases he : c.fl i' = n
        · rw [he, hval]
        · rw [ct_frame he mo1]
          exact gs.fv i' h
      · rw [show i' = i by omega]
        exact hval
  have hd := dstep_bne oracle (rows := rows) hs1 hpc1' (by decide) cB
  have x3' : b1.get .x3 = BitVec.ofNat 64 (512 + 8 * c.cnt) := gs1.x3
  rw [e6, x3'] at hd
  refine go_br oracle hd (fun hcnd => ?_) (fun hcnd => ?_)
  · have hne : i + 1 ≠ c.cnt := by
      intro h
      have : BitVec.ofNat 64 (8 * (64 + (i + 1))) = BitVec.ofNat 64 (512 + 8 * c.cnt) := by
        congr 1; omega
      rw [this] at hcnd
      simp at hcnd
    refine Go.done ⟨b1, sim_setPC hs1 _, gs1, Or.inl ⟨?_, by omega⟩⟩
    rw [pc_setPC]
    exact (pc_back hpc1' (d := 34) (by decide) (by decide) (by decide)).trans (by decide)
  · have hq : BitVec.ofNat 64 (8 * (64 + (i + 1))) = BitVec.ofNat 64 (512 + 8 * c.cnt) := by
      by_contra hne
      have h' : (BitVec.ofNat 64 (8 * (64 + (i + 1))) != BitVec.ofNat 64 (512 + 8 * c.cnt)) = true :=
        bne_iff_ne.mpr hne
      rw [h'] at hcnd
      exact absurd hcnd (by decide)
    have he : i + 1 = c.cnt := by
      have := congrArg BitVec.toNat hq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    refine Go.done ⟨b1, sim_setPC hs1 _, gs1, Or.inr ⟨?_, he⟩⟩
    rw [pc_setPC]
    exact pc_next hpc1' (by decide)

theorem not_frRegs {g : Reg} (hg : g ∈ [Reg.x3, .x4, .x5, .x6, .x8, .x9, .x20]) : g ∉ frRegs := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### One iteration (words 5754–5788) -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **One frontier-loop iteration, forward and exact.** -/
theorem gfr_body (oracle : Oracle) (hp : Nat → Digest) (c : Ctx) {SB Bw i : Nat} {st : MachineState} {a : AS}
    {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 5754) (hi : i < c.cnt)
    (gs : GFL oracle hp c SB Bw i a) : Go oracle (st, rows) (GFrAt oracle hp c SB Bw (i + 1)) := by
  have cA : CodeAt 5754 frA := codeAt_A (m := 875) (by rfl) (by decide)
  have cB : C6.prog.getD 5770 .ECALL = .BLTU .x24 .x31 24#13 :=
    (codeAt_A (m := 891) (ops := [.BLTU .x24 .x31 24#13]) (by rfl) (by decide)).head
  have cF : CodeAt 5771 frFast := codeAt_A (m := 892) (by rfl) (by decide)
  have cJ : C6.prog.getD 5775 .ECALL = .JAL .x0 44#21 :=
    (codeAt_A (m := 896) (ops := [.JAL .x0 44#21]) (by rfl) (by decide)).head
  have cS : CodeAt 5776 frSlow := codeAt_A (m := 897) (by rfl) (by decide)
  obtain ⟨-, hn2, hn5⟩ := gs.mf.flfr i hi
  have hcnt := gs.mf.cnt
  have hK := gs.mf.k2
  set n := c.fl i with hn
  have hr := gs.hr
  have hbw1 := hr.bw1
  have haw := hr.aw
  have hbw3 := hr.bw3
  have e33 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  have e24 : (2 : Nat) ^ 24 = 16777216 := by norm_num
  have hmono := frOff_mono c (c.cnt - (i + 1)) (i + 1)
  rw [show i + 1 + (c.cnt - (i + 1)) = c.cnt by omega] at hmono
  have hoff : frOff c (i + 1) = frOff c i + frW n := rfl
  have hw1 := frW_ge n
  have hw2 := frW_le n
  obtain ⟨v1, e7, e28, em1, eg1⟩ := frA1_facts a hn5 (by omega) gs.x6 gs.x9 (gs.mf.flmem i hi)
  set a1 := arun a frA1 with ha1
  have x21_1 : a1.get .x21 = BitVec.ofNat 64 (8 * (PRFw + 52 * c.K + 3 * i)) :=
    (eg1 _ (by decide) (by decide)).trans gs.x21
  obtain ⟨v2, mv2, mo2, e21, e28', eg2⟩ := frCopy_facts a1 (C := CTw n) (X := PRFw + 52 * c.K + 3 * i)
    (by unfold CTw PRFw; omega) (by unfold PRFw at *; omega) e28 x21_1
  set a2 := arun a1 frCopy with ha2
  have x7_2 : a2.get .x7 = BitVec.ofNat 64 n := (eg2 _ (by decide) (by decide)).trans e7
  obtain ⟨e31, e13, em3, eg3⟩ := frA3_facts a2 hn5 x7_2
  set a3 := arun a2 frA3 with ha3
  have eA : arun a frA = a3 := by rw [frA_split, arun_append, arun_append]
  have vA : AValid a frA := by
    rw [frA_split]
    refine AValid_append _ _ _ (AValid_append _ _ _ v1 v2) ?_
    rw [arun_append]
    simp [frA3, AValid, avalid]
  have keepA : ∀ g, g ∉ frRegs → a3.get g = a.get g := fun g hg => by
    rw [← eA]; exact arun_get_of_not_mem _ _ _ (fun h => hg (frA_dsts g h))
  have m3 : ∀ j, j < 3 → a3.m (CTw n + j) = a.m (PRFw + 52 * c.K + 3 * i + j) := fun j hj => by
    rw [em3, mv2 j hj, em1]
  have mo3 : ∀ X, X < CTw n ∨ CTw n + 3 ≤ X → a3.m X = a.m X := fun X hX => by
    rw [em3, mo2 X hX, em1]
  have x28_3 : a3.get .x28 = BitVec.ofNat 64 (8 * CTw n) :=
    (eg3 _ (by decide) (by decide) (by decide)).trans (e28'.trans e28)
  have x21_3 : a3.get .x21 = BitVec.ofNat 64 (8 * (PRFw + 52 * c.K + 3 * (i + 1))) := by
    rw [eg3 _ (by decide) (by decide) (by decide), e21]
    congr 2
  have bb3 : BB SB Bw (610 * c.K + frOff c i) a3 := gs.bb.congr fun g hg => by
    rw [← eA]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact arun_get_of_not_mem _ _ _ (by decide)
  obtain ⟨u, nb, h22, h24, hnb, hcu, h23⟩ := bb3
  refine go_arun oracle hs hpc rfl cA (by decide) vA ?_
  intro st1 hs1 hpc1
  rw [eA] at hs1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 5770 := hpc1
  have hd := dstep_bltu oracle (rows := rows) hs1 hpc1' (by decide) cB
  have regs_of : ∀ (b : AS) (ops : List Instr), (∀ d ∈ Dsts ops, d ∈ frRegs) →
      ∀ g, g ∈ [Reg.x3, .x4, .x5, .x6, .x8, .x9, .x20] → (arun a3 ops).get g = a.get g := fun b ops hops g hg =>
    (arun_get_of_not_mem _ _ _ (fun h => not_frRegs hg (hops g h))).trans (keepA g (not_frRegs hg))
  refine go_br oracle hd (fun hlt => ?_) (fun hge => ?_)
  · -- slow path
    have hnr : nb < frW n := by
      rw [BitVec.ult, h24, e31] at hlt
      simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at hlt
      omega
    have hu : Bw + u < 2 ^ 33 := by
      have : u ≤ (610 * c.K + frOff c c.cnt) / 64 := by omega
      omega
    have hW : a3.m (Bw + u) = BitVec.ofNat 64 (SB / 2 ^ (64 * u) % 2 ^ 64) := by
      rw [mo3 _ (Or.inr (by unfold CTw PRFw at *; omega))]
      exact hr.sm u hu
    obtain ⟨v10, v23, v24, vm, v22⟩ := frslow_vals a3 hw1 hw2 hnr hcu hu h22 h23 h24 e31 e13 hW
    have hpc2 : (st1.setPC (st1.pc + signExtend13 24#13)).pc.toNat = 4096 + 4 * 5776 := by
      rw [pc_setPC]; exact (pc_fwd hpc1' (d := 6) (by decide) (by decide)).trans (by decide)
    have hvS : AValid a3 frSlow := by
      simp only [frSlow, AValid, avalid, true_and, and_true, ea, h22, signExtend12]
      rw [show BitVec.signExtend 64 (0#12) = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat]
      constructor <;> omega
    refine go_arun oracle (sim_setPC hs1 _) hpc2 rfl cS (by decide) hvS ?_
    intro st2 hs2 hpc3
    refine gfr_st oracle hp c hs2 hpc3 hi gs ((arun_get_of_not_mem frSlow a3 .x28 (by decide)).trans x28_3) v10
      (fun j hj => by rw [vm]; exact m3 j hj) (fun X hX => by rw [vm]; exact mo3 X hX)
      ((arun_get_of_not_mem frSlow a3 .x21 (by decide)).trans x21_3)
      ⟨u + 1, nb + 64 - frW n, v22, v24, by omega, by rw [hoff]; omega, by rw [hoff, ← Nat.add_assoc]; exact v23⟩
      (regs_of a3 frSlow frSlow_dsts)
  · -- fast path
    have hrn : frW n ≤ nb := by
      rw [BitVec.ult, h24, e31] at hge
      simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat] at hge
      omega
    obtain ⟨v10, v23, v24, vm, v22⟩ := frfast_vals a3 hw1 hw2 hrn hnb h23 h24 e31 e13
    have hpc2 : (st1.setPC (st1.pc + 4)).pc.toNat = 4096 + 4 * 5771 := by
      rw [pc_setPC]; exact pc_next hpc1' (by decide)
    refine go_arun oracle (sim_setPC hs1 _) hpc2 rfl cF (by decide) (by simp [frFast, AValid, avalid]) ?_
    intro st2 hs2 hpc3
    have hpc3' : st2.pc.toNat = 4096 + 4 * 5775 := hpc3
    refine Go.step (dstep_jal oracle (rows := rows) hpc3' (by decide) cJ) ?_
    have hpc4 : (st2.setPC (st2.pc + signExtend21 44#21)).pc.toNat = 4096 + 4 * 5786 := by
      rw [pc_setPC]; exact (pc_fwd hpc3' (d := 11) (by decide) (by decide)).trans (by decide)
    refine gfr_st oracle hp c (sim_setPC hs2 _) hpc4 hi gs
      ((arun_get_of_not_mem frFast a3 .x28 (by decide)).trans x28_3) v10
      (fun j hj => by rw [vm]; exact m3 j hj) (fun X hX => by rw [vm]; exact mo3 X hX)
      ((arun_get_of_not_mem frFast a3 .x21 (by decide)).trans x21_3)
      ⟨u, nb - frW n, v22.trans h22, v24, by omega, by rw [hoff]; omega, by rw [hoff, ← Nat.add_assoc]; exact v23⟩
      (regs_of a3 frFast frFast_dsts)

/-! ### Entry (words 5750–5753) -/

set_option maxRecDepth 20000 in
theorem gfr_entry (oracle : Oracle) (hp : Nat → Digest) (c : Ctx) {SB Bw : Nat} {st : MachineState} {a : AS}
    {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 5750) (rx : GRX oracle hp c SB Bw a) :
    Go oracle (st, rows) (GFrAt oracle hp c SB Bw 0) := by
  have c0 : CodeAt 5750 [.LUI .x29 2#20, .SUB .x9 .x17 .x29, .ADDI .x6 .x20 2560#12] :=
    codeAt_A (m := 871) (by rfl) (by decide)
  have cB : C6.prog.getD 5753 .ECALL = .BEQ .x6 .x3 144#13 :=
    (codeAt_A (m := 874) (ops := [.BEQ .x6 .x3 144#13]) (by rfl) (by decide)).head
  refine go_arun oracle hs hpc rfl c0 (by decide) (by simp [AValid, avalid]) ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 5753 := hpc1
  set a1 := arun a [.LUI .x29 2#20, .SUB .x9 .x17 .x29, .ADDI .x6 .x20 2560#12] with ha1
  have fr1 : ∀ g, g ≠ .x29 → g ≠ .x9 → g ≠ .x6 → a1.get g = a.get g := fun g h1 h2 h3 =>
    arun_get_of_not_mem _ _ _ (by
      simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or]
      exact ⟨h1, h2, h3⟩)
  have em1 : a1.m = a.m := by simp only [ha1, arun_cons, arun_nil, astep, AS.m_set]
  have x17' : a.get .x17 = BitVec.ofNat 64 33556480 := rx.x17
  have x20 := rx.lr.x20
  have e9 : a1.get .x9 = BitVec.ofNat 64 (8 * CTw 0) := by
    show _ = BitVec.ofNat 64 33548288
    rw [ha1]; c7run [arun_cons, arun_nil, x17', x20]
  have e6 : a1.get .x6 = BitVec.ofNat 64 (8 * (64 + 0)) := by
    rw [ha1]; c7run [arun_cons, arun_nil, x17', x20]
  have x3' : a1.get .x3 = BitVec.ofNat 64 (512 + 8 * c.cnt) := (fr1 _ (by decide) (by decide) (by decide)).trans rx.x3
  have gs : GFL oracle hp c SB Bw 0 a1 := by
    refine ⟨Nat.zero_le _, by rw [em1]; exact rx.mf, x3',
      (fr1 _ (by decide) (by decide) (by decide)).trans rx.lr.x4,
      (fr1 _ (by decide) (by decide) (by decide)).trans rx.lr.x5, e6,
      (fr1 _ (by decide) (by decide) (by decide)).trans rx.x8, e9,
      (fr1 _ (by decide) (by decide) (by decide)).trans x20, ?_, ?_, by rw [em1]; exact rx.hr,
      by rw [em1]; exact rx.ct, fun i h => absurd h (by omega)⟩
    · rw [fr1 _ (by decide) (by decide) (by decide), rx.x21, Nat.mul_zero, Nat.add_zero]
    · rw [show frOff c 0 = 0 from rfl, Nat.add_zero]
      exact rx.bb.congr fun g hg => fr1 g (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> decide) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> decide) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> decide)
  have hd := dstep_beq oracle (rows := rows) hs1 hpc1' (by decide) cB
  have hcnt := rx.mf.cnt
  rw [e6, x3'] at hd
  refine go_br oracle hd (fun hcnd => ?_) (fun hcnd => ?_)
  · have h0 : c.cnt = 0 := by
      rw [beq_iff_eq] at hcnd
      have := congrArg BitVec.toNat hcnd
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    refine Go.done ⟨a1, sim_setPC hs1 _, gs, Or.inr ⟨?_, h0.symm⟩⟩
    rw [pc_setPC]; exact (pc_fwd hpc1' (d := 36) (by decide) (by decide)).trans (by decide)
  · have h0 : 0 < c.cnt := by
      rcases Nat.eq_zero_or_pos c.cnt with h | h
      · rw [h] at hcnd; simp at hcnd
      · exact h
    refine Go.done ⟨a1, sim_setPC hs1 _, gs, Or.inl ⟨?_, h0⟩⟩
    rw [pc_setPC]; exact pc_next hpc1' (by decide)

/-! ### The whole loop -/

theorem gfr_loop (oracle : Oracle) (hp : Nat → Digest) (c : Ctx) {SB Bw : Nat} :
    ∀ (k i : Nat) (d : Cfg), i + k = c.cnt → GFrAt oracle hp c SB Bw i d →
      Go oracle d (fun d => ∃ a, Sim d.1 a ∧ d.1.pc.toNat = 4096 + 4 * 5789 ∧ GFL oracle hp c SB Bw c.cnt a)
  | k, i, ⟨st, rows⟩, hk, ⟨a, hs, gs, h⟩ => by
    rcases h with ⟨hpc, hi⟩ | ⟨hpc, hi⟩
    · cases k with
      | zero => omega
      | succ k => exact Go.bind (gfr_body oracle hp c hs hpc hi gs) fun d h =>
          gfr_loop oracle hp c k (i + 1) d (by omega) h
    · subst hi
      exact Go.done ⟨a, hs, hpc, gs⟩

end CommitGolfCandidate.C9
