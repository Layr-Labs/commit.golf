import CommitGolfCandidate.C9GBase

/-! # C9 Phase C: the split-codec bit reader, functionally

C7's `bitread` only bounds the value the reader stores (enough for binding). For honest acceptance
the reader must return the *next* `r` bits of section B. The reader state is `BB SB Bw c a`: the
stream number `SB` (section B read least significant bit first) is laid out from word `Bw` (`SM`),
`c` bits are consumed, `s6 = x22` points at the next unread stream word `u`, `s8 = x24` holds the
number `n < 64` of buffered bits with `c + n = 64 u`, and `s7 = x23` holds exactly those bits. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7

set_option autoImplicit false

/-- Reader state after consuming `c` bits of the stream number `SB` laid out from word `Bw`. -/
def BB (SB Bw c : Nat) (a : AS) : Prop :=
  ∃ u n, a.get .x22 = BitVec.ofNat 64 (8 * (Bw + u)) ∧ a.get .x24 = BitVec.ofNat 64 n ∧ n < 64 ∧
    c + n = 64 * u ∧ a.get .x23 = BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ n)

/-- The stream words in memory. -/
def SM (SB Bw : Nat) (m : Memory) : Prop :=
  ∀ u, Bw + u < 2 ^ 33 → m (Bw + u) = BitVec.ofNat 64 (SB / 2 ^ (64 * u) % 2 ^ 64)

theorem bb_start (SB Bw : Nat) (a : AS) (h22 : a.get .x22 = BitVec.ofNat 64 (8 * Bw)) (h23 : a.get .x23 = 0#64)
    (h24 : a.get .x24 = 0#64) : BB SB Bw 0 a :=
  ⟨0, 0, by simpa using h22, by rw [h24], by norm_num, rfl, by rw [h23, Nat.pow_zero, Nat.mod_one]⟩

theorem BB.congr {SB Bw c : Nat} {a b : AS} (h : BB SB Bw c a)
    (e : ∀ g, g ∈ [Reg.x22, .x23, .x24] → b.get g = a.get g) : BB SB Bw c b := by
  obtain ⟨u, n, h22, h24, hn, hc, h23⟩ := h
  exact ⟨u, n, (e _ (by decide)).trans h22, (e _ (by decide)).trans h24, hn, hc, (e _ (by decide)).trans h23⟩

/-! ### Arithmetic -/

theorem shlr_toNat (x : Word) {s : Nat} (hs : s ≤ 64) : ((x <<< s) >>> s).toNat = x.toNat % 2 ^ (64 - s) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have e : (2 : Nat) ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by positivity)]

theorem mod_mod_pow (x : Nat) {r n : Nat} (h : r ≤ n) : x % 2 ^ n % 2 ^ r = x % 2 ^ r :=
  Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 h)

theorem mod_pow_div (x : Nat) {r n : Nat} (h : r ≤ n) : x % 2 ^ n / 2 ^ r = x / 2 ^ r % 2 ^ (n - r) := by
  rw [show (2 : Nat) ^ n = 2 ^ r * 2 ^ (n - r) by rw [← pow_add]; congr 1; omega, Nat.mod_mul_right_div_self]

theorem div_div_pow (x a b : Nat) : x / 2 ^ a / 2 ^ b = x / 2 ^ (a + b) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]

theorem lt_64 {x : Nat} (h : x < 2 ^ 64) : x < 18446744073709551616 := h

/-- The slow path's assembled value. -/
theorem slow_val (SB c n u : Nat) (hn : n < 64) (hc : c + n = 64 * u) {r : Nat} (hr : r ≤ 64) :
    ((SB / 2 ^ c % 2 ^ n) ||| (SB / 2 ^ (64 * u) % 2 ^ 64 * 2 ^ n % 2 ^ 64)) % 2 ^ r = SB / 2 ^ c % 2 ^ r := by
  have e64 : (2 : Nat) ^ 64 = 2 ^ (64 - n) * 2 ^ n := by rw [← pow_add]; congr 1; omega
  have hW : SB / 2 ^ (64 * u) % 2 ^ 64 * 2 ^ n % 2 ^ 64 = 2 ^ n * (SB / 2 ^ c / 2 ^ n % 2 ^ (64 - n)) := by
    rw [e64, Nat.mul_mod_mul_right, ← e64, mod_mod_pow _ (by omega : 64 - n ≤ 64), div_div_pow, hc, Nat.mul_comm]
  rw [hW, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by positivity))]
  have : 2 ^ n * (SB / 2 ^ c / 2 ^ n % 2 ^ (64 - n)) + SB / 2 ^ c % 2 ^ n = SB / 2 ^ c % 2 ^ 64 := by
    rw [show (2 : Nat) ^ 64 = 2 ^ n * 2 ^ (64 - n) by rw [← pow_add]; congr 1; omega, Nat.mod_mul]
    ring
  rw [this, mod_mod_pow _ hr]

/-! ### The two paths of the reader -/

set_option maxHeartbeats 1000000 in
theorem fast_vals (a : AS) {r SB c n : Nat} (hr1 : 1 ≤ r) (hrn : r ≤ n) (hn : n < 64)
    (h23 : a.get .x23 = BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ n)) (h24 : a.get .x24 = BitVec.ofNat 64 n)
    (hsx : signExtend12 (BitVec.ofNat 12 (4096 - r)) = BitVec.ofNat 64 (2 ^ 64 - r)) :
    (arun a (bitFast r)).get .x28 = BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ r) ∧
    (arun a (bitFast r)).get .x23 = BitVec.ofNat 64 (SB / 2 ^ (c + r) % 2 ^ (n - r)) ∧
    (arun a (bitFast r)).get .x24 = BitVec.ofNat 64 (n - r) ∧
    (arun a (bitFast r)).m = a.m ∧ (arun a (bitFast r)).get .x22 = a.get .x22 := by
  have s6 : (BitVec.ofNat 6 (64 - r)).toNat = 64 - r := by rw [BitVec.toNat_ofNat]; omega
  have s6' : (BitVec.ofNat 6 r).toNat = r := by rw [BitVec.toNat_ofNat]; omega
  simp (disch := decide) only [bitFast, arun_cons, arun_nil, astep, AS.get_set_self, AS.get_set_ne, AS.m_set, s6, s6',
    h23, h24, hsx]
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
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
    rw [this]
    omega

set_option maxHeartbeats 1000000 in
theorem slow_vals (a : AS) {r SB c n u Bw : Nat} (hr1 : 1 ≤ r) (hr2 : r ≤ 63) (hnr : n < r)
    (hc : c + n = 64 * u) (hu : Bw + u < 2 ^ 33)
    (h22 : a.get .x22 = BitVec.ofNat 64 (8 * (Bw + u)))
    (h23 : a.get .x23 = BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ n)) (h24 : a.get .x24 = BitVec.ofNat 64 n)
    (h31 : a.get .x31 = BitVec.ofNat 64 r) (hW : a.m (Bw + u) = BitVec.ofNat 64 (SB / 2 ^ (64 * u) % 2 ^ 64)) :
    (arun a ((bitSlow r).take 10)).get .x28 = BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ r) ∧
    (arun a ((bitSlow r).take 10)).get .x23 = BitVec.ofNat 64 (SB / 2 ^ (c + r) % 2 ^ (n + 64 - r)) ∧
    (arun a ((bitSlow r).take 10)).get .x24 = BitVec.ofNat 64 (n + 64 - r) ∧
    (arun a ((bitSlow r).take 10)).m = a.m ∧
    (arun a ((bitSlow r).take 10)).get .x22 = BitVec.ofNat 64 (8 * (Bw + (u + 1))) := by
  have s6 : (BitVec.ofNat 6 (64 - r)).toNat = 64 - r := by rw [BitVec.toNat_ofNat]; omega
  have e33 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  have hA : (BitVec.ofNat 64 (8 * (Bw + u)) + signExtend12 0#12).toNat / 8 = Bw + u := by
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat]; omega
  have hn64 : n < 64 := by omega
  simp (disch := decide) only [List.take, bitSlow, arun_cons, arun_nil, astep, AS.get_set_self, AS.get_set_ne,
    AS.m_set, s6, ea, h22, h23, h24, h31, hA, hW]
  refine ⟨?_, ?_, ?_, trivial, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [shlr_toNat _ (by omega), show 64 - (64 - r) = r by omega, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega) :
        2 ^ n ≤ 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity) : SB / 2 ^ (64 * u) % 2 ^ 64 < 2 ^ 64),
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt hn64, slow_val SB c n u hn64 hc (by omega),
      BitVec.toNat_ofNat]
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

/-! ### The reader, forward -/

set_option maxHeartbeats 2000000 in
/-- **The bit reader, functionally.** From reader state `c` the machine reaches the word after the
reader, having stored the next `r` stream bits as word `D + 3`, with reader state `c + r`; only
`s6 s7 s8 t3 t4 t5 t6` change. -/
theorem gbitread (oracle : Oracle) {k r : Nat} (hc : CodeAt k (bitRead r)) (hk : k + 18 ≤ 5830) (hr1 : 1 ≤ r)
    (hr2 : r ≤ 63) (hsx : signExtend12 (BitVec.ofNat 12 (4096 - r)) = BitVec.ofNat 64 (2 ^ 64 - r))
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a)
    (hpc : st.pc.toNat = 4096 + 4 * k) {D : Nat} (hD : a.get .x1 = BitVec.ofNat 64 (8 * D)) (hD2 : D + 4 ≤ 2 ^ 33)
    {SB Bw c : Nat} (bb : BB SB Bw c a) (sm : SM SB Bw a.m) (hcap : Bw + (c + r) / 64 < 2 ^ 33)
    {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * (k + 18) →
      a'.m = writeWord a.m (D + 3) (BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ r)) → BB SB Bw (c + r) a' →
      (∀ g, g ∉ [Reg.x22, .x23, .x24, .x28, .x29, .x30, .x31] → a'.get g = a.get g) → Go oracle (st', rows) R) :
    Go oracle (st, rows) R := by
  obtain ⟨u, n, h22, h24, hn, hcu, h23⟩ := bb
  have c0 : CodeAt k [.ADDI .x31 .x0 (BitVec.ofNat 12 r)] := hc.left.left.left.left
  have c1 : C6.prog.getD (k + 1) .ECALL = .BLTU .x24 .x31 24#13 := (hc.left.left.left.right (xs := [_])).head
  have cF : CodeAt (k + 2) (bitFast r) := hc.left.left.right
  have cJ : C6.prog.getD (k + 6) .ECALL = .JAL .x0 44#21 := hc.left.right.head
  have cS : CodeAt (k + 7) (bitSlow r) := hc.right
  have cS10 : CodeAt (k + 7) ((bitSlow r).take 10) := cS.left (xs := (bitSlow r).take 10) (ys := [.SD .x1 .x28 24#12])
  have cSD : CodeAt (k + 17) [.SD .x1 .x28 24#12] := cS.right (xs := (bitSlow r).take 10) (ys := [.SD .x1 .x28 24#12])
  have e33 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  have fr : ∀ (ops : List Instr), (∀ d ∈ Dsts ops, d ∈ [Reg.x22, .x23, .x24, .x28, .x29, .x30, .x31]) →
      ∀ (b : AS) g, g ∉ [Reg.x22, .x23, .x24, .x28, .x29, .x30, .x31] → (arun b ops).get g = b.get g :=
    fun ops hops b g hg => arun_get_of_not_mem ops b g (bitread_frame g hg ops hops)
  set a1 := arun a [.ADDI .x31 .x0 (BitVec.ofNat 12 r)] with ha1
  have a1m : a1.m = a.m := by rw [ha1]; simp only [arun_cons, arun_nil, astep, AS.m_set]
  have a1g : ∀ g, g ≠ .x31 → a1.get g = a.get g := fun g hg => by
    rw [ha1]; simp only [arun_cons, arun_nil, astep]; exact AS.get_set_ne _ _ hg
  have a131 : a1.get .x31 = BitVec.ofNat 64 r := by
    rw [ha1]; simp only [arun_cons, arun_nil, astep, AS.get_x0]
    rw [AS.get_set_self _ _ (by decide), signExtend12, sx12_small r (by omega)]
    apply BitVec.eq_of_toNat_eq; simp
  have SD_valid : ∀ b : AS, b.get .x1 = BitVec.ofNat 64 (8 * D) → AValid b [.SD .x1 .x28 24#12] := fun b hb => by
    refine ⟨?_, trivial⟩
    simp only [avalid, ea, hb, signExtend12, sx12_small 24 (by decide), BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat]
    constructor <;> omega
  refine go_arun oracle hs hpc rfl c0 (by show k + 1 ≤ 5830; omega) ⟨trivial, trivial⟩ ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * (k + 1) := hpc1
  have hd := dstep_bltu oracle (rows := rows) hs1 hpc1' (by omega) c1
  refine go_br oracle hd (fun hlt => ?_) (fun hge => ?_)
  · -- slow path: `n < r`
    have hnr : n < r := by
      rw [BitVec.ult, a1g .x24 (by decide), h24, a131] at hlt
      simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at hlt
      omega
    have hu : Bw + u < 2 ^ 33 := by
      have : u ≤ (c + r) / 64 := by omega
      omega
    obtain ⟨v28, v23, v24, vm, v22⟩ := slow_vals a1 hr1 hr2 hnr hcu hu (by rw [a1g _ (by decide), h22])
      (by rw [a1g _ (by decide), h23]) (by rw [a1g _ (by decide), h24]) a131 (by rw [a1m]; exact sm u hu)
    have hpc2 : (st1.setPC (st1.pc + signExtend13 24#13)).pc.toNat = 4096 + 4 * (k + 7) := by
      rw [pc_setPC]; exact (pc_fwd hpc1' (d := 6) (by decide) (by omega)).trans (by omega)
    have hv10 : AValid a1 ((bitSlow r).take 10) := by
      simp only [List.take, bitSlow, AValid, avalid, true_and, and_true, ea, a1g .x22 (by decide), h22,
        signExtend12]
      rw [show BitVec.signExtend 64 (0#12) = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat]
      constructor <;> omega
    refine go_arun oracle (sim_setPC hs1 _) hpc2 rfl cS10 (by show k + 7 + 10 ≤ 5830; omega) hv10 ?_
    intro st2 hs2 hpc2'
    have hpc3 : st2.pc.toNat = 4096 + 4 * (k + 17) := hpc2'.trans (by simp [bitSlow])
    set a2 := arun a1 ((bitSlow r).take 10) with ha2
    have a2x1 : a2.get .x1 = BitVec.ofNat 64 (8 * D) := by
      rw [ha2, fr _ (by simp [Dsts, dst, bitSlow]) _ _ (by decide), a1g _ (by decide), hD]
    refine go_arun oracle hs2 hpc3 rfl cSD (by show k + 17 + 1 ≤ 5830; omega) (SD_valid a2 a2x1) ?_
    intro st3 hs3 hpc3'
    have hs3' : Sim st3 (arun a2 [.SD .x1 .x28 24#12]) := hs3
    have e1 : n + 64 - r < 64 := by omega
    have e2 : c + r + (n + 64 - r) = 64 * (u + 1) := by omega
    refine hR st3 (arun a2 [.SD .x1 .x28 24#12]) hs3' (hpc3'.trans (by simp)) ?_ ?_ ?_
    · simp (disch := first | decide | omega) only [arun_cons, arun_nil, astep, AS.m_st8, ea, a2x1, v28, vm, a1m,
        signExtend12, sx12_small 24 (by decide), BitVec.ofNat_add_ofNat, ofNat_toNat_lt, Nat.mul_add_div, Nat.reduceDiv]
    · refine ⟨u + 1, n + 64 - r, ?_, ?_, e1, e2, ?_⟩ <;>
        simp only [arun_cons, arun_nil, astep, AS.get_st8]
      · exact v22
      · exact v24
      · exact v23
    · intro g hg
      rw [show (arun a2 [.SD .x1 .x28 24#12]).get g = a2.get g by simp only [arun_cons, arun_nil, astep, AS.get_st8],
        ha2, fr _ (by simp [Dsts, dst, bitSlow]) _ g hg, a1g g (fun e => hg (by rw [e]; decide))]
  · -- fast path: `r ≤ n`
    have hrn : r ≤ n := by
      rw [BitVec.ult, a1g .x24 (by decide), h24, a131] at hge
      simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat] at hge
      omega
    obtain ⟨v28, v23, v24, vm, v22⟩ := fast_vals a1 hr1 hrn hn (by rw [a1g _ (by decide), h23])
      (by rw [a1g _ (by decide), h24]) hsx
    have hpc2 : (st1.setPC (st1.pc + 4)).pc.toNat = 4096 + 4 * (k + 2) := by
      rw [pc_setPC]; exact pc_next hpc1' (by omega)
    refine go_arun oracle (sim_setPC hs1 _) hpc2 rfl cF (by show k + 2 + 4 ≤ 5830; omega)
      ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
    intro st2 hs2 hpc2'
    have hpc3 : st2.pc.toNat = 4096 + 4 * (k + 6) := hpc2'.trans (by show 4096 + 4 * (k + 2 + 4) = _; omega)
    have hd2 := dstep_jal oracle (rows := rows) hpc3 (by omega) cJ
    refine Go.step hd2 ?_
    have hpc4 : (st2.setPC (st2.pc + signExtend21 44#21)).pc.toNat = 4096 + 4 * (k + 17) := by
      rw [pc_setPC]; exact (pc_fwd hpc3 (d := 11) (by decide) (by omega)).trans (by omega)
    set a2 := arun a1 (bitFast r) with ha2
    have a2x1 : a2.get .x1 = BitVec.ofNat 64 (8 * D) := by
      rw [ha2, fr _ (by simp [Dsts, dst, bitFast]) _ _ (by decide), a1g _ (by decide), hD]
    refine go_arun oracle (sim_setPC hs2 _) hpc4 rfl cSD (by show k + 17 + 1 ≤ 5830; omega) (SD_valid a2 a2x1) ?_
    intro st3 hs3 hpc3'
    have hs3' : Sim st3 (arun a2 [.SD .x1 .x28 24#12]) := hs3
    have e1 : n - r < 64 := by omega
    have e2 : c + r + (n - r) = 64 * u := by omega
    refine hR st3 (arun a2 [.SD .x1 .x28 24#12]) hs3' (hpc3'.trans (by simp)) ?_ ?_ ?_
    · simp (disch := first | decide | omega) only [arun_cons, arun_nil, astep, AS.m_st8, ea, a2x1, v28, vm, a1m,
        signExtend12, sx12_small 24 (by decide), BitVec.ofNat_add_ofNat, ofNat_toNat_lt, Nat.mul_add_div, Nat.reduceDiv]
    · refine ⟨u, n - r, ?_, ?_, e1, e2, ?_⟩ <;>
        simp only [arun_cons, arun_nil, astep, AS.get_st8]
      · rw [v22, a1g _ (by decide), h22]
      · exact v24
      · exact v23
    · intro g hg
      rw [show (arun a2 [.SD .x1 .x28 24#12]).get g = a2.get g by simp only [arun_cons, arun_nil, astep, AS.get_st8],
        ha2, fr _ (by simp [Dsts, dst, bitFast]) _ g hg, a1g g (fun e => hg (by rw [e]; decide))]

end CommitGolfCandidate.C9
