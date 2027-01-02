import CommitGolfCandidate.G93.TCode

/-! # P93 permutation cap: one T block computes `T_j` from its six height-17 children. -/
namespace G93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open GradedParent.P93 (capWindow capChild capConst w64)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem nw4_word (s : MachineState) (a m : Nat) (hm : m < 4) :
    nw s a 4 / 2 ^ (64 * m) % 2 ^ 64 = (s.getMem (bv (a + 8 * m))).toNat := by
  have h0 := (s.getMem (bv a)).isLt
  have h1 := (s.getMem (bv (a + 8))).isLt
  have h2 := (s.getMem (bv (a + 16))).isLt
  have h3 := (s.getMem (bv (a + 24))).isLt
  rw [nw_four]
  interval_cases m <;> norm_num at h0 h1 h2 h3 ⊢ <;> omega

theorem out_top {t : MachineState} {B : Nat} (Y : Block)
    (w : ∀ m, m < 4 → (t.getMem (bv (B + 8 * m))).toNat = Y.toNat / 2 ^ (64 * m) % 2 ^ 64) :
    BitVec.ofNat 256 (nw t B 4) = C18.capTop Y := by
  apply BitVec.eq_of_toNat_eq
  have hY := Y.isLt
  have w0 := w 0 (by decide)
  have w1 := w 1 (by decide)
  have w2 := w 2 (by decide)
  have w3 := w 3 (by decide)
  rw [BitVec.toNat_ofNat, C18.capTop, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, nw_four]
  rw [show B + 8 * 0 = B by ring] at w0
  rw [show B + 8 * 1 = B + 8 by ring] at w1
  rw [show B + 8 * 2 = B + 16 by ring] at w2
  rw [show B + 8 * 3 = B + 24 by ring] at w3
  rw [w0, w1, w2, w3]
  norm_num
  omega

theorem nw_shift {s t : MachineState} {a b n : Nat}
    (h : ∀ i < n, t.getMem (bv (a + 8 * i)) = s.getMem (bv (b + 8 * i))) : nw t a n = nw s b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [nw_succ, nw_succ]
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    rw [h0]
    congr 2
    apply ih
    intro i hi
    have := h (i + 1) (by omega)
    rw [show a + 8 + 8 * i = a + 8 * (i + 1) by ring, show b + 8 + 8 * i = b + 8 * (i + 1) by ring]
    exact this

/-- The six children of `T_j` (zero beyond the heap for `j = 21`). -/
def tcs (s : MachineState) (j : Nat) : List (BitVec 256) :=
  (List.range 6).map (fun k => value s (128 + 6 * j + k))

theorem tcs_child (s : MachineState) (j k : Nat) (hk : k < 6) :
    (capChild (tcs s j) k).toNat = nw s (addr (128 + 6 * j + k)) 4 := by
  unfold capChild tcs
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  simp only [Option.map_some, Option.getD_some]
  unfold value
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nw_lt s _ 4)]

theorem tWin_mem_low (k : Nat) (hk : k < 21) : (8 * k, 8 * k) ∈ tWin :=
  List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

theorem tWin_off : ∀ ab ∈ tWin, ab.1 < 2048 ∧ ab.2 < 2048 ∧ ab.1 % 8 = 0 ∧ ab.2 % 8 = 0 := by decide
theorem tWin_nodup : (tWin.map Prod.snd).Nodup := by decide
theorem tWin_dst : ∀ ab ∈ tWin, ab.2 ≤ 192 := by decide
theorem tOut_off (j : Nat) (hj : j ≤ 21) : ∀ ab ∈ tOut j, ab.1 < 2048 ∧ ab.2 < 2048 ∧ ab.1 % 8 = 0 ∧ ab.2 % 8 = 0 := by
  intro ab h; simp only [tOut, List.mem_map, List.mem_range] at h; obtain ⟨m, hm, rfl⟩ := h; simp; omega
theorem tOut_nodup (j : Nat) : ((tOut j).map Prod.snd).Nodup := by
  unfold tOut; rw [List.map_map]
  apply List.Nodup.map_on _ List.nodup_range
  intro a _ b _ e; simp only [Function.comp] at e; omega

/-- The body of a T block (window, constant, permutation, output copy). -/
theorem tbody_run (o : Oracle) {s : MachineState} {j : Nat} (hj : j ≤ 20)
    (pc : At (5316 + 65 * j + 2) s)
    (r14 : s.getReg .x14 = bv (addr (128 + 6 * j))) (r9 : s.getReg .x9 = bv 16384)
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 200) (r13 : s.getReg .x13 = 1) :
    ∃ t L, Reach o s t L ∧ At (5316 + 65 * j + 64) t ∧
      (∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) ∧
      (∀ c, c % 8 = 0 → c + 8 ≤ W64 → 456 ≤ c → (c + 8 ≤ addr (32 + j) ∨ addr (32 + j) + 32 ≤ c) →
        t.getMem (bv c) = s.getMem (bv c)) ∧
      ∃ y, PublicRow.permutation (capWindow 1 (tcs s j)) y ∈ L ∧ value t (32 + j) = C18.capTop y := by
  have code := t_body j hj
  unfold tBody at code
  obtain ⟨cABC, cD⟩ := (covers_append _ _ _).mp code
  obtain ⟨cAB, cC⟩ := (covers_append _ _ _).mp cABC
  obtain ⟨cA, cB⟩ := (covers_append _ _ _).mp cAB
  have e1 : (pairCode .x14 .x0 tWin).length = 48 := by rw [pairCode_length, tWin_length]
  have e2 : (pairCode .x14 .x0 tWin ++ tConst).length = 53 := by rw [List.length_append, e1]; rfl
  have e3 : (pairCode .x14 .x0 tWin ++ tConst ++ [Instr.ECALL]).length = 54 := by
    rw [List.length_append, e2]; rfl
  rw [e1] at cB
  rw [e2] at cC
  rw [e3] at cD
  set A := addr (128 + 6 * j) with hA
  have Alo : 20480 ≤ A := by rw [hA]; unfold addr; omega
  have Ahi : A ≤ 25000 := by rw [hA]; unfold addr; omega
  -- A: window copy
  obtain ⟨u, ru, au, gu, wu, mu⟩ := pairs_run (o := o) (ra := .x14) (rb := .x0) (A := A) (B := 0)
    (by decide) (by decide) (by rw [hA]; unfold addr; omega) (by decide) (by omega) (by decide)
    tWin pc cA r14 rfl tWin_off tWin_nodup
    (fun ab _ cd hcd => by have := tWin_dst cd hcd; omega)
  rw [tWin_length] at au
  -- B: the level constant and the call registers
  have u0 : u.getReg .x0 = bv 0 := rfl
  have okB : linearOK u tConst := by sym [tConst, u0]
  obtain ⟨rB, aB⟩ := straight (o := o) au cB okB
  set w := seq u tConst with hw
  have wreg : ∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → w.getReg q = u.getReg q := by
    intro q h1 h10 h12
    have a1 := Ne.symm h1; have a10 := Ne.symm h10; have a12 := Ne.symm h12
    rw [hw]; sym [tConst, u0, h1, h10, h12, a1, a10, a12]
  have w10 : w.getReg .x10 = bv 0 := by rw [hw]; sym [tConst, u0]
  have w12 : w.getReg .x12 = bv 256 := by rw [hw]; sym [tConst, u0]
  have w168 : w.getMem (bv 168) = bv (2 ^ 48) := by rw [hw]; sym [tConst, u0]; decide
  have wmem : ∀ c, c < W64 → c ≠ 168 → w.getMem (bv c) = u.getMem (bv c) := by
    intro c hc ne; rw [hw]; sym [tConst, u0, ne]
  rw [show (tConst).length = 5 from rfl] at aB
  -- C: the permutation call
  have q5 : w.getReg .x5 = 0 := by rw [wreg _ (by decide) (by decide) (by decide), gu _ (by decide)]; exact r5
  have q13 : w.getReg .x13 = 1 := by rw [wreg _ (by decide) (by decide) (by decide), gu _ (by decide)]; exact r13
  have q11 : w.getReg .x11 = 200 := by rw [wreg _ (by decide) (by decide) (by decide), gu _ (by decide)]; exact r11
  obtain ⟨v, rv, av, gv, ov, mv⟩ := permute_run (o := o) (a := 0) (d := 256) aB cC q5 q13 q11 w10 w12
    (by decide) (by decide) (by decide) (by decide)
  -- D: output copy into slot 32 + j
  have v9 : v.getReg .x9 = bv 16384 := by
    rw [gv, wreg _ (by decide) (by decide) (by decide), gu _ (by decide)]; exact r9
  obtain ⟨t, rt, at', gt, wt, mt⟩ := pairs_run (o := o) (ra := .x0) (rb := .x9) (A := 0) (B := 16384)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (tOut j) av cD rfl v9 (tOut_off j (by omega)) (tOut_nodup j)
    (fun ab hab cd hcd => by
      simp only [tOut, List.mem_map, List.mem_range] at hab hcd
      obtain ⟨m, _, rfl⟩ := hab; obtain ⟨m', _, rfl⟩ := hcd; simp; omega)
  have tlen : (tOut j).length = 4 := by simp [tOut]
  rw [tlen] at at'
  refine ⟨t, _, ru.trans (rB.trans (rv.trans rt)), by
    rw [show 5316 + 65 * j + 64 = 5316 + 65 * j + 2 + 54 + 2 * 4 by ring]; exact at', ?_, ?_, ?_⟩
  · intro q h1 h10 h12
    rw [gt q h1, gv, wreg q h1 h10 h12, gu q h1]
  · intro c al hc lo far
    have nt : ∀ ab ∈ tOut j, c ≠ 16384 + ab.2 := by
      intro ab hab; simp only [tOut, List.mem_map, List.mem_range] at hab
      obtain ⟨m, hm, rfl⟩ := hab; unfold addr at far; simp; omega
    rw [mt c (by omega) nt, mv c al hc (Or.inr (by omega)), wmem c (by omega) (by omega),
      mu c (by omega) (fun ab hab => by have := tWin_dst ab hab; omega)]
  · have low : ∀ k, k < 21 → w.getMem (bv (8 * k)) = s.getMem (bv (A + 8 * k)) := by
      intro k hk
      rw [wmem _ (by omega) (by omega)]
      have := wu (8 * k, 8 * k) (tWin_mem_low k hk)
      simpa using this
    have child : ∀ k, k < 5 → nw w (32 * k) 4 = (capChild (tcs s j) k).toNat := by
      intro k hk
      rw [tcs_child s j k (by omega), show addr (128 + 6 * j + k) = A + 32 * k by rw [hA]; unfold addr; ring]
      apply nw_shift
      intro i hi
      have e1 := low (4 * k + i) (by omega)
      rw [show 8 * (4 * k + i) = 32 * k + 8 * i by ring] at e1
      rwa [← Nat.add_assoc] at e1
    have c5 : ∀ m, m < 4 → (w64 (capChild (tcs s j) 5) m).toNat = (s.getMem (bv (A + 160 + 8 * m))).toNat := by
      intro m hm
      rw [w64_toNat, tcs_child s j 5 (by decide), show addr (128 + 6 * j + 5) = A + 160 by rw [hA]; unfold addr; ring,
        nw4_word s _ m hm]
    have w20 : (w.getMem (bv 160)).toNat = (w64 (capChild (tcs s j) 5) 0).toNat := by
      rw [c5 0 (by decide), show 160 = 8 * 20 from rfl, low 20 (by decide)]
    have w21 : (w.getMem (bv 168)).toNat = (capConst 1).toNat := by rw [w168]; rfl
    have w22 : (w.getMem (bv 176)).toNat = (w64 (capChild (tcs s j) 5) 1).toNat := by
      rw [c5 1 (by decide), wmem _ (by decide) (by decide)]
      have := wu (168, 176) (by decide)
      simp only [Nat.zero_add] at this; rw [this]
    have w23 : (w.getMem (bv 184)).toNat = (w64 (capChild (tcs s j) 5) 3).toNat := by
      rw [c5 3 (by decide), wmem _ (by decide) (by decide)]
      have := wu (184, 184) (by decide)
      simp only [Nat.zero_add] at this; rw [this]
    have w24 : (w.getMem (bv 192)).toNat = (w64 (capChild (tcs s j) 5) 2).toNat := by
      rw [c5 2 (by decide), wmem _ (by decide) (by decide)]
      have := wu (176, 192) (by decide)
      simp only [Nat.zero_add] at this; rw [this]
    have hpin : pin w 0 = capWindow 1 (tcs s j) :=
      window_pin (child 0 (by decide)) (child 1 (by decide)) (child 2 (by decide)) (child 3 (by decide))
        (child 4 (by decide)) w20 w21 w22 w23 w24
    refine ⟨o.permutation (pin w 0), by rw [← hpin]; simp, ?_⟩
    unfold value
    apply out_top
    intro m hm
    have hm' : (256 + 8 * m, 1024 + 32 * j + 8 * m) ∈ tOut j := by
      simp only [tOut, List.mem_map, List.mem_range]; exact ⟨m, hm, rfl⟩
    have e := wt _ hm'
    rw [show addr (32 + j) + 8 * m = 16384 + (1024 + 32 * j + 8 * m) by unfold addr; ring, e]
    simp only [Nat.zero_add]
    exact ov m (by omega)

/-- The skip increment `addi x14,x14,192`. -/
theorem tail14_run (o : Oracle) {s : MachineState} {q A : Nat} (pc : At q s)
    (code : covers q [.ADDI .x14 .x14 192] = true) (r14 : s.getReg .x14 = bv A) (hA : A + 192 < W64) :
    ∃ t, Reach o s t [] ∧ At (q + 1) t ∧ t.getReg .x14 = bv (A + 192) ∧
      (∀ r, r ≠ .x14 → t.getReg r = s.getReg r) ∧ (∀ c, t.getMem c = s.getMem c) := by
  let l := [Instr.ADDI .x14 .x14 192]
  obtain ⟨r, a⟩ := straight (o := o) pc code (by sym [l])
  refine ⟨seq s l, r, a, ?_, ?_, fun c => rfl⟩
  · sym [l, r14]
  · intro q h; have h' := Ne.symm h; sym [l, h, h']

/-- One T block (`j ≤ 20`): if `T_j` is marked, its slot receives the cap node of its window. -/
theorem tblock_run (o : Oracle) {s : MachineState} {j : Nat} (hj : j ≤ 20)
    (pc : At (5316 + 65 * j) s)
    (r14 : s.getReg .x14 = bv (addr (128 + 6 * j))) (r9 : s.getReg .x9 = bv 16384)
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 200) (r13 : s.getReg .x13 = 1) :
    ∃ t L, Reach o s t L ∧ At (5316 + 65 * (j + 1)) t ∧ t.getReg .x14 = bv (addr (128 + 6 * (j + 1))) ∧
      (∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 → t.getReg r = s.getReg r) ∧
      (∀ c, c % 8 = 0 → c + 8 ≤ W64 → 456 ≤ c → (c + 8 ≤ addr (32 + j) ∨ addr (32 + j) + 32 ≤ c) →
        t.getMem (bv c) = s.getMem (bv c)) ∧
      (flag s (32 + j) ≠ 0 → ∃ y, PublicRow.permutation (capWindow 1 (tcs s j)) y ∈ L ∧
        value t (32 + j) = C18.capTop y) := by
  have hd : covers (5316 + 65 * j) ([Instr.LBU .x1 .x0 (BitVec.ofNat 12 (1056 + j))] ++
      [Instr.BEQ .x1 .x0 (BitVec.ofNat 13 (4 * 63))]) = true := t_head j hj
  obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp hd
  have op2 : instr (5316 + 65 * j + 1) = some (.BEQ .x1 .x0 (BitVec.ofNat 13 (4 * 63))) := (covers_at c2).1
  have tl : covers (5316 + 65 * j + 64) [.ADDI .x14 .x14 192] = true := by
    have := t_tail j (by omega); rwa [if_neg (by omega), Nat.sub_zero] at this
  let l := [Instr.LBU .x1 .x0 (BitVec.ofNat 12 (1056 + j))]
  have e1 := se12 (1056 + j) (by omega)
  have s0 : s.getReg .x0 = bv 0 := rfl
  obtain ⟨r1, a1⟩ := straight (o := o) pc c1 (by sym [l, e1, s0])
  obtain ⟨u, hu⟩ : ∃ u, u = seq s l := ⟨_, rfl⟩
  rw [← hu] at r1 a1
  have ux1 : u.getReg .x1 = (flag s (32 + j)).zeroExtend 64 := by
    rw [hu]; unfold flag C19B.mb; rw [show 1024 + (32 + j) = 1056 + j by omega]; sym [l, e1, s0]; rw [Nat.zero_add]
  have ug : ∀ q, q ≠ .x1 → u.getReg q = s.getReg q := by
    intro q h; have h' := Ne.symm h; rw [hu]; sym [l, h, h']
  have um : ∀ c, u.getMem c = s.getMem c := fun c => by rw [hu]; rfl
  obtain ⟨v, rv, av, gv, mv, _⟩ := beq_to (o := o) 63 (show At (5316 + 65 * j + 1) u from a1) op2
    (by decide) (by decide) (by omega)
  have hA : addr (128 + 6 * (j + 1)) = addr (128 + 6 * j) + 192 := by unfold addr; ring
  by_cases z : flag s (32 + j) = 0
  · rw [ite_eq_left (show u.getReg .x1 = u.getReg .x0 by rw [ux1, z]; rfl)] at av
    obtain ⟨t, rt, at', t14, gt, mt⟩ := tail14_run (o := o) (A := addr (128 + 6 * j))
      (show At (5316 + 65 * j + 64) v by rw [show 5316 + 65 * j + 64 = 5316 + 65 * j + 1 + 63 by ring]; exact av) tl
      (by rw [gv, ug _ (by decide)]; exact r14) (by unfold addr; omega)
    refine ⟨t, [], r1.trans (rv.trans rt), by rw [show 5316 + 65 * (j + 1) = 5316 + 65 * j + 64 + 1 by ring]; exact at',
      by rw [hA]; exact t14, ?_, ?_, fun nz => absurd z nz⟩
    · intro q h1 _ _ h14; rw [gt q h14, gv, ug q h1]
    · intro c _ _ _ _; rw [mt, mv, um]
  · rw [ite_eq_right (show u.getReg .x1 ≠ u.getReg .x0 by rw [ux1]; exact zext_ne z)] at av
    obtain ⟨w, L, rw', aw, gw, mw, hw⟩ := tbody_run o hj (show At (5316 + 65 * j + 2) v from av)
      (by rw [gv, ug _ (by decide)]; exact r14) (by rw [gv, ug _ (by decide)]; exact r9)
      (by rw [gv, ug _ (by decide)]; exact r5) (by rw [gv, ug _ (by decide)]; exact r11)
      (by rw [gv, ug _ (by decide)]; exact r13)
    obtain ⟨t, rt, at', t14, gt, mt⟩ := tail14_run (o := o) (A := addr (128 + 6 * j)) aw tl
      (by rw [gw _ (by decide) (by decide) (by decide), gv, ug _ (by decide)]; exact r14) (by unfold addr; omega)
    have tcs_eq : tcs v j = tcs s j := by
      unfold tcs value; congr 1; funext k; rw [nw_of_mem (show v.mem = s.mem from funext fun c => (mv c).trans (um c))]
    refine ⟨t, [] ++ L ++ [], by simpa using r1.trans (rv.trans (rw'.trans rt)),
      by rw [show 5316 + 65 * (j + 1) = 5316 + 65 * j + 64 + 1 by ring]; exact at',
      by rw [hA]; exact t14, ?_, ?_, ?_⟩
    · intro q h1 h10 h12 h14; rw [gt q h14, gw q h1 h10 h12, gv, ug q h1]
    · intro c al hc lo far; rw [mt, mw c al hc lo far, mv, um]
    · intro _
      obtain ⟨y, hy, hv⟩ := hw
      refine ⟨y, by rw [← tcs_eq]; simpa using hy, ?_⟩
      unfold value at hv ⊢
      rw [nw_of_mem (show t.mem = w.mem from funext fun c => mt c)]
      exact hv

end G93
