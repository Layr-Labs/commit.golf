import CommitGolfCandidate.C9GLevel

/-! # C9 Phase C: the hardened levels, forward and exact

Forward versions of C7's `lvl_hard` and `lvl_16`. The machine reaches the end of the level; the
parent half of `KB` holds the masked final chain state, and (below level 16) the other half holds
exactly the next sibling read from the record and the bit stream. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7 CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false
set_option linter.unusedSimpArgs false

theorem cav_rep (oracle : Oracle) : ∀ (n : Nat) (c : AS × List PublicRow),
    CValid oracle c (List.replicate n .ECALL) → CAV oracle c (List.replicate n .ECALL)
  | 0, _, _ => trivial
  | n + 1, c, h => by
    simp only [List.replicate_succ, CValid] at h
    simp only [List.replicate_succ, CAV]
    exact ⟨fun e => absurd e (by decide), h.1, cav_rep oracle n _ h.2⟩

theorem sib3_congr {m m' : Memory} {B : Nat} (t : Word) (h : ∀ i, i < 3 → m' (B + i) = m (B + i)) :
    sib3 m' B t = sib3 m B t := by
  unfold sib3
  congr 1
  funext i
  split
  · rfl
  · exact h i.val (by omega)

theorem pro_aval (a : AS) (h : Nat) : AValid a (pro h) := by
  simp only [pro, AValid, avalid, and_true]

theorem tag_cav (oracle : Oracle) (a : AS) (rows : List PublicRow) {lvl : Nat} (hl : lvl + 257 < 2048) (lr : LR a) :
    CAV oracle (a, rows) (tagPart lvl) := by
  obtain ⟨x4, x5, x11, x13, x20, x26⟩ := lr
  simp only [tagPart]
  c7run [x5, x11, x13, x20, x26, setWidth16_ofNat, window_ww_out, CAV, avalid, Straight]
  all_goals omega

theorem fin_cav (oracle : Oracle) (b : AS) (rows : List PublicRow) {mask W : Nat} (hmask : mask < 2048)
    (hW : W + 4 ≤ 2 ^ 30) (cr : CR b) (x7 : b.get .x7 = BitVec.ofNat 64 (8 * W)) :
    CAV oracle (b, rows) (fin mask) := by
  obtain ⟨x5, x10, x11, x12, x13⟩ := cr
  have hW' : W + 4 ≤ 8589934592 := by omega
  have hW8 : 8 * W + 28 < 18446744073709551616 := by omega
  simp only [fin]
  c7run [x5, x7, x10, x11, x13, hW', Nat.mul_mod_right, Nat.mul_add_mod, Nat.add_sub_cancel_left, true_or,
    Nat.sub_self, Nat.mul_zero, CAV, avalid, Straight]
  all_goals omega

set_option maxHeartbeats 4000000 in
/-- **A sibling read, forward**: three record words and the next `r` stream bits into the four
words at `D`. -/
theorem gsib_read (oracle : Oracle) {k o r : Nat} (hc1 : CodeAt k (copy3 (8 * o))) (hc2 : CodeAt (k + 6) (bitRead r))
    (hk : k + 24 ≤ 5830) (hr1 : 1 ≤ r) (hr2 : r ≤ 63) (ho : 8 * o + 16 < 2048)
    (hsx : signExtend12 (BitVec.ofNat 12 (4096 - r)) = BitVec.ofNat 64 (2 ^ 64 - r))
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k)
    {D : Nat} (hD : a.get .x1 = BitVec.ofNat 64 (8 * D)) (hD2 : D + 4 ≤ 400)
    {Xw : Nat} (h21 : a.get .x21 = BitVec.ofNat 64 (8 * Xw)) (hXw : 400 ≤ Xw) (hXw2 : Xw + 300 ≤ 2 ^ 33)
    {SB Bw cb : Nat} (bb : BB SB Bw cb a) (sm : SM SB Bw a.m) (hBw : 400 ≤ Bw) (hcap : Bw + (cb + r) / 64 < 2 ^ 33)
    {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * (k + 24) →
      (∀ g, g ∉ lvRegs → a'.get g = a.get g) → (∀ X, X < D ∨ D + 4 ≤ X → a'.m X = a.m X) →
      W4 a'.m D = sib3 a.m (Xw + o) (BitVec.ofNat 64 (SB / 2 ^ cb % 2 ^ r)) → BB SB Bw (cb + r) a' →
      Go oracle (st', rows) R) :
    Go oracle (st, rows) R := by
  have hops : ∀ x ∈ Dsts (copy3 (8 * o)), x ∈ lvRegs := by simp [Dsts, dst, copy3, lvRegs]
  have e36 : (2 : Nat) ^ 36 = 68719476736 := by norm_num
  have e33 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  have ho1 : 8 * o + 8 < 2048 := by omega
  have ho0 : 8 * o < 2048 := by omega
  have hD8 : 8 * D + 24 < 18446744073709551616 := by omega
  have hX8 : 8 * Xw + 8 * o + 24 < 18446744073709551616 := by omega
  have hv : AValid a (copy3 (8 * o)) := by
    simp only [copy3, AValid, avalid, ea, arun_cons, arun_nil]
    c7run [hD, h21, sx12_of ho, sx12_of ho1, sx12_of ho0]
    all_goals omega
  have hm1 : ∀ X, X < D ∨ D + 3 ≤ X → (arun a (copy3 (8 * o))).m X = a.m X := by
    intro X hX
    simp only [copy3]
    c7run [hD, h21, sx12_of ho, sx12_of ho1, sx12_of ho0, arun_cons, arun_nil]
  refine go_arun oracle hs hpc rfl hc1 (by show k + 6 ≤ 5830; omega) hv ?_
  intro st1 hs1 hpc1
  have hx1 : (arun a (copy3 (8 * o))).get .x1 = BitVec.ofNat 64 (8 * D) := by
    rw [arun_get_of_not_mem _ _ _ (fun h => by simp [Dsts, dst, copy3] at h)]
    exact hD
  have b22 : ∀ g, g ∈ [Reg.x22, .x23, .x24] → (arun a (copy3 (8 * o))).get g = a.get g := by
    intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact arun_get_of_not_mem _ _ _ (by simp [Dsts, dst, copy3])
  refine gbitread oracle hc2 (by omega) hr1 hr2 hsx hs1 hpc1 hx1 (by omega) (BB.congr bb b22)
    (fun u hu => (hm1 (Bw + u) (by omega)).trans (sm u hu)) hcap ?_
  intro st2 a2 hs2 hpc2 hm bb2 hg
  refine hR st2 a2 hs2 (hpc2.trans (by omega)) ?_ ?_ ?_ bb2
  · intro g hg'
    rw [hg g (fun h => hg' (br_sub g h)), arun_get_of_not_mem _ _ _ (fun h => hg' (hops g h))]
  · intro X hX
    rw [hm, ww_ne _ _ (by omega)]
    exact hm1 X (by omega)
  · unfold W4 sib3
    congr 1
    funext i
    rw [hm]
    fin_cases i
    · show writeWord _ (D + 3) _ (D + 0) = a.m (Xw + o + 0)
      rw [ww_ne _ _ (by omega)]
      simp only [copy3]
      c7run [hD, h21, sx12_of ho, sx12_of ho1, sx12_of ho0, arun_cons, arun_nil]
      all_goals first | rfl | (congr 1; omega)
    · show writeWord _ (D + 3) _ (D + 1) = a.m (Xw + o + 1)
      rw [ww_ne _ _ (by omega)]
      simp only [copy3]
      c7run [hD, h21, sx12_of ho, sx12_of ho1, sx12_of ho0, arun_cons, arun_nil]
      all_goals first | rfl | (congr 1; omega)
    · show writeWord _ (D + 3) _ (D + 2) = a.m (Xw + o + 2)
      rw [ww_ne _ _ (by omega)]
      simp only [copy3]
      c7run [hD, h21, sx12_of ho, sx12_of ho1, sx12_of ho0, arun_cons, arun_nil]
      all_goals first | rfl | (congr 1; omega)
    · show writeWord _ (D + 3) _ (D + 3) = _
      exact ww_same _ _ _


set_option maxHeartbeats 4000000 in
/-- **A hardened level, forward** (parent height `h + 9`). -/
theorem glvl_hard (oracle : Oracle) (hh : H) {w o r : Nat}
    (hc : CodeAt w (lvHard (hh.val + 9) (k hh - 2) (2 ^ (b hh - 224) - 1) (8 * o) ++ bitRead r))
    (hw : w + k hh + 41 ≤ 5830) (hr1 : 1 ≤ r) (hr2 : r ≤ 63) (ho : 8 * o + 16 < 2048)
    (hsx : signExtend12 (BitVec.ofNat 12 (4096 - r)) = BitVec.ofNat 64 (2 ^ 64 - r))
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (lr : LR a) {P : Nat} (hP : P < 2 ^ 24) (h27 : a.get .x27 = BitVec.ofNat 64 P)
    {Xw : Nat} (h21 : a.get .x21 = BitVec.ofNat 64 (8 * Xw)) (hXw : 400 ≤ Xw) (hXw2 : Xw + 300 ≤ 2 ^ 33)
    {SB Bw cb : Nat} (bb : BB SB Bw cb a) (sm : SM SB Bw a.m) (hBw : 400 ≤ Bw)
    (hcap : Bw + (cb + r) / 64 < 2 ^ 33)
    {qin N : Nat} {c s : BitVec 256} (hkb : KB a.m qin c s) (hN : N % 2 = qin) (hcl : c.toNat < 2 ^ 238)
    (hsl : s.toNat < 2 ^ 238) (hpad : Pad a.m) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' →
      st'.pc.toNat = 4096 + 4 * (w + k hh + 41) →
      (∀ g, g ∉ lvRegs → a'.get g = a.get g) → (∀ X, X < 320 ∨ 336 ≤ X → a'.m X = a.m X) → Pad a'.m →
      KB a'.m (P / 2 ^ (hh.val + 9) % 2)
        (hardStore hh (oracle.compression (keyAt oracle.compression hh (hardKey hh N (c238 c) (c238 s)) (k hh - 1))))
        (sib3 a.m (Xw + o) (BitVec.ofNat 64 (SB / 2 ^ cb % 2 ^ r))) → BB SB Bw (cb + r) a' →
      Go oracle (st', rows') R) :
    Go oracle (st, rows) R := by
  have hk3 := k_ge_three hh
  have hk12 : k hh ≤ 12 := by fin_cases hh <;> decide
  have hl : hh.val + 9 < 24 := by have := hh.isLt; omega
  obtain ⟨q, hq, hq1⟩ : ∃ q, P / 2 ^ (hh.val + 9) % 2 = q ∧ q ≤ 1 := ⟨_, rfl, by omega⟩
  have hc0 : CodeAt w (lvHard (hh.val + 9) (k hh - 2) (2 ^ (b hh - 224) - 1) (8 * o)) := hc.left
  have c1 : CodeAt w (pro (hh.val + 9)) := hc0.left.left.left.left
  have c2 : CodeAt (w + 6) (tagPart (hh.val + 9)) := codeAt_eq hc0.left.left.left.right rfl
  have c3 : CodeAt (w + 14) (List.replicate (k hh - 2) .ECALL) :=
    codeAt_eq hc0.left.left.right (by simp [pro, tagPart])
  have c4 : CodeAt (w + 14 + (k hh - 2)) (fin (2 ^ (b hh - 224) - 1)) :=
    codeAt_eq hc0.left.right (by simp [pro, tagPart]; omega)
  have c5 : CodeAt (w + 14 + (k hh - 2) + 5) (copy3 (8 * o)) :=
    codeAt_eq hc0.right (by simp [pro, tagPart, fin]; omega)
  have c6 : CodeAt (w + 14 + (k hh - 2) + 5 + 6) (bitRead r) :=
    codeAt_eq hc.right (by rw [lvHard_length]; omega)
  -- the prologue
  obtain ⟨p7, p1, pm, pg⟩ := pro_run (by omega) hP lr h27 hq
  refine go_arun oracle hs hpc rfl c1 (by show w + 6 ≤ 5830; omega) (pro_aval a _) ?_
  intro st1 hs1 hpc1
  have lr1 : LR (arun a (pro (hh.val + 9))) := LR.of_frame lr pg
  -- tags and the first call
  obtain ⟨tv, trows, tcr, tg, tm, t335, tw⟩ := tag_run oracle (arun a (pro (hh.val + 9))) rows (lvl := hh.val + 9)
    (by omega) lr1
  rw [pm] at trows tm t335 tw
  have eK : packWords8 (window (writeWord a.m 327 (replaceHalfword (a.m 327) 3 (BitVec.ofNat 16 (hh.val + 9 + 1)))) 320) =
      hardKey hh N (c238 c) (c238 s) := pack_hardKey hh hkb hN hcl hsl
  rw [eK] at trows tw
  refine go_run oracle hs1 hpc1 rfl c2 (by show w + 6 + 8 ≤ 5830; omega) (tag_cav oracle _ rows (by omega) lr1) ?_
  intro st2 hs2 hpc2
  -- the in-place chain
  set a2 := (crun oracle (arun a (pro (hh.val + 9)), rows) (tagPart (hh.val + 9))).1 with ha2
  set rows2 := (crun oracle (arun a (pro (hh.val + 9)), rows) (tagPart (hh.val + 9))).2 with hrows2
  have cp2 : ChainPad a2.m hh := by
    obtain ⟨z2, z3, z4, z5⟩ := hpad
    refine ⟨(tm 332 (by omega)).trans z2, (tm 333 (by omega)).trans z3, (tm 334 (by omega)).trans z4, ?_⟩
    rw [t335, rhw3_toNat, z5, Nat.zero_add]
    rfl
  obtain ⟨cv, cr_, cp, cw, cf, co, cn⟩ := chain_rep oracle hh (hardKey hh N (c238 c) (c238 s)) (k hh - 2) 0 a2 rows2
    tcr cp2 tw
  refine go_run oracle hs2 (hpc2.trans (by rfl)) (rep_op _) c3 (by simp; omega) (cav_rep oracle _ _ cv) ?_
  intro st3 hs3 hpc3
  set a3 := (crun oracle (a2, rows2) (List.replicate (k hh - 2) .ECALL)).1 with ha3
  set rows3 := (crun oracle (a2, rows2) (List.replicate (k hh - 2) .ECALL)).2 with hrows3
  -- the last call and the mask
  have g7 : a3.get .x7 = BitVec.ofNat 64 (8 * (320 + 4 * q)) := by
    rw [AS.get_of_r cr_, ha2, crun_get_of_not_mem oracle _ _ _ (by simp [Dsts, dst, tagPart])]
    exact p7
  have g1 : a3.get .x1 = BitVec.ofNat 64 (8 * (324 - 4 * q)) := by
    rw [AS.get_of_r cr_, ha2, crun_get_of_not_mem oracle _ _ _ (by simp [Dsts, dst, tagPart])]
    exact p1
  obtain ⟨fv, frows, fg, fm, fw⟩ := fin_run oracle a3 rows3 (mask := 2 ^ (b hh - 224) - 1) (W := 320 + 4 * q)
    (mask_lt hh) (by omega) (CR.of_r cr_ tcr) g7
  refine go_run oracle hs3 (hpc3.trans (by simp)) rfl c4 (by simp [fin]; omega)
    (fin_cav oracle a3 rows3 (mask_lt hh) (by omega) (CR.of_r cr_ tcr) g7) ?_
  intro st4 hs4 hpc4
  set a4 := (crun oracle (a3, rows3) (fin (2 ^ (b hh - 224) - 1))).1 with ha4
  -- the next sibling
  have g1' : a4.get .x1 = BitVec.ofNat 64 (8 * (324 - 4 * q)) := by
    rw [fg _ (by simp [Dsts, dst, fin])]
    exact g1
  have mfr : ∀ X, 336 ≤ X → a4.m X = a.m X := fun X hX => by
    rw [fm X (by omega), cf X (by omega), tm X (by omega)]
  have rfr : ∀ g, g ∈ [Reg.x21, .x22, .x23, .x24] → a4.get g = a.get g := by
    intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rw [fg g (by rcases hg with rfl | rfl | rfl | rfl <;> simp [Dsts, dst, fin]), AS.get_of_r cr_, ha2,
      crun_get_of_not_mem oracle _ _ _ (by rcases hg with rfl | rfl | rfl | rfl <;> simp [Dsts, dst, tagPart])]
    exact arun_get_of_not_mem _ _ _ (by rcases hg with rfl | rfl | rfl | rfl <;> simp [Dsts, dst, pro])
  refine gsib_read oracle c5 c6 (by omega) hr1 hr2 ho hsx hs4 (hpc4.trans (by simp [fin])) g1' (by omega)
    (by rw [rfr _ (by simp)]; exact h21) hXw hXw2
    (BB.congr bb (fun g hg => rfr g (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg ⊢; tauto)))
    (fun u hu => (mfr _ (by omega)).trans (sm u hu)) hBw hcap ?_
  intro st5 a5 hs5 hpc5 sg sm5 sw bb5
  have key_last : packWords8 (window a3.m 328) = keyAt oracle.compression hh (hardKey hh N (c238 c) (c238 s)) (k hh - 1) := by
    rw [pack_cont cp cw, show k hh - 1 = 0 + (k hh - 2) + 1 by omega]
    rfl
  refine hR st5 a5 _ hs5 (hpc5.trans (by omega)) ?_ ?_ ?_ ?_ bb5
  · -- registers
    intro g hg
    rw [sg g hg, fg g (fun h => hg (by simp [Dsts, dst, fin] at h; rcases h with rfl | rfl <;> decide)), AS.get_of_r cr_,
      tg g hg, pg g hg]
  · -- memory frame
    intro X hX
    rw [sm5 X (by omega), fm X (by omega), cf X (by omega), tm X (by omega)]
  · -- the pad
    obtain ⟨z2, z3, z4, z5⟩ := hpad
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sm5 332 (by omega), fm 332 (by omega), cf 332 (by omega), tm 332 (by omega)]; exact z2
    · rw [sm5 333 (by omega), fm 333 (by omega), cf 333 (by omega), tm 333 (by omega)]; exact z3
    · rw [sm5 334 (by omega), fm 334 (by omega), cf 334 (by omega), tm 334 (by omega)]; exact z4
    · rw [sm5 335 (by omega), fm 335 (by omega), cf 335 (by omega), t335, rhw3_toNat]
      omega
  · -- the stored parent and the next sibling
    rw [hq]
    refine ⟨?_, ?_⟩
    · rw [W4_congr (fun i hi => sm5 _ (by omega)), fw, ← key_last]
      exact (mask_norm _ _).trans (store_hard _ hh _ (mask_toNat hh))
    · rw [sw]
      exact sib3_congr _ (fun i hi => mfr _ (by omega))

set_option maxHeartbeats 4000000 in
/-- **Level 16, forward**: the group root goes to `GR` (words 394–397). -/
theorem glvl_16 (oracle : Oracle) {w : Nat} (hc : CodeAt w lv16) (hw : w + 24 ≤ 5830)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (lr : LR a) {qin N : Nat} {c s : BitVec 256} (hkb : KB a.m qin c s) (hN : N % 2 = qin)
    (hcl : c.toNat < 2 ^ 238) (hsl : s.toNat < 2 ^ 238) (hpad : Pad a.m) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' →
      st'.pc.toNat = 4096 + 4 * (w + 24) →
      (∀ g, g ∉ lvRegs → a'.get g = a.get g) → (∀ g, g ∈ [Reg.x22, .x23, .x24] → a'.get g = a.get g) →
      (∀ X, X < 320 ∨ (336 ≤ X ∧ X < 394) ∨ 398 ≤ X → a'.m X = a.m X) →
      Pad a'.m →
      W4 a'.m 394 = hardStore 7 (oracle.compression (keyAt oracle.compression 7 (hardKey 7 N (c238 c) (c238 s)) 11)) →
      Go oracle (st', rows') R) :
    Go oracle (st, rows) R := by
  have c1 : CodeAt w [.ADDI .x7 .x20 1104#12] := hc.left.left.left
  have c2 : CodeAt (w + 1) (tagPart 16) := hc.left.left.right
  have c3 : CodeAt (w + 9) (List.replicate 10 .ECALL) := codeAt_eq hc.left.right rfl
  have c4 : CodeAt (w + 19) (fin 127) := codeAt_eq hc.right rfl
  refine go_arun oracle hs hpc rfl c1 (by show w + 1 ≤ 5830; omega) ⟨trivial, trivial⟩ ?_
  intro st1 hs1 hpc1
  have pg : ∀ g, g ∉ lvRegs → (arun a [.ADDI .x7 .x20 1104#12]).get g = a.get g :=
    fun g hg => arun_get_of_not_mem _ a g (fun h => hg (by simp [Dsts, dst] at h; rw [h]; decide))
  have p7 : (arun a [.ADDI .x7 .x20 1104#12]).get .x7 = BitVec.ofNat 64 (8 * 394) := by
    simp only [arun_cons, arun_nil, astep, AS.get_set_self _ _ (by decide : Reg.x7 ≠ .x0), lr.x20]
    rfl
  have pm : (arun a [.ADDI .x7 .x20 1104#12]).m = a.m := rfl
  have lr1 : LR (arun a [.ADDI .x7 .x20 1104#12]) := LR.of_frame lr pg
  obtain ⟨tv, trows, tcr, tg, tm, t335, tw⟩ := tag_run oracle (arun a [.ADDI .x7 .x20 1104#12]) rows (lvl := 16)
    (by omega) lr1
  rw [pm] at trows tm t335 tw
  have eK : packWords8 (window (writeWord a.m 327 (replaceHalfword (a.m 327) 3 (BitVec.ofNat 16 (16 + 1)))) 320) =
      hardKey 7 N (c238 c) (c238 s) := pack_hardKey 7 hkb hN hcl hsl
  rw [eK] at trows tw
  refine go_run oracle hs1 hpc1 rfl c2 (by show w + 1 + 8 ≤ 5830; omega) (tag_cav oracle _ rows (by omega) lr1) ?_
  intro st2 hs2 hpc2
  set a2 := (crun oracle (arun a [.ADDI .x7 .x20 1104#12], rows) (tagPart 16)).1 with ha2
  set rows2 := (crun oracle (arun a [.ADDI .x7 .x20 1104#12], rows) (tagPart 16)).2 with hrows2
  have cp2 : ChainPad a2.m 7 := by
    obtain ⟨z2, z3, z4, z5⟩ := hpad
    refine ⟨(tm 332 (by omega)).trans z2, (tm 333 (by omega)).trans z3, (tm 334 (by omega)).trans z4, ?_⟩
    rw [t335, rhw3_toNat, z5, Nat.zero_add]
    rfl
  obtain ⟨cv, cr_, cp, cw, cf, co, cn⟩ := chain_rep oracle 7 (hardKey 7 N (c238 c) (c238 s)) 10 0 a2 rows2 tcr cp2 tw
  refine go_run oracle hs2 (hpc2.trans (by simp only [tagPart, List.length_cons, List.length_nil])) (rep_op _) c3
    (by simp only [List.length_replicate]; omega) (cav_rep oracle _ _ cv) ?_
  intro st3 hs3 hpc3
  set a3 := (crun oracle (a2, rows2) (List.replicate 10 .ECALL)).1 with ha3
  set rows3 := (crun oracle (a2, rows2) (List.replicate 10 .ECALL)).2 with hrows3
  have g7 : a3.get .x7 = BitVec.ofNat 64 (8 * 394) := by
    rw [AS.get_of_r cr_, ha2, crun_get_of_not_mem oracle _ _ _ (by simp [Dsts, dst, tagPart])]
    exact p7
  obtain ⟨fv, frows, fg, fm, fw⟩ := fin_run oracle a3 rows3 (mask := 127) (W := 394) (by norm_num) (by norm_num)
    (CR.of_r cr_ tcr) g7
  refine go_run oracle hs3 (hpc3.trans (by simp only [List.length_replicate])) rfl c4 (by simp [fin]; omega)
    (fin_cav oracle a3 rows3 (by norm_num) (by norm_num) (CR.of_r cr_ tcr) g7) ?_
  intro st4 hs4 hpc4
  have key_last : packWords8 (window a3.m 328) = keyAt oracle.compression 7 (hardKey 7 N (c238 c) (c238 s)) 11 := by
    rw [pack_cont cp cw]
    rfl
  refine hR st4 _ _ hs4 (hpc4.trans (by simp [fin])) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    rw [fg g (fun h => hg (by simp [Dsts, dst, fin] at h; rcases h with rfl | rfl <;> decide)), AS.get_of_r cr_,
      tg g hg, pg g hg]
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rw [fg g (by rcases hg with rfl | rfl | rfl <;> simp [Dsts, dst, fin]), AS.get_of_r cr_, ha2,
      crun_get_of_not_mem oracle _ _ _ (by rcases hg with rfl | rfl | rfl <;> simp [Dsts, dst, tagPart])]
    exact arun_get_of_not_mem _ _ _ (by rcases hg with rfl | rfl | rfl <;> simp [Dsts, dst])
  · intro X hX
    rw [fm X (by omega), cf X (by omega), tm X (by omega)]
  · obtain ⟨z2, z3, z4, z5⟩ := hpad
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [fm 332 (by omega), cf 332 (by omega), tm 332 (by omega)]; exact z2
    · rw [fm 333 (by omega), cf 333 (by omega), tm 333 (by omega)]; exact z3
    · rw [fm 334 (by omega), cf 334 (by omega), tm 334 (by omega)]; exact z4
    · rw [fm 335 (by omega), cf 335 (by omega), t335, rhw3_toNat]
      omega
  · rw [fw, ← key_last]
    exact (mask_norm _ _).trans (store_hard _ 7 _ (mask_toNat 7))

end CommitGolfCandidate.C9
