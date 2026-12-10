import CommitGolfCandidate.C7Level

/-! # C7: hardened levels (parent heights 9–16)

A hardened level writes the first tag into the top halfword of `KB` and the continuation tag into
the top halfword of the zero pad of `S`, calls the compression on `KB` into the low half of `S`,
calls it `k_h - 2` more times on `S` in place, and a last time on `S` into the next `KB` half,
whose top word it masks to the low `b_h` bits. The recorded rows are exactly the `k_h` keys of the
tagged chain `keyAt compression h first`. -/

namespace CommitGolfCandidate.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false
set_option linter.unusedSimpArgs false

theorem setWidth16_ofNat (n : Nat) : BitVec.setWidth 16 (BitVec.ofNat 64 n) = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (by norm_num)

theorem window_ww_out {n : Nat} (m : Memory) (A : Nat) (v : Word) (st : Nat) (h : A < st ∨ st + n ≤ A) :
    (window (writeWord m A v) st : Words n) = window m st := by
  funext i
  simp only [window]
  exact ww_ne _ _ (by omega)

theorem AS.get_of_r {a b : AS} (h : a.r = b.r) (g : Reg) : a.get g = b.get g := by
  cases g <;> first | rfl | exact congrFun h _

theorem acall_c (oracle : Oracle) (a : AS) (rows : List PublicRow) (h13 : a.get .x13 = 0#64) :
    acall oracle a rows = (⟨a.r, writeWindow a.m ((a.get .x12).toNat / 8)
        (digestWords (oracle.compression (packWords8 (window a.m ((a.get .x10).toNat / 8)))))⟩,
      rows ++ [.compression (packWords8 (window a.m ((a.get .x10).toNat / 8)))
        (oracle.compression (packWords8 (window a.m ((a.get .x10).toNat / 8))))]) := by
  unfold acall
  split
  · rfl
  · contradiction

/-! ### The in-place chain on `S` -/

structure CR (a : AS) : Prop where
  x5 : a.get .x5 = 0#64
  x10 : a.get .x10 = 2624#64
  x11 : a.get .x11 = 64#64
  x12 : a.get .x12 = 2624#64
  x13 : a.get .x13 = 0#64

theorem CR.of_r {a b : AS} (h : a.r = b.r) (c : CR b) : CR a :=
  ⟨(AS.get_of_r h _).trans c.x5, (AS.get_of_r h _).trans c.x10, (AS.get_of_r h _).trans c.x11,
    (AS.get_of_r h _).trans c.x12, (AS.get_of_r h _).trans c.x13⟩

theorem cr_valid {a : AS} (c : CR a) : cvalid a := by
  unfold cvalid
  rw [c.x5, c.x10, c.x11, c.x12, c.x13]
  decide

theorem chain_rep (oracle : Oracle) (hh : H) (r : Key) : ∀ (n i : Nat) (a : AS) (rows : List PublicRow), CR a →
    ChainPad a.m hh → W4 a.m 328 = oracle.compression (keyAt oracle.compression hh r i) →
    CValid oracle (a, rows) (List.replicate n .ECALL) ∧
    (crun oracle (a, rows) (List.replicate n .ECALL)).1.r = a.r ∧
    ChainPad (crun oracle (a, rows) (List.replicate n .ECALL)).1.m hh ∧
    W4 (crun oracle (a, rows) (List.replicate n .ECALL)).1.m 328 =
      oracle.compression (keyAt oracle.compression hh r (i + n)) ∧
    (∀ X, X < 328 ∨ 332 ≤ X → (crun oracle (a, rows) (List.replicate n .ECALL)).1.m X = a.m X) ∧
    (∀ x ∈ rows, x ∈ (crun oracle (a, rows) (List.replicate n .ECALL)).2) ∧
    (∀ j, j < n → PublicRow.compression (keyAt oracle.compression hh r (i + 1 + j))
      (oracle.compression (keyAt oracle.compression hh r (i + 1 + j))) ∈
        (crun oracle (a, rows) (List.replicate n .ECALL)).2)
  := by
  intro n
  induction n with
  | zero =>
    intro i a rows _ hp hw
    exact ⟨trivial, rfl, hp, hw, fun _ _ => rfl, fun _ h => h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro i a rows cr hp hw
    have key : packWords8 (window a.m 328) = keyAt oracle.compression hh r (i + 1) := by
      rw [pack_cont hp hw]
      rfl
    have e1 : acall oracle a rows = (⟨a.r, writeWindow a.m 328
        (digestWords (oracle.compression (keyAt oracle.compression hh r (i + 1))))⟩,
        rows ++ [.compression (keyAt oracle.compression hh r (i + 1))
          (oracle.compression (keyAt oracle.compression hh r (i + 1)))]) := by
      have e328 : (2624#64 : Word).toNat / 8 = 328 := rfl
      rw [acall_c oracle a rows cr.x13, cr.x10, cr.x12, e328, key]
    have hp1 : ChainPad (writeWindow a.m 328 (digestWords (oracle.compression (keyAt oracle.compression hh r (i + 1)))))
        hh := chainPad_congr hp (fun X h1 _ => wwin_out _ _ _ _ (by omega))
    have hw1 : W4 (writeWindow a.m 328 (digestWords (oracle.compression (keyAt oracle.compression hh r (i + 1))))) 328 =
        oracle.compression (keyAt oracle.compression hh r (i + 1)) :=
      W4_of (fun j => by
        rw [wwin_in _ _ _ _ (by omega) (by omega)]
        exact congrArg _ (Fin.ext (by simp)))
    obtain ⟨v, er, ep, ew, ef, eo, en⟩ := ih (i + 1) ⟨a.r, writeWindow a.m 328
      (digestWords (oracle.compression (keyAt oracle.compression hh r (i + 1))))⟩ (rows ++ [.compression
      (keyAt oracle.compression hh r (i + 1)) (oracle.compression (keyAt oracle.compression hh r (i + 1)))])
      (CR.of_r (b := a) rfl cr) hp1 hw1
    have ec : crun oracle (a, rows) (List.replicate (n + 1) .ECALL) = crun oracle (⟨a.r, writeWindow a.m 328
        (digestWords (oracle.compression (keyAt oracle.compression hh r (i + 1))))⟩, rows ++
        [.compression (keyAt oracle.compression hh r (i + 1))
          (oracle.compression (keyAt oracle.compression hh r (i + 1)))]) (List.replicate n .ECALL) := by
      rw [List.replicate_succ, crun_cons]
      exact congrArg (crun oracle · _) e1
    rw [ec]
    refine ⟨⟨fun _ => cr_valid cr, ?_⟩, er, ep, ?_, ?_, ?_, ?_⟩
    · show CValid oracle (acall oracle a rows) (List.replicate n .ECALL)
      rw [e1]
      exact v
    · rw [ew, Nat.add_assoc, Nat.add_comm 1 n]
    · intro X hX
      rw [ef X hX]
      exact wwin_out _ _ _ _ (by omega)
    · intro x hx
      exact eo x (List.mem_append_left _ hx)
    · intro j hj
      rcases j with _ | j
      · exact eo _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
      · have := en j (by omega)
        rw [show i + 1 + 1 + j = i + 1 + (j + 1) by omega] at this
        exact this

/-! ### Templates of a hardened level -/

/-- Tags and the first call (`KB` into the low half of `S`). -/
def tagPart (lvl : Nat) : List Instr :=
  [.ADDI .x29 .x0 (BitVec.ofNat 12 (lvl + 1)), .SH .x26 .x29 62#12, .ADDI .x29 .x0 (BitVec.ofNat 12 (lvl + 257)),
   .SH .x20 .x29 638#12, .ADDI .x10 .x26 0#12, .ADDI .x12 .x20 576#12, .ECALL, .ADDI .x10 .x20 576#12]
/-- The last call (`S` into the parent half at `t2`) and the mask of its top word. -/
def fin (mask : Nat) : List Instr :=
  [.ADDI .x12 .x7 0#12, .ECALL, .LWU .x29 .x7 28#12, .ANDI .x29 .x29 (BitVec.ofNat 12 mask), .SW .x7 .x29 28#12]
def lvHard (lvl n mask o : Nat) : List Instr := pro lvl ++ tagPart lvl ++ List.replicate n .ECALL ++ fin mask ++ copy3 o
def lv16 : List Instr := [.ADDI .x7 .x20 1104#12] ++ tagPart 16 ++ List.replicate 10 .ECALL ++ fin 127

theorem rep_op : ∀ n : Nat, (List.replicate n Instr.ECALL).all Op = true
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, List.all_cons, rep_op n]; rfl

theorem rep_dsts : ∀ n : Nat, Dsts (List.replicate n Instr.ECALL) = []
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ]; exact rep_dsts n

/-- The prologue: `t2 = KB + 32q`, `ra = KB + 32(1-q)` for the parity `q` of the parent. -/
theorem pro_run {a : AS} {lvl P q : Nat} (hl : lvl < 64) (hP : P < 2 ^ 24) (lr : LR a)
    (h27 : a.get .x27 = BitVec.ofNat 64 P) (hq : P / 2 ^ lvl % 2 = q) :
    (arun a (pro lvl)).get .x7 = BitVec.ofNat 64 (8 * (320 + 4 * q)) ∧
    (arun a (pro lvl)).get .x1 = BitVec.ofNat 64 (8 * (324 - 4 * q)) ∧ (arun a (pro lvl)).m = a.m ∧
    (∀ g, g ∉ lvRegs → (arun a (pro lvl)).get g = a.get g) := by
  have hP64 : P < 18446744073709551616 := by omega
  obtain ⟨x4, x5, x11, x13, x20, x26⟩ := lr
  have hops : ∀ x ∈ Dsts (pro lvl), x ∈ lvRegs := by simp [Dsts, dst, pro, lvRegs]
  refine ⟨?_, ?_, ?_, fun g hg => arun_get_of_not_mem _ a g (fun h => hg (hops g h))⟩
  all_goals
    obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    all_goals
      simp only [pro]
      c7run [h27, x26, hq, arun_cons, arun_nil, Nat.mod_eq_of_lt hl]

/-- Tags and the first call. -/
theorem tag_run (oracle : Oracle) (a : AS) (rows : List PublicRow) {lvl : Nat} (hl : lvl + 257 < 2048) (lr : LR a) :
    CValid oracle (a, rows) (tagPart lvl) ∧
    (crun oracle (a, rows) (tagPart lvl)).2 = rows ++
      [.compression (packWords8 (window (writeWord a.m 327 (replaceHalfword (a.m 327) 3 (BitVec.ofNat 16 (lvl + 1)))) 320))
        (oracle.compression (packWords8 (window (writeWord a.m 327
          (replaceHalfword (a.m 327) 3 (BitVec.ofNat 16 (lvl + 1)))) 320)))] ∧
    CR (crun oracle (a, rows) (tagPart lvl)).1 ∧
    (∀ g, g ∉ lvRegs → (crun oracle (a, rows) (tagPart lvl)).1.get g = a.get g) ∧
    (∀ X, X < 327 ∨ (331 < X ∧ X < 335) ∨ 335 < X → (crun oracle (a, rows) (tagPart lvl)).1.m X = a.m X) ∧
    (crun oracle (a, rows) (tagPart lvl)).1.m 335 = replaceHalfword (a.m 335) 3 (BitVec.ofNat 16 (lvl + 257)) ∧
    W4 (crun oracle (a, rows) (tagPart lvl)).1.m 328 = oracle.compression (packWords8 (window (writeWord a.m 327
      (replaceHalfword (a.m 327) 3 (BitVec.ofNat 16 (lvl + 1)))) 320)) := by
  obtain ⟨x4, x5, x11, x13, x20, x26⟩ := lr
  have hops : ∀ x ∈ Dsts (tagPart lvl), x ∈ lvRegs := by
    simp [Dsts, dst, tagPart, lvRegs]
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, fun g hg => crun_get_of_not_mem oracle _ _ g (fun h => hg (hops g h)),
    ?_, ?_, ?_⟩
  · simp only [tagPart]
    c7run [x5, x11, x13, x20, x26, setWidth16_ofNat, window_ww_out]
  · simp only [tagPart]
    c7run [x5, x11, x13, x20, x26, setWidth16_ofNat, window_ww_out]
  · simp only [tagPart]
    c7run [x5, x11, x13, x20, x26, setWidth16_ofNat, window_ww_out]
  · simp only [tagPart]
    c7run [x5, x11, x13, x20, x26, setWidth16_ofNat, window_ww_out]
  · simp only [tagPart]
    c7run [x5, x11, x13, x20, x26, setWidth16_ofNat, window_ww_out]
  · simp only [tagPart]
    c7run [x5, x11, x13, x20, x26, setWidth16_ofNat, window_ww_out]
  · simp only [tagPart]
    c7run [x5, x11, x13, x20, x26, setWidth16_ofNat, window_ww_out]
  · intro X hX
    simp only [tagPart]
    c7run [x5, x11, x13, x20, x26, setWidth16_ofNat, window_ww_out]
  · simp only [tagPart]
    c7run [x5, x11, x13, x20, x26, setWidth16_ofNat, window_ww_out]
  · refine W4_of (fun i => ?_)
    fin_cases i <;>
    · simp only [tagPart]
      c7run [x5, x11, x13, x20, x26, setWidth16_ofNat, window_ww_out]

/-- The last call of a chain (from `S` into the four words at `W`) and the mask of its top word. -/
theorem fin_run (oracle : Oracle) (b : AS) (rows : List PublicRow) {mask W : Nat} (hmask : mask < 2048)
    (hW : W + 4 ≤ 2 ^ 30) (cr : CR b) (x7 : b.get .x7 = BitVec.ofNat 64 (8 * W)) :
    CValid oracle (b, rows) (fin mask) ∧
    (crun oracle (b, rows) (fin mask)).2 = rows ++
      [.compression (packWords8 (window b.m 328)) (oracle.compression (packWords8 (window b.m 328)))] ∧
    (∀ g, g ∉ Dsts (fin mask) → (crun oracle (b, rows) (fin mask)).1.get g = b.get g) ∧
    (∀ X, X < W ∨ W + 4 ≤ X → (crun oracle (b, rows) (fin mask)).1.m X = b.m X) ∧
    W4 (crun oracle (b, rows) (fin mask)).1.m W = packDigestWords (fun i : Fin 4 => if i.val = 3 then
      replaceWord32 ((oracle.compression (packWords8 (window b.m 328))).extractLsb' 192 64) 1
        (BitVec.setWidth 32 (BitVec.setWidth 64 (extractWord32
          ((oracle.compression (packWords8 (window b.m 328))).extractLsb' 192 64) 1) &&& BitVec.ofNat 64 mask))
      else digestWords (oracle.compression (packWords8 (window b.m 328))) i) := by
  obtain ⟨x5, x10, x11, x12, x13⟩ := cr
  have hW' : W + 4 ≤ 8589934592 := by omega
  have hW8 : 8 * W + 28 < 18446744073709551616 := by omega
  refine ⟨?_, ?_, fun g hg => crun_get_of_not_mem oracle _ _ g hg, ?_, ?_⟩
  · simp only [fin]
    c7run [x5, x7, x10, x11, x13, hW', Nat.mul_mod_right, Nat.mul_add_mod, Nat.add_sub_cancel_left, true_or, Nat.sub_self, Nat.mul_zero]
  · simp only [fin]
    c7run [x5, x7, x10, x11, x13, hW', Nat.mul_mod_right, Nat.mul_add_mod, Nat.add_sub_cancel_left, true_or, Nat.sub_self, Nat.mul_zero]
  · intro X hX
    simp only [fin]
    c7run [x5, x7, x10, x11, x13, hW', Nat.mul_mod_right, Nat.mul_add_mod, Nat.add_sub_cancel_left, true_or, Nat.sub_self, Nat.mul_zero]
  · unfold W4
    congr 1
    funext i
    fin_cases i <;> simp only [fin, window] <;>
      c7run [x5, x7, x10, x11, x13, hW', Nat.mul_mod_right, Nat.mul_add_mod, Nat.add_sub_cancel_left, true_or,
        Nat.sub_self, Nat.mul_zero]
    rfl

/-- **A sibling read**: three proof words and a bit-stream read into the four words at `D`. -/
theorem sib_read (oracle : Oracle) {k o r : Nat} (hc1 : CodeAt k (copy3 o)) (hc2 : CodeAt (k + 6) (bitRead r))
    (hk : k + 24 ≤ 5830) (hr1 : 1 ≤ r) (hr2 : r ≤ 63) (ho : o + 16 < 2048)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k)
    {D : Nat} (hD : a.get .x1 = BitVec.ofNat 64 (8 * D)) (hD2 : D + 4 ≤ 2 ^ 30) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * (k + 24) →
      (∀ g, g ∉ lvRegs → a'.get g = a.get g) → (∀ X, X < D ∨ D + 4 ≤ X → a'.m X = a.m X) →
      (W4 a'.m D).toNat < 2 ^ (192 + r) → R (st', rows)) :
    Reach oracle (st, rows) R := by
  have hops : ∀ x ∈ Dsts (copy3 o), x ∈ lvRegs := by simp [Dsts, dst, copy3, lvRegs]
  have hD8 : 8 * D + 16 < 18446744073709551616 := by omega
  refine reach_arun_then oracle hs hpc rfl hc1 (by show k + 6 ≤ 5830; omega) ?_
  intro st1 hs1 hpc1
  have hx1 : (arun a (copy3 o)).get .x1 = BitVec.ofNat 64 (8 * D) := by
    rw [arun_get_of_not_mem _ _ _ (fun h => by simp [Dsts, dst, copy3] at h)]
    exact hD
  refine bitread oracle hc2 (by omega) hr1 hr2 hs1 hpc1 hx1 (by omega) ?_
  intro st2 a2 t hs2 hpc2 ht hm hg
  refine hR st2 a2 hs2 (hpc2.trans (by omega)) ?_ ?_ ?_
  · intro g hg'
    rw [hg g (fun h => hg' (br_sub g h)), arun_get_of_not_mem _ _ _ (fun h => hg' (hops g h))]
  · intro X hX
    rw [hm, ww_ne _ _ (by omega)]
    simp only [copy3]
    c7run [hD, arun_cons, arun_nil]
  · apply W4_lt
    rw [hm, ww_same]
    exact ht

theorem codeAt_eq {k k' : Nat} {ops : List Instr} (h : CodeAt k ops) (e : k = k') : CodeAt k' ops := e ▸ h

theorem lvHard_length (lvl n mask o : Nat) : (lvHard lvl n mask o).length = n + 25 := by
  simp [lvHard, pro, tagPart, fin, copy3]

theorem mask_toNat (hh : H) : (BitVec.ofNat 64 (2 ^ (b hh - 224) - 1)).toNat = 2 ^ (b hh - 224) - 1 := by
  fin_cases hh <;> decide

theorem mask_lt (hh : H) : 2 ^ (b hh - 224) - 1 < 2048 := by fin_cases hh <;> decide

/-- **A hardened level** (parent height `h + 9`): the recorded rows contain the whole tagged chain
from `hardKey h node child sibling`, and the next `KB` half holds `hardStore` of its final state. -/
theorem lvl_hard (oracle : Oracle) (hh : H) {w o r : Nat}
    (hc : CodeAt w (lvHard (hh.val + 9) (k hh - 2) (2 ^ (b hh - 224) - 1) o ++ bitRead r))
    (hw : w + k hh + 41 ≤ 5830) (hr1 : 1 ≤ r) (hr2 : r ≤ 63) (ho : o + 16 < 2048)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (lr : LR a) {P : Nat} (hP : P < 2 ^ 24) (h27 : a.get .x27 = BitVec.ofNat 64 P)
    {qin N : Nat} {c s : BitVec 256} (hkb : KB a.m qin c s) (hN : N % 2 = qin) (hcl : c.toNat < 2 ^ 238)
    (hsl : s.toNat < 2 ^ 238) (hpad : Pad a.m) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' →
      st'.pc.toNat = 4096 + 4 * (w + k hh + 41) →
      (∀ g, g ∉ lvRegs → a'.get g = a.get g) → (∀ X, X < 320 ∨ 336 ≤ X → a'.m X = a.m X) → Pad a'.m →
      (∀ x ∈ rows, x ∈ rows') →
      (∀ j, j < k hh → row rows' (keyAt oracle.compression hh (hardKey hh N (c238 c) (c238 s)) j)
        (oracle.compression (keyAt oracle.compression hh (hardKey hh N (c238 c) (c238 s)) j))) →
      (∃ s', s'.toNat < 2 ^ (192 + r) ∧ KB a'.m (P / 2 ^ (hh.val + 9) % 2)
        (hardStore hh (oracle.compression (keyAt oracle.compression hh (hardKey hh N (c238 c) (c238 s)) (k hh - 1))))
        s') → R (st', rows')) :
    Reach oracle (st, rows) R := by
  have hk3 := k_ge_three hh
  have hk12 : k hh ≤ 12 := by fin_cases hh <;> decide
  have hl : hh.val + 9 < 24 := by have := hh.isLt; omega
  obtain ⟨q, hq, hq1⟩ : ∃ q, P / 2 ^ (hh.val + 9) % 2 = q ∧ q ≤ 1 := ⟨_, rfl, by omega⟩
  -- code pieces
  have hc0 : CodeAt w (lvHard (hh.val + 9) (k hh - 2) (2 ^ (b hh - 224) - 1) o) := hc.left
  have c1 : CodeAt w (pro (hh.val + 9)) := hc0.left.left.left.left
  have c2 : CodeAt (w + 6) (tagPart (hh.val + 9)) := codeAt_eq hc0.left.left.left.right rfl
  have c3 : CodeAt (w + 14) (List.replicate (k hh - 2) .ECALL) :=
    codeAt_eq hc0.left.left.right (by simp [pro, tagPart])
  have c4 : CodeAt (w + 14 + (k hh - 2)) (fin (2 ^ (b hh - 224) - 1)) :=
    codeAt_eq hc0.left.right (by simp [pro, tagPart]; omega)
  have c5 : CodeAt (w + 14 + (k hh - 2) + 5) (copy3 o) := codeAt_eq hc0.right (by simp [pro, tagPart, fin]; omega)
  have c6 : CodeAt (w + 14 + (k hh - 2) + 5 + 6) (bitRead r) :=
    codeAt_eq hc.right (by rw [lvHard_length]; omega)
  -- the prologue
  obtain ⟨p7, p1, pm, pg⟩ := pro_run (by omega) hP lr h27 hq
  refine reach_arun_then oracle hs hpc rfl c1 (by show w + 6 ≤ 5830; omega) ?_
  intro st1 hs1 hpc1
  have lr1 : LR (arun a (pro (hh.val + 9))) := LR.of_frame lr pg
  -- tags and the first call
  obtain ⟨tv, trows, tcr, tg, tm, t335, tw⟩ := tag_run oracle (arun a (pro (hh.val + 9))) rows (lvl := hh.val + 9)
    (by omega) lr1
  rw [pm] at trows tm t335 tw
  have eK : packWords8 (window (writeWord a.m 327 (replaceHalfword (a.m 327) 3 (BitVec.ofNat 16 (hh.val + 9 + 1)))) 320) =
      hardKey hh N (c238 c) (c238 s) := pack_hardKey hh hkb hN hcl hsl
  rw [eK] at trows tw
  refine reach_run_then oracle hs1 hpc1 rfl c2 (by show w + 6 + 8 ≤ 5830; omega) tv ?_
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
  refine reach_run_then oracle hs2 (hpc2.trans (by rfl)) (rep_op _) c3 (by simp; omega) cv ?_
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
  refine reach_run_then oracle hs3 (hpc3.trans (by simp)) rfl c4 (by simp [fin]; omega) fv ?_
  intro st4 hs4 hpc4
  set a4 := (crun oracle (a3, rows3) (fin (2 ^ (b hh - 224) - 1))).1 with ha4
  -- the next sibling
  have g1' : a4.get .x1 = BitVec.ofNat 64 (8 * (324 - 4 * q)) := by
    rw [fg _ (by simp [Dsts, dst, fin])]
    exact g1
  refine sib_read oracle c5 c6 (by omega) hr1 hr2 ho hs4 (hpc4.trans (by simp [fin])) g1' (by omega) ?_
  intro st5 a5 hs5 hpc5 sg sm sw
  rw [frows]
  have key_last : packWords8 (window a3.m 328) = keyAt oracle.compression hh (hardKey hh N (c238 c) (c238 s)) (k hh - 1) := by
    rw [pack_cont cp cw, show k hh - 1 = 0 + (k hh - 2) + 1 by omega]
    rfl
  refine hR st5 a5 _ hs5 (hpc5.trans (by omega)) ?_ ?_ ?_ ?_ ?_ ?_
  · -- registers
    intro g hg
    rw [sg g hg, fg g (fun h => hg (by simp [Dsts, dst, fin] at h; rcases h with rfl | rfl <;> decide)), AS.get_of_r cr_,
      tg g hg, pg g hg]
  · -- memory frame
    intro X hX
    rw [sm X (by omega), fm X (by omega), cf X (by omega), tm X (by omega)]
  · -- the pad
    obtain ⟨z2, z3, z4, z5⟩ := hpad
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sm 332 (by omega), fm 332 (by omega), cf 332 (by omega), tm 332 (by omega)]; exact z2
    · rw [sm 333 (by omega), fm 333 (by omega), cf 333 (by omega), tm 333 (by omega)]; exact z3
    · rw [sm 334 (by omega), fm 334 (by omega), cf 334 (by omega), tm 334 (by omega)]; exact z4
    · rw [sm 335 (by omega), fm 335 (by omega), cf 335 (by omega), t335, rhw3_toNat]
      omega
  · -- rows only grow
    intro x hx
    exact List.mem_append_left _ (co x (by rw [trows]; exact List.mem_append_left _ hx))
  · -- the chain rows
    intro j hj
    show PublicRow.compression _ _ ∈ _
    rcases Nat.lt_or_ge j (k hh - 1) with hj1 | hj1
    · apply List.mem_append_left
      rcases j with _ | j
      · exact co _ (by rw [trows]; exact List.mem_append_right _ (List.mem_singleton.2 rfl))
      · have := cn j (by omega)
        rw [show 0 + 1 + j = j + 1 by omega] at this
        exact this
    · apply List.mem_append_right
      rw [show j = k hh - 1 by omega, key_last]
      exact List.mem_singleton.2 rfl
  · -- the stored parent and the next sibling
    rw [hq]
    refine ⟨_, sw, ?_, rfl⟩
    rw [W4_congr (fun i hi => sm _ (by omega)), fw, ← key_last]
    exact (mask_norm _ _).trans (store_hard _ hh _ (mask_toNat hh))

/-- **Level 16**: the last hardened level, whose parent goes to the group-root buffer `GR`
(words 394–397). -/
theorem lvl_16 (oracle : Oracle) {w : Nat} (hc : CodeAt w lv16) (hw : w + 24 ≤ 5830)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (lr : LR a) {qin N : Nat} {c s : BitVec 256} (hkb : KB a.m qin c s) (hN : N % 2 = qin)
    (hcl : c.toNat < 2 ^ 238) (hsl : s.toNat < 2 ^ 238) (hpad : Pad a.m) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' →
      st'.pc.toNat = 4096 + 4 * (w + 24) →
      (∀ g, g ∉ lvRegs → a'.get g = a.get g) → (∀ X, X < 320 ∨ (336 ≤ X ∧ X < 394) ∨ 398 ≤ X → a'.m X = a.m X) →
      Pad a'.m → (∀ x ∈ rows, x ∈ rows') →
      (∀ j, j < k (7 : H) → row rows' (keyAt oracle.compression 7 (hardKey 7 N (c238 c) (c238 s)) j)
        (oracle.compression (keyAt oracle.compression 7 (hardKey 7 N (c238 c) (c238 s)) j))) →
      W4 a'.m 394 = hardStore 7 (oracle.compression (keyAt oracle.compression 7 (hardKey 7 N (c238 c) (c238 s)) 11)) →
      R (st', rows')) :
    Reach oracle (st, rows) R := by
  have c1 : CodeAt w [.ADDI .x7 .x20 1104#12] := hc.left.left.left
  have c2 : CodeAt (w + 1) (tagPart 16) := hc.left.left.right
  have c3 : CodeAt (w + 9) (List.replicate 10 .ECALL) := codeAt_eq hc.left.right rfl
  have c4 : CodeAt (w + 19) (fin 127) := codeAt_eq hc.right rfl
  refine reach_arun_then oracle hs hpc rfl c1 (by show w + 1 ≤ 5830; omega) ?_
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
  refine reach_run_then oracle hs1 hpc1 rfl c2 (by show w + 1 + 8 ≤ 5830; omega) tv ?_
  intro st2 hs2 hpc2
  set a2 := (crun oracle (arun a [.ADDI .x7 .x20 1104#12], rows) (tagPart 16)).1 with ha2
  set rows2 := (crun oracle (arun a [.ADDI .x7 .x20 1104#12], rows) (tagPart 16)).2 with hrows2
  have cp2 : ChainPad a2.m 7 := by
    obtain ⟨z2, z3, z4, z5⟩ := hpad
    refine ⟨(tm 332 (by omega)).trans z2, (tm 333 (by omega)).trans z3, (tm 334 (by omega)).trans z4, ?_⟩
    rw [t335, rhw3_toNat, z5, Nat.zero_add]
    rfl
  obtain ⟨cv, cr_, cp, cw, cf, co, cn⟩ := chain_rep oracle 7 (hardKey 7 N (c238 c) (c238 s)) 10 0 a2 rows2 tcr cp2 tw
  refine reach_run_then oracle hs2 (hpc2.trans (by simp only [tagPart, List.length_cons, List.length_nil])) (rep_op _) c3
    (by simp only [List.length_replicate]; omega) cv ?_
  intro st3 hs3 hpc3
  set a3 := (crun oracle (a2, rows2) (List.replicate 10 .ECALL)).1 with ha3
  set rows3 := (crun oracle (a2, rows2) (List.replicate 10 .ECALL)).2 with hrows3
  have g7 : a3.get .x7 = BitVec.ofNat 64 (8 * 394) := by
    rw [AS.get_of_r cr_, ha2, crun_get_of_not_mem oracle _ _ _ (by simp [Dsts, dst, tagPart])]
    exact p7
  obtain ⟨fv, frows, fg, fm, fw⟩ := fin_run oracle a3 rows3 (mask := 127) (W := 394) (by norm_num) (by norm_num)
    (CR.of_r cr_ tcr) g7
  refine reach_run oracle hs3 (hpc3.trans (by simp only [List.length_replicate])) rfl c4 (by simp [fin]; omega) (by simp [fin]) fv ?_
  intro st4 hs4 hpc4
  rw [frows]
  have key_last : packWords8 (window a3.m 328) = keyAt oracle.compression 7 (hardKey 7 N (c238 c) (c238 s)) 11 := by
    rw [pack_cont cp cw]
    rfl
  refine hR st4 _ _ hs4 hpc4 ?_ ?_ ?_ ?_ ?_ ?_
  · intro g hg
    rw [fg g (fun h => hg (by simp [Dsts, dst, fin] at h; rcases h with rfl | rfl <;> decide)), AS.get_of_r cr_,
      tg g hg, pg g hg]
  · intro X hX
    rw [fm X (by omega), cf X (by omega), tm X (by omega)]
  · obtain ⟨z2, z3, z4, z5⟩ := hpad
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [fm 332 (by omega), cf 332 (by omega), tm 332 (by omega)]; exact z2
    · rw [fm 333 (by omega), cf 333 (by omega), tm 333 (by omega)]; exact z3
    · rw [fm 334 (by omega), cf 334 (by omega), tm 334 (by omega)]; exact z4
    · rw [fm 335 (by omega), cf 335 (by omega), t335, rhw3_toNat]
      omega
  · intro x hx
    exact List.mem_append_left _ (co x (by rw [trows]; exact List.mem_append_left _ hx))
  · intro j hj
    show PublicRow.compression _ _ ∈ _
    have hk7 : k (7 : H) = 12 := rfl
    rw [hk7] at hj
    rcases Nat.lt_or_ge j 11 with hj1 | hj1
    · apply List.mem_append_left
      rcases j with _ | j
      · exact co _ (by rw [trows]; exact List.mem_append_right _ (List.mem_singleton.2 rfl))
      · have := cn j (by omega)
        rw [show 0 + 1 + j = j + 1 by omega] at this
        exact this
    · apply List.mem_append_right
      rw [show j = 11 by omega, key_last]
      exact List.mem_singleton.2 rfl
  · rw [fw, ← key_last]
    exact (mask_norm _ _).trans (store_hard _ 7 _ (mask_toNat 7))

end CommitGolfCandidate.C7
