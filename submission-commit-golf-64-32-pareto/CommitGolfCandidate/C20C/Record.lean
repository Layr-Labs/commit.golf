import CommitGolfCandidate.C20C.EpiRun
import CommitGolfCandidate.C20C.Adv
set_option linter.deprecated false

/-! # C20-C. One complete record (4398 → next record or 5221) -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
open GradedParent.C2
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def rkList : List Reg :=
  [.x1, .x2, .x3, .x4, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x18, .x19, .x22, .x23, .x26, .x27, .x28]

/-- Registers a record leaves unchanged. -/
def RK (q : Reg) : Prop := q ∉ rkList

theorem RK.ne {q r : Reg} (h : RK q) (hr : r ∈ rkList) : q ≠ r := fun e => h (e ▸ hr)

theorem RK.kept {q : Reg} (h : RK q) : Kept q :=
  ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide), h.ne (by decide), h.ne (by decide),
   h.ne (by decide), h.ne (by decide), h.ne (by decide), h.ne (by decide), h.ne (by decide),
   h.ne (by decide)⟩

/-- The duplicate-group slot of position `I`. -/
def slotOf (I : Nat) : Nat := 32768 + 32 * (I / 32768)
/-- The seen byte of position `I`. -/
def seenOf (I : Nat) : Nat := 512 + I / 32768

theorem byte_of_word {s t : MachineState} {x : Nat} (hx : x < W64)
    (h : t.getMem (bv (x - x % 8)) = s.getMem (bv (x - x % 8))) : t.getByte (bv x) = s.getByte (bv x) := by
  rw [getByte_bv _ hx, getByte_bv _ hx, h]

theorem ofNat_toNat256 (d : BitVec 256) : BitVec.ofNat 256 d.toNat = d := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt d.isLt]

theorem record_run {o : Oracle} {s : MachineState} {X v A Q c : Nat} (i : Index) (e : Entry)
    (pc : At 4398 s) (r18 : s.getReg .x18 = bv X) (r14 : s.getReg .x14 = bv v) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (r5 : s.getReg .x5 = 0) (r9 : s.getReg .x9 = bv 16384) (r16 : s.getReg .x16 = bv c)
    (hc : 1 ≤ c) (hcW : c < W64) (mI : s.getMem (bv X) = bv i.val)
    (Ev : ∀ k, k < 32 → (s.getMem (bv (v + 8 * k))).toNat = e.toNat / 2 ^ (64 * k) % 2 ^ 64)
    (alX : X % 8 = 0) (hX : X + 8 ≤ 68719476736) (alv : v % 8 = 0) (lov : 49152 ≤ v) (hvA : v + 256 ≤ A)
    (alA : A % 8 = 0) (hA : A + 448 ≤ 68719476736)
    (loT : 32768 * 8 ≤ Q) (hvQ : v + 256 ≤ 8 * (Q / 64)) (hiT : 8 * ((Q + 626) / 64) + 16 ≤ 68719476736) :
    (∃ t L, Reach o s t L ∧ At 5313 t) ∨
    (∃ t L, Reach o s t L ∧ At (if c = 1 then 5221 else 4398) t ∧
      C18.Trace L o.compression o.permutation i
        (BitVec.ofNat 120 ((s.getMem (bv A)).toNat +
          2 ^ 64 * window2 (s.getMem (bv (8 * (Q / 64)))) (s.getMem (bv (8 * (Q / 64) + 8))) (Q % 64) 56))
        (entryWords e) ∧
      T.Rows.Path (T.Rows.GradedStep L) (nodeAt i.val 0) 0 15
        (C18.digest o.compression o.permutation i (entryWords e)
          (BitVec.ofNat 120 ((s.getMem (bv A)).toNat +
            2 ^ 64 * window2 (s.getMem (bv (8 * (Q / 64)))) (s.getMem (bv (8 * (Q / 64) + 8))) (Q % 64) 56)))
        (BitVec.ofNat 256 (nw t (slotOf i.val) 4)) ∧
      nw t (slotOf i.val) 4 < 2 ^ 231 ∧ t.getByte (bv (seenOf i.val)) ≠ 0 ∧
      t.getReg .x18 = bv (X + 8) ∧ t.getReg .x14 = bv (v + 256) ∧ t.getReg .x16 = bv (c - 1) ∧
      t.getReg .x15 = bv (A + 384) ∧ t.getReg .x22 = bv (8 * ((Q + 626) / 64)) ∧
      t.getReg .x23 = bv ((Q + 626) % 64) ∧ t.getReg .x5 = 0 ∧ PadOK t ∧
      (∀ q, RK q → t.getReg q = s.getReg q) ∧
      (∀ x < W64, 336 ≤ x → (x < v ∨ v + 256 ≤ x) → x ≠ seenOf i.val →
        (x < slotOf i.val ∨ slotOf i.val + 32 ≤ x) → t.getByte (bv x) = s.getByte (bv x)) ∧
      (s.getByte (bv (seenOf i.val)) ≠ 0 → nw t (slotOf i.val) 4 = nw s (slotOf i.val) 4)) := by
  have hI : i.val < 2 ^ 24 := i.isLt
  set I := i.val with hIdef
  -- prologue
  obtain ⟨t1, Lp, Pin, R1, A1, mq, mr, mp, PIN, DIG, y19, y26, y15, y22, y23, y11, y13, G1, M1⟩ :=
    prologue_run (o := o) pc r18 r14 r15 r22 r23 r5 mI hI alX hX alv (by omega) (by omega) alA (by omega) hvA hvQ (by omega)
  obtain ⟨TR, DG⟩ := leaf_of_prologue (o := o) (Pin := Pin) i e _
    (by have := (s.getMem (bv A)).isLt
        have : window2 (s.getMem (bv (8 * (Q / 64)))) (s.getMem (bv (8 * (Q / 64) + 8))) (Q % 64) 56 < 2 ^ 56 :=
          Nat.mod_lt _ (by positivity)
        omega)
    Ev alv (by omega) mq mr mp PIN DIG
  have g1 : ∀ q, RK q → t1.getReg q = s.getReg q := fun q h =>
    G1 q (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide))
      (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide))
      (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide))
  have k1 : ∀ q, q = .x5 ∨ q = .x9 ∨ q = .x14 ∨ q = .x16 ∨ q = .x18 →
      t1.getReg q = s.getReg q := by
    intro q hq
    apply G1 <;> rcases hq with h | h | h | h | h <;> subst h <;> decide
  -- levels
  obtain ⟨t2, Ll, R2, A2, P2, b2, I2, F2⟩ :=
    levels_run (o := o) (I := I) (A := A + 8) (Q := Q + 56) (D := (1 - I % 2) * 184 + 120) A1 hI y19 y26 y15
      y22 y23 (by rw [k1 _ (by simp)]; exact r5) y11 y13 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by rw [show Q + 56 + 570 = Q + 626 by omega]; exact hiT)
  rw [DG, ofNat_toNat256] at P2
  have k2 : ∀ q, RK q → t2.getReg q = t1.getReg q := fun q h => F2.1 q h.kept
  -- epilogue
  rcases epi_run (o := o) A2 hI I2.r19 I2.r26
      (by rw [k2 _ (by unfold RK rkList; decide), g1 _ (by unfold RK rkList; decide)]; exact r9) with
    ⟨t3, R3, A3⟩ | ⟨t3, R3, A3, N3, S3, G3, B3, U3⟩
  · exact Or.inl ⟨t3, _, R1.trans (R2.trans R3), A3⟩
  -- advance
  have k3 : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x27 → q ≠ .x28 → Kept q → t3.getReg q = t1.getReg q :=
    fun q a b c d k => by rw [G3 q a b c d, F2.1 q k]
  have z14 : t3.getReg .x14 = bv v := by
    rw [k3 _ (by decide) (by decide) (by decide) (by decide) (by unfold Kept; decide), k1 _ (by simp)]; exact r14
  have z18 : t3.getReg .x18 = bv X := by
    rw [k3 _ (by decide) (by decide) (by decide) (by decide) (by unfold Kept; decide), k1 _ (by simp)]; exact r18
  have z16 : t3.getReg .x16 = bv c := by
    rw [k3 _ (by decide) (by decide) (by decide) (by decide) (by unfold Kept; decide), k1 _ (by simp)]; exact r16
  obtain ⟨t, R4, A4, w14, w18, w16, G4, M4, B4⟩ := adv_run (o := o) A3 z14 z18 z16 hc hcW
  have nwt : nw t (slotOf I) 4 = nw t2 128 4 := by
    rw [← N3]; apply nw_congr; intro j _; exact M4 _
  right
  refine ⟨t, Lp ++ (Ll ++ ([] ++ [])), R1.trans (R2.trans (R3.trans R4)), A4,
    TR.mono (fun x hx => by simp [hx]), ?_, by rw [nwt]; exact b2, by unfold seenOf; rw [B4]; exact S3,
    w18, w14, w16, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nwt]; exact path_mono (fun x hx => by simp [hx]) P2
  · rw [G4 _ (by decide) (by decide) (by decide), G3 _ (by decide) (by decide) (by decide) (by decide)]
    rw [show A + 384 = A + 8 + 376 by ring]; exact I2.r15
  · rw [G4 _ (by decide) (by decide) (by decide), G3 _ (by decide) (by decide) (by decide) (by decide)]
    rw [show Q + 626 = Q + 56 + 570 by ring]; exact I2.r22
  · rw [G4 _ (by decide) (by decide) (by decide), G3 _ (by decide) (by decide) (by decide) (by decide)]
    rw [show Q + 626 = Q + 56 + 570 by ring]; exact I2.r23
  · rw [G4 _ (by decide) (by decide) (by decide), G3 _ (by decide) (by decide) (by decide) (by decide)]
    exact I2.r5
  · have pm : ∀ a, a % 8 = 0 → a < 328 → t.getMem (bv a) = t2.getMem (bv a) := fun a al ha => by
      rw [M4]
      exact mem_of_bytes al al (by omega) (by omega) fun j hj =>
        B3 _ (by omega) (by omega) (by omega)
    exact ⟨by rw [pm 160 (by decide) (by decide)]; exact I2.pad.1,
      by rw [pm 168 (by decide) (by decide)]; exact I2.pad.2.1,
      by rw [pm 176 (by decide) (by decide)]; exact I2.pad.2.2.1,
      by rw [pm 184 (by decide) (by decide)]; exact I2.pad.2.2.2⟩
  · intro q h
    rw [G4 q (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide)),
      G3 q (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide)),
      k2 q h, g1 q h]
  · intro x hx lo ov ns osl
    rw [B4, B3 x hx ns osl]
    apply byte_of_word hx
    rw [F2.2 _ (by omega) (by omega) (by omega), M1 _ (by omega) (by omega) (by omega) (by omega)]
  · intro hs
    have hg : I / 32768 < 512 := by omega
    have sb : t2.getByte (bv (512 + I / 32768)) = s.getByte (bv (512 + I / 32768)) := by
      apply byte_of_word (by omega)
      rw [F2.2 _ (by omega) (by omega) (by omega), M1 _ (by omega) (by omega) (by omega) (by omega)]
    have W := U3 (by rw [sb]; exact hs)
    unfold slotOf
    apply nw_congr
    intro j hj
    rw [M4, W, F2.2 _ (by omega) (by omega) (by omega), M1 _ (by omega) (by omega) (by omega) (by omega)]

end C20C
