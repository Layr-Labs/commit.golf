import CommitGolfCandidate.C20C.Flow
set_option linter.deprecated false

/-! # C20-C. The duplicate-group epilogue (5181–5220): save or compare the level-16 value -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def epiA : List Instr :=
  [.SRLI .x27 .x19 15, .ANDI .x27 .x27 511, .SLLI .x28 .x27 5, .LUI .x1 4, .ADD .x28 .x28 .x1,
   .ADD .x28 .x28 .x9, .LBU .x1 .x27 512]

def cmpBlk (k : Nat) : List Instr :=
  [.LD .x1 .x26 (BitVec.ofNat 12 (8 * k)), .LD .x2 .x28 (BitVec.ofNat 12 (8 * k)), .BEQ .x1 .x2 8,
   .JAL .x0 (BitVec.ofNat 21 (4 * (5313 - (5192 + 4 * k))))]

def saveA : List Instr := [.ADDI .x1 .x0 1, .SB .x27 .x1 512]

def epi : List Instr :=
  epiA ++ [.BEQ .x1 .x0 72] ++ cmpBlk 0 ++ cmpBlk 1 ++ cmpBlk 2 ++ cmpBlk 3 ++
    [.JAL .x0 (BitVec.ofNat 21 (4 * (5216 - 5205)))] ++ saveA ++ copy32 .x26 .x28 ++
    [.ADDI .x14 .x14 256, .ADDI .x18 .x18 8, .ADDI .x16 .x16 4095, .BEQ .x16 .x0 8,
     .JAL .x0 (BitVec.ofNat 21 (2097152 - 4 * (5220 - 4398)))]

theorem epi_code : covers 5181 epi = true := by decide +kernel

theorem cEpiA : covers 5181 epiA = true := by decide +kernel
theorem i5184 : instr 5188 = some (.BEQ .x1 .x0 (BitVec.ofNat 13 (4 * 18))) := by decide +kernel
theorem cCmp0 : covers (5189 + 4 * 0) (cmpBlk 0) = true := by decide +kernel
theorem cCmp1 : covers (5189 + 4 * 1) (cmpBlk 1) = true := by decide +kernel
theorem cCmp2 : covers (5189 + 4 * 2) (cmpBlk 2) = true := by decide +kernel
theorem cCmp3 : covers (5189 + 4 * 3) (cmpBlk 3) = true := by decide +kernel
theorem i5201 : instr 5205 = some (.JAL .x0 (BitVec.ofNat 21 (4 * (5216 - 5205)))) := by decide +kernel
theorem cSave : covers 5206 (saveA ++ copy32 .x26 .x28) = true := by decide +kernel
theorem cAdv : covers 5216 [.ADDI .x14 .x14 256, .ADDI .x18 .x18 8, .ADDI .x16 .x16 4095] = true := by
  decide +kernel
theorem i5215 : instr 5219 = some (.BEQ .x16 .x0 (BitVec.ofNat 13 (4 * 2))) := by decide +kernel
theorem i5216 : instr 5220 = some (.JAL .x0 (BitVec.ofNat 21 (2097152 - 4 * (5220 - 4398)))) := by
  decide +kernel

theorem bv_shl {a : Nat} (k : Nat) (h : a * 2 ^ k < W64) : bv a <<< k = bv (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_toNat (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) h),
    bv_toNat h, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [two64] at *; omega)]

theorem lui4 : BitVec.signExtend 64 (BitVec.zeroExtend 32 4#20 <<< 12) = bv 16384 := by decide

theorem zext_ne {b : BitVec 8} (h : b ≠ 0) : b.zeroExtend 64 ≠ 0 := by
  intro e
  apply h
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat e
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] at this
  rw [Nat.mod_eq_of_lt (lt_trans b.isLt (by norm_num))] at this
  simpa using this

theorem epiA_run {o : Oracle} {s : MachineState} {I : Nat} (pc : At 5181 s) (hI : I < 2 ^ 24)
    (r19 : s.getReg .x19 = bv I) (r9 : s.getReg .x9 = bv 16384) :
    Reach o s (seq s epiA) [] ∧ At 5188 (seq s epiA) ∧
      ((seq s epiA).getReg .x27 = bv (I / 32768) ∧
        (seq s epiA).getReg .x28 = bv (32768 + 32 * (I / 32768)) ∧
        (seq s epiA).getReg .x1 = (s.getByte (bv (512 + I / 32768))).zeroExtend 64) ∧
      (∀ q, q ≠ .x1 → q ≠ .x27 → q ≠ .x28 → (seq s epiA).getReg q = s.getReg q) ∧
      (seq s epiA).mem = s.mem := by
  have e1 : bv I >>> 15 = bv (I / 32768) := by rw [bv_shr 15 (by omega)]; norm_num
  have e1b : bv (I / 32768) &&& 511#64 = bv (I / 32768) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_toNat (by omega), show (511#64 : BitVec 64).toNat = 511 by decide,
      Nat.and_two_pow_sub_one_eq_mod _ 9, Nat.mod_eq_of_lt (by omega)]
  have e2 : bv (I / 32768) <<< 5 = bv (I / 32768 * 32) := bv_shl 5 (by omega)
  have ok : linearOK s epiA := by sym [epiA, r19, r9, e1, e1b, e2, lui4]
  obtain ⟨R, A⟩ := straight (o := o) pc cEpiA ok
  refine ⟨R, A, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · sym [epiA, r19, r9, e1, e1b, e2, lui4]
    · sym [epiA, r19, r9, e1, e1b, e2, lui4]; congr 1; omega
    · sym [epiA, r19, r9, e1, e1b, e2, lui4]; rw [Nat.add_comm]
  · intro q h1 h27 h28
    have h1' := Ne.symm h1
    have h27' := Ne.symm h27
    have h28' := Ne.symm h28
    sym [epiA, h1, h27, h28, h1', h27', h28']
  · simp only [epiA, seq, List.foldl, execInstrBr]; rfl

theorem mem_of_bytes {s t : MachineState} {a b : Nat} (ala : a % 8 = 0) (alb : b % 8 = 0)
    (ha : a + 8 ≤ W64) (hb : b + 8 ≤ W64)
    (h : ∀ i < 8, t.getByte (bv (a + i)) = s.getByte (bv (b + i))) : t.getMem (bv a) = s.getMem (bv b) :=
  word_ext (fun i hi => by rw [← word_byte t ala hi ha, ← word_byte s alb hi hb]; exact h i hi)

theorem cmp_run {o : Oracle} {u : MachineState} {k Sl : Nat} (pc : At (5189 + 4 * k) u)
    (code : covers (5189 + 4 * k) (cmpBlk k) = true) (hk : k < 4)
    (r26 : u.getReg .x26 = bv 128) (r28 : u.getReg .x28 = bv Sl) (alS : Sl % 8 = 0)
    (hS : Sl + 32 ≤ 68719476736) :
    (∃ t, Reach o u t [] ∧ At 5313 t) ∨
    (∃ t, Reach o u t [] ∧ At (5189 + 4 * (k + 1)) t ∧
      u.getMem (bv (128 + 8 * k)) = u.getMem (bv (Sl + 8 * k)) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → t.getReg q = u.getReg q) ∧ (∀ a, t.getByte a = u.getByte a) ∧
      (∀ a, t.getMem a = u.getMem a)) := by
  obtain ⟨i0, c1⟩ := covers_at code
  obtain ⟨i1, c2⟩ := covers_at c1
  obtain ⟨i2, c3⟩ := covers_at c2
  obtain ⟨i3, -⟩ := covers_at c3
  have cl : covers (5189 + 4 * k) [.LD .x1 .x26 (BitVec.ofNat 12 (8 * k)), .LD .x2 .x28 (BitVec.ofNat 12 (8 * k))] = true := by
    simp [covers, i0, i1]
  have sk := se12 (8 * k) (by omega)
  have ok : linearOK u [.LD .x1 .x26 (BitVec.ofNat 12 (8 * k)), .LD .x2 .x28 (BitVec.ofNat 12 (8 * k))] := by
    sym [r26, r28, sk]
  obtain ⟨R1, A1⟩ := straight (o := o) pc cl ok
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = seq u [.LD .x1 .x26 (BitVec.ofNat 12 (8 * k)), .LD .x2 .x28 (BitVec.ofNat 12 (8 * k))] := ⟨_, rfl⟩
  rw [← hu1] at R1 A1
  have x1v : u1.getReg .x1 = u.getMem (bv (128 + 8 * k)) := by rw [hu1]; sym [r26, r28, sk]
  have x2v : u1.getReg .x2 = u.getMem (bv (Sl + 8 * k)) := by rw [hu1]; sym [r26, r28, sk]
  have g1 : ∀ q, q ≠ .x1 → q ≠ .x2 → u1.getReg q = u.getReg q := by
    intro q h1 h2
    have h1' := Ne.symm h1
    have h2' := Ne.symm h2
    rw [hu1]; sym [h1, h2, h1', h2']
  have m1 : u1.mem = u.mem := by rw [hu1]; simp only [seq, List.foldl, execInstrBr]; rfl
  have gm1 : ∀ a, u1.getMem a = u.getMem a := fun a => by unfold MachineState.getMem; rw [m1]
  have gb1 : ∀ a, u1.getByte a = u.getByte a := fun a => by
    unfold MachineState.getByte MachineState.getMem; rw [m1]
  have i2' : instr (5189 + 4 * k + 2) = some (.BEQ .x1 .x2 (BitVec.ofNat 13 (4 * 2))) := i2
  have A1' : At (5189 + 4 * k + 2) u1 := A1
  obtain ⟨u2, R2, A2, g2, m2, b2⟩ := beq_to (o := o) 2 A1' i2' (by norm_num) (by norm_num) (by omega)
  by_cases e : u1.getReg .x1 = u1.getReg .x2
  · rw [if_pos e] at A2
    right
    refine ⟨u2, R1.trans R2, by rw [show 5189 + 4 * (k + 1) = 5189 + 4 * k + 2 + 2 by ring]; exact A2,
      by rw [← x1v, ← x2v]; exact e, fun q h1 h2 => by rw [g2, g1 q h1 h2],
      fun a => by rw [b2, gb1], fun a => by rw [m2, gm1]⟩
  · rw [if_neg e] at A2
    left
    have i3' : instr (5192 + 4 * k) = some (.JAL .x0 (BitVec.ofNat 21 (4 * (5313 - (5192 + 4 * k))))) := by
      have := i3; rwa [show 5189 + 4 * k + 1 + 1 + 1 = 5192 + 4 * k by ring] at this
    obtain ⟨u3, R3, A3, -⟩ := jal_to (o := o) 5313 (by rw [show 5192 + 4 * k = 5189 + 4 * k + 2 + 1 by ring]; exact A2)
      i3' (by omega) (by norm_num)
    exact ⟨u3, (R1.trans R2).trans R3, A3⟩

theorem save_run {o : Oracle} {u : MachineState} {g : Nat} (pc : At 5206 u) (hg : g < 512)
    (r27 : u.getReg .x27 = bv g) (r28 : u.getReg .x28 = bv (32768 + 32 * g)) (r26 : u.getReg .x26 = bv 128) :
    ∃ t, Reach o u t [] ∧ At 5216 t ∧
      (∀ x < W64, t.getByte (bv x) =
        if 32768 + 32 * g ≤ x ∧ x < 32768 + 32 * g + 32 then u.getByte (bv (128 + (x - (32768 + 32 * g))))
        else if x = 512 + g then 1 else u.getByte (bv x)) ∧
      (∀ q, q ≠ .x1 → t.getReg q = u.getReg q) := by
  obtain ⟨cS, cC⟩ := (covers_append _ _ _).mp cSave
  have ok : linearOK u saveA := by sym [saveA, r27, getReg_x0']
  obtain ⟨R1, A1⟩ := straight (o := o) pc cS ok
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = seq u saveA := ⟨_, rfl⟩
  rw [← hu1] at R1 A1
  have y26 : u1.getReg .x26 = bv 128 := by rw [hu1]; sym [saveA, r27, getReg_x0', r26]
  have y28 : u1.getReg .x28 = bv (32768 + 32 * g) := by rw [hu1]; sym [saveA, r27, getReg_x0', r28]
  have yb : ∀ x < W64, u1.getByte (bv x) = if g + 512 = x then 1 else u.getByte (bv x) := by
    intro x hx
    rw [hu1]
    sym [saveA, r27, getReg_x0', byte_setByte, show BitVec.truncate 8 (bv 1) = (1 : BitVec 8) by decide]
    all_goals first | rfl | (split_ifs <;> first | rfl | omega)
  have gr1 : ∀ q, q ≠ .x1 → u1.getReg q = u.getReg q := by
    intro q h1; have h1' := Ne.symm h1; rw [hu1]; sym [saveA, h1, h1']
  have A1' : At 5208 u1 := A1
  obtain ⟨R2, A2, G2, B2⟩ := copy32_run (o := o) A1' cC (by decide) (by decide) y26 y28 (by norm_num)
    (by omega) (by norm_num) (by omega) (by omega)
  refine ⟨_, R1.trans R2, A2, ?_, fun q h1 => by rw [G2 q h1, gr1 q h1]⟩
  intro x hx
  rw [B2 x hx]
  split_ifs with h1 h2
  · rw [yb _ (by omega), if_neg (by omega)]
  · rw [yb x hx, if_pos (by omega)]
  · rw [yb x hx, if_neg (by omega)]

end C20C
