import CommitGolfCandidate.H21OpenLoop
import CommitGolfCandidate.H21CheckEntry

/-! # H21 opener postpass (words 12329..12388)

Reached from the one-byte guard's return (word 6677 jumps here) with the proof length `L` in `x11`: it computes
`m = holeCount L`, moves the last `2m` proof bytes into the holes of records `0..m-1`, writes the byte `m` after the
`n = L - 2m` remaining bytes, sets `x11 = n + 1` and HALTs. -/
namespace CommitGolfCandidate.H21
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.Layout2 (pc byte addr pc_next proofBase)
open TwoPermutationPrototype.GroupedOpening (openingImage)

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem pw12329 : (openingImage.code[12642]?).bind decodeInstruction = some (.base (.LUI .x6 1)) := rfl
theorem pw12330 : (openingImage.code[12643]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 0xedf)) := rfl
theorem pw12331 : (openingImage.code[12644]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 0)) := rfl
theorem pw12332 : (openingImage.code[12645]?).bind decodeInstruction = some (.base (.BLTU .x11 .x6 0x1c)) := rfl
theorem pw12333 : (openingImage.code[12646]?).bind decodeInstruction = some (.base (.SUB .x7 .x11 .x6)) := rfl
theorem pw12334 : (openingImage.code[12647]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 0x216)) := rfl
theorem pw12335 : (openingImage.code[12648]?).bind decodeInstruction = some (.base (.DIVU .x7 .x7 .x6)) := rfl
theorem pw12336 : (openingImage.code[12649]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 0x080)) := rfl
theorem pw12337 : (openingImage.code[12650]?).bind decodeInstruction = some (.base (.BGEU .x6 .x7 8)) := rfl
theorem pw12338 : (openingImage.code[12651]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 0x080)) := rfl
theorem pw12339 : (openingImage.code[12652]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 0x338)) := rfl
theorem pw12340 : (openingImage.code[12653]?).bind decodeInstruction = some (.base (.SLLI .x28 .x28 0x18)) := rfl
theorem pw12341 : (openingImage.code[12654]?).bind decodeInstruction = some (.base (.LUI .x29 1)) := rfl
theorem pw12342 : (openingImage.code[12655]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 0x060)) := rfl
theorem pw12343 : (openingImage.code[12656]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x29)) := rfl
theorem pw12344 : (openingImage.code[12657]?).bind decodeInstruction = some (.base (.ADD .x29 .x28 .x11)) := rfl
theorem pw12345 : (openingImage.code[12658]?).bind decodeInstruction = some (.base (.SLLI .x30 .x7 1)) := rfl
theorem pw12346 : (openingImage.code[12659]?).bind decodeInstruction = some (.base (.SUB .x29 .x29 .x30)) := rfl
theorem pw12347 : (openingImage.code[12660]?).bind decodeInstruction = some (.base (.ADDI .x8 .x29 0)) := rfl
theorem pw12348 : (openingImage.code[12661]?).bind decodeInstruction = some (.base (.SUB .x11 .x11 .x30)) := rfl
theorem pw12349 : (openingImage.code[12662]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 1)) := rfl
theorem pw12350 : (openingImage.code[12663]?).bind decodeInstruction = some (.base (.ADDI .x30 .x28 0x02e)) := rfl
theorem pw12351 : (openingImage.code[12664]?).bind decodeInstruction = some (.base (.ADDI .x31 .x0 0)) := rfl
theorem pw12352 : (openingImage.code[12665]?).bind decodeInstruction = some (.base (.BEQ .x7 .x0 0x084)) := rfl
theorem pw12385 : (openingImage.code[12698]?).bind decodeInstruction = some (.base (.SB .x8 .x7 0)) := rfl
theorem pw12386 : (openingImage.code[12699]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 1)) := rfl
theorem pw12387 : (openingImage.code[12700]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 0)) := rfl

theorem pd12332 : pc 12645 + signExtend13 0x1c = pc 12652 := by decide +kernel
theorem pd12337 : pc 12650 + signExtend13 8 = pc 12652 := by decide +kernel
theorem pd12352 : pc 12665 + signExtend13 0x084 = pc 12698 := by decide +kernel

theorem c3807 : ((((1 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64) + signExtend12 0xedf : Word) = addr 3807 := by
  decide +kernel
theorem cPB : ((0 + signExtend12 0x338) <<< (0x18 : BitVec 6).toNat +
    (((1 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64 + signExtend12 0x060) : Word) = addr proofBase := by
  decide +kernel

theorem addr_sub (a b : Nat) (h : b ≤ a) (ha : a < 2^64) : addr a - addr b = addr (a-b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addr, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2^64 by omega), Nat.mod_eq_of_lt (show a-b < 2^64 by omega)]
  omega

theorem addr_divu (a b : Nat) (hb : 0 < b) (ha : a < 2^64) (hb' : b < 2^64) : rv64_divu (addr a) (addr b) = addr (a/b) := by
  unfold rv64_divu
  have nz : (addr b == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb'] at this
    simp at this; omega
  rw [nz]
  simp only [Bool.false_eq_true, ite_false]
  apply BitVec.eq_of_toNat_eq
  simp only [addr, BitVec.toNat_udiv, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem trunc_addr (m : Nat) : ((addr m).truncate 8 : Byte) = BitVec.ofNat 8 m := by
  apply BitVec.eq_of_toNat_eq
  simp only [addr, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide)]

theorem omem_congr {f g : Nat → Byte} (h : ∀ q, f q = g q) (n j q : Nat) : omem f n j q = omem g n j q := by
  unfold omem; simp only [h]

/-- The postpass's effect: from the state `s` holding an `L`-byte proof, `t` holds `squeeze` of it. -/
def Squeezed (s t : MachineState) (L : Nat) : Prop :=
  t.getReg .x11 = addr (L - 2*holeCount L + 1) ∧
    ∀ q, q < 2^64 → byte t q = if q = proofBase + (L - 2*holeCount L) then BitVec.ofNat 8 (holeCount L)
      else omem (byte s) (L - 2*holeCount L) (holeCount L) q

/-- Postpass cycles: at most 1,054 when `L ≤ 72,692`. -/
def postCost (L : Nat) : Nat := 31 + 8*holeCount L - (if (L-3807)/534 ≤ 128 then 1 else 0)

theorem postpass (s : MachineState) (L : Nat) (here : s.pc = pc 12642) (len : s.getReg .x11 = addr L)
    (fitL : proofBase + L + 8 ≤ MEMORY_BYTES) :
    ∃ t steps c, (∀ surplus, execute openingImage (steps+surplus) s true = pure ⟨.success, t, c, 0⟩) ∧
      steps ≤ 1100 ∧ c ≤ postCost L ∧ Squeezed s t L := by
  unfold postCost Squeezed
  have memB : proofBase+L+8 ≤ MEMORY_BYTES := fitL
  have pBig : proofBase + L + 8 < 2^64 := by unfold MEMORY_BYTES at fitL; omega
  have hcle := hole_count_le L
  have room0 := hole_count_room L
  -- 12642 lui x6, 1 ; 12643 addi x6, x6, -289 ; 12644 addi x7, x0, 0
  obtain ⟨a1, ra1, pa1, ma1, rA1⟩ := atom_reg openingImage s 12642 (.LUI .x6 1) .x6
    (((1 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64) (by decide) here pw12329 rfl rfl rfl
  obtain ⟨a2, ra2, pa2, ma2, rA2⟩ := atom_reg openingImage a1 12643 (.ADDI .x6 .x6 0xedf) .x6
    (a1.getReg .x6 + signExtend12 0xedf) (by decide) pa1 pw12330 rfl rfl rfl
  obtain ⟨a3, ra3, pa3, ma3, rA3⟩ := atom_reg openingImage a2 12644 (.ADDI .x7 .x0 0) .x7
    (a2.getReg .x0 + signExtend12 0) (by decide) pa2 pw12331 rfl rfl rfl
  have a3_6 : a3.getReg .x6 = addr 3807 := by
    rw [rA3, if_neg (by decide), rA2, if_pos ⟨rfl, by decide⟩, rA1, if_pos ⟨rfl, by decide⟩]; exact c3807
  have a3_11 : a3.getReg .x11 = addr L := by
    rw [rA3, if_neg (by decide), rA2, if_neg (by decide), rA1, if_neg (by decide), len]
  -- 12645 bltu x11, x6 -> M0
  obtain ⟨b1, rb1, pb1, mb1, rB1⟩ := atom_bltu openingImage a3 12645 12652 .x11 .x6 _ (by decide) pa3 pw12332 pd12332
  rw [a3_11, a3_6, toNat_addr _ (by omega), toNat_addr _ (by decide)] at pb1
  -- reach M0 (12652) with x7 = holeCount L, x11 = L, memory unchanged
  obtain ⟨m0, n0, c0, R0, pm0, x7m0, x11m0, keep0, mem0, n0le, c0le⟩ : ∃ m0 n0 c0,
      (∀ bb, RunsB openingImage bb s m0 n0 c0) ∧ m0.pc = pc 12652 ∧ m0.getReg .x7 = addr (holeCount L) ∧
      m0.getReg .x11 = addr L ∧ (∀ r, r ≠ .x6 → r ≠ .x7 → m0.getReg r = s.getReg r) ∧ m0.mem = s.mem ∧
      n0 ≤ 10 ∧ c0 ≤ 13 - (if (L-3807)/534 ≤ 128 then 1 else 0) := by
    have frame3 : ∀ r, r ≠ .x6 → r ≠ .x7 → a3.getReg r = s.getReg r := by
      intro r h6 h7
      rw [rA3, if_neg (fun h => h7 h.1), rA2, if_neg (fun h => h6 h.1), rA1, if_neg (fun h => h6 h.1)]
    have mem3 : a3.mem = s.mem := by rw [ma3, ma2, ma1]
    by_cases short : L < 3807
    · rw [if_pos short] at pb1
      have hc : holeCount L = 0 := by unfold holeCount; rw [if_pos short]
      refine ⟨b1, _, _, fun bb => ((((ra1 bb).thenDo (ra2 bb)).thenDo (ra3 bb)).thenDo (rb1 bb)), pb1, ?_, ?_, ?_, ?_,
        by omega, ?_⟩
      · rw [rB1, rA3, if_pos ⟨rfl, by decide⟩, hc, x0z, se_00]
      · rw [rB1, a3_11]
      · intro r h6 h7; rw [rB1, frame3 r h6 h7]
      · rw [mb1, mem3]
      · simp only [instructionCycles]; split <;> omega
    · rw [if_neg short] at pb1
      obtain ⟨b2, rb2, pb2, mb2, rB2⟩ := atom_reg openingImage b1 12646 (.SUB .x7 .x11 .x6) .x7
        (b1.getReg .x11 - b1.getReg .x6) (by decide) pb1 pw12333 rfl rfl rfl
      obtain ⟨b3, rb3, pb3, mb3, rB3⟩ := atom_reg openingImage b2 12647 (.ADDI .x6 .x0 0x216) .x6
        (b2.getReg .x0 + signExtend12 0x216) (by decide) pb2 pw12334 rfl rfl rfl
      obtain ⟨b4, rb4, pb4, mb4, rB4⟩ := atom_reg openingImage b3 12648 (.DIVU .x7 .x7 .x6) .x7
        (rv64_divu (b3.getReg .x7) (b3.getReg .x6)) (by decide) pb3 pw12335 rfl rfl rfl
      obtain ⟨b5, rb5, pb5, mb5, rB5⟩ := atom_reg openingImage b4 12649 (.ADDI .x6 .x0 0x080) .x6
        (b4.getReg .x0 + signExtend12 0x080) (by decide) pb4 pw12336 rfl rfl rfl
      have b4_7 : b4.getReg .x7 = addr ((L-3807)/534) := by
        rw [rB4, if_pos ⟨rfl, by decide⟩, rB3, if_neg (by decide), rB3, if_pos ⟨rfl, by decide⟩, rB2, if_pos ⟨rfl, by decide⟩,
          rB1, rB1, a3_11, a3_6, addr_sub _ _ (by omega) (by omega), x0z, se_534, addr_divu _ _ (by decide) (by omega) (by decide)]
      have b5_7 : b5.getReg .x7 = addr ((L-3807)/534) := by rw [rB5, if_neg (by decide), b4_7]
      have b5_6 : b5.getReg .x6 = addr 128 := by rw [rB5, if_pos ⟨rfl, by decide⟩, x0z, se_128]
      obtain ⟨b6, rb6, pb6, mb6, rB6⟩ := atom_bgeu openingImage b5 12650 12652 .x6 .x7 _ (by decide) pb5 pw12337 pd12337
      rw [b5_6, b5_7, toNat_addr _ (by decide), toNat_addr _ (by omega)] at pb6
      have frame6 : ∀ r, r ≠ .x6 → r ≠ .x7 → b6.getReg r = s.getReg r := by
        intro r h6 h7
        rw [rB6, rB5, if_neg (fun h => h6 h.1), rB4, if_neg (fun h => h7 h.1), rB3, if_neg (fun h => h6 h.1), rB2,
          if_neg (fun h => h7 h.1), rB1, frame3 r h6 h7]
      have mem6 : b6.mem = s.mem := by rw [mb6, mb5, mb4, mb3, mb2, mb1, mem3]
      have b6_11 : b6.getReg .x11 = addr L := by rw [frame6 _ (by decide) (by decide), len]
      by_cases over : 128 < (L-3807)/534
      · rw [if_pos over] at pb6
        have hc : holeCount L = 128 := by unfold holeCount; rw [if_neg short]; omega
        obtain ⟨b7, rb7, pb7, mb7, rB7⟩ := atom_reg openingImage b6 12651 (.ADDI .x7 .x0 0x080) .x7
          (b6.getReg .x0 + signExtend12 0x080) (by decide) pb6 pw12338 rfl rfl rfl
        refine ⟨b7, _, _, fun bb => ((((((((((ra1 bb).thenDo (ra2 bb)).thenDo (ra3 bb)).thenDo (rb1 bb)).thenDo (rb2 bb)).thenDo
          (rb3 bb)).thenDo (rb4 bb)).thenDo (rb5 bb)).thenDo (rb6 bb)).thenDo (rb7 bb)), pb7, ?_, ?_, ?_, ?_, by omega, ?_⟩
        · rw [rB7, if_pos ⟨rfl, by decide⟩, hc, x0z, se_128]
        · rw [rB7, if_neg (by decide), b6_11]
        · intro r h6 h7; rw [rB7, if_neg (fun h => h7 h.1), frame6 r h6 h7]
        · rw [mb7, mem6]
        · rw [if_neg (by omega)]; simp only [instructionCycles]; omega
      · rw [if_neg over] at pb6
        have hc : holeCount L = (L-3807)/534 := by unfold holeCount; rw [if_neg short]; omega
        refine ⟨b6, _, _, fun bb => (((((((((ra1 bb).thenDo (ra2 bb)).thenDo (ra3 bb)).thenDo (rb1 bb)).thenDo (rb2 bb)).thenDo
          (rb3 bb)).thenDo (rb4 bb)).thenDo (rb5 bb)).thenDo (rb6 bb)), pb6, ?_, b6_11, frame6, mem6, by omega, ?_⟩
        · rw [rB6, b5_7, hc]
        · rw [if_pos (by omega)]; simp only [instructionCycles]; omega
  -- M0: 12339..12351, then 12665 beq x7, x0 -> DONE
  have hcRoom : 0 < holeCount L → 534*holeCount L + 3807 ≤ L := by
    intro h
    by_cases hs : L < 3807
    · simp [holeCount, hs] at h
    · unfold holeCount at h ⊢; rw [if_neg hs] at h ⊢; omega
  have m0B : ∀ q, byte m0 q = byte s q := fun q => byte_of_mem mem0 q
  obtain ⟨e1, re1, pe1, me1, rE1⟩ := atom_reg openingImage m0 12652 (.ADDI .x28 .x0 0x338) .x28
    (m0.getReg .x0 + signExtend12 0x338) (by decide) pm0 pw12339 rfl rfl rfl
  obtain ⟨e2, re2, pe2, me2, rE2⟩ := atom_reg openingImage e1 12653 (.SLLI .x28 .x28 0x18) .x28
    (e1.getReg .x28 <<< (0x18 : BitVec 6).toNat) (by decide) pe1 pw12340 rfl rfl rfl
  obtain ⟨e3, re3, pe3, me3, rE3⟩ := atom_reg openingImage e2 12654 (.LUI .x29 1) .x29
    (((1 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64) (by decide) pe2 pw12341 rfl rfl rfl
  obtain ⟨e4, re4, pe4, me4, rE4⟩ := atom_reg openingImage e3 12655 (.ADDI .x29 .x29 0x060) .x29
    (e3.getReg .x29 + signExtend12 0x060) (by decide) pe3 pw12342 rfl rfl rfl
  obtain ⟨e5, re5, pe5, me5, rE5⟩ := atom_reg openingImage e4 12656 (.ADD .x28 .x28 .x29) .x28
    (e4.getReg .x28 + e4.getReg .x29) (by decide) pe4 pw12343 rfl rfl rfl
  obtain ⟨e6, re6, pe6, me6, rE6⟩ := atom_reg openingImage e5 12657 (.ADD .x29 .x28 .x11) .x29
    (e5.getReg .x28 + e5.getReg .x11) (by decide) pe5 pw12344 rfl rfl rfl
  obtain ⟨e7, re7, pe7, me7, rE7⟩ := atom_reg openingImage e6 12658 (.SLLI .x30 .x7 1) .x30
    (e6.getReg .x7 <<< (1 : BitVec 6).toNat) (by decide) pe6 pw12345 rfl rfl rfl
  obtain ⟨e8, re8, pe8, me8, rE8⟩ := atom_reg openingImage e7 12659 (.SUB .x29 .x29 .x30) .x29
    (e7.getReg .x29 - e7.getReg .x30) (by decide) pe7 pw12346 rfl rfl rfl
  obtain ⟨e9, re9, pe9, me9, rE9⟩ := atom_reg openingImage e8 12660 (.ADDI .x8 .x29 0) .x8
    (e8.getReg .x29 + signExtend12 0) (by decide) pe8 pw12347 rfl rfl rfl
  obtain ⟨e10, re10, pe10, me10, rE10⟩ := atom_reg openingImage e9 12661 (.SUB .x11 .x11 .x30) .x11
    (e9.getReg .x11 - e9.getReg .x30) (by decide) pe9 pw12348 rfl rfl rfl
  obtain ⟨e11, re11, pe11, me11, rE11⟩ := atom_reg openingImage e10 12662 (.ADDI .x11 .x11 1) .x11
    (e10.getReg .x11 + signExtend12 1) (by decide) pe10 pw12349 rfl rfl rfl
  obtain ⟨e12, re12, pe12, me12, rE12⟩ := atom_reg openingImage e11 12663 (.ADDI .x30 .x28 0x02e) .x30
    (e11.getReg .x28 + signExtend12 0x02e) (by decide) pe11 pw12350 rfl rfl rfl
  obtain ⟨e13, re13, pe13, me13, rE13⟩ := atom_reg openingImage e12 12664 (.ADDI .x31 .x0 0) .x31
    (e12.getReg .x0 + signExtend12 0) (by decide) pe12 pw12351 rfl rfl rfl
  obtain ⟨u0, ru0, pu0, mu0, rU0⟩ := atom_beq openingImage e13 12665 12698 .x7 .x0 _ (by decide) pe13 pw12352 pd12352
  have regs : ∀ r, u0.getReg r = e13.getReg r := rU0
  have e5_28 : e5.getReg .x28 = addr proofBase := by
    simp (config := {decide := true}) only [rE5, rE4, rE3, rE2, rE1, ite_true, ite_false, x0z]; try exact cPB
  have e6_7 : e6.getReg .x7 = addr (holeCount L) := by
    simp (config := {decide := true}) only [rE6, rE5, rE4, rE3, rE2, rE1, ite_true, ite_false]; exact x7m0
  have e6_11 : e6.getReg .x11 = addr L := by
    simp (config := {decide := true}) only [rE6, rE5, rE4, rE3, rE2, rE1, ite_true, ite_false]; exact x11m0
  have e7_30 : e7.getReg .x30 = addr (holeCount L * 2) := by
    rw [rE7, if_pos ⟨rfl, by decide⟩, e6_7, shl_one]
  have e7_29 : e7.getReg .x29 = addr (proofBase + L) := by
    rw [rE7, if_neg (by decide), rE6, if_pos ⟨rfl, by decide⟩, e5_28, rE5, if_neg (by decide), rE4, if_neg (by decide),
      rE3, if_neg (by decide), rE2, if_neg (by decide), rE1, if_neg (by decide), x11m0, Layout2.addr_add]
  have e8_29 : e8.getReg .x29 = addr (proofBase + (L - 2*holeCount L)) := by
    rw [rE8, if_pos ⟨rfl, by decide⟩, e7_29, e7_30, addr_sub _ _ (by omega) (by omega)]
    congr 1; omega
  have u0_8 : u0.getReg .x8 = addr (proofBase + (L - 2*holeCount L)) := by
    rw [regs]; simp (config := {decide := true}) only [rE13, rE12, rE11, rE10, rE9, ite_true, ite_false]
    rw [e8_29, se0, Layout2.addr_add, Nat.add_zero]
  have u0_11 : u0.getReg .x11 = addr (L - 2*holeCount L + 1) := by
    rw [regs]; simp (config := {decide := true}) only [rE13, rE12, rE11, rE10, rE9, rE8, ite_true, ite_false]
    rw [e7_30, rE7, if_neg (by decide), e6_11, addr_sub _ _ (by omega) (by omega), se1, Layout2.addr_add]
    congr 1; omega
  have u0_7 : u0.getReg .x7 = addr (holeCount L) := by
    rw [regs]; simp (config := {decide := true}) only [rE13, rE12, rE11, rE10, rE9, rE8, rE7, ite_true, ite_false]; exact e6_7
  have u0_29 : u0.getReg .x29 = addr (proofBase + (L - 2*holeCount L) + 2*0) := by
    rw [regs]; simp (config := {decide := true}) only [rE13, rE12, rE11, rE10, rE9, ite_true, ite_false]; exact e8_29
  have u0_30 : u0.getReg .x30 = addr (proofBase + holeBase 0) := by
    rw [regs]; simp (config := {decide := true}) only [rE13, rE12, ite_true, ite_false]
    rw [rE11, if_neg (by decide), rE10, if_neg (by decide), rE9, if_neg (by decide), rE8, if_neg (by decide),
      rE7, if_neg (by decide), rE6, if_neg (by decide), e5_28, se_46, Layout2.addr_add]
    rfl
  have u0_31 : u0.getReg .x31 = addr 0 := by
    rw [regs]; simp (config := {decide := true}) only [rE13, ite_true, ite_false]; rw [x0z, se_00]
  have u0B : ∀ q, byte u0 q = byte s q := by
    intro q
    rw [byte_of_mem mu0, byte_of_mem me13, byte_of_mem me12, byte_of_mem me11, byte_of_mem me10, byte_of_mem me9,
      byte_of_mem me8, byte_of_mem me7, byte_of_mem me6, byte_of_mem me5, byte_of_mem me4, byte_of_mem me3,
      byte_of_mem me2, byte_of_mem me1, m0B]
  have mz : (u0.pc = if 0 = holeCount L then pc 12698 else pc (12666 + 8*(0%4))) := by
    rw [pu0, show e13.getReg .x7 = addr (holeCount L) by rw [← regs]; exact u0_7, x0z]
    by_cases m0' : holeCount L = 0
    · rw [m0', if_pos (show addr 0 = (0 : Word) from rfl), if_pos rfl]
    · rw [if_neg (fun h => m0' ((addr_eq_zero _ (by omega)).mp h)), if_neg (Ne.symm m0')]
  have start : OLoop u0 (L - 2*holeCount L) (holeCount L) 0 u0 :=
    ⟨mz, u0_29, u0_30, u0_31, fun _ _ _ _ _ => rfl, fun q _ => (omem_zero _ _ _).symm⟩
  obtain ⟨v, rv, hv⟩ := oloop_run u0 (L - 2*holeCount L) (holeCount L) u0 start u0_7 hcle
    (fun h => by have := hcRoom h; unfold holeBase; omega) (by omega)
  have pv : v.pc = pc 12698 := by rw [hv.pcAt, if_pos rfl]
  -- DONE: 12698 sb x7, 0(x8) ; 12699 addi x5, x0, 1 ; 12700 addi x10, x0, 0 ; 12701 ecall
  have v8 : v.getReg .x8 = addr (proofBase + (L - 2*holeCount L)) := by
    rw [hv.others _ (by decide) (by decide) (by decide) (by decide), u0_8]
  have v7 : v.getReg .x7 = addr (holeCount L) := by
    rw [hv.others _ (by decide) (by decide) (by decide) (by decide), u0_7]
  have v11 : v.getReg .x11 = addr (L - 2*holeCount L + 1) := by
    rw [hv.others _ (by decide) (by decide) (by decide) (by decide), u0_11]
  obtain ⟨f1, rf1, pf1, mf1, rF1⟩ := atom_sb openingImage v 12698 .x8 .x7 0 (proofBase + (L - 2*holeCount L)) (by decide)
    pv pw12385 (by rw [v8, se0, Layout2.addr_add, Nat.add_zero]) (by omega)
  obtain ⟨f2, rf2, pf2, mf2, rF2⟩ := atom_reg openingImage f1 12699 (.ADDI .x5 .x0 1) .x5
    (f1.getReg .x0 + signExtend12 1) (by decide) pf1 pw12386 rfl rfl rfl
  obtain ⟨f3, rf3, pf3, mf3, rF3⟩ := atom_reg openingImage f2 12700 (.ADDI .x10 .x0 0) .x10
    (f2.getReg .x0 + signExtend12 0) (by decide) pf2 pw12387 rfl rfl rfl
  have x5 : f3.getReg .x5 = 1#64 := by
    rw [rF3, if_neg (by decide), rF2, if_pos ⟨rfl, by decide⟩, x0z]; decide
  have x10 : f3.getReg .x10 = 0#64 := by
    rw [rF3, if_pos ⟨rfl, by decide⟩, x0z]; decide
  have halt : ∀ surplus, execute openingImage (1+surplus) f3 true = pure ⟨.success, f3, 1, 0⟩ := by
    have fetch := wide_image_fetch openingImage f3 12701 Instr.ECALL (by decide) pf3 (by rfl)
    intro fuel; rw [Nat.add_comm 1, execute, fetch]; simp [x5, x10]
  obtain ⟨N, C, R, hN, hC⟩ : ∃ N C, (∀ bb, RunsB openingImage bb s f3 N C) ∧ N = n0+17+8*holeCount L ∧
      C = c0+17+8*holeCount L := by
    refine ⟨_, _, fun bb => ((R0 bb).thenDo (re1 bb) |>.thenDo (re2 bb) |>.thenDo (re3 bb) |>.thenDo (re4 bb)
      |>.thenDo (re5 bb) |>.thenDo (re6 bb) |>.thenDo (re7 bb) |>.thenDo (re8 bb) |>.thenDo (re9 bb) |>.thenDo (re10 bb)
      |>.thenDo (re11 bb) |>.thenDo (re12 bb) |>.thenDo (re13 bb) |>.thenDo (ru0 bb) |>.thenDo (rv bb) |>.thenDo (rf1 bb)
      |>.thenDo (rf2 bb) |>.thenDo (rf3 bb)), ?_, ?_⟩
    · omega
    · simp only [instructionCycles]; omega
  have δle : (if (L-3807)/534 ≤ 128 then 1 else 0) ≤ 1 := by split <;> omega
  generalize (if (L-3807)/534 ≤ 128 then 1 else 0) = δ at *
  refine ⟨f3, N+1, C+1, ?_, by omega, by omega, ?_, ?_⟩
  · intro surplus
    rw [show N+1+surplus = N+(1+surplus) by omega, R true, halt]
    simp [Execution.charge]
  · rw [rF3, if_neg (by decide), rF2, if_neg (by decide), rF1, v11]
  · intro q hq
    rw [byte_of_mem mf3, byte_of_mem mf2, mf1 q hq, v7, trunc_addr, hv.bytes q hq, omem_congr u0B]

theorem list_ext_at (A B : List Byte) (hl : A.length = B.length) (h : ∀ a, a < A.length → at' A a = at' B a) : A = B := by
  apply List.ext_getElem hl
  intro a ha hb
  have e := h a ha
  unfold at' at e
  rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at e
  simpa using e

theorem at_read (s : MachineState) (L a : Nat) (h : a < L) :
    at' ((List.range L).map (fun j => s.getByte (BitVec.ofNat 64 (proofBase + j)))) a = byte s (proofBase + a) := by
  unfold at'
  rw [List.getElem?_eq_getElem (by simpa using h)]
  simp
  rfl

theorem sq_none (P : Proof) (n m a : Nat) (ho : holeOf a = none) : sqByte P n m a = at' P a := by
  unfold sqByte; rw [ho]
theorem sq_lt (P : Proof) (n m a u : Nat) (ho : holeOf a = some u) (lt : u < 2*m) : sqByte P n m a = at' P (n+u) := by
  unfold sqByte; rw [ho]; simp only; rw [if_pos lt]
theorem sq_ge (P : Proof) (n m a u : Nat) (ho : holeOf a = some u) (ge : ¬ u < 2*m) : sqByte P n m a = at' P a := by
  unfold sqByte; rw [ho]; simp only; rw [if_neg ge]

theorem omem_hit (base : Nat → Byte) (n m a u : Nat) (ha : a < n) (ho : holeOf a = some u) (lt : u < 2*m) :
    omem base n m (proofBase + a) = base (proofBase + n + u) := by
  unfold omem
  have e : proofBase + a - proofBase = a := Nat.add_sub_cancel_left _ _
  have hit : holeHit m (proofBase + a - proofBase) = true := by rw [e, hole_hit_iff]; exact ⟨u, ho, lt⟩
  have ix : holeIdx (proofBase + a - proofBase) = u := by unfold holeIdx; rw [e, ho, Option.getD_some]
  rw [if_pos ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ha _, hit⟩, ix]

theorem omem_miss (base : Nat → Byte) (n m a : Nat) (h : ∀ u, holeOf a = some u → ¬ u < 2*m) :
    omem base n m (proofBase + a) = base (proofBase + a) := by
  unfold omem
  have e : proofBase + a - proofBase = a := Nat.add_sub_cancel_left _ _
  have nh : holeHit m (proofBase + a - proofBase) = false := by
    rw [e]; unfold holeHit
    cases ho : holeOf a with
    | none => rfl
    | some u => simp only [decide_eq_false_iff_not]; exact h u ho
  rw [if_neg (fun x => by rw [nh] at x; exact Bool.false_ne_true x.2.2)]

/-- The opener's proof after the postpass is `squeeze` of the proof before it. -/
theorem squeezed_read (s t : MachineState) (L : Nat) (sq : Squeezed s t L) (fit : proofBase+L+8 < 2^64) :
    (List.range (L - 2*holeCount L + 1)).map (fun j => t.getByte (BitVec.ofNat 64 (proofBase + j))) =
      squeeze ((List.range L).map (fun j => s.getByte (BitVec.ofNat 64 (proofBase + j)))) := by
  let P := (List.range L).map (fun j => s.getByte (BitVec.ofNat 64 (proofBase + j)))
  have pl : P.length = L := by simp [P]
  have room := hole_count_room L
  apply list_ext_at
  · rw [squeeze_length, pl]; simp
  · intro a ha
    simp only [List.length_map, List.length_range] at ha
    rw [at_read t _ a ha, sq.2 _ (by omega)]
    by_cases last : a = L - 2*holeCount L
    · rw [if_pos (by omega)]
      have := at_squeeze_last P
      rw [pl] at this
      rw [last, this]
    · rw [if_neg (by omega)]
      have body := at_squeeze_body P a (by rw [pl]; omega)
      rw [pl] at body
      change _ = at' (squeeze P) a
      rw [body]
      cases ho : holeOf a with
      | none =>
        rw [sq_none _ _ _ _ ho, omem_miss _ _ _ _ (fun u h => by rw [ho] at h; cases h), at_read s _ _ (by omega)]
      | some u =>
        by_cases lt : u < 2*holeCount L
        · rw [sq_lt _ _ _ _ _ ho lt, omem_hit _ _ _ _ _ (by omega) ho lt, at_read s _ _ (by omega), Nat.add_assoc]
        · rw [sq_ge _ _ _ _ _ ho lt, omem_miss _ _ _ _ (fun u' h => by rw [ho] at h; cases h; exact lt),
            at_read s _ _ (by omega)]

end CommitGolfCandidate.H21
