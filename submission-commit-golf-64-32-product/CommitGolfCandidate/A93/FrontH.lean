import CommitGolfCandidate.A93.BorderEnd

/-! # ACC: P93 frontier reader entries with the written slot words (honest direction).
`front_part`/`front_full` of `C20C.FrontRead` (CHECK) re-proved with the slot contents exported. -/
namespace A93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C20C
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 2048

theorem front_partH (o : Oracle) {s : MachineState} {a A Q n : Nat} (big : 128 ≤ n)
    (pc : At (if n < 256 then 5254 else 5229) s)
    (r20 : s.getReg .x20 = bv a) (r27 : s.getReg .x27 = bv (16384 + 32 * n))
    (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64)) (hn5 : n < 1024)
    (aA : A % 8 = 0) (lA : 49152 ≤ A) (hA : A + 32 ≤ 68719476736)
    (lQ : 49152 * 8 ≤ Q) (hQ : 8 * (Q / 64) + 16 ≤ 68719476736) :
    ∃ t, Reach o s t [] ∧ At 5223 t ∧ t.getReg .x20 = bv (a + 2) ∧ t.getReg .x15 = bv (A + 24) ∧
      t.getReg .x22 = bv (8 * ((Q + remBits n) / 64)) ∧ t.getReg .x23 = bv ((Q + remBits n) % 64) ∧
      (∀ q, FKept q → t.getReg q = s.getReg q) ∧ w2Bound (nw t (16384 + 32 * n) 4) 46 ∧
      (∀ c, c % 8 = 0 → c + 8 ≤ W64 → (c + 8 ≤ 16384 + 32 * n ∨ 16384 + 32 * n + 32 ≤ c) →
        t.getMem (bv c) = s.getMem (bv c)) ∧
      t.getMem (bv (16384 + 32 * n)) = s.getMem (bv A) ∧ t.getMem (bv (16384 + 32 * n + 8)) = s.getMem (bv (A + 8)) ∧
      t.getMem (bv (16384 + 32 * n + 24)) = s.getMem (bv (A + 16)) ∧
      (t.getMem (bv (16384 + 32 * n + 16))).toNat =
        window2 (s.getMem (bv (8 * (Q / 64)))) (s.getMem (bv (8 * (Q / 64) + 8))) (Q % 64) (remBits n) := by
  have code := front_code n big
  rw [fieldPart, List.append_assoc, List.append_assoc] at code
  obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp code
  have hr : remBits n < 64 := by unfold remBits; split <;> (try split) <;> omega
  have hr1 : 1 ≤ remBits n := by unfold remBits; rw [if_neg (by omega)]; split <;> omega
  have hu : Q % 64 < 64 := Nat.mod_lt _ (by decide)
  obtain ⟨v, R2, A2, x⟩ := start_field o pc c1 r15 r22 r23 r27 hu hr
    (by omega) (by omega) aA lA hA (by omega) (by omega) (by omega)
  have mb : v.getMem (bv (8 * (Q / 64))) = s.getMem (bv (8 * (Q / 64))) :=
    x.mem _ (by omega) (by omega) (by omega)
  obtain ⟨w, R3, A3, y⟩ := field_end o A2 c2 (by rw [mb]; exact x.x1) x.x2 x.x3 x.x22 x.x23 x.x27 hu hr hr1
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨z, R4, A4, G4, M4⟩ := front_jump (n := n) o (by
    have : (if n < 256 then 5254 else 5229) + 11 + 11 = (if n < 256 then 5254 else 5229) + 22 := by omega
    rw [← this]; exact A3)
  have z20 : z.getReg .x20 = bv a := by
    rw [G4, y.regs _ (by unfold FPKept; decide), x.regs _ (by unfold FPKept; decide)]; exact r20
  obtain ⟨t, R5, A5, t20, G5, M5⟩ := front_latch o A4 z20
  have tw : ∀ c, t.getMem c = w.getMem c := fun c => by rw [M5, M4]
  have tr : ∀ q, q ≠ .x20 → t.getReg q = w.getReg q := fun q h => by rw [G5 q h, G4]
  refine ⟨t, R2.trans (R3.trans (R4.trans R5)), A5, t20, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tr _ (by decide), y.x15, x.x15]
  · rw [tr _ (by decide), y.x22]; congr 1; omega
  · rw [tr _ (by decide), y.x23]; congr 1; omega
  · rintro q ⟨k, h20, h26, h27⟩
    rw [tr q h20, y.regs q k, x.regs q k]
  · rw [w2Bound_nw4, tw, y.top]
    unfold window2
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by
      unfold remBits; rw [if_neg (by omega)]; split <;> omega))
  · intro c al hc out
    rw [tw, y.mem c al hc (by omega), x.mem c al hc (by omega)]
  · rw [tw, y.mem _ (by omega) (by omega) (by omega)]; exact x.mem0
  · rw [tw, y.mem _ (by omega) (by omega) (by omega)]; exact x.mem1
  · rw [tw, y.mem _ (by omega) (by omega) (by omega)]; exact x.mem2
  · have mb1 : v.getMem (bv (8 * (Q / 64) + 8)) = s.getMem (bv (8 * (Q / 64) + 8)) :=
      x.mem _ (by omega) (by omega) (by omega)
    rw [tw, y.top, mb, mb1]

theorem front_fullH (o : Oracle) {s : MachineState} {a A n : Nat}
    (pc : At 5278 s)
    (r20 : s.getReg .x20 = bv a) (r27 : s.getReg .x27 = bv (16384 + 32 * n))
    (r15 : s.getReg .x15 = bv A) (hn5 : n < 1024)
    (aA : A % 8 = 0) (lA : 49152 ≤ A) (hA : A + 32 ≤ 68719476736) :
    ∃ t, Reach o s t [] ∧ At 5223 t ∧ t.getReg .x20 = bv (a + 2) ∧ t.getReg .x15 = bv (A + 32) ∧
      (∀ q, q ≠ .x1 → q ≠ .x15 → q ≠ .x20 → t.getReg q = s.getReg q) ∧
      (∀ c, c % 8 = 0 → c + 8 ≤ W64 → (c + 8 ≤ 16384 + 32 * n ∨ 16384 + 32 * n + 32 ≤ c) →
        t.getMem (bv c) = s.getMem (bv c)) ∧
      (∀ m, m < 4 → t.getMem (bv (16384 + 32 * n + 8 * m)) = s.getMem (bv (A + 8 * m))) := by
  have code : covers 5278 copyCode = true := by decide +kernel
  obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp code
  obtain ⟨R1, A1, G1, B1⟩ := copy32_run (o := o) pc c1 (by decide) (by decide) r15 r27 aA (by omega)
    hA (by omega) (Or.inr (by omega))
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = seq s (copy32 .x15 .x27) := ⟨_, rfl⟩
  rw [← hs1] at R1 A1 G1 B1
  have y15 : s1.getReg .x15 = bv A := by rw [G1 _ (by decide)]; exact r15
  have y20 : s1.getReg .x20 = bv a := by rw [G1 _ (by decide)]; exact r20
  let tl : List Instr := [.ADDI .x15 .x15 32, .ADDI .x20 .x20 2]
  obtain ⟨R2, A2⟩ := straight (o := o) A1 (show covers (5278 + 8) tl = true from c2) (by sym [tl])
  have op : instr 5288 = some (.JAL .x0 (BitVec.ofNat 21 (2097152 - 4 * (5288 - 5223)))) := by
    decide +kernel
  obtain ⟨t, R3, A3, G3, M3, _⟩ := jal_back (o := o) 5223 A2 op (by decide) (by decide)
  have tm : ∀ c, t.getMem c = s1.getMem c := fun c => by rw [M3]; rfl
  refine ⟨t, R1.trans (R2.trans R3), A3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [G3]; sym [tl, y20]
  · rw [G3]; sym [tl, y15]
  · intro q h1 h15 h20
    have a15 := Ne.symm h15
    have a20 := Ne.symm h20
    rw [G3, ← G1 q h1]; sym [tl, h15, h20, a15, a20]
  · intro c al hc out
    rw [tm]
    apply word_of_bytes al hc
    intro y lo hi
    rw [B1 y (by omega), if_neg (by omega)]
  · intro m hm
    rw [tm]
    apply mem_of_bytes (by omega) (by omega) (by omega) (by omega)
    intro i hi
    rw [B1 _ (by omega), if_pos (by omega)]
    rw [show A + (16384 + 32 * n + 8 * m + i - (16384 + 32 * n)) = A + 8 * m + i by omega]

end A93
