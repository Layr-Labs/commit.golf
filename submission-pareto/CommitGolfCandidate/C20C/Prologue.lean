import CommitGolfCandidate.C20C.Ops
import CommitGolfCandidate.C20C.Level
set_option linter.deprecated false

/-! # C20-C. The graft record prologue (4398–4399 → 300–343 → 4438)

The leaf block of the grafted checker is the two-permutation leaf (`S3Leaf`):

    300 lui x4,1 ; x10 = v ; x11 = 200 ; x12 = x4 ; x13 = 1 ; 305 ecall   R1 = P(v[0..200)) -> 4096
    306 x1 = (x19 << 8) + 4096 + 56 ; sd x1,88(x4)                       ptr = 4152 + 256 i at 4184
    310 salt dwords 0(x15), 8(x15) -> 4192, 4200 ; x15 += 16
    315 11 x (ld x1,168+8j(x14) ; sd x1,200+8j(x4))                    v[168..256) -> 4296
    337 x10 = 4184 ; x12 = 4096 ; 339 ecall                             R2 = P(mem[4184..4384)) -> 4096
    340 x26 = 4096 ; x11 = 64 ; x13 = 0 ; 343 jal -> 4438
-/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def pEntry : List Instr := [.LD .x19 .x18 0]
def gA : List Instr :=
  [.LUI .x4 1, .ADDI .x10 .x14 0, .ADDI .x11 .x0 200, .ADDI .x12 .x4 0, .ADDI .x13 .x0 1]
def gB : List Instr :=
  [.SLLI .x1 .x19 8, .ADD .x1 .x1 .x4, .ADDI .x1 .x1 56, .SD .x4 .x1 88,
   .LD .x1 .x15 0, .SD .x4 .x1 96, .LD .x1 .x15 8, .SD .x4 .x1 104, .ADDI .x15 .x15 16]
def gPair (off : Nat) : List Instr :=
  [.LD .x1 .x14 (BitVec.ofNat 12 off), .SD .x4 .x1 (BitVec.ofNat 12 (off + 32))]
def gCopy : Nat → List Instr
  | 0 => []
  | n + 1 => gCopy n ++ gPair (168 + 8 * n)
def gC : List Instr := [.ADDI .x10 .x4 88, .ADDI .x12 .x4 0]
def gD : List Instr := [.ADDI .x26 .x4 0, .ADDI .x11 .x0 64, .ADDI .x13 .x0 0]

theorem pEntry_code : covers 4398 pEntry = true := by decide +kernel
theorem pEntryJmp_code : instr 4399 = some (.JAL .x0 (BitVec.ofNat 21 2080756)) := by decide +kernel
theorem gA_code : covers 300 gA = true := by decide +kernel
theorem gE1_code : covers 305 [.ECALL] = true := by decide +kernel
theorem gB_code : covers 306 gB = true := by decide +kernel
theorem gCopy_code : covers 315 (gCopy 11) = true := by decide +kernel
theorem gC_code : covers 337 gC = true := by decide +kernel
theorem gE2_code : covers 339 [.ECALL] = true := by decide +kernel
theorem gD_code : covers 340 gD = true := by decide +kernel
theorem gJmp_code : instr 343 = some (.JAL .x0 16380) := by decide +kernel

theorem pjal_ok (u : MachineState) (k : BitVec 21) :
    ordinaryStep u (.base (.JAL .x0 k)) = some (execInstrBr u (.JAL .x0 k)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]

theorem gCopy_length (n : Nat) : (gCopy n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [gCopy, List.length_append, ih, gPair, List.length_cons, List.length_nil]; ring

theorem pEntry_run {o : Oracle} {s : MachineState} {X I : Nat} (pc : At 4398 s)
    (r18 : s.getReg .x18 = bv X) (mI : s.getMem (bv X) = bv I)
    (alX : X % 8 = 0) (hX : X + 8 ≤ 68719476736) :
    Reach o s (seq s pEntry) [] ∧ At 4399 (seq s pEntry) ∧
      (seq s pEntry).getReg .x19 = bv I ∧
      (∀ q, q ≠ .x19 → (seq s pEntry).getReg q = s.getReg q) ∧
      (seq s pEntry).mem = s.mem := by
  have ok : linearOK s pEntry := by sym [pEntry, r18]
  obtain ⟨R, A⟩ := straight (o := o) pc pEntry_code ok
  refine ⟨R, A, ?_, ?_, ?_⟩
  · sym [pEntry, r18, mI]
  · intro q h19; have h19' := Ne.symm h19; sym [pEntry, h19, h19']
  · simp only [pEntry, seq, List.foldl, execInstrBr, mem_setReg]; rfl

theorem bv_add_nat (a b : Nat) : bv a + bv b = bv (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [bv, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [← Nat.add_mod]

theorem glui1_val : BitVec.signExtend 64 (BitVec.zeroExtend 32 1#20 <<< 12) = bv 4096 := by decide

theorem gA_run {o : Oracle} {s : MachineState} {p v : Nat} (pc : At p s)
    (code : covers p gA = true) (r14 : s.getReg .x14 = bv v) :
    Reach o s (seq s gA) [] ∧ At (p + 5) (seq s gA) ∧
      ((seq s gA).getReg .x4 = bv 4096 ∧ (seq s gA).getReg .x10 = bv v ∧
        (seq s gA).getReg .x11 = bv 200 ∧ (seq s gA).getReg .x12 = bv 4096 ∧
        (seq s gA).getReg .x13 = bv 1) ∧
      (∀ q, q ≠ .x4 → q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 → (seq s gA).getReg q = s.getReg q) ∧
      (seq s gA).mem = s.mem := by
  have ok : linearOK s gA := by sym [gA, r14, glui1_val, getReg_x0']
  obtain ⟨R, A⟩ := straight (o := o) pc code ok
  refine ⟨R, A, ?_, ?_, ?_⟩
  · sym [gA, r14, glui1_val, getReg_x0']
  · intro q h4 h10 h11 h12 h13
    have h4' := h4.symm; have h10' := h10.symm; have h11' := h11.symm; have h12' := h12.symm
    have h13' := h13.symm
    sym [gA, h4, h10, h11, h12, h13, h4', h10', h11', h12', h13']
  · simp only [gA, seq, List.foldl, execInstrBr, mem_setReg]; rfl

theorem gbv_shl8 {I : Nat} (hI : I < 2 ^ 24) : bv I <<< 8 = bv (I * 256) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_toNat (by omega), bv_toNat (by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by rw [two64]; omega)]

theorem gB_run {o : Oracle} {s : MachineState} {p A I : Nat} (pc : At p s)
    (code : covers p gB = true) (r4 : s.getReg .x4 = bv 4096) (r15 : s.getReg .x15 = bv A)
    (r19 : s.getReg .x19 = bv I) (hI : I < 2 ^ 24)
    (alA : A % 8 = 0) (hA : A + 16 ≤ 68719476736) (loA : 4208 ≤ A) :
    Reach o s (seq s gB) [] ∧ At (p + 9) (seq s gB) ∧
      ((seq s gB).getReg .x15 = bv (A + 16) ∧
        (seq s gB).getMem (bv 4184) = bv (4152 + 256 * I) ∧
        (seq s gB).getMem (bv 4192) = s.getMem (bv A) ∧
        (seq s gB).getMem (bv 4200) = s.getMem (bv (A + 8))) ∧
      (∀ q, q ≠ .x1 → q ≠ .x15 → (seq s gB).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ 4184 → a ≠ 4192 → a ≠ 4200 →
        (seq s gB).getMem (bv a) = s.getMem (bv a)) := by
  have e1 := gbv_shl8 hI
  have ok : linearOK s gB := by sym [gB, r4, r15, r19, e1]
  obtain ⟨R, Q⟩ := straight (o := o) pc code ok
  refine ⟨R, Q, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · sym [gB, r4, r15, r19, e1]
    · sym [gB, r4, r15, r19, e1]; congr 1; omega
    · sym [gB, r4, r15, r19, e1]
    · sym [gB, r4, r15, r19, e1]
  · intro q h1 h15
    have h1' := h1.symm; have h15' := h15.symm
    sym [gB, h1, h15, h1', h15']
  · intro a al ha n1 n2 n3
    sym [gB, r4, r15, r19, e1, n1, n2, n3]

theorem gPair_run {o : Oracle} {s : MachineState} {p v off : Nat} (pc : At p s)
    (code : covers p (gPair off) = true)
    (r14 : s.getReg .x14 = bv v) (r4 : s.getReg .x4 = bv 4096)
    (hoff : off < 256) (hoff8 : off % 8 = 0)
    (alv : v % 8 = 0) (hv : v + 256 ≤ 68719476736) :
    Reach o s (seq s (gPair off)) [] ∧ At (p + 2) (seq s (gPair off)) ∧
      (seq s (gPair off)).getMem (bv (4096 + off + 32)) = s.getMem (bv (v + off)) ∧
      (∀ q, q ≠ .x1 → (seq s (gPair off)).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ 4096 + off + 32 →
        (seq s (gPair off)).getMem (bv a) = s.getMem (bv a)) := by
  have se1 : BitVec.signExtend 64 (BitVec.ofNat 12 off) = bv off := se12 off (by omega)
  have se2 : BitVec.signExtend 64 (BitVec.ofNat 12 (off + 32)) = bv (off + 32) := se12 (off + 32) (by omega)
  have e2 : 4096 + (off + 32) = 4096 + off + 32 := by omega
  have ok : linearOK s (gPair off) := by
    sym [gPair, r14, r4, se1, se2, bv_add_nat, e2]
  obtain ⟨R, Q⟩ := straight (o := o) pc code ok
  refine ⟨R, Q, ?_, ?_, ?_⟩
  · sym [gPair, r14, r4, se1, se2, bv_add_nat, e2]
  · intro q h1; have h1' := h1.symm; sym [gPair, h1, h1']
  · intro a al ha ne
    sym [gPair, r14, r4, se1, se2, bv_add_nat, e2, ne]

/-- The 11-dword copy `v[168..256) → [4296, 4384)`, by induction on the number of pairs. -/
theorem gCopy_run {o : Oracle} {v : Nat} (alv : v % 8 = 0) (lov : 4384 ≤ v) (hv : v + 256 ≤ 68719476736) :
    ∀ (n : Nat) (s : MachineState) (p : Nat), n ≤ 11 → At p s → covers p (gCopy n) = true →
      s.getReg .x14 = bv v → s.getReg .x4 = bv 4096 →
      ∃ t, Reach o s t [] ∧ At (p + 2 * n) t ∧
        (∀ j, j < n → t.getMem (bv (4296 + 8 * j)) = s.getMem (bv (v + 168 + 8 * j))) ∧
        (∀ q, q ≠ .x1 → t.getReg q = s.getReg q) ∧
        (∀ a, a % 8 = 0 → a + 8 ≤ W64 → (a + 8 ≤ 4296 ∨ 4296 + 8 * n ≤ a) →
          t.getMem (bv a) = s.getMem (bv a)) := by
  intro n
  induction n with
  | zero =>
    intro s p _ pc _ _ _
    exact ⟨s, .refl s, by simpa using pc, fun j hj => absurd hj (by omega), fun _ _ => rfl,
      fun _ _ _ _ => rfl⟩
  | succ n ih =>
    intro s p hn pc code r14 r4
    have code' := code; unfold gCopy at code'
    obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp code'
    rw [gCopy_length] at c2
    obtain ⟨u, Ru, Au, Pu, Gu, Mu⟩ := ih s p (by omega) pc c1 r14 r4
    obtain ⟨R, Q, hnew, hrg, hm⟩ := gPair_run (o := o) (off := 168 + 8 * n) Au c2
      (by rw [Gu _ (by decide)]; exact r14) (by rw [Gu _ (by decide)]; exact r4)
      (by omega) (by omega) alv hv
    refine ⟨seq u (gPair (168 + 8 * n)), Ru.trans R, ?_, ?_,
      fun q hq => (hrg q hq).trans (Gu q hq), ?_⟩
    · rw [show p + 2 * (n + 1) = p + 2 * n + 2 by ring]; exact Q
    · intro j hj
      by_cases last : j = n
      · subst last
        rw [show 4296 + 8 * j = 4096 + (168 + 8 * j) + 32 by ring, hnew,
          show v + (168 + 8 * j) = v + 168 + 8 * j by ring,
          Mu _ (by omega) (by omega) (by omega)]
      · rw [hm _ (by omega) (by omega) (by omega), Pu j (by omega)]
    · intro a al ha out
      rw [hm a al ha (by omega), Mu a al ha (by omega)]

theorem gC_run {o : Oracle} {s : MachineState} {p : Nat} (pc : At p s)
    (code : covers p gC = true) (r4 : s.getReg .x4 = bv 4096) :
    Reach o s (seq s gC) [] ∧ At (p + 2) (seq s gC) ∧
      ((seq s gC).getReg .x10 = bv 4184 ∧ (seq s gC).getReg .x12 = bv 4096) ∧
      (∀ q, q ≠ .x10 → q ≠ .x12 → (seq s gC).getReg q = s.getReg q) ∧
      (seq s gC).mem = s.mem := by
  have ok : linearOK s gC := by sym [gC, r4]
  obtain ⟨R, A⟩ := straight (o := o) pc code ok
  refine ⟨R, A, ?_, ?_, ?_⟩
  · sym [gC, r4]
  · intro q h10 h12
    have h10' := h10.symm; have h12' := h12.symm
    sym [gC, h10, h12, h10', h12']
  · simp only [gC, seq, List.foldl, execInstrBr, mem_setReg]; rfl

theorem gD_run {o : Oracle} {s : MachineState} {p : Nat} (pc : At p s)
    (code : covers p gD = true) (r4 : s.getReg .x4 = bv 4096) :
    Reach o s (seq s gD) [] ∧ At (p + 3) (seq s gD) ∧
      ((seq s gD).getReg .x26 = bv 4096 ∧ (seq s gD).getReg .x11 = bv 64 ∧
        (seq s gD).getReg .x13 = bv 0) ∧
      (∀ q, q ≠ .x11 → q ≠ .x13 → q ≠ .x26 → (seq s gD).getReg q = s.getReg q) ∧
      (seq s gD).mem = s.mem := by
  have ok : linearOK s gD := by sym [gD, r4, getReg_x0']
  obtain ⟨R, A⟩ := straight (o := o) pc code ok
  refine ⟨R, A, ?_, ?_, ?_⟩
  · sym [gD, r4, getReg_x0']
  · intro q h11 h13 h26
    have h11' := h11.symm; have h13' := h13.symm; have h26' := h26.symm
    sym [gD, h11, h13, h26, h11', h13', h26']
  · simp only [gD, seq, List.foldl, execInstrBr, mem_setReg]; rfl

theorem nw_add (s : MachineState) (a m n : Nat) :
    nw s a (m + n) = nw s a m + 2 ^ (64 * m) * nw s (a + 8 * m) n := by
  induction m generalizing a with
  | zero => simp [nw]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, nw_succ, ih, nw_succ,
      show a + 8 + 8 * m = a + 8 * (m + 1) by ring]
    ring

/-- A run of words holding consecutive 64-bit digits of `X`, read as a number. -/
theorem nw_digits (s : MachineState) (d X : Nat) :
    ∀ n j, (∀ k, j ≤ k → k < j + n → (s.getMem (bv (d + 8 * k))).toNat = X / 2 ^ (64 * k) % 2 ^ 64) →
      nw s (d + 8 * j) n = X / 2 ^ (64 * j) % 2 ^ (64 * n) := by
  intro n
  induction n with
  | zero => intro j _; simp [nw, Nat.mod_one]
  | succ n ih =>
    intro j hw
    rw [nw_succ, hw j (by omega) (by omega), show d + 8 * j + 8 = d + 8 * (j + 1) by ring,
      ih (j + 1) (fun k h1 h2 => hw k (by omega) (by omega)),
      show 64 * (n + 1) = 64 + 64 * n by ring, Nat.pow_add, Nat.mod_mul, Nat.div_div_eq_div_mul,
      ← Nat.pow_add, show 64 * j + 64 = 64 * (j + 1) by ring]

/-- Same words at shifted addresses, same value. -/
theorem nw_move {s t : MachineState} {a b n : Nat}
    (h : ∀ j < n, t.getMem (bv (a + 8 * j)) = s.getMem (bv (b + 8 * j))) : nw t a n = nw s b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [nw_succ, nw_succ, show a = a + 8 * 0 by ring, show b = b + 8 * 0 by ring, h 0 (by omega)]
    congr 2
    apply ih
    intro j hj
    have := h (j + 1) (by omega)
    rw [show a + 8 * 0 + 8 + 8 * j = a + 8 * (j + 1) by ring, show b + 8 * 0 + 8 + 8 * j = b + 8 * (j + 1) by ring]
    exact this

end C20C
