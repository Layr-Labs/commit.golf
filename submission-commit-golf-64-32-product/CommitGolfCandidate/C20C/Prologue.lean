import CommitGolfCandidate.C20C.Ops
import CommitGolfCandidate.C20C.Level
set_option linter.deprecated false

/-! # C20-C. The Win #2 record prologue (4398–4399 → 300–301 → even 302–333 | odd 340–405 → 4438) -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def pEntry : List Instr := [.LD .x19 .x18 0]
def pEven1 : List Instr :=
  [.ADDI .x10 .x14 0, .ADDI .x11 .x0 64, .ADDI .x12 .x14 32, .ADDI .x13 .x0 0]
def pEven2 : List Instr := [.ADDI .x10 .x14 192, .ADDI .x12 .x10 0]
def pEven3 : List Instr :=
  [.SRLI .x1 .x19 12, .SH .x14 .x1 54, .SRLI .x1 .x19 1, .ADDI .x2 .x0 416,
   .MUL .x1 .x1 .x2, .SH .x14 .x1 214,
   .LD .x1 .x15 0, .SD .x14 .x1 224, .LD .x1 .x15 8, .SD .x14 .x1 232, .ADDI .x15 .x15 16,
   .ADDI .x10 .x14 40, .ADDI .x11 .x0 200, .ADDI .x12 .x0 128, .ADDI .x13 .x0 1]
def pEven4 : List Instr :=
  [.LD .x3 .x0 296, .LD .x1 .x14 32, .XOR .x3 .x3 .x1, .SD .x0 .x3 328,
   .ADDI .x26 .x0 304, .ADDI .x11 .x0 64, .ADDI .x13 .x0 0]

def pEvenA : List Instr := pEven1 ++ [.ECALL] ++ pEven2 ++ [.ECALL]
def pEvenB : List Instr := pEven3 ++ [.ECALL] ++ pEven4

def pOddSalt : List Instr :=
  [.LUI .x4 1, .LD .x1 .x15 0, .SD .x4 .x1 0, .LD .x1 .x15 8, .SD .x4 .x1 8, .ADDI .x15 .x15 16]
def pOddCopyPair (off : Nat) : List Instr :=
  [.LD .x1 .x14 (BitVec.ofNat 12 off), .SD .x4 .x1 (BitVec.ofNat 12 (off + 16))]
def pOddCopy1 : List Instr :=
  pOddCopyPair 0 ++ pOddCopyPair 8 ++ pOddCopyPair 16 ++ pOddCopyPair 24 ++
  pOddCopyPair 32 ++ pOddCopyPair 40 ++ pOddCopyPair 48 ++ pOddCopyPair 56
def pOddCopy2 : List Instr :=
  pOddCopyPair 64 ++ pOddCopyPair 72 ++ pOddCopyPair 80 ++ pOddCopyPair 88 ++
  pOddCopyPair 96 ++ pOddCopyPair 104 ++ pOddCopyPair 112 ++ pOddCopyPair 120
def pOdd1 : List Instr :=
  [.ADDI .x10 .x14 128, .ADDI .x11 .x0 64, .ADDI .x12 .x4 144, .ADDI .x13 .x0 0]
def pOdd2 : List Instr := [.ADDI .x10 .x14 192, .ADDI .x12 .x4 176]
def pOdd3 : List Instr :=
  [.SRLI .x1 .x19 12, .SH .x4 .x1 166, .SRLI .x1 .x19 1, .ADDI .x2 .x0 416,
   .MUL .x1 .x1 .x2, .ADDI .x1 .x1 216, .SH .x4 .x1 198,
   .ADDI .x10 .x4 0, .ADDI .x11 .x0 200, .ADDI .x12 .x0 128, .ADDI .x13 .x0 1]
def pOdd4 : List Instr :=
  [.LD .x3 .x0 152, .LD .x1 .x4 200, .XOR .x3 .x3 .x1, .SD .x0 .x3 120,
   .ADDI .x26 .x0 120, .ADDI .x11 .x0 64, .ADDI .x13 .x0 0]

def pOddA : List Instr := pOddSalt ++ pOddCopy1 ++ pOddCopy2 ++ pOdd1 ++ [.ECALL] ++ pOdd2 ++ [.ECALL]
def pOddB : List Instr := pOdd3 ++ [.ECALL] ++ pOdd4

theorem pEntry_code : covers 4398 pEntry = true := by decide +kernel
theorem pEntryJmp_code : instr 4399 = some (.JAL .x0 (BitVec.ofNat 21 2080756)) := by decide +kernel
theorem dispAnd_code : instr 300 = some (.ANDI .x1 .x19 1) := by decide +kernel
theorem dispBne_code : instr 301 = some (.BNE .x1 .x0 156) := by decide +kernel
theorem pEvenA_code : covers 302 pEvenA = true := by decide +kernel
theorem pEvenB_code : covers 310 pEvenB = true := by decide +kernel
theorem pEvenJmp_code : instr 333 = some (.JAL .x0 16420) := by decide +kernel
theorem pOddA_code : covers 340 pOddA = true := by decide +kernel
theorem pOddB_code : covers 386 pOddB = true := by decide +kernel
theorem pOddJmp_code : instr 405 = some (.JAL .x0 16132) := by decide +kernel

theorem pjal_ok (u : MachineState) (k : BitVec 21) :
    ordinaryStep u (.base (.JAL .x0 k)) = some (execInstrBr u (.JAL .x0 k)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]

theorem pbne_ok (u : MachineState) (a b : Reg) (k : BitVec 13) :
    ordinaryStep u (.base (.BNE a b k)) = some (execInstrBr u (.BNE a b k)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]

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

theorem pEven1_run {o : Oracle} {s : MachineState} {p v : Nat} (pc : At p s)
    (code : covers p pEven1 = true) (r14 : s.getReg .x14 = bv v) :
    Reach o s (seq s pEven1) [] ∧ At (p + 4) (seq s pEven1) ∧
      ((seq s pEven1).getReg .x10 = bv v ∧ (seq s pEven1).getReg .x11 = bv 64 ∧
        (seq s pEven1).getReg .x12 = bv (v + 32) ∧ (seq s pEven1).getReg .x13 = bv 0) ∧
      (∀ q, q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 → (seq s pEven1).getReg q = s.getReg q) ∧
      (seq s pEven1).mem = s.mem := by
  have ok : linearOK s pEven1 := by sym [pEven1, r14, getReg_x0']
  obtain ⟨R, A⟩ := straight (o := o) pc code ok
  refine ⟨R, A, ?_, ?_, ?_⟩
  · sym [pEven1, r14, getReg_x0']
  · intro q h10 h11 h12 h13
    have h10' := h10.symm; have h11' := h11.symm; have h12' := h12.symm; have h13' := h13.symm
    sym [pEven1, h10, h11, h12, h13, h10', h11', h12', h13']
  · simp only [pEven1, seq, List.foldl, execInstrBr, mem_setReg]; rfl

theorem pEven2_run {o : Oracle} {s : MachineState} {p v : Nat} (pc : At p s)
    (code : covers p pEven2 = true) (r14 : s.getReg .x14 = bv v) :
    Reach o s (seq s pEven2) [] ∧ At (p + 2) (seq s pEven2) ∧
      ((seq s pEven2).getReg .x10 = bv (v + 192) ∧ (seq s pEven2).getReg .x12 = bv (v + 192)) ∧
      (∀ q, q ≠ .x10 → q ≠ .x12 → (seq s pEven2).getReg q = s.getReg q) ∧
      (seq s pEven2).mem = s.mem := by
  have ok : linearOK s pEven2 := by sym [pEven2, r14]
  obtain ⟨R, A⟩ := straight (o := o) pc code ok
  refine ⟨R, A, ?_, ?_, ?_⟩
  · sym [pEven2, r14]
  · intro q h10 h12
    have h10' := h10.symm; have h12' := h12.symm
    sym [pEven2, h10, h12, h10', h12']
  · simp only [pEven2, seq, List.foldl, execInstrBr, mem_setReg]; rfl

theorem pEven3_run {o : Oracle} {s : MachineState} {p v A I : Nat} (pc : At p s)
    (code : covers p pEven3 = true) (r14 : s.getReg .x14 = bv v) (r15 : s.getReg .x15 = bv A)
    (r19 : s.getReg .x19 = bv I) (hI : I < 2 ^ 24)
    (alv : v % 8 = 0) (hv : v + 256 ≤ 68719476736)
    (alA : A % 8 = 0) (hA : A + 16 ≤ 68719476736) (hvA : v + 256 ≤ A) :
    Reach o s (seq s pEven3) [] ∧ At (p + 15) (seq s pEven3) ∧
      ((seq s pEven3).getReg .x15 = bv (A + 16) ∧
        (seq s pEven3).getReg .x10 = bv (v + 40) ∧ (seq s pEven3).getReg .x11 = bv 200 ∧
        (seq s pEven3).getReg .x12 = bv 128 ∧ (seq s pEven3).getReg .x13 = bv 1 ∧
        (seq s pEven3).getMem (bv (v + 48)) =
          replaceHalfword (s.getMem (bv (v + 48))) 3 ((bv (I / 4096)).truncate 16) ∧
        (seq s pEven3).getMem (bv (v + 208)) =
          replaceHalfword (s.getMem (bv (v + 208))) 3 ((bv (I / 2 * 416)).truncate 16) ∧
        (seq s pEven3).getMem (bv (v + 224)) = s.getMem (bv A) ∧
        (seq s pEven3).getMem (bv (v + 232)) = s.getMem (bv (A + 8))) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 → q ≠ .x15 →
        (seq s pEven3).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ v + 48 → a ≠ v + 208 → a ≠ v + 224 → a ≠ v + 232 →
        (seq s pEven3).getMem (bv a) = s.getMem (bv a)) := by
  have ok : linearOK s pEven3 := by
    sym [pEven3, r14, r15, r19, getReg_x0', bv_shr, bv_mul]
  obtain ⟨R, Q⟩ := straight (o := o) pc code ok
  refine ⟨R, Q, ?_, ?_, ?_⟩
  · sym [pEven3, r14, r15, r19, getReg_x0', bv_shr, bv_mul,
      getMem_setHalfword_ne, getMem_setHalfword_hi, Nat.reducePow, Nat.pow_one]
  · intro q h1 h2 h10 h11 h12 h13 h15
    have h1' := h1.symm; have h2' := h2.symm; have h10' := h10.symm; have h11' := h11.symm
    have h12' := h12.symm; have h13' := h13.symm; have h15' := h15.symm
    sym [pEven3, h1, h2, h10, h11, h12, h13, h15, h1', h2', h10', h11', h12', h13', h15']
  · intro a al ha n56 n216 n224 n232
    sym [pEven3, r14, r15, r19, getReg_x0', bv_shr, bv_mul,
      getMem_setHalfword_ne, getMem_setHalfword_hi, Nat.reducePow, Nat.pow_one]

theorem pEven4_run {o : Oracle} {s : MachineState} {p v : Nat} (pc : At p s)
    (code : covers p pEven4 = true) (r14 : s.getReg .x14 = bv v)
    (alv : v % 8 = 0) (hv : v + 256 ≤ 68719476736) :
    Reach o s (seq s pEven4) [] ∧ At (p + 7) (seq s pEven4) ∧
      ((seq s pEven4).getReg .x26 = bv 304 ∧
        (seq s pEven4).getReg .x11 = bv 64 ∧ (seq s pEven4).getReg .x13 = bv 0 ∧
        (seq s pEven4).getMem (bv 328) = s.getMem (bv 296) ^^^ s.getMem (bv (v + 32))) ∧
      (∀ q, q ≠ .x1 → q ≠ .x3 → q ≠ .x11 → q ≠ .x13 → q ≠ .x26 →
        (seq s pEven4).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ 328 →
        (seq s pEven4).getMem (bv a) = s.getMem (bv a)) := by
  have ok : linearOK s pEven4 := by sym [pEven4, r14, getReg_x0']
  obtain ⟨R, Q⟩ := straight (o := o) pc code ok
  refine ⟨R, Q, ?_, ?_, ?_⟩
  · sym [pEven4, r14, getReg_x0']
  · intro q h1 h3 h11 h13 h26
    have h1' := h1.symm; have h3' := h3.symm; have h11' := h11.symm
    have h13' := h13.symm; have h26' := h26.symm
    sym [pEven4, h1, h3, h11, h13, h26, h1', h3', h11', h13', h26']
  · intro a al ha ne
    sym [pEven4, r14, getReg_x0', ne]

theorem lui1_val : BitVec.signExtend 64 (BitVec.zeroExtend 32 1#20 <<< 12) = bv 4096 := by decide

theorem bv_add_nat (a b : Nat) : bv a + bv b = bv (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [bv, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [← Nat.add_mod]

theorem pOddSalt_run {o : Oracle} {s : MachineState} {p A : Nat} (pc : At p s)
    (code : covers p pOddSalt = true) (r15 : s.getReg .x15 = bv A)
    (alA : A % 8 = 0) (hA : A + 16 ≤ 68719476736) (hAS : A + 16 ≤ 4096 ∨ 4304 ≤ A) :
    Reach o s (seq s pOddSalt) [] ∧ At (p + 6) (seq s pOddSalt) ∧
      ((seq s pOddSalt).getReg .x4 = bv 4096 ∧
        (seq s pOddSalt).getReg .x15 = bv (A + 16) ∧
        (seq s pOddSalt).getMem (bv 4096) = s.getMem (bv A) ∧
        (seq s pOddSalt).getMem (bv 4104) = s.getMem (bv (A + 8))) ∧
      (∀ q, q ≠ .x1 → q ≠ .x4 → q ≠ .x15 → (seq s pOddSalt).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ 4096 → a ≠ 4104 →
        (seq s pOddSalt).getMem (bv a) = s.getMem (bv a)) := by
  have ok : linearOK s pOddSalt := by sym [pOddSalt, r15, lui1_val]
  obtain ⟨R, Q⟩ := straight (o := o) pc code ok
  refine ⟨R, Q, ?_, ?_, ?_⟩
  · sym [pOddSalt, r15, lui1_val]
  · intro q h1 h4 h15
    have h1' := h1.symm; have h4' := h4.symm; have h15' := h15.symm
    sym [pOddSalt, h1, h4, h15, h1', h4', h15']
  · intro a al ha n0 n8
    sym [pOddSalt, r15, lui1_val, n0, n8]

theorem pOddCopyPair_run {o : Oracle} {s : MachineState} {p v off : Nat} (pc : At p s)
    (code : covers p (pOddCopyPair off) = true)
    (r14 : s.getReg .x14 = bv v) (r4 : s.getReg .x4 = bv 4096)
    (hoff : off < 128) (hoff8 : off % 8 = 0)
    (alv : v % 8 = 0) (hv : v + 256 ≤ 68719476736) (hvS : v + 256 ≤ 4096 ∨ 4304 ≤ v) :
    Reach o s (seq s (pOddCopyPair off)) [] ∧ At (p + 2) (seq s (pOddCopyPair off)) ∧
      (seq s (pOddCopyPair off)).getMem (bv (4096 + off + 16)) = s.getMem (bv (v + off)) ∧
      (∀ q, q ≠ .x1 → (seq s (pOddCopyPair off)).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ 4096 + off + 16 →
        (seq s (pOddCopyPair off)).getMem (bv a) = s.getMem (bv a)) := by
  have se1 : BitVec.signExtend 64 (BitVec.ofNat 12 off) = bv off := se12 off (by omega)
  have se2 : BitVec.signExtend 64 (BitVec.ofNat 12 (off + 16)) = bv (off + 16) := se12 (off + 16) (by omega)
  have e2 : 4096 + (off + 16) = 4096 + off + 16 := by omega
  have ok : linearOK s (pOddCopyPair off) := by
    sym [pOddCopyPair, r14, r4, se1, se2, bv_add_nat, e2]
  obtain ⟨R, Q⟩ := straight (o := o) pc code ok
  refine ⟨R, Q, ?_, ?_, ?_⟩
  · sym [pOddCopyPair, r14, r4, se1, se2, bv_add_nat, e2]
  · intro q h1; have h1' := h1.symm; sym [pOddCopyPair, h1, h1']
  · intro a al ha ne
    sym [pOddCopyPair, r14, r4, se1, se2, bv_add_nat, e2, ne]

theorem pOddCopy16_run {o : Oracle} {s : MachineState} {p v : Nat} (pc : At p s)
    (c1 : covers p pOddCopy1 = true) (c2 : covers (p + 16) pOddCopy2 = true)
    (r14 : s.getReg .x14 = bv v) (r4 : s.getReg .x4 = bv 4096)
    (alv : v % 8 = 0) (hv : v + 256 ≤ 68719476736) (hvS : v + 256 ≤ 4096 ∨ 4304 ≤ v) :
    ∃ t, Reach o s t [] ∧ At (p + 32) t ∧
      (∀ j, j < 16 → t.getMem (bv (4112 + 8 * j)) = s.getMem (bv (v + 8 * j))) ∧
      (∀ q, q ≠ .x1 → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → (a + 8 ≤ 4112 ∨ 4240 ≤ a) →
        t.getMem (bv a) = s.getMem (bv a)) := by
  have step : ∀ (u : MachineState) (q off : Nat), At q u → covers q (pOddCopyPair off) = true →
      u.getReg .x14 = bv v → u.getReg .x4 = bv 4096 → off < 128 → off % 8 = 0 →
      (∀ j, j < off / 8 → u.getMem (bv (4112 + 8 * j)) = s.getMem (bv (v + 8 * j))) →
      (∀ r, r ≠ .x1 → u.getReg r = s.getReg r) →
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → (a + 8 ≤ 4112 ∨ 4240 ≤ a) → u.getMem (bv a) = s.getMem (bv a)) →
      ∃ w, Reach o u w [] ∧ At (q + 2) w ∧
        (∀ j, j < off / 8 + 1 → w.getMem (bv (4112 + 8 * j)) = s.getMem (bv (v + 8 * j))) ∧
        (∀ r, r ≠ .x1 → w.getReg r = s.getReg r) ∧
        (∀ a, a % 8 = 0 → a + 8 ≤ W64 → (a + 8 ≤ 4112 ∨ 4240 ≤ a) → w.getMem (bv a) = s.getMem (bv a)) := by
    intro u q off hq hc h14 h4 ho ho8 hprev hgr hmem
    obtain ⟨R, Q, hnew, hrg, hm⟩ := pOddCopyPair_run (o := o) hq hc h14 h4 ho ho8 alv hv hvS
    refine ⟨seq u (pOddCopyPair off), R, Q, ?_, fun r hr => (hrg r hr).trans (hgr r hr),
      fun a al ha out => (hm a al ha (by omega)).trans (hmem a al ha out)⟩
    intro j hj
    by_cases last : j = off / 8
    · subst last
      have e1 : 4112 + 8 * (off / 8) = 4096 + off + 16 := by omega
      have e2 : v + 8 * (off / 8) = v + off := by omega
      rw [e1, e2, hnew, hmem (v + off) (by omega) (by omega) (by omega)]
    · rw [hm _ (by omega) (by omega) (by omega), hprev j (by omega)]
  have lp : ∀ (cp : List Instr) (off : Nat), cp = pOddCopyPair off →
      cp.length = 2 := fun _ _ h => by subst h; rfl
  have c1' := c1; unfold pOddCopy1 at c1'
  repeat rw [covers_append] at c1'
  obtain ⟨⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩ := c1'
  simp only [List.length_append, lp _ _ rfl, Nat.reduceAdd] at k1 k2 k3 k4 k5 k6 k7
  have c2' := c2; unfold pOddCopy2 at c2'
  repeat rw [covers_append] at c2'
  obtain ⟨⟨⟨⟨⟨⟨⟨k8, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩, k14⟩, k15⟩ := c2'
  simp only [List.length_append, lp _ _ rfl, Nat.reduceAdd] at k9 k10 k11 k12 k13 k14 k15
  obtain ⟨u0, R0, Q0, P0, G0, M0⟩ := step s p 0 pc k0 r14 r4 (by decide) (by decide) (fun _ h => absurd h (by omega)) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  obtain ⟨u1, R1, Q1, P1, G1, M1⟩ := step u0 (p+2) 8 Q0 k1 (by rw [G0 _ (by decide)]; exact r14) (by rw [G0 _ (by decide)]; exact r4) (by decide) (by decide) P0 G0 M0
  obtain ⟨u2, R2, Q2, P2, G2, M2⟩ := step u1 (p+4) 16 Q1 k2 (by rw [G1 _ (by decide)]; exact r14) (by rw [G1 _ (by decide)]; exact r4) (by decide) (by decide) P1 G1 M1
  obtain ⟨u3, R3, Q3, P3, G3, M3⟩ := step u2 (p+6) 24 Q2 k3 (by rw [G2 _ (by decide)]; exact r14) (by rw [G2 _ (by decide)]; exact r4) (by decide) (by decide) P2 G2 M2
  obtain ⟨u4, R4, Q4, P4, G4, M4⟩ := step u3 (p+8) 32 Q3 k4 (by rw [G3 _ (by decide)]; exact r14) (by rw [G3 _ (by decide)]; exact r4) (by decide) (by decide) P3 G3 M3
  obtain ⟨u5, R5, Q5, P5, G5, M5⟩ := step u4 (p+10) 40 Q4 k5 (by rw [G4 _ (by decide)]; exact r14) (by rw [G4 _ (by decide)]; exact r4) (by decide) (by decide) P4 G4 M4
  obtain ⟨u6, R6, Q6, P6, G6, M6⟩ := step u5 (p+12) 48 Q5 k6 (by rw [G5 _ (by decide)]; exact r14) (by rw [G5 _ (by decide)]; exact r4) (by decide) (by decide) P5 G5 M5
  obtain ⟨u7, R7, Q7, P7, G7, M7⟩ := step u6 (p+14) 56 Q6 k7 (by rw [G6 _ (by decide)]; exact r14) (by rw [G6 _ (by decide)]; exact r4) (by decide) (by decide) P6 G6 M6
  obtain ⟨u8, R8, Q8, P8, G8, M8⟩ := step u7 (p+16) 64 Q7 k8 (by rw [G7 _ (by decide)]; exact r14) (by rw [G7 _ (by decide)]; exact r4) (by decide) (by decide) P7 G7 M7
  obtain ⟨u9, R9, Q9, P9, G9, M9⟩ := step u8 (p+18) 72 Q8 k9 (by rw [G8 _ (by decide)]; exact r14) (by rw [G8 _ (by decide)]; exact r4) (by decide) (by decide) P8 G8 M8
  obtain ⟨u10, R10, Q10, P10, G10, M10⟩ := step u9 (p+20) 80 Q9 k10 (by rw [G9 _ (by decide)]; exact r14) (by rw [G9 _ (by decide)]; exact r4) (by decide) (by decide) P9 G9 M9
  obtain ⟨u11, R11, Q11, P11, G11, M11⟩ := step u10 (p+22) 88 Q10 k11 (by rw [G10 _ (by decide)]; exact r14) (by rw [G10 _ (by decide)]; exact r4) (by decide) (by decide) P10 G10 M10
  obtain ⟨u12, R12, Q12, P12, G12, M12⟩ := step u11 (p+24) 96 Q11 k12 (by rw [G11 _ (by decide)]; exact r14) (by rw [G11 _ (by decide)]; exact r4) (by decide) (by decide) P11 G11 M11
  obtain ⟨u13, R13, Q13, P13, G13, M13⟩ := step u12 (p+26) 104 Q12 k13 (by rw [G12 _ (by decide)]; exact r14) (by rw [G12 _ (by decide)]; exact r4) (by decide) (by decide) P12 G12 M12
  obtain ⟨u14, R14, Q14, P14, G14, M14⟩ := step u13 (p+28) 112 Q13 k14 (by rw [G13 _ (by decide)]; exact r14) (by rw [G13 _ (by decide)]; exact r4) (by decide) (by decide) P13 G13 M13
  obtain ⟨u15, R15, Q15, P15, G15, M15⟩ := step u14 (p+30) 120 Q14 k15 (by rw [G14 _ (by decide)]; exact r14) (by rw [G14 _ (by decide)]; exact r4) (by decide) (by decide) P14 G14 M14
  exact ⟨u15, R0.trans (R1.trans (R2.trans (R3.trans (R4.trans (R5.trans (R6.trans (R7.trans
    (R8.trans (R9.trans (R10.trans (R11.trans (R12.trans (R13.trans (R14.trans R15)))))))))))))),
    Q15, P15, G15, M15⟩

theorem pOdd1_run {o : Oracle} {s : MachineState} {p v : Nat} (pc : At p s)
    (code : covers p pOdd1 = true) (r14 : s.getReg .x14 = bv v) (r4 : s.getReg .x4 = bv 4096) :
    Reach o s (seq s pOdd1) [] ∧ At (p + 4) (seq s pOdd1) ∧
      ((seq s pOdd1).getReg .x10 = bv (v + 128) ∧ (seq s pOdd1).getReg .x11 = bv 64 ∧
        (seq s pOdd1).getReg .x12 = bv 4240 ∧ (seq s pOdd1).getReg .x13 = bv 0) ∧
      (∀ q, q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 → (seq s pOdd1).getReg q = s.getReg q) ∧
      (seq s pOdd1).mem = s.mem := by
  have ok : linearOK s pOdd1 := by sym [pOdd1, r14, r4, getReg_x0']
  obtain ⟨R, A⟩ := straight (o := o) pc code ok
  refine ⟨R, A, ?_, ?_, ?_⟩
  · sym [pOdd1, r14, r4, getReg_x0']
  · intro q h10 h11 h12 h13
    have h10' := h10.symm; have h11' := h11.symm; have h12' := h12.symm; have h13' := h13.symm
    sym [pOdd1, h10, h11, h12, h13, h10', h11', h12', h13']
  · simp only [pOdd1, seq, List.foldl, execInstrBr, mem_setReg]; rfl

theorem pOdd2_run {o : Oracle} {s : MachineState} {p v : Nat} (pc : At p s)
    (code : covers p pOdd2 = true) (r14 : s.getReg .x14 = bv v) (r4 : s.getReg .x4 = bv 4096) :
    Reach o s (seq s pOdd2) [] ∧ At (p + 2) (seq s pOdd2) ∧
      ((seq s pOdd2).getReg .x10 = bv (v + 192) ∧ (seq s pOdd2).getReg .x12 = bv 4272) ∧
      (∀ q, q ≠ .x10 → q ≠ .x12 → (seq s pOdd2).getReg q = s.getReg q) ∧
      (seq s pOdd2).mem = s.mem := by
  have ok : linearOK s pOdd2 := by sym [pOdd2, r14, r4]
  obtain ⟨R, A⟩ := straight (o := o) pc code ok
  refine ⟨R, A, ?_, ?_, ?_⟩
  · sym [pOdd2, r14, r4]
  · intro q h10 h12
    have h10' := h10.symm; have h12' := h12.symm
    sym [pOdd2, h10, h12, h10', h12']
  · simp only [pOdd2, seq, List.foldl, execInstrBr, mem_setReg]; rfl

theorem pOdd3_run {o : Oracle} {s : MachineState} {p I : Nat} (pc : At p s)
    (code : covers p pOdd3 = true) (r4 : s.getReg .x4 = bv 4096)
    (r19 : s.getReg .x19 = bv I) (hI : I < 2 ^ 24) :
    Reach o s (seq s pOdd3) [] ∧ At (p + 11) (seq s pOdd3) ∧
      ((seq s pOdd3).getReg .x10 = bv 4096 ∧ (seq s pOdd3).getReg .x11 = bv 200 ∧
        (seq s pOdd3).getReg .x12 = bv 128 ∧ (seq s pOdd3).getReg .x13 = bv 1 ∧
        (seq s pOdd3).getMem (bv 4256) =
          replaceHalfword (s.getMem (bv 4256)) 3 ((bv (I / 4096)).truncate 16) ∧
        (seq s pOdd3).getMem (bv 4288) =
          replaceHalfword (s.getMem (bv 4288)) 3 ((bv (I / 2 * 416 + 216)).truncate 16)) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 →
        (seq s pOdd3).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ 4256 → a ≠ 4288 →
        (seq s pOdd3).getMem (bv a) = s.getMem (bv a)) := by
  have ok : linearOK s pOdd3 := by
    sym [pOdd3, r4, r19, getReg_x0', bv_shr, bv_mul]
  obtain ⟨R, Q⟩ := straight (o := o) pc code ok
  refine ⟨R, Q, ?_, ?_, ?_⟩
  · sym [pOdd3, r4, r19, getReg_x0', bv_shr, bv_mul,
      getMem_setHalfword_ne, getMem_setHalfword_hi, Nat.reducePow, Nat.pow_one]
  · intro q h1 h2 h10 h11 h12 h13
    have h1' := h1.symm; have h2' := h2.symm; have h10' := h10.symm
    have h11' := h11.symm; have h12' := h12.symm; have h13' := h13.symm
    sym [pOdd3, h1, h2, h10, h11, h12, h13, h1', h2', h10', h11', h12', h13']
  · intro a al ha n1 n2
    sym [pOdd3, r4, r19, getReg_x0', bv_shr, bv_mul,
      getMem_setHalfword_ne, getMem_setHalfword_hi, Nat.reducePow, Nat.pow_one]

theorem pOdd4_run {o : Oracle} {s : MachineState} {p : Nat} (pc : At p s)
    (code : covers p pOdd4 = true) (r4 : s.getReg .x4 = bv 4096) :
    Reach o s (seq s pOdd4) [] ∧ At (p + 7) (seq s pOdd4) ∧
      ((seq s pOdd4).getReg .x26 = bv 120 ∧
        (seq s pOdd4).getReg .x11 = bv 64 ∧ (seq s pOdd4).getReg .x13 = bv 0 ∧
        (seq s pOdd4).getMem (bv 120) = s.getMem (bv 152) ^^^ s.getMem (bv 4296)) ∧
      (∀ q, q ≠ .x1 → q ≠ .x3 → q ≠ .x11 → q ≠ .x13 → q ≠ .x26 →
        (seq s pOdd4).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ 120 →
        (seq s pOdd4).getMem (bv a) = s.getMem (bv a)) := by
  have ok : linearOK s pOdd4 := by sym [pOdd4, r4, getReg_x0']
  obtain ⟨R, Q⟩ := straight (o := o) pc code ok
  refine ⟨R, Q, ?_, ?_, ?_⟩
  · sym [pOdd4, r4, getReg_x0']
  · intro q h1 h3 h11 h13 h26
    have h1' := h1.symm; have h3' := h3.symm; have h11' := h11.symm
    have h13' := h13.symm; have h26' := h26.symm
    sym [pOdd4, h1, h3, h11, h13, h26, h1', h3', h11', h13', h26']
  · intro a al ha ne
    sym [pOdd4, r4, getReg_x0', ne]

theorem nw_add (s : MachineState) (a m n : Nat) :
    nw s a (m + n) = nw s a m + 2 ^ (64 * m) * nw s (a + 8 * m) n := by
  induction m generalizing a with
  | zero => simp [nw]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, nw_succ, ih, nw_succ,
      show a + 8 + 8 * m = a + 8 * (m + 1) by ring]
    ring

theorem words_of_nw4 (s : MachineState) (d : Nat) :
    (s.getMem (bv d)).toNat = nw s d 4 % 2 ^ 64 ∧
    (s.getMem (bv (d + 8))).toNat = nw s d 4 / 2 ^ 64 % 2 ^ 64 ∧
    (s.getMem (bv (d + 16))).toNat = nw s d 4 / 2 ^ 128 % 2 ^ 64 ∧
    (s.getMem (bv (d + 24))).toNat = nw s d 4 / 2 ^ 192 := by
  rw [nw_four]
  have a0 := (s.getMem (bv d)).isLt
  have a1 := (s.getMem (bv (d + 8))).isLt
  have a2 := (s.getMem (bv (d + 16))).isLt
  have a3 := (s.getMem (bv (d + 24))).isLt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The leaf digest in memory order as a number: the reply words beside the folded word. -/
def digN (n P M : Nat) : Nat :=
  if n = 0 then P / 2 ^ (64 * 22) % 2 ^ 192 + 2 ^ 192 * ((P / 2 ^ (64 * 21) % 2 ^ 64) ^^^ M)
  else ((P / 2 ^ (64 * 3) % 2 ^ 64) ^^^ M) + 2 ^ 64 * (P % 2 ^ 192)

/-- Even 200-byte permutation input as a number (`drop22_23` layout). -/
def pinEvenN (Qn Mn Rn Sn tileN offN : Nat) : Nat :=
  (Qn / 2 ^ 64 % 2 ^ 112 + 2 ^ 112 * tileN + 2 ^ 128 * (Qn / 2 ^ 192 % 2 ^ 64)) +
    2 ^ 192 * Mn +
    2 ^ 1216 * (Rn % 2 ^ 176 + 2 ^ 176 * offN + 2 ^ 192 * (Rn / 2 ^ 192 % 2 ^ 64)) +
    2 ^ 1472 * Sn

/-- Odd 200-byte permutation input as a number (`drop22_23` layout). -/
def pinOddN (Qn Mn Rn Sn tileN offN : Nat) : Nat :=
  Sn + 2 ^ 128 * Mn +
    2 ^ 1152 * (Rn % 2 ^ 176 + 2 ^ 176 * tileN + 2 ^ 192 * (Rn / 2 ^ 192 % 2 ^ 64)) +
    2 ^ 1408 * (Qn % 2 ^ 176 + 2 ^ 176 * offN)

/-- Parity-aware 200-byte permutation input as a number. -/
def pinN (par Qn Mn Rn Sn tileN offN : Nat) : Nat :=
  if par = 0 then pinEvenN Qn Mn Rn Sn tileN offN
  else pinOddN Qn Mn Rn Sn tileN offN

end C20C
