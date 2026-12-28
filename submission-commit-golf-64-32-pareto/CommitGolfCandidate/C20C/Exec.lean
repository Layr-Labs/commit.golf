import CommitGolfCandidate.C20C.Run
set_option linter.deprecated false

/-! # C20-C. Steps of the actual check image

Single steps, straight-line runs, the two public oracle calls, and HALT for the deployed
check image, phrased with the recorded row semantics of `Run`. Code is identified by
decoding the image (`C19B.instr`); every lemma consumes the decoded instruction. -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false

abbrev bv := BitVec.ofNat 64
abbrev At := C19B.At
abbrev instr := C19B.instr

theorem two64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
theorem two36 : (2 : Nat) ^ 36 = 68719476736 := by norm_num

theorem bv_toNat {n : Nat} (h : n < 18446744073709551616) : (bv n).toNat = n := by
  simp only [bv, BitVec.toNat_ofNat, two64]; exact Nat.mod_eq_of_lt h

theorem bv_inj {a b : Nat} (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    bv a = bv b ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [bv_toNat ha, bv_toNat hb] at this
  · intro h; rw [h]

theorem bv_add (a b : Nat) : bv a + bv b = bv (a + b) := BitVec.ofNat_add_ofNat a b

/-! ### Code -/

def covers : Nat → List Instr → Bool
  | _, [] => true
  | p, i :: is => decide (instr p = some i) && covers (p + 1) is

theorem covers_append (p : Nat) (l r : List Instr) :
    covers p (l ++ r) = true ↔ covers p l = true ∧ covers (p + l.length) r = true := by
  induction l generalizing p with
  | nil => simp [covers]
  | cons i l ih =>
    simp only [List.cons_append, covers, Bool.and_eq_true, ih, List.length_cons, and_assoc]
    rw [show p + 1 + l.length = p + (l.length + 1) by omega]

theorem covers_at {p : Nat} {i : Instr} {l : List Instr} (h : covers p (i :: l) = true) :
    instr p = some i ∧ covers (p + 1) l = true := by
  simpa only [covers, Bool.and_eq_true, decide_eq_true_eq] using h

theorem instr_lt {p : Nat} {i : Instr} (h : instr p = some i) : p < 14344 := by
  by_contra big
  simp [instr, C19B.instr, C19B.code, big] at h

theorem at_next {s : MachineState} {p : Nat} (pc : At p s) (lt : p < 14344) :
    At (p + 1) (s.setPC (s.pc + 4)) := by
  unfold At C19B.At at *
  exact C19B.pc_next pc (by omega)

theorem at_pc_add {s : MachineState} {p : Nat} (pc : At p s) (lt : p < 14344) :
    (s.pc + 4).toNat = 4096 + 4 * (p + 1) := C19B.pc_next pc (by omega)

/-! ### One ordinary step -/

theorem ord_step {o : Oracle} {s t : MachineState} {p : Nat} {i : Instr}
    (pc : At p s) (op : instr p = some i) (ne : i ≠ .ECALL)
    (st : ordinaryStep s (.base i) = some t) : step1 o s = .next t [] :=
  step1_ord (C19B.fetched pc op) (fun h => by cases h; exact ne rfl) st

theorem ord_fail {o : Oracle} {s : MachineState} {p : Nat} {i : Instr}
    (pc : At p s) (op : instr p = some i) (ne : i ≠ .ECALL)
    (st : ordinaryStep s (.base i) = none) : step1 o s = .halt .failure :=
  step1_ord_fail (C19B.fetched pc op) (fun h => by cases h; exact ne rfl) st

/-! ### Straight-line runs -/

def seq (s : MachineState) (l : List Instr) : MachineState := l.foldl execInstrBr s

def linearOK : MachineState → List Instr → Prop
  | _, [] => True
  | s, i :: is => i ≠ .ECALL ∧ ordinaryStep s (.base i) = some (execInstrBr s i) ∧
      (execInstrBr s i).pc = s.pc + 4 ∧ linearOK (execInstrBr s i) is

theorem straight {o : Oracle} {p : Nat} {l : List Instr} {s : MachineState}
    (pc : At p s) (code : covers p l = true) (ok : linearOK s l) :
    Reach o s (seq s l) [] ∧ At (p + l.length) (seq s l) := by
  induction l generalizing p s with
  | nil => exact ⟨.refl s, pc⟩
  | cons i l ih =>
    obtain ⟨op, cov⟩ := covers_at code
    obtain ⟨ne, step, ap, rest⟩ := ok
    have lt := instr_lt op
    have pc' : At (p + 1) (execInstrBr s i) := by
      unfold At C19B.At; rw [ap]; exact at_pc_add pc lt
    obtain ⟨r, a⟩ := ih pc' cov rest
    refine ⟨?_, ?_⟩
    · have := Reach.step (ord_step (o := o) pc op ne step) r
      simpa [seq] using this
    · rw [List.length_cons, show p + (l.length + 1) = p + 1 + l.length by omega]
      exact a

theorem seq_append (s : MachineState) (l r : List Instr) :
    seq s (l ++ r) = seq (seq s l) r := by
  simp [seq, List.foldl_append]

/-! ### Calls and halt -/

theorem rangeValid_bv {a n : Nat} (h : a + n ≤ 68719476736) :
    rangeValid (bv a) n = true := by
  unfold rangeValid MEMORY_BYTES
  rw [bv_toNat (by omega)]
  simp only [decide_eq_true_eq]
  omega

/-- The compression input read from 64 bytes at `a`. -/
def cin (s : MachineState) (a : Nat) : BitVec 512 :=
  BitVec.ofNat COMPRESSION_INPUT_LENGTH (readBuffer s a 64).toNat

/-- The permutation input read from 200 bytes at `a`. -/
def pin (s : MachineState) (a : Nat) : Block :=
  BitVec.ofNat PERMUTATION_WIDTH (readBuffer s a 200).toNat

theorem toNat_readBuffer_cast (s : MachineState) (a : Nat) {n m : Nat} (h : n = m) :
    (readBuffer s a n).toNat = (readBuffer s a m).toNat := by subst h; rfl

theorem oracleInput_compress {s : MachineState} {a d : Nat}
    (kind : s.getReg .x13 = 0) (len : s.getReg .x11 = 64)
    (src : s.getReg .x10 = bv a) (dst : s.getReg .x12 = bv d)
    (ha : a % 8 = 0) (hd : d % 8 = 0) (ra : a + 64 ≤ 68719476736) (rd : d + 32 ≤ 68719476736) :
    oracleInput s = some (.inl (cin s a)) := by
  unfold oracleInput
  rw [kind, len, src, dst]
  simp only [show (0 : Word).toNat = 0 from rfl, show (64 : Word).toNat = 64 from rfl,
    bv_toNat (show a < 18446744073709551616 by omega), bv_toNat (show d < 18446744073709551616 by omega),
    ha, hd, COMPRESSION_INPUT_LENGTH, COMPRESSION_OUTPUT_LENGTH, ite_true]
  rw [if_pos ⟨by decide, by decide, trivial, trivial, rangeValid_bv ra, rangeValid_bv rd⟩]
  unfold cin
  rw [toNat_readBuffer_cast s a (m := 64)]
  · rfl
  · decide

theorem oracleInput_permute {s : MachineState} {a d : Nat}
    (kind : s.getReg .x13 = 1) (len : s.getReg .x11 = 200)
    (src : s.getReg .x10 = bv a) (dst : s.getReg .x12 = bv d)
    (ha : a % 8 = 0) (hd : d % 8 = 0) (ra : a + 200 ≤ 68719476736) (rd : d + 200 ≤ 68719476736) :
    oracleInput s = some (.inr (.inl (pin s a))) := by
  unfold oracleInput
  rw [kind, len, src, dst]
  simp only [show (1 : Word).toNat = 1 from rfl, show (200 : Word).toNat = 200 from rfl,
    bv_toNat (show a < 18446744073709551616 by omega), bv_toNat (show d < 18446744073709551616 by omega),
    ha, hd, PERMUTATION_WIDTH, show ((1:Nat) = 0) = False by decide, ite_false]
  rw [if_pos ⟨by decide, by decide, trivial, trivial, rangeValid_bv ra, rangeValid_bv rd⟩]
  unfold pin
  rw [toNat_readBuffer_cast s a (m := 200)]
  · rfl
  · decide

theorem ecall_fetch {o : Oracle} {s : MachineState} {p : Nat}
    (pc : At p s) (op : instr p = some .ECALL) :
    step1 o s = if s.getReg .x5 = 0 then
      (match oracleInput s with
        | none => .halt .failure
        | some q => .next (writeOracleAnswer s (s.getReg .x12) q (o.answer (m := Id) q))
            (queryRows (.inr q) (o.answer (m := Id) q)))
      else if s.getReg .x5 = 1 then .halt (if s.getReg .x10 = 0 then .success else .failure)
      else .halt .failure := by
  unfold step1
  rw [C19B.fetched pc op]
  rfl

theorem compress_step {o : Oracle} {s : MachineState} {p a d : Nat}
    (pc : At p s) (op : instr p = some .ECALL)
    (t0 : s.getReg .x5 = 0) (kind : s.getReg .x13 = 0) (len : s.getReg .x11 = 64)
    (src : s.getReg .x10 = bv a) (dst : s.getReg .x12 = bv d)
    (ha : a % 8 = 0) (hd : d % 8 = 0) (ra : a + 64 ≤ 68719476736) (rd : d + 32 ≤ 68719476736) :
    step1 o s = .next (writeBits s (bv d) (o.compression (cin s a)))
      [.compression (cin s a) (o.compression (cin s a))] := by
  rw [ecall_fetch pc op, if_pos t0, oracleInput_compress kind len src dst ha hd ra rd]
  dsimp only
  rw [dst]
  rfl

theorem permute_step {o : Oracle} {s : MachineState} {p a d : Nat}
    (pc : At p s) (op : instr p = some .ECALL)
    (t0 : s.getReg .x5 = 0) (kind : s.getReg .x13 = 1) (len : s.getReg .x11 = 200)
    (src : s.getReg .x10 = bv a) (dst : s.getReg .x12 = bv d)
    (ha : a % 8 = 0) (hd : d % 8 = 0) (ra : a + 200 ≤ 68719476736) (rd : d + 200 ≤ 68719476736) :
    step1 o s = .next (writeBits s (bv d) (o.permutation (pin s a)))
      [.permutation (pin s a) (o.permutation (pin s a))] := by
  rw [ecall_fetch pc op, if_pos t0, oracleInput_permute kind len src dst ha hd ra rd]
  dsimp only
  rw [dst]
  rfl

theorem halt_step {o : Oracle} {s : MachineState} {p : Nat}
    (pc : At p s) (op : instr p = some .ECALL) (t1 : s.getReg .x5 = 1) :
    step1 o s = .halt (if s.getReg .x10 = 0 then .success else .failure) := by
  have ne0 : s.getReg .x5 ≠ 0 := by rw [t1]; decide
  rw [ecall_fetch pc op, if_neg ne0, if_pos t1]

end C20C
