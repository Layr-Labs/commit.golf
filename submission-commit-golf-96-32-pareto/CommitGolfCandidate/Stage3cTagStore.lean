import CommitGolfCandidate.LateModel
import CommitGolfCandidate.InputMemory
import CommitGolfCandidate.WriteMemoryCore
import CommitGolfCandidate.MemoryCore

/-! The tag store of the draw loop. A pair draw followed by `add x31,x10,x30; sd x31,16(x10)`
leaves the same machine state as a single draw whose middle word already is the tag. -/
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolfCandidate.Late
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
macro "bvxs" : tactic => `(tactic| (apply BitVec.eq_of_getLsbD_eq; intro k hk; simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast]; try split_ifs; all_goals (try (exfalso; omega)); all_goals (try simp (disch := omega) only [_root_.decide_eq_true, Bool.true_and]); all_goals (first | exact congrArg _ (by omega) | rfl)))


/-- A raw 40-byte draw with its middle 8 bytes replaced by the pair's tag. -/
def tagged40 (g : BitVec 64) (p : Nat) (w : PairCoins) : PairCoins :=
  w.extractLsb' 192 128 ++ tagOf g p ++ w.extractLsb' 0 128

theorem tagged40_salts (g : BitVec 64) (p : Nat) (w : PairCoins) (odd : Bool) :
    pairSalts (tagged40 g p w) odd = tagSalts g p w odd := by
  unfold pairSalts tagged40 tagSalts
  generalize tagOf g p = t
  cases odd
  · simp only [Bool.false_eq_true, if_false]; bvxs
  · simp only [if_true]; bvxs

theorem tagged40_mid (g : BitVec 64) (p : Nat) (w : PairCoins) :
    (tagged40 g p w).extractLsb' 128 64 = tagOf g p := by
  unfold tagged40
  generalize tagOf g p = t
  bvxs

theorem tagged40_low (g : BitVec 64) (p : Nat) (w : PairCoins) :
    (tagged40 g p w).extractLsb' 0 128 = w.extractLsb' 0 128 := by
  unfold tagged40
  generalize tagOf g p = t
  bvxs

theorem tagged40_high (g : BitVec 64) (p : Nat) (w : PairCoins) :
    (tagged40 g p w).extractLsb' 192 128 = w.extractLsb' 192 128 := by
  unfold tagged40
  generalize tagOf g p = t
  bvxs

theorem state_ext {s t : MachineState} (h1 : s.regs = t.regs) (h2 : s.mem = t.mem) (h3 : s.code = t.code)
    (h4 : s.pc = t.pc) (h5 : s.committed = t.committed) (h6 : s.publicValues = t.publicValues)
    (h7 : s.privateInput = t.privateInput) (h8 : s.inputBufBase = t.inputBufBase) : s = t := by
  cases s; cases t; simp_all

def putBytes (addr : Word) (b : Nat → Byte) (idx : List Nat) (s : MachineState) : MachineState :=
  idx.foldl (fun st i => st.setByte (addr + BitVec.ofNat 64 i) (b i)) s

theorem put_frame (addr : Word) (b : Nat → Byte) (idx : List Nat) (s : MachineState) :
    (putBytes addr b idx s).regs = s.regs ∧ (putBytes addr b idx s).code = s.code ∧
    (putBytes addr b idx s).pc = s.pc ∧ (putBytes addr b idx s).committed = s.committed ∧
    (putBytes addr b idx s).publicValues = s.publicValues ∧
    (putBytes addr b idx s).privateInput = s.privateInput ∧
    (putBytes addr b idx s).inputBufBase = s.inputBufBase := by
  induction idx generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons i rest ih => exact ih (s.setByte (addr + BitVec.ofNat 64 i) (b i))

theorem put_agree (addr hole : Word) (b b' : Nat → Byte) (idx : List Nat) (s s' : MachineState)
    (same : ∀ i ∈ idx, alignToDword (addr + BitVec.ofNat 64 i) ≠ hole → b i = b' i)
    (init : ∀ q, q ≠ hole → s.mem q = s'.mem q) :
    ∀ q, q ≠ hole → (putBytes addr b idx s).mem q = (putBytes addr b' idx s').mem q := by
  induction idx generalizing s s' with
  | nil => exact init
  | cons i rest ih =>
    apply ih _ _ (fun j hj => same j (List.mem_cons_of_mem _ hj))
    intro q hq
    simp only [MachineState.setByte, MachineState.setMem, MachineState.getMem]
    by_cases at_ : q = alignToDword (addr + BitVec.ofNat 64 i)
    · subst at_
      simp only [beq_self_eq_true, if_true]
      rw [same i (List.mem_cons_self ..) hq, init _ hq]
    · simp only [beq_iff_eq, at_, if_false]
      exact init q hq

theorem write_bits_put {bits : Nat} (s : MachineState) (a : Word) (v : BitVec bits) :
    writeBits s a v =
      (putBytes a (fun i => BitVec.ofNat 8 (v.toNat / 2 ^ (8 * i))) (List.range ((bits + 7) / 8)) s).setPC (s.pc + 4) := rfl

attribute [irreducible] putBytes

theorem aligned_and (n : Nat) (al : n % 8 = 0) : BitVec.ofNat 64 n &&& 7#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  change n % 2^64 &&& (2^3-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem byte_slice (x : BitVec 320) (i : Nat) :
    BitVec.ofNat 8 (x.toNat / 2 ^ (8 * i)) = x.extractLsb' (8 * i) 8 := by
  simp only [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

private theorem outer_bytes (w w' : BitVec 320) (low : w'.extractLsb' 0 128 = w.extractLsb' 0 128)
    (high : w'.extractLsb' 192 128 = w.extractLsb' 192 128) (i : Nat) (hi : i < 40)
    (out : i < 16 ∨ 24 ≤ i) :
    BitVec.ofNat 8 (w.toNat / 2 ^ (8 * i)) = BitVec.ofNat 8 (w'.toNat / 2 ^ (8 * i)) := by
  rw [byte_slice, byte_slice]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true hk, Bool.true_and]
  rcases out with lo | up
  · have h := congrArg (fun v => v.getLsbD (8*i+k)) low
    simp only [BitVec.getLsbD_extractLsb', decide_eq_true (show 8*i+k<128 by omega), Bool.true_and, Nat.zero_add] at h
    exact h.symm
  · have h := congrArg (fun v => v.getLsbD (8*i+k-192)) high
    simp only [BitVec.getLsbD_extractLsb', decide_eq_true (show 8*i+k-192<128 by omega), Bool.true_and,
      show 192+(8*i+k-192)=8*i+k by omega] at h
    exact h.symm

private theorem tag_byte_offset (a : Word) : byteOffset a = a.toNat % 8 := by
  unfold byteOffset
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 3

private theorem tag_split_address (a : Word) : alignToDword a + BitVec.ofNat 64 (byteOffset a) = a := by
  unfold alignToDword byteOffset
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have disjoint : (a &&& ~~~7#64) &&& (a &&& 7#64) = 0 := by
    ext i
    simp only [BitVec.getElem_and, BitVec.getElem_not]
    cases h : (7#64)[i] <;> simp
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ disjoint]
  ext i
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
  cases h : (7#64)[i] <;> simp

private theorem tag_word_address (base i : Nat) (aligned : base % 8 = 0) :
    alignToDword (BitVec.ofNat 64 (base+i)) = BitVec.ofNat 64 (base+8*(i/8)) := by
  have offset : byteOffset (BitVec.ofNat 64 (base+i)) = i%8 := by
    rw [tag_byte_offset, BitVec.toNat_ofNat]; omega
  have parts := tag_split_address (BitVec.ofNat 64 (base+i))
  rw [offset] at parts
  have joined : BitVec.ofNat 64 (base+8*(i/8)) + BitVec.ofNat 64 (i%8) =
      BitVec.ofNat 64 (base+i) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  have eq := congrArg (fun v : Word => v - BitVec.ofNat 64 (i%8)) (parts.trans joined.symm)
  simpa only [BitVec.add_sub_cancel] using eq

private theorem mid_align (A : Nat) (al : A % 8 = 0) (i : Nat) (lo : 16 ≤ i) (hi : i < 24) :
    alignToDword (BitVec.ofNat 64 A + BitVec.ofNat 64 i) = BitVec.ofNat 64 A + 16#64 := by
  rw [← BitVec.ofNat_add, tag_word_address A i al, show i/8 = 2 by omega, BitVec.ofNat_add]

/-- The doubleword at offset 16 of a 40-byte write. -/
theorem write_bits_mid (s : MachineState) (A : Nat) (al : A % 8 = 0) (w : BitVec 320) :
    (writeBits s (BitVec.ofNat 64 A) w).mem (BitVec.ofNat 64 A + 16#64) = w.extractLsb' 128 64 := by
  let X := writeBits s (BitVec.ofNat 64 A) w
  have whole : readBuffer X A 32 = w.extractLsb' (8*0) (8*32) := by
    apply read_serialized_slice
    intro j hj
    simpa only [Nat.zero_add, BitVec.ofNat_add] using
      write_bits_byte s (BitVec.ofNat 64 A) w j (by omega) (by decide)
  have word := read_digest_word X A 2 al (by decide)
  rw [whole] at word
  have addr : BitVec.ofNat 64 A + 16#64 = BitVec.ofNat 64 (A + 8*2) := by
    rw [BitVec.ofNat_add]
  rw [addr]
  change X.getMem _ = _
  rw [← word]
  simp only [Nat.mul_zero]
  rw [BitVec.extractLsb'_extractLsb'_of_le (by omega)]

/-- The doubleword of an 8-byte write. -/
theorem write_bits_word (s : MachineState) (A : Nat) (al : A % 8 = 0) (g : BitVec 64) :
    (writeBits s (BitVec.ofNat 64 A) g).mem (BitVec.ofNat 64 A) = g := by
  let X := writeBits s (BitVec.ofNat 64 A) g
  have whole : readBuffer X A 8 = g.extractLsb' (8*0) (8*8) := by
    apply read_serialized_slice
    intro j hj
    simpa only [Nat.zero_add, BitVec.ofNat_add] using
      write_bits_byte s (BitVec.ofNat 64 A) g j (by omega) (by decide)
  have slice := read_buffer_slice X A 32 0 8 (by decide)
  have word := read_digest_word X A 0 al (by decide)
  simp only [Nat.mul_zero, Nat.add_zero] at slice word
  change X.getMem _ = _
  rw [← word, slice, whole]
  exact BitVec.extractLsb'_eq_self


theorem put_outside (addr q : Word) (b : Nat → Byte) (idx : List Nat) (s : MachineState)
    (far : ∀ i ∈ idx, alignToDword (addr + BitVec.ofNat 64 i) ≠ q) :
    (putBytes addr b idx s).mem q = s.mem q := by
  induction idx generalizing s with
  | nil => unfold putBytes; rfl
  | cons i rest ih =>
    rw [show putBytes addr b (i :: rest) s = putBytes addr b rest (s.setByte (addr + BitVec.ofNat 64 i) (b i)) by
      unfold putBytes; rfl]
    rw [ih _ (fun j hj => far j (List.mem_cons_of_mem _ hj))]
    simp only [MachineState.setByte, MachineState.setMem, MachineState.getMem]
    have ne := far i (List.mem_cons_self ..)
    simp only [beq_iff_eq, show ¬ q = alignToDword (addr + BitVec.ofNat 64 i) from fun e => ne e.symm, if_false]

private theorem low_align (A : Nat) (al : A % 8 = 0) (i : Nat) (hi : i < 8) :
    alignToDword (BitVec.ofNat 64 A + BitVec.ofNat 64 i) = BitVec.ofNat 64 A := by
  rw [← BitVec.ofNat_add, tag_word_address A i al, show i/8 = 0 by omega]; rfl

/-- An aligned 8-byte write changes only its own doubleword. -/
theorem write_bits_other_word (s : MachineState) (A : Nat) (al : A % 8 = 0) (g : BitVec 64) (q : Word)
    (ne : q ≠ BitVec.ofNat 64 A) : (writeBits s (BitVec.ofNat 64 A) g).mem q = s.mem q := by
  rw [write_bits_put]
  change (putBytes _ _ (List.range ((64+7)/8)) s).mem q = _
  apply put_outside
  intro i hi
  have small : i < 8 := List.mem_range.mp hi
  rw [low_align A al i small]
  exact fun e => ne e.symm

/-- The machine's three instructions after the RANDOM reply. -/
def honestStep (s : MachineState) (w : PairCoins) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr (writeBits s (s.getReg .x10) w) (.ADD .x31 .x10 .x30))
    (.SD .x10 .x31 16)) (.ADDI .x10 .x10 184)

/-- The same state, described as one write of an already tagged word. -/
def randomStep (s : MachineState) (w : PairCoins) : MachineState :=
  execInstrBr (((writeBits s (s.getReg .x10) w).setReg .x31 (w.extractLsb' 128 64)).setPC (s.pc + 12))
    (.ADDI .x10 .x10 184)

def withMem (s : MachineState) (m : Word → Word) : MachineState := {s with mem := m}

def bytesOf (w : PairCoins) : Nat → Byte := fun i => BitVec.ofNat 8 (w.toNat / 2 ^ (8 * i))

theorem write_bits_with (s : MachineState) (a : Word) (w : PairCoins) :
    writeBits s a w = (withMem s (putBytes a (bytesOf w) (List.range 40) s).mem).setPC (s.pc + 4) := by
  obtain ⟨r, c, _, m, v, i, b⟩ := put_frame a (bytesOf w) (List.range 40) s
  have e : writeBits s a w = (putBytes a (bytesOf w) (List.range ((320+7)/8)) s).setPC (s.pc + 4) :=
    write_bits_put s a w
  rw [show (320+7)/8 = 40 by norm_num] at e
  rw [e]
  exact state_ext r rfl c rfl m v i b

theorem honest_tagged (s : MachineState) (w w' : PairCoins) (A : Nat) (al : A % 8 = 0)
    (dest : s.getReg .x10 = BitVec.ofNat 64 A)
    (low : w'.extractLsb' 0 128 = w.extractLsb' 0 128)
    (high : w'.extractLsb' 192 128 = w.extractLsb' 192 128)
    (mid : w'.extractLsb' 128 64 = s.getReg .x10 + s.getReg .x30) :
    honestStep s w = randomStep s w' := by
  have x10 : s.regs .x10 = BitVec.ofNat 64 A := dest
  have mid' : w'.extractLsb' 128 64 = s.regs .x10 + s.regs .x30 := mid
  have se : signExtend12 16 = 16#64 := by decide
  have got : (putBytes (s.getReg .x10) (bytesOf w') (List.range 40) s).mem (s.regs .x10 + signExtend12 16) =
      s.regs .x10 + s.regs .x30 := by
    have h := write_bits_mid s A al w'
    rw [← dest, write_bits_with] at h
    rw [se, ← mid']
    exact h
  have agree : ∀ q, q ≠ s.regs .x10 + signExtend12 16 →
      (putBytes (s.getReg .x10) (bytesOf w) (List.range 40) s).mem q =
        (putBytes (s.getReg .x10) (bytesOf w') (List.range 40) s).mem q := by
    intro q hole
    apply put_agree _ _ _ _ _ s s _ (fun _ _ => rfl) q hole
    intro i hi ne
    have small : i < 40 := List.mem_range.mp hi
    apply outer_bytes w w' low high i small
    by_contra inner
    apply ne
    rw [se, dest, x10]
    exact mid_align A al i (by omega) (by omega)
  unfold honestStep randomStep
  rw [write_bits_with s _ w, write_bits_with s _ w']
  generalize (putBytes (s.getReg .x10) (bytesOf w) (List.range 40) s).mem = M at agree ⊢
  generalize (putBytes (s.getReg .x10) (bytesOf w') (List.range 40) s).mem = M' at agree got ⊢
  apply state_ext
  · funext r
    cases r <;> first | rfl | exact mid'.symm
  · funext q
    change (if q == s.regs .x10 + signExtend12 16 then s.regs .x10 + s.regs .x30 else M q) = M' q
    by_cases hole : q = s.regs .x10 + signExtend12 16
    · rw [hole, beq_self_eq_true, if_pos rfl, got]
    · rw [beq_eq_false_iff_ne.mpr hole, if_neg (by decide)]
      exact agree q hole
  · rfl
  · change s.pc + 4 + 4 + 4 + 4 = s.pc + 12 + 4
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- A pair draw overwrites the doubleword at offset 16 completely: two states that differ only
there give the same result. -/
theorem random_step_mem_congr (s : MachineState) (M : Word → Word) (A : Nat) (al : A % 8 = 0)
    (dest : s.getReg .x10 = BitVec.ofNat 64 A) (hole : ∀ q, q ≠ BitVec.ofNat 64 A + 16#64 → s.mem q = M q)
    (w : PairCoins) : randomStep s w = randomStep (withMem s M) w := by
  have d' : (withMem s M).getReg .x10 = BitVec.ofNat 64 A := dest
  have m1 := write_bits_mid s A al w
  have m2 := write_bits_mid (withMem s M) A al w
  rw [write_bits_with] at m1 m2
  unfold randomStep
  rw [write_bits_with s _ w, write_bits_with (withMem s M) _ w]
  rw [dest, d']
  have agree := put_agree (BitVec.ofNat 64 A) (BitVec.ofNat 64 A + 16#64) (bytesOf w) (bytesOf w) (List.range 40)
    s (withMem s M) (fun _ _ _ => rfl) hole
  have same : (putBytes (BitVec.ofNat 64 A) (bytesOf w) (List.range 40) s).mem =
      (putBytes (BitVec.ofNat 64 A) (bytesOf w) (List.range 40) (withMem s M)).mem := by
    funext q
    by_cases e : q = BitVec.ofNat 64 A + 16#64
    · rw [e]; exact m1.trans m2.symm
    · exact agree q e
  change execInstrBr (((withMem s (putBytes (BitVec.ofNat 64 A) (bytesOf w) (List.range 40) s).mem).setPC
      (s.pc + 4)).setReg .x31 _ |>.setPC (s.pc + 12)) _ =
    execInstrBr (((withMem s (putBytes (BitVec.ofNat 64 A) (bytesOf w) (List.range 40) (withMem s M)).mem).setPC
      (s.pc + 4)).setReg .x31 _ |>.setPC (s.pc + 12)) _
  rw [same]

end CommitGolfCandidate.Chained.BinaryMachine
