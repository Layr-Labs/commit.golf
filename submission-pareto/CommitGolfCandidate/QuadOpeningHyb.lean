import CommitGolfCandidate.QuadOpeningLevel
import CommitGolfCandidate.Counting
import CommitGolfCandidate.Machine
import CommitGolfCandidate.PentaCapSpec

/-! The hybrid record writer (words 527-837) and the level-13 table copy (words 838-2683).
Word 11 jumps to word 527; the two setup words turn `x18` into the end pointer of the index list.
Each record copies the salt, the four other slots of the 5-ary levels 0-1, the two 3-ary siblings of level 2 and the
binary siblings of levels 3-12 with doubleword loads and stores (82 doublewords); the table copy
appends the 219 level-13 nodes. Nothing calls the oracle. -/

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 TwoPermutationPrototype.Sampling OracleComp
open QOpening (OpeningLayout trapdoorBase proofBase nonceBase indicesBase)
open TwoPermutationPrototype.RV64

attribute [local simp] QOpening.getReg_setReg MachineState.getReg_setPC

@[local simp] private theorem reg_zero (state : MachineState) : state.getReg .x0 = 0#64 := rfl

structure EntryAt (init state : MachineState) (positions : Positions) : Prop where
  pc : state.pc = BitVec.ofNat 64 (4096+4*11)
  index : state.getReg .x8 = BitVec.ofNat 64 (indicesBase+8*0)
  heap : state.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  left : state.getReg .x18 = BitVec.ofNat 64 (positions.card-0)
  five : state.getReg .x19 = BitVec.ofNat 64 5
  begin : state.getReg .x15 = BitVec.ofNat 64 proofBase
  dest : state.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(142*0))
  salts : state.getReg .x22 = BitVec.ofNat 64 nonceBase
  width : state.getReg .x23 = BitVec.ofNat 64 368
  table : state.getReg .x26 = BitVec.ofNat 64 tableBase
  inv : Inv init state (wordSource positions) (142*0)

theorem card_le (positions : Positions) : positions.card ≤ LENGTH := by
  simpa [Index] using Finset.card_le_univ positions

theorem ordinal_index (positions : Positions) (o : Nat) (present : o < positions.card) :
    ordinalIndex positions o = ((positions.sort (· ≤ ·))[o]'(by simpa using present)).val := by
  unfold ordinalIndex
  rw [List.getElem?_eq_getElem (by simpa using present)]
  rfl

theorem ordinal_index_lt (positions : Positions) (o : Nat) : ordinalIndex positions o < LENGTH := by
  unfold ordinalIndex
  cases h : (positions.sort (· ≤ ·))[o]? with
  | none => simp <;> decide
  | some x => simpa using x.isLt

theorem set_pc_pc (state : MachineState) (pc : Word) : (state.setPC pc).pc = pc := rfl
theorem set_pc_mem (state : MachineState) (pc : Word) : (state.setPC pc).mem = state.mem := rfl

theorem bne_shape (state : MachineState) (r₁ r₂ : Reg) (imm : BitVec 13) :
    execInstrBr state (.BNE r₁ r₂ imm) =
      state.setPC (if state.getReg r₁ != state.getReg r₂ then state.pc + signExtend13 imm else state.pc + 4) := by
  simp only [execInstrBr]
  split <;> rfl

theorem decrement (n : Nat) (positive : 1 ≤ n) (small : n < 2^64) :
    BitVec.ofNat 64 n + signExtend12 4095 = BitVec.ofNat 64 (n-1) := by
  rw [show signExtend12 4095 = BitVec.ofNat 64 (2^64-1) by decide, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

private theorem shift_salt (i : Nat) (small : i < 2^40) :
    BitVec.ofNat 64 i <<< (4 : Nat) = BitVec.ofNat 64 (16*i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, word_lt _ (by omega), word_lt _ (by omega), Nat.shiftLeft_eq]
  show i*2^4 % 2^64 = _
  omega

theorem shift_count (c : Nat) (small : c < 2^40) :
    BitVec.ofNat 64 c <<< (3 : Nat) = BitVec.ofNat 64 (8*c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, word_lt _ (by omega), word_lt _ (by omega), Nat.shiftLeft_eq]
  show c*2^3 % 2^64 = _
  omega

theorem tb_val : trapdoorBase = 4294971424 := rfl
theorem pb_val : proofBase = 10804535392 := rfl
theorem nb_val : nonceBase = 6106914848 := rfl

set_option maxRecDepth 100000 in
theorem hyb_codes_rest :
    program[11]? = some hybJump ∧ CodeAt 527 hybSetup ∧ CodeAt 556 hybSalt ∧
    (∀ p < 1, CodeAt (563+11*p) (pairHeadD p)) ∧ (∀ m < 0, CodeAt (583+14*m) (hybBinD (m+3))) ∧
    CodeAt 604 [.ADDI .x21 .x21 656, .ADDI .x8 .x8 8] ∧ program[606]? = some (.BNE .x8 .x18 7992) ∧
    True := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem hyb_done_code : program[607]? = some hybDone ∧ CodeAt 574 hybQuadD ∧ CodeAt 529 hybBaseSetup ∧
    (∀ k < 2, 2 ≤ k → CodeAt (574+8*(k-2)) (hybPentaD k)) := by
  decide +kernel

/-- The copy blocks and the return jump of the five copy variants of 5-ary level `k`. -/
def VariantCodes (k : Nat) : Prop :=
  ∀ v < 5, (∀ j < 4, CodeAt (levelVariantStart k v+8*j) (hybFour .x30 (32*((v+j+1)%5)) (16+128*k+32*j))) ∧
    program[levelVariantStart k v+32]? = some (.JAL .x0 (backJump (levelExitWord k v) (nextStart k)))

instance (k : Nat) : Decidable (VariantCodes k) := by unfold VariantCodes; infer_instance



theorem flatMap_length_uniform {β : Type} (f : Nat → List β) (L : Nat) (hf : ∀ k, (f k).length = L) :
    ∀ n, ((List.range n).flatMap f).length = L*n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf, Nat.mul_succ]

theorem flatMap_get_uniform {β : Type} (f : Nat → List β) (L : Nat) (hf : ∀ k, (f k).length = L) :
    ∀ n k i, k < n → i < L → ((List.range n).flatMap f)[L*k+i]? = (f k)[i]? := by
  intro n
  induction n with
  | zero => intro k i hk; omega
  | succ n ih =>
    intro k i hk hi
    rw [List.range_succ, List.flatMap_append]
    by_cases h : k < n
    · have : L*k + L ≤ L*n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
      rw [List.getElem?_append_left (by rw [flatMap_length_uniform f L hf n]; omega)]
      exact ih k i h hi
    · have hk' : k = n := by omega
      subst hk'
      rw [List.getElem?_append_right (by rw [flatMap_length_uniform f L hf]; omega),
        flatMap_length_uniform f L hf, show L*k+i-L*k = i by omega]
      simp

theorem gen_pairs_length (reg : Reg) (off k v n : Nat) : (genPairs reg off k v n).length = 2*n :=
  flatMap_length_uniform _ 2 (fun _ => rfl) n

theorem hyb_four_len (x : Reg) (src off : Nat) : (hybFour x src off).length = 8 :=
  flatMap_length_uniform _ 2 (fun _ => rfl) 4

theorem pair_variant_length (p v : Nat) : (pairVariantCode p v).length = 128 := by
  simp [pairVariantCode, gen_pairs_length]

set_option maxRecDepth 100000 in
/-- `program` is 6144 words followed by `pairsList`. -/
theorem program_pairs : ∃ pre : List Instr, pre.length = 6144 ∧ program = pre ++ pairsList := by
  refine ⟨(setupCode ++ [hybJump] ++ recCode.tail ++
    [footerJump] ++ List.replicate 41 (.ADDI .x0 .x0 0) ++ exitCode ++ List.replicate 7 (.ADDI .x0 .x0 0) ++
    (List.range 5).flatMap variantCode ++ prefixCode ++ hybCode ++
    (List.replicate 388 (.ADDI .x0 .x0 0) ++
      (List.range 7).flatMap (fun k => (List.range 5).flatMap (levelVariantCode k))) ++
    List.replicate 832 (.ADDI .x0 .x0 0)), by decide +kernel, ?_⟩
  simp only [program, List.append_assoc]

theorem pair_block_length (q : Nat) :
    ((List.range 25).flatMap (pairVariantCode q) ++ List.replicate 896 (Instr.ADDI .x0 .x0 0)).length = 4096 := by
  rw [List.length_append, flatMap_length_uniform _ 128 (pair_variant_length q), List.length_replicate]

theorem pairs_get (p v i : Nat) (hp : p < 2) (hv : v < 25) (hi : i < 128) (hp1 : p < 1 := by omega) :
    program[pairStart p v + i]? = (pairVariantCode p v)[i]? := by
  obtain ⟨pre, hl, hprog⟩ := program_pairs
  obtain rfl : p = 0 := by omega
  rw [hprog, List.getElem?_append_right (by unfold pairStart; omega), hl, pairsList, List.append_assoc,
    List.getElem?_append_left (by rw [pair_block_length 0]; unfold pairStart; omega),
    List.getElem?_append_left (by rw [flatMap_length_uniform _ 128 (pair_variant_length 0)]; unfold pairStart; omega),
    show pairStart 0 v + i - 6144 = 128*v+i by unfold pairStart; omega,
    flatMap_get_uniform _ 128 (pair_variant_length 0) 25 v i hv hi]

/-- The copy blocks and the return jump of pair variant `(p, v)`, as offsets into `pairVariantCode p v`. -/
def PairLocal (p v : Nat) : Prop :=
  (∀ j < 4, ∀ i < 8, (pairVariantCode p v)[8*j+i]? =
      (hybFour .x30 (368*(v/5)+32*((v%5+j+1)%5)) (16+128*(2*p)+32*j))[i]?) ∧
  (∀ j < 4, ∀ i < 8, (pairVariantCode p v)[32+8*j+i]? =
      (hybFour .x11 (32*((v/5+j+1)%5)) (16+128*(2*p+1)+32*j))[i]?) ∧
  (pairVariantCode p v)[64]? = some (.JAL .x0 (backJump (pairExitWord p v) (pairNext p)))

instance (p v : Nat) : Decidable (PairLocal p v) := by unfold PairLocal; infer_instance

set_option maxRecDepth 100000 in
theorem pair_local_0 : ∀ v < 25, PairLocal 0 v := by decide +kernel

theorem pair_codes (p : Nat) (hp : p < 1) (v : Nat) (hv : v < 25) :
    (∀ j < 4, CodeAt (pairStart p v+8*j) (hybFour .x30 (368*(v/5)+32*((v%5+j+1)%5)) (16+128*(2*p)+32*j))) ∧
    (∀ j < 4, CodeAt (pairStart p v+32+8*j) (hybFour .x11 (32*((v/5+j+1)%5)) (16+128*(2*p+1)+32*j))) ∧
    program[pairStart p v+64]? = some (.JAL .x0 (backJump (pairExitWord p v) (pairNext p))) := by
  have loc : PairLocal p v := by
    interval_cases p
    exact pair_local_0 v hv
  obtain ⟨l1, l2, l3⟩ := loc
  refine ⟨fun j hj i hi => ?_, fun j hj i hi => ?_, ?_⟩
  · rw [hyb_four_len] at hi
    rw [Nat.add_assoc, pairs_get p v (8*j+i) (by omega) hv (by omega)]
    exact l1 j hj i hi
  · rw [hyb_four_len] at hi
    rw [show pairStart p v + 32 + 8*j + i = pairStart p v + (32+8*j+i) by omega, pairs_get p v _ (by omega) hv (by omega)]
    exact l2 j hj i hi
  · rw [pairs_get p v 64 (by omega) hv (by omega)]
    exact l3


set_option maxRecDepth 100000 in
theorem quad_variant_codes : ∀ v < 3,
    (∀ t < 2, CodeAt (608+32*v+8*t) (hybFour .x30 (64+32*((v+t+1)%3)) (272+32*t))) ∧
      program[624+32*v]? = some (.JAL .x0 (backJump (624+32*v) 583)) := by
  decide +kernel

theorem hyb_codes :
    program[11]? = some hybJump ∧ CodeAt 527 hybSetup ∧ CodeAt 556 hybSalt ∧
    (∀ p < 1, CodeAt (563+11*p) (pairHeadD p)) ∧ (∀ m < 0, CodeAt (583+14*m) (hybBinD (m+3))) ∧
    CodeAt 604 [.ADDI .x21 .x21 656, .ADDI .x8 .x8 8] ∧ program[606]? = some (.BNE .x8 .x18 7992) ∧
    True :=
  hyb_codes_rest

theorem sext_small (x : Nat) (small : x < 2048) : signExtend12 (BitVec.ofNat 12 x) = BitVec.ofNat 64 x := by
  unfold signExtend12
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
      rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega),
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]

theorem code_one {start : Nat} {code : List Instr} (at_ : CodeAt start code) (i : Nat) (h : i < code.length) :
    program[start+i]? = some code[i] := by
  rw [at_ i h, List.getElem?_eq_getElem h]

/-- One load/store pair: output word `count` is the doubleword at `S + a`. -/
theorem copy_step (init state : MachineState) (source : Nat → Nat) (index : Nat) (x : Reg) (hx : x ≠ .x31)
    (a b S D count : Nat) (ha : a < 2048) (hb : b < 2048)
    (codeL : program[index]? = some (.LD .x31 x (BitVec.ofNat 12 a)))
    (codeS : program[index+1]? = some (.SD .x21 .x31 (BitVec.ofNat 12 b)))
    (pc : state.pc = BitVec.ofNat 64 (4096+4*index))
    (from_ : state.getReg x = BitVec.ofNat 64 S) (to_ : state.getReg .x21 = BitVec.ofNat 64 D)
    (target : D+b = proofBase+8*count) (aligned : (S+a) % 8 = 0) (low : trapdoorBase ≤ S+a)
    (high : S+a+8 ≤ proofBase) (fits : proofBase+8*count+8 ≤ MEMORY_BYTES)
    (named : source count = S+a) (inv : Inv init state source count) :
    let after := execInstrBr (execInstrBr state (.LD .x31 x (BitVec.ofNat 12 a))) (.SD .x21 .x31 (BitVec.ofNat 12 b))
    Runs state after 2 2 ∧ Inv init after source (count+1) ∧ after.pc = BitVec.ofNat 64 (4096+4*(index+2)) ∧
      ∀ r, r ≠ .x31 → after.getReg r = state.getReg r := by
  intro after
  have room : MEMORY_BYTES < 2^64 := by decide
  have below : proofBase ≤ MEMORY_BYTES := by decide
  let loaded := execInstrBr state (.LD .x31 x (BitVec.ofNat 12 a))
  have loadAddress : state.getReg x + signExtend12 (BitVec.ofNat 12 a) = BitVec.ofNat 64 (S+a) := by
    rw [from_, sext_small a ha, ← BitVec.ofNat_add]
  have storeAddress : loaded.getReg .x21 + signExtend12 (BitVec.ofNat 12 b) =
      BitVec.ofNat 64 (proofBase+8*count) := by
    have keep : loaded.getReg .x21 = state.getReg .x21 := by
      simp [loaded, execInstrBr, QOpening.getReg_setReg]
    rw [keep, to_, sext_small b hb, ← BitVec.ofNat_add, target]
  have loadValid : memoryArgumentsValid state (.LD .x31 x (BitVec.ofNat 12 a)) = true := by
    simp only [memoryArgumentsValid, memAccess, loadAddress]
    exact QOpening.aligned_access _ aligned (by omega)
  have storeValid : memoryArgumentsValid loaded (.SD .x21 .x31 (BitVec.ofNat 12 b)) = true := by
    simp only [memoryArgumentsValid, memAccess, storeAddress]
    exact QOpening.aligned_access _ (by have : proofBase % 8 = 0 := by decide
                                        omega) (by omega)
  have loadPC : loaded.pc = BitVec.ofNat 64 (4096+4*(index+1)) :=
    (straight_pc state _ rfl).trans (pc_next _ _ pc)
  have run₁ := runs_one state _ index codeL pc rfl loadValid
  have run₂ := runs_one loaded _ (index+1) codeS loadPC rfl storeValid
  have value : loaded.getReg .x31 = init.getMem (BitVec.ofNat 64 (source count)) := by
    simp only [loaded, execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC]
    simp only [loadAddress, ite_true, ne_eq, reduceCtorEq, not_false_eq_true, and_self, named]
    exact inv.input _ low (by omega) aligned
  have memory : after.mem = (state.setMem (BitVec.ofNat 64 (proofBase+8*count))
      (init.getMem (BitVec.ofNat 64 (source count)))).mem := by
    show (execInstrBr loaded _).mem = _
    simp only [execInstrBr, storeAddress, value]
    rfl
  refine ⟨run₁.trans run₂, ?_, ?_, ?_⟩
  · exact (inv.store fits _ rfl).of_mem memory
  · show (execInstrBr loaded _).pc = _
    rw [straight_pc loaded _ rfl, loadPC, pc_next _ _ rfl]
  · intro r other
    show (execInstrBr loaded _).getReg r = _
    simp [loaded, execInstrBr, QOpening.getReg_setReg, QOpening.getReg_setMem, Ne.symm other]

theorem hyb_four_eq (x : Reg) (src off : Nat) : hybFour x src off =
    [.LD .x31 x (BitVec.ofNat 12 src), .SD .x21 .x31 (BitVec.ofNat 12 off),
     .LD .x31 x (BitVec.ofNat 12 (src+8)), .SD .x21 .x31 (BitVec.ofNat 12 (off+8)),
     .LD .x31 x (BitVec.ofNat 12 (src+16)), .SD .x21 .x31 (BitVec.ofNat 12 (off+16)),
     .LD .x31 x (BitVec.ofNat 12 (src+24)), .SD .x21 .x31 (BitVec.ofNat 12 (off+24))] := by
  simp [hybFour, List.range_succ]

/-- Four load/store pairs copy the doublewords `S + src + 8 w` to output words `count + w`. -/
theorem four_run (init : MachineState) (source : Nat → Nat) (start : Nat) (x : Reg) (hx : x ≠ .x31)
    (hx21 : x ≠ .x21) (src off S D count : Nat) (code : CodeAt start (hybFour x src off))
    (hs : src+24 < 2048) (ho : off+24 < 2048) (state : MachineState)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*start))
    (from_ : state.getReg x = BitVec.ofNat 64 S) (to_ : state.getReg .x21 = BitVec.ofNat 64 D)
    (target : D+off = proofBase+8*count) (aligned : (S+src) % 8 = 0) (low : trapdoorBase ≤ S+src)
    (high : S+src+32 ≤ proofBase) (fits : proofBase+8*count+32 ≤ MEMORY_BYTES)
    (named : ∀ w < 4, source (count+w) = S+src+8*w) (inv : Inv init state source count) :
    let after := (hybFour x src off).foldl execInstrBr state
    Runs state after 8 8 ∧ Inv init after source (count+4) ∧ after.pc = BitVec.ofNat 64 (4096+4*(start+8)) ∧
      ∀ r, r ≠ .x31 → after.getReg r = state.getReg r := by
  intro after
  have c := code
  rw [hyb_four_eq] at c
  have cl (i : Nat) (h : i < 8) := code_one c i (by simpa using h)
  obtain ⟨r1, i1, p1, k1⟩ := copy_step init state source start x hx src off S D count (by omega) (by omega)
    (cl 0 (by decide)) (cl 1 (by decide)) pc from_ to_ target aligned low (by omega) (by omega)
    (by simpa using named 0 (by decide)) inv
  let s1 := execInstrBr (execInstrBr state (.LD .x31 x (BitVec.ofNat 12 src))) (.SD .x21 .x31 (BitVec.ofNat 12 off))
  obtain ⟨r2, i2, p2, k2⟩ := copy_step init s1 source (start+2) x hx (src+8) (off+8) S D (count+1) (by omega)
    (by omega) (cl 2 (by decide)) (cl 3 (by decide)) p1 ((k1 x hx).trans from_) ((k1 .x21 (by decide)).trans to_)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [named 1 (by decide)]; omega) i1
  let s2 := execInstrBr (execInstrBr s1 (.LD .x31 x (BitVec.ofNat 12 (src+8)))) (.SD .x21 .x31 (BitVec.ofNat 12 (off+8)))
  obtain ⟨r3, i3, p3, k3⟩ := copy_step init s2 source (start+2+2) x hx (src+16) (off+16) S D (count+1+1) (by omega)
    (by omega) (cl 4 (by decide)) (cl 5 (by decide)) p2 ((k2 x hx).trans ((k1 x hx).trans from_))
    ((k2 .x21 (by decide)).trans ((k1 .x21 (by decide)).trans to_))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [named 2 (by decide)]; omega) i2
  let s3 := execInstrBr (execInstrBr s2 (.LD .x31 x (BitVec.ofNat 12 (src+16)))) (.SD .x21 .x31 (BitVec.ofNat 12 (off+16)))
  obtain ⟨r4, i4, p4, k4⟩ := copy_step init s3 source (start+2+2+2) x hx (src+24) (off+24) S D (count+1+1+1) (by omega)
    (by omega) (cl 6 (by decide)) (cl 7 (by decide)) p3 ((k3 x hx).trans ((k2 x hx).trans ((k1 x hx).trans from_)))
    ((k3 .x21 (by decide)).trans ((k2 .x21 (by decide)).trans ((k1 .x21 (by decide)).trans to_)))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [named 3 (by decide)]; omega) i3
  have shape : after = execInstrBr (execInstrBr s3 (.LD .x31 x (BitVec.ofNat 12 (src+24))))
      (.SD .x21 .x31 (BitVec.ofNat 12 (off+24))) := by
    show List.foldl execInstrBr state (hybFour x src off) = _
    rw [hyb_four_eq]; rfl
  rw [shape]
  refine ⟨(((r1.trans r2).trans r3).trans r4).cast rfl rfl, by simpa using i4, by rw [p4], ?_⟩
  intro r h
  rw [k4 r h, k3 r h, k2 r h, k1 r h]

/-! ### Jumps -/

theorem CodeAt.left {start : Nat} {a b : List Instr} (h : CodeAt start (a ++ b)) : CodeAt start a :=
  fun i hi => by rw [h i (by simp; omega), List.getElem?_append_left hi]

theorem CodeAt.right {start : Nat} {a b : List Instr} (h : CodeAt start (a ++ b)) :
    CodeAt (start+a.length) b := fun i hi => by
  have := h (a.length+i) (by simp; omega)
  rw [show start+a.length+i = start+(a.length+i) by omega, this,
    List.getElem?_append_right (by omega)]
  simp

theorem runs_jump (state : MachineState) (instruction : Instr) (index : Nat)
    (code : program[index]? = some instruction) (pc : state.pc = BitVec.ofNat 64 (4096+4*index))
    (step : ordinaryStep state (.base instruction) = some (execInstrBr state instruction))
    (one : instructionCycles (.base instruction) = 1) :
    Runs state (execInstrBr state instruction) 1 1 := by
  intro fuel coins
  rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ _ (fetch_program _ index _ code pc) step, one]

theorem jalr_zero (s : MachineState) (rs : Reg) (imm : BitVec 12) :
    execInstrBr s (.JALR .x0 rs imm) = s.setPC ((s.getReg rs + signExtend12 imm) &&& ~~~1#64) := by
  simp only [execInstrBr]
  congr 1

theorem jal_zero (s : MachineState) (imm : BitVec 21) :
    execInstrBr s (.JAL .x0 imm) = s.setPC (s.pc + signExtend21 imm) := by
  simp only [execInstrBr]
  congr 1

/-- The dispatch of 5-ary level `k`: `x7 = 256 d + 4096 hi`, and the `jalr` target is variant `d`. -/
theorem penta_dispatch (k : Nat) (hk : k < 2) (t : MachineState) (d : Nat) (hd : d < 5)
    (x25 : t.getReg .x25 = BitVec.ofNat 64 d) :
    let u := ([.SLLI .x7 .x25 8, .LUI .x28 (dispHi k), .ADD .x7 .x7 .x28] : List Instr).foldl execInstrBr t
    (u.getReg .x7 + signExtend12 (dispLo k)) &&& ~~~1#64 = BitVec.ofNat 64 (4096+4*levelVariantStart k d) ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · simp only [u, List.foldl_cons, List.foldl_nil, execInstrBr, QOpening.getReg_setReg,
      MachineState.getReg_setPC, x25, reduceCtorEq, ne_eq, not_false_eq_true, and_true, true_and,
      and_false, false_and, ite_true, ite_false, and_self]
    interval_cases k <;> interval_cases d <;> decide
  · intro r h1 h2
    simp [u, execInstrBr, Ne.symm h1, Ne.symm h2]

theorem pair_dispatch (p : Nat) (hp : p < 1) (t : MachineState) (d : Nat) (hd : d < 25)
    (x25 : t.getReg .x25 = BitVec.ofNat 64 d) :
    let u := ([.SLLI .x7 .x25 9, .LUI .x28 (pairHi p), .ADD .x7 .x7 .x28] : List Instr).foldl execInstrBr t
    (u.getReg .x7 + signExtend12 0) &&& ~~~1#64 = BitVec.ofNat 64 (4096+4*pairStart p d) ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · simp only [u, List.foldl_cons, List.foldl_nil, execInstrBr, QOpening.getReg_setReg,
      MachineState.getReg_setPC, x25, reduceCtorEq, ne_eq, not_false_eq_true, and_true, true_and,
      and_false, false_and, ite_true, ite_false, and_self]
    interval_cases p <;> interval_cases d <;> decide
  · intro r h1 h2
    simp [u, execInstrBr, Ne.symm h1, Ne.symm h2]

theorem pair_back (p d : Nat) (hp : p < 1) (hd : d < 25) :
    BitVec.ofNat 64 (4096+4*(pairStart p d+32+8*(3+1))) + signExtend21 (backJump (pairExitWord p d) (pairNext p)) =
      BitVec.ofNat 64 (4096+4*(563+11*(p+1))) := by
  interval_cases p <;> interval_cases d <;> decide

theorem quad_dispatch (t : MachineState) (d : Nat) (hd : d < 3)
    (x25 : t.getReg .x25 = BitVec.ofNat 64 d) :
    let u := ([.SLLI .x7 .x25 7, .LUI .x28 2, .ADD .x7 .x7 .x28] : List Instr).foldl execInstrBr t
    (u.getReg .x7 + signExtend12 (-1664)) &&& ~~~1#64 = BitVec.ofNat 64 (4096+4*(608+32*d)) ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · simp only [u, List.foldl_cons, List.foldl_nil, execInstrBr, QOpening.getReg_setReg,
      MachineState.getReg_setPC, x25, reduceCtorEq, ne_eq, not_false_eq_true, and_true, true_and,
      and_false, false_and, ite_true, ite_false, and_self]
    interval_cases d <;> decide
  · intro r h1 h2
    simp [u, execInstrBr, Ne.symm h1, Ne.symm h2]

theorem quad_back (d : Nat) (hd : d < 3) :
    BitVec.ofNat 64 (4096+4*(608+32*d+8*(1+1))) + signExtend21 (backJump (624+32*d) 583) =
      BitVec.ofNat 64 (4096+4*583) := by
  interval_cases d <;> decide

/-! ### Register arithmetic -/

theorem hyb_lui (k : Nat) (hk : k < 17) (T : Nat) :
    ((hybPage k).zeroExtend 32 <<< 12).signExtend 64 + BitVec.ofNat 64 T =
      BitVec.ofNat 64 (pentaGroupBase k+40+T) := by
  rw [hyb_page k hk, ← BitVec.ofNat_add]

theorem and_one (n : Nat) (small : n < 2^64) :
    BitVec.ofNat 64 n &&& signExtend12 1#12 = BitVec.ofNat 64 (n%2) := by
  rw [show signExtend12 1#12 = BitVec.ofNat 64 1 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, word_lt n small, word_lt 1 (by decide), word_lt _ (by omega), Nat.and_one_is_mod]

theorem shr_one (n : Nat) (small : n < 2^64) :
    BitVec.ofNat 64 n >>> (1#6).toNat = BitVec.ofNat 64 (n/2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, word_lt n small, word_lt _ (by omega), Nat.shiftRight_eq_div_pow]
  rfl

theorem shl_five (m : Nat) (small : m < 2^40) : BitVec.ofNat 64 m <<< (5#6).toNat = BitVec.ofNat 64 (32*m) :=
  shift_slot m small

theorem mul368 (q : Nat) (small : q < 2^40) : BitVec.ofNat 64 q * 368#64 = BitVec.ofNat 64 (368*q) :=
  mul_width q small

theorem shr1 (n : Nat) (small : n < 2^64) : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n/2) := shr_one n small

theorem shr2 (n : Nat) (small : n < 2^64) : BitVec.ofNat 64 n >>> 2 = BitVec.ofNat 64 (n/4) := shr_two n small

theorem and1 (n : Nat) (small : n < 2^64) : BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (n%2) := by
  have := and_one n small
  rwa [show signExtend12 1#12 = 1#64 by decide] at this

theorem sub_nat (a b : Nat) (h : b ≤ a) (ha : a < 2^64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a-b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, word_lt a ha, word_lt b (by omega), word_lt _ (by omega)]
  omega

theorem add_nat (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a+b) :=
  (BitVec.ofNat_add a b).symm

/-- Registers preserved through a record, apart from the scratch registers. -/
def Scratch (r : Reg) : Prop := r = .x6 ∨ r = .x7 ∨ r = .x25 ∨ r = .x28 ∨ r = .x30 ∨ r = .x31 ∨ r = .x29

/-! ### A 5-ary level -/

def pentaHead (k : Nat) : List Instr := (hybPenta k).take 6

theorem penta_head_eq (k : Nat) : pentaHead k =
    [.LUI .x28 (hybPage k), .ADD .x28 .x28 .x9, .REMU .x25 .x6 .x19, .DIVU .x6 .x6 .x19,
     .MUL .x30 .x6 .x23, .ADD .x30 .x30 .x28] := rfl

theorem penta_head_regs (k : Nat) (hk : k < 2) (t : MachineState) (n : Nat) (hn : n < 2^40)
    (x6 : t.getReg .x6 = BitVec.ofNat 64 n) (x9 : t.getReg .x9 = BitVec.ofNat 64 trapdoorBase)
    (x19 : t.getReg .x19 = BitVec.ofNat 64 5) (x23 : t.getReg .x23 = BitVec.ofNat 64 368) :
    let u := (pentaHead k).foldl execInstrBr t
    u.getReg .x25 = BitVec.ofNat 64 (n%5) ∧ u.getReg .x6 = BitVec.ofNat 64 (n/5) ∧
      u.getReg .x30 = BitVec.ofNat 64 (368*(n/5)+(pentaGroupBase k+40+trapdoorBase)) ∧
      (∀ r, ¬ Scratch r → u.getReg r = t.getReg r) := by
  intro u
  have e : u = (pentaHead k).foldl execInstrBr t := rfl
  rw [penta_head_eq] at e
  simp only [List.foldl_cons, List.foldl_nil] at e
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]; simp [execInstrBr, x6, x19, remu_five n hn]
  · rw [e]; simp [execInstrBr, x6, x19, divu_five n hn]
  · rw [e]; simp [execInstrBr, x6, x9, x19, x23, divu_five n hn, mul368 (n/5) (by omega), hyb_lui k (by omega)]
    rw [add_nat]
  · intro r hr
    unfold Scratch at hr
    rw [e]
    simp only [execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC]
    have a : r ≠ .x6 := fun h => hr (Or.inl h)
    have b : r ≠ .x25 := fun h => hr (Or.inr (Or.inr (Or.inl h)))
    have c : r ≠ .x28 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have d : r ≠ .x30 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    simp [Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]

def siblingHead (j : Nat) : List Instr :=
  [.ADDI .x7 .x25 (BitVec.ofNat 12 (j+1)), .REMU .x7 .x7 .x19, .SLLI .x7 .x7 5, .ADD .x7 .x7 .x30]

theorem sibling_head_regs (j : Nat) (hj : j < 4) (t : MachineState) (d X : Nat) (hd : d < 5)
    (x25 : t.getReg .x25 = BitVec.ofNat 64 d) (x19 : t.getReg .x19 = BitVec.ofNat 64 5)
    (x30 : t.getReg .x30 = BitVec.ofNat 64 X) :
    let u := (siblingHead j).foldl execInstrBr t
    u.getReg .x7 = BitVec.ofNat 64 (32*((d+(j+1))%5)+X) ∧ (∀ r, r ≠ .x7 → u.getReg r = t.getReg r) := by
  intro u
  have e : u = (siblingHead j).foldl execInstrBr t := rfl
  simp only [siblingHead, List.foldl_cons, List.foldl_nil] at e
  refine ⟨?_, ?_⟩
  · rw [e]
    simp [execInstrBr, x25, x19, x30, sext_small (j+1) (by omega), add_nat, remu_five _ (by omega : d+(j+1) < 2^40),
      shift_slot _ (by omega : (d+(j+1))%5 < 2^40)]
  · intro r hr
    rw [e]
    simp [execInstrBr, Ne.symm hr]

/-! ### A binary level -/

def binHead (k : Nat) : List Instr := (hybBin k).take 8

theorem bin_head_eq (k : Nat) : binHead k =
    [.LUI .x28 (hybPage k), .ADD .x28 .x28 .x9, .ANDI .x7 .x6 1, .SRLI .x6 .x6 1,
     .MUL .x30 .x6 .x23, .ADD .x30 .x30 .x28, .SLLI .x7 .x7 5, .SUB .x30 .x30 .x7] := rfl

theorem bin_head_regs (k : Nat) (hk : k < 16) (t : MachineState) (n : Nat) (hn : n < 2^40)
    (x6 : t.getReg .x6 = BitVec.ofNat 64 n) (x9 : t.getReg .x9 = BitVec.ofNat 64 trapdoorBase)
    (x23 : t.getReg .x23 = BitVec.ofNat 64 368) :
    let u := (binHead k).foldl execInstrBr t
    u.getReg .x6 = BitVec.ofNat 64 (n/2) ∧
      u.getReg .x30 = BitVec.ofNat 64 (368*(n/2)+(pentaGroupBase k+40+trapdoorBase)-32*(n%2)) ∧
      (∀ r, ¬ Scratch r → u.getReg r = t.getReg r) := by
  intro u
  have e : u = (binHead k).foldl execInstrBr t := rfl
  rw [bin_head_eq] at e
  simp only [List.foldl_cons, List.foldl_nil] at e
  have base : pentaGroupBase k+40+trapdoorBase < 2^40 := by
    have : pentaGroupBase k ≤ 1728786392 := by interval_cases k <;> decide
    rw [tb_val]; omega
  have mod2 : n%2 < 2 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; simp [execInstrBr, x6, shr1 n (by omega)]
  · rw [e]
    simp [execInstrBr, x6, x9, x23, shr1 n (by omega), mul368 (n/2) (by omega), hyb_lui k (by omega)]
    rw [and_one n (by omega), shift_slot (n%2) (by omega), add_nat,
      sub_nat _ _ (by rw [tb_val] at base ⊢; omega) (by omega)]
  · intro r hr
    unfold Scratch at hr
    rw [e]
    simp only [execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC]
    have a : r ≠ .x6 := fun h => hr (Or.inl h)
    have a7 : r ≠ .x7 := fun h => hr (Or.inr (Or.inl h))
    have c : r ≠ .x28 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have d : r ≠ .x30 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    simp [Ne.symm a, Ne.symm a7, Ne.symm c, Ne.symm d]

/-! ### Level blocks -/

theorem base_bound (k : Nat) (hk : k < 22) : pentaGroupBase k+368*pentaCount (k+1) ≤ 1728786760 :=
  group_room k hk


theorem not_scratch_regs : ¬ Scratch .x8 ∧ ¬ Scratch .x9 ∧ ¬ Scratch .x15 ∧ ¬ Scratch .x18 ∧ ¬ Scratch .x19 ∧
    ¬ Scratch .x21 ∧ ¬ Scratch .x22 ∧ ¬ Scratch .x23 := by
  unfold Scratch; decide

theorem hyb_penta_split (k : Nat) : hybPenta k = pentaHead k ++
    ((siblingHead 0 ++ hybFour .x7 0 (16+128*k+32*0)) ++ ((siblingHead 1 ++ hybFour .x7 0 (16+128*k+32*1)) ++
    ((siblingHead 2 ++ hybFour .x7 0 (16+128*k+32*2)) ++ (siblingHead 3 ++ hybFour .x7 0 (16+128*k+32*3))))) := by
  simp [hybPenta, pentaHead, hybSibling, siblingHead, List.range_succ]

/-- Registers fixed during a record. -/
structure Fixed (positions : Positions) (o : Nat) (t : MachineState) : Prop where
  x8 : t.getReg .x8 = BitVec.ofNat 64 (indicesBase+8*o)
  x9 : t.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  x15 : t.getReg .x15 = BitVec.ofNat 64 proofBase
  x18 : t.getReg .x18 = BitVec.ofNat 64 (indicesBase+8*positions.card)
  x19 : t.getReg .x19 = BitVec.ofNat 64 5
  x21 : t.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(82*o))
  x22 : t.getReg .x22 = BitVec.ofNat 64 nonceBase
  x23 : t.getReg .x23 = BitVec.ofNat 64 368
  bases : ∀ k < 13, t.getReg (baseR k) = BitVec.ofNat 64 (pentaGroupBase k+40+trapdoorBase)
  x1 : t.getReg .x1 = BitVec.ofNat 64 25

theorem base_not_scratch (k : Nat) (hk : k < 13) : ¬ Scratch (baseR k) := by
  interval_cases k <;> (unfold Scratch; decide)

theorem Fixed.keep {positions : Positions} {o : Nat} {t u : MachineState} (f : Fixed positions o t)
    (same : ∀ r, ¬ Scratch r → u.getReg r = t.getReg r) : Fixed positions o u := by
  obtain ⟨a, b, c, d, e, g, h, i⟩ := not_scratch_regs
  exact ⟨(same _ a).trans f.x8, (same _ b).trans f.x9, (same _ c).trans f.x15, (same _ d).trans f.x18,
    (same _ e).trans f.x19, (same _ g).trans f.x21, (same _ h).trans f.x22, (same _ i).trans f.x23,
    fun k hk => (same _ (base_not_scratch k hk)).trans (f.bases k hk),
    (same .x1 (by unfold Scratch; decide)).trans f.x1⟩

theorem scratch_of_ne {r : Reg} (h : ¬ Scratch r) : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x25 ∧ r ≠ .x28 ∧ r ≠ .x30 ∧ r ≠ .x31 ∧ r ≠ .x29 := by
  unfold Scratch at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> exact h (by simp [e])

/-! ### Heads reading a hoisted level base -/

def headB (k : Nat) : List Instr :=
  [.REMU .x25 .x6 .x19, .DIVU .x6 .x6 .x19, .MUL .x30 .x6 .x23, .ADD .x30 .x30 (baseR k)]

theorem base_ne (k : Nat) (hk : k < 13) : baseR k ≠ .x6 ∧ baseR k ≠ .x7 ∧ baseR k ≠ .x25 ∧ baseR k ≠ .x29 ∧
    baseR k ≠ .x30 ∧ baseR k ≠ .x28 ∧ baseR k ≠ .x31 := by
  interval_cases k <;> decide

theorem head_b_regs (k : Nat) (hk : k < 13) (t : MachineState) (n B : Nat) (hn : n < 2^40) (hB : B < 2^63)
    (x6 : t.getReg .x6 = BitVec.ofNat 64 n) (x19 : t.getReg .x19 = BitVec.ofNat 64 5)
    (x23 : t.getReg .x23 = BitVec.ofNat 64 368) (xb : t.getReg (baseR k) = BitVec.ofNat 64 B) :
    let u := (headB k).foldl execInstrBr t
    u.getReg .x25 = BitVec.ofNat 64 (n%5) ∧ u.getReg .x6 = BitVec.ofNat 64 (n/5) ∧
      u.getReg .x30 = BitVec.ofNat 64 (368*(n/5)+B) ∧
      (∀ r, ¬ Scratch r → u.getReg r = t.getReg r) := by
  intro u
  obtain ⟨b6, -, b25, -, b30, -, -⟩ := base_ne k hk
  have e : u = (headB k).foldl execInstrBr t := rfl
  simp only [headB, List.foldl_cons, List.foldl_nil] at e
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]; simp [execInstrBr, x6, x19, remu_five n hn]
  · rw [e]; simp [execInstrBr, x6, x19, divu_five n hn]
  · rw [e]; simp [execInstrBr, x6, x19, x23, divu_five n hn, mul368 (n/5) (by omega), Ne.symm b6, Ne.symm b25,
      Ne.symm b30, xb]
    rw [add_nat]
  · intro r hr
    unfold Scratch at hr
    rw [e]
    simp only [execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC]
    have a : r ≠ .x6 := fun h => hr (Or.inl h)
    have b : r ≠ .x25 := fun h => hr (Or.inr (Or.inr (Or.inl h)))
    have d : r ≠ .x30 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    simp [Ne.symm a, Ne.symm b, Ne.symm d]

theorem penta_d_split (k : Nat) : hybPentaD k = headB k ++
    ([.SLLI .x7 .x25 8, .LUI .x28 (dispHi k), .ADD .x7 .x7 .x28] ++ [.JALR .x0 .x7 (dispLo k)]) := rfl

theorem head_b_length (k : Nat) : (headB k).length = 4 := rfl

/-! ### A dispatching level pair -/

theorem divu_25 (n : Nat) (small : n < 2^40) :
    rv64_divu (BitVec.ofNat 64 n) (BitVec.ofNat 64 25) = BitVec.ofNat 64 (n/25) := by
  unfold rv64_divu
  rw [if_neg (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, word_lt n (by omega), word_lt 25 (by decide), word_lt _ (by omega)]

theorem remu_25 (n : Nat) (small : n < 2^40) :
    rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 25) = BitVec.ofNat 64 (n%25) := by
  unfold rv64_remu
  rw [if_neg (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, word_lt n (by omega), word_lt 25 (by decide), word_lt _ (by omega)]

theorem shl_two (m : Nat) (small : m < 2^50) : BitVec.ofNat 64 m <<< (2 : Nat) = BitVec.ofNat 64 (4*m) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, word_lt _ (by omega), word_lt _ (by omega), Nat.shiftLeft_eq]
  show m*2^2 % 2^64 = _
  omega

def pairHeadB (p : Nat) : List Instr :=
  [.REMU .x25 .x6 .x1, .DIVU .x6 .x6 .x1, .MUL .x10 .x6 .x23, .ADD .x11 .x10 (baseR (2*p+1)),
   .SLLI .x7 .x10 2, .ADD .x7 .x7 .x10, .ADD .x30 .x7 (baseR (2*p))]

theorem pair_d_split (p : Nat) : pairHeadD p = pairHeadB p ++
    ([.SLLI .x7 .x25 9, .LUI .x28 (pairHi p), .ADD .x7 .x7 .x28] ++ [.JALR .x0 .x7 0]) := rfl

theorem pair_head_length (p : Nat) : (pairHeadB p).length = 7 := rfl

/-- Registers a pair may change besides the scratch ones. -/
def Scratch2 (r : Reg) : Prop := Scratch r ∨ r = .x10 ∨ r = .x11

theorem pair_head_regs (p : Nat) (hp : p < 1) (t : MachineState) (n B0 B1 : Nat) (hn : n < 2^40)
    (hB0 : B0 < 2^41) (hB1 : B1 < 2^41)
    (x6 : t.getReg .x6 = BitVec.ofNat 64 n) (x1 : t.getReg .x1 = BitVec.ofNat 64 25)
    (x23 : t.getReg .x23 = BitVec.ofNat 64 368)
    (xb0 : t.getReg (baseR (2*p)) = BitVec.ofNat 64 B0) (xb1 : t.getReg (baseR (2*p+1)) = BitVec.ofNat 64 B1) :
    let u := (pairHeadB p).foldl execInstrBr t
    u.getReg .x25 = BitVec.ofNat 64 (n%25) ∧ u.getReg .x6 = BitVec.ofNat 64 (n/25) ∧
      u.getReg .x11 = BitVec.ofNat 64 (368*(n/25)+B1) ∧ u.getReg .x30 = BitVec.ofNat 64 (1840*(n/25)+B0) ∧
      (∀ r, ¬ Scratch2 r → u.getReg r = t.getReg r) := by
  intro u
  have e : u = (pairHeadB p).foldl execInstrBr t := rfl
  have q_small : n/25 < 2^40 := by omega
  have m_eq : BitVec.ofNat 64 (n/25) * BitVec.ofNat 64 368 = BitVec.ofNat 64 (368*(n/25)) := mul_width _ q_small
  interval_cases p <;>
  · simp only [pairHeadB, List.foldl_cons, List.foldl_nil] at e
    simp only [baseR] at xb0 xb1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [e]; simp [execInstrBr, x6, x1, remu_25 n hn]
    · rw [e]; simp [execInstrBr, x6, x1, divu_25 n hn]
    · rw [e]; simp [execInstrBr, x6, x1, x23, divu_25 n hn, m_eq, baseR, xb1]
      rw [add_nat]
    · rw [e]; simp [execInstrBr, x6, x1, x23, divu_25 n hn, m_eq, baseR, xb0]
      rw [shl_two _ (by omega), add_nat, add_nat]
      congr 1; omega
    · intro r hr
      unfold Scratch2 Scratch at hr
      rw [e]
      simp only [execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC]
      have a : r ≠ .x6 := fun h => hr (Or.inl (Or.inl h))
      have a7 : r ≠ .x7 := fun h => hr (Or.inl (Or.inr (Or.inl h)))
      have b : r ≠ .x25 := fun h => hr (Or.inl (Or.inr (Or.inr (Or.inl h))))
      have d : r ≠ .x30 := fun h => hr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      have g : r ≠ .x10 := fun h => hr (Or.inr (Or.inl h))
      have g2 : r ≠ .x11 := fun h => hr (Or.inr (Or.inr h))
      simp [Ne.symm a, Ne.symm a7, Ne.symm b, Ne.symm d, Ne.symm g, Ne.symm g2]

theorem base_not_scratch2 (k : Nat) (hk : k < 13) : ¬ Scratch2 (baseR k) := by
  interval_cases k <;> (unfold Scratch2 Scratch; decide)

theorem Fixed.keep2 {positions : Positions} {o : Nat} {t u : MachineState} (f : Fixed positions o t)
    (same : ∀ r, ¬ Scratch2 r → u.getReg r = t.getReg r) : Fixed positions o u :=
  ⟨(same .x8 (by unfold Scratch2 Scratch; decide)).trans f.x8, (same .x9 (by unfold Scratch2 Scratch; decide)).trans f.x9,
   (same .x15 (by unfold Scratch2 Scratch; decide)).trans f.x15, (same .x18 (by unfold Scratch2 Scratch; decide)).trans f.x18,
   (same .x19 (by unfold Scratch2 Scratch; decide)).trans f.x19, (same .x21 (by unfold Scratch2 Scratch; decide)).trans f.x21,
   (same .x22 (by unfold Scratch2 Scratch; decide)).trans f.x22, (same .x23 (by unfold Scratch2 Scratch; decide)).trans f.x23,
   fun k hk => (same _ (base_not_scratch2 k hk)).trans (f.bases k hk),
   (same .x1 (by unfold Scratch2 Scratch; decide)).trans f.x1⟩

theorem scratch2_of_scratch {r : Reg} (h : ¬ Scratch2 r) : ¬ Scratch r := fun hs => h (Or.inl hs)

set_option maxHeartbeats 40000000 in
/-- A dispatching level pair `(2p, 2p+1)`: head, dispatch, the variant's eight copy blocks and its return jump. -/
theorem pair_level (init : MachineState) (positions : Positions) (o p : Nat) (hp : p < 1)
    (present : o < positions.card) (card : positions.card ≤ LENGTH) (t : MachineState)
    (pc : t.pc = BitVec.ofNat 64 (4096+4*(563+11*p)))
    (x6 : t.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/5^(2*p))) (fixed : Fixed positions o t)
    (inv : Inv init t (wordSource positions) (82*o+2+32*p)) :
    ∃ u, Runs t u 76 85 ∧ Inv init u (wordSource positions) (82*o+2+32*(p+1)) ∧
      u.pc = BitVec.ofNat 64 (4096+4*(563+11*(p+1))) ∧
      u.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/5^(2*(p+1))) ∧ Fixed positions o u := by
  let i := ordinalIndex positions o
  have hi : i < LENGTH := ordinal_index_lt positions o
  have hL : LENGTH = 16777216 := rfl
  have codes := (hyb_codes.2.2.2.1) p hp
  rw [pair_d_split] at codes
  have headCode : CodeAt (563+11*p) (pairHeadB p) := codes.left
  have restCode := codes.right
  rw [pair_head_length] at restCode
  have dispCode := restCode.left
  have jalrCode := (restCode.right) 0 (by simp)
  simp only [List.length_cons, List.length_nil] at jalrCode
  -- the digits
  have n_small : i/5^(2*p) < 2^40 := by
    have := Nat.div_le_self i (5^(2*p)); omega
  have e1 : i/5^(2*p+1) = i/5^(2*p)/5 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have e2 : i/5^(2*(p+1)) = i/5^(2*p)/25 := by
    rw [show 2*(p+1) = 2*p+2 by ring, pow_add, Nat.div_div_eq_div_mul]; norm_num
  have e2' : i/5^(2*p+1+1) = i/5^(2*p)/25 := by rw [show 2*p+1+1 = 2*(p+1) by ring, e2]
  -- the head
  have bk0 : pentaGroupBase (2*p) ≤ 1550966744 := by interval_cases p <;> decide
  have bk1 : pentaGroupBase (2*p+1) ≤ 1550966744 := by interval_cases p <;> decide
  have tb := tb_val
  let h0 := (pairHeadB p).foldl execInstrBr t
  have run0 : Runs t h0 7 16 := (runs_pure _ _ t headCode pc rfl).cast rfl (by
    simp [pairHeadB, cost, instructionCycles])
  obtain ⟨r25, r6, r11, r30, keep0⟩ := pair_head_regs p hp t (i/5^(2*p)) _ _ n_small (by omega) (by omega) x6 fixed.x1
    fixed.x23 (fixed.bases (2*p) (by omega)) (fixed.bases (2*p+1) (by omega))
  have pc0 : h0.pc = BitVec.ofNat 64 (4096+4*(563+11*p+7)) := by
    rw [pure_pc _ _ rfl, pc, pc_offset, pair_head_length]
  have f0 : Fixed positions o h0 := fixed.keep2 keep0
  -- the dispatch
  let h1 := ([.SLLI .x7 .x25 9, .LUI .x28 (pairHi p), .ADD .x7 .x7 .x28] : List Instr).foldl execInstrBr h0
  have run1 : Runs h0 h1 3 3 := (runs_pure _ _ h0 dispCode pc0 rfl).cast rfl (by
    simp [cost, instructionCycles])
  have pc1 : h1.pc = BitVec.ofNat 64 (4096+4*(563+11*p+7+3)) := by
    rw [pure_pc _ _ rfl, pc0, pc_offset]; rfl
  obtain ⟨target, keep1⟩ := pair_dispatch p hp h0 (i/5^(2*p)%25) (Nat.mod_lt _ (by decide)) r25
  have f1 : Fixed positions o h1 := f0.keep (fun r hr => keep1 r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  let h2 := execInstrBr h1 (.JALR .x0 .x7 0)
  have run2 : Runs h1 h2 1 1 :=
    runs_jump h1 _ (563+11*p+7+3) (by simpa using jalrCode) pc1 rfl rfl
  have pc2 : h2.pc = BitVec.ofNat 64 (4096+4*(pairStart p (i/5^(2*p)%25)+8*0)) := by
    show (execInstrBr h1 (.JALR .x0 .x7 0)).pc = _
    rw [jalr_zero, set_pc_pc, show pairStart p (i/5^(2*p)%25)+8*0 = pairStart p (i/5^(2*p)%25) by omega]
    exact target
  have k2 : ∀ r, h2.getReg r = h1.getReg r := by
    intro r; show (execInstrBr h1 (.JALR .x0 .x7 0)).getReg r = _
    rw [jalr_zero]; simp
  have m2 : h2.mem = h1.mem := by
    show (execInstrBr h1 (.JALR .x0 .x7 0)).mem = _
    rw [jalr_zero, set_pc_mem]
  have f2 : Fixed positions o h2 := f1.keep (fun r _ => k2 r)
  have x30₂ : h2.getReg .x30 = BitVec.ofNat 64 (1840*(i/5^(2*p)/25)+(pentaGroupBase (2*p)+40+trapdoorBase)) := by
    rw [k2, keep1 _ (by decide) (by decide), r30]
  have x11₂ : h2.getReg .x11 = BitVec.ofNat 64 (368*(i/5^(2*p)/25)+(pentaGroupBase (2*p+1)+40+trapdoorBase)) := by
    rw [k2, keep1 _ (by decide) (by decide), r11]
  have inv2 : Inv init h2 (wordSource positions) (82*o+2+32*p) :=
    (inv.of_mem (by rw [m2, pure_mem _ _ rfl, pure_mem _ _ rfl]))
  obtain ⟨vcA, vcB, vj⟩ := pair_codes p hp (i/5^(2*p)%25) (Nat.mod_lt _ (by decide))
  -- group facts
  have countA := div_lt_count i hi (2*p+1)
  rw [place_value_low (2*p+1) (by omega)] at countA
  have countB := div_lt_count i hi (2*p+1+1)
  rw [place_value_low (2*p+1+1) (by omega)] at countB
  have roomA := base_bound (2*p) (by omega)
  have roomB := base_bound (2*p+1) (by omega)
  have alA := group_aligned (2*p) (by omega)
  have alB := group_aligned (2*p+1) (by omega)
  have pb := pb_val
  -- copy blocks of level 2p (from x30, group offset 368 (v / 5))
  have sibA (j : Nat) (hj : j < 4) (v : MachineState)
      (pcv : v.pc = BitVec.ofNat 64 (4096+4*(pairStart p (i/5^(2*p)%25)+8*j)))
      (v30 : v.getReg .x30 = BitVec.ofNat 64 (1840*(i/5^(2*p)/25)+(pentaGroupBase (2*p)+40+trapdoorBase)))
      (v21 : v.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(82*o)))
      (invv : Inv init v (wordSource positions) (82*o+2+16*(2*p)+4*j)) :
      let w := (hybFour .x30 (368*(i/5^(2*p)%25/5)+32*((i/5^(2*p)%25%5+j+1)%5)) (16+128*(2*p)+32*j)).foldl execInstrBr v
      Runs v w 8 8 ∧ Inv init w (wordSource positions) (82*o+2+16*(2*p)+4*(j+1)) ∧
        w.pc = BitVec.ofNat 64 (4096+4*(pairStart p (i/5^(2*p)%25)+8*(j+1))) ∧
        (∀ r, r ≠ .x31 → w.getReg r = v.getReg r) := by
    intro w
    let slot := (i/5^(2*p)%25%5+j+1)%5
    have slotLt : slot < 5 := Nat.mod_lt _ (by decide)
    have gLt : i/5^(2*p)/5+1 ≤ pentaCount (2*p+1) := by rw [← e1]; exact countA
    have gb : 368*(i/5^(2*p)/5)+368 ≤ 368*pentaCount (2*p+1) := by
      have := Nat.mul_le_mul_left 368 gLt; omega
    have src : 1840*(i/5^(2*p)/25)+(pentaGroupBase (2*p)+40+trapdoorBase)+(368*(i/5^(2*p)%25/5)+32*slot) =
        trapdoorBase+pentaGroupSlotOffset (2*p) (i/5^(2*p+1)) ((i/5^(2*p)%5+j+1)%5) := by
      unfold pentaGroupSlotOffset; rw [e1]; omega
    obtain ⟨run, inv', pc', keep⟩ := four_run init (wordSource positions) _ .x30 (by decide) (by decide)
      (368*(i/5^(2*p)%25/5)+32*slot) (16+128*(2*p)+32*j) (1840*(i/5^(2*p)/25)+(pentaGroupBase (2*p)+40+trapdoorBase))
      (proofBase+8*(82*o)) (82*o+2+16*(2*p)+4*j) (vcA j hj) (by omega) (by omega) v pcv
      v30 v21 (by omega)
      (by omega) (by omega) (by omega) (by rw [pb]; unfold MEMORY_BYTES; omega)
      (fun w hw => by rw [word_source_penta positions o (2*p) j w (by omega) hj hw, ← src]; try omega)
      invv
    refine ⟨run, inv'.cast_count (by ring), pc'.trans (congrArg (BitVec.ofNat 64) (by omega)), keep⟩
  -- copy blocks of level 2p+1 (from x11)
  have sibB (j : Nat) (hj : j < 4) (v : MachineState)
      (pcv : v.pc = BitVec.ofNat 64 (4096+4*(pairStart p (i/5^(2*p)%25)+32+8*j)))
      (v11 : v.getReg .x11 = BitVec.ofNat 64 (368*(i/5^(2*p)/25)+(pentaGroupBase (2*p+1)+40+trapdoorBase)))
      (v21 : v.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(82*o)))
      (invv : Inv init v (wordSource positions) (82*o+2+16*(2*p+1)+4*j)) :
      let w := (hybFour .x11 (32*((i/5^(2*p)%25/5+j+1)%5)) (16+128*(2*p+1)+32*j)).foldl execInstrBr v
      Runs v w 8 8 ∧ Inv init w (wordSource positions) (82*o+2+16*(2*p+1)+4*(j+1)) ∧
        w.pc = BitVec.ofNat 64 (4096+4*(pairStart p (i/5^(2*p)%25)+32+8*(j+1))) ∧
        (∀ r, r ≠ .x31 → w.getReg r = v.getReg r) := by
    intro w
    let slot := (i/5^(2*p)%25/5+j+1)%5
    have slotLt : slot < 5 := Nat.mod_lt _ (by decide)
    have gLt : i/5^(2*p)/25+1 ≤ pentaCount (2*p+1+1) := by rw [← e2']; exact countB
    have gb : 368*(i/5^(2*p)/25)+368 ≤ 368*pentaCount (2*p+1+1) := by
      have := Nat.mul_le_mul_left 368 gLt; omega
    have src : 368*(i/5^(2*p)/25)+(pentaGroupBase (2*p+1)+40+trapdoorBase)+32*slot =
        trapdoorBase+pentaGroupSlotOffset (2*p+1) (i/5^(2*p+1+1)) ((i/5^(2*p+1)%5+j+1)%5) := by
      unfold pentaGroupSlotOffset; rw [e2', e1]; omega
    obtain ⟨run, inv', pc', keep⟩ := four_run init (wordSource positions) _ .x11 (by decide) (by decide)
      (32*slot) (16+128*(2*p+1)+32*j) (368*(i/5^(2*p)/25)+(pentaGroupBase (2*p+1)+40+trapdoorBase))
      (proofBase+8*(82*o)) (82*o+2+16*(2*p+1)+4*j) (vcB j hj) (by omega) (by omega) v pcv
      v11 v21 (by omega)
      (by omega) (by omega) (by omega) (by rw [pb]; unfold MEMORY_BYTES; omega)
      (fun w hw => by rw [word_source_penta positions o (2*p+1) j w (by omega) hj hw, ← src]; try omega)
      invv
    refine ⟨run, inv'.cast_count (by ring), pc'.trans (congrArg (BitVec.ofNat 64) (by omega)), keep⟩
  -- chain the eight copies
  have x21₂ : h2.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(82*o)) := f2.x21
  obtain ⟨ra, ia, pa, ka⟩ := sibA 0 (by decide) h2 pc2 x30₂ x21₂ (by simpa [show 16*(2*p) = 32*p by ring] using inv2)
  let ha := (hybFour .x30 (368*(i/5^(2*p)%25/5)+32*((i/5^(2*p)%25%5+0+1)%5)) (16+128*(2*p)+32*0)).foldl execInstrBr h2
  obtain ⟨rb, ib, pb', kb⟩ := sibA 1 (by decide) ha pa ((ka _ (by decide)).trans x30₂) ((ka _ (by decide)).trans x21₂) ia
  let hb := (hybFour .x30 (368*(i/5^(2*p)%25/5)+32*((i/5^(2*p)%25%5+1+1)%5)) (16+128*(2*p)+32*1)).foldl execInstrBr ha
  obtain ⟨rc, ic, pc', kc⟩ := sibA 2 (by decide) hb pb' ((kb _ (by decide)).trans ((ka _ (by decide)).trans x30₂))
    ((kb _ (by decide)).trans ((ka _ (by decide)).trans x21₂)) ib
  let hc := (hybFour .x30 (368*(i/5^(2*p)%25/5)+32*((i/5^(2*p)%25%5+2+1)%5)) (16+128*(2*p)+32*2)).foldl execInstrBr hb
  obtain ⟨rd, id, pd, kd⟩ := sibA 3 (by decide) hc pc'
    ((kc _ (by decide)).trans ((kb _ (by decide)).trans ((ka _ (by decide)).trans x30₂)))
    ((kc _ (by decide)).trans ((kb _ (by decide)).trans ((ka _ (by decide)).trans x21₂))) ic
  let hd := (hybFour .x30 (368*(i/5^(2*p)%25/5)+32*((i/5^(2*p)%25%5+3+1)%5)) (16+128*(2*p)+32*3)).foldl execInstrBr hc
  have kA : ∀ r, r ≠ .x31 → hd.getReg r = h2.getReg r := fun r h => by rw [kd r h, kc r h, kb r h, ka r h]
  have pdB : hd.pc = BitVec.ofNat 64 (4096+4*(pairStart p (i/5^(2*p)%25)+32+8*0)) := pd.trans (congrArg (BitVec.ofNat 64) (by omega))
  obtain ⟨re, ie, pe, ke⟩ := sibB 0 (by decide) hd pdB ((kA _ (by decide)).trans x11₂) ((kA _ (by decide)).trans x21₂)
    (id.cast_count (by ring))
  let he := (hybFour .x11 (32*((i/5^(2*p)%25/5+0+1)%5)) (16+128*(2*p+1)+32*0)).foldl execInstrBr hd
  obtain ⟨rf, iff', pf, kf⟩ := sibB 1 (by decide) he pe ((ke _ (by decide)).trans ((kA _ (by decide)).trans x11₂))
    ((ke _ (by decide)).trans ((kA _ (by decide)).trans x21₂)) ie
  let hf := (hybFour .x11 (32*((i/5^(2*p)%25/5+1+1)%5)) (16+128*(2*p+1)+32*1)).foldl execInstrBr he
  obtain ⟨rg, ig, pg, kg⟩ := sibB 2 (by decide) hf pf
    ((kf _ (by decide)).trans ((ke _ (by decide)).trans ((kA _ (by decide)).trans x11₂)))
    ((kf _ (by decide)).trans ((ke _ (by decide)).trans ((kA _ (by decide)).trans x21₂))) iff'
  let hg := (hybFour .x11 (32*((i/5^(2*p)%25/5+2+1)%5)) (16+128*(2*p+1)+32*2)).foldl execInstrBr hf
  obtain ⟨rh, ih, ph, kh⟩ := sibB 3 (by decide) hg pg
    ((kg _ (by decide)).trans ((kf _ (by decide)).trans ((ke _ (by decide)).trans ((kA _ (by decide)).trans x11₂))))
    ((kg _ (by decide)).trans ((kf _ (by decide)).trans ((ke _ (by decide)).trans ((kA _ (by decide)).trans x21₂)))) ig
  let hh := (hybFour .x11 (32*((i/5^(2*p)%25/5+3+1)%5)) (16+128*(2*p+1)+32*3)).foldl execInstrBr hg
  have kall : ∀ r, r ≠ .x31 → hh.getReg r = h2.getReg r := fun r h => by
    rw [kh r h, kg r h, kf r h, ke r h, kA r h]
  -- the return jump
  have jcode : program[pairStart p (i/5^(2*p)%25)+32+8*(3+1)]? = some (.JAL .x0 (backJump (pairExitWord p (i/5^(2*p)%25)) (pairNext p))) := by
    rw [show pairStart p (i/5^(2*p)%25)+32+8*(3+1) = pairStart p (i/5^(2*p)%25)+64 by omega]; exact vj
  let u := execInstrBr hh (.JAL .x0 (backJump (pairExitWord p (i/5^(2*p)%25)) (pairNext p)))
  have run5 : Runs hh u 1 1 := runs_jump hh _ _ jcode ph rfl rfl
  have ku : ∀ r, u.getReg r = hh.getReg r := by
    intro r; show (execInstrBr hh _).getReg r = _; rw [jal_zero]; simp
  have mu : u.mem = hh.mem := by show (execInstrBr hh _).mem = _; rw [jal_zero, set_pc_mem]
  refine ⟨u, (run0.trans (run1.trans (run2.trans (ra.trans (rb.trans (rc.trans (rd.trans
    (re.trans (rf.trans (rg.trans (rh.trans run5))))))))))).cast rfl rfl,
    (ih.of_mem mu).cast_count (by ring), ?_, ?_, ?_⟩
  · show (execInstrBr hh _).pc = _
    rw [jal_zero, set_pc_pc, ph]
    exact pair_back p (i/5^(2*p)%25) hp (Nat.mod_lt _ (by decide))
  · rw [ku, kall _ (by decide), k2, keep1 _ (by decide) (by decide), r6, e2]
  · exact f2.keep (fun r hr => by rw [ku, kall _ (scratch_of_ne hr).2.2.2.2.2.1])

theorem divu_three (n : Nat) (small : n < 2^40) :
    rv64_divu (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (n/3) := by
  unfold rv64_divu
  rw [if_neg (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, word_lt n (by omega), word_lt 3 (by decide), word_lt _ (by omega)]

theorem remu_three (n : Nat) (small : n < 2^40) :
    rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (n%3) := by
  unfold rv64_remu
  rw [if_neg (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, word_lt n (by omega), word_lt 3 (by decide), word_lt _ (by omega)]

theorem three_imm : signExtend12 (3#12) = BitVec.ofNat 64 3 := by decide

def quadHeadB : List Instr :=
  [.ADDI .x29 .x0 3, .REMU .x25 .x6 .x29, .DIVU .x6 .x6 .x29, .MUL .x30 .x6 .x23, .ADD .x30 .x30 (baseR 2)]

theorem quad_head_b_regs (t : MachineState) (n : Nat) (hn : n < 2^40)
    (x6 : t.getReg .x6 = BitVec.ofNat 64 n) (x23 : t.getReg .x23 = BitVec.ofNat 64 368)
    (xb : t.getReg (baseR 2) = BitVec.ofNat 64 (pentaGroupBase 2+40+trapdoorBase)) :
    let u := quadHeadB.foldl execInstrBr t
    u.getReg .x25 = BitVec.ofNat 64 (n%3) ∧ u.getReg .x6 = BitVec.ofNat 64 (n/3) ∧
      u.getReg .x30 = BitVec.ofNat 64 (368*(n/3)+(pentaGroupBase 2+40+trapdoorBase)) ∧
      u.getReg .x29 = BitVec.ofNat 64 3 ∧
      (∀ r, ¬ Scratch r → u.getReg r = t.getReg r) := by
  intro u
  have e : u = quadHeadB.foldl execInstrBr t := rfl
  simp only [quadHeadB, List.foldl_cons, List.foldl_nil] at e
  have xq : baseR 2 = .x14 := rfl
  rw [xq] at xb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; simp [execInstrBr, x6, three_imm, remu_three n hn]
  · rw [e]; simp [execInstrBr, x6, three_imm, divu_three n hn]
  · rw [e]; simp [execInstrBr, x6, x23, three_imm, divu_three n hn, mul368 (n/3) (by omega), xq, xb]
    rw [add_nat]
  · rw [e]; simp [execInstrBr, three_imm, xq]
  · intro r hr
    unfold Scratch at hr
    rw [e]
    simp only [execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC]
    have a : r ≠ .x6 := fun h => hr (Or.inl h)
    have b : r ≠ .x25 := fun h => hr (Or.inr (Or.inr (Or.inl h)))
    have d : r ≠ .x30 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have f : r ≠ .x29 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    simp [Ne.symm a, Ne.symm b, Ne.symm d, Ne.symm f]

def binHeadB (k : Nat) : List Instr :=
  [.ANDI .x7 .x6 1, .SRLI .x6 .x6 1, .MUL .x30 .x6 .x23, .ADD .x30 .x30 (baseR k), .SLLI .x7 .x7 5,
   .SUB .x30 .x30 .x7]

theorem bin_head_b_regs (k : Nat) (hk6 : 3 ≤ k) (hk : k < 13) (t : MachineState) (n : Nat) (hn : n < 2^40)
    (x6 : t.getReg .x6 = BitVec.ofNat 64 n) (x23 : t.getReg .x23 = BitVec.ofNat 64 368)
    (xb : t.getReg (baseR k) = BitVec.ofNat 64 (pentaGroupBase k+40+trapdoorBase)) :
    let u := (binHeadB k).foldl execInstrBr t
    u.getReg .x6 = BitVec.ofNat 64 (n/2) ∧
      u.getReg .x30 = BitVec.ofNat 64 (368*(n/2)+(pentaGroupBase k+40+trapdoorBase)-32*(n%2)) ∧
      (∀ r, ¬ Scratch r → u.getReg r = t.getReg r) := by
  intro u
  obtain ⟨b6, b7, -, -, b30, -, -⟩ := base_ne k hk
  have e : u = (binHeadB k).foldl execInstrBr t := rfl
  simp only [binHeadB, List.foldl_cons, List.foldl_nil] at e
  have base : pentaGroupBase k+40+trapdoorBase < 2^40 := by
    have : pentaGroupBase k ≤ 1728786392 := by interval_cases k <;> decide
    rw [tb_val]; omega
  have mod2 : n%2 < 2 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; simp [execInstrBr, x6, shr1 n (by omega)]
  · rw [e]
    simp [execInstrBr, x6, x23, shr1 n (by omega), mul368 (n/2) (by omega), Ne.symm b6, Ne.symm b7,
      Ne.symm b30, xb]
    rw [and_one n (by omega), shift_slot (n%2) (by omega), add_nat,
      sub_nat _ _ (by rw [tb_val] at base ⊢; omega) (by omega)]
  · intro r hr
    unfold Scratch at hr
    rw [e]
    simp only [execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC]
    have a : r ≠ .x6 := fun h => hr (Or.inl h)
    have a7 : r ≠ .x7 := fun h => hr (Or.inr (Or.inl h))
    have d : r ≠ .x30 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    simp [Ne.symm a, Ne.symm a7, Ne.symm d]

theorem hyb_bin_split (m : Nat) : hybBinD (m+3) = binHeadB (m+3) ++ hybFour .x30 128 (336+32*m) := by
  simp [hybBinD, binHeadB]

set_option maxHeartbeats 4000000 in
theorem bin_level (init : MachineState) (positions : Positions) (o m : Nat) (hm : m < 0)
    (present : o < positions.card) (card : positions.card ≤ LENGTH) (t : MachineState)
    (pc : t.pc = BitVec.ofNat 64 (4096+4*(583+14*m)))
    (x6 : t.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/(75*2^m))) (fixed : Fixed positions o t)
    (inv : Inv init t (wordSource positions) (82*o+42+4*m)) :
    let u := (hybBinD (m+3)).foldl execInstrBr t
    Runs t u 14 17 ∧ Inv init u (wordSource positions) (82*o+42+4*(m+1)) ∧
      u.pc = BitVec.ofNat 64 (4096+4*(583+14*(m+1))) ∧
      u.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/(75*2^(m+1))) ∧ Fixed positions o u := by
  intro u
  let i := ordinalIndex positions o
  have hi : i < LENGTH := ordinal_index_lt positions o
  have hL : LENGTH = 16777216 := rfl
  have codes := (hyb_codes.2.2.2.2.1) m hm
  rw [hyb_bin_split] at codes
  have headCode : CodeAt (583+14*m) (binHeadB (m+3)) := codes.left
  have fc : CodeAt (583+14*m+6) (hybFour .x30 128 (336+32*m)) := by
    have h := codes.right; rwa [show (binHeadB (m+3)).length = 6 from rfl] at h
  let n := i/(75*2^m)
  have n_small : n < 2^40 := by
    have := Nat.div_le_self i (75*2^m); omega
  let h0 := (binHeadB (m+3)).foldl execInstrBr t
  have run0 : Runs t h0 6 9 := (runs_pure _ _ t headCode pc rfl).cast rfl (by
    simp [binHeadB, cost, instructionCycles])
  obtain ⟨r6, r30, keep0⟩ := bin_head_b_regs (m+3) (by omega) (by omega) t n n_small x6 fixed.x23
    (fixed.bases (m+3) (by omega))
  have pc0 : h0.pc = BitVec.ofNat 64 (4096+4*(583+14*m+6)) := by
    rw [pure_pc _ _ rfl, pc, pc_offset]; rfl
  have f0 : Fixed positions o h0 := fixed.keep keep0
  have g_eq : n/2 = i/(75*2^(m+1)) := by
    show i/(75*2^m)/2 = _
    rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_assoc]
  have room := base_bound (m+3) (by omega)
  have bk : pentaGroupBase (m+3) ≤ 1728786392 := by interval_cases m <;> decide
  have bit : n%2 < 2 := Nat.mod_lt _ (by decide)
  have al := group_aligned (m+3) (by omega)
  have tb := tb_val
  have pb := pb_val
  have src : 368*(n/2)+(pentaGroupBase (m+3)+40+trapdoorBase)-32*(n%2)+128 =
      trapdoorBase+pentaGroupSlotOffset (3+m) (n/2) (4-n%2) := by
    unfold pentaGroupSlotOffset; rw [show 3+m = m+3 by omega]; omega
  have gb : 368*(n/2)+368 ≤ 368*pentaCount (m+3+1) := by
    have h : n/2+1 ≤ pentaCount (m+3+1) := by
      rw [g_eq]
      have := div_lt_count i hi (3+(m+1))
      rw [place_value_bin (m+1) (by omega), show 3+(m+1) = m+3+1 by omega] at this
      omega
    have := Nat.mul_le_mul_left 368 h; omega
  obtain ⟨run2, inv2, pc2, keep2⟩ := four_run init (wordSource positions) _ .x30 (by decide) (by decide) 128
    (336+32*m) _ (proofBase+8*(82*o)) (82*o+42+4*m) fc (by omega) (by omega) h0 pc0
    r30 f0.x21 (by omega) (by omega) (by omega) (by omega) (by rw [pb]; unfold MEMORY_BYTES; omega)
    (fun w hw => by rw [word_source_bin positions o m w (by omega) hw, src])
    (inv.of_mem (pure_mem _ _ rfl))
  have shape : u = (hybFour .x30 128 (336+32*m)).foldl execInstrBr h0 := by
    simp only [u, hyb_bin_split, List.foldl_append, h0]
  rw [shape]
  refine ⟨(run0.trans run2).cast rfl rfl, inv2.cast_count (by ring), ?_, ?_, f0.keep (fun r hr => ?_)⟩
  · exact pc2.trans (congrArg (BitVec.ofNat 64) (by omega))
  · rw [keep2 _ (by decide), r6, g_eq]
  · exact keep2 _ (scratch_of_ne hr).2.2.2.2.2.1

/-! ### One record -/

theorem hyb_salt_eq : hybSalt = [.LD .x6 .x8 0, .SLLI .x7 .x6 4, .ADD .x7 .x22 .x7] ++
    [.LD .x31 .x7 (BitVec.ofNat 12 0), .SD .x21 .x31 (BitVec.ofNat 12 0),
     .LD .x31 .x7 (BitVec.ofNat 12 8), .SD .x21 .x31 (BitVec.ofNat 12 8)] := rfl

set_option maxHeartbeats 4000000 in
theorem salt_part (init : MachineState) (positions : Positions) (o : Nat) (present : o < positions.card)
    (state : MachineState) (pc : state.pc = BitVec.ofNat 64 (4096+4*556)) (fixed : Fixed positions o state)
    (inv : Inv init state (wordSource positions) (82*o))
    (loaded : state.getMem (BitVec.ofNat 64 (indicesBase+8*o)) = BitVec.ofNat 64 (ordinalIndex positions o)) :
    let u := hybSalt.foldl execInstrBr state
    Runs state u 7 7 ∧ Inv init u (wordSource positions) (82*o+2) ∧ u.pc = BitVec.ofNat 64 (4096+4*563) ∧
      u.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o) ∧ Fixed positions o u := by
  intro u
  let i := ordinalIndex positions o
  have hi : i < LENGTH := ordinal_index_lt positions o
  have hL : LENGTH = 16777216 := rfl
  have card := card_le positions
  have code := hyb_codes.2.2.1
  rw [hyb_salt_eq] at code
  have cl (q : Nat) (h : q < 7) := code_one code q (by simpa using h)
  -- the index load
  let s1 := execInstrBr state (.LD .x6 .x8 0)
  have addr : state.getReg .x8 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (indicesBase+8*o) := by
    rw [fixed.x8]; simp [signExtend12]
  have valid : memoryArgumentsValid state (.LD .x6 .x8 0) = true := by
    simp only [memoryArgumentsValid, memAccess, addr]
    have ib : indicesBase = 6375350304 := rfl
    exact QOpening.aligned_access _ (by rw [ib]; omega) (by rw [ib]; unfold MEMORY_BYTES; omega)
  have run1 := runs_one state _ 556 (by simpa using cl 0 (by decide)) pc rfl valid
  have x6₁ : s1.getReg .x6 = BitVec.ofNat 64 i := by
    simp only [s1, execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC, addr]
    simp [loaded, i]
  have keep1 : ∀ r, r ≠ .x6 → s1.getReg r = state.getReg r := by
    intro r h; simp [s1, execInstrBr, Ne.symm h]
  have pc1 : s1.pc = BitVec.ofNat 64 (4096+4*557) := (straight_pc state _ rfl).trans (pc_next _ _ pc)
  -- the salt address
  let mid : List Instr := [.SLLI .x7 .x6 4, .ADD .x7 .x22 .x7]
  let s2 := mid.foldl execInstrBr s1
  have midCode : CodeAt 557 mid := fun q h => by
    have hq : q < 2 := by simpa [mid] using h
    interval_cases q
    · simpa [mid] using cl 1 (by decide)
    · simpa [mid] using cl 2 (by decide)
  have run2 : Runs s1 s2 2 2 := (runs_pure _ _ s1 midCode pc1 rfl).cast rfl (by simp [mid, cost, instructionCycles])
  have x7₂ : s2.getReg .x7 = BitVec.ofNat 64 (nonceBase+16*i) := by
    simp only [s2, mid, List.foldl_cons, List.foldl_nil, execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC]
    simp [x6₁, keep1 .x22 (by decide), fixed.x22, shift_salt i (by omega), add_nat]
  have keep2 : ∀ r, r ≠ .x7 → s2.getReg r = s1.getReg r := by
    intro r h; simp [s2, mid, execInstrBr, Ne.symm h]
  have pc2 : s2.pc = BitVec.ofNat 64 (4096+4*559) := by rw [pure_pc _ _ rfl, pc1, pc_offset]; rfl
  have nb := nb_val
  have pb := pb_val
  have tb := tb_val
  obtain ⟨run3, inv3, pc3, keep3⟩ := copy_step init s2 (wordSource positions) 559 .x7 (by decide) 0 0
    (nonceBase+16*i) (proofBase+8*(82*o)) (82*o) (by decide) (by decide) (by simpa using cl 3 (by decide))
    (by simpa using cl 4 (by decide)) pc2 x7₂ ((keep2 _ (by decide)).trans ((keep1 _ (by decide)).trans fixed.x21))
    (by omega) (by omega) (by omega) (by omega) (by unfold MEMORY_BYTES; omega)
    (by rw [show 82*o = 82*o+0 from rfl, word_source_salt positions o 0 (by decide)])
    (inv.of_mem (by rw [pure_mem _ _ rfl]; exact mem_set_reg _ _ _))
  let s3 := execInstrBr (execInstrBr s2 (.LD .x31 .x7 (BitVec.ofNat 12 0))) (.SD .x21 .x31 (BitVec.ofNat 12 0))
  obtain ⟨run4, inv4, pc4, keep4⟩ := copy_step init s3 (wordSource positions) 561 .x7 (by decide) 8 8
    (nonceBase+16*i) (proofBase+8*(82*o)) (82*o+1) (by decide) (by decide) (by simpa using cl 5 (by decide))
    (by simpa using cl 6 (by decide)) pc3 ((keep3 _ (by decide)).trans x7₂)
    ((keep3 _ (by decide)).trans ((keep2 _ (by decide)).trans ((keep1 _ (by decide)).trans fixed.x21)))
    (by omega) (by omega) (by omega) (by omega) (by unfold MEMORY_BYTES; omega)
    (by rw [word_source_salt positions o 1 (by decide)]) inv3
  have shape : u = execInstrBr (execInstrBr s3 (.LD .x31 .x7 (BitVec.ofNat 12 8))) (.SD .x21 .x31 (BitVec.ofNat 12 8)) := by
    simp only [u, hyb_salt_eq, List.foldl_append, List.foldl_cons, List.foldl_nil, s3, s2, s1, mid]
  rw [shape]
  refine ⟨(run1.trans (run2.trans (run3.trans run4))).cast rfl rfl, inv4, pc4, ?_, fixed.keep (fun r hr => ?_)⟩
  · rw [keep4 _ (by decide), keep3 _ (by decide), keep2 _ (by decide), x6₁]
  · have ne := scratch_of_ne hr
    rw [keep4 _ ne.2.2.2.2.2.1, keep3 _ ne.2.2.2.2.2.1, keep2 _ ne.2.1, keep1 _ ne.1]

theorem bins_run (init : MachineState) (positions : Positions) (o : Nat) (present : o < positions.card)
    (card : positions.card ≤ LENGTH) : ∀ n ≤ 0, ∀ t : MachineState,
    t.pc = BitVec.ofNat 64 (4096+4*583) → t.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/75) →
    Fixed positions o t → Inv init t (wordSource positions) (82*o+42) →
    let u := ((List.range n).flatMap (fun m => hybBinD (m+3))).foldl execInstrBr t
    Runs t u (14*n) (17*n) ∧ Inv init u (wordSource positions) (82*o+42+4*n) ∧
      u.pc = BitVec.ofNat 64 (4096+4*(583+14*n)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/(75*2^n)) ∧ Fixed positions o u := by
  intro n
  induction n with
  | zero =>
    intro _ t pc x6 f inv
    exact ⟨Runs.zero t, by simpa using inv, by simpa using pc, by simpa using x6, f⟩
  | succ n ih =>
    intro hn t pc x6 f inv
    obtain ⟨r, i', p', x6', f'⟩ := ih (by omega) t pc x6 f inv
    obtain ⟨r2, i2, p2, x62, f2⟩ := bin_level init positions o n (by omega) present card _ p' x6' f' i'
    have shape : ((List.range (n+1)).flatMap (fun m => hybBinD (m+3))).foldl execInstrBr t =
        (hybBinD (n+3)).foldl execInstrBr (((List.range n).flatMap (fun m => hybBinD (m+3))).foldl execInstrBr t) := by
      simp [List.range_succ, List.flatMap_append, List.foldl_append]
    intro u
    rw [show u = _ from shape]
    exact ⟨(r.trans r2).cast (by ring) (by ring), i2.cast_count (by ring), p2, x62, f2⟩


/-! ### Binary levels 6-9 through one dispatch -/

theorem cha_and (n : Nat) (small : n < 2^64) :
    BitVec.ofNat 64 n &&& signExtend12 15#12 = BitVec.ofNat 64 (n%16) := by
  rw [show signExtend12 15#12 = BitVec.ofNat 64 15 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, word_lt n small, word_lt 15 (by decide), word_lt _ (by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod n 4

theorem cha_shr (n : Nat) (small : n < 2^64) : BitVec.ofNat 64 n >>> 4 = BitVec.ofNat 64 (n/16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, word_lt n small, word_lt _ (by omega), Nat.shiftRight_eq_div_pow]

def chaHeadB : List Instr := [.ANDI .x25 .x6 15, .SRLI .x6 .x6 4, .MUL .x10 .x6 .x23]

theorem cha_d_split : chaHead = chaHeadB ++ ([.SLLI .x7 .x25 8, .LUI .x28 (BitVec.ofNat 20 13), .ADD .x7 .x7 .x28] ++ [.JALR .x0 .x7 0]) := rfl

theorem cha_head_regs (t : MachineState) (n : Nat) (hn : n < 2^40)
    (x6 : t.getReg .x6 = BitVec.ofNat 64 n) (x23 : t.getReg .x23 = BitVec.ofNat 64 368) :
    let u := chaHeadB.foldl execInstrBr t
    u.getReg .x25 = BitVec.ofNat 64 (n%16) ∧ u.getReg .x6 = BitVec.ofNat 64 (n/16) ∧
      u.getReg .x10 = BitVec.ofNat 64 (368*(n/16)) ∧ (∀ r, ¬ Scratch2 r → u.getReg r = t.getReg r) := by
  intro u
  have e : u = chaHeadB.foldl execInstrBr t := rfl
  simp only [chaHeadB, List.foldl_cons, List.foldl_nil] at e
  have q_small : n/16 < 2^40 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]; simp [execInstrBr, x6]; exact cha_and n (by omega)
  · rw [e]; simp [execInstrBr, x6]; exact cha_shr n (by omega)
  · rw [e]; simp [execInstrBr, x6, x23]; rw [cha_shr n (by omega)]; exact mul_width _ q_small
  · intro r hr
    unfold Scratch2 Scratch at hr
    rw [e]
    simp only [execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC]
    have a : r ≠ .x6 := fun h => hr (Or.inl (Or.inl h))
    have b : r ≠ .x25 := fun h => hr (Or.inl (Or.inr (Or.inr (Or.inl h))))
    have g : r ≠ .x10 := fun h => hr (Or.inr (Or.inl h))
    simp [Ne.symm a, Ne.symm b, Ne.symm g]

theorem cha_variant_length (d : Nat) : (chaVariantCode d).length = 64 := by
  simp [chaVariantCode, hyb_four_len]

theorem cha_region_length : ((List.range 16).flatMap chaVariantCode).length = 1024 := by
  rw [flatMap_length_uniform _ 64 cha_variant_length]

def ChaLocal (d : Nat) : Prop :=
  (chaVariantCode d)[0]? = some (.SLLI .x28 .x10 3) ∧ (chaVariantCode d)[1]? = some (.ADD .x7 .x28 (baseR 6)) ∧
  (chaVariantCode d)[2]? = some (.ADDI .x7 .x7 (BitVec.ofNat 12 (1472*(d/2/4)))) ∧
  (∀ i < 8, (chaVariantCode d)[3+i]? = (hybFour .x7 (368*(d/2%4)+128-32*(d%2)) (432))[i]?) ∧
  (chaVariantCode d)[11]? = some (.SLLI .x28 .x10 2) ∧ (chaVariantCode d)[12]? = some (.ADD .x7 .x28 (baseR 7)) ∧
  (∀ i < 8, (chaVariantCode d)[13+i]? = (hybFour .x7 (368*(d/4)+128-32*(d/2%2)) (464))[i]?) ∧
  (chaVariantCode d)[21]? = some (.SLLI .x28 .x10 1) ∧ (chaVariantCode d)[22]? = some (.ADD .x7 .x28 (baseR 8)) ∧
  (∀ i < 8, (chaVariantCode d)[23+i]? = (hybFour .x7 (368*(d/8)+128-32*(d/4%2)) (496))[i]?) ∧
  (chaVariantCode d)[31]? = some (.ADD .x7 .x10 (baseR 9)) ∧
  (∀ i < 8, (chaVariantCode d)[32+i]? = (hybFour .x7 (368*(d/16)+128-32*(d/8%2)) (528))[i]?) ∧
  (chaVariantCode d)[40]? = some (.JAL .x0 (backJump (chaStart d+40) 597))

instance (d : Nat) : Decidable (ChaLocal d) := by unfold ChaLocal; infer_instance

set_option maxRecDepth 100000 in
theorem cha_local : ∀ d < 16, ChaLocal d := by decide +kernel

set_option maxRecDepth 100000 in
theorem cha_head_code : CodeAt 590 chaHead := by decide +kernel

theorem cha_dispatch (t : MachineState) (d : Nat) (hd : d < 16)
    (x25 : t.getReg .x25 = BitVec.ofNat 64 d) :
    let u := ([.SLLI .x7 .x25 8, .LUI .x28 (BitVec.ofNat 20 13), .ADD .x7 .x7 .x28] : List Instr).foldl execInstrBr t
    (u.getReg .x7 + signExtend12 0) &&& ~~~1#64 = BitVec.ofNat 64 (4096+4*chaStart d) ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · simp only [u, List.foldl_cons, List.foldl_nil, execInstrBr, QOpening.getReg_setReg,
      MachineState.getReg_setPC, x25, reduceCtorEq, ne_eq, not_false_eq_true, and_true, true_and,
      and_false, false_and, ite_true, ite_false, and_self]
    interval_cases d <;> decide
  · intro r h1 h2
    simp [u, execInstrBr, Ne.symm h1, Ne.symm h2]

theorem cha_back (d : Nat) (hd : d < 16) :
    BitVec.ofNat 64 (4096+4*(chaStart d+40)) + signExtend21 (backJump (chaStart d+40) 597) =
      BitVec.ofNat 64 (4096+4*597) := by
  interval_cases d <;> decide


/-! ### Binary levels 10-12 through one dispatch -/

theorem chb_and (n : Nat) (small : n < 2^64) :
    BitVec.ofNat 64 n &&& signExtend12 7#12 = BitVec.ofNat 64 (n%8) := by
  rw [show signExtend12 7#12 = BitVec.ofNat 64 7 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, word_lt n small, word_lt 7 (by decide), word_lt _ (by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod n 3

theorem chb_shr (n : Nat) (small : n < 2^64) : BitVec.ofNat 64 n >>> 3 = BitVec.ofNat 64 (n/8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, word_lt n small, word_lt _ (by omega), Nat.shiftRight_eq_div_pow]

def chbHeadB : List Instr := [.ANDI .x25 .x6 7, .SRLI .x6 .x6 3, .MUL .x10 .x6 .x23]

theorem chb_d_split : chbHead = chbHeadB ++ ([.SLLI .x7 .x25 7, .LUI .x28 (BitVec.ofNat 20 14), .ADD .x7 .x7 .x28] ++ [.JALR .x0 .x7 0]) := rfl

theorem chb_head_regs (t : MachineState) (n : Nat) (hn : n < 2^40)
    (x6 : t.getReg .x6 = BitVec.ofNat 64 n) (x23 : t.getReg .x23 = BitVec.ofNat 64 368) :
    let u := chbHeadB.foldl execInstrBr t
    u.getReg .x25 = BitVec.ofNat 64 (n%8) ∧ u.getReg .x6 = BitVec.ofNat 64 (n/8) ∧
      u.getReg .x10 = BitVec.ofNat 64 (368*(n/8)) ∧ (∀ r, ¬ Scratch2 r → u.getReg r = t.getReg r) := by
  intro u
  have e : u = chbHeadB.foldl execInstrBr t := rfl
  simp only [chbHeadB, List.foldl_cons, List.foldl_nil] at e
  have q_small : n/8 < 2^40 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]; simp [execInstrBr, x6]; exact chb_and n (by omega)
  · rw [e]; simp [execInstrBr, x6]; exact chb_shr n (by omega)
  · rw [e]; simp [execInstrBr, x6, x23]; rw [chb_shr n (by omega)]; exact mul_width _ q_small
  · intro r hr
    unfold Scratch2 Scratch at hr
    rw [e]
    simp only [execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC]
    have a : r ≠ .x6 := fun h => hr (Or.inl (Or.inl h))
    have b : r ≠ .x25 := fun h => hr (Or.inl (Or.inr (Or.inr (Or.inl h))))
    have g : r ≠ .x10 := fun h => hr (Or.inr (Or.inl h))
    simp [Ne.symm a, Ne.symm b, Ne.symm g]

theorem chb_variant_length (d : Nat) : (chbVariantCode d).length = 32 := by
  simp [chbVariantCode, hyb_four_len]

theorem chb_region_length : ((List.range 8).flatMap chbVariantCode).length = 256 := by
  rw [flatMap_length_uniform _ 32 chb_variant_length]

def ChbLocal (d : Nat) : Prop :=
  (chbVariantCode d)[0]? = some (.SLLI .x28 .x10 2) ∧ (chbVariantCode d)[1]? = some (.ADD .x7 .x28 (baseR 10)) ∧
  (∀ i < 8, (chbVariantCode d)[2+i]? = (hybFour .x7 (368*(d/2)+128-32*(d%2)) (560))[i]?) ∧
  (chbVariantCode d)[10]? = some (.SLLI .x28 .x10 1) ∧ (chbVariantCode d)[11]? = some (.ADD .x7 .x28 (baseR 11)) ∧
  (∀ i < 8, (chbVariantCode d)[12+i]? = (hybFour .x7 (368*(d/4)+128-32*(d/2%2)) (592))[i]?) ∧
  (chbVariantCode d)[20]? = some (.ADD .x7 .x10 (baseR 12)) ∧
  (∀ i < 8, (chbVariantCode d)[21+i]? = (hybFour .x7 (368*(d/8)+128-32*(d/4%2)) (624))[i]?) ∧
  (chbVariantCode d)[29]? = some (.JAL .x0 (backJump (chbStart d+29) 604))

instance (d : Nat) : Decidable (ChbLocal d) := by unfold ChbLocal; infer_instance

set_option maxRecDepth 100000 in
theorem chb_local : ∀ d < 8, ChbLocal d := by decide +kernel

set_option maxRecDepth 100000 in
theorem chb_head_code : CodeAt 597 chbHead := by decide +kernel

theorem chb_dispatch (t : MachineState) (d : Nat) (hd : d < 8)
    (x25 : t.getReg .x25 = BitVec.ofNat 64 d) :
    let u := ([.SLLI .x7 .x25 7, .LUI .x28 (BitVec.ofNat 20 14), .ADD .x7 .x7 .x28] : List Instr).foldl execInstrBr t
    (u.getReg .x7 + signExtend12 0) &&& ~~~1#64 = BitVec.ofNat 64 (4096+4*chbStart d) ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · simp only [u, List.foldl_cons, List.foldl_nil, execInstrBr, QOpening.getReg_setReg,
      MachineState.getReg_setPC, x25, reduceCtorEq, ne_eq, not_false_eq_true, and_true, true_and,
      and_false, false_and, ite_true, ite_false, and_self]
    interval_cases d <;> decide
  · intro r h1 h2
    simp [u, execInstrBr, Ne.symm h1, Ne.symm h2]

theorem chb_back (d : Nat) (hd : d < 8) :
    BitVec.ofNat 64 (4096+4*(chbStart d+29)) + signExtend21 (backJump (chbStart d+29) 604) =
      BitVec.ofNat 64 (4096+4*604) := by
  interval_cases d <;> decide


/-! ### The 3-ary level folded into the dispatch of the 3 binary levels after it -/

theorem qt_divu (n : Nat) (small : n < 2^40) :
    rv64_divu (BitVec.ofNat 64 n) (BitVec.ofNat 64 24) = BitVec.ofNat 64 (n/24) := by
  unfold rv64_divu
  rw [if_neg (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, word_lt n (by omega), word_lt 24 (by decide), word_lt _ (by omega)]

theorem qt_remu (n : Nat) (small : n < 2^40) :
    rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 24) = BitVec.ofNat 64 (n%24) := by
  unfold rv64_remu
  rw [if_neg (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, word_lt n (by omega), word_lt 24 (by decide), word_lt _ (by omega)]

theorem qt_imm : signExtend12 (24#12) = BitVec.ofNat 64 24 := by decide

def qtHeadB : List Instr := [.ADDI .x29 .x0 24, .REMU .x25 .x6 .x29, .DIVU .x6 .x6 .x29, .MUL .x10 .x6 .x23]

theorem qt_d_split : hybQuadD = qtHeadB ++ ([.SLLI .x7 .x25 8, .LUI .x28 11, .ADD .x7 .x7 .x28] ++ [.JALR .x0 .x7 0, .ADDI .x0 .x0 0]) := rfl

theorem qt_head_regs (t : MachineState) (n : Nat) (hn : n < 2^40)
    (x6 : t.getReg .x6 = BitVec.ofNat 64 n) (x23 : t.getReg .x23 = BitVec.ofNat 64 368) :
    let u := qtHeadB.foldl execInstrBr t
    u.getReg .x25 = BitVec.ofNat 64 (n%24) ∧ u.getReg .x6 = BitVec.ofNat 64 (n/24) ∧
      u.getReg .x10 = BitVec.ofNat 64 (368*(n/24)) ∧ (∀ r, ¬ Scratch2 r → u.getReg r = t.getReg r) := by
  intro u
  have e : u = qtHeadB.foldl execInstrBr t := rfl
  simp only [qtHeadB, List.foldl_cons, List.foldl_nil] at e
  have q_small : n/24 < 2^40 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]; simp [execInstrBr, x6, qt_imm, qt_remu n hn]
  · rw [e]; simp [execInstrBr, x6, qt_imm, qt_divu n hn]
  · rw [e]; simp [execInstrBr, x6, x23, qt_imm, qt_divu n hn]; exact mul_width _ q_small
  · intro r hr
    unfold Scratch2 Scratch at hr
    rw [e]
    simp only [execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC]
    have a : r ≠ .x6 := fun h => hr (Or.inl (Or.inl h))
    have b : r ≠ .x25 := fun h => hr (Or.inl (Or.inr (Or.inr (Or.inl h))))
    have f : r ≠ .x29 := fun h => hr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    have g : r ≠ .x10 := fun h => hr (Or.inr (Or.inl h))
    simp [Ne.symm a, Ne.symm b, Ne.symm f, Ne.symm g]

theorem qt_variant_length (d : Nat) : (qtVariantCode d).length = 64 := by
  simp [qtVariantCode, hyb_four_len]

theorem qt_region_length : ((List.range 24).flatMap qtVariantCode).length = 1536 := by
  rw [flatMap_length_uniform _ 64 qt_variant_length]

def QtLocal (d : Nat) : Prop :=
  (qtVariantCode d)[0]? = some (.SLLI .x28 .x10 3) ∧ (qtVariantCode d)[1]? = some (.ADD .x30 .x28 (baseR 2)) ∧
  (qtVariantCode d)[2]? = some (.ADDI .x30 .x30 (BitVec.ofNat 12 (1472*(d/3/4)))) ∧
  (∀ i < 8, (qtVariantCode d)[3+i]? = (hybFour .x30 (64+32*((d%3+1)%3)+368*(d/3%4)) (272))[i]?) ∧
  (∀ i < 8, (qtVariantCode d)[11+i]? = (hybFour .x30 (64+32*((d%3+2)%3)+368*(d/3%4)) (304))[i]?) ∧
  (qtVariantCode d)[19]? = some (.SLLI .x28 .x10 2) ∧ (qtVariantCode d)[20]? = some (.ADD .x7 .x28 (baseR 3)) ∧
  (∀ i < 8, (qtVariantCode d)[21+i]? = (hybFour .x7 (368*(d/3/2)+128-32*(d/3%2)) (336))[i]?) ∧
  (qtVariantCode d)[29]? = some (.SLLI .x28 .x10 1) ∧ (qtVariantCode d)[30]? = some (.ADD .x7 .x28 (baseR 4)) ∧
  (∀ i < 8, (qtVariantCode d)[31+i]? = (hybFour .x7 (368*(d/3/4)+128-32*(d/3/2%2)) (368))[i]?) ∧
  (qtVariantCode d)[39]? = some (.ADD .x7 .x10 (baseR 5)) ∧
  (∀ i < 8, (qtVariantCode d)[40+i]? = (hybFour .x7 (368*(d/3/8)+128-32*(d/3/4%2)) (400))[i]?) ∧
  (qtVariantCode d)[48]? = some (.JAL .x0 (backJump (qtStart d+48) 590))

instance (d : Nat) : Decidable (QtLocal d) := by unfold QtLocal; infer_instance

set_option maxRecDepth 100000 in
theorem qt_local : ∀ d < 24, QtLocal d := by decide +kernel

theorem qt_dispatch (t : MachineState) (d : Nat) (hd : d < 24)
    (x25 : t.getReg .x25 = BitVec.ofNat 64 d) :
    let u := ([.SLLI .x7 .x25 8, .LUI .x28 11, .ADD .x7 .x7 .x28] : List Instr).foldl execInstrBr t
    (u.getReg .x7 + signExtend12 0) &&& ~~~1#64 = BitVec.ofNat 64 (4096+4*qtStart d) ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · simp only [u, List.foldl_cons, List.foldl_nil, execInstrBr, QOpening.getReg_setReg,
      MachineState.getReg_setPC, x25, reduceCtorEq, ne_eq, not_false_eq_true, and_true, true_and,
      and_false, false_and, ite_true, ite_false, and_self]
    interval_cases d <;> decide
  · intro r h1 h2
    simp [u, execInstrBr, Ne.symm h1, Ne.symm h2]

theorem qt_back (d : Nat) (hd : d < 24) :
    BitVec.ofNat 64 (4096+4*(qtStart d+48)) + signExtend21 (backJump (qtStart d+48) 590) =
      BitVec.ofNat 64 (4096+4*590) := by
  interval_cases d <;> decide

/-! ### Groups of four binary levels -/

theorem and15 (n : Nat) (small : n < 2^64) :
    BitVec.ofNat 64 n &&& signExtend12 15#12 = BitVec.ofNat 64 (n%16) := by
  rw [show signExtend12 15#12 = BitVec.ofNat 64 15 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, word_lt n small, word_lt 15 (by decide), word_lt _ (by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod n 4

theorem shr4 (n : Nat) (small : n < 2^64) :
    BitVec.ofNat 64 n >>> (4#6).toNat = BitVec.ofNat 64 (n/16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, word_lt n small, word_lt _ (by omega), Nat.shiftRight_eq_div_pow]
  rfl

def bin4HeadB : List Instr := [.ANDI .x25 .x6 15, .SRLI .x6 .x6 4, .MUL .x10 .x6 .x23]

theorem bin4_d_split (g : Nat) : bin4Head g = bin4HeadB ++
    ([.SLLI .x7 .x25 8, .LUI .x28 (b4Hi g), .ADD .x7 .x7 .x28] ++ [.JALR .x0 .x7 0]) := rfl

theorem bin4_head_regs (t : MachineState) (n : Nat) (hn : n < 2^40)
    (x6 : t.getReg .x6 = BitVec.ofNat 64 n) (x23 : t.getReg .x23 = BitVec.ofNat 64 368) :
    let u := bin4HeadB.foldl execInstrBr t
    u.getReg .x25 = BitVec.ofNat 64 (n%16) ∧ u.getReg .x6 = BitVec.ofNat 64 (n/16) ∧
      u.getReg .x10 = BitVec.ofNat 64 (368*(n/16)) ∧ (∀ r, ¬ Scratch2 r → u.getReg r = t.getReg r) := by
  intro u
  have e : u = bin4HeadB.foldl execInstrBr t := rfl
  simp only [bin4HeadB, List.foldl_cons, List.foldl_nil] at e
  have q_small : n/16 < 2^40 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]; simp [execInstrBr, x6]; exact and15 n (by omega)
  · rw [e]; simp [execInstrBr, x6]; exact shr4 n (by omega)
  · rw [e]; simp [execInstrBr, x6, x23]
    rw [show BitVec.ofNat 64 n >>> 4 = BitVec.ofNat 64 (n/16) from shr4 n (by omega)]; exact mul_width _ q_small
  · intro r hr
    unfold Scratch2 Scratch at hr
    rw [e]
    simp only [execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC]
    have a : r ≠ .x6 := fun h => hr (Or.inl (Or.inl h))
    have b : r ≠ .x25 := fun h => hr (Or.inl (Or.inr (Or.inr (Or.inl h))))
    have g : r ≠ .x10 := fun h => hr (Or.inr (Or.inl h))
    simp [Ne.symm a, Ne.symm b, Ne.symm g]

theorem b4_variant_length (g d : Nat) : (bin4VariantCode g d).length = 64 := by
  simp [bin4VariantCode, hyb_four_len]

theorem b4_group_length (g : Nat) : ((List.range 16).flatMap (bin4VariantCode g)).length = 1024 := by
  rw [flatMap_length_uniform _ 64 (b4_variant_length g)]

theorem b4_region_length : b4Region.length = 4096 := by
  simp only [b4Region, List.length_append, List.length_replicate, flatMap_length_uniform _ 1024 b4_group_length,
    qt_region_length, cha_region_length, chb_region_length] <;> rfl

theorem b4s_get (g d i : Nat) (hg : g < 0) (hd : d < 16) (hi : i < 64) :
    program[b4Start g d + i]? = (bin4VariantCode g d)[i]? := by
  obtain ⟨pre, hl, hprog⟩ := program_pairs
  rw [hprog, List.getElem?_append_right (by unfold b4Start; omega), hl, pairsList, List.append_assoc,
    List.getElem?_append_right (by rw [pair_block_length 0]; unfold b4Start; omega), pair_block_length 0,
    List.getElem?_append_left (by rw [b4_region_length]; unfold b4Start; omega), b4Region,
    List.getElem?_append_left (by rw [flatMap_length_uniform _ 1024 b4_group_length]; unfold b4Start; omega),
    show b4Start g d + i - 6144 - 4096 = 1024*g + (64*d+i) by unfold b4Start; omega,
    flatMap_get_uniform _ 1024 b4_group_length 0 g _ hg (by omega),
    flatMap_get_uniform _ 64 (b4_variant_length g) 16 d i hd hi]

theorem bin4_pre_val (d : Nat) (hd : d < 16) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (b4PH d) <<< 12) + signExtend12 (b4PL d) =
      BitVec.ofNat 64 (368*(d/2)) := by
  interval_cases d <;> decide

/-- The prefix, copy blocks and return jump of variant `d` of group `g`, as offsets into `bin4VariantCode g d`. -/
def Bin4Local (g d : Nat) : Prop :=
  (∀ i < 5, (bin4VariantCode g d)[i]? = ([.SLLI .x28 .x10 3, .ADD .x7 .x28 (baseR (13+4*g)), .LUI .x28 (b4PH d),
      .ADDI .x28 .x28 (b4PL d), .ADD .x7 .x7 .x28] : List Instr)[i]?) ∧
  (∀ i < 8, (bin4VariantCode g d)[5+i]? = (hybFour .x7 (128-32*(d%2)) (336+32*(10+4*g)))[i]?) ∧
  (bin4VariantCode g d)[13]? = some (.SLLI .x28 .x10 2) ∧
  (bin4VariantCode g d)[14]? = some (.ADD .x7 .x28 (baseR (13+4*g+1))) ∧
  (∀ i < 8, (bin4VariantCode g d)[15+i]? = (hybFour .x7 (368*(d/4)+128-32*(d/2%2)) (336+32*(10+4*g+1)))[i]?) ∧
  (bin4VariantCode g d)[23]? = some (.SLLI .x28 .x10 1) ∧
  (bin4VariantCode g d)[24]? = some (.ADD .x7 .x28 (baseR (13+4*g+2))) ∧
  (∀ i < 8, (bin4VariantCode g d)[25+i]? = (hybFour .x7 (368*(d/8)+128-32*(d/4%2)) (336+32*(10+4*g+2)))[i]?) ∧
  (bin4VariantCode g d)[33]? = some (.ADD .x7 .x10 (baseR (13+4*g+3))) ∧
  (∀ i < 8, (bin4VariantCode g d)[34+i]? = (hybFour .x7 (128-32*(d/8%2)) (336+32*(10+4*g+3)))[i]?) ∧
  (bin4VariantCode g d)[42]? = some (.JAL .x0 (backJump (b4Start g d+42) (b4Next g)))

instance (g d : Nat) : Decidable (Bin4Local g d) := by unfold Bin4Local; infer_instance


theorem qts_get (d i : Nat) (hd : d < 24) (hi : i < 64) :
    program[qtStart d + i]? = (qtVariantCode d)[i]? := by
  obtain ⟨pre, hl, hprog⟩ := program_pairs
  rw [hprog, List.getElem?_append_right (by unfold qtStart; omega), hl, pairsList, List.append_assoc,
    List.getElem?_append_right (by rw [pair_block_length 0]; unfold qtStart; omega), pair_block_length 0,
    List.getElem?_append_left (by rw [b4_region_length]; unfold qtStart; omega), b4Region,
    List.getElem?_append_right (by rw [flatMap_length_uniform _ 1024 b4_group_length]; unfold qtStart; omega),
    flatMap_length_uniform _ 1024 b4_group_length,
    List.getElem?_append_left (by rw [qt_region_length]; unfold qtStart; omega),
    show qtStart d + i - 6144 - 4096 - 1024*0 = 64*d+i by unfold qtStart; omega,
    flatMap_get_uniform _ 64 qt_variant_length 24 d i hd hi]

theorem qt_codes (d : Nat) (hd : d < 24) :
    CodeAt (qtStart d) [.SLLI .x28 .x10 (BitVec.ofNat 6 3), .ADD .x30 .x28 (baseR 2), .ADDI .x30 .x30 (BitVec.ofNat 12 (1472*(d/3/4)))] ∧
    CodeAt (qtStart d+3) (hybFour .x30 (64+32*((d%3+1)%3)+368*(d/3%4)) (272)) ∧
    CodeAt (qtStart d+11) (hybFour .x30 (64+32*((d%3+2)%3)+368*(d/3%4)) (304)) ∧
    CodeAt (qtStart d+19) [.SLLI .x28 .x10 (BitVec.ofNat 6 2), .ADD .x7 .x28 (baseR 3)] ∧
    CodeAt (qtStart d+21) (hybFour .x7 (368*(d/3/2)+128-32*(d/3%2)) (336)) ∧
    CodeAt (qtStart d+29) [.SLLI .x28 .x10 (BitVec.ofNat 6 1), .ADD .x7 .x28 (baseR 4)] ∧
    CodeAt (qtStart d+31) (hybFour .x7 (368*(d/3/4)+128-32*(d/3/2%2)) (368)) ∧
    CodeAt (qtStart d+39) [.ADD .x7 .x10 (baseR 5)] ∧
    CodeAt (qtStart d+40) (hybFour .x7 (368*(d/3/8)+128-32*(d/3/4%2)) (400)) ∧
    program[qtStart d+48]? = some (.JAL .x0 (backJump (qtStart d+48) 590)) := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := qt_local d hd
  have get := fun i (hi : i < 64) => qts_get d i hd hi
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hi
    rw [get _ (by omega)]
    interval_cases i
    · exact l0
    · exact l1
    · exact l2
  · rw [hyb_four_len] at hi; rw [show qtStart d+3+i = qtStart d+(3+i) by omega, get _ (by omega)]; exact l3 i hi
  · rw [hyb_four_len] at hi; rw [show qtStart d+11+i = qtStart d+(11+i) by omega, get _ (by omega)]; exact l4 i hi
  · simp only [List.length_cons, List.length_nil] at hi
    rw [show qtStart d+19+i = qtStart d+(19+i) by omega, get _ (by omega)]
    interval_cases i
    · exact l5
    · exact l6
  · rw [hyb_four_len] at hi; rw [show qtStart d+21+i = qtStart d+(21+i) by omega, get _ (by omega)]; exact l7 i hi
  · simp only [List.length_cons, List.length_nil] at hi
    rw [show qtStart d+29+i = qtStart d+(29+i) by omega, get _ (by omega)]
    interval_cases i
    · exact l8
    · exact l9
  · rw [hyb_four_len] at hi; rw [show qtStart d+31+i = qtStart d+(31+i) by omega, get _ (by omega)]; exact l10 i hi
  · simp only [List.length_cons, List.length_nil] at hi
    rw [show qtStart d+39+i = qtStart d+(39+i) by omega, get _ (by omega)]
    interval_cases i
    exact l11
  · rw [hyb_four_len] at hi; rw [show qtStart d+40+i = qtStart d+(40+i) by omega, get _ (by omega)]; exact l12 i hi
  · rw [get 48 (by omega)]; exact l13


theorem chas_get (d i : Nat) (hd : d < 16) (hi : i < 64) :
    program[chaStart d + i]? = (chaVariantCode d)[i]? := by
  obtain ⟨pre, hl, hprog⟩ := program_pairs
  rw [hprog, List.getElem?_append_right (by unfold chaStart; omega), hl, pairsList, List.append_assoc,
    List.getElem?_append_right (by rw [pair_block_length 0]; unfold chaStart; omega), pair_block_length 0,
    List.getElem?_append_left (by rw [b4_region_length]; unfold chaStart; omega), b4Region,
    List.getElem?_append_right (by rw [flatMap_length_uniform _ 1024 b4_group_length]; unfold chaStart; omega),
    flatMap_length_uniform _ 1024 b4_group_length,
    List.getElem?_append_right (by rw [qt_region_length]; unfold chaStart; omega), qt_region_length,
    List.getElem?_append_right (by rw [List.length_replicate]; unfold chaStart; omega), List.length_replicate,
    List.getElem?_append_left (by rw [cha_region_length]; unfold chaStart; omega),
    show chaStart d + i - 6144 - 4096 - 1024*0 - 1536 - 512 = 64*d+i by unfold chaStart; omega,
    flatMap_get_uniform _ 64 cha_variant_length 16 d i hd hi]

theorem cha_codes (d : Nat) (hd : d < 16) :
    CodeAt (chaStart d) [.SLLI .x28 .x10 (BitVec.ofNat 6 3), .ADD .x7 .x28 (baseR 6), .ADDI .x7 .x7 (BitVec.ofNat 12 (1472*(d/2/4)))] ∧
    CodeAt (chaStart d+3) (hybFour .x7 (368*(d/2%4)+128-32*(d%2)) (432)) ∧
    CodeAt (chaStart d+11) [.SLLI .x28 .x10 (BitVec.ofNat 6 2), .ADD .x7 .x28 (baseR 7)] ∧
    CodeAt (chaStart d+13) (hybFour .x7 (368*(d/4)+128-32*(d/2%2)) (464)) ∧
    CodeAt (chaStart d+21) [.SLLI .x28 .x10 (BitVec.ofNat 6 1), .ADD .x7 .x28 (baseR 8)] ∧
    CodeAt (chaStart d+23) (hybFour .x7 (368*(d/8)+128-32*(d/4%2)) (496)) ∧
    CodeAt (chaStart d+31) [.ADD .x7 .x10 (baseR 9)] ∧
    CodeAt (chaStart d+32) (hybFour .x7 (368*(d/16)+128-32*(d/8%2)) (528)) ∧
    program[chaStart d+40]? = some (.JAL .x0 (backJump (chaStart d+40) 597)) := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := cha_local d hd
  have get := fun i (hi : i < 64) => chas_get d i hd hi
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hi
    rw [get _ (by omega)]
    interval_cases i
    · exact l0
    · exact l1
    · exact l2
  · rw [hyb_four_len] at hi; rw [show chaStart d+3+i = chaStart d+(3+i) by omega, get _ (by omega)]; exact l3 i hi
  · simp only [List.length_cons, List.length_nil] at hi
    rw [show chaStart d+11+i = chaStart d+(11+i) by omega, get _ (by omega)]
    interval_cases i
    · exact l4
    · exact l5
  · rw [hyb_four_len] at hi; rw [show chaStart d+13+i = chaStart d+(13+i) by omega, get _ (by omega)]; exact l6 i hi
  · simp only [List.length_cons, List.length_nil] at hi
    rw [show chaStart d+21+i = chaStart d+(21+i) by omega, get _ (by omega)]
    interval_cases i
    · exact l7
    · exact l8
  · rw [hyb_four_len] at hi; rw [show chaStart d+23+i = chaStart d+(23+i) by omega, get _ (by omega)]; exact l9 i hi
  · simp only [List.length_cons, List.length_nil] at hi
    rw [show chaStart d+31+i = chaStart d+(31+i) by omega, get _ (by omega)]
    interval_cases i
    exact l10
  · rw [hyb_four_len] at hi; rw [show chaStart d+32+i = chaStart d+(32+i) by omega, get _ (by omega)]; exact l11 i hi
  · rw [get 40 (by omega)]; exact l12


theorem chbs_get (d i : Nat) (hd : d < 8) (hi : i < 32) :
    program[chbStart d + i]? = (chbVariantCode d)[i]? := by
  obtain ⟨pre, hl, hprog⟩ := program_pairs
  rw [hprog, List.getElem?_append_right (by unfold chbStart; omega), hl, pairsList, List.append_assoc,
    List.getElem?_append_right (by rw [pair_block_length 0]; unfold chbStart; omega), pair_block_length 0,
    List.getElem?_append_left (by rw [b4_region_length]; unfold chbStart; omega), b4Region,
    List.getElem?_append_right (by rw [flatMap_length_uniform _ 1024 b4_group_length]; unfold chbStart; omega),
    flatMap_length_uniform _ 1024 b4_group_length,
    List.getElem?_append_right (by rw [qt_region_length]; unfold chbStart; omega), qt_region_length,
    List.getElem?_append_right (by rw [List.length_replicate]; unfold chbStart; omega), List.length_replicate,
    List.getElem?_append_right (by rw [cha_region_length]; unfold chbStart; omega), cha_region_length,
    List.getElem?_append_left (by rw [chb_region_length]; unfold chbStart; omega),
    show chbStart d + i - 6144 - 4096 - 1024*0 - 1536 - 512 - 1024 = 32*d+i by unfold chbStart; omega,
    flatMap_get_uniform _ 32 chb_variant_length 8 d i hd hi]

theorem chb_codes (d : Nat) (hd : d < 8) :
    CodeAt (chbStart d) [.SLLI .x28 .x10 (BitVec.ofNat 6 2), .ADD .x7 .x28 (baseR 10)] ∧
    CodeAt (chbStart d+2) (hybFour .x7 (368*(d/2)+128-32*(d%2)) (560)) ∧
    CodeAt (chbStart d+10) [.SLLI .x28 .x10 (BitVec.ofNat 6 1), .ADD .x7 .x28 (baseR 11)] ∧
    CodeAt (chbStart d+12) (hybFour .x7 (368*(d/4)+128-32*(d/2%2)) (592)) ∧
    CodeAt (chbStart d+20) [.ADD .x7 .x10 (baseR 12)] ∧
    CodeAt (chbStart d+21) (hybFour .x7 (368*(d/8)+128-32*(d/4%2)) (624)) ∧
    program[chbStart d+29]? = some (.JAL .x0 (backJump (chbStart d+29) 604)) := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8⟩ := chb_local d hd
  have get := fun i (hi : i < 32) => chbs_get d i hd hi
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hi
    rw [get _ (by omega)]
    interval_cases i
    · exact l0
    · exact l1
  · rw [hyb_four_len] at hi; rw [show chbStart d+2+i = chbStart d+(2+i) by omega, get _ (by omega)]; exact l2 i hi
  · simp only [List.length_cons, List.length_nil] at hi
    rw [show chbStart d+10+i = chbStart d+(10+i) by omega, get _ (by omega)]
    interval_cases i
    · exact l3
    · exact l4
  · rw [hyb_four_len] at hi; rw [show chbStart d+12+i = chbStart d+(12+i) by omega, get _ (by omega)]; exact l5 i hi
  · simp only [List.length_cons, List.length_nil] at hi
    rw [show chbStart d+20+i = chbStart d+(20+i) by omega, get _ (by omega)]
    interval_cases i
    exact l6
  · rw [hyb_four_len] at hi; rw [show chbStart d+21+i = chbStart d+(21+i) by omega, get _ (by omega)]; exact l7 i hi
  · rw [get 29 (by omega)]; exact l8


theorem cha_ptr (t : MachineState) (k C L Q B : Nat) (hk : (k = 2 ∧ C = 1472) ∨ (k = 1 ∧ C = 736))
    (hL : L = 7 ∨ L = 8)
    (hQ : Q < 2^40) (hB : B < 2^41) (xp : t.getReg .x10 = BitVec.ofNat 64 (368*Q))
    (xb : t.getReg (baseR L) = BitVec.ofNat 64 B) :
    let u := ([.SLLI .x28 .x10 (BitVec.ofNat 6 k), .ADD .x7 .x28 (baseR L)] : List Instr).foldl execInstrBr t
    u.getReg .x7 = BitVec.ofNat 64 (C*Q+B) ∧ (∀ r, r ≠ .x7 → r ≠ .x28 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · rcases hL with rfl | rfl <;> rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [baseR] at xb
      simp [u, execInstrBr, xp, xb, baseR]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
  · intro r a b; simp [u, execInstrBr, Ne.symm a, Ne.symm b]

theorem cha_ptrA (t : MachineState) (Q B A : Nat) (hQ : Q < 2^40) (hB : B < 2^41) (hA : A < 2048)
    (xp : t.getReg .x10 = BitVec.ofNat 64 (368*Q)) (xb : t.getReg (baseR 6) = BitVec.ofNat 64 B) :
    let u := ([.SLLI .x28 .x10 (BitVec.ofNat 6 3), .ADD .x7 .x28 (baseR 6), .ADDI .x7 .x7 (BitVec.ofNat 12 A)] :
      List Instr).foldl execInstrBr t
    u.getReg .x7 = BitVec.ofNat 64 (2944*Q+B+A) ∧ (∀ r, r ≠ .x7 → r ≠ .x28 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · simp only [baseR] at xb
    simp [u, execInstrBr, xp, xb, baseR]
    rw [sext_small A hA]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  · intro r a b; simp [u, execInstrBr, Ne.symm a, Ne.symm b]

theorem cha_ptr0 (t : MachineState) (Q B : Nat) (hQ : Q < 2^40) (hB : B < 2^41)
    (xp : t.getReg .x10 = BitVec.ofNat 64 (368*Q)) (xb : t.getReg (baseR 9) = BitVec.ofNat 64 B) :
    let u := ([.ADD .x7 .x10 (baseR 9)] : List Instr).foldl execInstrBr t
    u.getReg .x7 = BitVec.ofNat 64 (368*Q+B) ∧ (∀ r, r ≠ .x7 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · simp only [baseR] at xb; simp [u, execInstrBr, xp, xb, baseR]; rw [add_nat]
  · intro r a; simp [u, execInstrBr, Ne.symm a]

set_option maxHeartbeats 40000000 in
/-- Binary levels 6-9 (binary indices 3-6) through one dispatch on `x6 % 16`. -/
theorem cha_level (init : MachineState) (positions : Positions) (o : Nat)
    (present : o < positions.card) (card : positions.card ≤ LENGTH) (t : MachineState)
    (pc : t.pc = BitVec.ofNat 64 (4096+4*590))
    (x6 : t.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/(75*2^3))) (fixed : Fixed positions o t)
    (inv : Inv init t (wordSource positions) (82*o+42+4*3)) :
    ∃ u, Runs t u 48 51 ∧ Inv init u (wordSource positions) (82*o+42+4*(3+4)) ∧
      u.pc = BitVec.ofNat 64 (4096+4*597) ∧
      u.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/(75*2^(3+4))) ∧ Fixed positions o u := by
  let i := ordinalIndex positions o
  have hi : i < LENGTH := ordinal_index_lt positions o
  have hL : LENGTH = 16777216 := rfl
  have codes := cha_head_code
  rw [cha_d_split] at codes
  have headCode : CodeAt 590 chaHeadB := codes.left
  have restCode := codes.right
  rw [show chaHeadB.length = 3 from rfl] at restCode
  have dispCode := restCode.left
  have jalrCode := (restCode.right) 0 (by simp)
  simp only [List.length_cons, List.length_nil] at jalrCode
  let n := i/(75*2^3)
  have n_small : n < 2^40 := by
    have := Nat.div_le_self i (75*2^3); omega
  have tb := tb_val
  have pb := pb_val
  let h0 := chaHeadB.foldl execInstrBr t
  have run0 : Runs t h0 3 6 := (runs_pure _ _ t headCode pc rfl).cast rfl (by
    simp [chaHeadB, cost, instructionCycles])
  obtain ⟨r25, r6, rp, keep0⟩ := cha_head_regs t n n_small x6 fixed.x23
  have pc0 : h0.pc = BitVec.ofNat 64 (4096+4*(590+3)) := by
    rw [pure_pc _ _ rfl, pc, pc_offset]; rfl
  have f0 : Fixed positions o h0 := fixed.keep2 keep0
  let h1 := ([.SLLI .x7 .x25 8, .LUI .x28 (BitVec.ofNat 20 13), .ADD .x7 .x7 .x28] : List Instr).foldl execInstrBr h0
  have run1 : Runs h0 h1 3 3 := (runs_pure _ _ h0 dispCode pc0 rfl).cast rfl (by simp [cost, instructionCycles])
  have pc1 : h1.pc = BitVec.ofNat 64 (4096+4*(590+3+3)) := by
    rw [pure_pc _ _ rfl, pc0, pc_offset]; rfl
  let d := n%16
  have hd : d < 16 := Nat.mod_lt _ (by decide)
  obtain ⟨target, keep1⟩ := cha_dispatch h0 d hd r25
  have f1 : Fixed positions o h1 := f0.keep (fun r hr => keep1 r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  let h2 := execInstrBr h1 (.JALR .x0 .x7 0)
  have run2 : Runs h1 h2 1 1 := runs_jump h1 _ (590+3+3) (by simpa using jalrCode) pc1 rfl rfl
  have pc2 : h2.pc = BitVec.ofNat 64 (4096+4*chaStart d) := by
    show (execInstrBr h1 (.JALR .x0 .x7 0)).pc = _
    rw [jalr_zero, set_pc_pc]; exact target
  have k2 : ∀ r, h2.getReg r = h1.getReg r := by
    intro r; show (execInstrBr h1 (.JALR .x0 .x7 0)).getReg r = _; rw [jalr_zero]; simp
  have m2 : h2.mem = h1.mem := by show (execInstrBr h1 (.JALR .x0 .x7 0)).mem = _; rw [jalr_zero, set_pc_mem]
  have f2 : Fixed positions o h2 := f1.keep (fun r _ => k2 r)
  have xp2 : h2.getReg .x10 = BitVec.ofNat 64 (368*(n/16)) := by rw [k2, keep1 _ (by decide) (by decide), rp]
  have inv2 : Inv init h2 (wordSource positions) (82*o+42+4*3) := inv.of_mem (by rw [m2, pure_mem _ _ rfl, pure_mem _ _ rfl])
  have q_small : n/16 < 2^40 := by omega
  have bL (L : Nat) (hL : L < 13) (w0 : MachineState) (f : Fixed positions o w0) :
      w0.getReg (baseR L) = BitVec.ofNat 64 (pentaGroupBase L+40+trapdoorBase) := f.bases L hL
  have bnd (L : Nat) (hL : L < 22) : pentaGroupBase L+40+trapdoorBase < 2^41 := by
    have := base_bound L hL; rw [tb]; omega
  have count (m : Nat) (hm : m < 10) : i/(75*2^m)/2 < pentaCount (3+m+1) := by
    have c := div_lt_count i hi (3+(m+1))
    rw [place_value_bin (m+1) (by omega)] at c
    rwa [Nat.div_div_eq_div_mul, show 75*2^m*2 = 75*2^(m+1) by ring]
  have sib (L m : Nat) (hLm : L = 3+m) (hm : m < 10) (S src start : Nat)
      (cd : CodeAt start (hybFour .x7 src (336+32*m))) (hs : src+24 < 2048) (w0 : MachineState)
      (pcv : w0.pc = BitVec.ofNat 64 (4096+4*start)) (vx : w0.getReg .x7 = BitVec.ofNat 64 S)
      (v21 : w0.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(82*o)))
      (srcEq : S+src = trapdoorBase+pentaGroupSlotOffset L (i/(75*2^m)/2) (4-i/(75*2^m)%2))
      (gIn : i/(75*2^m)/2 < pentaCount (L+1)) (hL22 : L < 22)
      (invv : Inv init w0 (wordSource positions) (82*o+42+4*m)) :
      ∃ w, Runs w0 w 8 8 ∧ Inv init w (wordSource positions) (82*o+42+4*(m+1)) ∧
        w.pc = BitVec.ofNat 64 (4096+4*(start+8)) ∧ (∀ r, r ≠ .x31 → w.getReg r = w0.getReg r) := by
    have room := base_bound L hL22
    have al := group_aligned L (by omega)
    have gb : 368*(i/(75*2^m)/2)+368 ≤ 368*pentaCount (L+1) := by
      have := Nat.mul_le_mul_left 368 gIn; omega
    have slot : 4-i/(75*2^m)%2 < 5 := by omega
    obtain ⟨run, inv', pc', keep⟩ := four_run init (wordSource positions) start .x7 (by decide) (by decide)
      src (336+32*m) S (proofBase+8*(82*o)) (82*o+42+4*m) cd hs (by omega) w0 pcv vx v21 (by omega)
      (by rw [srcEq]; unfold pentaGroupSlotOffset; omega) (by rw [srcEq, tb]; omega)
      (by rw [srcEq, pb]; unfold pentaGroupSlotOffset; omega) (by rw [pb]; unfold MEMORY_BYTES; omega)
      (fun w hw => by rw [hLm] at srcEq; rw [word_source_bin positions o m w (by omega) hw, ← srcEq]; try omega)
      invv
    exact ⟨_, run, inv'.cast_count (by ring), pc', keep⟩
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := cha_codes d hd
  have dd : d = n%16 := rfl
  have e0 : i/(75*2^3) = n := rfl
  have e1 : i/(75*2^4) = n/2 := by
    show _ = i/(75*2^3)/2; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  have e2 : i/(75*2^5) = n/4 := by
    show _ = i/(75*2^3)/4; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  have e3 : i/(75*2^6) = n/8 := by
    show _ = i/(75*2^3)/8; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  have e4 : i/(75*2^(3+4)) = n/16 := by
    show _ = i/(75*2^3)/16; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  -- level 6 (binary 3)
  let p0 := ([.SLLI .x28 .x10 (BitVec.ofNat 6 3), .ADD .x7 .x28 (baseR 6), .ADDI .x7 .x7 (BitVec.ofNat 12 (1472*(d/2/4)))] : List Instr).foldl execInstrBr h2
  have rp0 : Runs h2 p0 3 3 := (runs_pure _ _ h2 c0 pc2 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p0, kp0⟩ := cha_ptrA h2 (n/16) _ (1472*(d/2/4)) q_small (bnd 6 (by decide)) (by omega) xp2 (bL 6 (by decide) h2 f2)
  have kq0 : ∀ r, r ≠ .x7 → r ≠ .x28 → p0.getReg r = h2.getReg r := kp0
  have pp0 : p0.pc = BitVec.ofNat 64 (4096+4*(chaStart d+3)) := by
    rw [pure_pc _ _ rfl, pc2, pc_offset]; congr 1
  have fp0 : Fixed positions o p0 := f2.keep (fun r hr => kq0 r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  obtain ⟨w0, rw0, iw0, pw0, kw0⟩ := sib 6 3 rfl (by decide) _ _ _ c1 (by omega) p0 pp0 x7p0 fp0.x21
    (by rw [e0, dd]; unfold pentaGroupSlotOffset; omega) (count 3 (by decide)) (by decide)
    ((inv2.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw0 : Fixed positions o w0 := fp0.keep (fun r hr => kw0 r (scratch_of_ne hr).2.2.2.2.2.1)
  have pv0 : w0.pc = BitVec.ofNat 64 (4096+4*(chaStart d+11)) := by
    rw [pw0, show chaStart d+3+8 = chaStart d+11 by omega]
  have xw0 : w0.getReg .x10 = BitVec.ofNat 64 (368*(n/16)) := by rw [kw0 _ (by decide), kq0 _ (by decide) (by decide), xp2]
  -- level 7 (binary 4)
  let p1 := ([.SLLI .x28 .x10 (BitVec.ofNat 6 2), .ADD .x7 .x28 (baseR 7)] : List Instr).foldl execInstrBr w0
  have rp1 : Runs w0 p1 2 2 := (runs_pure _ _ w0 c2 pv0 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p1, kp1⟩ := cha_ptr w0 2 1472 7 (n/16) _ (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) q_small (bnd 7 (by decide)) xw0 (bL 7 (by decide) w0 fw0)
  have kq1 : ∀ r, r ≠ .x7 → r ≠ .x28 → p1.getReg r = w0.getReg r := kp1
  have pp1 : p1.pc = BitVec.ofNat 64 (4096+4*(chaStart d+13)) := by
    rw [pure_pc _ _ rfl, pv0, pc_offset]; congr 1
  have fp1 : Fixed positions o p1 := fw0.keep (fun r hr => kq1 r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  obtain ⟨w1, rw1, iw1, pw1, kw1⟩ := sib 7 4 rfl (by decide) _ _ _ c3 (by omega) p1 pp1 x7p1 fp1.x21
    (by rw [e1, dd]; unfold pentaGroupSlotOffset; omega) (count 4 (by decide)) (by decide)
    ((iw0.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw1 : Fixed positions o w1 := fp1.keep (fun r hr => kw1 r (scratch_of_ne hr).2.2.2.2.2.1)
  have pv1 : w1.pc = BitVec.ofNat 64 (4096+4*(chaStart d+21)) := by
    rw [pw1, show chaStart d+13+8 = chaStart d+21 by omega]
  have xw1 : w1.getReg .x10 = BitVec.ofNat 64 (368*(n/16)) := by rw [kw1 _ (by decide), kq1 _ (by decide) (by decide), xw0]
  -- level 8 (binary 5)
  let p2 := ([.SLLI .x28 .x10 (BitVec.ofNat 6 1), .ADD .x7 .x28 (baseR 8)] : List Instr).foldl execInstrBr w1
  have rp2 : Runs w1 p2 2 2 := (runs_pure _ _ w1 c4 pv1 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p2, kp2⟩ := cha_ptr w1 1 736 8 (n/16) _ (Or.inr (⟨rfl, rfl⟩)) (Or.inr (rfl)) q_small (bnd 8 (by decide)) xw1 (bL 8 (by decide) w1 fw1)
  have kq2 : ∀ r, r ≠ .x7 → r ≠ .x28 → p2.getReg r = w1.getReg r := kp2
  have pp2 : p2.pc = BitVec.ofNat 64 (4096+4*(chaStart d+23)) := by
    rw [pure_pc _ _ rfl, pv1, pc_offset]; congr 1
  have fp2 : Fixed positions o p2 := fw1.keep (fun r hr => kq2 r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  obtain ⟨w2, rw2, iw2, pw2, kw2⟩ := sib 8 5 rfl (by decide) _ _ _ c5 (by omega) p2 pp2 x7p2 fp2.x21
    (by rw [e2, dd]; unfold pentaGroupSlotOffset; omega) (count 5 (by decide)) (by decide)
    ((iw1.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw2 : Fixed positions o w2 := fp2.keep (fun r hr => kw2 r (scratch_of_ne hr).2.2.2.2.2.1)
  have pv2 : w2.pc = BitVec.ofNat 64 (4096+4*(chaStart d+31)) := by
    rw [pw2, show chaStart d+23+8 = chaStart d+31 by omega]
  have xw2 : w2.getReg .x10 = BitVec.ofNat 64 (368*(n/16)) := by rw [kw2 _ (by decide), kq2 _ (by decide) (by decide), xw1]
  -- level 9 (binary 6)
  let p3 := ([.ADD .x7 .x10 (baseR 9)] : List Instr).foldl execInstrBr w2
  have rp3 : Runs w2 p3 1 1 := (runs_pure _ _ w2 c6 pv2 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p3, kp3⟩ := cha_ptr0 w2 (n/16) _ q_small (bnd 9 (by decide)) xw2 (bL 9 (by decide) w2 fw2)
  have pp3 : p3.pc = BitVec.ofNat 64 (4096+4*(chaStart d+32)) := by
    rw [pure_pc _ _ rfl, pv2, pc_offset]; congr 1
  have fp3 : Fixed positions o p3 := fw2.keep (fun r hr => kp3 r (scratch_of_ne hr).2.1)
  obtain ⟨w3, rw3, iw3, pw3, kw3⟩ := sib 9 6 rfl (by decide) _ _ _ c7 (by omega) p3 pp3 x7p3 fp3.x21
    (by rw [e3, dd]; unfold pentaGroupSlotOffset; omega) (count 6 (by decide)) (by decide)
    ((iw2.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw3 : Fixed positions o w3 := fp3.keep (fun r hr => kw3 r (scratch_of_ne hr).2.2.2.2.2.1)
  have pv3 : w3.pc = BitVec.ofNat 64 (4096+4*(chaStart d+40)) := by
    rw [pw3, show chaStart d+32+8 = chaStart d+40 by omega]
  -- the return jump
  let u := execInstrBr w3 (.JAL .x0 (backJump (chaStart d+40) 597))
  have run5 : Runs w3 u 1 1 := runs_jump w3 _ _ c8 pv3 rfl rfl
  have ku : ∀ r, u.getReg r = w3.getReg r := by intro r; show (execInstrBr w3 _).getReg r = _; rw [jal_zero]; simp
  have mu : u.mem = w3.mem := by show (execInstrBr w3 _).mem = _; rw [jal_zero, set_pc_mem]
  refine ⟨u, (run0.trans (run1.trans (run2.trans (rp0.trans (rw0.trans (rp1.trans (rw1.trans (rp2.trans (rw2.trans (rp3.trans (rw3.trans run5))))))))))).cast rfl rfl,
    ((iw3.of_mem mu).cast_count (by ring)), ?_, ?_, fw3.keep (fun r _ => ku r)⟩
  · show (execInstrBr w3 _).pc = _
    rw [jal_zero, set_pc_pc, pv3]
    exact cha_back d hd
  · rw [ku, kw3 _ (by decide), kp3 _ (by decide), kw2 _ (by decide), kq2 _ (by decide) (by decide), kw1 _ (by decide), kq1 _ (by decide) (by decide), kw0 _ (by decide), kq0 _ (by decide) (by decide), k2, keep1 _ (by decide) (by decide), r6, ← e4]

theorem chb_ptr (t : MachineState) (k C L Q B : Nat) (hk : (k = 2 ∧ C = 1472) ∨ (k = 1 ∧ C = 736))
    (hL : L = 10 ∨ L = 11)
    (hQ : Q < 2^40) (hB : B < 2^41) (xp : t.getReg .x10 = BitVec.ofNat 64 (368*Q))
    (xb : t.getReg (baseR L) = BitVec.ofNat 64 B) :
    let u := ([.SLLI .x28 .x10 (BitVec.ofNat 6 k), .ADD .x7 .x28 (baseR L)] : List Instr).foldl execInstrBr t
    u.getReg .x7 = BitVec.ofNat 64 (C*Q+B) ∧ (∀ r, r ≠ .x7 → r ≠ .x28 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · rcases hL with rfl | rfl <;> rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [baseR] at xb
      simp [u, execInstrBr, xp, xb, baseR]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
  · intro r a b; simp [u, execInstrBr, Ne.symm a, Ne.symm b]

theorem chb_ptr0 (t : MachineState) (Q B : Nat) (hQ : Q < 2^40) (hB : B < 2^41)
    (xp : t.getReg .x10 = BitVec.ofNat 64 (368*Q)) (xb : t.getReg (baseR 12) = BitVec.ofNat 64 B) :
    let u := ([.ADD .x7 .x10 (baseR 12)] : List Instr).foldl execInstrBr t
    u.getReg .x7 = BitVec.ofNat 64 (368*Q+B) ∧ (∀ r, r ≠ .x7 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · simp only [baseR] at xb; simp [u, execInstrBr, xp, xb, baseR]; rw [add_nat]
  · intro r a; simp [u, execInstrBr, Ne.symm a]

set_option maxHeartbeats 40000000 in
/-- Binary levels 10-12 (binary indices 7-9) through one dispatch on `x6 % 8`. -/
theorem chb_level (init : MachineState) (positions : Positions) (o : Nat)
    (present : o < positions.card) (card : positions.card ≤ LENGTH) (t : MachineState)
    (pc : t.pc = BitVec.ofNat 64 (4096+4*597))
    (x6 : t.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/(75*2^7))) (fixed : Fixed positions o t)
    (inv : Inv init t (wordSource positions) (82*o+42+4*7)) :
    ∃ u, Runs t u 37 40 ∧ Inv init u (wordSource positions) (82*o+42+4*(7+3)) ∧
      u.pc = BitVec.ofNat 64 (4096+4*604) ∧
      u.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/(75*2^(7+3))) ∧ Fixed positions o u := by
  let i := ordinalIndex positions o
  have hi : i < LENGTH := ordinal_index_lt positions o
  have hL : LENGTH = 16777216 := rfl
  have codes := chb_head_code
  rw [chb_d_split] at codes
  have headCode : CodeAt 597 chbHeadB := codes.left
  have restCode := codes.right
  rw [show chbHeadB.length = 3 from rfl] at restCode
  have dispCode := restCode.left
  have jalrCode := (restCode.right) 0 (by simp)
  simp only [List.length_cons, List.length_nil] at jalrCode
  let n := i/(75*2^7)
  have n_small : n < 2^40 := by
    have := Nat.div_le_self i (75*2^7); omega
  have tb := tb_val
  have pb := pb_val
  let h0 := chbHeadB.foldl execInstrBr t
  have run0 : Runs t h0 3 6 := (runs_pure _ _ t headCode pc rfl).cast rfl (by
    simp [chbHeadB, cost, instructionCycles])
  obtain ⟨r25, r6, rp, keep0⟩ := chb_head_regs t n n_small x6 fixed.x23
  have pc0 : h0.pc = BitVec.ofNat 64 (4096+4*(597+3)) := by
    rw [pure_pc _ _ rfl, pc, pc_offset]; rfl
  have f0 : Fixed positions o h0 := fixed.keep2 keep0
  let h1 := ([.SLLI .x7 .x25 7, .LUI .x28 (BitVec.ofNat 20 14), .ADD .x7 .x7 .x28] : List Instr).foldl execInstrBr h0
  have run1 : Runs h0 h1 3 3 := (runs_pure _ _ h0 dispCode pc0 rfl).cast rfl (by simp [cost, instructionCycles])
  have pc1 : h1.pc = BitVec.ofNat 64 (4096+4*(597+3+3)) := by
    rw [pure_pc _ _ rfl, pc0, pc_offset]; rfl
  let d := n%8
  have hd : d < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨target, keep1⟩ := chb_dispatch h0 d hd r25
  have f1 : Fixed positions o h1 := f0.keep (fun r hr => keep1 r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  let h2 := execInstrBr h1 (.JALR .x0 .x7 0)
  have run2 : Runs h1 h2 1 1 := runs_jump h1 _ (597+3+3) (by simpa using jalrCode) pc1 rfl rfl
  have pc2 : h2.pc = BitVec.ofNat 64 (4096+4*chbStart d) := by
    show (execInstrBr h1 (.JALR .x0 .x7 0)).pc = _
    rw [jalr_zero, set_pc_pc]; exact target
  have k2 : ∀ r, h2.getReg r = h1.getReg r := by
    intro r; show (execInstrBr h1 (.JALR .x0 .x7 0)).getReg r = _; rw [jalr_zero]; simp
  have m2 : h2.mem = h1.mem := by show (execInstrBr h1 (.JALR .x0 .x7 0)).mem = _; rw [jalr_zero, set_pc_mem]
  have f2 : Fixed positions o h2 := f1.keep (fun r _ => k2 r)
  have xp2 : h2.getReg .x10 = BitVec.ofNat 64 (368*(n/8)) := by rw [k2, keep1 _ (by decide) (by decide), rp]
  have inv2 : Inv init h2 (wordSource positions) (82*o+42+4*7) := inv.of_mem (by rw [m2, pure_mem _ _ rfl, pure_mem _ _ rfl])
  have q_small : n/8 < 2^40 := by omega
  have bL (L : Nat) (hL : L < 13) (w0 : MachineState) (f : Fixed positions o w0) :
      w0.getReg (baseR L) = BitVec.ofNat 64 (pentaGroupBase L+40+trapdoorBase) := f.bases L hL
  have bnd (L : Nat) (hL : L < 22) : pentaGroupBase L+40+trapdoorBase < 2^41 := by
    have := base_bound L hL; rw [tb]; omega
  have count (m : Nat) (hm : m < 10) : i/(75*2^m)/2 < pentaCount (3+m+1) := by
    have c := div_lt_count i hi (3+(m+1))
    rw [place_value_bin (m+1) (by omega)] at c
    rwa [Nat.div_div_eq_div_mul, show 75*2^m*2 = 75*2^(m+1) by ring]
  have sib (L m : Nat) (hLm : L = 3+m) (hm : m < 10) (S src start : Nat)
      (cd : CodeAt start (hybFour .x7 src (336+32*m))) (hs : src+24 < 2048) (w0 : MachineState)
      (pcv : w0.pc = BitVec.ofNat 64 (4096+4*start)) (vx : w0.getReg .x7 = BitVec.ofNat 64 S)
      (v21 : w0.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(82*o)))
      (srcEq : S+src = trapdoorBase+pentaGroupSlotOffset L (i/(75*2^m)/2) (4-i/(75*2^m)%2))
      (gIn : i/(75*2^m)/2 < pentaCount (L+1)) (hL22 : L < 22)
      (invv : Inv init w0 (wordSource positions) (82*o+42+4*m)) :
      ∃ w, Runs w0 w 8 8 ∧ Inv init w (wordSource positions) (82*o+42+4*(m+1)) ∧
        w.pc = BitVec.ofNat 64 (4096+4*(start+8)) ∧ (∀ r, r ≠ .x31 → w.getReg r = w0.getReg r) := by
    have room := base_bound L hL22
    have al := group_aligned L (by omega)
    have gb : 368*(i/(75*2^m)/2)+368 ≤ 368*pentaCount (L+1) := by
      have := Nat.mul_le_mul_left 368 gIn; omega
    have slot : 4-i/(75*2^m)%2 < 5 := by omega
    obtain ⟨run, inv', pc', keep⟩ := four_run init (wordSource positions) start .x7 (by decide) (by decide)
      src (336+32*m) S (proofBase+8*(82*o)) (82*o+42+4*m) cd hs (by omega) w0 pcv vx v21 (by omega)
      (by rw [srcEq]; unfold pentaGroupSlotOffset; omega) (by rw [srcEq, tb]; omega)
      (by rw [srcEq, pb]; unfold pentaGroupSlotOffset; omega) (by rw [pb]; unfold MEMORY_BYTES; omega)
      (fun w hw => by rw [hLm] at srcEq; rw [word_source_bin positions o m w (by omega) hw, ← srcEq]; try omega)
      invv
    exact ⟨_, run, inv'.cast_count (by ring), pc', keep⟩
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := chb_codes d hd
  have dd : d = n%8 := rfl
  have e0 : i/(75*2^7) = n := rfl
  have e1 : i/(75*2^8) = n/2 := by
    show _ = i/(75*2^7)/2; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  have e2 : i/(75*2^9) = n/4 := by
    show _ = i/(75*2^7)/4; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  have e3 : i/(75*2^(7+3)) = n/8 := by
    show _ = i/(75*2^7)/8; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  -- level 10 (binary 7)
  let p0 := ([.SLLI .x28 .x10 (BitVec.ofNat 6 2), .ADD .x7 .x28 (baseR 10)] : List Instr).foldl execInstrBr h2
  have rp0 : Runs h2 p0 2 2 := (runs_pure _ _ h2 c0 pc2 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p0, kp0⟩ := chb_ptr h2 2 1472 10 (n/8) _ (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) q_small (bnd 10 (by decide)) xp2 (bL 10 (by decide) h2 f2)
  have kq0 : ∀ r, r ≠ .x7 → r ≠ .x28 → p0.getReg r = h2.getReg r := kp0
  have pp0 : p0.pc = BitVec.ofNat 64 (4096+4*(chbStart d+2)) := by
    rw [pure_pc _ _ rfl, pc2, pc_offset]; congr 1
  have fp0 : Fixed positions o p0 := f2.keep (fun r hr => kq0 r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  obtain ⟨w0, rw0, iw0, pw0, kw0⟩ := sib 10 7 rfl (by decide) _ _ _ c1 (by omega) p0 pp0 x7p0 fp0.x21
    (by rw [e0, dd]; unfold pentaGroupSlotOffset; omega) (count 7 (by decide)) (by decide)
    ((inv2.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw0 : Fixed positions o w0 := fp0.keep (fun r hr => kw0 r (scratch_of_ne hr).2.2.2.2.2.1)
  have pv0 : w0.pc = BitVec.ofNat 64 (4096+4*(chbStart d+10)) := by
    rw [pw0, show chbStart d+2+8 = chbStart d+10 by omega]
  have xw0 : w0.getReg .x10 = BitVec.ofNat 64 (368*(n/8)) := by rw [kw0 _ (by decide), kq0 _ (by decide) (by decide), xp2]
  -- level 11 (binary 8)
  let p1 := ([.SLLI .x28 .x10 (BitVec.ofNat 6 1), .ADD .x7 .x28 (baseR 11)] : List Instr).foldl execInstrBr w0
  have rp1 : Runs w0 p1 2 2 := (runs_pure _ _ w0 c2 pv0 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p1, kp1⟩ := chb_ptr w0 1 736 11 (n/8) _ (Or.inr (⟨rfl, rfl⟩)) (Or.inr (rfl)) q_small (bnd 11 (by decide)) xw0 (bL 11 (by decide) w0 fw0)
  have kq1 : ∀ r, r ≠ .x7 → r ≠ .x28 → p1.getReg r = w0.getReg r := kp1
  have pp1 : p1.pc = BitVec.ofNat 64 (4096+4*(chbStart d+12)) := by
    rw [pure_pc _ _ rfl, pv0, pc_offset]; congr 1
  have fp1 : Fixed positions o p1 := fw0.keep (fun r hr => kq1 r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  obtain ⟨w1, rw1, iw1, pw1, kw1⟩ := sib 11 8 rfl (by decide) _ _ _ c3 (by omega) p1 pp1 x7p1 fp1.x21
    (by rw [e1, dd]; unfold pentaGroupSlotOffset; omega) (count 8 (by decide)) (by decide)
    ((iw0.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw1 : Fixed positions o w1 := fp1.keep (fun r hr => kw1 r (scratch_of_ne hr).2.2.2.2.2.1)
  have pv1 : w1.pc = BitVec.ofNat 64 (4096+4*(chbStart d+20)) := by
    rw [pw1, show chbStart d+12+8 = chbStart d+20 by omega]
  have xw1 : w1.getReg .x10 = BitVec.ofNat 64 (368*(n/8)) := by rw [kw1 _ (by decide), kq1 _ (by decide) (by decide), xw0]
  -- level 12 (binary 9)
  let p2 := ([.ADD .x7 .x10 (baseR 12)] : List Instr).foldl execInstrBr w1
  have rp2 : Runs w1 p2 1 1 := (runs_pure _ _ w1 c4 pv1 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p2, kp2⟩ := chb_ptr0 w1 (n/8) _ q_small (bnd 12 (by decide)) xw1 (bL 12 (by decide) w1 fw1)
  have pp2 : p2.pc = BitVec.ofNat 64 (4096+4*(chbStart d+21)) := by
    rw [pure_pc _ _ rfl, pv1, pc_offset]; congr 1
  have fp2 : Fixed positions o p2 := fw1.keep (fun r hr => kp2 r (scratch_of_ne hr).2.1)
  obtain ⟨w2, rw2, iw2, pw2, kw2⟩ := sib 12 9 rfl (by decide) _ _ _ c5 (by omega) p2 pp2 x7p2 fp2.x21
    (by rw [e2, dd]; unfold pentaGroupSlotOffset; omega) (count 9 (by decide)) (by decide)
    ((iw1.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw2 : Fixed positions o w2 := fp2.keep (fun r hr => kw2 r (scratch_of_ne hr).2.2.2.2.2.1)
  have pv2 : w2.pc = BitVec.ofNat 64 (4096+4*(chbStart d+29)) := by
    rw [pw2, show chbStart d+21+8 = chbStart d+29 by omega]
  -- the return jump
  let u := execInstrBr w2 (.JAL .x0 (backJump (chbStart d+29) 604))
  have run5 : Runs w2 u 1 1 := runs_jump w2 _ _ c6 pv2 rfl rfl
  have ku : ∀ r, u.getReg r = w2.getReg r := by intro r; show (execInstrBr w2 _).getReg r = _; rw [jal_zero]; simp
  have mu : u.mem = w2.mem := by show (execInstrBr w2 _).mem = _; rw [jal_zero, set_pc_mem]
  refine ⟨u, (run0.trans (run1.trans (run2.trans (rp0.trans (rw0.trans (rp1.trans (rw1.trans (rp2.trans (rw2.trans run5))))))))).cast rfl rfl,
    ((iw2.of_mem mu).cast_count (by ring)), ?_, ?_, fw2.keep (fun r _ => ku r)⟩
  · show (execInstrBr w2 _).pc = _
    rw [jal_zero, set_pc_pc, pv2]
    exact chb_back d hd
  · rw [ku, kw2 _ (by decide), kp2 _ (by decide), kw1 _ (by decide), kq1 _ (by decide) (by decide), kw0 _ (by decide), kq0 _ (by decide) (by decide), k2, keep1 _ (by decide) (by decide), r6, ← e3]

theorem qt_ptr (t : MachineState) (k C L Q B : Nat) (hk : (k = 2 ∧ C = 1472) ∨ (k = 1 ∧ C = 736))
    (hL : L = 3 ∨ L = 4)
    (hQ : Q < 2^40) (hB : B < 2^41) (xp : t.getReg .x10 = BitVec.ofNat 64 (368*Q))
    (xb : t.getReg (baseR L) = BitVec.ofNat 64 B) :
    let u := ([.SLLI .x28 .x10 (BitVec.ofNat 6 k), .ADD .x7 .x28 (baseR L)] : List Instr).foldl execInstrBr t
    u.getReg .x7 = BitVec.ofNat 64 (C*Q+B) ∧ (∀ r, r ≠ .x7 → r ≠ .x28 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · rcases hL with rfl | rfl <;> rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [baseR] at xb
      simp [u, execInstrBr, xp, xb, baseR]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
  · intro r a b; simp [u, execInstrBr, Ne.symm a, Ne.symm b]

theorem qt_ptr0 (t : MachineState) (Q B : Nat) (hQ : Q < 2^40) (hB : B < 2^41)
    (xp : t.getReg .x10 = BitVec.ofNat 64 (368*Q)) (xb : t.getReg (baseR 5) = BitVec.ofNat 64 B) :
    let u := ([.ADD .x7 .x10 (baseR 5)] : List Instr).foldl execInstrBr t
    u.getReg .x7 = BitVec.ofNat 64 (368*Q+B) ∧ (∀ r, r ≠ .x7 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · simp only [baseR] at xb; simp [u, execInstrBr, xp, xb, baseR]; rw [add_nat]
  · intro r a; simp [u, execInstrBr, Ne.symm a]

theorem qt_qptr (t : MachineState) (Q B A : Nat) (hQ : Q < 2^40) (hB : B < 2^41) (hA : A < 2048)
    (xp : t.getReg .x10 = BitVec.ofNat 64 (368*Q)) (xb : t.getReg (baseR 2) = BitVec.ofNat 64 B) :
    let u := ([.SLLI .x28 .x10 (BitVec.ofNat 6 3), .ADD .x30 .x28 (baseR 2), .ADDI .x30 .x30 (BitVec.ofNat 12 A)] :
      List Instr).foldl execInstrBr t
    u.getReg .x30 = BitVec.ofNat 64 (2944*Q+B+A) ∧ (∀ r, r ≠ .x30 → r ≠ .x28 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · simp only [baseR] at xb
    simp [u, execInstrBr, xp, xb, baseR]
    rw [sext_small A hA]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  · intro r a b; simp [u, execInstrBr, Ne.symm a, Ne.symm b]

set_option maxHeartbeats 40000000 in
/-- The 4-ary level 2 and binary levels 3-5 through one dispatch on `x6 % 24`. -/
theorem qt_level (init : MachineState) (positions : Positions) (o : Nat)
    (present : o < positions.card) (card : positions.card ≤ LENGTH) (t : MachineState)
    (pc : t.pc = BitVec.ofNat 64 (4096+4*574))
    (x6 : t.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/25)) (fixed : Fixed positions o t)
    (inv : Inv init t (wordSource positions) (82*o+34)) :
    ∃ u, Runs t u 57 66 ∧ Inv init u (wordSource positions) (82*o+42+4*(0+3)) ∧
      u.pc = BitVec.ofNat 64 (4096+4*590) ∧
      u.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/(75*2^(0+3))) ∧ Fixed positions o u := by
  let i := ordinalIndex positions o
  have hi : i < LENGTH := ordinal_index_lt positions o
  have hL : LENGTH = 16777216 := rfl
  have codes := hyb_done_code.2.1
  rw [qt_d_split] at codes
  have headCode : CodeAt 574 qtHeadB := codes.left
  have restCode := codes.right
  rw [show qtHeadB.length = 4 from rfl] at restCode
  have dispCode := restCode.left
  have jalrCode := (restCode.right) 0 (by simp)
  simp only [List.length_cons, List.length_nil] at jalrCode
  let n4 := i/25
  let n := i/75
  have hn : n = n4/3 := by show i/75 = i/25/3; rw [Nat.div_div_eq_div_mul]
  have hq8 : n4/24 = n/8 := by rw [hn]; omega
  have n_small : n4 < 2^40 := by
    have := Nat.div_le_self i 25; omega
  have tb := tb_val
  have pb := pb_val
  let h0 := qtHeadB.foldl execInstrBr t
  have run0 : Runs t h0 4 13 := (runs_pure _ _ t headCode pc rfl).cast rfl (by
    simp [qtHeadB, cost, instructionCycles])
  obtain ⟨r25, r6, rp, keep0⟩ := qt_head_regs t n4 n_small x6 fixed.x23
  have pc0 : h0.pc = BitVec.ofNat 64 (4096+4*(574+4)) := by
    rw [pure_pc _ _ rfl, pc, pc_offset]; rfl
  have f0 : Fixed positions o h0 := fixed.keep2 keep0
  let h1 := ([.SLLI .x7 .x25 8, .LUI .x28 11, .ADD .x7 .x7 .x28] : List Instr).foldl execInstrBr h0
  have run1 : Runs h0 h1 3 3 := (runs_pure _ _ h0 dispCode pc0 rfl).cast rfl (by simp [cost, instructionCycles])
  have pc1 : h1.pc = BitVec.ofNat 64 (4096+4*(574+4+3)) := by
    rw [pure_pc _ _ rfl, pc0, pc_offset]; rfl
  let d := n4%24
  have hd : d < 24 := Nat.mod_lt _ (by decide)
  have dd : d = n4%24 := rfl
  obtain ⟨target, keep1⟩ := qt_dispatch h0 d hd r25
  have f1 : Fixed positions o h1 := f0.keep (fun r hr => keep1 r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  let h2 := execInstrBr h1 (.JALR .x0 .x7 0)
  have run2 : Runs h1 h2 1 1 := runs_jump h1 _ (574+4+3) (by simpa using jalrCode) pc1 rfl rfl
  have pc2 : h2.pc = BitVec.ofNat 64 (4096+4*qtStart d) := by
    show (execInstrBr h1 (.JALR .x0 .x7 0)).pc = _
    rw [jalr_zero, set_pc_pc]; exact target
  have k2 : ∀ r, h2.getReg r = h1.getReg r := by
    intro r; show (execInstrBr h1 (.JALR .x0 .x7 0)).getReg r = _; rw [jalr_zero]; simp
  have m2 : h2.mem = h1.mem := by show (execInstrBr h1 (.JALR .x0 .x7 0)).mem = _; rw [jalr_zero, set_pc_mem]
  have f2 : Fixed positions o h2 := f1.keep (fun r _ => k2 r)
  have xp2 : h2.getReg .x10 = BitVec.ofNat 64 (368*(n/8)) := by
    rw [k2, keep1 _ (by decide) (by decide), rp, hq8]
  have inv2 : Inv init h2 (wordSource positions) (82*o+34) := inv.of_mem (by rw [m2, pure_mem _ _ rfl, pure_mem _ _ rfl])
  have q_small : n/8 < 2^40 := by omega
  have bL (L : Nat) (hL : L < 13) (w0 : MachineState) (f : Fixed positions o w0) :
      w0.getReg (baseR L) = BitVec.ofNat 64 (pentaGroupBase L+40+trapdoorBase) := f.bases L hL
  have bnd (L : Nat) (hL : L < 22) : pentaGroupBase L+40+trapdoorBase < 2^41 := by
    have := base_bound L hL; rw [tb]; omega
  obtain ⟨cQ, cq0, cq1, c0, c1, c2, c3, c4, c5, c6⟩ := qt_codes d hd
  -- the 3-ary level 2
  have count4 := div_lt_count i hi 3
  rw [show placeValue 3 = 75 from rfl] at count4
  have g_eq : i/25/3 = i/75 := by rw [Nat.div_div_eq_div_mul]
  have qsib (j : Nat) (hj : j < 2) (S src start : Nat)
      (cd : CodeAt start (hybFour .x30 src (272+32*j))) (hs : src+24 < 2048) (w0 : MachineState)
      (pcv : w0.pc = BitVec.ofNat 64 (4096+4*start)) (vx : w0.getReg .x30 = BitVec.ofNat 64 S)
      (v21 : w0.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(82*o)))
      (srcEq : S+src = trapdoorBase+pentaGroupSlotOffset 2 (i/25/3) (2+(i/25%3+j+1)%3))
      (invv : Inv init w0 (wordSource positions) (82*o+34+4*j)) :
      ∃ w, Runs w0 w 8 8 ∧ Inv init w (wordSource positions) (82*o+34+4*(j+1)) ∧
        w.pc = BitVec.ofNat 64 (4096+4*(start+8)) ∧ (∀ r, r ≠ .x31 → w.getReg r = w0.getReg r) := by
    have room := base_bound 2 (by omega)
    have al := group_aligned 2 (by omega)
    have gLt : i/25/3+1 ≤ pentaCount 3 := by rw [g_eq]; exact count4
    have gb : 368*(i/25/3)+368 ≤ 368*pentaCount 3 := by
      have := Nat.mul_le_mul_left 368 gLt; omega
    have slot : 2+(i/25%3+j+1)%3 < 5 := by omega
    obtain ⟨run, inv', pc', keep⟩ := four_run init (wordSource positions) start .x30 (by decide) (by decide)
      src (272+32*j) S (proofBase+8*(82*o)) (82*o+34+4*j) cd hs (by omega) w0 pcv vx v21 (by omega)
      (by rw [srcEq]; unfold pentaGroupSlotOffset; omega) (by rw [srcEq, tb]; omega)
      (by rw [srcEq, pb]; unfold pentaGroupSlotOffset; omega) (by rw [pb]; unfold MEMORY_BYTES; omega)
      (fun w hw => by rw [word_source_quad positions o j w hj hw, ← srcEq]; try omega)
      invv
    exact ⟨_, run, inv'.cast_count (by ring), pc', keep⟩
  let hq := ([.SLLI .x28 .x10 (BitVec.ofNat 6 3), .ADD .x30 .x28 (baseR 2), .ADDI .x30 .x30 (BitVec.ofNat 12 (1472*(d/3/4)))] :
    List Instr).foldl execInstrBr h2
  have runq : Runs h2 hq 3 3 := (runs_pure _ _ h2 cQ pc2 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x30q, kq⟩ := qt_qptr h2 (n/8) _ (1472*(d/3/4)) q_small (bnd 2 (by decide)) (by omega) xp2 (bL 2 (by decide) h2 f2)
  have pcq : hq.pc = BitVec.ofNat 64 (4096+4*(qtStart d+3)) := by rw [pure_pc _ _ rfl, pc2, pc_offset]; rfl
  have fq : Fixed positions o hq := f2.keep (fun r hr => kq r (scratch_of_ne hr).2.2.2.2.1 (scratch_of_ne hr).2.2.2.1)
  have xpq : hq.getReg .x10 = BitVec.ofNat 64 (368*(n/8)) := by rw [kq _ (by decide) (by decide), xp2]
  have dq : d%3 = i/25%3 := by show n4%24%3 = n4%3; omega
  have g4 : i/25/3 = 8*(n/8)+d/3 := by rw [g_eq]; show n = _; rw [hn]; omega
  have qeq0 : 2944*(n/8)+(pentaGroupBase 2+40+trapdoorBase)+1472*(d/3/4)+(64+32*((d%3+1)%3)+368*(d/3%4)) =
      trapdoorBase+pentaGroupSlotOffset 2 (i/25/3) (2+(i/25%3+0+1)%3) := by
    rw [← dq, g4]; unfold pentaGroupSlotOffset; omega
  have qeq1 : 2944*(n/8)+(pentaGroupBase 2+40+trapdoorBase)+1472*(d/3/4)+(64+32*((d%3+2)%3)+368*(d/3%4)) =
      trapdoorBase+pentaGroupSlotOffset 2 (i/25/3) (2+(i/25%3+1+1)%3) := by
    rw [← dq, g4]; unfold pentaGroupSlotOffset; omega
  obtain ⟨wq0, rq0, iq0, pq0, kq0⟩ := qsib 0 (by decide) _ _ _ cq0 (by omega) hq pcq x30q fq.x21
    qeq0 ((inv2.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have x30_0 : wq0.getReg .x30 = _ := (kq0 _ (by decide)).trans x30q
  have x21_0 : wq0.getReg .x21 = _ := (kq0 _ (by decide)).trans fq.x21
  have pq0' : wq0.pc = BitVec.ofNat 64 (4096+4*(qtStart d+11)) := by
    rw [pq0, show qtStart d+3+8 = qtStart d+11 by omega]
  obtain ⟨wq1, rq1, iq1, pq1, kq1⟩ := qsib 1 (by decide) _ _ _ cq1 (by omega) wq0 pq0' x30_0 x21_0
    qeq1 iq0
  have x30_1 : wq1.getReg .x30 = _ := (kq1 _ (by decide)).trans x30_0
  have x21_1 : wq1.getReg .x21 = _ := (kq1 _ (by decide)).trans x21_0
  have pq1' : wq1.pc = BitVec.ofNat 64 (4096+4*(qtStart d+19)) := by
    rw [pq1, show qtStart d+11+8 = qtStart d+19 by omega]
  have kqa : ∀ r, r ≠ .x31 → wq1.getReg r = hq.getReg r := fun r h => by rw [kq1 r h, kq0 r h]
  have fq2 : Fixed positions o wq1 := fq.keep (fun r hr => kqa r (scratch_of_ne hr).2.2.2.2.2.1)
  have pvq : wq1.pc = BitVec.ofNat 64 (4096+4*(qtStart d+19)) := pq1'
  have xpq2 : wq1.getReg .x10 = BitVec.ofNat 64 (368*(n/8)) := by rw [kqa _ (by decide), xpq]
  have invq : Inv init wq1 (wordSource positions) (82*o+42+4*0) := iq1.cast_count (by ring)
  -- the binary levels
  have count (m : Nat) (hm : m < 10) : i/(75*2^m)/2 < pentaCount (3+m+1) := by
    have c := div_lt_count i hi (3+(m+1))
    rw [place_value_bin (m+1) (by omega)] at c
    rwa [Nat.div_div_eq_div_mul, show 75*2^m*2 = 75*2^(m+1) by ring]
  have sib (L m : Nat) (hLm : L = 3+m) (hm : m < 10) (S src start : Nat)
      (cd : CodeAt start (hybFour .x7 src (336+32*m))) (hs : src+24 < 2048) (w0 : MachineState)
      (pcv : w0.pc = BitVec.ofNat 64 (4096+4*start)) (vx : w0.getReg .x7 = BitVec.ofNat 64 S)
      (v21 : w0.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(82*o)))
      (srcEq : S+src = trapdoorBase+pentaGroupSlotOffset L (i/(75*2^m)/2) (4-i/(75*2^m)%2))
      (gIn : i/(75*2^m)/2 < pentaCount (L+1)) (hL22 : L < 22)
      (invv : Inv init w0 (wordSource positions) (82*o+42+4*m)) :
      ∃ w, Runs w0 w 8 8 ∧ Inv init w (wordSource positions) (82*o+42+4*(m+1)) ∧
        w.pc = BitVec.ofNat 64 (4096+4*(start+8)) ∧ (∀ r, r ≠ .x31 → w.getReg r = w0.getReg r) := by
    have room := base_bound L hL22
    have al := group_aligned L (by omega)
    have gb : 368*(i/(75*2^m)/2)+368 ≤ 368*pentaCount (L+1) := by
      have := Nat.mul_le_mul_left 368 gIn; omega
    have slot : 4-i/(75*2^m)%2 < 5 := by omega
    obtain ⟨run, inv', pc', keep⟩ := four_run init (wordSource positions) start .x7 (by decide) (by decide)
      src (336+32*m) S (proofBase+8*(82*o)) (82*o+42+4*m) cd hs (by omega) w0 pcv vx v21 (by omega)
      (by rw [srcEq]; unfold pentaGroupSlotOffset; omega) (by rw [srcEq, tb]; omega)
      (by rw [srcEq, pb]; unfold pentaGroupSlotOffset; omega) (by rw [pb]; unfold MEMORY_BYTES; omega)
      (fun w hw => by rw [hLm] at srcEq; rw [word_source_bin positions o m w (by omega) hw, ← srcEq]; try omega)
      invv
    exact ⟨_, run, inv'.cast_count (by ring), pc', keep⟩
  have de : d/3 = n%8 := by rw [hn]; omega
  have e0 : i/(75*2^0) = n := by show i/(75*1) = i/75; rfl
  have e1 : i/(75*2^1) = n/2 := by
    show _ = i/75/2; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  have e2 : i/(75*2^2) = n/4 := by
    show _ = i/75/4; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  have e3 : i/(75*2^(0+3)) = n/8 := by
    show _ = i/75/8; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  -- level 3 (binary 0)
  let p0 := ([.SLLI .x28 .x10 (BitVec.ofNat 6 2), .ADD .x7 .x28 (baseR 3)] : List Instr).foldl execInstrBr wq1
  have rp0 : Runs wq1 p0 2 2 := (runs_pure _ _ wq1 c0 pvq rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p0, kp0⟩ := qt_ptr wq1 2 1472 3 (n/8) _ (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) q_small (bnd 3 (by decide)) xpq2 (bL 3 (by decide) wq1 fq2)
  have kq0' : ∀ r, r ≠ .x7 → r ≠ .x28 → p0.getReg r = wq1.getReg r := kp0
  have pp0 : p0.pc = BitVec.ofNat 64 (4096+4*(qtStart d+21)) := by
    rw [pure_pc _ _ rfl, pvq, pc_offset]; congr 1
  have fp0 : Fixed positions o p0 := fq2.keep (fun r hr => kq0' r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  obtain ⟨w0, rw0, iw0, pw0, kw0⟩ := sib 3 0 rfl (by decide) _ _ _ c1 (by omega) p0 pp0 x7p0 fp0.x21
    (by rw [e0]; unfold pentaGroupSlotOffset; omega) (count 0 (by decide)) (by decide)
    ((invq.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw0 : Fixed positions o w0 := fp0.keep (fun r hr => kw0 r (scratch_of_ne hr).2.2.2.2.2.1)
  have pv0 : w0.pc = BitVec.ofNat 64 (4096+4*(qtStart d+29)) := by
    rw [pw0, show qtStart d+21+8 = qtStart d+29 by omega]
  have xw0 : w0.getReg .x10 = BitVec.ofNat 64 (368*(n/8)) := by rw [kw0 _ (by decide), kq0' _ (by decide) (by decide), xpq2]
  -- level 4 (binary 1)
  let p1 := ([.SLLI .x28 .x10 (BitVec.ofNat 6 1), .ADD .x7 .x28 (baseR 4)] : List Instr).foldl execInstrBr w0
  have rp1 : Runs w0 p1 2 2 := (runs_pure _ _ w0 c2 pv0 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p1, kp1⟩ := qt_ptr w0 1 736 4 (n/8) _ (Or.inr ⟨rfl, rfl⟩) (Or.inr rfl) q_small (bnd 4 (by decide)) xw0 (bL 4 (by decide) w0 fw0)
  have kq1' : ∀ r, r ≠ .x7 → r ≠ .x28 → p1.getReg r = w0.getReg r := kp1
  have pp1 : p1.pc = BitVec.ofNat 64 (4096+4*(qtStart d+31)) := by
    rw [pure_pc _ _ rfl, pv0, pc_offset]; congr 1
  have fp1 : Fixed positions o p1 := fw0.keep (fun r hr => kq1' r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  obtain ⟨w1, rw1, iw1, pw1, kw1⟩ := sib 4 1 rfl (by decide) _ _ _ c3 (by omega) p1 pp1 x7p1 fp1.x21
    (by rw [e1]; unfold pentaGroupSlotOffset; omega) (count 1 (by decide)) (by decide)
    ((iw0.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw1 : Fixed positions o w1 := fp1.keep (fun r hr => kw1 r (scratch_of_ne hr).2.2.2.2.2.1)
  have pv1 : w1.pc = BitVec.ofNat 64 (4096+4*(qtStart d+39)) := by
    rw [pw1, show qtStart d+31+8 = qtStart d+39 by omega]
  have xw1 : w1.getReg .x10 = BitVec.ofNat 64 (368*(n/8)) := by rw [kw1 _ (by decide), kq1' _ (by decide) (by decide), xw0]
  -- level 5 (binary 2)
  let p2 := ([.ADD .x7 .x10 (baseR 5)] : List Instr).foldl execInstrBr w1
  have rp2 : Runs w1 p2 1 1 := (runs_pure _ _ w1 c4 pv1 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p2, kp2⟩ := qt_ptr0 w1 (n/8) _ q_small (bnd 5 (by decide)) xw1 (bL 5 (by decide) w1 fw1)
  have pp2 : p2.pc = BitVec.ofNat 64 (4096+4*(qtStart d+40)) := by
    rw [pure_pc _ _ rfl, pv1, pc_offset]; congr 1
  have fp2 : Fixed positions o p2 := fw1.keep (fun r hr => kp2 r (scratch_of_ne hr).2.1)
  obtain ⟨w2, rw2, iw2, pw2, kw2⟩ := sib 5 2 rfl (by decide) _ _ _ c5 (by omega) p2 pp2 x7p2 fp2.x21
    (by rw [e2]; unfold pentaGroupSlotOffset; omega) (count 2 (by decide)) (by decide)
    ((iw1.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw2 : Fixed positions o w2 := fp2.keep (fun r hr => kw2 r (scratch_of_ne hr).2.2.2.2.2.1)
  have pv2 : w2.pc = BitVec.ofNat 64 (4096+4*(qtStart d+48)) := by
    rw [pw2, show qtStart d+40+8 = qtStart d+48 by omega]
  -- the return jump
  let u := execInstrBr w2 (.JAL .x0 (backJump (qtStart d+48) 590))
  have run5 : Runs w2 u 1 1 := runs_jump w2 _ _ c6 pv2 rfl rfl
  have ku : ∀ r, u.getReg r = w2.getReg r := by intro r; show (execInstrBr w2 _).getReg r = _; rw [jal_zero]; simp
  have mu : u.mem = w2.mem := by show (execInstrBr w2 _).mem = _; rw [jal_zero, set_pc_mem]
  refine ⟨u, (run0.trans (run1.trans (run2.trans (runq.trans (rq0.trans (rq1.trans (rp0.trans (rw0.trans (rp1.trans (rw1.trans (rp2.trans (rw2.trans run5)))))))))))).cast rfl rfl,
    ((iw2.of_mem mu).cast_count (by ring)), ?_, ?_, fw2.keep (fun r _ => ku r)⟩
  · show (execInstrBr w2 _).pc = _
    rw [jal_zero, set_pc_pc, pv2]
    exact qt_back d hd
  · rw [ku, kw2 _ (by decide), kp2 _ (by decide), kw1 _ (by decide), kq1' _ (by decide) (by decide), kw0 _ (by decide), kq0' _ (by decide) (by decide), kqa _ (by decide), kq _ (by decide) (by decide), k2, keep1 _ (by decide) (by decide), r6, e3,
      hq8]

structure RecState (init : MachineState) (positions : Positions) (o : Nat) (state : MachineState) : Prop where
  fixed : Fixed positions o state
  pc : state.pc = BitVec.ofNat 64 (4096+4*(if o = positions.card then 607 else 556))
  inv : Inv init state (wordSource positions) (82*o)

def latchPure : List Instr := [.ADDI .x21 .x21 656, .ADDI .x8 .x8 8]

theorem latch_regs (t : MachineState) :
    (latchPure.foldl execInstrBr t).getReg .x21 = t.getReg .x21 + signExtend12 (BitVec.ofNat 12 656) ∧
    (latchPure.foldl execInstrBr t).getReg .x8 = t.getReg .x8 + signExtend12 (BitVec.ofNat 12 8) ∧
    ∀ r, r ≠ .x21 → r ≠ .x8 → (latchPure.foldl execInstrBr t).getReg r = t.getReg r := by
  refine ⟨?_, ?_, ?_⟩
  · simp [latchPure, execInstrBr]
  · simp [latchPure, execInstrBr]
  · intro r a b; simp [latchPure, execInstrBr, Ne.symm a, Ne.symm b]

set_option maxHeartbeats 4000000 in
theorem record_step (s : Submission) (layout : OpeningLayout s) (td : BitVec (8*s.sizes.trapdoor))
    (positions : Positions) (o : Nat) (present : o < positions.card) (state : MachineState)
    (at_ : RecState (s.initialState .opening (td, positions)) positions o state) :
    ∃ next, Runs state next 228 252 ∧ RecState (s.initialState .opening (td, positions)) positions (o+1) next := by
  let init := s.initialState .opening (td, positions)
  have card := card_le positions
  have hL : LENGTH = 16777216 := rfl
  have notLast : o ≠ positions.card := by omega
  have pc0 : state.pc = BitVec.ofNat 64 (4096+4*556) := by simpa [notLast] using at_.pc
  have loaded : state.getMem (BitVec.ofNat 64 (indicesBase+8*o)) = BitVec.ofNat 64 (ordinalIndex positions o) := by
    have ib : indicesBase = 6375350304 := rfl
    rw [at_.inv.input _ (by rw [ib, tb_val]; omega) (by rw [ib, pb_val]; omega)
      (by rw [ib]; omega), QOpening.input_index s layout td positions o present,
      ordinal_index positions o present]
  obtain ⟨r1, i1, p1, x61, f1⟩ := salt_part init positions o present state pc0 at_.fixed at_.inv loaded
  let t1 := hybSalt.foldl execInstrBr state
  obtain ⟨tb, rb2, ib2, pb2, xb2, fb2⟩ := pair_level init positions o 0 (by decide) present card t1 (by simpa using p1)
    (by simpa using x61) f1 (by simpa using i1)
  obtain ⟨ttk, rtk, itk, ptk, xtk, ftk⟩ := qt_level init positions o present card tb (by simpa using pb2)
    (by simpa using xb2) fb2 (by simpa using ib2)
  obtain ⟨tcha, rcha, icha, pcha, xcha, fcha⟩ := cha_level init positions o present card ttk (by simpa using ptk)
    (by simpa using xtk) ftk (by simpa using itk)
  obtain ⟨t3, rchb, i3, p3, x63, f3⟩ := chb_level init positions o present card tcha (by simpa using pcha)
    (by simpa using xcha) fcha (by simpa using icha)
  have latchCode : CodeAt 604 latchPure := hyb_codes.2.2.2.2.2.1
  let t4 := latchPure.foldl execInstrBr t3
  have r4 : Runs t3 t4 2 2 := (runs_pure _ _ t3 latchCode (p3.trans (by decide)) rfl).cast rfl rfl
  have p4 : t4.pc = BitVec.ofNat 64 (4096+4*606) := by rw [pure_pc _ _ rfl, p3, pc_offset]; rfl
  obtain ⟨l21, l8, keep4⟩ := latch_regs t3
  have x21₄ : t4.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(82*(o+1))) := by
    rw [l21, f3.x21, sext_small 656 (by decide), add_nat]
    all_goals (apply congrArg (BitVec.ofNat 64); omega)
  have x8₄ : t4.getReg .x8 = BitVec.ofNat 64 (indicesBase+8*(o+1)) := by
    rw [l8, f3.x8, sext_small 8 (by decide), add_nat]
    all_goals (apply congrArg (BitVec.ofNat 64); omega)
  have mem4 : t4.mem = t3.mem := pure_mem _ _ rfl
  have branch := hyb_codes.2.2.2.2.2.2.1
  let next := execInstrBr t4 (.BNE .x8 .x18 7992)
  have r5 : Runs t4 next 1 1 := by
    intro fuel coins
    rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ _ (fetch_program _ 606 _ branch p4) rfl]
    rfl
  have shapeN : next = t4.setPC (if t4.getReg .x8 != t4.getReg .x18 then t4.pc + signExtend13 7992 else t4.pc + 4) :=
    bne_shape t4 _ _ _
  refine ⟨next, ((r1.trans ((Runs.zero _).trans (rb2.trans ((Runs.zero tb).trans (((rtk.trans (rcha.trans rchb)).trans r4)))))).trans r5).cast rfl rfl, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [shapeN]) <;> (try simp only [MachineState.getReg_setPC])
    · exact x8₄
    · rw [keep4 _ (by decide) (by decide)]; exact f3.x9
    · rw [keep4 _ (by decide) (by decide)]; exact f3.x15
    · rw [keep4 _ (by decide) (by decide)]; exact f3.x18
    · rw [keep4 _ (by decide) (by decide)]; exact f3.x19
    · exact x21₄
    · rw [keep4 _ (by decide) (by decide)]; exact f3.x22
    · rw [keep4 _ (by decide) (by decide)]; exact f3.x23
    · intro k hk
      rw [keep4 _ (by interval_cases k <;> decide) (by interval_cases k <;> decide)]
      exact f3.bases k hk
    · rw [keep4 _ (by decide) (by decide)]; exact f3.x1
  · rw [shapeN, set_pc_pc, x8₄, keep4 _ (by decide) (by decide), f3.x18, p4]
    have ib : indicesBase = 6375350304 := rfl
    by_cases last : o+1 = positions.card
    · rw [if_pos last, last]
      simp
    · rw [if_neg last]
      have ne : BitVec.ofNat 64 (indicesBase+8*(o+1)) ≠ BitVec.ofNat 64 (indicesBase+8*positions.card) := by
        intro h
        have := QOpening.nat_address_injective (by omega) (by omega) h
        omega
      simp only [bne_iff_ne, ne_eq, ne, not_false_eq_true, ite_true]
      decide
  · rw [shapeN]
    exact (i3.cast_count (by ring) : Inv init t3 (wordSource positions) (82*(o+1))).of_mem (by rw [set_pc_mem, mem4])

theorem records_run (s : Submission) (layout : OpeningLayout s) (td : BitVec (8*s.sizes.trapdoor))
    (positions : Positions) : ∀ n o (state : MachineState), o+n = positions.card →
    RecState (s.initialState .opening (td, positions)) positions o state →
    ∃ final, Runs state final (228*n) (252*n) ∧
      RecState (s.initialState .opening (td, positions)) positions positions.card final := by
  intro n
  induction n with
  | zero => intro o state h at_; simp at h; subst h; exact ⟨state, Runs.zero state, at_⟩
  | succ n ih =>
    intro o state h at_
    obtain ⟨next, r, a⟩ := record_step s layout td positions o (by omega) state at_
    obtain ⟨final, r', a'⟩ := ih (o+1) _ (by omega) a
    exact ⟨final, (r.trans r').cast (by ring) (by ring), a'⟩

/-! ### The level-13 table and the exit -/

/-- Initial address of table doubleword `x < 876`: doubleword `x % 4` of slot `x % 20 / 4` of
level-13 group `x / 20`. -/
def tableSource (x : Nat) : Nat := trapdoorBase+pentaGroupSlotOffset CAP_LEVEL (x/20) (x%20/4)+8*(x%4)

/-- Source of output doubleword `u`: the records, then the table. -/
def proofSource (positions : Positions) (u : Nat) : Nat :=
  if u < 82*positions.card then wordSource positions u else tableSource (u-82*positions.card)

theorem Inv.source_congr {init state : MachineState} {f g : Nat → Nat} {count : Nat}
    (inv : Inv init state f count) (same : ∀ u < count, f u = g u) : Inv init state g count :=
  ⟨inv.input, fun u h => (inv.output u h).trans (by rw [same u h])⟩

theorem hyb_slots_succ (n : Nat) : hybSlots (n+1) = hybSlots n ++ hybFour .x30 (32*n) (32*n) := by
  simp [hybSlots, List.range_succ, List.flatMap_append]

theorem hyb_four_length (x : Reg) (src off : Nat) : (hybFour x src off).length = 8 := by
  rw [hyb_four_eq]; rfl

theorem hyb_slots_length : ∀ n, (hybSlots n).length = 8*n
  | 0 => rfl
  | n+1 => by rw [hyb_slots_succ, List.length_append, hyb_slots_length n, hyb_four_length]; ring

theorem hyb_group_eq : hybGroup = hybSlots 5 ++ [.ADDI .x30 .x30 368, .ADDI .x21 .x21 160] := rfl

theorem hyb_table_eq : hybTable = [.LUI .x30 (hybPage 13), .ADD .x30 .x30 .x9] ++ (List.replicate 43 hybGroup).flatten ++ hybHalf := rfl

theorem hyb_half_eq : hybHalf = hybSlots 4 ++ [.ADDI .x30 .x30 368, .ADDI .x21 .x21 128] := rfl

theorem table_bound : pentaGroupBase 13+40+368*44 ≤ 1728786760 := by decide

/-- Address of slot 0 of level-13 group 0. -/
def hybTableStart : Nat := pentaGroupBase 13+40+trapdoorBase

theorem hyb_table_start_value : hybTableStart = 5941338144 := rfl

theorem table_source_eq (x : Nat) : tableSource x = hybTableStart+368*(x/20)+8*(x%20) := by
  unfold tableSource hybTableStart pentaGroupSlotOffset CAP_LEVEL
  omega


end TwoPermutationPrototype.QuadOpening
