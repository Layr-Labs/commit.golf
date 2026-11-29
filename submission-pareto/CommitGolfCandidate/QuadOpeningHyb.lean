import CommitGolfCandidate.QuadOpeningLevel
import CommitGolfCandidate.Counting
import CommitGolfCandidate.Machine
import CommitGolfCandidate.PentaCapSpec

/-! The hybrid record writer (words 527-854) and the level-11 table copy (words 855-3070).
Word 11 jumps to word 527; the two setup words turn `x18` into the end pointer of the index list.
Each record copies the salt, the four other slots of the 5-ary levels 0-2 (rotation order) and the
binary siblings of levels 3-13 with doubleword loads and stores (94 doublewords); the table copy
appends the 66 level-14 nodes. Nothing calls the oracle. -/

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
    program[11]? = some hybJump ∧ CodeAt 527 hybSetup ∧ CodeAt 552 hybSalt ∧
    CodeAt 559 tripleHeadD ∧ (∀ m < 0, CodeAt (582+14*m) (hybBinD (m+4))) ∧
    CodeAt 596 [.ADDI .x21 .x21 720, .ADDI .x8 .x8 8] ∧ program[598]? = some (.BNE .x8 .x18 8008) ∧
    CodeAt 855 [.LUI .x30 (hybPage 11), .ADD .x30 .x30 .x9] ∧
    True ∧ True ∧
    True := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem hyb_done_code : program[599]? = some hybDone ∧ CodeAt 574 hybQuadD ∧ CodeAt 529 hybBaseSetup ∧
    (∀ k < 3, 3 ≤ k → CodeAt (574+8*(k-3)) (hybPentaD k)) := by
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

set_option maxRecDepth 100000 in
/-- `program` is 6144 words followed by `pairsList`. -/
theorem program_pairs : ∃ pre : List Instr, pre.length = 6144 ∧ program = pre ++ pairsList := by
  refine ⟨(setupCode ++ [hybJump] ++ recCode.tail ++
    [footerJump] ++ List.replicate 41 (.ADDI .x0 .x0 0) ++ exitCode ++ List.replicate 7 (.ADDI .x0 .x0 0) ++
    (List.range 5).flatMap variantCode ++ prefixCode ++ hybCode ++
    (List.replicate 1 (.ADDI .x0 .x0 0) ++
      (List.range 7).flatMap (fun k => (List.range 5).flatMap (levelVariantCode k))) ++
    List.replicate 832 (.ADDI .x0 .x0 0)), by decide +kernel, ?_⟩
  simp only [program, List.append_assoc]


set_option maxRecDepth 100000 in
theorem hyb_groups_0 : ∀ i < 3, 3*0+i < 4 → CodeAt (857+42*(3*0+i)) hybGroup := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem hyb_groups_1 : ∀ i < 3, 3*1+i < 4 → CodeAt (857+42*(3*1+i)) hybGroup := by
  decide +kernel

theorem hyb_groups : ∀ g < 4, CodeAt (857+42*g) hybGroup := by
  intro g hg
  obtain ⟨c, i, hc, hi, rfl⟩ : ∃ c i, c < 2 ∧ i < 3 ∧ g = 3*c+i := ⟨g/3, g%3, by omega, by omega, by omega⟩
  interval_cases c
  · exact hyb_groups_0 i hi hg
  · exact hyb_groups_1 i hi hg

theorem hyb_codes :
    program[11]? = some hybJump ∧ CodeAt 527 hybSetup ∧ CodeAt 552 hybSalt ∧
    CodeAt 559 tripleHeadD ∧ (∀ m < 0, CodeAt (582+14*m) (hybBinD (m+4))) ∧
    CodeAt 596 [.ADDI .x21 .x21 720, .ADDI .x8 .x8 8] ∧ program[598]? = some (.BNE .x8 .x18 8008) ∧
    CodeAt 855 [.LUI .x30 (hybPage 11), .ADD .x30 .x30 .x9] ∧ (∀ g < 4, CodeAt (857+42*g) hybGroup) ∧
    True ∧ True ∧
    True :=
  let ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hyb_codes_rest
  ⟨c0, c1, c2, c3, c4, c5, c6, c7, hyb_groups, c8, c9, c10⟩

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
theorem penta_dispatch (k : Nat) (hk : k < 3) (t : MachineState) (d : Nat) (hd : d < 5)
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
def Scratch (r : Reg) : Prop := r = .x6 ∨ r = .x7 ∨ r = .x25 ∨ r = .x28 ∨ r = .x30 ∨ r = .x31

/-! ### A 5-ary level -/

def pentaHead (k : Nat) : List Instr := (hybPenta k).take 6

theorem penta_head_eq (k : Nat) : pentaHead k =
    [.LUI .x28 (hybPage k), .ADD .x28 .x28 .x9, .REMU .x25 .x6 .x19, .DIVU .x6 .x6 .x19,
     .MUL .x30 .x6 .x23, .ADD .x30 .x30 .x28] := rfl

theorem penta_head_regs (k : Nat) (hk : k < 3) (t : MachineState) (n : Nat) (hn : n < 2^40)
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

theorem bin_head_regs (k : Nat) (hk : k < 15) (t : MachineState) (n : Nat) (hn : n < 2^40)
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
    have : pentaGroupBase k ≤ 1580609496 := by interval_cases k <;> decide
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
  x21 : t.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(90*o))
  x22 : t.getReg .x22 = BitVec.ofNat 64 nonceBase
  x23 : t.getReg .x23 = BitVec.ofNat 64 368
  bases : ∀ k < 11, t.getReg (baseR k) = BitVec.ofNat 64 (pentaGroupBase k+40+trapdoorBase)
  x1 : t.getReg .x1 = BitVec.ofNat 64 25

theorem base_not_scratch (k : Nat) (hk : k < 11) : ¬ Scratch (baseR k) := by
  interval_cases k <;> (unfold Scratch; decide)

theorem Fixed.keep {positions : Positions} {o : Nat} {t u : MachineState} (f : Fixed positions o t)
    (same : ∀ r, ¬ Scratch r → u.getReg r = t.getReg r) : Fixed positions o u := by
  obtain ⟨a, b, c, d, e, g, h, i⟩ := not_scratch_regs
  exact ⟨(same _ a).trans f.x8, (same _ b).trans f.x9, (same _ c).trans f.x15, (same _ d).trans f.x18,
    (same _ e).trans f.x19, (same _ g).trans f.x21, (same _ h).trans f.x22, (same _ i).trans f.x23,
    fun k hk => (same _ (base_not_scratch k hk)).trans (f.bases k hk),
    (same .x1 (by unfold Scratch; decide)).trans f.x1⟩

theorem scratch_of_ne {r : Reg} (h : ¬ Scratch r) : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x25 ∧ r ≠ .x28 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
  unfold Scratch at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> exact h (by simp [e])

/-! ### Heads reading a hoisted level base -/

def headB (k : Nat) : List Instr :=
  [.REMU .x25 .x6 .x19, .DIVU .x6 .x6 .x19, .MUL .x30 .x6 .x23, .ADD .x30 .x30 (baseR k)]

theorem base_ne (k : Nat) (hk : k < 11) : baseR k ≠ .x6 ∧ baseR k ≠ .x7 ∧ baseR k ≠ .x25 ∧ baseR k ≠ .x29 ∧
    baseR k ≠ .x30 ∧ baseR k ≠ .x28 ∧ baseR k ≠ .x31 := by
  interval_cases k <;> decide

theorem head_b_regs (k : Nat) (hk : k < 11) (t : MachineState) (n B : Nat) (hn : n < 2^40) (hB : B < 2^63)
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

theorem base_not_scratch2 (k : Nat) (hk : k < 11) : ¬ Scratch2 (baseR k) := by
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

/-! ### The dispatching level triple (0, 1, 2) -/

theorem divu_125 (n : Nat) (small : n < 2^40) :
    rv64_divu (BitVec.ofNat 64 n) (BitVec.ofNat 64 125) = BitVec.ofNat 64 (n/125) := by
  unfold rv64_divu
  rw [if_neg (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, word_lt n (by omega), word_lt 125 (by decide), word_lt _ (by omega)]

theorem remu_125 (n : Nat) (small : n < 2^40) :
    rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 125) = BitVec.ofNat 64 (n%125) := by
  unfold rv64_remu
  rw [if_neg (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, word_lt n (by omega), word_lt 125 (by decide), word_lt _ (by omega)]

def tripleHeadB : List Instr :=
  [.ADDI .x28 .x0 125, .REMU .x25 .x6 .x28, .DIVU .x6 .x6 .x28, .MUL .x7 .x6 .x23, .ADD .x10 .x7 (baseR 2),
   .SLLI .x28 .x7 2, .ADD .x7 .x28 .x7, .ADD .x11 .x7 (baseR 1),
   .SLLI .x28 .x7 2, .ADD .x7 .x28 .x7, .ADD .x30 .x7 (baseR 0)]

theorem triple_d_split : tripleHeadD = tripleHeadB ++
    ([.SLLI .x7 .x25 9, .LUI .x28 15, .ADD .x7 .x7 .x28] ++ [.JALR .x0 .x7 0]) := rfl

theorem triple_head_length : tripleHeadB.length = 11 := rfl

theorem triple_head_regs (t : MachineState) (n B0 B1 B2 : Nat) (hn : n < 2^40)
    (hB0 : B0 < 2^41) (hB1 : B1 < 2^41) (hB2 : B2 < 2^41)
    (x6 : t.getReg .x6 = BitVec.ofNat 64 n) (x23 : t.getReg .x23 = BitVec.ofNat 64 368)
    (xb0 : t.getReg (baseR 0) = BitVec.ofNat 64 B0) (xb1 : t.getReg (baseR 1) = BitVec.ofNat 64 B1)
    (xb2 : t.getReg (baseR 2) = BitVec.ofNat 64 B2) :
    let u := tripleHeadB.foldl execInstrBr t
    u.getReg .x25 = BitVec.ofNat 64 (n%125) ∧ u.getReg .x6 = BitVec.ofNat 64 (n/125) ∧
      u.getReg .x10 = BitVec.ofNat 64 (368*(n/125)+B2) ∧ u.getReg .x11 = BitVec.ofNat 64 (1840*(n/125)+B1) ∧
      u.getReg .x30 = BitVec.ofNat 64 (9200*(n/125)+B0) ∧
      (∀ r, ¬ Scratch2 r → u.getReg r = t.getReg r) := by
  intro u
  have e : u = tripleHeadB.foldl execInstrBr t := rfl
  have q_small : n/125 < 2^40 := by omega
  have m_eq : BitVec.ofNat 64 (n/125) * BitVec.ofNat 64 368 = BitVec.ofNat 64 (368*(n/125)) := mul_width _ q_small
  have c125 : signExtend12 (125 : BitVec 12) + (0#64) = BitVec.ofNat 64 125 := by decide
  simp only [tripleHeadB, List.foldl_cons, List.foldl_nil] at e
  simp only [baseR] at xb0 xb1 xb2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; simp [execInstrBr, x6, signExtend12, remu_125 n hn]
  · rw [e]; simp [execInstrBr, x6, signExtend12, divu_125 n hn]
  · rw [e]; simp [execInstrBr, x6, x23, signExtend12, divu_125 n hn, m_eq, baseR, xb2]
    rw [add_nat]
  · rw [e]; simp [execInstrBr, x6, x23, signExtend12, divu_125 n hn, m_eq, baseR, xb1]
    rw [shl_two _ (by omega), add_nat, add_nat]
    congr 1; omega
  · have m7 : ((tripleHeadB.take 8).foldl execInstrBr t).getReg .x7 = BitVec.ofNat 64 (1840*(n/125)) := by
      simp [tripleHeadB, execInstrBr, x6, x23, signExtend12, divu_125 n hn, m_eq]
      rw [shl_two _ (by omega), add_nat]
      congr 1; omega
    have m0 : ((tripleHeadB.take 8).foldl execInstrBr t).getReg (baseR 0) = BitVec.ofNat 64 B0 := by
      simp [tripleHeadB, execInstrBr, baseR, xb0]
    have sp : u = ([.SLLI .x28 .x7 2, .ADD .x7 .x28 .x7, .ADD .x30 .x7 (baseR 0)] : List Instr).foldl execInstrBr
        ((tripleHeadB.take 8).foldl execInstrBr t) := rfl
    simp only [baseR] at m0
    rw [sp]; simp [execInstrBr, m7, m0, baseR]
    rw [shl_two _ (by omega), add_nat, add_nat]
    congr 1; omega
  · intro r hr
    unfold Scratch2 Scratch at hr
    rw [e]
    simp only [execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC]
    have a : r ≠ .x6 := fun h => hr (Or.inl (Or.inl h))
    have a7 : r ≠ .x7 := fun h => hr (Or.inl (Or.inr (Or.inl h)))
    have b : r ≠ .x25 := fun h => hr (Or.inl (Or.inr (Or.inr (Or.inl h))))
    have c : r ≠ .x28 := fun h => hr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have d : r ≠ .x30 := fun h => hr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have g : r ≠ .x10 := fun h => hr (Or.inr (Or.inl h))
    have g2 : r ≠ .x11 := fun h => hr (Or.inr (Or.inr h))
    simp [Ne.symm a, Ne.symm a7, Ne.symm b, Ne.symm c, Ne.symm d, Ne.symm g, Ne.symm g2]

theorem triple_variant_length (v : Nat) : (tripleVariantCode v).length = 128 := by
  simp [tripleVariantCode, gen_pairs_length]


/-! ### Binary levels 7-10 through one dispatch -/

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

theorem cha_d_split : chaHead = chaHeadB ++ ([.SLLI .x7 .x25 8, .LUI .x28 (BitVec.ofNat 20 9), .ADD .x7 .x7 .x28] ++ [.JALR .x0 .x7 0]) := rfl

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
  (chaVariantCode d)[0]? = some (.SLLI .x28 .x10 3) ∧ (chaVariantCode d)[1]? = some (.ADD .x7 .x28 (baseR 7)) ∧
  (chaVariantCode d)[2]? = some (.ADDI .x7 .x7 (BitVec.ofNat 12 (1472*(d/2/4)))) ∧
  (∀ i < 8, (chaVariantCode d)[3+i]? = (hybFour .x7 (368*(d/2%4)+128-32*(d%2)) (592))[i]?) ∧
  (chaVariantCode d)[11]? = some (.SLLI .x28 .x10 2) ∧ (chaVariantCode d)[12]? = some (.ADD .x7 .x28 (baseR 8)) ∧
  (∀ i < 8, (chaVariantCode d)[13+i]? = (hybFour .x7 (368*(d/4)+128-32*(d/2%2)) (624))[i]?) ∧
  (chaVariantCode d)[21]? = some (.SLLI .x28 .x10 1) ∧ (chaVariantCode d)[22]? = some (.ADD .x7 .x28 (baseR 9)) ∧
  (∀ i < 8, (chaVariantCode d)[23+i]? = (hybFour .x7 (368*(d/8)+128-32*(d/4%2)) (656))[i]?) ∧
  (chaVariantCode d)[31]? = some (.ADD .x7 .x10 (baseR 10)) ∧
  (∀ i < 8, (chaVariantCode d)[32+i]? = (hybFour .x7 (368*(d/16)+128-32*(d/8%2)) (688))[i]?) ∧
  (chaVariantCode d)[40]? = some (.JAL .x0 (backJump (chaStart d+40) 596))

instance (d : Nat) : Decidable (ChaLocal d) := by unfold ChaLocal; infer_instance

set_option maxRecDepth 100000 in
theorem cha_local : ∀ d < 16, ChaLocal d := by decide +kernel


theorem cha_dispatch (t : MachineState) (d : Nat) (hd : d < 16)
    (x25 : t.getReg .x25 = BitVec.ofNat 64 d) :
    let u := ([.SLLI .x7 .x25 8, .LUI .x28 (BitVec.ofNat 20 9), .ADD .x7 .x7 .x28] : List Instr).foldl execInstrBr t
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
    BitVec.ofNat 64 (4096+4*(chaStart d+40)) + signExtend21 (backJump (chaStart d+40) 596) =
      BitVec.ofNat 64 (4096+4*596) := by
  interval_cases d <;> decide


/-! ### The 4-ary level folded into the dispatch of the 3 binary levels after it -/

theorem qt_and (n : Nat) (small : n < 2^64) :
    BitVec.ofNat 64 n &&& signExtend12 31#12 = BitVec.ofNat 64 (n%32) := by
  rw [show signExtend12 31#12 = BitVec.ofNat 64 31 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, word_lt n small, word_lt 31 (by decide), word_lt _ (by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod n 5

theorem qt_shr (n : Nat) (small : n < 2^64) : BitVec.ofNat 64 n >>> 5 = BitVec.ofNat 64 (n/32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, word_lt n small, word_lt _ (by omega), Nat.shiftRight_eq_div_pow]

def qtHeadB : List Instr := [.ANDI .x25 .x6 31, .SRLI .x6 .x6 5, .MUL .x10 .x6 .x23]

theorem qt_d_split : hybQuadD = qtHeadB ++ ([.SLLI .x7 .x25 8, .LUI .x28 7, .ADD .x7 .x7 .x28] ++ [.JALR .x0 .x7 0, .ADDI .x0 .x0 0]) := rfl

theorem qt_head_regs (t : MachineState) (n : Nat) (hn : n < 2^40)
    (x6 : t.getReg .x6 = BitVec.ofNat 64 n) (x23 : t.getReg .x23 = BitVec.ofNat 64 368) :
    let u := qtHeadB.foldl execInstrBr t
    u.getReg .x25 = BitVec.ofNat 64 (n%32) ∧ u.getReg .x6 = BitVec.ofNat 64 (n/32) ∧
      u.getReg .x10 = BitVec.ofNat 64 (368*(n/32)) ∧ (∀ r, ¬ Scratch2 r → u.getReg r = t.getReg r) := by
  intro u
  have e : u = qtHeadB.foldl execInstrBr t := rfl
  simp only [qtHeadB, List.foldl_cons, List.foldl_nil] at e
  have q_small : n/32 < 2^40 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]; simp [execInstrBr, x6]; exact qt_and n (by omega)
  · rw [e]; simp [execInstrBr, x6]; exact qt_shr n (by omega)
  · rw [e]; simp [execInstrBr, x6, x23]; rw [qt_shr n (by omega)]; exact mul_width _ q_small
  · intro r hr
    unfold Scratch2 Scratch at hr
    rw [e]
    simp only [execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC]
    have a : r ≠ .x6 := fun h => hr (Or.inl (Or.inl h))
    have b : r ≠ .x25 := fun h => hr (Or.inl (Or.inr (Or.inr (Or.inl h))))
    have g : r ≠ .x10 := fun h => hr (Or.inr (Or.inl h))
    simp [Ne.symm a, Ne.symm b, Ne.symm g]

theorem qt_variant_length (d : Nat) : (qtVariantCode d).length = 64 := by
  simp [qtVariantCode, hyb_four_len, chaHead]

theorem qt_region_length : ((List.range 32).flatMap qtVariantCode).length = 2048 := by
  rw [flatMap_length_uniform _ 64 qt_variant_length]

def QtLocal (d : Nat) : Prop :=
  (qtVariantCode d)[0]? = some (.SLLI .x28 .x10 3) ∧ (qtVariantCode d)[1]? = some (.ADD .x30 .x28 (baseR 3)) ∧
  (qtVariantCode d)[2]? = some (.ADDI .x30 .x30 (BitVec.ofNat 12 (1472*(d/4/4)))) ∧
  (∀ i < 8, (qtVariantCode d)[3+i]? = (hybFour .x30 (32+32*((d%4+1)%4)+368*(d/4%4)) (400))[i]?) ∧
  (∀ i < 8, (qtVariantCode d)[11+i]? = (hybFour .x30 (32+32*((d%4+2)%4)+368*(d/4%4)) (432))[i]?) ∧
  (∀ i < 8, (qtVariantCode d)[19+i]? = (hybFour .x30 (32+32*((d%4+3)%4)+368*(d/4%4)) (464))[i]?) ∧
  (qtVariantCode d)[27]? = some (.SLLI .x28 .x10 2) ∧ (qtVariantCode d)[28]? = some (.ADD .x7 .x28 (baseR 4)) ∧
  (∀ i < 8, (qtVariantCode d)[29+i]? = (hybFour .x7 (368*(d/4/2)+128-32*(d/4%2)) (496))[i]?) ∧
  (qtVariantCode d)[37]? = some (.SLLI .x28 .x10 1) ∧ (qtVariantCode d)[38]? = some (.ADD .x7 .x28 (baseR 5)) ∧
  (∀ i < 8, (qtVariantCode d)[39+i]? = (hybFour .x7 (368*(d/4/4)+128-32*(d/4/2%2)) (528))[i]?) ∧
  (qtVariantCode d)[47]? = some (.ADD .x7 .x10 (baseR 6)) ∧
  (∀ i < 8, (qtVariantCode d)[48+i]? = (hybFour .x7 (368*(d/4/8)+128-32*(d/4/4%2)) (560))[i]?) ∧
  (∀ i < 7, (qtVariantCode d)[56+i]? = (chaHead)[i]?)

instance (d : Nat) : Decidable (QtLocal d) := by unfold QtLocal; infer_instance

set_option maxRecDepth 100000 in
theorem qt_local : ∀ d < 32, QtLocal d := by decide +kernel

theorem qt_dispatch (t : MachineState) (d : Nat) (hd : d < 32)
    (x25 : t.getReg .x25 = BitVec.ofNat 64 d) :
    let u := ([.SLLI .x7 .x25 8, .LUI .x28 7, .ADD .x7 .x7 .x28] : List Instr).foldl execInstrBr t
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

theorem b4_region_length : b4Region.length = 8192 := by
  simp only [b4Region, List.length_append, List.length_replicate, flatMap_length_uniform _ 1024 b4_group_length,
    qt_region_length, cha_region_length] <;> rfl

theorem b4s_get (g d i : Nat) (hg : g < 0) (hd : d < 16) (hi : i < 64) :
    program[b4Start g d + i]? = (bin4VariantCode g d)[i]? := by
  obtain ⟨pre, hl, hprog⟩ := program_pairs
  rw [hprog, List.getElem?_append_right (by unfold b4Start; omega), hl, pairsList,
    List.getElem?_append_left (by rw [b4_region_length]; unfold b4Start; omega), b4Region,
    List.getElem?_append_left (by rw [flatMap_length_uniform _ 1024 b4_group_length]; unfold b4Start; omega),
    show b4Start g d + i - 6144 = 1024*g + (64*d+i) by unfold b4Start; omega,
    flatMap_get_uniform _ 1024 b4_group_length 0 g _ hg (by omega),
    flatMap_get_uniform _ 64 (b4_variant_length g) 16 d i hd hi]

theorem bin4_pre_val (d : Nat) (hd : d < 16) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (b4PH d) <<< 12) + signExtend12 (b4PL d) =
      BitVec.ofNat 64 (368*(d/2)) := by
  interval_cases d <;> decide

/-- The prefix, copy blocks and return jump of variant `d` of group `g`, as offsets into `bin4VariantCode g d`. -/
def Bin4Local (g d : Nat) : Prop :=
  (∀ i < 5, (bin4VariantCode g d)[i]? = ([.SLLI .x28 .x10 3, .ADD .x7 .x28 (baseR (11+4*g)), .LUI .x28 (b4PH d),
      .ADDI .x28 .x28 (b4PL d), .ADD .x7 .x7 .x28] : List Instr)[i]?) ∧
  (∀ i < 8, (bin4VariantCode g d)[5+i]? = (hybFour .x7 (128-32*(d%2)) (496+32*(7+4*g)))[i]?) ∧
  (bin4VariantCode g d)[13]? = some (.SLLI .x28 .x10 2) ∧
  (bin4VariantCode g d)[14]? = some (.ADD .x7 .x28 (baseR (11+4*g+1))) ∧
  (∀ i < 8, (bin4VariantCode g d)[15+i]? = (hybFour .x7 (368*(d/4)+128-32*(d/2%2)) (496+32*(7+4*g+1)))[i]?) ∧
  (bin4VariantCode g d)[23]? = some (.SLLI .x28 .x10 1) ∧
  (bin4VariantCode g d)[24]? = some (.ADD .x7 .x28 (baseR (11+4*g+2))) ∧
  (∀ i < 8, (bin4VariantCode g d)[25+i]? = (hybFour .x7 (368*(d/8)+128-32*(d/4%2)) (496+32*(7+4*g+2)))[i]?) ∧
  (bin4VariantCode g d)[33]? = some (.ADD .x7 .x10 (baseR (11+4*g+3))) ∧
  (∀ i < 8, (bin4VariantCode g d)[34+i]? = (hybFour .x7 (128-32*(d/8%2)) (496+32*(7+4*g+3)))[i]?) ∧
  (bin4VariantCode g d)[42]? = some (.JAL .x0 (backJump (b4Start g d+42) (b4Next g)))

instance (g d : Nat) : Decidable (Bin4Local g d) := by unfold Bin4Local; infer_instance


theorem qts_get (d i : Nat) (hd : d < 32) (hi : i < 64) :
    program[qtStart d + i]? = (qtVariantCode d)[i]? := by
  obtain ⟨pre, hl, hprog⟩ := program_pairs
  rw [hprog, List.getElem?_append_right (by unfold qtStart; omega), hl, pairsList,
    List.getElem?_append_left (by rw [b4_region_length]; unfold qtStart; omega), b4Region,
    List.getElem?_append_right (by rw [flatMap_length_uniform _ 1024 b4_group_length]; unfold qtStart; omega),
    flatMap_length_uniform _ 1024 b4_group_length,
    List.getElem?_append_left (by rw [qt_region_length]; unfold qtStart; omega),
    show qtStart d + i - 6144 - 1024*0 = 64*d+i by unfold qtStart; omega,
    flatMap_get_uniform _ 64 qt_variant_length 32 d i hd hi]

theorem qt_codes (d : Nat) (hd : d < 32) :
    CodeAt (qtStart d) [.SLLI .x28 .x10 (BitVec.ofNat 6 3), .ADD .x30 .x28 (baseR 3), .ADDI .x30 .x30 (BitVec.ofNat 12 (1472*(d/4/4)))] ∧
    CodeAt (qtStart d+3) (hybFour .x30 (32+32*((d%4+1)%4)+368*(d/4%4)) (400)) ∧
    CodeAt (qtStart d+11) (hybFour .x30 (32+32*((d%4+2)%4)+368*(d/4%4)) (432)) ∧
    CodeAt (qtStart d+19) (hybFour .x30 (32+32*((d%4+3)%4)+368*(d/4%4)) (464)) ∧
    CodeAt (qtStart d+27) [.SLLI .x28 .x10 (BitVec.ofNat 6 2), .ADD .x7 .x28 (baseR 4)] ∧
    CodeAt (qtStart d+29) (hybFour .x7 (368*(d/4/2)+128-32*(d/4%2)) (496)) ∧
    CodeAt (qtStart d+37) [.SLLI .x28 .x10 (BitVec.ofNat 6 1), .ADD .x7 .x28 (baseR 5)] ∧
    CodeAt (qtStart d+39) (hybFour .x7 (368*(d/4/4)+128-32*(d/4/2%2)) (528)) ∧
    CodeAt (qtStart d+47) [.ADD .x7 .x10 (baseR 6)] ∧
    CodeAt (qtStart d+48) (hybFour .x7 (368*(d/4/8)+128-32*(d/4/4%2)) (560)) ∧
    CodeAt (qtStart d+56) chaHead := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩ := qt_local d hd
  have get := fun i (hi : i < 64) => qts_get d i hd hi
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · simp only [List.length_cons, List.length_nil] at hi
    rw [get _ (by omega)]
    interval_cases i
    · exact l0
    · exact l1
    · exact l2
  · rw [hyb_four_len] at hi; rw [show qtStart d+3+i = qtStart d+(3+i) by omega, get _ (by omega)]; exact l3 i hi
  · rw [hyb_four_len] at hi; rw [show qtStart d+11+i = qtStart d+(11+i) by omega, get _ (by omega)]; exact l4 i hi
  · rw [hyb_four_len] at hi; rw [show qtStart d+19+i = qtStart d+(19+i) by omega, get _ (by omega)]; exact l5 i hi
  · simp only [List.length_cons, List.length_nil] at hi
    rw [show qtStart d+27+i = qtStart d+(27+i) by omega, get _ (by omega)]
    interval_cases i
    · exact l6
    · exact l7
  · rw [hyb_four_len] at hi; rw [show qtStart d+29+i = qtStart d+(29+i) by omega, get _ (by omega)]; exact l8 i hi
  · simp only [List.length_cons, List.length_nil] at hi
    rw [show qtStart d+37+i = qtStart d+(37+i) by omega, get _ (by omega)]
    interval_cases i
    · exact l9
    · exact l10
  · rw [hyb_four_len] at hi; rw [show qtStart d+39+i = qtStart d+(39+i) by omega, get _ (by omega)]; exact l11 i hi
  · simp only [List.length_cons, List.length_nil] at hi
    rw [show qtStart d+47+i = qtStart d+(47+i) by omega, get _ (by omega)]
    interval_cases i
    exact l12
  · rw [hyb_four_len] at hi; rw [show qtStart d+48+i = qtStart d+(48+i) by omega, get _ (by omega)]; exact l13 i hi
  · rw [show (chaHead).length = 7 from rfl] at hi; rw [show qtStart d+56+i = qtStart d+(56+i) by omega, get _ (by omega)]; exact l14 i hi


theorem chas_get (d i : Nat) (hd : d < 16) (hi : i < 64) :
    program[chaStart d + i]? = (chaVariantCode d)[i]? := by
  obtain ⟨pre, hl, hprog⟩ := program_pairs
  rw [hprog, List.getElem?_append_right (by unfold chaStart; omega), hl, pairsList,
    List.getElem?_append_left (by rw [b4_region_length]; unfold chaStart; omega), b4Region,
    List.getElem?_append_right (by rw [flatMap_length_uniform _ 1024 b4_group_length]; unfold chaStart; omega),
    flatMap_length_uniform _ 1024 b4_group_length,
    List.getElem?_append_right (by rw [qt_region_length]; unfold chaStart; omega), qt_region_length,
    List.getElem?_append_left (by rw [cha_region_length]; unfold chaStart; omega),
    show chaStart d + i - 6144 - 1024*0 - 2048 = 64*d+i by unfold chaStart; omega,
    flatMap_get_uniform _ 64 cha_variant_length 16 d i hd hi]

theorem cha_codes (d : Nat) (hd : d < 16) :
    CodeAt (chaStart d) [.SLLI .x28 .x10 (BitVec.ofNat 6 3), .ADD .x7 .x28 (baseR 7), .ADDI .x7 .x7 (BitVec.ofNat 12 (1472*(d/2/4)))] ∧
    CodeAt (chaStart d+3) (hybFour .x7 (368*(d/2%4)+128-32*(d%2)) (592)) ∧
    CodeAt (chaStart d+11) [.SLLI .x28 .x10 (BitVec.ofNat 6 2), .ADD .x7 .x28 (baseR 8)] ∧
    CodeAt (chaStart d+13) (hybFour .x7 (368*(d/4)+128-32*(d/2%2)) (624)) ∧
    CodeAt (chaStart d+21) [.SLLI .x28 .x10 (BitVec.ofNat 6 1), .ADD .x7 .x28 (baseR 9)] ∧
    CodeAt (chaStart d+23) (hybFour .x7 (368*(d/8)+128-32*(d/4%2)) (656)) ∧
    CodeAt (chaStart d+31) [.ADD .x7 .x10 (baseR 10)] ∧
    CodeAt (chaStart d+32) (hybFour .x7 (368*(d/16)+128-32*(d/8%2)) (688)) ∧
    program[chaStart d+40]? = some (.JAL .x0 (backJump (chaStart d+40) 596)) := by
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

theorem triples_get (v i : Nat) (hv : v < 125) (hi : i < 128) :
    program[tripleStart v + i]? = (tripleVariantCode v)[i]? := by
  obtain ⟨pre, hl, hprog⟩ := program_pairs
  rw [hprog, List.getElem?_append_right (by unfold tripleStart; omega), hl, pairsList,
    List.getElem?_append_right (by rw [b4_region_length]; unfold tripleStart; omega), b4_region_length,
    show tripleStart v + i - 6144 - 8192 = 128*v+i by unfold tripleStart; omega,
    flatMap_get_uniform _ 128 triple_variant_length 125 v i hv hi]

/-- The prefix, copy blocks and return jump of triple variant `v`, as offsets into `tripleVariantCode v`. -/
def TripleLocal (v : Nat) : Prop :=
  (tripleVariantCode v)[0]? = some (.LUI .x28 (triHi v)) ∧
  (tripleVariantCode v)[1]? = some (.ADDI .x28 .x28 (triLo v)) ∧
  (tripleVariantCode v)[2]? = some (.ADD .x30 .x30 .x28) ∧
  (∀ j < 4, ∀ i < 8, (tripleVariantCode v)[3+8*j+i]? =
      (hybFour .x30 (32*((v%5+j+1)%5)) (16+128*0+32*j))[i]?) ∧
  (∀ j < 4, ∀ i < 8, (tripleVariantCode v)[35+8*j+i]? =
      (hybFour .x11 (368*(v/25)+32*((v/5%5+j+1)%5)) (16+128*1+32*j))[i]?) ∧
  (∀ j < 4, ∀ i < 8, (tripleVariantCode v)[67+8*j+i]? =
      (hybFour .x10 (32*((v/25+j+1)%5)) (16+128*2+32*j))[i]?) ∧
  (∀ i < 8, (tripleVariantCode v)[99+i]? = (hybQuadD)[i]?)

instance (v : Nat) : Decidable (TripleLocal v) := by unfold TripleLocal; infer_instance

set_option maxRecDepth 100000 in
theorem triple_local_0 : ∀ v < 25, TripleLocal v := by decide +kernel
set_option maxRecDepth 100000 in
theorem triple_local_1 : ∀ v < 50, 25 ≤ v → TripleLocal v := by decide +kernel
set_option maxRecDepth 100000 in
theorem triple_local_2 : ∀ v < 75, 50 ≤ v → TripleLocal v := by decide +kernel
set_option maxRecDepth 100000 in
theorem triple_local_3 : ∀ v < 100, 75 ≤ v → TripleLocal v := by decide +kernel
set_option maxRecDepth 100000 in
theorem triple_local_4 : ∀ v < 125, 100 ≤ v → TripleLocal v := by decide +kernel

theorem triple_local (v : Nat) (hv : v < 125) : TripleLocal v := by
  rcases (by omega : v < 25 ∨ (25 ≤ v ∧ v < 50) ∨ (50 ≤ v ∧ v < 75) ∨ (75 ≤ v ∧ v < 100) ∨ (100 ≤ v ∧ v < 125)) with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact triple_local_0 v h
  · exact triple_local_1 v h2 h1
  · exact triple_local_2 v h2 h1
  · exact triple_local_3 v h2 h1
  · exact triple_local_4 v h2 h1

theorem triple_codes (v : Nat) (hv : v < 125) :
    CodeAt (tripleStart v) [.LUI .x28 (triHi v), .ADDI .x28 .x28 (triLo v), .ADD .x30 .x30 .x28] ∧
    (∀ j < 4, CodeAt (tripleStart v+3+8*j) (hybFour .x30 (32*((v%5+j+1)%5)) (16+128*0+32*j))) ∧
    (∀ j < 4, CodeAt (tripleStart v+35+8*j) (hybFour .x11 (368*(v/25)+32*((v/5%5+j+1)%5)) (16+128*1+32*j))) ∧
    (∀ j < 4, CodeAt (tripleStart v+67+8*j) (hybFour .x10 (32*((v/25+j+1)%5)) (16+128*2+32*j))) ∧
    CodeAt (tripleStart v+99) hybQuadD := by
  obtain ⟨l0, l1, l2, la, lb, lc, lj⟩ := triple_local v hv
  refine ⟨fun i hi => ?_, fun j hj i hi => ?_, fun j hj i hi => ?_, fun j hj i hi => ?_, fun i hi => ?_⟩
  · simp only [List.length_cons, List.length_nil] at hi
    rw [triples_get v i hv (by omega)]
    interval_cases i
    · exact l0
    · exact l1
    · exact l2
  · rw [hyb_four_len] at hi
    rw [show tripleStart v + 3 + 8*j + i = tripleStart v + (3+8*j+i) by omega, triples_get v _ hv (by omega)]
    exact la j hj i hi
  · rw [hyb_four_len] at hi
    rw [show tripleStart v + 35 + 8*j + i = tripleStart v + (35+8*j+i) by omega, triples_get v _ hv (by omega)]
    exact lb j hj i hi
  · rw [hyb_four_len] at hi
    rw [show tripleStart v + 67 + 8*j + i = tripleStart v + (67+8*j+i) by omega, triples_get v _ hv (by omega)]
    exact lc j hj i hi
  · rw [show (hybQuadD).length = 8 from rfl] at hi
    rw [show tripleStart v+99+i = tripleStart v+(99+i) by omega, triples_get v _ hv (by omega)]
    exact lj i hi

theorem triple_dispatch (t : MachineState) (d : Nat) (hd : d < 125)
    (x25 : t.getReg .x25 = BitVec.ofNat 64 d) :
    let u := ([.SLLI .x7 .x25 9, .LUI .x28 15, .ADD .x7 .x7 .x28] : List Instr).foldl execInstrBr t
    (u.getReg .x7 + signExtend12 0) &&& ~~~1#64 = BitVec.ofNat 64 (4096+4*tripleStart d) ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · simp only [u, List.foldl_cons, List.foldl_nil, execInstrBr, QOpening.getReg_setReg,
      MachineState.getReg_setPC, x25, reduceCtorEq, ne_eq, not_false_eq_true, and_true, true_and,
      and_false, false_and, ite_true, ite_false, and_self]
    interval_cases d <;> decide
  · intro r h1 h2
    simp [u, execInstrBr, Ne.symm h1, Ne.symm h2]

theorem triple_pre_val (v : Nat) (hv : v < 125) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (triHi v) <<< 12) + signExtend12 (triLo v) =
      BitVec.ofNat 64 (368*(v/5)) := by
  interval_cases v <;> decide

set_option maxRecDepth 100000 in
theorem triple_head_code : CodeAt 559 tripleHeadD := by decide +kernel

set_option maxHeartbeats 40000000 in
/-- The dispatching level triple: head, dispatch, the variant's prefix, twelve copies and its return jump. -/
theorem triple_level (init : MachineState) (positions : Positions) (o : Nat)
    (present : o < positions.card) (card : positions.card ≤ LENGTH) (t : MachineState)
    (pc : t.pc = BitVec.ofNat 64 (4096+4*559))
    (x6 : t.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/5^0)) (fixed : Fixed positions o t)
    (inv : Inv init t (wordSource positions) (90*o+2+16*0)) :
    ∃ u, Runs t u 114 123 ∧ Inv init u (wordSource positions) (90*o+2+16*3) ∧
      (∃ s2, u.pc = BitVec.ofNat 64 (4096+4*s2) ∧ CodeAt s2 hybQuadD) ∧
      u.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/5^3) ∧ Fixed positions o u := by
  let i := ordinalIndex positions o
  have hi : i < LENGTH := ordinal_index_lt positions o
  have hL : LENGTH = 16777216 := rfl
  have codes := triple_head_code
  rw [triple_d_split] at codes
  have headCode : CodeAt 559 tripleHeadB := codes.left
  have restCode := codes.right
  rw [triple_head_length] at restCode
  have dispCode := restCode.left
  have jalrCode := (restCode.right) 0 (by simp)
  simp only [List.length_cons, List.length_nil] at jalrCode
  -- the digits
  let n := i/5^0
  have n_small : n < 2^40 := by
    have := Nat.div_le_self i (5^0); omega
  have e1 : i/5^1 = n/5 := by
    show i/5^1 = i/5^0/5
    rw [Nat.div_div_eq_div_mul, show (5:ℕ)^0*5 = 5^1 by norm_num]
  have e2 : i/5^2 = n/25 := by
    show i/5^2 = i/5^0/25
    rw [Nat.div_div_eq_div_mul, show (5:ℕ)^0*25 = 5^2 by norm_num]
  have e3 : i/5^3 = n/125 := by
    show i/5^3 = i/5^0/125
    rw [Nat.div_div_eq_div_mul, show (5:ℕ)^0*125 = 5^3 by norm_num]
  -- the head
  have tb := tb_val
  have bk0 : pentaGroupBase 0 ≤ 1728786392 := by decide
  have bk1 : pentaGroupBase 1 ≤ 1728786392 := by decide
  have bk2 : pentaGroupBase 2 ≤ 1728786392 := by decide
  let h0 := tripleHeadB.foldl execInstrBr t
  have run0 : Runs t h0 11 20 := (runs_pure _ _ t headCode pc rfl).cast rfl (by
    simp [tripleHeadB, cost, instructionCycles])
  obtain ⟨r25, r6, r10, r11, r30, keep0⟩ := triple_head_regs t n _ _ _ n_small (by omega) (by omega) (by omega)
    x6 fixed.x23 (fixed.bases 0 (by omega)) (fixed.bases 1 (by omega)) (fixed.bases 2 (by omega))
  have pc0 : h0.pc = BitVec.ofNat 64 (4096+4*(559+11)) := by
    rw [pure_pc _ _ rfl, pc, pc_offset, triple_head_length]
  have f0 : Fixed positions o h0 := fixed.keep2 keep0
  -- the dispatch
  let h1 := ([.SLLI .x7 .x25 9, .LUI .x28 15, .ADD .x7 .x7 .x28] : List Instr).foldl execInstrBr h0
  have run1 : Runs h0 h1 3 3 := (runs_pure _ _ h0 dispCode pc0 rfl).cast rfl (by
    simp [cost, instructionCycles])
  have pc1 : h1.pc = BitVec.ofNat 64 (4096+4*(559+11+3)) := by
    rw [pure_pc _ _ rfl, pc0, pc_offset]; rfl
  let v := n%125
  have hv : v < 125 := Nat.mod_lt _ (by decide)
  obtain ⟨target, keep1⟩ := triple_dispatch h0 v hv r25
  have f1 : Fixed positions o h1 := f0.keep (fun r hr => keep1 r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  let h2 := execInstrBr h1 (.JALR .x0 .x7 0)
  have run2 : Runs h1 h2 1 1 :=
    runs_jump h1 _ (559+11+3) (by simpa using jalrCode) pc1 rfl rfl
  have pc2 : h2.pc = BitVec.ofNat 64 (4096+4*tripleStart v) := by
    show (execInstrBr h1 (.JALR .x0 .x7 0)).pc = _
    rw [jalr_zero, set_pc_pc]
    exact target
  have k2 : ∀ r, h2.getReg r = h1.getReg r := by
    intro r; show (execInstrBr h1 (.JALR .x0 .x7 0)).getReg r = _
    rw [jalr_zero]; simp
  have m2 : h2.mem = h1.mem := by
    show (execInstrBr h1 (.JALR .x0 .x7 0)).mem = _
    rw [jalr_zero, set_pc_mem]
  have f2 : Fixed positions o h2 := f1.keep (fun r _ => k2 r)
  obtain ⟨cPre, vcA, vcB, vcC, vj⟩ := triple_codes v hv
  -- the variant prefix: x30 += 368 (v / 5)
  let h3 := ([.LUI .x28 (triHi v), .ADDI .x28 .x28 (triLo v), .ADD .x30 .x30 .x28] : List Instr).foldl execInstrBr h2
  have run3 : Runs h2 h3 3 3 := (runs_pure _ _ h2 cPre pc2 rfl).cast rfl (by simp [cost, instructionCycles])
  have pc3 : h3.pc = BitVec.ofNat 64 (4096+4*(tripleStart v+3+8*0)) := by
    rw [pure_pc _ _ rfl, pc2, pc_offset]; simp
  have x30₃ : h3.getReg .x30 = BitVec.ofNat 64 (9200*(n/125)+(pentaGroupBase 0+40+trapdoorBase)+368*(v/5)) := by
    have pre := triple_pre_val v hv
    have e30 : h2.getReg .x30 = BitVec.ofNat 64 (9200*(n/125)+(pentaGroupBase 0+40+trapdoorBase)) := by
      rw [k2, keep1 _ (by decide) (by decide), r30]
    simp only [h3, List.foldl_cons, List.foldl_nil, execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC]
    simp only [reduceCtorEq, ne_eq, not_false_eq_true, and_true, and_false, ite_true, ite_false, true_and,
      show (Reg.x30 = Reg.x28 ∧ Reg.x30 ≠ Reg.x0) = False by decide,
      show (Reg.x28 = Reg.x28 ∧ Reg.x28 ≠ Reg.x0) = True by decide,
      show (Reg.x30 = Reg.x30 ∧ Reg.x30 ≠ Reg.x0) = True by decide]
    rw [e30, pre, add_nat]
  have k3 : ∀ r, r ≠ .x28 → r ≠ .x30 → h3.getReg r = h2.getReg r := by
    intro r a b; simp [h3, execInstrBr, Ne.symm a, Ne.symm b]
  have m3 : h3.mem = h2.mem := pure_mem _ _ rfl
  have f3 : Fixed positions o h3 := f2.keep (fun r hr => k3 r (scratch_of_ne hr).2.2.2.1 (scratch_of_ne hr).2.2.2.2.1)
  have x11₃ : h3.getReg .x11 = BitVec.ofNat 64 (1840*(n/125)+(pentaGroupBase 1+40+trapdoorBase)) := by
    rw [k3 _ (by decide) (by decide), k2, keep1 _ (by decide) (by decide), r11]
  have x10₃ : h3.getReg .x10 = BitVec.ofNat 64 (368*(n/125)+(pentaGroupBase 2+40+trapdoorBase)) := by
    rw [k3 _ (by decide) (by decide), k2, keep1 _ (by decide) (by decide), r10]
  have inv3 : Inv init h3 (wordSource positions) (90*o+2+16*0) :=
    (inv.of_mem (by rw [m3, m2, pure_mem _ _ rfl, pure_mem _ _ rfl]))
  -- group facts
  have countA := div_lt_count i hi 1
  rw [place_value_low 1 (by omega)] at countA
  have countB := div_lt_count i hi 2
  rw [place_value_low 2 (by omega)] at countB
  have countC := div_lt_count i hi 3
  rw [place_value_low 3 (by omega)] at countC
  have roomA := base_bound 0 (by omega)
  have roomB := base_bound 1 (by omega)
  have roomC := base_bound 2 (by omega)
  have alA := group_aligned 0 (by omega)
  have alB := group_aligned 1 (by omega)
  have alC := group_aligned 2 (by omega)
  have pb := pb_val
  have x21₃ : h3.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(90*o)) := f3.x21
  -- one copy block of the triple: level `L`, register `x`, source `S + src`
  have sib (L : Nat) (hL3 : L = 0 ∨ L = 1 ∨ L = 2) (x : Reg) (hx : x ≠ .x31) (hx21 : x ≠ .x21)
      (S src start j : Nat) (hj : j < 4) (cd : CodeAt start (hybFour x src (16+128*L+32*j)))
      (hs : src+24 < 2048) (w0 : MachineState)
      (pcv : w0.pc = BitVec.ofNat 64 (4096+4*start)) (vx : w0.getReg x = BitVec.ofNat 64 S)
      (v21 : w0.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(90*o)))
      (srcEq : S+src = trapdoorBase+pentaGroupSlotOffset L (i/5^(L+1)) ((i/5^L%5+j+1)%5))
      (gIn : i/5^(L+1) < pentaCount (L+1))
      (invv : Inv init w0 (wordSource positions) (90*o+2+16*L+4*j)) :
      ∃ w, Runs w0 w 8 8 ∧ Inv init w (wordSource positions) (90*o+2+16*L+4*(j+1)) ∧
        w.pc = BitVec.ofNat 64 (4096+4*(start+8)) ∧ (∀ r, r ≠ .x31 → w.getReg r = w0.getReg r) := by
    have room : pentaGroupBase L + 368*pentaCount (L+1) ≤ 1728786760 := by
      rcases hL3 with rfl | rfl | rfl <;> assumption
    have al : (pentaGroupBase L + 40) % 4096 = 0 := by rcases hL3 with rfl | rfl | rfl <;> assumption
    have slotLt : (i/5^L%5+j+1)%5 < 5 := Nat.mod_lt _ (by decide)
    have gb : 368*(i/5^(L+1))+368 ≤ 368*pentaCount (L+1) := by
      have := Nat.mul_le_mul_left 368 gIn; omega
    obtain ⟨run, inv', pc', keep⟩ := four_run init (wordSource positions) start x hx hx21
      src (16+128*L+32*j) S (proofBase+8*(90*o)) (90*o+2+16*L+4*j) cd hs (by omega) w0 pcv vx v21 (by omega)
      (by rw [srcEq]; unfold pentaGroupSlotOffset; omega) (by rw [srcEq, tb]; omega)
      (by rw [srcEq, pb]; unfold pentaGroupSlotOffset; omega) (by rw [pb]; unfold MEMORY_BYTES; omega)
      (fun w hw => by
        rw [word_source_penta positions o L j w (by rcases hL3 with rfl | rfl | rfl <;> decide) hj hw, ← srcEq]
        try omega)
      invv
    exact ⟨_, run, inv'.cast_count (by ring), pc', keep⟩
  have gA : i/5^(0+1) < pentaCount (0+1) := by simpa using countA
  have gB : i/5^(1+1) < pentaCount (1+1) := by simpa using countB
  have gC : i/5^(2+1) < pentaCount (2+1) := by simpa using countC
  have dA : i/5^(0+1) = n/5 := by simpa using e1
  have dB : i/5^(1+1) = n/25 := by simpa using e2
  have dC : i/5^(2+1) = n/125 := by simpa using e3
  have dA' : i/5^0 = n := rfl
  have dB' : i/5^1 = n/5 := e1
  have dC' : i/5^2 = n/25 := e2
  have vdef : v = n%125 := rfl
  -- group A: level 0 from x30
  have srcA (j : Nat) : (9200*(n/125)+(pentaGroupBase 0+40+trapdoorBase)+368*(v/5))+32*((v%5+j+1)%5) =
      trapdoorBase+pentaGroupSlotOffset 0 (i/5^(0+1)) ((i/5^0%5+j+1)%5) := by
    rw [dA, dA', vdef]; unfold pentaGroupSlotOffset; omega
  have srcB (j : Nat) : (1840*(n/125)+(pentaGroupBase 1+40+trapdoorBase))+(368*(v/25)+32*((v/5%5+j+1)%5)) =
      trapdoorBase+pentaGroupSlotOffset 1 (i/5^(1+1)) ((i/5^1%5+j+1)%5) := by
    rw [dB, dB', vdef]; unfold pentaGroupSlotOffset; omega
  have srcC (j : Nat) : (368*(n/125)+(pentaGroupBase 2+40+trapdoorBase))+32*((v/25+j+1)%5) =
      trapdoorBase+pentaGroupSlotOffset 2 (i/5^(2+1)) ((i/5^2%5+j+1)%5) := by
    rw [dC, dC', vdef]; unfold pentaGroupSlotOffset; omega
  have hsA (j : Nat) : 32*((v%5+j+1)%5)+24 < 2048 := by have := Nat.mod_lt (v%5+j+1) (show 5 > 0 by decide); omega
  have hsB (j : Nat) : 368*(v/25)+32*((v/5%5+j+1)%5)+24 < 2048 := by
    have := Nat.mod_lt (v/5%5+j+1) (show 5 > 0 by decide); have : v/25 < 5 := by omega
    omega
  have hsC (j : Nat) : 32*((v/25+j+1)%5)+24 < 2048 := by have := Nat.mod_lt (v/25+j+1) (show 5 > 0 by decide); omega
  obtain ⟨wa0, ra0, ia0, pa0, ka0⟩ := sib 0 (Or.inl rfl) .x30 (by decide) (by decide) _ _ _ 0 (by decide) (vcA 0 (by decide))
    (hsA 0) h3 pc3 x30₃ x21₃ (srcA 0) gA (inv3.cast_count (by ring))
  obtain ⟨wa1, ra1, ia1, pa1, ka1⟩ := sib 0 (Or.inl rfl) .x30 (by decide) (by decide) _ _ _ 1 (by decide) (vcA 1 (by decide))
    (hsA 1) wa0 (pa0.trans (by rw [show tripleStart v+3+8*0+8 = tripleStart v+3+8*1 by omega]))
    ((ka0 _ (by decide)).trans x30₃) ((ka0 _ (by decide)).trans x21₃) (srcA 1) gA ia0
  obtain ⟨wa2, ra2, ia2, pa2, ka2⟩ := sib 0 (Or.inl rfl) .x30 (by decide) (by decide) _ _ _ 2 (by decide) (vcA 2 (by decide))
    (hsA 2) wa1 (pa1.trans (by rw [show tripleStart v+3+8*1+8 = tripleStart v+3+8*2 by omega]))
    ((ka1 _ (by decide)).trans ((ka0 _ (by decide)).trans x30₃)) ((ka1 _ (by decide)).trans ((ka0 _ (by decide)).trans x21₃))
    (srcA 2) gA ia1
  obtain ⟨wa3, ra3, ia3, pa3, ka3⟩ := sib 0 (Or.inl rfl) .x30 (by decide) (by decide) _ _ _ 3 (by decide) (vcA 3 (by decide))
    (hsA 3) wa2 (pa2.trans (by rw [show tripleStart v+3+8*2+8 = tripleStart v+3+8*3 by omega]))
    ((ka2 _ (by decide)).trans ((ka1 _ (by decide)).trans ((ka0 _ (by decide)).trans x30₃)))
    ((ka2 _ (by decide)).trans ((ka1 _ (by decide)).trans ((ka0 _ (by decide)).trans x21₃))) (srcA 3) gA ia2
  have kA : ∀ r, r ≠ .x31 → wa3.getReg r = h3.getReg r := fun r h => by
    rw [ka3 r h, ka2 r h, ka1 r h, ka0 r h]
  -- group B: level 1 from x11
  obtain ⟨wb0, rb0, ib0, pb0, kb0⟩ := sib 1 (Or.inr (Or.inl rfl)) .x11 (by decide) (by decide) _ _ _ 0 (by decide) (vcB 0 (by decide))
    (hsB 0) wa3 (pa3.trans (by rw [show tripleStart v+3+8*3+8 = tripleStart v+35+8*0 by omega]))
    ((kA _ (by decide)).trans x11₃) ((kA _ (by decide)).trans x21₃) (srcB 0) gB (ia3.cast_count (by ring))
  obtain ⟨wb1, rb1, ib1, pb1, kb1⟩ := sib 1 (Or.inr (Or.inl rfl)) .x11 (by decide) (by decide) _ _ _ 1 (by decide) (vcB 1 (by decide))
    (hsB 1) wb0 (pb0.trans (by rw [show tripleStart v+35+8*0+8 = tripleStart v+35+8*1 by omega]))
    ((kb0 _ (by decide)).trans ((kA _ (by decide)).trans x11₃)) ((kb0 _ (by decide)).trans ((kA _ (by decide)).trans x21₃))
    (srcB 1) gB ib0
  obtain ⟨wb2, rb2, ib2, pb2, kb2⟩ := sib 1 (Or.inr (Or.inl rfl)) .x11 (by decide) (by decide) _ _ _ 2 (by decide) (vcB 2 (by decide))
    (hsB 2) wb1 (pb1.trans (by rw [show tripleStart v+35+8*1+8 = tripleStart v+35+8*2 by omega]))
    ((kb1 _ (by decide)).trans ((kb0 _ (by decide)).trans ((kA _ (by decide)).trans x11₃)))
    ((kb1 _ (by decide)).trans ((kb0 _ (by decide)).trans ((kA _ (by decide)).trans x21₃))) (srcB 2) gB ib1
  obtain ⟨wb3, rb3, ib3, pb3, kb3⟩ := sib 1 (Or.inr (Or.inl rfl)) .x11 (by decide) (by decide) _ _ _ 3 (by decide) (vcB 3 (by decide))
    (hsB 3) wb2 (pb2.trans (by rw [show tripleStart v+35+8*2+8 = tripleStart v+35+8*3 by omega]))
    ((kb2 _ (by decide)).trans ((kb1 _ (by decide)).trans ((kb0 _ (by decide)).trans ((kA _ (by decide)).trans x11₃))))
    ((kb2 _ (by decide)).trans ((kb1 _ (by decide)).trans ((kb0 _ (by decide)).trans ((kA _ (by decide)).trans x21₃))))
    (srcB 3) gB ib2
  have kB : ∀ r, r ≠ .x31 → wb3.getReg r = h3.getReg r := fun r h => by
    rw [kb3 r h, kb2 r h, kb1 r h, kb0 r h, kA r h]
  -- group C: level 2 from x10
  obtain ⟨wc0, rc0, ic0, pc0', kc0⟩ := sib 2 (Or.inr (Or.inr rfl)) .x10 (by decide) (by decide) _ _ _ 0 (by decide) (vcC 0 (by decide))
    (hsC 0) wb3 (pb3.trans (by rw [show tripleStart v+35+8*3+8 = tripleStart v+67+8*0 by omega]))
    ((kB _ (by decide)).trans x10₃) ((kB _ (by decide)).trans x21₃) (srcC 0) gC (ib3.cast_count (by ring))
  obtain ⟨wc1, rc1, ic1, pc1', kc1⟩ := sib 2 (Or.inr (Or.inr rfl)) .x10 (by decide) (by decide) _ _ _ 1 (by decide) (vcC 1 (by decide))
    (hsC 1) wc0 (pc0'.trans (by rw [show tripleStart v+67+8*0+8 = tripleStart v+67+8*1 by omega]))
    ((kc0 _ (by decide)).trans ((kB _ (by decide)).trans x10₃)) ((kc0 _ (by decide)).trans ((kB _ (by decide)).trans x21₃))
    (srcC 1) gC ic0
  obtain ⟨wc2, rc2, ic2, pc2', kc2⟩ := sib 2 (Or.inr (Or.inr rfl)) .x10 (by decide) (by decide) _ _ _ 2 (by decide) (vcC 2 (by decide))
    (hsC 2) wc1 (pc1'.trans (by rw [show tripleStart v+67+8*1+8 = tripleStart v+67+8*2 by omega]))
    ((kc1 _ (by decide)).trans ((kc0 _ (by decide)).trans ((kB _ (by decide)).trans x10₃)))
    ((kc1 _ (by decide)).trans ((kc0 _ (by decide)).trans ((kB _ (by decide)).trans x21₃))) (srcC 2) gC ic1
  obtain ⟨wc3, rc3, ic3, pc3', kc3⟩ := sib 2 (Or.inr (Or.inr rfl)) .x10 (by decide) (by decide) _ _ _ 3 (by decide) (vcC 3 (by decide))
    (hsC 3) wc2 (pc2'.trans (by rw [show tripleStart v+67+8*2+8 = tripleStart v+67+8*3 by omega]))
    ((kc2 _ (by decide)).trans ((kc1 _ (by decide)).trans ((kc0 _ (by decide)).trans ((kB _ (by decide)).trans x10₃))))
    ((kc2 _ (by decide)).trans ((kc1 _ (by decide)).trans ((kc0 _ (by decide)).trans ((kB _ (by decide)).trans x21₃))))
    (srcC 3) gC ic2
  have kall : ∀ r, r ≠ .x31 → wc3.getReg r = h3.getReg r := fun r h => by
    rw [kc3 r h, kc2 r h, kc1 r h, kc0 r h, kB r h]
  have jc : CodeAt (tripleStart v+67+8*3+8) hybQuadD := by
    rw [show tripleStart v+67+8*3+8 = tripleStart v+99 by omega]; exact vj
  refine ⟨wc3, (run0.trans (run1.trans (run2.trans (run3.trans (ra0.trans (ra1.trans (ra2.trans (ra3.trans (rb0.trans (rb1.trans (rb2.trans (rb3.trans (rc0.trans (rc1.trans (rc2.trans rc3))))))))))))))).cast rfl rfl,
    ic3.cast_count (by ring), ⟨_, pc3', jc⟩, ?_, ?_⟩
  · rw [kall _ (by decide), k3 _ (by decide) (by decide), k2, keep1 _ (by decide) (by decide), r6, e3]
  · exact f3.keep (fun r hr => by rw [kall _ (scratch_of_ne hr).2.2.2.2.2])


/-! ### The dispatching 4-ary level 4 -/

def quadHeadB : List Instr :=
  [.ANDI .x25 .x6 3, .SRLI .x6 .x6 2, .MUL .x30 .x6 .x23, .ADD .x30 .x30 (baseR 3)]

theorem quad_head_b_regs (t : MachineState) (n : Nat) (hn : n < 2^40)
    (x6 : t.getReg .x6 = BitVec.ofNat 64 n) (x23 : t.getReg .x23 = BitVec.ofNat 64 368)
    (xb : t.getReg (baseR 3) = BitVec.ofNat 64 (pentaGroupBase 3+40+trapdoorBase)) :
    let u := quadHeadB.foldl execInstrBr t
    u.getReg .x25 = BitVec.ofNat 64 (n%4) ∧ u.getReg .x6 = BitVec.ofNat 64 (n/4) ∧
      u.getReg .x30 = BitVec.ofNat 64 (368*(n/4)+(pentaGroupBase 3+40+trapdoorBase)) ∧
      (∀ r, ¬ Scratch r → u.getReg r = t.getReg r) := by
  intro u
  have e : u = quadHeadB.foldl execInstrBr t := rfl
  simp only [quadHeadB, List.foldl_cons, List.foldl_nil] at e
  have xq : baseR 3 = .x16 := rfl
  rw [xq] at xb
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]; simp [execInstrBr, x6]; rw [and_three n (by omega)]
  · rw [e]; simp [execInstrBr, x6]; rw [shr2 n (by omega)]
  · rw [e]; simp [execInstrBr, x6, x23, xq, xb]
    rw [shr2 n (by omega), mul368 (n/4) (by omega), add_nat]
  · intro r hr
    unfold Scratch at hr
    rw [e]
    simp only [execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC]
    have a : r ≠ .x6 := fun h => hr (Or.inl h)
    have b : r ≠ .x25 := fun h => hr (Or.inr (Or.inr (Or.inl h)))
    have d : r ≠ .x30 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    simp [Ne.symm a, Ne.symm b, Ne.symm d]

def binHeadB (k : Nat) : List Instr :=
  [.ANDI .x7 .x6 1, .SRLI .x6 .x6 1, .MUL .x30 .x6 .x23, .ADD .x30 .x30 (baseR k), .SLLI .x7 .x7 5,
   .SUB .x30 .x30 .x7]

theorem bin_head_b_regs (k : Nat) (hk6 : 4 ≤ k) (hk : k < 11) (t : MachineState) (n : Nat) (hn : n < 2^40)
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

theorem hyb_bin_split (m : Nat) : hybBinD (m+4) = binHeadB (m+4) ++ hybFour .x30 128 (496+32*m) := by
  simp [hybBinD, binHeadB]

set_option maxHeartbeats 4000000 in
theorem bin_level (init : MachineState) (positions : Positions) (o m : Nat) (hm : m < 0)
    (present : o < positions.card) (card : positions.card ≤ LENGTH) (t : MachineState)
    (pc : t.pc = BitVec.ofNat 64 (4096+4*(582+14*m)))
    (x6 : t.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/(500*2^m))) (fixed : Fixed positions o t)
    (inv : Inv init t (wordSource positions) (90*o+62+4*m)) :
    let u := (hybBinD (m+4)).foldl execInstrBr t
    Runs t u 14 17 ∧ Inv init u (wordSource positions) (90*o+62+4*(m+1)) ∧
      u.pc = BitVec.ofNat 64 (4096+4*(582+14*(m+1))) ∧
      u.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/(500*2^(m+1))) ∧ Fixed positions o u := by
  intro u
  let i := ordinalIndex positions o
  have hi : i < LENGTH := ordinal_index_lt positions o
  have hL : LENGTH = 16777216 := rfl
  have codes := (hyb_codes.2.2.2.2.1) m hm
  rw [hyb_bin_split] at codes
  have headCode : CodeAt (582+14*m) (binHeadB (m+4)) := codes.left
  have fc : CodeAt (582+14*m+6) (hybFour .x30 128 (496+32*m)) := by
    have h := codes.right; rwa [show (binHeadB (m+4)).length = 6 from rfl] at h
  let n := i/(500*2^m)
  have n_small : n < 2^40 := by
    have := Nat.div_le_self i (500*2^m); omega
  let h0 := (binHeadB (m+4)).foldl execInstrBr t
  have run0 : Runs t h0 6 9 := (runs_pure _ _ t headCode pc rfl).cast rfl (by
    simp [binHeadB, cost, instructionCycles])
  obtain ⟨r6, r30, keep0⟩ := bin_head_b_regs (m+4) (by omega) (by omega) t n n_small x6 fixed.x23
    (fixed.bases (m+4) (by omega))
  have pc0 : h0.pc = BitVec.ofNat 64 (4096+4*(582+14*m+6)) := by
    rw [pure_pc _ _ rfl, pc, pc_offset]; rfl
  have f0 : Fixed positions o h0 := fixed.keep keep0
  have g_eq : n/2 = i/(500*2^(m+1)) := by
    show i/(500*2^m)/2 = _
    rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_assoc]
  have room := base_bound (m+4) (by omega)
  have bk : pentaGroupBase (m+4) ≤ 1728786392 := by interval_cases m <;> decide
  have bit : n%2 < 2 := Nat.mod_lt _ (by decide)
  have al := group_aligned (m+4) (by omega)
  have tb := tb_val
  have pb := pb_val
  have src : 368*(n/2)+(pentaGroupBase (m+4)+40+trapdoorBase)-32*(n%2)+128 =
      trapdoorBase+pentaGroupSlotOffset (4+m) (n/2) (4-n%2) := by
    unfold pentaGroupSlotOffset; rw [show 4+m = m+4 by omega]; omega
  have gb : 368*(n/2)+368 ≤ 368*pentaCount (m+4+1) := by
    have h : n/2+1 ≤ pentaCount (m+4+1) := by
      rw [g_eq]
      have := div_lt_count i hi (4+(m+1))
      rw [place_value_bin (m+1) (by omega), show 4+(m+1) = m+4+1 by omega] at this
      omega
    have := Nat.mul_le_mul_left 368 h; omega
  obtain ⟨run2, inv2, pc2, keep2⟩ := four_run init (wordSource positions) _ .x30 (by decide) (by decide) 128
    (496+32*m) _ (proofBase+8*(90*o)) (90*o+62+4*m) fc (by omega) (by omega) h0 pc0
    r30 f0.x21 (by omega) (by omega) (by omega) (by omega) (by rw [pb]; unfold MEMORY_BYTES; omega)
    (fun w hw => by rw [word_source_bin positions o m w (by omega) hw, src])
    (inv.of_mem (pure_mem _ _ rfl))
  have shape : u = (hybFour .x30 128 (496+32*m)).foldl execInstrBr h0 := by
    simp only [u, hyb_bin_split, List.foldl_append, h0]
  rw [shape]
  refine ⟨(run0.trans run2).cast rfl rfl, inv2.cast_count (by ring), ?_, ?_, f0.keep (fun r hr => ?_)⟩
  · exact pc2.trans (congrArg (BitVec.ofNat 64) (by omega))
  · rw [keep2 _ (by decide), r6, g_eq]
  · exact keep2 _ (scratch_of_ne hr).2.2.2.2.2

/-! ### One record -/

theorem hyb_salt_eq : hybSalt = [.LD .x6 .x8 0, .SLLI .x7 .x6 4, .ADD .x7 .x22 .x7] ++
    [.LD .x31 .x7 (BitVec.ofNat 12 0), .SD .x21 .x31 (BitVec.ofNat 12 0),
     .LD .x31 .x7 (BitVec.ofNat 12 8), .SD .x21 .x31 (BitVec.ofNat 12 8)] := rfl

set_option maxHeartbeats 4000000 in
theorem salt_part (init : MachineState) (positions : Positions) (o : Nat) (present : o < positions.card)
    (state : MachineState) (pc : state.pc = BitVec.ofNat 64 (4096+4*552)) (fixed : Fixed positions o state)
    (inv : Inv init state (wordSource positions) (90*o))
    (loaded : state.getMem (BitVec.ofNat 64 (indicesBase+8*o)) = BitVec.ofNat 64 (ordinalIndex positions o)) :
    let u := hybSalt.foldl execInstrBr state
    Runs state u 7 7 ∧ Inv init u (wordSource positions) (90*o+2) ∧ u.pc = BitVec.ofNat 64 (4096+4*559) ∧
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
  have run1 := runs_one state _ 552 (by simpa using cl 0 (by decide)) pc rfl valid
  have x6₁ : s1.getReg .x6 = BitVec.ofNat 64 i := by
    simp only [s1, execInstrBr, QOpening.getReg_setReg, MachineState.getReg_setPC, addr]
    simp [loaded, i]
  have keep1 : ∀ r, r ≠ .x6 → s1.getReg r = state.getReg r := by
    intro r h; simp [s1, execInstrBr, Ne.symm h]
  have pc1 : s1.pc = BitVec.ofNat 64 (4096+4*553) := (straight_pc state _ rfl).trans (pc_next _ _ pc)
  -- the salt address
  let mid : List Instr := [.SLLI .x7 .x6 4, .ADD .x7 .x22 .x7]
  let s2 := mid.foldl execInstrBr s1
  have midCode : CodeAt 553 mid := fun q h => by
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
  have pc2 : s2.pc = BitVec.ofNat 64 (4096+4*555) := by rw [pure_pc _ _ rfl, pc1, pc_offset]; rfl
  have nb := nb_val
  have pb := pb_val
  have tb := tb_val
  obtain ⟨run3, inv3, pc3, keep3⟩ := copy_step init s2 (wordSource positions) 555 .x7 (by decide) 0 0
    (nonceBase+16*i) (proofBase+8*(90*o)) (90*o) (by decide) (by decide) (by simpa using cl 3 (by decide))
    (by simpa using cl 4 (by decide)) pc2 x7₂ ((keep2 _ (by decide)).trans ((keep1 _ (by decide)).trans fixed.x21))
    (by omega) (by omega) (by omega) (by omega) (by unfold MEMORY_BYTES; omega)
    (by rw [show 90*o = 90*o+0 from rfl, word_source_salt positions o 0 (by decide)])
    (inv.of_mem (by rw [pure_mem _ _ rfl]; exact mem_set_reg _ _ _))
  let s3 := execInstrBr (execInstrBr s2 (.LD .x31 .x7 (BitVec.ofNat 12 0))) (.SD .x21 .x31 (BitVec.ofNat 12 0))
  obtain ⟨run4, inv4, pc4, keep4⟩ := copy_step init s3 (wordSource positions) 557 .x7 (by decide) 8 8
    (nonceBase+16*i) (proofBase+8*(90*o)) (90*o+1) (by decide) (by decide) (by simpa using cl 5 (by decide))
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
    rw [keep4 _ ne.2.2.2.2.2, keep3 _ ne.2.2.2.2.2, keep2 _ ne.2.1, keep1 _ ne.1]

theorem bins_run (init : MachineState) (positions : Positions) (o : Nat) (present : o < positions.card)
    (card : positions.card ≤ LENGTH) : ∀ n ≤ 0, ∀ t : MachineState,
    t.pc = BitVec.ofNat 64 (4096+4*582) → t.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/500) →
    Fixed positions o t → Inv init t (wordSource positions) (90*o+62) →
    let u := ((List.range n).flatMap (fun m => hybBinD (m+4))).foldl execInstrBr t
    Runs t u (14*n) (17*n) ∧ Inv init u (wordSource positions) (90*o+62+4*n) ∧
      u.pc = BitVec.ofNat 64 (4096+4*(582+14*n)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/(500*2^n)) ∧ Fixed positions o u := by
  intro n
  induction n with
  | zero =>
    intro _ t pc x6 f inv
    exact ⟨Runs.zero t, by simpa using inv, by simpa using pc, by simpa using x6, f⟩
  | succ n ih =>
    intro hn t pc x6 f inv
    obtain ⟨r, i', p', x6', f'⟩ := ih (by omega) t pc x6 f inv
    obtain ⟨r2, i2, p2, x62, f2⟩ := bin_level init positions o n (by omega) present card _ p' x6' f' i'
    have shape : ((List.range (n+1)).flatMap (fun m => hybBinD (m+4))).foldl execInstrBr t =
        (hybBinD (n+4)).foldl execInstrBr (((List.range n).flatMap (fun m => hybBinD (m+4))).foldl execInstrBr t) := by
      simp [List.range_succ, List.flatMap_append, List.foldl_append]
    intro u
    rw [show u = _ from shape]
    exact ⟨(r.trans r2).cast (by ring) (by ring), i2.cast_count (by ring), p2, x62, f2⟩


theorem cha_ptr (t : MachineState) (k C L Q B : Nat) (hk : (k = 2 ∧ C = 1472) ∨ (k = 1 ∧ C = 736))
    (hL : L = 8 ∨ L = 9)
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
    (xp : t.getReg .x10 = BitVec.ofNat 64 (368*Q)) (xb : t.getReg (baseR 7) = BitVec.ofNat 64 B) :
    let u := ([.SLLI .x28 .x10 (BitVec.ofNat 6 3), .ADD .x7 .x28 (baseR 7), .ADDI .x7 .x7 (BitVec.ofNat 12 A)] :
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
    (xp : t.getReg .x10 = BitVec.ofNat 64 (368*Q)) (xb : t.getReg (baseR 10) = BitVec.ofNat 64 B) :
    let u := ([.ADD .x7 .x10 (baseR 10)] : List Instr).foldl execInstrBr t
    u.getReg .x7 = BitVec.ofNat 64 (368*Q+B) ∧ (∀ r, r ≠ .x7 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · simp only [baseR] at xb; simp [u, execInstrBr, xp, xb, baseR]; rw [add_nat]
  · intro r a; simp [u, execInstrBr, Ne.symm a]

set_option maxHeartbeats 40000000 in
/-- Binary levels 7-10 (binary indices 3-6) through one dispatch on `x6 % 16`. -/
theorem cha_level (init : MachineState) (positions : Positions) (o : Nat)
    (present : o < positions.card) (card : positions.card ≤ LENGTH) (t : MachineState)
    (s : Nat) (hc : CodeAt s chaHead) (pc : t.pc = BitVec.ofNat 64 (4096+4*s))
    (x6 : t.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/(500*2^3))) (fixed : Fixed positions o t)
    (inv : Inv init t (wordSource positions) (90*o+62+4*3)) :
    ∃ u, Runs t u 48 51 ∧ Inv init u (wordSource positions) (90*o+62+4*(3+4)) ∧
      u.pc = BitVec.ofNat 64 (4096+4*596) ∧
      u.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/(500*2^(3+4))) ∧ Fixed positions o u := by
  let i := ordinalIndex positions o
  have hi : i < LENGTH := ordinal_index_lt positions o
  have hL : LENGTH = 16777216 := rfl
  have codes := hc
  rw [cha_d_split] at codes
  have headCode : CodeAt s chaHeadB := codes.left
  have restCode := codes.right
  rw [show chaHeadB.length = 3 from rfl] at restCode
  have dispCode := restCode.left
  have jalrCode := (restCode.right) 0 (by simp)
  simp only [List.length_cons, List.length_nil] at jalrCode
  let n := i/(500*2^3)
  have n_small : n < 2^40 := by
    have := Nat.div_le_self i (500*2^3); omega
  have tb := tb_val
  have pb := pb_val
  let h0 := chaHeadB.foldl execInstrBr t
  have run0 : Runs t h0 3 6 := (runs_pure _ _ t headCode pc rfl).cast rfl (by
    simp [chaHeadB, cost, instructionCycles])
  obtain ⟨r25, r6, rp, keep0⟩ := cha_head_regs t n n_small x6 fixed.x23
  have pc0 : h0.pc = BitVec.ofNat 64 (4096+4*(s+3)) := by
    rw [pure_pc _ _ rfl, pc, pc_offset]; rfl
  have f0 : Fixed positions o h0 := fixed.keep2 keep0
  let h1 := ([.SLLI .x7 .x25 8, .LUI .x28 (BitVec.ofNat 20 9), .ADD .x7 .x7 .x28] : List Instr).foldl execInstrBr h0
  have run1 : Runs h0 h1 3 3 := (runs_pure _ _ h0 dispCode pc0 rfl).cast rfl (by simp [cost, instructionCycles])
  have pc1 : h1.pc = BitVec.ofNat 64 (4096+4*(s+3+3)) := by
    rw [pure_pc _ _ rfl, pc0, pc_offset]; rfl
  let d := n%16
  have hd : d < 16 := Nat.mod_lt _ (by decide)
  obtain ⟨target, keep1⟩ := cha_dispatch h0 d hd r25
  have f1 : Fixed positions o h1 := f0.keep (fun r hr => keep1 r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  let h2 := execInstrBr h1 (.JALR .x0 .x7 0)
  have run2 : Runs h1 h2 1 1 := runs_jump h1 _ (s+3+3) (by simpa using jalrCode) pc1 rfl rfl
  have pc2 : h2.pc = BitVec.ofNat 64 (4096+4*chaStart d) := by
    show (execInstrBr h1 (.JALR .x0 .x7 0)).pc = _
    rw [jalr_zero, set_pc_pc]; exact target
  have k2 : ∀ r, h2.getReg r = h1.getReg r := by
    intro r; show (execInstrBr h1 (.JALR .x0 .x7 0)).getReg r = _; rw [jalr_zero]; simp
  have m2 : h2.mem = h1.mem := by show (execInstrBr h1 (.JALR .x0 .x7 0)).mem = _; rw [jalr_zero, set_pc_mem]
  have f2 : Fixed positions o h2 := f1.keep (fun r _ => k2 r)
  have xp2 : h2.getReg .x10 = BitVec.ofNat 64 (368*(n/16)) := by rw [k2, keep1 _ (by decide) (by decide), rp]
  have inv2 : Inv init h2 (wordSource positions) (90*o+62+4*3) := inv.of_mem (by rw [m2, pure_mem _ _ rfl, pure_mem _ _ rfl])
  have q_small : n/16 < 2^40 := by omega
  have bL (L : Nat) (hL : L < 11) (w0 : MachineState) (f : Fixed positions o w0) :
      w0.getReg (baseR L) = BitVec.ofNat 64 (pentaGroupBase L+40+trapdoorBase) := f.bases L hL
  have bnd (L : Nat) (hL : L < 22) : pentaGroupBase L+40+trapdoorBase < 2^41 := by
    have := base_bound L hL; rw [tb]; omega
  have count (m : Nat) (hm : m < 7) : i/(500*2^m)/2 < pentaCount (4+m+1) := by
    have c := div_lt_count i hi (4+(m+1))
    rw [place_value_bin (m+1) (by omega)] at c
    rwa [Nat.div_div_eq_div_mul, show 500*2^m*2 = 500*2^(m+1) by ring]
  have sib (L m : Nat) (hLm : L = 4+m) (hm : m < 7) (S src start : Nat)
      (cd : CodeAt start (hybFour .x7 src (496+32*m))) (hs : src+24 < 2048) (w0 : MachineState)
      (pcv : w0.pc = BitVec.ofNat 64 (4096+4*start)) (vx : w0.getReg .x7 = BitVec.ofNat 64 S)
      (v21 : w0.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(90*o)))
      (srcEq : S+src = trapdoorBase+pentaGroupSlotOffset L (i/(500*2^m)/2) (4-i/(500*2^m)%2))
      (gIn : i/(500*2^m)/2 < pentaCount (L+1)) (hL22 : L < 22)
      (invv : Inv init w0 (wordSource positions) (90*o+62+4*m)) :
      ∃ w, Runs w0 w 8 8 ∧ Inv init w (wordSource positions) (90*o+62+4*(m+1)) ∧
        w.pc = BitVec.ofNat 64 (4096+4*(start+8)) ∧ (∀ r, r ≠ .x31 → w.getReg r = w0.getReg r) := by
    have room := base_bound L hL22
    have al := group_aligned L (by omega)
    have gb : 368*(i/(500*2^m)/2)+368 ≤ 368*pentaCount (L+1) := by
      have := Nat.mul_le_mul_left 368 gIn; omega
    have slot : 4-i/(500*2^m)%2 < 5 := by omega
    obtain ⟨run, inv', pc', keep⟩ := four_run init (wordSource positions) start .x7 (by decide) (by decide)
      src (496+32*m) S (proofBase+8*(90*o)) (90*o+62+4*m) cd hs (by omega) w0 pcv vx v21 (by omega)
      (by rw [srcEq]; unfold pentaGroupSlotOffset; omega) (by rw [srcEq, tb]; omega)
      (by rw [srcEq, pb]; unfold pentaGroupSlotOffset; omega) (by rw [pb]; unfold MEMORY_BYTES; omega)
      (fun w hw => by rw [hLm] at srcEq; rw [word_source_bin positions o m w (by omega) hw, ← srcEq]; try omega)
      invv
    exact ⟨_, run, inv'.cast_count (by ring), pc', keep⟩
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := cha_codes d hd
  have dd : d = n%16 := rfl
  have e0 : i/(500*2^3) = n := rfl
  have e1 : i/(500*2^4) = n/2 := by
    show _ = i/(500*2^3)/2; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  have e2 : i/(500*2^5) = n/4 := by
    show _ = i/(500*2^3)/4; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  have e3 : i/(500*2^6) = n/8 := by
    show _ = i/(500*2^3)/8; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  have e4 : i/(500*2^(3+4)) = n/16 := by
    show _ = i/(500*2^3)/16; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  -- level 7 (binary 3)
  let p0 := ([.SLLI .x28 .x10 (BitVec.ofNat 6 3), .ADD .x7 .x28 (baseR 7), .ADDI .x7 .x7 (BitVec.ofNat 12 (1472*(d/2/4)))] : List Instr).foldl execInstrBr h2
  have rp0 : Runs h2 p0 3 3 := (runs_pure _ _ h2 c0 pc2 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p0, kp0⟩ := cha_ptrA h2 (n/16) _ (1472*(d/2/4)) q_small (bnd 7 (by decide)) (by omega) xp2 (bL 7 (by decide) h2 f2)
  have kq0 : ∀ r, r ≠ .x7 → r ≠ .x28 → p0.getReg r = h2.getReg r := kp0
  have pp0 : p0.pc = BitVec.ofNat 64 (4096+4*(chaStart d+3)) := by
    rw [pure_pc _ _ rfl, pc2, pc_offset]; congr 1
  have fp0 : Fixed positions o p0 := f2.keep (fun r hr => kq0 r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  obtain ⟨w0, rw0, iw0, pw0, kw0⟩ := sib 7 3 rfl (by decide) _ _ _ c1 (by omega) p0 pp0 x7p0 fp0.x21
    (by rw [e0, dd]; unfold pentaGroupSlotOffset; omega) (count 3 (by decide)) (by decide)
    ((inv2.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw0 : Fixed positions o w0 := fp0.keep (fun r hr => kw0 r (scratch_of_ne hr).2.2.2.2.2)
  have pv0 : w0.pc = BitVec.ofNat 64 (4096+4*(chaStart d+11)) := by
    rw [pw0, show chaStart d+3+8 = chaStart d+11 by omega]
  have xw0 : w0.getReg .x10 = BitVec.ofNat 64 (368*(n/16)) := by rw [kw0 _ (by decide), kq0 _ (by decide) (by decide), xp2]
  -- level 8 (binary 4)
  let p1 := ([.SLLI .x28 .x10 (BitVec.ofNat 6 2), .ADD .x7 .x28 (baseR 8)] : List Instr).foldl execInstrBr w0
  have rp1 : Runs w0 p1 2 2 := (runs_pure _ _ w0 c2 pv0 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p1, kp1⟩ := cha_ptr w0 2 1472 8 (n/16) _ (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) q_small (bnd 8 (by decide)) xw0 (bL 8 (by decide) w0 fw0)
  have kq1 : ∀ r, r ≠ .x7 → r ≠ .x28 → p1.getReg r = w0.getReg r := kp1
  have pp1 : p1.pc = BitVec.ofNat 64 (4096+4*(chaStart d+13)) := by
    rw [pure_pc _ _ rfl, pv0, pc_offset]; congr 1
  have fp1 : Fixed positions o p1 := fw0.keep (fun r hr => kq1 r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  obtain ⟨w1, rw1, iw1, pw1, kw1⟩ := sib 8 4 rfl (by decide) _ _ _ c3 (by omega) p1 pp1 x7p1 fp1.x21
    (by rw [e1, dd]; unfold pentaGroupSlotOffset; omega) (count 4 (by decide)) (by decide)
    ((iw0.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw1 : Fixed positions o w1 := fp1.keep (fun r hr => kw1 r (scratch_of_ne hr).2.2.2.2.2)
  have pv1 : w1.pc = BitVec.ofNat 64 (4096+4*(chaStart d+21)) := by
    rw [pw1, show chaStart d+13+8 = chaStart d+21 by omega]
  have xw1 : w1.getReg .x10 = BitVec.ofNat 64 (368*(n/16)) := by rw [kw1 _ (by decide), kq1 _ (by decide) (by decide), xw0]
  -- level 9 (binary 5)
  let p2 := ([.SLLI .x28 .x10 (BitVec.ofNat 6 1), .ADD .x7 .x28 (baseR 9)] : List Instr).foldl execInstrBr w1
  have rp2 : Runs w1 p2 2 2 := (runs_pure _ _ w1 c4 pv1 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p2, kp2⟩ := cha_ptr w1 1 736 9 (n/16) _ (Or.inr (⟨rfl, rfl⟩)) (Or.inr (rfl)) q_small (bnd 9 (by decide)) xw1 (bL 9 (by decide) w1 fw1)
  have kq2 : ∀ r, r ≠ .x7 → r ≠ .x28 → p2.getReg r = w1.getReg r := kp2
  have pp2 : p2.pc = BitVec.ofNat 64 (4096+4*(chaStart d+23)) := by
    rw [pure_pc _ _ rfl, pv1, pc_offset]; congr 1
  have fp2 : Fixed positions o p2 := fw1.keep (fun r hr => kq2 r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  obtain ⟨w2, rw2, iw2, pw2, kw2⟩ := sib 9 5 rfl (by decide) _ _ _ c5 (by omega) p2 pp2 x7p2 fp2.x21
    (by rw [e2, dd]; unfold pentaGroupSlotOffset; omega) (count 5 (by decide)) (by decide)
    ((iw1.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw2 : Fixed positions o w2 := fp2.keep (fun r hr => kw2 r (scratch_of_ne hr).2.2.2.2.2)
  have pv2 : w2.pc = BitVec.ofNat 64 (4096+4*(chaStart d+31)) := by
    rw [pw2, show chaStart d+23+8 = chaStart d+31 by omega]
  have xw2 : w2.getReg .x10 = BitVec.ofNat 64 (368*(n/16)) := by rw [kw2 _ (by decide), kq2 _ (by decide) (by decide), xw1]
  -- level 10 (binary 6)
  let p3 := ([.ADD .x7 .x10 (baseR 10)] : List Instr).foldl execInstrBr w2
  have rp3 : Runs w2 p3 1 1 := (runs_pure _ _ w2 c6 pv2 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p3, kp3⟩ := cha_ptr0 w2 (n/16) _ q_small (bnd 10 (by decide)) xw2 (bL 10 (by decide) w2 fw2)
  have pp3 : p3.pc = BitVec.ofNat 64 (4096+4*(chaStart d+32)) := by
    rw [pure_pc _ _ rfl, pv2, pc_offset]; congr 1
  have fp3 : Fixed positions o p3 := fw2.keep (fun r hr => kp3 r (scratch_of_ne hr).2.1)
  obtain ⟨w3, rw3, iw3, pw3, kw3⟩ := sib 10 6 rfl (by decide) _ _ _ c7 (by omega) p3 pp3 x7p3 fp3.x21
    (by rw [e3, dd]; unfold pentaGroupSlotOffset; omega) (count 6 (by decide)) (by decide)
    ((iw2.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw3 : Fixed positions o w3 := fp3.keep (fun r hr => kw3 r (scratch_of_ne hr).2.2.2.2.2)
  have pv3 : w3.pc = BitVec.ofNat 64 (4096+4*(chaStart d+40)) := by
    rw [pw3, show chaStart d+32+8 = chaStart d+40 by omega]
  -- the return jump
  let u := execInstrBr w3 (.JAL .x0 (backJump (chaStart d+40) 596))
  have run5 : Runs w3 u 1 1 := runs_jump w3 _ _ c8 pv3 rfl rfl
  have ku : ∀ r, u.getReg r = w3.getReg r := by intro r; show (execInstrBr w3 _).getReg r = _; rw [jal_zero]; simp
  have mu : u.mem = w3.mem := by show (execInstrBr w3 _).mem = _; rw [jal_zero, set_pc_mem]
  refine ⟨u, (run0.trans (run1.trans (run2.trans (rp0.trans (rw0.trans (rp1.trans (rw1.trans (rp2.trans (rw2.trans (rp3.trans (rw3.trans run5))))))))))).cast rfl rfl,
    ((iw3.of_mem mu).cast_count (by ring)), ?_, ?_, fw3.keep (fun r _ => ku r)⟩
  · show (execInstrBr w3 _).pc = _
    rw [jal_zero, set_pc_pc, pv3]
    exact cha_back d hd
  · rw [ku, kw3 _ (by decide), kp3 _ (by decide), kw2 _ (by decide), kq2 _ (by decide) (by decide), kw1 _ (by decide), kq1 _ (by decide) (by decide), kw0 _ (by decide), kq0 _ (by decide) (by decide), k2, keep1 _ (by decide) (by decide), r6, ← e4]

theorem qt_ptr (t : MachineState) (k C L Q B : Nat) (hk : (k = 2 ∧ C = 1472) ∨ (k = 1 ∧ C = 736))
    (hL : L = 4 ∨ L = 5)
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
    (xp : t.getReg .x10 = BitVec.ofNat 64 (368*Q)) (xb : t.getReg (baseR 6) = BitVec.ofNat 64 B) :
    let u := ([.ADD .x7 .x10 (baseR 6)] : List Instr).foldl execInstrBr t
    u.getReg .x7 = BitVec.ofNat 64 (368*Q+B) ∧ (∀ r, r ≠ .x7 → u.getReg r = t.getReg r) := by
  intro u
  constructor
  · simp only [baseR] at xb; simp [u, execInstrBr, xp, xb, baseR]; rw [add_nat]
  · intro r a; simp [u, execInstrBr, Ne.symm a]

theorem qt_qptr (t : MachineState) (Q B A : Nat) (hQ : Q < 2^40) (hB : B < 2^41) (hA : A < 2048)
    (xp : t.getReg .x10 = BitVec.ofNat 64 (368*Q)) (xb : t.getReg (baseR 3) = BitVec.ofNat 64 B) :
    let u := ([.SLLI .x28 .x10 (BitVec.ofNat 6 3), .ADD .x30 .x28 (baseR 3), .ADDI .x30 .x30 (BitVec.ofNat 12 A)] :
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
/-- The 4-ary level 3 and binary levels 4-6 through one dispatch on `x6 % 32`. -/
theorem qt_level (init : MachineState) (positions : Positions) (o : Nat)
    (present : o < positions.card) (card : positions.card ≤ LENGTH) (t : MachineState)
    (s : Nat) (hc : CodeAt s hybQuadD) (pc : t.pc = BitVec.ofNat 64 (4096+4*s))
    (x6 : t.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/125)) (fixed : Fixed positions o t)
    (inv : Inv init t (wordSource positions) (90*o+50)) :
    ∃ u, Runs t u 63 66 ∧ Inv init u (wordSource positions) (90*o+62+4*(0+3)) ∧
      (∃ s2, u.pc = BitVec.ofNat 64 (4096+4*s2) ∧ CodeAt s2 chaHead) ∧
      u.getReg .x6 = BitVec.ofNat 64 (ordinalIndex positions o/(500*2^(0+3))) ∧ Fixed positions o u := by
  let i := ordinalIndex positions o
  have hi : i < LENGTH := ordinal_index_lt positions o
  have hL : LENGTH = 16777216 := rfl
  have codes := hc
  rw [qt_d_split] at codes
  have headCode : CodeAt s qtHeadB := codes.left
  have restCode := codes.right
  rw [show qtHeadB.length = 3 from rfl] at restCode
  have dispCode := restCode.left
  have jalrCode := (restCode.right) 0 (by simp)
  simp only [List.length_cons, List.length_nil] at jalrCode
  let n4 := i/125
  let n := i/500
  have hn : n = n4/4 := by show i/500 = i/125/4; rw [Nat.div_div_eq_div_mul]; try norm_num
  have hq8 : n4/32 = n/8 := by rw [hn]; omega
  have n_small : n4 < 2^40 := by
    have := Nat.div_le_self i 125; omega
  have tb := tb_val
  have pb := pb_val
  let h0 := qtHeadB.foldl execInstrBr t
  have run0 : Runs t h0 3 6 := (runs_pure _ _ t headCode pc rfl).cast rfl (by
    simp [qtHeadB, cost, instructionCycles])
  obtain ⟨r25, r6, rp, keep0⟩ := qt_head_regs t n4 n_small x6 fixed.x23
  have pc0 : h0.pc = BitVec.ofNat 64 (4096+4*(s+3)) := by
    rw [pure_pc _ _ rfl, pc, pc_offset]; rfl
  have f0 : Fixed positions o h0 := fixed.keep2 keep0
  let h1 := ([.SLLI .x7 .x25 8, .LUI .x28 7, .ADD .x7 .x7 .x28] : List Instr).foldl execInstrBr h0
  have run1 : Runs h0 h1 3 3 := (runs_pure _ _ h0 dispCode pc0 rfl).cast rfl (by simp [cost, instructionCycles])
  have pc1 : h1.pc = BitVec.ofNat 64 (4096+4*(s+3+3)) := by
    rw [pure_pc _ _ rfl, pc0, pc_offset]; rfl
  let d := n4%32
  have hd : d < 32 := Nat.mod_lt _ (by decide)
  have dd : d = n4%32 := rfl
  obtain ⟨target, keep1⟩ := qt_dispatch h0 d hd r25
  have f1 : Fixed positions o h1 := f0.keep (fun r hr => keep1 r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  let h2 := execInstrBr h1 (.JALR .x0 .x7 0)
  have run2 : Runs h1 h2 1 1 := runs_jump h1 _ (s+3+3) (by simpa using jalrCode) pc1 rfl rfl
  have pc2 : h2.pc = BitVec.ofNat 64 (4096+4*qtStart d) := by
    show (execInstrBr h1 (.JALR .x0 .x7 0)).pc = _
    rw [jalr_zero, set_pc_pc]; exact target
  have k2 : ∀ r, h2.getReg r = h1.getReg r := by
    intro r; show (execInstrBr h1 (.JALR .x0 .x7 0)).getReg r = _; rw [jalr_zero]; simp
  have m2 : h2.mem = h1.mem := by show (execInstrBr h1 (.JALR .x0 .x7 0)).mem = _; rw [jalr_zero, set_pc_mem]
  have f2 : Fixed positions o h2 := f1.keep (fun r _ => k2 r)
  have xp2 : h2.getReg .x10 = BitVec.ofNat 64 (368*(n/8)) := by
    rw [k2, keep1 _ (by decide) (by decide), rp, hq8]
  have inv2 : Inv init h2 (wordSource positions) (90*o+50) := inv.of_mem (by rw [m2, pure_mem _ _ rfl, pure_mem _ _ rfl])
  have q_small : n/8 < 2^40 := by omega
  have bL (L : Nat) (hL : L < 11) (w0 : MachineState) (f : Fixed positions o w0) :
      w0.getReg (baseR L) = BitVec.ofNat 64 (pentaGroupBase L+40+trapdoorBase) := f.bases L hL
  have bnd (L : Nat) (hL : L < 22) : pentaGroupBase L+40+trapdoorBase < 2^41 := by
    have := base_bound L hL; rw [tb]; omega
  obtain ⟨cQ, cq0, cq1, cq2, c0, c1, c2, c3, c4, c5, c6⟩ := qt_codes d hd
  -- the 4-ary level 3
  have count4 := div_lt_count i hi 4
  rw [show placeValue 4 = 500 from rfl] at count4
  have g_eq : i/125/4 = i/500 := by rw [Nat.div_div_eq_div_mul]
  have qsib (j : Nat) (hj : j < 3) (S src start : Nat)
      (cd : CodeAt start (hybFour .x30 src (400+32*j))) (hs : src+24 < 2048) (w0 : MachineState)
      (pcv : w0.pc = BitVec.ofNat 64 (4096+4*start)) (vx : w0.getReg .x30 = BitVec.ofNat 64 S)
      (v21 : w0.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(90*o)))
      (srcEq : S+src = trapdoorBase+pentaGroupSlotOffset 3 (i/125/4) (1+(i/125%4+j+1)%4))
      (invv : Inv init w0 (wordSource positions) (90*o+50+4*j)) :
      ∃ w, Runs w0 w 8 8 ∧ Inv init w (wordSource positions) (90*o+50+4*(j+1)) ∧
        w.pc = BitVec.ofNat 64 (4096+4*(start+8)) ∧ (∀ r, r ≠ .x31 → w.getReg r = w0.getReg r) := by
    have room := base_bound 3 (by omega)
    have al := group_aligned 3 (by omega)
    have gLt : i/125/4+1 ≤ pentaCount 4 := by rw [g_eq]; exact count4
    have gb : 368*(i/125/4)+368 ≤ 368*pentaCount 4 := by
      have := Nat.mul_le_mul_left 368 gLt; omega
    have slot : (1+(i/125%4+j+1)%4) < 5 := by omega
    obtain ⟨run, inv', pc', keep⟩ := four_run init (wordSource positions) start .x30 (by decide) (by decide)
      src (400+32*j) S (proofBase+8*(90*o)) (90*o+50+4*j) cd hs (by omega) w0 pcv vx v21 (by omega)
      (by rw [srcEq]; unfold pentaGroupSlotOffset; omega) (by rw [srcEq, tb]; omega)
      (by rw [srcEq, pb]; unfold pentaGroupSlotOffset; omega) (by rw [pb]; unfold MEMORY_BYTES; omega)
      (fun w hw => by rw [word_source_quad positions o j w hj hw, ← srcEq]; try omega)
      invv
    exact ⟨_, run, inv'.cast_count (by ring), pc', keep⟩
  let hq := ([.SLLI .x28 .x10 (BitVec.ofNat 6 3), .ADD .x30 .x28 (baseR 3), .ADDI .x30 .x30 (BitVec.ofNat 12 (1472*(d/4/4)))] :
    List Instr).foldl execInstrBr h2
  have runq : Runs h2 hq 3 3 := (runs_pure _ _ h2 cQ pc2 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x30q, kq⟩ := qt_qptr h2 (n/8) _ (1472*(d/4/4)) q_small (bnd 3 (by decide)) (by omega) xp2 (bL 3 (by decide) h2 f2)
  have pcq : hq.pc = BitVec.ofNat 64 (4096+4*(qtStart d+3)) := by rw [pure_pc _ _ rfl, pc2, pc_offset]; rfl
  have fq : Fixed positions o hq := f2.keep (fun r hr => kq r (scratch_of_ne hr).2.2.2.2.1 (scratch_of_ne hr).2.2.2.1)
  have xpq : hq.getReg .x10 = BitVec.ofNat 64 (368*(n/8)) := by rw [kq _ (by decide) (by decide), xp2]
  have dq : d%4 = i/125%4 := by show n4%32%4 = n4%4; omega
  have g4 : i/125/4 = 8*(n/8)+d/4 := by rw [g_eq]; show n = _; rw [hn]; omega
  have qeq0 : 2944*(n/8)+(pentaGroupBase 3+40+trapdoorBase)+1472*(d/4/4)+(32+32*((d%4+1)%4)+368*(d/4%4)) =
      trapdoorBase+pentaGroupSlotOffset 3 (i/125/4) (1+(i/125%4+0+1)%4) := by
    rw [← dq, g4]; unfold pentaGroupSlotOffset; omega
  have qeq1 : 2944*(n/8)+(pentaGroupBase 3+40+trapdoorBase)+1472*(d/4/4)+(32+32*((d%4+2)%4)+368*(d/4%4)) =
      trapdoorBase+pentaGroupSlotOffset 3 (i/125/4) (1+(i/125%4+1+1)%4) := by
    rw [← dq, g4]; unfold pentaGroupSlotOffset; omega
  have qeq2 : 2944*(n/8)+(pentaGroupBase 3+40+trapdoorBase)+1472*(d/4/4)+(32+32*((d%4+3)%4)+368*(d/4%4)) =
      trapdoorBase+pentaGroupSlotOffset 3 (i/125/4) (1+(i/125%4+2+1)%4) := by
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
  obtain ⟨wq2, rq2, iq2, pq2, kq2⟩ := qsib 2 (by decide) _ _ _ cq2 (by omega) wq1 pq1' x30_1 x21_1
    qeq2 iq1
  have x30_2 : wq2.getReg .x30 = _ := (kq2 _ (by decide)).trans x30_1
  have x21_2 : wq2.getReg .x21 = _ := (kq2 _ (by decide)).trans x21_1
  have pq2' : wq2.pc = BitVec.ofNat 64 (4096+4*(qtStart d+27)) := by
    rw [pq2, show qtStart d+19+8 = qtStart d+27 by omega]
  have kqa : ∀ r, r ≠ .x31 → wq2.getReg r = hq.getReg r := fun r h => by rw [kq2 r h, kq1 r h, kq0 r h]
  have fq2 : Fixed positions o wq2 := fq.keep (fun r hr => kqa r (scratch_of_ne hr).2.2.2.2.2)
  have pvq : wq2.pc = BitVec.ofNat 64 (4096+4*(qtStart d+27)) := pq2'
  have xpq2 : wq2.getReg .x10 = BitVec.ofNat 64 (368*(n/8)) := by rw [kqa _ (by decide), xpq]
  have invq : Inv init wq2 (wordSource positions) (90*o+62+4*0) := iq2.cast_count (by ring)
  -- the binary levels
  have count (m : Nat) (hm : m < 7) : i/(500*2^m)/2 < pentaCount (4+m+1) := by
    have c := div_lt_count i hi (4+(m+1))
    rw [place_value_bin (m+1) (by omega)] at c
    rwa [Nat.div_div_eq_div_mul, show 500*2^m*2 = 500*2^(m+1) by ring]
  have sib (L m : Nat) (hLm : L = 4+m) (hm : m < 7) (S src start : Nat)
      (cd : CodeAt start (hybFour .x7 src (496+32*m))) (hs : src+24 < 2048) (w0 : MachineState)
      (pcv : w0.pc = BitVec.ofNat 64 (4096+4*start)) (vx : w0.getReg .x7 = BitVec.ofNat 64 S)
      (v21 : w0.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(90*o)))
      (srcEq : S+src = trapdoorBase+pentaGroupSlotOffset L (i/(500*2^m)/2) (4-i/(500*2^m)%2))
      (gIn : i/(500*2^m)/2 < pentaCount (L+1)) (hL22 : L < 22)
      (invv : Inv init w0 (wordSource positions) (90*o+62+4*m)) :
      ∃ w, Runs w0 w 8 8 ∧ Inv init w (wordSource positions) (90*o+62+4*(m+1)) ∧
        w.pc = BitVec.ofNat 64 (4096+4*(start+8)) ∧ (∀ r, r ≠ .x31 → w.getReg r = w0.getReg r) := by
    have room := base_bound L hL22
    have al := group_aligned L (by omega)
    have gb : 368*(i/(500*2^m)/2)+368 ≤ 368*pentaCount (L+1) := by
      have := Nat.mul_le_mul_left 368 gIn; omega
    have slot : 4-i/(500*2^m)%2 < 5 := by omega
    obtain ⟨run, inv', pc', keep⟩ := four_run init (wordSource positions) start .x7 (by decide) (by decide)
      src (496+32*m) S (proofBase+8*(90*o)) (90*o+62+4*m) cd hs (by omega) w0 pcv vx v21 (by omega)
      (by rw [srcEq]; unfold pentaGroupSlotOffset; omega) (by rw [srcEq, tb]; omega)
      (by rw [srcEq, pb]; unfold pentaGroupSlotOffset; omega) (by rw [pb]; unfold MEMORY_BYTES; omega)
      (fun w hw => by rw [hLm] at srcEq; rw [word_source_bin positions o m w (by omega) hw, ← srcEq]; try omega)
      invv
    exact ⟨_, run, inv'.cast_count (by ring), pc', keep⟩
  have de : d/4 = n%8 := by rw [hn]; omega
  have e0 : i/(500*2^0) = n := by show i/(500*1) = i/500; rfl
  have e1 : i/(500*2^1) = n/2 := by
    show _ = i/500/2; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  have e2 : i/(500*2^2) = n/4 := by
    show _ = i/500/4; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  have e3 : i/(500*2^(0+3)) = n/8 := by
    show _ = i/500/8; rw [Nat.div_div_eq_div_mul]; all_goals (congr 1; all_goals norm_num)
  -- level 4 (binary 0)
  let p0 := ([.SLLI .x28 .x10 (BitVec.ofNat 6 2), .ADD .x7 .x28 (baseR 4)] : List Instr).foldl execInstrBr wq2
  have rp0 : Runs wq2 p0 2 2 := (runs_pure _ _ wq2 c0 pvq rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p0, kp0⟩ := qt_ptr wq2 2 1472 4 (n/8) _ (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) q_small (bnd 4 (by decide)) xpq2 (bL 4 (by decide) wq2 fq2)
  have kq0' : ∀ r, r ≠ .x7 → r ≠ .x28 → p0.getReg r = wq2.getReg r := kp0
  have pp0 : p0.pc = BitVec.ofNat 64 (4096+4*(qtStart d+29)) := by
    rw [pure_pc _ _ rfl, pvq, pc_offset]; congr 1
  have fp0 : Fixed positions o p0 := fq2.keep (fun r hr => kq0' r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  obtain ⟨w0, rw0, iw0, pw0, kw0⟩ := sib 4 0 rfl (by decide) _ _ _ c1 (by omega) p0 pp0 x7p0 fp0.x21
    (by rw [e0]; unfold pentaGroupSlotOffset; omega) (count 0 (by decide)) (by decide)
    ((invq.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw0 : Fixed positions o w0 := fp0.keep (fun r hr => kw0 r (scratch_of_ne hr).2.2.2.2.2)
  have pv0 : w0.pc = BitVec.ofNat 64 (4096+4*(qtStart d+37)) := by
    rw [pw0, show qtStart d+29+8 = qtStart d+37 by omega]
  have xw0 : w0.getReg .x10 = BitVec.ofNat 64 (368*(n/8)) := by rw [kw0 _ (by decide), kq0' _ (by decide) (by decide), xpq2]
  -- level 5 (binary 1)
  let p1 := ([.SLLI .x28 .x10 (BitVec.ofNat 6 1), .ADD .x7 .x28 (baseR 5)] : List Instr).foldl execInstrBr w0
  have rp1 : Runs w0 p1 2 2 := (runs_pure _ _ w0 c2 pv0 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p1, kp1⟩ := qt_ptr w0 1 736 5 (n/8) _ (Or.inr ⟨rfl, rfl⟩) (Or.inr rfl) q_small (bnd 5 (by decide)) xw0 (bL 5 (by decide) w0 fw0)
  have kq1' : ∀ r, r ≠ .x7 → r ≠ .x28 → p1.getReg r = w0.getReg r := kp1
  have pp1 : p1.pc = BitVec.ofNat 64 (4096+4*(qtStart d+39)) := by
    rw [pure_pc _ _ rfl, pv0, pc_offset]; congr 1
  have fp1 : Fixed positions o p1 := fw0.keep (fun r hr => kq1' r (scratch_of_ne hr).2.1 (scratch_of_ne hr).2.2.2.1)
  obtain ⟨w1, rw1, iw1, pw1, kw1⟩ := sib 5 1 rfl (by decide) _ _ _ c3 (by omega) p1 pp1 x7p1 fp1.x21
    (by rw [e1]; unfold pentaGroupSlotOffset; omega) (count 1 (by decide)) (by decide)
    ((iw0.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw1 : Fixed positions o w1 := fp1.keep (fun r hr => kw1 r (scratch_of_ne hr).2.2.2.2.2)
  have pv1 : w1.pc = BitVec.ofNat 64 (4096+4*(qtStart d+47)) := by
    rw [pw1, show qtStart d+39+8 = qtStart d+47 by omega]
  have xw1 : w1.getReg .x10 = BitVec.ofNat 64 (368*(n/8)) := by rw [kw1 _ (by decide), kq1' _ (by decide) (by decide), xw0]
  -- level 6 (binary 2)
  let p2 := ([.ADD .x7 .x10 (baseR 6)] : List Instr).foldl execInstrBr w1
  have rp2 : Runs w1 p2 1 1 := (runs_pure _ _ w1 c4 pv1 rfl).cast rfl (by simp [cost, instructionCycles])
  obtain ⟨x7p2, kp2⟩ := qt_ptr0 w1 (n/8) _ q_small (bnd 6 (by decide)) xw1 (bL 6 (by decide) w1 fw1)
  have pp2 : p2.pc = BitVec.ofNat 64 (4096+4*(qtStart d+48)) := by
    rw [pure_pc _ _ rfl, pv1, pc_offset]; congr 1
  have fp2 : Fixed positions o p2 := fw1.keep (fun r hr => kp2 r (scratch_of_ne hr).2.1)
  obtain ⟨w2, rw2, iw2, pw2, kw2⟩ := sib 6 2 rfl (by decide) _ _ _ c5 (by omega) p2 pp2 x7p2 fp2.x21
    (by rw [e2]; unfold pentaGroupSlotOffset; omega) (count 2 (by decide)) (by decide)
    ((iw1.of_mem (pure_mem _ _ rfl)).cast_count (by ring))
  have fw2 : Fixed positions o w2 := fp2.keep (fun r hr => kw2 r (scratch_of_ne hr).2.2.2.2.2)
  have pv2 : w2.pc = BitVec.ofNat 64 (4096+4*(qtStart d+56)) := by
    rw [pw2, show qtStart d+48+8 = qtStart d+56 by omega]
  refine ⟨w2, (run0.trans (run1.trans (run2.trans (runq.trans (rq0.trans (rq1.trans (rq2.trans (rp0.trans (rw0.trans (rp1.trans (rw1.trans (rp2.trans rw2)))))))))))).cast rfl rfl, iw2.cast_count (by ring), ⟨_, pv2, c6⟩, ?_, fw2⟩
  rw [kw2 _ (by decide), kp2 _ (by decide), kw1 _ (by decide), kq1' _ (by decide) (by decide), kw0 _ (by decide), kq0' _ (by decide) (by decide), kqa _ (by decide), kq _ (by decide) (by decide), k2, keep1 _ (by decide) (by decide), r6, e3,
      hq8]

structure RecState (init : MachineState) (positions : Positions) (o : Nat) (state : MachineState) : Prop where
  fixed : Fixed positions o state
  pc : state.pc = BitVec.ofNat 64 (4096+4*(if o = positions.card then 599 else 552))
  inv : Inv init state (wordSource positions) (90*o)

def latchPure : List Instr := [.ADDI .x21 .x21 720, .ADDI .x8 .x8 8]

theorem latch_regs (t : MachineState) :
    (latchPure.foldl execInstrBr t).getReg .x21 = t.getReg .x21 + signExtend12 (BitVec.ofNat 12 720) ∧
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
    ∃ next, Runs state next 235 250 ∧ RecState (s.initialState .opening (td, positions)) positions (o+1) next := by
  let init := s.initialState .opening (td, positions)
  have card := card_le positions
  have hL : LENGTH = 16777216 := rfl
  have notLast : o ≠ positions.card := by omega
  have pc0 : state.pc = BitVec.ofNat 64 (4096+4*552) := by simpa [notLast] using at_.pc
  have loaded : state.getMem (BitVec.ofNat 64 (indicesBase+8*o)) = BitVec.ofNat 64 (ordinalIndex positions o) := by
    have ib : indicesBase = 6375350304 := rfl
    rw [at_.inv.input _ (by rw [ib, tb_val]; omega) (by rw [ib, pb_val]; omega)
      (by rw [ib]; omega), QOpening.input_index s layout td positions o present,
      ordinal_index positions o present]
  obtain ⟨r1, i1, p1, x61, f1⟩ := salt_part init positions o present state pc0 at_.fixed at_.inv loaded
  let t1 := hybSalt.foldl execInstrBr state
  obtain ⟨t2, r2, i2, ⟨st2, p2, hct2⟩, x62, f2⟩ := triple_level init positions o present card t1 (by simpa using p1)
    (by simpa using x61) f1 (by simpa using i1)
  obtain ⟨ttk, rtk, itk, ⟨stk, ptk, hctk⟩, xtk, ftk⟩ := qt_level init positions o present card t2 st2 hct2 p2
    (by simpa using x62) f2 (by simpa using i2)
  obtain ⟨t3, rcha, i3, p3, x63, f3⟩ := cha_level init positions o present card ttk stk hctk ptk
    (by simpa using xtk) ftk (by simpa using itk)
  have latchCode : CodeAt 596 latchPure := hyb_codes.2.2.2.2.2.1
  let t4 := latchPure.foldl execInstrBr t3
  have r4 : Runs t3 t4 2 2 := (runs_pure _ _ t3 latchCode (p3.trans (by decide)) rfl).cast rfl rfl
  have p4 : t4.pc = BitVec.ofNat 64 (4096+4*598) := by rw [pure_pc _ _ rfl, p3, pc_offset]; rfl
  obtain ⟨l21, l8, keep4⟩ := latch_regs t3
  have x21₄ : t4.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(90*(o+1))) := by
    rw [l21, f3.x21, sext_small 720 (by decide), add_nat]
    all_goals (apply congrArg (BitVec.ofNat 64); omega)
  have x8₄ : t4.getReg .x8 = BitVec.ofNat 64 (indicesBase+8*(o+1)) := by
    rw [l8, f3.x8, sext_small 8 (by decide), add_nat]
    all_goals (apply congrArg (BitVec.ofNat 64); omega)
  have mem4 : t4.mem = t3.mem := pure_mem _ _ rfl
  have branch := hyb_codes.2.2.2.2.2.2.1
  let next := execInstrBr t4 (.BNE .x8 .x18 8008)
  have r5 : Runs t4 next 1 1 := by
    intro fuel coins
    rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ _ (fetch_program _ 598 _ branch p4) rfl]
    rfl
  have shapeN : next = t4.setPC (if t4.getReg .x8 != t4.getReg .x18 then t4.pc + signExtend13 8008 else t4.pc + 4) :=
    bne_shape t4 _ _ _
  refine ⟨next, ((r1.trans ((Runs.zero _).trans ((Runs.zero _).trans (r2.trans (((rtk.trans rcha).trans r4)))))).trans r5).cast rfl rfl, ?_, ?_, ?_⟩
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
    exact (i3.cast_count (by ring) : Inv init t3 (wordSource positions) (90*(o+1))).of_mem (by rw [set_pc_mem, mem4])

theorem records_run (s : Submission) (layout : OpeningLayout s) (td : BitVec (8*s.sizes.trapdoor))
    (positions : Positions) : ∀ n o (state : MachineState), o+n = positions.card →
    RecState (s.initialState .opening (td, positions)) positions o state →
    ∃ final, Runs state final (235*n) (250*n) ∧
      RecState (s.initialState .opening (td, positions)) positions positions.card final := by
  intro n
  induction n with
  | zero => intro o state h at_; simp at h; subst h; exact ⟨state, Runs.zero state, at_⟩
  | succ n ih =>
    intro o state h at_
    obtain ⟨next, r, a⟩ := record_step s layout td positions o (by omega) state at_
    obtain ⟨final, r', a'⟩ := ih (o+1) _ (by omega) a
    exact ⟨final, (r.trans r').cast (by ring) (by ring), a'⟩

/-! ### The level-11 table and the exit -/

/-- Initial address of table doubleword `x < 1052`: doubleword `x % 4` of slot `x % 20 / 4` of
level-11 group `x / 20`. -/
def tableSource (x : Nat) : Nat := trapdoorBase+pentaGroupSlotOffset CAP_LEVEL (x/20) (x%20/4)+8*(x%4)

/-- Source of output doubleword `u`: the records, then the table. -/
def proofSource (positions : Positions) (u : Nat) : Nat :=
  if u < 90*positions.card then wordSource positions u else tableSource (u-90*positions.card)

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

theorem hyb_table_eq : hybTable = [.LUI .x30 (hybPage 11), .ADD .x30 .x30 .x9] ++ (List.replicate 4 hybGroup).flatten := rfl

theorem hyb_half_eq : hybHalf = hybSlots 3 ++ [.ADDI .x30 .x30 368, .ADDI .x21 .x21 96] := rfl

theorem table_bound : pentaGroupBase 11+40+368*53 ≤ 1728786760 := by decide

/-- Address of slot 0 of level-11 group 0. -/
def hybTableStart : Nat := pentaGroupBase 11+40+trapdoorBase

theorem hyb_table_start_value : hybTableStart = 5850767392 := rfl

theorem table_source_eq (x : Nat) : tableSource x = hybTableStart+368*(x/20)+8*(x%20) := by
  unfold tableSource hybTableStart pentaGroupSlotOffset CAP_LEVEL
  omega

/-- The first `n` slots of the group whose slot 0 is at `x30 = G`: output words `count … count + 4 n - 1`. -/
theorem slots_run (init : MachineState) (source : Nat → Nat) (start : Nat) :
    ∀ n ≤ 5, ∀ (G D count : Nat) (t : MachineState), CodeAt start (hybSlots n) →
    t.pc = BitVec.ofNat 64 (4096+4*start) →
    t.getReg .x30 = BitVec.ofNat 64 G → t.getReg .x21 = BitVec.ofNat 64 D →
    D = proofBase+8*count → G % 8 = 0 → trapdoorBase ≤ G → G+160 ≤ proofBase →
    proofBase+8*count+160 ≤ MEMORY_BYTES →
    (∀ w < 4*n, source (count+w) = G+8*w) → Inv init t source count →
    let u := (hybSlots n).foldl execInstrBr t
    Runs t u (8*n) (8*n) ∧ Inv init u source (count+4*n) ∧ u.pc = BitVec.ofNat 64 (4096+4*(start+8*n)) ∧
      ∀ r, r ≠ .x31 → u.getReg r = t.getReg r := by
  intro n
  induction n with
  | zero =>
    intro _ G D count t _ pc _ _ _ _ _ _ _ _ inv u
    rw [show u = t from rfl]
    exact ⟨Runs.zero t, by simpa using inv, by simpa using pc, fun _ _ => rfl⟩
  | succ n ih =>
    intro hn G D count t code pc x30 x21 target aligned low high fits named inv
    have codeA : CodeAt start (hybSlots n) := fun q h => by
      have hq : q < (hybSlots (n+1)).length := by
        rw [hyb_slots_succ, List.length_append]; omega
      rw [code q hq, hyb_slots_succ, List.getElem?_append_left h]
    have codeB : CodeAt (start+8*n) (hybFour .x30 (32*n) (32*n)) := fun q h => by
      have hq : 8*n+q < (hybSlots (n+1)).length := by
        rw [hyb_slots_succ, List.length_append, hyb_slots_length]; omega
      have := code (8*n+q) hq
      rw [show start+(8*n+q) = start+8*n+q by omega] at this
      rw [this, hyb_slots_succ, List.getElem?_append_right (by rw [hyb_slots_length]; omega),
        hyb_slots_length, show 8*n+q-8*n = q by omega]
    obtain ⟨r1, i1, p1, k1⟩ := ih (by omega) G D count t codeA pc x30 x21 target aligned low high fits
      (fun w hw => named w (by omega)) inv
    let v := (hybSlots n).foldl execInstrBr t
    obtain ⟨r2, i2, p2, k2⟩ := four_run init source (start+8*n) .x30 (by decide) (by decide) (32*n) (32*n)
      G D (count+4*n) codeB (by omega) (by omega) v p1 ((k1 _ (by decide)).trans x30)
      ((k1 _ (by decide)).trans x21) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun w hw => by rw [show count+4*n+w = count+(4*n+w) by omega, named _ (by omega)]; omega) i1
    have shape : (hybSlots (n+1)).foldl execInstrBr t = (hybFour .x30 (32*n) (32*n)).foldl execInstrBr v := by
      rw [hyb_slots_succ, List.foldl_append]
    intro u
    rw [show u = _ from shape]
    refine ⟨(r1.trans r2).cast (by ring) (by ring), i2.cast_count (by ring), ?_, ?_⟩
    · rw [p2]; exact congrArg (BitVec.ofNat 64) (by omega)
    · intro r h; rw [k2 r h, k1 r h]

set_option maxHeartbeats 4000000 in
theorem groups_run (init : MachineState) (positions : Positions) (card : positions.card ≤ LENGTH) :
    ∀ n ≤ 4, ∀ t : MachineState,
    t.pc = BitVec.ofNat 64 (4096+4*857) →
    t.getReg .x30 = BitVec.ofNat 64 hybTableStart →
    t.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(90*positions.card)) →
    Inv init t (proofSource positions) (90*positions.card) →
    let u := (List.replicate n hybGroup).flatten.foldl execInstrBr t
    Runs t u (42*n) (42*n) ∧ Inv init u (proofSource positions) (90*positions.card+20*n) ∧
      u.pc = BitVec.ofNat 64 (4096+4*(857+42*n)) ∧
      u.getReg .x21 = BitVec.ofNat 64 (proofBase+8*(90*positions.card+20*n)) ∧
      u.getReg .x30 = BitVec.ofNat 64 (hybTableStart+368*n) ∧
      (∀ r, r ≠ .x21 → r ≠ .x30 → r ≠ .x31 → u.getReg r = t.getReg r) := by
  have hL : LENGTH = 16777216 := rfl
  have tb := tb_val
  have pb := pb_val
  have ts := hyb_table_start_value
  intro n
  induction n with
  | zero =>
    intro _ t pc x30 x21 inv
    exact ⟨Runs.zero t, by simpa using inv, by simpa using pc, by simpa using x21, by simpa using x30,
      fun _ _ _ _ => rfl⟩
  | succ n ih =>
    intro hn t pc x30 x21 inv
    obtain ⟨r, i', p', d', s', k'⟩ := ih (by omega) t pc x30 x21 inv
    let v := (List.replicate n hybGroup).flatten.foldl execInstrBr t
    have gcode := (hyb_codes.2.2.2.2.2.2.2.2.1) n (by omega)
    rw [hyb_group_eq] at gcode
    have c1 : CodeAt (857+42*n) (hybSlots 5) := fun q h => by
      have := gcode q (by rw [List.length_append]; omega)
      rw [this, List.getElem?_append_left h]
    have c3 : CodeAt (857+42*n+40) [.ADDI .x30 .x30 368, .ADDI .x21 .x21 160] := fun q h => by
      have hq : q < 2 := by simpa using h
      have := gcode (40+q) (by rw [List.length_append, hyb_slots_length]; simp; omega)
      rw [show 857+42*n+(40+q) = 857+42*n+40+q by omega] at this
      rw [this, List.getElem?_append_right (by rw [hyb_slots_length]; omega), hyb_slots_length,
        show 40+q-8*5 = q by omega]
    obtain ⟨r1, i1, p1, k1⟩ := slots_run init (proofSource positions) (857+42*n) 5 le_rfl
      (hybTableStart+368*n) (proofBase+8*(90*positions.card+20*n)) (90*positions.card+20*n) v
      c1 p' s' d' rfl (by rw [ts]; omega) (by rw [ts, tb]; omega) (by rw [ts, pb]; omega)
      (by rw [pb]; unfold MEMORY_BYTES; omega)
      (fun w hw => by
        unfold proofSource
        rw [if_neg (by omega), table_source_eq]
        rw [show 90*positions.card+20*n+w-90*positions.card = 20*n+w by omega,
          show (20*n+w)/20 = n by omega, show (20*n+w)%20 = w by omega]) i'
    let v1 := (hybSlots 5).foldl execInstrBr v
    let v3 := ([.ADDI .x30 .x30 368, .ADDI .x21 .x21 160] : List Instr).foldl execInstrBr v1
    have r3 : Runs v1 v3 2 2 := (runs_pure _ _ v1 c3 (p1.trans (congrArg (BitVec.ofNat 64) (by omega))) rfl).cast rfl rfl
    have shape : (List.replicate (n+1) hybGroup).flatten.foldl execInstrBr t = v3 := by
      simp only [v3, v1, v, List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.foldl_append, hyb_group_eq]
    have a21 : v3.getReg .x21 = v1.getReg .x21 + signExtend12 (BitVec.ofNat 12 160) := by
      simp [v3, execInstrBr]
    have a30 : v3.getReg .x30 = v1.getReg .x30 + signExtend12 (BitVec.ofNat 12 368) := by
      simp [v3, execInstrBr]
    have a_ : ∀ q, q ≠ .x21 → q ≠ .x30 → v3.getReg q = v1.getReg q := by
      intro q a b; simp [v3, execInstrBr, Ne.symm a, Ne.symm b]
    intro u
    rw [show u = v3 from shape]
    refine ⟨((r.trans r1).trans r3).cast (by ring) (by ring), ?_, ?_, ?_, ?_, ?_⟩
    · exact (i1.of_mem (pure_mem _ _ rfl)).cast_count (by ring)
    · rw [pure_pc _ _ rfl, p1, pc_offset]; exact congrArg (BitVec.ofNat 64) (by simp; omega)
    · rw [a21, k1 .x21 (by decide), d', sext_small 160 (by decide), add_nat]
      all_goals (apply congrArg (BitVec.ofNat 64); omega)
    · rw [a30, k1 .x30 (by decide), s', sext_small 368 (by decide), add_nat]
      all_goals (apply congrArg (BitVec.ofNat 64); omega)
    · intro q a b c
      rw [a_ q a b, k1 q c, k' q a b c]


end TwoPermutationPrototype.QuadOpening
