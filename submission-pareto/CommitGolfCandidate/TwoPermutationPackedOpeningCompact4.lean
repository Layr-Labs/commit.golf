import CommitGolfCandidate.TwoPermutationPackedOpeningChunkCore
import CommitGolfCandidate.TwoPermutationPackedOpeningSiblingRun
import CommitGolfCandidate.TwoPermutationPackedOpeningFieldOps

/-! The compact record run. A four-way dispatch on the record base modulo 8 enters one of four
straight-line blocks appended to the opening image; each copies the nonce and all sixteen lower
siblings of a record with chunks as wide as that class's alignment allows. For each level it computes the sibling address (`XORI`,
`SLLI`, `ADD`), copies the field with aligned load/store chunks whose stores are displaced by the
field's record offset from the fixed record base in `x21`, and halves the node (`SRLI`). After
the last level it advances `x21` to the next record and jumps to the original record tail. -/
namespace TwoPermutationPrototype.PackedOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open TwoPermutationPrototype.Packed
open CommitGolfCandidate.ProjectedHalfword (copyLoopMemory copyLoopMemory_congr advance)
open Opening (lowerNode trapdoorBase proofBase)
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-! ### Chunks with a displaced store -/

/-- Loads at `o` from `x7`, stores at `d+o` to `x21`. -/
def chunkInstrsD (d : Nat) : Nat → List Width → List Instr
  | _, [] => []
  | o, w :: ws => chunkLoad w o :: chunkStore w (d+o) :: chunkInstrsD d (o + w.bytes) ws

def chunkStepD (d : Nat) (w : Width) (o : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr s (chunkLoad w o)) (chunkStore w (d+o))

def chunkRunD (d : Nat) : Nat → List Width → MachineState → MachineState
  | _, [], s => s
  | o, w :: ws, s => chunkRunD d (o + w.bytes) ws (chunkStepD d w o s)

theorem chunksD_length (d o : Nat) (ws : List Width) : (chunkInstrsD d o ws).length = 2 * ws.length := by
  induction ws generalizing o with
  | nil => rfl
  | cons w ws ih => simp only [chunkInstrsD, List.length_cons, ih]; omega

private theorem reg_setMem (s : MachineState) (a v : Word) (r : Reg) : (s.setMem a v).getReg r = s.getReg r := by
  cases r <;> rfl
private theorem reg_setWord32 (s : MachineState) (a : Word) (v : BitVec 32) (r : Reg) :
    (s.setWord32 a v).getReg r = s.getReg r := by cases r <;> rfl
private theorem reg_setHalfword (s : MachineState) (a : Word) (v : BitVec 16) (r : Reg) :
    (s.setHalfword a v).getReg r = s.getReg r := by cases r <;> rfl

theorem chunkD_register (d : Nat) (w : Width) (o : Nat) (s : MachineState) (r : Reg) (keep : r ≠ .x31) :
    (chunkStepD d w o s).getReg r = s.getReg r := by
  cases w <;>
  simp only [chunkStepD, chunkLoad, chunkStore, execInstrBr, MachineState.getReg_setPC,
    reg_setMem, reg_setWord32, reg_setHalfword, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm keep)]

theorem chunkD_pc (d : Nat) (w : Width) (o : Nat) (s : MachineState) : (chunkStepD d w o s).pc = s.pc + 4 + 4 := by
  cases w <;> (simp only [chunkStepD, chunkLoad, chunkStore, execInstrBr]; rfl)

theorem sign_small (o : Nat) (bounded : o < 2048) :
    signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 o := by
  unfold signExtend12
  have msb : (BitVec.ofNat 12 o).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_le]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false msb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem setReg_x0 (s : MachineState) (v : Word) : s.setReg .x0 v = s := rfl

@[local simp] private theorem pc_setPC' (s : MachineState) (v : Word) : (s.setPC v).pc = v := rfl

@[local simp] private theorem pc_setReg' (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).pc = s.pc := by
  cases r <;> rfl

theorem pc_step (base k : Nat) (small : base + k < 2^64) :
    BitVec.ofNat 64 base + BitVec.ofNat 64 k = BitVec.ofNat 64 (base + k) := (BitVec.ofNat_add base k).symm

theorem compact_field_outside {before after : MachineState} {source dest size : Nat}
    (copy : ByteCopy before after source dest size) (address : Nat)
    (fit : address < 2^64) (endFit : dest+size ≤ 2^64)
    (outside : address < dest ∨ dest+size ≤ address) :
    after.getByte (BitVec.ofNat 64 address) = before.getByte (BitVec.ofNat 64 address) := by
  apply copy.frame
  intro i inside equal
  have same := Opening.nat_address_injective fit (by omega) equal
  omega

theorem compact_destination_mono (ordinal : Nat) : Monotone (siblingDestination ordinal) := by
  apply monotone_nat_of_le_succ
  intro level
  unfold siblingDestination
  rw [sibling_offset_next]
  omega

private theorem trunc_zext16 (v : BitVec 16) : (v.zeroExtend 64).truncate 16 = v := by
  ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]

/-- The memory effect of one displaced chunk: a halfword run from `src+o` to `base+d+o`. -/
theorem chunkD_memory (d : Nat) (w : Width) (o : Nat) (s : MachineState) (src base : Nat)
    (sreg : s.getReg .x7 = BitVec.ofNat 64 src) (dreg : s.getReg .x21 = BitVec.ofNat 64 base)
    (small : d + o < 2048) (sa : (src+o) % w.bytes = 0) (da : (base+d+o) % w.bytes = 0)
    (far : src + o + 8 ≤ base + d + o) (fit : base + d + o + 8 < 2^64) :
    (chunkStepD d w o s).mem =
      (copyLoopMemory false (w.bytes/2) s (BitVec.ofNat 64 (src+o)) (BitVec.ofNat 64 (base+d+o))).mem := by
  have signS := sign_small o (by omega)
  have signD := sign_small (d+o) small
  have sAddr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 (src+o) := by
    rw [sreg, signS, ← BitVec.ofNat_add]
  have dAddr (t : MachineState) (same : t.getReg .x21 = s.getReg .x21) :
      t.getReg .x21 + signExtend12 (BitVec.ofNat 12 (d+o)) = BitVec.ofNat 64 (base+d+o) := by
    rw [same, dreg, signD, ← BitVec.ofNat_add, Nat.add_assoc]
  cases w with
  | h =>
    simp only [chunkStepD, chunkLoad, chunkStore, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x21),
      MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0), sAddr, dAddr s rfl, trunc_zext16,
      mem_setPC', Width.bytes, copyLoopMemory]
    unfold MachineState.setHalfword MachineState.setMem MachineState.getMem
    simp only [mem_setReg]
    rfl
  | w =>
    simp only [Width.bytes] at sa da ⊢
    have loop := word_loop_halves 1 s (src+o) (base+d+o) sa da (by omega) (by omega)
    simp only [wordLoopMemory] at loop
    rw [show 4/2 = 2*1 by rfl, ← loop]
    simp only [chunkStepD, chunkLoad, chunkStore, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x21),
      MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0), sAddr, dAddr s rfl, trunc_sext,
      mem_setPC']
    unfold MachineState.setWord32 MachineState.setMem MachineState.getMem
    simp only [mem_setPC', mem_setReg]
  | d =>
    simp only [Width.bytes] at sa da ⊢
    rw [show 8/2 = 4 by rfl, dword_as_halves s (src+o) (base+d+o) (by omega) (by omega) sa da (by omega)]
    simp only [chunkStepD, chunkLoad, chunkStore, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x21),
      MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0), sAddr, dAddr s rfl,
      mem_setPC']
    unfold MachineState.setMem MachineState.getMem
    simp only [mem_setPC', mem_setReg]

theorem chunksD_register (d o : Nat) (ws : List Width) (s : MachineState) (r : Reg) (keep : r ≠ .x31) :
    (chunkRunD d o ws s).getReg r = s.getReg r := by
  induction ws generalizing o s with
  | nil => rfl
  | cons w ws ih => rw [chunkRunD, ih, chunkD_register _ _ _ _ r keep]

theorem chunksD_pc (d o : Nat) (ws : List Width) (s : MachineState) :
    (chunkRunD d o ws s).pc = s.pc + BitVec.ofNat 64 (8*ws.length) := by
  induction ws generalizing o s with
  | nil => simp [chunkRunD]
  | cons w ws ih =>
    rw [chunkRunD, ih, chunkD_pc]
    simp only [List.length_cons]
    rw [show 8*(ws.length+1) = 8 + 8*ws.length by omega, BitVec.ofNat_add (n := 64) 8, BitVec.add_assoc,
      BitVec.add_assoc, ← BitVec.add_assoc 4]
    rfl

theorem chunksD_memory (d o : Nat) (ws : List Width) (s : MachineState) (src base align : Nat)
    (sreg : s.getReg .x7 = BitVec.ofNat 64 src) (dreg : s.getReg .x21 = BitVec.ofNat 64 base)
    (aligned : ChunksAligned align o ws) (s8 : src % 8 = 0) (da : (base+d) % align = 0)
    (small : d + o + chunkBytes ws ≤ 2048) (far : src + 8 ≤ base + d)
    (fit : base + d + o + chunkBytes ws + 8 < 2^64) :
    (chunkRunD d o ws s).mem =
      (copyLoopMemory false (halves ws) s (BitVec.ofNat 64 (src+o)) (BitVec.ofNat 64 (base+d+o))).mem := by
  induction ws generalizing o s with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨oa, wa, rest⟩ := aligned
    have wb : w.bytes ≤ 8 ∧ 8 % w.bytes = 0 ∧ 0 < w.bytes := by cases w <;> decide
    simp only [chunkBytes] at small fit
    rw [chunkRunD, ih (o + w.bytes) (chunkStepD d w o s) ((chunkD_register _ _ _ _ _ (by decide)).trans sreg)
      ((chunkD_register _ _ _ _ _ (by decide)).trans dreg) rest (by omega) (by omega)]
    rw [halves, copyLoop_append, show src + o + 2*(w.bytes/2) = src + (o + w.bytes) by cases w <;> rfl,
      show base + d + o + 2*(w.bytes/2) = base + d + (o + w.bytes) by cases w <;> rfl]
    apply copyLoopMemory_congr
    apply chunkD_memory d w o s src base sreg dreg (by cases w <;> simp [Width.bytes] at * <;> omega)
    · have : src % w.bytes = 0 := by
        rcases wb with ⟨_, e, _⟩
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero e) (Nat.dvd_of_mod_eq_zero s8))
      cases w <;> simp only [Width.bytes] at oa this ⊢ <;> omega
    · have : (base+d) % w.bytes = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero wa) (Nat.dvd_of_mod_eq_zero da))
      cases w <;> simp only [Width.bytes] at oa this ⊢ <;> omega
    · omega
    · cases w <;> simp [Width.bytes] at * <;> omega

/-! ### Fetching from the appended block -/

theorem compact_fetch (state : MachineState) (index : Nat) (instruction : Instr)
    (bounded : index < 16384) (pc : state.pc = BitVec.ofNat 64 (4096+4*index))
    (decoded : (openingImage.code[index]?).bind Opening.decodeBase = some instruction) :
    fetch openingImage state = some (.base instruction) := by
  have current : state.pc.toNat = 4096+4*index := by
    rw [pc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    omega
  rw [fetch, current, ite_eq_left (by omega), show (4096+4*index-4096)/4=index by omega]
  cases code : openingImage.code[index]? with
  | none => simp [code] at decoded
  | some word =>
    simp [code, Opening.decodeBase] at decoded
    cases dec : decodeInstruction word with
    | none => simp [dec] at decoded
    | some result =>
      cases result with
      | base inst =>
        simp [dec] at decoded
        simpa [decoded] using dec
      | word op rd rs₁ rs₂ => simp [dec] at decoded
      | sraiw rd rs sh => simp [dec] at decoded

private theorem valid_of (a b : Nat) (aligned : a % b = 0) (bound : a + b ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) b = true := by
  have limit : MEMORY_BYTES < 2^64 := by decide
  simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2^64),
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨bound, aligned⟩

theorem chunkD_run (d : Nat) (w : Width) (o : Nat) (start : Nat) (s : MachineState) (src base : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*start)) (inside : start + 1 < 16384)
    (code : CodeAt start [chunkLoad w o, chunkStore w (d+o)])
    (sreg : s.getReg .x7 = BitVec.ofNat 64 src) (dreg : s.getReg .x21 = BitVec.ofNat 64 base)
    (small : d + o < 2048) (sa : (src+o) % w.bytes = 0) (da : (base+d+o) % w.bytes = 0)
    (sfit : src + o + w.bytes ≤ MEMORY_BYTES) (dfit : base + d + o + w.bytes ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (chunkStepD d w o s) 2 := by
  have signS := sign_small o (by omega)
  have signD := sign_small (d+o) small
  have sAddr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 (src+o) := by
    rw [sreg, signS, ← BitVec.ofNat_add]
  let l := execInstrBr s (chunkLoad w o)
  have lreg : l.getReg .x21 = s.getReg .x21 := by
    cases w <;> simp only [l, chunkLoad, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x21)]
  have dAddr : l.getReg .x21 + signExtend12 (BitVec.ofNat 12 (d+o)) = BitVec.ofNat 64 (base+d+o) := by
    rw [lreg, dreg, signD, ← BitVec.ofNat_add, Nat.add_assoc]
  have lpc : l.pc = BitVec.ofNat 64 (4096+4*(start+1)) := by
    have : l.pc = s.pc + 4 := by cases w <;> (simp only [l, chunkLoad, execInstrBr]; rfl)
    rw [this, pc]; bv_omega
  have f0 := compact_fetch s start (chunkLoad w o) (by omega) pc (by simpa using code ⟨0, by simp⟩)
  have f1 := compact_fetch l (start+1) (chunkStore w (d+o)) inside lpc (by simpa using code ⟨1, by simp⟩)
  have v0 : ordinaryStep s (.base (chunkLoad w o)) = some l := by
    have valid := valid_of (src+o) w.bytes sa (by omega)
    cases w <;> simp only [ordinaryStep, memoryArgumentsValid, memAccess, chunkLoad, sAddr, Width.bytes] at valid ⊢ <;>
      simp only [valid, ite_true, l, chunkLoad]
  have v1 : ordinaryStep l (.base (chunkStore w (d+o))) = some (chunkStepD d w o s) := by
    have valid := valid_of (base+d+o) w.bytes da (by omega)
    cases w <;> simp only [ordinaryStep, memoryArgumentsValid, memAccess, chunkStore, dAddr, Width.bytes] at valid ⊢ <;>
      simp only [valid, ite_true, chunkStepD, l, chunkStore]
  have c0 : instructionCycles (.base (chunkLoad w o)) = 1 := by cases w <;> rfl
  have c1 : instructionCycles (.base (chunkStore w (d+o))) = 1 := by cases w <;> rfl
  intro fuel coins
  rw [show 2 + fuel = (fuel+1)+1 by omega, execute_ordinary_step _ _ _ _ _ _ f0 v0,
    execute_ordinary_step _ _ _ _ _ _ f1 v1, c0, c1]
  simp only [bind_assoc, pure_bind, Execution.charge, Nat.zero_add, ← Nat.add_assoc]

theorem chunksD_run (d o : Nat) (ws : List Width) (start : Nat) (s : MachineState) (src base align : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*start)) (inside : start + 2*ws.length < 16384)
    (code : CodeAt start (chunkInstrsD d o ws))
    (sreg : s.getReg .x7 = BitVec.ofNat 64 src) (dreg : s.getReg .x21 = BitVec.ofNat 64 base)
    (aligned : ChunksAligned align o ws) (s8 : src % 8 = 0) (da : (base+d) % align = 0)
    (small : d + o + chunkBytes ws ≤ 2048)
    (sfit : src + o + chunkBytes ws ≤ MEMORY_BYTES) (dfit : base + d + o + chunkBytes ws ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (chunkRunD d o ws s) (2*ws.length) := by
  induction ws generalizing o s start with
  | nil => intro fuel coins; simp [chunkRunD, Execution.charge]
  | cons w ws ih =>
    obtain ⟨oa, wa, rest⟩ := aligned
    have wb : 8 % w.bytes = 0 := by cases w <;> decide
    simp only [chunkBytes] at small sfit dfit
    simp only [List.length_cons] at inside
    have headCode : CodeAt start [chunkLoad w o, chunkStore w (d+o)] := by
      intro i
      have := code ⟨i.val, by simp [chunkInstrsD, chunksD_length]; omega⟩
      fin_cases i <;> simpa [chunkInstrsD] using this
    have tailCode : CodeAt (start+2) (chunkInstrsD d (o + w.bytes) ws) := by
      intro i
      have := code ⟨i.val+2, by
        have h : i.val < 2 * ws.length := (chunksD_length d _ ws) ▸ i.isLt
        simp only [chunkInstrsD, List.length_cons, chunksD_length]; omega⟩
      simpa [chunkInstrsD, Nat.add_assoc, Nat.add_comm 2] using this
    have sa : (src+o) % w.bytes = 0 := by
      have : src % w.bytes = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero wb) (Nat.dvd_of_mod_eq_zero s8))
      cases w <;> simp only [Width.bytes] at oa this ⊢ <;> omega
    have dA : (base+d+o) % w.bytes = 0 := by
      have : (base+d) % w.bytes = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero wa) (Nat.dvd_of_mod_eq_zero da))
      cases w <;> simp only [Width.bytes] at oa this ⊢ <;> omega
    have pos : 0 < w.bytes := by cases w <;> decide
    have head := chunkD_run d w o start s src base pc (by omega) headCode sreg dreg (by omega) sa dA (by omega) (by omega)
    have npc : (chunkStepD d w o s).pc = BitVec.ofNat 64 (4096+4*(start+2)) := by
      rw [chunkD_pc, pc]; bv_omega
    have tail := ih (o + w.bytes) (start+2) (chunkStepD d w o s) npc (by omega) tailCode
      ((chunkD_register _ _ _ _ _ (by decide)).trans sreg) ((chunkD_register _ _ _ _ _ (by decide)).trans dreg)
      rest (by omega) (by omega) (by omega)
    rw [chunkRunD, List.length_cons, show 2*(ws.length+1) = 2 + 2*ws.length by omega]
    exact head.next tail

/-! ### Tables (generated) -/

def dispatchBase : Nat := 4465

def compactBase (c : Fin 4) : Nat :=
  match c.val with
  | 0 => 4475
  | 1 => 4770
  | 2 => 5129
  | _ => 5460

def nonceWs (c : Fin 4) : List Width :=
  match c.val with
  | 0 => [.d, .d]
  | 1 => [.h, .h, .h, .h, .h, .h, .h, .h]
  | 2 => [.w, .w, .w, .w]
  | _ => [.h, .h, .h, .h, .h, .h, .h, .h]

def nonceAlign (c : Fin 4) : Nat :=
  match c.val with
  | 0 => 8
  | 1 => 2
  | 2 => 4
  | _ => 2

def entryWord (c : Fin 4) : Nat :=
  match c.val with
  | 0 => 4479
  | 1 => 4786
  | 2 => 5137
  | _ => 5476

/-- The field program of each class and level (checked by `compact_ops_facts`). -/
def compactOps (c : Fin 4) (level : Nat) : List FieldOps.FOp :=
  match c.val, level with
  | 0, 0 => [.ld .x31 0, .sd .x31 0, .ld .x31 8, .sd .x31 8, .ld .x31 16, .sd .x31 16, .ld .x31 24, .sd .x31 24]
  | 0, 1 => [.ld .x31 0, .sd .x31 0, .ld .x31 8, .sd .x31 8, .ld .x31 16, .sd .x31 16, .ld .x31 24, .sd .x31 24]
  | 0, 2 => [.ld .x31 0, .sd .x31 0, .ld .x31 8, .sd .x31 8, .ld .x31 16, .sd .x31 16, .ld .x31 24, .sd .x31 24]
  | 0, 3 => [.ld .x31 0, .sd .x31 0, .ld .x31 8, .sd .x31 8, .ld .x31 16, .sd .x31 16, .ld .x31 24, .sd .x31 24]
  | 0, 4 => [.ld .x31 0, .sd .x31 0, .ld .x31 8, .sd .x31 8, .ld .x31 16, .sd .x31 16, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 0, 5 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .ld .x1 8, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 2, .srli .x31 .x1 2, .ld .x1 16, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 10, .srli .x31 .x1 2, .ld .x1 24, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 18, .srli .x31 .x1 2, .sw .x31 26]
  | 0, 6 => [.ld .x31 0, .sw .x31 0, .srli .x31 .x31 4, .sw .x31 4, .ld .x31 8, .sw .x31 8, .srli .x31 .x31 4, .sw .x31 12, .ld .x31 16, .sw .x31 16, .srli .x31 .x31 4, .sw .x31 20, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 0, 7 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .sw .x31 2, .srli .x31 .x31 4, .ld .x1 8, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 6, .srli .x31 .x1 6, .ld .x1 16, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 14, .srli .x31 .x1 6, .ld .x1 24, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 22]
  | 0, 8 => [.ld .x31 0, .sd .x31 0, .ld .x31 8, .sd .x31 8, .ld .x31 16, .sd .x31 16, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 0, 9 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .ld .x1 8, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 2, .srli .x31 .x1 2, .ld .x1 16, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 10, .srli .x31 .x1 2, .ld .x1 24, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 18, .srli .x31 .x1 2, .sw .x31 26]
  | 0, 10 => [.ld .x31 0, .sw .x31 0, .srli .x31 .x31 4, .sw .x31 4, .ld .x31 8, .sw .x31 8, .srli .x31 .x31 4, .sw .x31 12, .ld .x31 16, .sw .x31 16, .srli .x31 .x31 4, .sw .x31 20, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 0, 11 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .sw .x31 2, .srli .x31 .x31 4, .ld .x1 8, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 6, .srli .x31 .x1 6, .ld .x1 16, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 14, .srli .x31 .x1 6, .ld .x1 24, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 22]
  | 0, 12 => [.ld .x31 0, .sd .x31 0, .ld .x31 8, .sd .x31 8, .ld .x31 16, .sd .x31 16, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 0, 13 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .ld .x1 8, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 2, .srli .x31 .x1 2, .ld .x1 16, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 10, .srli .x31 .x1 2, .ld .x1 24, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 18, .srli .x31 .x1 2, .sw .x31 26]
  | 0, 14 => [.ld .x31 0, .sw .x31 0, .srli .x31 .x31 4, .sw .x31 4, .ld .x31 8, .sw .x31 8, .srli .x31 .x31 4, .sw .x31 12, .ld .x31 16, .sw .x31 16, .srli .x31 .x31 4, .sw .x31 20, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 0, 15 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .sw .x31 2, .srli .x31 .x31 4, .ld .x1 8, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 6, .srli .x31 .x1 6, .ld .x1 16, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 14, .srli .x31 .x1 6, .ld .x1 24, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 22]
  | 1, 0 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .sw .x31 2, .srli .x31 .x31 4, .ld .x1 8, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 6, .srli .x31 .x1 6, .ld .x1 16, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 14, .srli .x31 .x1 6, .ld .x1 24, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 22, .srli .x31 .x1 6, .sh .x31 30]
  | 1, 1 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .sw .x31 2, .srli .x31 .x31 4, .ld .x1 8, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 6, .srli .x31 .x1 6, .ld .x1 16, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 14, .srli .x31 .x1 6, .ld .x1 24, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 22, .srli .x31 .x1 6, .sh .x31 30]
  | 1, 2 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .sw .x31 2, .srli .x31 .x31 4, .ld .x1 8, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 6, .srli .x31 .x1 6, .ld .x1 16, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 14, .srli .x31 .x1 6, .ld .x1 24, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 22, .srli .x31 .x1 6, .sh .x31 30]
  | 1, 3 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .sw .x31 2, .srli .x31 .x31 4, .ld .x1 8, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 6, .srli .x31 .x1 6, .ld .x1 16, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 14, .srli .x31 .x1 6, .ld .x1 24, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 22, .srli .x31 .x1 6, .sh .x31 30]
  | 1, 4 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .sw .x31 2, .srli .x31 .x31 4, .ld .x1 8, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 6, .srli .x31 .x1 6, .ld .x1 16, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 14, .srli .x31 .x1 6, .ld .x1 24, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 22]
  | 1, 5 => [.ld .x31 0, .sd .x31 0, .ld .x31 8, .sd .x31 8, .ld .x31 16, .sd .x31 16, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 1, 6 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .ld .x1 8, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 2, .srli .x31 .x1 2, .ld .x1 16, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 10, .srli .x31 .x1 2, .ld .x1 24, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 18, .srli .x31 .x1 2, .sw .x31 26]
  | 1, 7 => [.ld .x31 0, .sw .x31 0, .srli .x31 .x31 4, .sw .x31 4, .ld .x31 8, .sw .x31 8, .srli .x31 .x31 4, .sw .x31 12, .ld .x31 16, .sw .x31 16, .srli .x31 .x31 4, .sw .x31 20, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 1, 8 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .sw .x31 2, .srli .x31 .x31 4, .ld .x1 8, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 6, .srli .x31 .x1 6, .ld .x1 16, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 14, .srli .x31 .x1 6, .ld .x1 24, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 22]
  | 1, 9 => [.ld .x31 0, .sd .x31 0, .ld .x31 8, .sd .x31 8, .ld .x31 16, .sd .x31 16, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 1, 10 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .ld .x1 8, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 2, .srli .x31 .x1 2, .ld .x1 16, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 10, .srli .x31 .x1 2, .ld .x1 24, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 18, .srli .x31 .x1 2, .sw .x31 26]
  | 1, 11 => [.ld .x31 0, .sw .x31 0, .srli .x31 .x31 4, .sw .x31 4, .ld .x31 8, .sw .x31 8, .srli .x31 .x31 4, .sw .x31 12, .ld .x31 16, .sw .x31 16, .srli .x31 .x31 4, .sw .x31 20, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 1, 12 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .sw .x31 2, .srli .x31 .x31 4, .ld .x1 8, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 6, .srli .x31 .x1 6, .ld .x1 16, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 14, .srli .x31 .x1 6, .ld .x1 24, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 22]
  | 1, 13 => [.ld .x31 0, .sd .x31 0, .ld .x31 8, .sd .x31 8, .ld .x31 16, .sd .x31 16, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 1, 14 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .ld .x1 8, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 2, .srli .x31 .x1 2, .ld .x1 16, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 10, .srli .x31 .x1 2, .ld .x1 24, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 18, .srli .x31 .x1 2, .sw .x31 26]
  | 1, 15 => [.ld .x31 0, .sw .x31 0, .srli .x31 .x31 4, .sw .x31 4, .ld .x31 8, .sw .x31 8, .srli .x31 .x31 4, .sw .x31 12, .ld .x31 16, .sw .x31 16, .srli .x31 .x31 4, .sw .x31 20, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 2, 0 => [.ld .x31 0, .sw .x31 0, .srli .x31 .x31 4, .sw .x31 4, .ld .x31 8, .sw .x31 8, .srli .x31 .x31 4, .sw .x31 12, .ld .x31 16, .sw .x31 16, .srli .x31 .x31 4, .sw .x31 20, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sw .x31 28]
  | 2, 1 => [.ld .x31 0, .sw .x31 0, .srli .x31 .x31 4, .sw .x31 4, .ld .x31 8, .sw .x31 8, .srli .x31 .x31 4, .sw .x31 12, .ld .x31 16, .sw .x31 16, .srli .x31 .x31 4, .sw .x31 20, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sw .x31 28]
  | 2, 2 => [.ld .x31 0, .sw .x31 0, .srli .x31 .x31 4, .sw .x31 4, .ld .x31 8, .sw .x31 8, .srli .x31 .x31 4, .sw .x31 12, .ld .x31 16, .sw .x31 16, .srli .x31 .x31 4, .sw .x31 20, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sw .x31 28]
  | 2, 3 => [.ld .x31 0, .sw .x31 0, .srli .x31 .x31 4, .sw .x31 4, .ld .x31 8, .sw .x31 8, .srli .x31 .x31 4, .sw .x31 12, .ld .x31 16, .sw .x31 16, .srli .x31 .x31 4, .sw .x31 20, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sw .x31 28]
  | 2, 4 => [.ld .x31 0, .sw .x31 0, .srli .x31 .x31 4, .sw .x31 4, .ld .x31 8, .sw .x31 8, .srli .x31 .x31 4, .sw .x31 12, .ld .x31 16, .sw .x31 16, .srli .x31 .x31 4, .sw .x31 20, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 2, 5 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .sw .x31 2, .srli .x31 .x31 4, .ld .x1 8, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 6, .srli .x31 .x1 6, .ld .x1 16, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 14, .srli .x31 .x1 6, .ld .x1 24, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 22]
  | 2, 6 => [.ld .x31 0, .sd .x31 0, .ld .x31 8, .sd .x31 8, .ld .x31 16, .sd .x31 16, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 2, 7 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .ld .x1 8, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 2, .srli .x31 .x1 2, .ld .x1 16, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 10, .srli .x31 .x1 2, .ld .x1 24, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 18, .srli .x31 .x1 2, .sw .x31 26]
  | 2, 8 => [.ld .x31 0, .sw .x31 0, .srli .x31 .x31 4, .sw .x31 4, .ld .x31 8, .sw .x31 8, .srli .x31 .x31 4, .sw .x31 12, .ld .x31 16, .sw .x31 16, .srli .x31 .x31 4, .sw .x31 20, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 2, 9 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .sw .x31 2, .srli .x31 .x31 4, .ld .x1 8, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 6, .srli .x31 .x1 6, .ld .x1 16, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 14, .srli .x31 .x1 6, .ld .x1 24, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 22]
  | 2, 10 => [.ld .x31 0, .sd .x31 0, .ld .x31 8, .sd .x31 8, .ld .x31 16, .sd .x31 16, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 2, 11 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .ld .x1 8, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 2, .srli .x31 .x1 2, .ld .x1 16, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 10, .srli .x31 .x1 2, .ld .x1 24, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 18, .srli .x31 .x1 2, .sw .x31 26]
  | 2, 12 => [.ld .x31 0, .sw .x31 0, .srli .x31 .x31 4, .sw .x31 4, .ld .x31 8, .sw .x31 8, .srli .x31 .x31 4, .sw .x31 12, .ld .x31 16, .sw .x31 16, .srli .x31 .x31 4, .sw .x31 20, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 2, 13 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .sw .x31 2, .srli .x31 .x31 4, .ld .x1 8, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 6, .srli .x31 .x1 6, .ld .x1 16, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 14, .srli .x31 .x1 6, .ld .x1 24, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 22]
  | 2, 14 => [.ld .x31 0, .sd .x31 0, .ld .x31 8, .sd .x31 8, .ld .x31 16, .sd .x31 16, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 2, 15 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .ld .x1 8, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 2, .srli .x31 .x1 2, .ld .x1 16, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 10, .srli .x31 .x1 2, .ld .x1 24, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 18, .srli .x31 .x1 2, .sw .x31 26]
  | 3, 0 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .ld .x1 8, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 2, .srli .x31 .x1 2, .ld .x1 16, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 10, .srli .x31 .x1 2, .ld .x1 24, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 18, .srli .x31 .x1 2, .sw .x31 26, .srli .x31 .x31 4, .sh .x31 30]
  | 3, 1 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .ld .x1 8, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 2, .srli .x31 .x1 2, .ld .x1 16, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 10, .srli .x31 .x1 2, .ld .x1 24, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 18, .srli .x31 .x1 2, .sw .x31 26, .srli .x31 .x31 4, .sh .x31 30]
  | 3, 2 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .ld .x1 8, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 2, .srli .x31 .x1 2, .ld .x1 16, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 10, .srli .x31 .x1 2, .ld .x1 24, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 18, .srli .x31 .x1 2, .sw .x31 26, .srli .x31 .x31 4, .sh .x31 30]
  | 3, 3 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .ld .x1 8, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 2, .srli .x31 .x1 2, .ld .x1 16, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 10, .srli .x31 .x1 2, .ld .x1 24, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 18, .srli .x31 .x1 2, .sw .x31 26, .srli .x31 .x31 4, .sh .x31 30]
  | 3, 4 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .ld .x1 8, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 2, .srli .x31 .x1 2, .ld .x1 16, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 10, .srli .x31 .x1 2, .ld .x1 24, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 18, .srli .x31 .x1 2, .sw .x31 26]
  | 3, 5 => [.ld .x31 0, .sw .x31 0, .srli .x31 .x31 4, .sw .x31 4, .ld .x31 8, .sw .x31 8, .srli .x31 .x31 4, .sw .x31 12, .ld .x31 16, .sw .x31 16, .srli .x31 .x31 4, .sw .x31 20, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 3, 6 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .sw .x31 2, .srli .x31 .x31 4, .ld .x1 8, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 6, .srli .x31 .x1 6, .ld .x1 16, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 14, .srli .x31 .x1 6, .ld .x1 24, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 22]
  | 3, 7 => [.ld .x31 0, .sd .x31 0, .ld .x31 8, .sd .x31 8, .ld .x31 16, .sd .x31 16, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 3, 8 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .ld .x1 8, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 2, .srli .x31 .x1 2, .ld .x1 16, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 10, .srli .x31 .x1 2, .ld .x1 24, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 18, .srli .x31 .x1 2, .sw .x31 26]
  | 3, 9 => [.ld .x31 0, .sw .x31 0, .srli .x31 .x31 4, .sw .x31 4, .ld .x31 8, .sw .x31 8, .srli .x31 .x31 4, .sw .x31 12, .ld .x31 16, .sw .x31 16, .srli .x31 .x31 4, .sw .x31 20, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 3, 10 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .sw .x31 2, .srli .x31 .x31 4, .ld .x1 8, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 6, .srli .x31 .x1 6, .ld .x1 16, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 14, .srli .x31 .x1 6, .ld .x1 24, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 22]
  | 3, 11 => [.ld .x31 0, .sd .x31 0, .ld .x31 8, .sd .x31 8, .ld .x31 16, .sd .x31 16, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 3, 12 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .ld .x1 8, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 2, .srli .x31 .x1 2, .ld .x1 16, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 10, .srli .x31 .x1 2, .ld .x1 24, .slli .x2 .x1 6, .or .x31 .x31 .x2, .sd .x31 18, .srli .x31 .x1 2, .sw .x31 26]
  | 3, 13 => [.ld .x31 0, .sw .x31 0, .srli .x31 .x31 4, .sw .x31 4, .ld .x31 8, .sw .x31 8, .srli .x31 .x31 4, .sw .x31 12, .ld .x31 16, .sw .x31 16, .srli .x31 .x31 4, .sw .x31 20, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | 3, 14 => [.ld .x31 0, .sh .x31 0, .srli .x31 .x31 2, .sw .x31 2, .srli .x31 .x31 4, .ld .x1 8, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 6, .srli .x31 .x1 6, .ld .x1 16, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 14, .srli .x31 .x1 6, .ld .x1 24, .slli .x2 .x1 2, .or .x31 .x31 .x2, .sd .x31 22]
  | 3, 15 => [.ld .x31 0, .sd .x31 0, .ld .x31 8, .sd .x31 8, .ld .x31 16, .sd .x31 16, .ld .x31 24, .sw .x31 24, .srli .x31 .x31 4, .sh .x31 28]
  | _, _ => []

def levelLength (c : Fin 4) (level : Nat) : Nat := 4 + (compactOps c level).length

def levelStart (c : Fin 4) : Nat → Nat
  | 0 => entryWord c + 1
  | l+1 => levelStart c l + levelLength c l

def compactExitJump (c : Fin 4) : Nat :=
  match c.val with
  | 0 => 2097152 - 16692
  | 1 => 2097152 - 18128
  | 2 => 2097152 - 19452
  | _ => 2097152 - 20888

def dispatchJump (c : Fin 4) : Nat :=
  match c.val with
  | 0 => 24
  | 1 => 1188
  | 2 => 2636
  | _ => 3944

def compactTotal (c : Fin 4) : Nat :=
  match c.val with
  | 0 => 295
  | 1 => 359
  | 2 => 331
  | _ => 359

def compactExitCode (c : Fin 4) : List Instr :=
  [.ADDI .x21 .x21 (BitVec.ofNat 12 recordBytes), .JAL .x0 (BitVec.ofNat 21 (compactExitJump c))]

set_option maxRecDepth 16384 in
theorem compact_entry_code_0 : (openingImage.code[entryWord (⟨0, by decide⟩ : Fin 4)]?).bind Opening.decodeBase = some (.ADD .x6 .x6 .x19) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_entry_code_1 : (openingImage.code[entryWord (⟨1, by decide⟩ : Fin 4)]?).bind Opening.decodeBase = some (.ADD .x6 .x6 .x19) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_entry_code_2 : (openingImage.code[entryWord (⟨2, by decide⟩ : Fin 4)]?).bind Opening.decodeBase = some (.ADD .x6 .x6 .x19) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_entry_code_3 : (openingImage.code[entryWord (⟨3, by decide⟩ : Fin 4)]?).bind Opening.decodeBase = some (.ADD .x6 .x6 .x19) := by
  decide +kernel

theorem compact_entry_code : ∀ c : Fin 4, (openingImage.code[entryWord c]?).bind Opening.decodeBase = some (.ADD .x6 .x6 .x19) := by
  intro c
  match c with
  | ⟨0, _⟩ => exact compact_entry_code_0
  | ⟨1, _⟩ => exact compact_entry_code_1
  | ⟨2, _⟩ => exact compact_entry_code_2
  | ⟨3, _⟩ => exact compact_entry_code_3
  | ⟨n+4, h⟩ => exact absurd h (by omega)

set_option maxRecDepth 16384 in
theorem compact_head_code_0_0 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_0_1 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_0_2 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_0_3 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_0_4 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_0_5 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_0_6 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_0_7 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_0_8 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_0_9 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_0_10 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_0_11 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_0_12 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_0_13 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_0_14 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_0_15 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

theorem compact_head_code_0 : ∀ l : Fin 16, CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) l.val) headCode := by
  intro l
  match l with
  | ⟨0, _⟩ => exact compact_head_code_0_0
  | ⟨1, _⟩ => exact compact_head_code_0_1
  | ⟨2, _⟩ => exact compact_head_code_0_2
  | ⟨3, _⟩ => exact compact_head_code_0_3
  | ⟨4, _⟩ => exact compact_head_code_0_4
  | ⟨5, _⟩ => exact compact_head_code_0_5
  | ⟨6, _⟩ => exact compact_head_code_0_6
  | ⟨7, _⟩ => exact compact_head_code_0_7
  | ⟨8, _⟩ => exact compact_head_code_0_8
  | ⟨9, _⟩ => exact compact_head_code_0_9
  | ⟨10, _⟩ => exact compact_head_code_0_10
  | ⟨11, _⟩ => exact compact_head_code_0_11
  | ⟨12, _⟩ => exact compact_head_code_0_12
  | ⟨13, _⟩ => exact compact_head_code_0_13
  | ⟨14, _⟩ => exact compact_head_code_0_14
  | ⟨15, _⟩ => exact compact_head_code_0_15
  | ⟨n+16, h⟩ => exact absurd h (by omega)

set_option maxRecDepth 16384 in
theorem compact_head_code_1_0 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_1_1 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_1_2 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_1_3 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_1_4 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_1_5 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_1_6 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_1_7 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_1_8 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_1_9 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_1_10 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_1_11 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_1_12 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_1_13 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_1_14 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_1_15 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

theorem compact_head_code_1 : ∀ l : Fin 16, CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) l.val) headCode := by
  intro l
  match l with
  | ⟨0, _⟩ => exact compact_head_code_1_0
  | ⟨1, _⟩ => exact compact_head_code_1_1
  | ⟨2, _⟩ => exact compact_head_code_1_2
  | ⟨3, _⟩ => exact compact_head_code_1_3
  | ⟨4, _⟩ => exact compact_head_code_1_4
  | ⟨5, _⟩ => exact compact_head_code_1_5
  | ⟨6, _⟩ => exact compact_head_code_1_6
  | ⟨7, _⟩ => exact compact_head_code_1_7
  | ⟨8, _⟩ => exact compact_head_code_1_8
  | ⟨9, _⟩ => exact compact_head_code_1_9
  | ⟨10, _⟩ => exact compact_head_code_1_10
  | ⟨11, _⟩ => exact compact_head_code_1_11
  | ⟨12, _⟩ => exact compact_head_code_1_12
  | ⟨13, _⟩ => exact compact_head_code_1_13
  | ⟨14, _⟩ => exact compact_head_code_1_14
  | ⟨15, _⟩ => exact compact_head_code_1_15
  | ⟨n+16, h⟩ => exact absurd h (by omega)

set_option maxRecDepth 16384 in
theorem compact_head_code_2_0 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_2_1 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_2_2 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_2_3 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_2_4 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_2_5 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_2_6 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_2_7 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_2_8 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_2_9 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_2_10 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_2_11 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_2_12 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_2_13 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_2_14 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_2_15 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

theorem compact_head_code_2 : ∀ l : Fin 16, CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) l.val) headCode := by
  intro l
  match l with
  | ⟨0, _⟩ => exact compact_head_code_2_0
  | ⟨1, _⟩ => exact compact_head_code_2_1
  | ⟨2, _⟩ => exact compact_head_code_2_2
  | ⟨3, _⟩ => exact compact_head_code_2_3
  | ⟨4, _⟩ => exact compact_head_code_2_4
  | ⟨5, _⟩ => exact compact_head_code_2_5
  | ⟨6, _⟩ => exact compact_head_code_2_6
  | ⟨7, _⟩ => exact compact_head_code_2_7
  | ⟨8, _⟩ => exact compact_head_code_2_8
  | ⟨9, _⟩ => exact compact_head_code_2_9
  | ⟨10, _⟩ => exact compact_head_code_2_10
  | ⟨11, _⟩ => exact compact_head_code_2_11
  | ⟨12, _⟩ => exact compact_head_code_2_12
  | ⟨13, _⟩ => exact compact_head_code_2_13
  | ⟨14, _⟩ => exact compact_head_code_2_14
  | ⟨15, _⟩ => exact compact_head_code_2_15
  | ⟨n+16, h⟩ => exact absurd h (by omega)

set_option maxRecDepth 16384 in
theorem compact_head_code_3_0 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_3_1 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_3_2 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_3_3 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_3_4 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_3_5 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_3_6 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_3_7 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_3_8 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_3_9 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_3_10 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_3_11 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_3_12 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_3_13 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_3_14 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code_3_15 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val) headCode := by
  decide +kernel

theorem compact_head_code_3 : ∀ l : Fin 16, CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) l.val) headCode := by
  intro l
  match l with
  | ⟨0, _⟩ => exact compact_head_code_3_0
  | ⟨1, _⟩ => exact compact_head_code_3_1
  | ⟨2, _⟩ => exact compact_head_code_3_2
  | ⟨3, _⟩ => exact compact_head_code_3_3
  | ⟨4, _⟩ => exact compact_head_code_3_4
  | ⟨5, _⟩ => exact compact_head_code_3_5
  | ⟨6, _⟩ => exact compact_head_code_3_6
  | ⟨7, _⟩ => exact compact_head_code_3_7
  | ⟨8, _⟩ => exact compact_head_code_3_8
  | ⟨9, _⟩ => exact compact_head_code_3_9
  | ⟨10, _⟩ => exact compact_head_code_3_10
  | ⟨11, _⟩ => exact compact_head_code_3_11
  | ⟨12, _⟩ => exact compact_head_code_3_12
  | ⟨13, _⟩ => exact compact_head_code_3_13
  | ⟨14, _⟩ => exact compact_head_code_3_14
  | ⟨15, _⟩ => exact compact_head_code_3_15
  | ⟨n+16, h⟩ => exact absurd h (by omega)

theorem compact_head_code : ∀ c : Fin 4, ∀ l : Fin 16, CodeAt (levelStart c l.val) headCode := by
  intro c
  match c with
  | ⟨0, _⟩ => exact compact_head_code_0
  | ⟨1, _⟩ => exact compact_head_code_1
  | ⟨2, _⟩ => exact compact_head_code_2
  | ⟨3, _⟩ => exact compact_head_code_3
  | ⟨n+4, h⟩ => exact absurd h (by omega)

set_option maxRecDepth 16384 in
theorem compact_chunk_code_0_0 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨0, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_0_1 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨1, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_0_2 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨2, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_0_3 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨3, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_0_4 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨4, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_0_5 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨5, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_0_6 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨6, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_0_7 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨7, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_0_8 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨8, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_0_9 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨9, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_0_10 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨10, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_0_11 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨11, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_0_12 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨12, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_0_13 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨13, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_0_14 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨14, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_0_15 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨15, by decide⟩ : Fin 16).val))) := by
  decide +kernel

theorem compact_chunk_code_0 : ∀ l : Fin 16,
    CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) l.val+3) ((compactOps (⟨0, by decide⟩ : Fin 4) l.val).map (FieldOps.fInstr (siblingOffset l.val))) := by
  intro l
  match l with
  | ⟨0, _⟩ => exact compact_chunk_code_0_0
  | ⟨1, _⟩ => exact compact_chunk_code_0_1
  | ⟨2, _⟩ => exact compact_chunk_code_0_2
  | ⟨3, _⟩ => exact compact_chunk_code_0_3
  | ⟨4, _⟩ => exact compact_chunk_code_0_4
  | ⟨5, _⟩ => exact compact_chunk_code_0_5
  | ⟨6, _⟩ => exact compact_chunk_code_0_6
  | ⟨7, _⟩ => exact compact_chunk_code_0_7
  | ⟨8, _⟩ => exact compact_chunk_code_0_8
  | ⟨9, _⟩ => exact compact_chunk_code_0_9
  | ⟨10, _⟩ => exact compact_chunk_code_0_10
  | ⟨11, _⟩ => exact compact_chunk_code_0_11
  | ⟨12, _⟩ => exact compact_chunk_code_0_12
  | ⟨13, _⟩ => exact compact_chunk_code_0_13
  | ⟨14, _⟩ => exact compact_chunk_code_0_14
  | ⟨15, _⟩ => exact compact_chunk_code_0_15
  | ⟨n+16, h⟩ => exact absurd h (by omega)

set_option maxRecDepth 16384 in
theorem compact_chunk_code_1_0 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨0, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_1_1 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨1, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_1_2 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨2, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_1_3 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨3, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_1_4 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨4, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_1_5 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨5, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_1_6 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨6, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_1_7 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨7, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_1_8 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨8, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_1_9 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨9, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_1_10 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨10, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_1_11 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨11, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_1_12 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨12, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_1_13 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨13, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_1_14 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨14, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_1_15 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨15, by decide⟩ : Fin 16).val))) := by
  decide +kernel

theorem compact_chunk_code_1 : ∀ l : Fin 16,
    CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) l.val+3) ((compactOps (⟨1, by decide⟩ : Fin 4) l.val).map (FieldOps.fInstr (siblingOffset l.val))) := by
  intro l
  match l with
  | ⟨0, _⟩ => exact compact_chunk_code_1_0
  | ⟨1, _⟩ => exact compact_chunk_code_1_1
  | ⟨2, _⟩ => exact compact_chunk_code_1_2
  | ⟨3, _⟩ => exact compact_chunk_code_1_3
  | ⟨4, _⟩ => exact compact_chunk_code_1_4
  | ⟨5, _⟩ => exact compact_chunk_code_1_5
  | ⟨6, _⟩ => exact compact_chunk_code_1_6
  | ⟨7, _⟩ => exact compact_chunk_code_1_7
  | ⟨8, _⟩ => exact compact_chunk_code_1_8
  | ⟨9, _⟩ => exact compact_chunk_code_1_9
  | ⟨10, _⟩ => exact compact_chunk_code_1_10
  | ⟨11, _⟩ => exact compact_chunk_code_1_11
  | ⟨12, _⟩ => exact compact_chunk_code_1_12
  | ⟨13, _⟩ => exact compact_chunk_code_1_13
  | ⟨14, _⟩ => exact compact_chunk_code_1_14
  | ⟨15, _⟩ => exact compact_chunk_code_1_15
  | ⟨n+16, h⟩ => exact absurd h (by omega)

set_option maxRecDepth 16384 in
theorem compact_chunk_code_2_0 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨0, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_2_1 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨1, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_2_2 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨2, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_2_3 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨3, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_2_4 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨4, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_2_5 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨5, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_2_6 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨6, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_2_7 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨7, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_2_8 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨8, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_2_9 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨9, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_2_10 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨10, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_2_11 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨11, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_2_12 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨12, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_2_13 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨13, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_2_14 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨14, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_2_15 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨15, by decide⟩ : Fin 16).val))) := by
  decide +kernel

theorem compact_chunk_code_2 : ∀ l : Fin 16,
    CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) l.val+3) ((compactOps (⟨2, by decide⟩ : Fin 4) l.val).map (FieldOps.fInstr (siblingOffset l.val))) := by
  intro l
  match l with
  | ⟨0, _⟩ => exact compact_chunk_code_2_0
  | ⟨1, _⟩ => exact compact_chunk_code_2_1
  | ⟨2, _⟩ => exact compact_chunk_code_2_2
  | ⟨3, _⟩ => exact compact_chunk_code_2_3
  | ⟨4, _⟩ => exact compact_chunk_code_2_4
  | ⟨5, _⟩ => exact compact_chunk_code_2_5
  | ⟨6, _⟩ => exact compact_chunk_code_2_6
  | ⟨7, _⟩ => exact compact_chunk_code_2_7
  | ⟨8, _⟩ => exact compact_chunk_code_2_8
  | ⟨9, _⟩ => exact compact_chunk_code_2_9
  | ⟨10, _⟩ => exact compact_chunk_code_2_10
  | ⟨11, _⟩ => exact compact_chunk_code_2_11
  | ⟨12, _⟩ => exact compact_chunk_code_2_12
  | ⟨13, _⟩ => exact compact_chunk_code_2_13
  | ⟨14, _⟩ => exact compact_chunk_code_2_14
  | ⟨15, _⟩ => exact compact_chunk_code_2_15
  | ⟨n+16, h⟩ => exact absurd h (by omega)

set_option maxRecDepth 16384 in
theorem compact_chunk_code_3_0 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨0, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_3_1 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨1, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_3_2 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨2, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_3_3 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨3, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_3_4 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨4, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_3_5 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨5, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_3_6 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨6, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_3_7 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨7, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_3_8 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨8, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_3_9 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨9, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_3_10 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨10, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_3_11 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨11, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_3_12 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨12, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_3_13 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨13, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_3_14 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨14, by decide⟩ : Fin 16).val))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code_3_15 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val).map (FieldOps.fInstr (siblingOffset (⟨15, by decide⟩ : Fin 16).val))) := by
  decide +kernel

theorem compact_chunk_code_3 : ∀ l : Fin 16,
    CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) l.val+3) ((compactOps (⟨3, by decide⟩ : Fin 4) l.val).map (FieldOps.fInstr (siblingOffset l.val))) := by
  intro l
  match l with
  | ⟨0, _⟩ => exact compact_chunk_code_3_0
  | ⟨1, _⟩ => exact compact_chunk_code_3_1
  | ⟨2, _⟩ => exact compact_chunk_code_3_2
  | ⟨3, _⟩ => exact compact_chunk_code_3_3
  | ⟨4, _⟩ => exact compact_chunk_code_3_4
  | ⟨5, _⟩ => exact compact_chunk_code_3_5
  | ⟨6, _⟩ => exact compact_chunk_code_3_6
  | ⟨7, _⟩ => exact compact_chunk_code_3_7
  | ⟨8, _⟩ => exact compact_chunk_code_3_8
  | ⟨9, _⟩ => exact compact_chunk_code_3_9
  | ⟨10, _⟩ => exact compact_chunk_code_3_10
  | ⟨11, _⟩ => exact compact_chunk_code_3_11
  | ⟨12, _⟩ => exact compact_chunk_code_3_12
  | ⟨13, _⟩ => exact compact_chunk_code_3_13
  | ⟨14, _⟩ => exact compact_chunk_code_3_14
  | ⟨15, _⟩ => exact compact_chunk_code_3_15
  | ⟨n+16, h⟩ => exact absurd h (by omega)

theorem compact_chunk_code : ∀ c : Fin 4, ∀ l : Fin 16,
    CodeAt (levelStart c l.val+3) ((compactOps c l.val).map (FieldOps.fInstr (siblingOffset l.val))) := by
  intro c
  match c with
  | ⟨0, _⟩ => exact compact_chunk_code_0
  | ⟨1, _⟩ => exact compact_chunk_code_1
  | ⟨2, _⟩ => exact compact_chunk_code_2
  | ⟨3, _⟩ => exact compact_chunk_code_3
  | ⟨n+4, h⟩ => exact absurd h (by omega)

set_option maxRecDepth 16384 in
theorem compact_srli_code_0_0 : (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val+3+(compactOps (⟨0, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_0_1 : (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val+3+(compactOps (⟨0, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_0_2 : (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val+3+(compactOps (⟨0, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_0_3 : (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val+3+(compactOps (⟨0, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_0_4 : (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val+3+(compactOps (⟨0, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_0_5 : (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val+3+(compactOps (⟨0, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_0_6 : (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val+3+(compactOps (⟨0, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_0_7 : (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val+3+(compactOps (⟨0, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_0_8 : (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val+3+(compactOps (⟨0, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_0_9 : (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val+3+(compactOps (⟨0, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_0_10 : (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val+3+(compactOps (⟨0, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_0_11 : (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val+3+(compactOps (⟨0, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_0_12 : (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val+3+(compactOps (⟨0, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_0_13 : (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val+3+(compactOps (⟨0, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_0_14 : (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val+3+(compactOps (⟨0, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_0_15 : (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val+3+(compactOps (⟨0, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

theorem compact_srli_code_0 : ∀ l : Fin 16,
    (openingImage.code[levelStart (⟨0, by decide⟩ : Fin 4) l.val+3+(compactOps (⟨0, by decide⟩ : Fin 4) l.val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  intro l
  match l with
  | ⟨0, _⟩ => exact compact_srli_code_0_0
  | ⟨1, _⟩ => exact compact_srli_code_0_1
  | ⟨2, _⟩ => exact compact_srli_code_0_2
  | ⟨3, _⟩ => exact compact_srli_code_0_3
  | ⟨4, _⟩ => exact compact_srli_code_0_4
  | ⟨5, _⟩ => exact compact_srli_code_0_5
  | ⟨6, _⟩ => exact compact_srli_code_0_6
  | ⟨7, _⟩ => exact compact_srli_code_0_7
  | ⟨8, _⟩ => exact compact_srli_code_0_8
  | ⟨9, _⟩ => exact compact_srli_code_0_9
  | ⟨10, _⟩ => exact compact_srli_code_0_10
  | ⟨11, _⟩ => exact compact_srli_code_0_11
  | ⟨12, _⟩ => exact compact_srli_code_0_12
  | ⟨13, _⟩ => exact compact_srli_code_0_13
  | ⟨14, _⟩ => exact compact_srli_code_0_14
  | ⟨15, _⟩ => exact compact_srli_code_0_15
  | ⟨n+16, h⟩ => exact absurd h (by omega)

set_option maxRecDepth 16384 in
theorem compact_srli_code_1_0 : (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val+3+(compactOps (⟨1, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_1_1 : (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val+3+(compactOps (⟨1, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_1_2 : (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val+3+(compactOps (⟨1, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_1_3 : (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val+3+(compactOps (⟨1, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_1_4 : (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val+3+(compactOps (⟨1, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_1_5 : (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val+3+(compactOps (⟨1, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_1_6 : (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val+3+(compactOps (⟨1, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_1_7 : (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val+3+(compactOps (⟨1, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_1_8 : (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val+3+(compactOps (⟨1, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_1_9 : (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val+3+(compactOps (⟨1, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_1_10 : (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val+3+(compactOps (⟨1, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_1_11 : (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val+3+(compactOps (⟨1, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_1_12 : (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val+3+(compactOps (⟨1, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_1_13 : (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val+3+(compactOps (⟨1, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_1_14 : (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val+3+(compactOps (⟨1, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_1_15 : (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val+3+(compactOps (⟨1, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

theorem compact_srli_code_1 : ∀ l : Fin 16,
    (openingImage.code[levelStart (⟨1, by decide⟩ : Fin 4) l.val+3+(compactOps (⟨1, by decide⟩ : Fin 4) l.val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  intro l
  match l with
  | ⟨0, _⟩ => exact compact_srli_code_1_0
  | ⟨1, _⟩ => exact compact_srli_code_1_1
  | ⟨2, _⟩ => exact compact_srli_code_1_2
  | ⟨3, _⟩ => exact compact_srli_code_1_3
  | ⟨4, _⟩ => exact compact_srli_code_1_4
  | ⟨5, _⟩ => exact compact_srli_code_1_5
  | ⟨6, _⟩ => exact compact_srli_code_1_6
  | ⟨7, _⟩ => exact compact_srli_code_1_7
  | ⟨8, _⟩ => exact compact_srli_code_1_8
  | ⟨9, _⟩ => exact compact_srli_code_1_9
  | ⟨10, _⟩ => exact compact_srli_code_1_10
  | ⟨11, _⟩ => exact compact_srli_code_1_11
  | ⟨12, _⟩ => exact compact_srli_code_1_12
  | ⟨13, _⟩ => exact compact_srli_code_1_13
  | ⟨14, _⟩ => exact compact_srli_code_1_14
  | ⟨15, _⟩ => exact compact_srli_code_1_15
  | ⟨n+16, h⟩ => exact absurd h (by omega)

set_option maxRecDepth 16384 in
theorem compact_srli_code_2_0 : (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val+3+(compactOps (⟨2, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_2_1 : (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val+3+(compactOps (⟨2, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_2_2 : (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val+3+(compactOps (⟨2, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_2_3 : (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val+3+(compactOps (⟨2, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_2_4 : (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val+3+(compactOps (⟨2, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_2_5 : (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val+3+(compactOps (⟨2, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_2_6 : (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val+3+(compactOps (⟨2, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_2_7 : (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val+3+(compactOps (⟨2, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_2_8 : (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val+3+(compactOps (⟨2, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_2_9 : (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val+3+(compactOps (⟨2, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_2_10 : (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val+3+(compactOps (⟨2, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_2_11 : (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val+3+(compactOps (⟨2, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_2_12 : (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val+3+(compactOps (⟨2, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_2_13 : (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val+3+(compactOps (⟨2, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_2_14 : (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val+3+(compactOps (⟨2, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_2_15 : (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val+3+(compactOps (⟨2, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

theorem compact_srli_code_2 : ∀ l : Fin 16,
    (openingImage.code[levelStart (⟨2, by decide⟩ : Fin 4) l.val+3+(compactOps (⟨2, by decide⟩ : Fin 4) l.val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  intro l
  match l with
  | ⟨0, _⟩ => exact compact_srli_code_2_0
  | ⟨1, _⟩ => exact compact_srli_code_2_1
  | ⟨2, _⟩ => exact compact_srli_code_2_2
  | ⟨3, _⟩ => exact compact_srli_code_2_3
  | ⟨4, _⟩ => exact compact_srli_code_2_4
  | ⟨5, _⟩ => exact compact_srli_code_2_5
  | ⟨6, _⟩ => exact compact_srli_code_2_6
  | ⟨7, _⟩ => exact compact_srli_code_2_7
  | ⟨8, _⟩ => exact compact_srli_code_2_8
  | ⟨9, _⟩ => exact compact_srli_code_2_9
  | ⟨10, _⟩ => exact compact_srli_code_2_10
  | ⟨11, _⟩ => exact compact_srli_code_2_11
  | ⟨12, _⟩ => exact compact_srli_code_2_12
  | ⟨13, _⟩ => exact compact_srli_code_2_13
  | ⟨14, _⟩ => exact compact_srli_code_2_14
  | ⟨15, _⟩ => exact compact_srli_code_2_15
  | ⟨n+16, h⟩ => exact absurd h (by omega)

set_option maxRecDepth 16384 in
theorem compact_srli_code_3_0 : (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val+3+(compactOps (⟨3, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_3_1 : (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val+3+(compactOps (⟨3, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_3_2 : (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val+3+(compactOps (⟨3, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_3_3 : (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val+3+(compactOps (⟨3, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_3_4 : (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val+3+(compactOps (⟨3, by decide⟩ : Fin 4) (⟨4, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_3_5 : (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val+3+(compactOps (⟨3, by decide⟩ : Fin 4) (⟨5, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_3_6 : (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val+3+(compactOps (⟨3, by decide⟩ : Fin 4) (⟨6, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_3_7 : (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val+3+(compactOps (⟨3, by decide⟩ : Fin 4) (⟨7, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_3_8 : (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val+3+(compactOps (⟨3, by decide⟩ : Fin 4) (⟨8, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_3_9 : (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val+3+(compactOps (⟨3, by decide⟩ : Fin 4) (⟨9, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_3_10 : (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val+3+(compactOps (⟨3, by decide⟩ : Fin 4) (⟨10, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_3_11 : (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val+3+(compactOps (⟨3, by decide⟩ : Fin 4) (⟨11, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_3_12 : (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val+3+(compactOps (⟨3, by decide⟩ : Fin 4) (⟨12, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_3_13 : (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val+3+(compactOps (⟨3, by decide⟩ : Fin 4) (⟨13, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_3_14 : (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val+3+(compactOps (⟨3, by decide⟩ : Fin 4) (⟨14, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code_3_15 : (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val+3+(compactOps (⟨3, by decide⟩ : Fin 4) (⟨15, by decide⟩ : Fin 16).val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

theorem compact_srli_code_3 : ∀ l : Fin 16,
    (openingImage.code[levelStart (⟨3, by decide⟩ : Fin 4) l.val+3+(compactOps (⟨3, by decide⟩ : Fin 4) l.val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  intro l
  match l with
  | ⟨0, _⟩ => exact compact_srli_code_3_0
  | ⟨1, _⟩ => exact compact_srli_code_3_1
  | ⟨2, _⟩ => exact compact_srli_code_3_2
  | ⟨3, _⟩ => exact compact_srli_code_3_3
  | ⟨4, _⟩ => exact compact_srli_code_3_4
  | ⟨5, _⟩ => exact compact_srli_code_3_5
  | ⟨6, _⟩ => exact compact_srli_code_3_6
  | ⟨7, _⟩ => exact compact_srli_code_3_7
  | ⟨8, _⟩ => exact compact_srli_code_3_8
  | ⟨9, _⟩ => exact compact_srli_code_3_9
  | ⟨10, _⟩ => exact compact_srli_code_3_10
  | ⟨11, _⟩ => exact compact_srli_code_3_11
  | ⟨12, _⟩ => exact compact_srli_code_3_12
  | ⟨13, _⟩ => exact compact_srli_code_3_13
  | ⟨14, _⟩ => exact compact_srli_code_3_14
  | ⟨15, _⟩ => exact compact_srli_code_3_15
  | ⟨n+16, h⟩ => exact absurd h (by omega)

theorem compact_srli_code : ∀ c : Fin 4, ∀ l : Fin 16,
    (openingImage.code[levelStart c l.val+3+(compactOps c l.val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  intro c
  match c with
  | ⟨0, _⟩ => exact compact_srli_code_0
  | ⟨1, _⟩ => exact compact_srli_code_1
  | ⟨2, _⟩ => exact compact_srli_code_2
  | ⟨3, _⟩ => exact compact_srli_code_3
  | ⟨n+4, h⟩ => exact absurd h (by omega)

set_option maxRecDepth 16384 in
theorem compact_exit_code_0 : CodeAt (levelStart (⟨0, by decide⟩ : Fin 4) 16) (compactExitCode (⟨0, by decide⟩ : Fin 4)) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_exit_code_1 : CodeAt (levelStart (⟨1, by decide⟩ : Fin 4) 16) (compactExitCode (⟨1, by decide⟩ : Fin 4)) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_exit_code_2 : CodeAt (levelStart (⟨2, by decide⟩ : Fin 4) 16) (compactExitCode (⟨2, by decide⟩ : Fin 4)) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_exit_code_3 : CodeAt (levelStart (⟨3, by decide⟩ : Fin 4) 16) (compactExitCode (⟨3, by decide⟩ : Fin 4)) := by
  decide +kernel

theorem compact_exit_code : ∀ c : Fin 4, CodeAt (levelStart c 16) (compactExitCode c) := by
  intro c
  match c with
  | ⟨0, _⟩ => exact compact_exit_code_0
  | ⟨1, _⟩ => exact compact_exit_code_1
  | ⟨2, _⟩ => exact compact_exit_code_2
  | ⟨3, _⟩ => exact compact_exit_code_3
  | ⟨n+4, h⟩ => exact absurd h (by omega)

theorem level_bound : ∀ c : Fin 4, ∀ l, l < 17 → levelStart c l + 40 < 16384 := by decide

theorem compact_ops_facts : ∀ c : Fin 4, ∀ l : Fin 16,
    FieldOps.Checked ((2*c.val + siblingOffset l.val) % 8) (siblingWidth l.val) 32 (compactOps c l.val) = true ∧
      (compactOps c l.val).length ≤ 32 := by
  decide

theorem nonce_dest_aligned (c : Fin 4) (ordinal : Nat) (cls : recordBase ordinal % 8 = 2*c.val) :
    (recordBase ordinal + 0) % nonceAlign c = 0 := by
  have offs : ∀ c : Fin 4, (2*c.val) % nonceAlign c = 0 ∧
      (nonceAlign c = 2 ∨ nonceAlign c = 4 ∨ nonceAlign c = 8) := by decide
  obtain ⟨o, al⟩ := offs c
  generalize nonceAlign c = A at o al ⊢
  generalize recordBase ordinal = R at cls ⊢
  rcases al with rfl | rfl | rfl <;> omega

theorem compact_offset_small : ∀ l : Fin 16, siblingOffset l.val + siblingWidth l.val ≤ 2048 := by decide

/-- One level: head, the field program, node halving. -/
def compactLevel (c : Fin 4) (level : Nat) (s : MachineState) : MachineState :=
  let h := headPrefix s 3
  let cs := FieldOps.fRun (siblingOffset level) (compactOps c level) h
  execInstrBr cs (.SRLI .x6 .x6 1)

structure CompactCursor (c : Fin 4) (state : MachineState) (index : Index) (ordinal level : Nat) : Prop where
  pc : state.pc = BitVec.ofNat 64 (4096+4*levelStart c level)
  heap : state.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  node : state.getReg .x6 = BitVec.ofNat 64 (lowerNode index level)
  dest : state.getReg .x21 = BitVec.ofNat 64 (recordBase ordinal)

structure LevelTrace (c : Fin 4) (state : MachineState) (index : Index) (ordinal : Nat) (level : Fin 16) : Prop where
  run : RunsOpeningBlock state (compactLevel c level.val state) (levelLength c level.val)
  next : CompactCursor c (compactLevel c level.val state) index ordinal (level.val+1)
  bytes : ByteCopy state (compactLevel c level.val state) (siblingAddress index level.val)
    (siblingDestination ordinal level.val) (siblingWidth level.val)
  register : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x31 → reg ≠ .x1 → reg ≠ .x2 →
    (compactLevel c level.val state).getReg reg = state.getReg reg
  input : ∀ address < proofBase,
    (compactLevel c level.val state).getMem (BitVec.ofNat 64 address) = state.getMem (BitVec.ofNat 64 address)

theorem compact_source_below (index : Index) (ordinal level : Nat) (valid : level < 16) :
    siblingAddress index level + 32 ≤ recordBase ordinal := by
  have nodeBound := Opening.lower_swap_bound index level
  have heapEnd := Opening.heap_before_nonces
  have nonceEnd := Opening.nonces_end_at_indices
  have indicesEnd := Opening.indices_before_records
  unfold siblingAddress recordBase
  omega

theorem execute_compact_level (c : Fin 4) (state : MachineState) (index : Index) (ordinal : Nat) (bounded : ordinal < LENGTH)
    (cls : recordBase ordinal % 8 = 2*c.val)
    (level : Fin 16) (cursor : CompactCursor c state index ordinal level.val) :
    LevelTrace c state index ordinal level := by
  have limit : MEMORY_BYTES + 8 < 2^64 := by decide
  let h := headPrefix state 3
  let cs := FieldOps.fRun (siblingOffset level.val) (compactOps c level.val) h
  let done := compactLevel c level.val state
  have head := sibling_head_post state
  have lb := level_bound c level.val (by omega)
  have lbn := level_bound c (level.val+1) (by omega)
  obtain ⟨checked, opsLen⟩ := compact_ops_facts c level
  obtain ⟨fit1, fit2, fit3, fit4⟩ := all_sibling_copies_fit index ordinal level.val bounded level.isLt
  have small := compact_offset_small level
  have headRun : RunsOpeningBlock state h 3 := by
    intro fuel coins
    apply execute_unit_steps (states := headPrefix state)
    intro i inside
    refine ⟨.base (headCode[i]?.getD .EBREAK), ?_, ?_, ?_⟩
    · apply compact_fetch _ (levelStart c level.val+i) _ (by omega)
      · have offset : BitVec.ofNat 64 (4096+4*levelStart c level.val) + BitVec.ofNat 64 (4*i) =
            BitVec.ofNat 64 (4096+4*(levelStart c level.val+i)) := by rw [← BitVec.ofNat_add]; congr 1; omega
        rw [← offset]
        interval_cases i <;> simp [headPrefix, headCode, execInstrBr, cursor.pc, BitVec.add_assoc]
      · have := compact_head_code c level ⟨i, by simp [headCode]; omega⟩
        interval_cases i <;> simpa [headCode] using this
    · interval_cases i <;> rfl
    · interval_cases i <;> rfl
  have hpc : h.pc = BitVec.ofNat 64 (4096+4*(levelStart c level.val+3)) := by
    rw [head.1, cursor.pc]; bv_omega
  have src : h.getReg .x7 = BitVec.ofNat 64 (siblingAddress index level.val) :=
    physical_sibling_source state index level.val cursor.heap cursor.node
  have hdest : h.getReg .x21 = BitVec.ofNat 64 (recordBase ordinal) :=
    (head.2.2.2 .x21 (by decide)).trans cursor.dest
  have srcAligned : siblingAddress index level.val % 8 = 0 := by
    unfold siblingAddress; have : trapdoorBase % 8 = 0 := by decide
    omega
  have chunkCode := compact_chunk_code c level
  have destEq : recordBase ordinal + siblingOffset level.val = siblingDestination ordinal level.val := rfl
  have below := compact_source_below index ordinal level.val level.isLt
  have pb8 : proofBase % 8 = 0 := by decide
  have recAbove : proofBase ≤ recordBase ordinal := by unfold recordBase; omega
  have env : FieldOps.Env h (siblingOffset level.val) (siblingAddress index level.val) (recordBase ordinal)
      (siblingWidth level.val) 32 proofBase ((2*c.val + siblingOffset level.val) % 8) :=
    ⟨src, hdest, srcAligned, by omega, small, by decide, by omega, by rw [destEq]; exact fit4, pb8, by omega⟩
  obtain ⟨chunkRun, cpc, creg, copy, keys⟩ := FieldOps.field_copy h _ _ _ _ _ _ _ env (compactOps c level.val)
    checked (levelStart c level.val+3) hpc (by omega) chunkCode
  have srliDecode := compact_srli_code c level
  have srliRun : RunsOpeningBlock cs done 1 := by
    intro fuel coins
    have f := compact_fetch cs _ (.SRLI .x6 .x6 1) (by omega) cpc srliDecode
    rw [Nat.add_comm, execute_ordinary_step _ _ _ _ _ _ f rfl]
    rfl
  have hmem : h.mem = state.mem := head.2.1
  have doneMem : done.mem = cs.mem := by
    change (execInstrBr cs (.SRLI .x6 .x6 1)).mem = _
    simp only [execInstrBr, mem_setPC', mem_setReg]
  have doneByte (a : Word) : done.getByte a = cs.getByte a := by
    simp only [MachineState.getByte, MachineState.getMem, doneMem]
  have hByte (a : Word) : h.getByte a = state.getByte a := by
    simp only [MachineState.getByte, MachineState.getMem, hmem]
  have doneReg (r : Reg) (keep : r ≠ .x6) : done.getReg r = cs.getReg r := by
    change (execInstrBr cs (.SRLI .x6 .x6 1)).getReg r = _
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm keep)]
  have creg' (r : Reg) (a : r ≠ .x31) (b : r ≠ .x1) (c : r ≠ .x2) : cs.getReg r = h.getReg r :=
    creg r (by cases r <;> simp_all [FieldOps.scratch])
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have total : levelLength c level.val = 3 + (compactOps c level.val).length + 1 := by
      unfold levelLength; omega
    rw [total]
    exact (headRun.next chunkRun).next srliRun
  · change (execInstrBr cs (.SRLI .x6 .x6 1)).pc = _
    simp only [execInstrBr, pc_setPC']
    rw [cpc]
    have hl : levelLength c level.val = 4 + (compactOps c level.val).length := rfl
    change _ = BitVec.ofNat 64 (4096+4*(levelStart c level.val + levelLength c level.val))
    rw [hl, show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, pc_step _ _ (by omega)]
    apply congrArg
    omega
  · rw [doneReg .x9 (by decide), creg' .x9 (by decide) (by decide) (by decide), head.2.2.2 .x9 (by decide)]
    exact cursor.heap
  · change (execInstrBr cs (.SRLI .x6 .x6 1)).getReg .x6 = _
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x6 ≠ .x0)]
    rw [creg' .x6 (by decide) (by decide) (by decide), head.2.2.2 .x6 (by decide), cursor.node, Opening.lower_node_next]
    apply BitVec.eq_of_toNat_eq
    have size := Opening.lower_node_bound index level.val
    have length64 : 2*LENGTH < 2^64 := by decide
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show lowerNode index level.val < 2^64 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    rfl
  · rw [doneReg .x21 (by decide), creg' .x21 (by decide) (by decide) (by decide)]
    exact hdest
  · intro i inside
    rw [doneByte, ← destEq, copy.copied i inside, hByte]
  · intro address outside
    rw [doneByte, copy.frame address (by rw [destEq]; exact outside), hByte]
  · intro reg a b c' d e
    rw [doneReg reg a, creg' reg c' d e, head.2.2.2 reg b]
  · intro address below'
    have ram : MEMORY_BYTES < 2^64 := by decide
    have k := keys (BitVec.ofNat 64 address) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact below')
    show done.mem (BitVec.ofNat 64 address) = state.mem (BitVec.ofNat 64 address)
    rw [doneMem, ← hmem]
    exact k

/-! ### All sixteen levels -/

def compactRun (c : Fin 4) (level : Nat) : Nat → MachineState → MachineState
  | 0, state => state
  | left+1, state => compactRun c (level+1) left (compactLevel c level state)

def compactCost (c : Fin 4) (level : Nat) : Nat → Nat
  | 0 => 0
  | left+1 => levelLength c level + compactCost c (level+1) left

structure CompactTrace (c : Fin 4) (before after : MachineState) (index : Index) (ordinal first count : Nat) : Prop where
  run : RunsOpeningBlock before after (compactCost c first count)
  next : CompactCursor c after index ordinal (first+count)
  register : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x31 → reg ≠ .x1 → reg ≠ .x2 →
    after.getReg reg = before.getReg reg
  input : ∀ address < proofBase,
    after.getMem (BitVec.ofNat 64 address) = before.getMem (BitVec.ofNat 64 address)
  frame : ∀ address < 2^64,
    address < siblingDestination ordinal first ∨ siblingDestination ordinal (first+count) ≤ address →
    after.getByte (BitVec.ofNat 64 address) = before.getByte (BitVec.ofNat 64 address)
  fields : ∀ level, first ≤ level → level < first+count → ∀ byte < siblingWidth level,
    after.getByte (BitVec.ofNat 64 (siblingDestination ordinal level+byte)) =
      before.getByte (BitVec.ofNat 64 (siblingAddress index level+byte))

theorem execute_compact_levels (c : Fin 4) (state : MachineState) (index : Index) (ordinal first count : Nat)
    (ordinalBound : ordinal < LENGTH) (cls : recordBase ordinal % 8 = 2*c.val) (limit : first+count ≤ 16)
    (cursor : CompactCursor c state index ordinal first) :
    CompactTrace c state (compactRun c first count state) index ordinal first count := by
  induction count generalizing first state with
  | zero =>
    refine ⟨?_, by simpa only [compactRun, Nat.add_zero] using cursor, ?_, ?_, ?_, ?_⟩
    · intro fuel coins
      simp [compactCost, compactRun, Execution.charge]
    · intros
      rfl
    · intros
      rfl
    · intros
      rfl
    · intro level lower upper
      omega
  | succ count ih =>
    have live : first < 16 := by omega
    let level : Fin 16 := ⟨first,live⟩
    let middle := compactLevel c first state
    have step := execute_compact_level c state index ordinal ordinalBound cls level cursor
    have rest := ih middle (first+1) (by omega) step.next
    have total : first+(count+1) = first+1+count := by omega
    have width : siblingDestination ordinal (first+1) =
        siblingDestination ordinal first+siblingWidth first := by
      simp only [siblingDestination, sibling_offset_next, Nat.add_assoc]
    have levels := compact_destination_mono ordinal
    have endFit := all_record_ends_fit ordinal ordinalBound
    have within (l : Nat) (hl : l ≤ 16) : siblingDestination ordinal l ≤ MEMORY_BYTES := by
      exact (levels hl).trans ((record_end ordinal).le.trans endFit)
    have ram : MEMORY_BYTES < 2^64 := by decide
    have writeEnd := within (first+1) (by omega)
    have writeFit : siblingDestination ordinal first+siblingWidth first ≤ 2^64 := by omega
    have data : ByteCopy state middle (siblingAddress index first) (siblingDestination ordinal first)
        (siblingWidth first) := step.bytes
    simp only [compactRun, compactCost]
    refine ⟨step.run.next rest.run, by rw [total]; exact rest.next,
      fun reg a b q q1 q2 => (rest.register reg a b q q1 q2).trans (step.register reg a b q q1 q2),
      fun address below => (rest.input address below).trans (step.input address below), ?_, ?_⟩
    · intro address fit outside
      rw [total] at outside
      have firstBelow := levels (show first ≤ first+1 by omega)
      have nextBelow := levels (show first+1 ≤ first+1+count by omega)
      exact (rest.frame address fit (outside.imp (by omega) id)).trans
        (compact_field_outside data address fit writeFit (outside.imp id (by omega)))
    · intro l low hi byte valid
      by_cases initial : l = first
      · subst l
        have left : siblingDestination ordinal first+byte < siblingDestination ordinal (first+1) := by omega
        exact (rest.frame _ (by omega) (Or.inl left)).trans (data.copied byte valid)
      · have later := rest.fields l (by omega) (by omega) byte valid
        have srcFit := (all_sibling_copies_fit index ordinal l ordinalBound (by omega)).2.2.1
        have inputBefore : siblingAddress index l+byte < siblingDestination ordinal first := by
          have srcBound := Opening.lower_swap_bound index l
          have heapEnd := Opening.heap_before_nonces
          have nonceEnd := Opening.nonces_end_at_indices
          have order := Opening.indices_before_records
          have small : siblingWidth l ≤ 32 := by unfold siblingWidth; split <;> decide
          unfold siblingAddress siblingDestination recordBase
          omega
        exact later.trans (compact_field_outside data _ (by omega) writeFit (Or.inl inputBefore))

/-! ### Dispatch -/

/-- After the nonce setup: the dispatch stub, with the nonce source in `x7` and the raw index in `x6`. -/
structure CompactStart (state : MachineState) (index : Index) (ordinal : Nat) : Prop where
  pc : state.pc = BitVec.ofNat 64 (4096+4*dispatchBase)
  source : state.getReg .x7 = BitVec.ofNat 64 (nonceAddress index)
  heap : state.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  raw : state.getReg .x6 = BitVec.ofNat 64 index.val
  leaves : state.getReg .x19 = BitVec.ofNat 64 LENGTH
  dest : state.getReg .x21 = BitVec.ofNat 64 (recordBase ordinal)

/-- The start of one class's block. -/
structure BlockStart (c : Fin 4) (state : MachineState) (index : Index) (ordinal : Nat) : Prop where
  pc : state.pc = BitVec.ofNat 64 (4096+4*compactBase c)
  source : state.getReg .x7 = BitVec.ofNat 64 (nonceAddress index)
  heap : state.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  raw : state.getReg .x6 = BitVec.ofNat 64 index.val
  leaves : state.getReg .x19 = BitVec.ofNat 64 LENGTH
  dest : state.getReg .x21 = BitVec.ofNat 64 (recordBase ordinal)

def dispatchBranch (c : Fin 4) : Instr := if c.val % 2 = 1 then .BLT .x31 .x0 8 else .BNE .x31 .x0 8

def dispatchSecond (c : Fin 4) : Nat := if c.val % 2 = 1 then dispatchBase + 6 else dispatchBase + 2

def dispatchSlot (c : Fin 4) : Nat :=
  match c.val with
  | 0 => 4
  | 1 => 8
  | 2 => 5
  | _ => 9

set_option maxRecDepth 16384 in
theorem dispatch_code_0 : (openingImage.code[dispatchBase]?).bind Opening.decodeBase = some (.SLLI .x31 .x21 62) ∧
    (openingImage.code[dispatchBase+1]?).bind Opening.decodeBase = some (.BNE .x31 .x0 20) ∧
    (openingImage.code[dispatchSecond (⟨0, by decide⟩ : Fin 4)]?).bind Opening.decodeBase = some (.SLLI .x31 .x21 61) ∧
    (openingImage.code[dispatchSecond (⟨0, by decide⟩ : Fin 4)+1]?).bind Opening.decodeBase = some (dispatchBranch (⟨0, by decide⟩ : Fin 4)) ∧
    (openingImage.code[dispatchBase+dispatchSlot (⟨0, by decide⟩ : Fin 4)]?).bind Opening.decodeBase =
      some (.JAL .x0 (BitVec.ofNat 21 (dispatchJump (⟨0, by decide⟩ : Fin 4)))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem dispatch_code_1 : (openingImage.code[dispatchBase]?).bind Opening.decodeBase = some (.SLLI .x31 .x21 62) ∧
    (openingImage.code[dispatchBase+1]?).bind Opening.decodeBase = some (.BNE .x31 .x0 20) ∧
    (openingImage.code[dispatchSecond (⟨1, by decide⟩ : Fin 4)]?).bind Opening.decodeBase = some (.SLLI .x31 .x21 61) ∧
    (openingImage.code[dispatchSecond (⟨1, by decide⟩ : Fin 4)+1]?).bind Opening.decodeBase = some (dispatchBranch (⟨1, by decide⟩ : Fin 4)) ∧
    (openingImage.code[dispatchBase+dispatchSlot (⟨1, by decide⟩ : Fin 4)]?).bind Opening.decodeBase =
      some (.JAL .x0 (BitVec.ofNat 21 (dispatchJump (⟨1, by decide⟩ : Fin 4)))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem dispatch_code_2 : (openingImage.code[dispatchBase]?).bind Opening.decodeBase = some (.SLLI .x31 .x21 62) ∧
    (openingImage.code[dispatchBase+1]?).bind Opening.decodeBase = some (.BNE .x31 .x0 20) ∧
    (openingImage.code[dispatchSecond (⟨2, by decide⟩ : Fin 4)]?).bind Opening.decodeBase = some (.SLLI .x31 .x21 61) ∧
    (openingImage.code[dispatchSecond (⟨2, by decide⟩ : Fin 4)+1]?).bind Opening.decodeBase = some (dispatchBranch (⟨2, by decide⟩ : Fin 4)) ∧
    (openingImage.code[dispatchBase+dispatchSlot (⟨2, by decide⟩ : Fin 4)]?).bind Opening.decodeBase =
      some (.JAL .x0 (BitVec.ofNat 21 (dispatchJump (⟨2, by decide⟩ : Fin 4)))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem dispatch_code_3 : (openingImage.code[dispatchBase]?).bind Opening.decodeBase = some (.SLLI .x31 .x21 62) ∧
    (openingImage.code[dispatchBase+1]?).bind Opening.decodeBase = some (.BNE .x31 .x0 20) ∧
    (openingImage.code[dispatchSecond (⟨3, by decide⟩ : Fin 4)]?).bind Opening.decodeBase = some (.SLLI .x31 .x21 61) ∧
    (openingImage.code[dispatchSecond (⟨3, by decide⟩ : Fin 4)+1]?).bind Opening.decodeBase = some (dispatchBranch (⟨3, by decide⟩ : Fin 4)) ∧
    (openingImage.code[dispatchBase+dispatchSlot (⟨3, by decide⟩ : Fin 4)]?).bind Opening.decodeBase =
      some (.JAL .x0 (BitVec.ofNat 21 (dispatchJump (⟨3, by decide⟩ : Fin 4)))) := by
  decide +kernel

theorem dispatch_code : ∀ c : Fin 4, (openingImage.code[dispatchBase]?).bind Opening.decodeBase = some (.SLLI .x31 .x21 62) ∧
    (openingImage.code[dispatchBase+1]?).bind Opening.decodeBase = some (.BNE .x31 .x0 20) ∧
    (openingImage.code[dispatchSecond c]?).bind Opening.decodeBase = some (.SLLI .x31 .x21 61) ∧
    (openingImage.code[dispatchSecond c+1]?).bind Opening.decodeBase = some (dispatchBranch c) ∧
    (openingImage.code[dispatchBase+dispatchSlot c]?).bind Opening.decodeBase =
      some (.JAL .x0 (BitVec.ofNat 21 (dispatchJump c))) := by
  intro c
  match c with
  | ⟨0, _⟩ => exact dispatch_code_0
  | ⟨1, _⟩ => exact dispatch_code_1
  | ⟨2, _⟩ => exact dispatch_code_2
  | ⟨3, _⟩ => exact dispatch_code_3
  | ⟨n+4, h⟩ => exact absurd h (by omega)

/-- `slli x31, x21, 62`; `bne x31, x0, +20`; `slli x31, x21, 61`; `bne`/`blt x31, x0, +8`; the class's `jal`. -/
def dispatchStep (c : Fin 4) (state : MachineState) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr state (.SLLI .x31 .x21 62))
    (.BNE .x31 .x0 20)) (.SLLI .x31 .x21 61)) (dispatchBranch c)) (.JAL .x0 (BitVec.ofNat 21 (dispatchJump c)))

private theorem branch_reg (s : MachineState) (i : Instr) (r : Reg)
    (h : i = .BNE .x31 .x0 20 ∨ i = .BNE .x31 .x0 8 ∨ i = .BLT .x31 .x0 8) :
    (execInstrBr s i).getReg r = s.getReg r := by
  rcases h with rfl | rfl | rfl <;> simp only [execInstrBr] <;> split <;> simp [MachineState.getReg_setPC]

private theorem branch_mem (s : MachineState) (i : Instr)
    (h : i = .BNE .x31 .x0 20 ∨ i = .BNE .x31 .x0 8 ∨ i = .BLT .x31 .x0 8) :
    (execInstrBr s i).mem = s.mem := by
  rcases h with rfl | rfl | rfl <;> simp only [execInstrBr] <;> split <;> rfl

private theorem bne_pc (s : MachineState) (a b : Reg) (o : BitVec 13) :
    (execInstrBr s (.BNE a b o)).pc = if s.getReg a != s.getReg b then s.pc + signExtend13 o else s.pc + 4 := by
  simp only [execInstrBr]
  split <;> rfl

private theorem blt_pc (s : MachineState) (a b : Reg) (o : BitVec 13) :
    (execInstrBr s (.BLT a b o)).pc = if BitVec.slt (s.getReg a) (s.getReg b) then s.pc + signExtend13 o else s.pc + 4 := by
  simp only [execInstrBr]
  split <;> rfl

theorem shift62 (R : Nat) (fit : R < 2^64) :
    BitVec.ofNat 64 R <<< (62 : BitVec 6).toNat = BitVec.ofNat 64 ((R % 4) * 2^62) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt fit]
  simp
  omega

theorem shift61 (R : Nat) (fit : R < 2^64) :
    BitVec.ofNat 64 R <<< (61 : BitVec 6).toNat = BitVec.ofNat 64 ((R % 8) * 2^61) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt fit]
  simp
  omega

theorem record_fit (ordinal : Nat) (bounded : ordinal < LENGTH) : recordBase ordinal < 2^64 := by
  have endFit := all_record_ends_fit ordinal bounded
  have ram : MEMORY_BYTES < 2^64 := by decide
  have : recordBase ordinal ≤ recordBase (ordinal+1) := by unfold recordBase recordBytes; omega
  omega

theorem execute_dispatch (c : Fin 4) (state : MachineState) (index : Index) (ordinal : Nat)
    (bounded : ordinal < LENGTH) (cls : recordBase ordinal % 8 = 2*c.val)
    (start : CompactStart state index ordinal) :
    RunsOpeningBlock state (dispatchStep c state) 5 ∧ BlockStart c (dispatchStep c state) index ordinal ∧
    (∀ reg, reg ≠ .x31 → (dispatchStep c state).getReg reg = state.getReg reg) ∧
    (dispatchStep c state).mem = state.mem := by
  have fit := record_fit ordinal bounded
  obtain ⟨c0, c1, c2, c3, c4⟩ := dispatch_code c
  let a := execInstrBr state (.SLLI .x31 .x21 62)
  let b := execInstrBr a (.BNE .x31 .x0 20)
  let d := execInstrBr b (.SLLI .x31 .x21 61)
  let e := execInstrBr d (dispatchBranch c)
  have isBranch : dispatchBranch c = .BNE .x31 .x0 20 ∨ dispatchBranch c = .BNE .x31 .x0 8 ∨
      dispatchBranch c = .BLT .x31 .x0 8 := by
    unfold dispatchBranch; split <;> simp
  have apc : a.pc = BitVec.ofNat 64 (4096+4*(dispatchBase+1)) := by
    change (execInstrBr state _).pc = _
    simp only [execInstrBr, pc_setPC']
    rw [start.pc]
    rfl
  have aReg (reg : Reg) (keep : reg ≠ .x31) : a.getReg reg = state.getReg reg := by
    change (execInstrBr state _).getReg reg = _
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm keep)]
  have a31 : a.getReg .x31 = BitVec.ofNat 64 ((2*c.val % 4) * 2^62) := by
    change (execInstrBr state _).getReg .x31 = _
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0)]
    rw [start.dest, shift62 _ fit, show recordBase ordinal % 4 = 2*c.val % 4 by omega]
  have bpc : b.pc = BitVec.ofNat 64 (4096+4*dispatchSecond c) := by
    change (execInstrBr a (.BNE .x31 .x0 20)).pc = _
    rw [bne_pc, a31, apc, show a.getReg .x0 = 0#64 from rfl]
    fin_cases c <;> decide +kernel
  have bReg (reg : Reg) : b.getReg reg = a.getReg reg := branch_reg a _ reg (Or.inl rfl)
  have dpc : d.pc = BitVec.ofNat 64 (4096+4*(dispatchSecond c+1)) := by
    change (execInstrBr b _).pc = _
    simp only [execInstrBr, pc_setPC']
    rw [bpc, show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, pc_step _ _ (by fin_cases c <;> decide)]
    congr 1
  have dReg (reg : Reg) (keep : reg ≠ .x31) : d.getReg reg = state.getReg reg := by
    change (execInstrBr b _).getReg reg = _
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm keep)]
    rw [bReg]
    exact aReg reg keep
  have d31 : d.getReg .x31 = BitVec.ofNat 64 ((2*c.val) * 2^61) := by
    change (execInstrBr b _).getReg .x31 = _
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0)]
    rw [bReg, aReg .x21 (by decide), start.dest, shift61 _ fit, cls]
  have epc : e.pc = BitVec.ofNat 64 (4096+4*(dispatchBase+dispatchSlot c)) := by
    change (execInstrBr d (dispatchBranch c)).pc = _
    have x0 : d.getReg .x0 = 0#64 := rfl
    fin_cases c
    · change (execInstrBr d (.BNE .x31 .x0 8)).pc = _; rw [bne_pc, d31, dpc, x0]; decide +kernel
    · change (execInstrBr d (.BLT .x31 .x0 8)).pc = _; rw [blt_pc, d31, dpc, x0]; decide +kernel
    · change (execInstrBr d (.BNE .x31 .x0 8)).pc = _; rw [bne_pc, d31, dpc, x0]; decide +kernel
    · change (execInstrBr d (.BLT .x31 .x0 8)).pc = _; rw [blt_pc, d31, dpc, x0]; decide +kernel
  have eReg (reg : Reg) (keep : reg ≠ .x31) : e.getReg reg = state.getReg reg :=
    (branch_reg d _ reg isBranch).trans (dReg reg keep)
  have stepped (s : MachineState) : ordinaryStep s (.base (dispatchBranch c)) = some (execInstrBr s (dispatchBranch c)) := by
    rcases isBranch with h | h | h <;> rw [h] <;> rfl
  have cyc : instructionCycles (.base (dispatchBranch c)) = 1 := by
    rcases isBranch with h | h | h <;> rw [h] <;> rfl
  have run : RunsOpeningBlock state (dispatchStep c state) 5 := by
    intro fuel coins
    have f0 := compact_fetch state dispatchBase _ (by decide) start.pc c0
    have f1 := compact_fetch a (dispatchBase+1) _ (by decide) apc c1
    have f2 := compact_fetch b (dispatchSecond c) _ (by fin_cases c <;> decide) bpc c2
    have f3 := compact_fetch d (dispatchSecond c+1) _ (by fin_cases c <;> decide) dpc c3
    have f4 := compact_fetch e (dispatchBase+dispatchSlot c) _ (by fin_cases c <;> decide) epc c4
    rw [show 5 + fuel = ((((fuel+1)+1)+1)+1)+1 by omega, execute_ordinary_step _ _ _ _ _ _ f0 rfl,
      execute_ordinary_step _ _ _ _ _ _ f1 rfl, execute_ordinary_step _ _ _ _ _ _ f2 rfl,
      execute_ordinary_step _ _ _ _ _ _ f3 (stepped d), execute_ordinary_step _ _ _ _ _ _ f4 rfl]
    simp only [bind_assoc, pure_bind, Execution.charge, Nat.zero_add, ← Nat.add_assoc, cyc]
    rfl
  have fReg (reg : Reg) (keep : reg ≠ .x31) : (dispatchStep c state).getReg reg = state.getReg reg := by
    change (execInstrBr e (.JAL .x0 _)).getReg reg = _
    simp only [execInstrBr, MachineState.getReg_setPC, setReg_x0]
    exact eReg reg keep
  have fMem : (dispatchStep c state).mem = state.mem := by
    change (execInstrBr e (.JAL .x0 _)).mem = _
    simp only [execInstrBr, mem_setPC', setReg_x0]
    change (execInstrBr d (dispatchBranch c)).mem = _
    rw [branch_mem d _ isBranch]
    change (execInstrBr b _).mem = _
    simp only [execInstrBr, mem_setPC', mem_setReg]
    change (execInstrBr a (.BNE .x31 .x0 20)).mem = _
    rw [branch_mem a _ (Or.inl rfl)]
    change (execInstrBr state _).mem = _
    simp only [execInstrBr, mem_setPC', mem_setReg]
  refine ⟨run, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fReg, fMem⟩
  · change (execInstrBr e (.JAL .x0 _)).pc = _
    simp only [execInstrBr, pc_setPC', setReg_x0]
    rw [epc]
    fin_cases c <;> decide +kernel
  · exact (fReg .x7 (by decide)).trans start.source
  · exact (fReg .x9 (by decide)).trans start.heap
  · exact (fReg .x6 (by decide)).trans start.raw
  · exact (fReg .x19 (by decide)).trans start.leaves
  · exact (fReg .x21 (by decide)).trans start.dest

/-! ### The whole block -/

def compactNonce (c : Fin 4) (state : MachineState) : MachineState := chunkRunD 0 0 (nonceWs c) state

def compactEntry (state : MachineState) : MachineState := execInstrBr state (.ADD .x6 .x6 .x19)

def compactExit (c : Fin 4) (state : MachineState) : MachineState :=
  execInstrBr (execInstrBr state (.ADDI .x21 .x21 (BitVec.ofNat 12 recordBytes)))
    (.JAL .x0 (BitVec.ofNat 21 (compactExitJump c)))

def compactLower (c : Fin 4) (state : MachineState) : MachineState :=
  compactExit c (compactRun c 0 16 (compactEntry (compactNonce c state)))

theorem compact_total_cost (c : Fin 4) :
    2*(nonceWs c).length + 1 + compactCost c 0 16 + 2 = compactTotal c := by
  fin_cases c <;> decide

theorem nonce_ws_facts : ∀ c : Fin 4,
    ChunksAligned (nonceAlign c) 0 (nonceWs c) ∧ chunkBytes (nonceWs c) = 16 ∧
      halves (nonceWs c) * 2 = 16 ∧ (nonceWs c).length ≤ 8 := by
  decide

set_option maxRecDepth 16384 in
theorem compact_nonce_code_0 : CodeAt (compactBase (⟨0, by decide⟩ : Fin 4)) (chunkInstrsD 0 0 (nonceWs (⟨0, by decide⟩ : Fin 4))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_nonce_code_1 : CodeAt (compactBase (⟨1, by decide⟩ : Fin 4)) (chunkInstrsD 0 0 (nonceWs (⟨1, by decide⟩ : Fin 4))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_nonce_code_2 : CodeAt (compactBase (⟨2, by decide⟩ : Fin 4)) (chunkInstrsD 0 0 (nonceWs (⟨2, by decide⟩ : Fin 4))) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_nonce_code_3 : CodeAt (compactBase (⟨3, by decide⟩ : Fin 4)) (chunkInstrsD 0 0 (nonceWs (⟨3, by decide⟩ : Fin 4))) := by
  decide +kernel

theorem compact_nonce_code : ∀ c : Fin 4, CodeAt (compactBase c) (chunkInstrsD 0 0 (nonceWs c)) := by
  intro c
  match c with
  | ⟨0, _⟩ => exact compact_nonce_code_0
  | ⟨1, _⟩ => exact compact_nonce_code_1
  | ⟨2, _⟩ => exact compact_nonce_code_2
  | ⟨3, _⟩ => exact compact_nonce_code_3
  | ⟨n+4, h⟩ => exact absurd h (by omega)

theorem entry_word (c : Fin 4) : entryWord c = compactBase c + 2*(nonceWs c).length := by
  fin_cases c <;> rfl

theorem execute_compact (c : Fin 4) (state : MachineState) (index : Index) (ordinal : Nat)
    (ordinalBound : ordinal < LENGTH) (cls : recordBase ordinal % 8 = 2*c.val)
    (start : BlockStart c state index ordinal) :
    RunsOpeningBlock state (compactLower c state) (compactTotal c) ∧
    LowerCursor (compactLower c state) index ordinal 16 ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x21 → reg ≠ .x31 → reg ≠ .x1 → reg ≠ .x2 →
      (compactLower c state).getReg reg = state.getReg reg) ∧
    (∀ address < proofBase,
      (compactLower c state).getMem (BitVec.ofNat 64 address) = state.getMem (BitVec.ofNat 64 address)) ∧
    (∀ address < 2^64,
      address < recordBase ordinal ∨ recordBase (ordinal+1) ≤ address →
      (compactLower c state).getByte (BitVec.ofNat 64 address) = state.getByte (BitVec.ofNat 64 address)) ∧
    (∀ byte < 16, (compactLower c state).getByte (BitVec.ofNat 64 (recordBase ordinal+byte)) =
      state.getByte (BitVec.ofNat 64 (nonceAddress index+byte))) ∧
    (∀ level < 16, ∀ byte < siblingWidth level,
      (compactLower c state).getByte (BitVec.ofNat 64 (siblingDestination ordinal level+byte)) =
        state.getByte (BitVec.ofNat 64 (siblingAddress index level+byte))) := by
  let n := compactNonce c state
  let e := compactEntry n
  let r := compactRun c 0 16 e
  have ram : MEMORY_BYTES < 2^64 := by decide
  have ram8 : MEMORY_BYTES + 8 < 2^64 := by decide
  obtain ⟨nAligned, nBytes, nHalves, nLen⟩ := nonce_ws_facts c
  have ⟨_, _, nonceFit, recFit⟩ := all_nonce_copies_fit index ordinal ordinalBound
  have nSrcAligned : nonceAddress index % 8 = 0 := by
    unfold nonceAddress Opening.nonceBase; have : trapdoorBase % 8 = 0 := by decide
    omega
  have nda := nonce_dest_aligned c ordinal cls
  have ew := entry_word c
  have far : nonceAddress index + 8 ≤ recordBase ordinal + 0 := by omega
  have rfit : recordBase ordinal + 0 + 0 + 16 + 8 < 2^64 := by omega
  have baseBound : compactBase c + 2*(nonceWs c).length < 16384 := by
    have := level_bound c 0 (by decide)
    have ew := entry_word c
    simp only [levelStart] at this
    omega
  have nRun : RunsOpeningBlock state n (2*(nonceWs c).length) :=
    chunksD_run 0 0 (nonceWs c) (compactBase c) state (nonceAddress index) (recordBase ordinal) (nonceAlign c)
      start.pc baseBound (compact_nonce_code c) start.source start.dest nAligned nSrcAligned nda
      (by rw [nBytes]; omega) (by rw [nBytes]; omega) (by rw [nBytes]; omega)
  have nReg (reg : Reg) (keep : reg ≠ .x31) : n.getReg reg = state.getReg reg :=
    chunksD_register _ _ _ state reg keep
  have npc : n.pc = BitVec.ofNat 64 (4096+4*entryWord c) := by
    change (chunkRunD 0 0 (nonceWs c) state).pc = _
    rw [chunksD_pc, start.pc, entry_word]
    bv_omega
  have nMem := chunksD_memory 0 0 (nonceWs c) state (nonceAddress index) (recordBase ordinal) (nonceAlign c)
    start.source start.dest nAligned nSrcAligned nda (by rw [nBytes]; omega) far (by rw [nBytes]; exact rfit)
  obtain ⟨nCopied, nFrame⟩ := forward_disjoint_memory (halves (nonceWs c)) state (nonceAddress index)
    (recordBase ordinal) (by omega) (by omega) (by omega) (by omega) (by omega)
  have nMem' : n.mem = (copyLoopMemory false (halves (nonceWs c)) state (BitVec.ofNat 64 (nonceAddress index))
      (BitVec.ofNat 64 (recordBase ordinal))).mem := by
    change (chunkRunD 0 0 (nonceWs c) state).mem = _
    simpa only [Nat.add_zero] using nMem
  have epc : e.pc = BitVec.ofNat 64 (4096+4*levelStart c 0) := by
    change (execInstrBr n (.ADD .x6 .x6 .x19)).pc = _
    simp only [execInstrBr, pc_setPC']
    rw [npc, show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, pc_step _ _ (by omega)]
    rfl
  have eReg (reg : Reg) (keep : reg ≠ .x6) : e.getReg reg = n.getReg reg := by
    change (execInstrBr n (.ADD .x6 .x6 .x19)).getReg reg = _
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm keep)]
  have eMem : e.mem = n.mem := by
    change (execInstrBr n (.ADD .x6 .x6 .x19)).mem = _
    simp only [execInstrBr, mem_setPC', mem_setReg]
  have eNode : e.getReg .x6 = BitVec.ofNat 64 (lowerNode index 0) := by
    change (execInstrBr n (.ADD .x6 .x6 .x19)).getReg .x6 = _
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x6 ≠ .x0)]
    rw [nReg .x6 (by decide), nReg .x19 (by decide), start.raw, start.leaves, ← BitVec.ofNat_add]
    simp [lowerNode, Nat.add_comm]
  have entryRun : RunsOpeningBlock n e 1 := by
    intro fuel coins
    have f := compact_fetch n (entryWord c) (.ADD .x6 .x6 .x19) (by omega) npc (compact_entry_code c)
    rw [Nat.add_comm, execute_ordinary_step _ _ _ _ _ _ f rfl]
    rfl
  have cursor : CompactCursor c e index ordinal 0 :=
    ⟨epc, (eReg .x9 (by decide)).trans ((nReg .x9 (by decide)).trans start.heap), eNode,
      (eReg .x21 (by decide)).trans ((nReg .x21 (by decide)).trans start.dest)⟩
  have trace := execute_compact_levels c e index ordinal 0 16 ordinalBound cls (by decide) cursor
  have rpc := trace.next.pc
  have exitCode := compact_exit_code c
  have lb16 := level_bound c 16 (by decide)
  let a := execInstrBr r (.ADDI .x21 .x21 (BitVec.ofNat 12 recordBytes))
  have apc : a.pc = BitVec.ofNat 64 (4096+4*(levelStart c 16+1)) := by
    change (execInstrBr r _).pc = _
    simp only [execInstrBr, pc_setPC', Nat.zero_add] at rpc ⊢
    rw [rpc, show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, pc_step _ _ (by omega)]
    congr 1
  have exitRun : RunsOpeningBlock r (compactLower c state) 2 := by
    intro fuel coins
    have f0 := compact_fetch r (levelStart c 16) (.ADDI .x21 .x21 (BitVec.ofNat 12 recordBytes))
      (by omega) (by simpa only [Nat.zero_add] using rpc) (by simpa [compactExitCode] using exitCode ⟨0, by simp [compactExitCode]⟩)
    have f1 := compact_fetch a (levelStart c 16+1) (.JAL .x0 (BitVec.ofNat 21 (compactExitJump c)))
      (by omega) apc (by simpa [compactExitCode] using exitCode ⟨1, by simp [compactExitCode]⟩)
    rw [show 2 + fuel = (fuel+1)+1 by omega, execute_ordinary_step _ _ _ _ _ _ f0 rfl,
      execute_ordinary_step _ _ _ _ _ _ f1 rfl]
    simp only [bind_assoc, pure_bind, Execution.charge, Nat.zero_add, ← Nat.add_assoc]
    rfl
  have xReg (reg : Reg) (keep : reg ≠ .x21) : (compactLower c state).getReg reg = r.getReg reg := by
    change (execInstrBr (execInstrBr r _) (.JAL .x0 _)).getReg reg = _
    simp only [execInstrBr, MachineState.getReg_setPC, setReg_x0, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm keep)]
  have xMem : (compactLower c state).mem = r.mem := by
    change (execInstrBr (execInstrBr r _) (.JAL .x0 _)).mem = _
    simp only [execInstrBr, mem_setPC', mem_setReg, setReg_x0]
  have start16 : siblingDestination ordinal 0 = recordBase ordinal+16 := rfl
  have nByte (address : BitVec 64) (outside : ∀ i < 16, address ≠ BitVec.ofNat 64 (recordBase ordinal+i)) :
      n.getByte address = state.getByte address := by
    have := nFrame address (fun i hi => outside i (by omega))
    simpa only [MachineState.getByte, MachineState.getMem, nMem'] using this
  have endRec : siblingDestination ordinal 16 = recordBase (ordinal+1) := record_end ordinal
  have recGrow : recordBase ordinal + 16 ≤ recordBase (ordinal+1) := by
    unfold recordBase recordBytes; omega
  have endFit := all_record_ends_fit ordinal ordinalBound
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← compact_total_cost]
    exact ((nRun.next entryRun).next trace.run).next exitRun
  · change (execInstrBr (execInstrBr r _) (.JAL .x0 _)).pc = _
    simp only [execInstrBr, pc_setPC', pc_setReg', setReg_x0]
    simp only [Nat.zero_add] at rpc
    rw [rpc]
    fin_cases c <;> decide
  · rw [xReg .x9 (by decide)]
    exact trace.next.heap
  · rw [xReg .x6 (by decide)]
    exact trace.next.node
  · change (execInstrBr (execInstrBr r _) (.JAL .x0 _)).getReg .x21 = _
    simp only [execInstrBr, MachineState.getReg_setPC, setReg_x0, MachineState.getReg_setReg_eq (by decide : Reg.x21 ≠ .x0)]
    rw [trace.next.dest, show signExtend12 (BitVec.ofNat 12 recordBytes) = BitVec.ofNat 64 recordBytes from
      sign_small recordBytes (by decide), ← BitVec.ofNat_add]
    rfl
  · intro reg a' b q d d1 d2
    rw [xReg reg q, trace.register reg a' b d d1 d2, eReg reg a', nReg reg d]
  · intro address below
    have l1 : r.getMem (BitVec.ofNat 64 address) = e.getMem (BitVec.ofNat 64 address) := trace.input address below
    have above : proofBase ≤ recordBase ordinal := by unfold recordBase; omega
    have l2 := copyLoop_words_before (halves (nonceWs c)) state (nonceAddress index) (recordBase ordinal)
      proofBase address below above (by decide) (by omega)
    simp only [MachineState.getMem, xMem, eMem, nMem'] at l1 ⊢
    rw [l1]
    exact l2
  · intro address fit outside
    have mid := trace.frame address fit (by rw [start16, endRec]; omega)
    have pre := nByte (BitVec.ofNat 64 address) (by
      intro i hi same
      have := congrArg BitVec.toNat same
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega)
    simp only [MachineState.getByte, MachineState.getMem, xMem, eMem] at mid pre ⊢
    rw [mid]
    exact pre
  · intro byte inside
    have mid := trace.frame (recordBase ordinal+byte) (by omega) (Or.inl (by rw [start16]; omega))
    have cp := nCopied byte (by omega)
    simp only [MachineState.getByte, MachineState.getMem, xMem, eMem, nMem'] at mid cp ⊢
    rw [mid]
    exact cp
  · intro level bound byte inside
    have fl := trace.fields level (Nat.zero_le _) bound byte inside
    have before : siblingAddress index level+byte < recordBase ordinal := by
      have nodeBound := Opening.lower_swap_bound index level
      have heapEnd := Opening.heap_before_nonces
      have nonceEnd := Opening.nonces_end_at_indices
      have indicesEnd := Opening.indices_before_records
      have roomy : siblingWidth level ≤ 32 := by unfold siblingWidth; split <;> decide
      unfold siblingAddress recordBase
      omega
    have srcFit := (all_sibling_copies_fit index ordinal level ordinalBound bound).2.2.1
    have pre := nByte (BitVec.ofNat 64 (siblingAddress index level+byte)) (by
      intro i hi same
      have := congrArg BitVec.toNat same
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega)
    simp only [MachineState.getByte, MachineState.getMem, xMem, eMem] at fl pre ⊢
    rw [fl]
    exact pre

end TwoPermutationPrototype.PackedOpening
