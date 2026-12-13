import CommitGolfCandidate.TwoPermutationPackedOpeningSiblingRun

/-! The compact lower run. One straight-line block appended to the opening image copies all
sixteen lower siblings of a record. For each level it computes the sibling address (`XORI`,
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
    (bounded : index < 4096) (pc : state.pc = BitVec.ofNat 64 (4096+4*index))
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
    (pc : s.pc = BitVec.ofNat 64 (4096+4*start)) (inside : start + 1 < 4096)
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
    (pc : s.pc = BitVec.ofNat 64 (4096+4*start)) (inside : start + 2*ws.length < 4096)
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

/-! ### The blocks -/

/-- Word of the dispatch stub (the nonce copy's jump target). -/
def dispatchBase : Nat := 1500

/-- First word of each class's block: `odd` records start four bytes past a doubleword. -/
def compactBase (odd : Bool) : Nat := if odd then 1777 else 1504

def evenWs (level : Nat) : List Width :=
  match level with
  | 0 => [.d, .d, .d, .d]
  | 1 => [.d, .d, .d, .d]
  | 2 => [.d, .d, .d, .d]
  | 3 => [.d, .d, .d, .d]
  | 4 => [.d, .d, .d, .d]
  | 5 => [.d, .d, .d, .d]
  | 6 => [.d, .d, .d, .d]
  | 7 => [.d, .d, .d, .d]
  | 8 => [.d, .d, .d, .d]
  | 9 => [.d, .d, .d, .d]
  | 10 => [.d, .d, .d, .w, .h]
  | 11 => [.h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h]
  | 12 => [.w, .w, .w, .w, .w, .w, .w, .h]
  | 13 => [.h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h]
  | 14 => [.d, .d, .d, .w, .h]
  | 15 => [.h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h]
  | _ => []

def oddWs (level : Nat) : List Width :=
  match level with
  | 0 => [.w, .w, .w, .w, .w, .w, .w, .w]
  | 1 => [.w, .w, .w, .w, .w, .w, .w, .w]
  | 2 => [.w, .w, .w, .w, .w, .w, .w, .w]
  | 3 => [.w, .w, .w, .w, .w, .w, .w, .w]
  | 4 => [.w, .w, .w, .w, .w, .w, .w, .w]
  | 5 => [.w, .w, .w, .w, .w, .w, .w, .w]
  | 6 => [.w, .w, .w, .w, .w, .w, .w, .w]
  | 7 => [.w, .w, .w, .w, .w, .w, .w, .w]
  | 8 => [.w, .w, .w, .w, .w, .w, .w, .w]
  | 9 => [.w, .w, .w, .w, .w, .w, .w, .w]
  | 10 => [.w, .w, .w, .w, .w, .w, .w, .h]
  | 11 => [.h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h]
  | 12 => [.d, .d, .d, .w, .h]
  | 13 => [.h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h]
  | 14 => [.w, .w, .w, .w, .w, .w, .w, .h]
  | 15 => [.h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h, .h]
  | _ => []

def evenAlign (level : Nat) : Nat :=
  match level with
  | 0 => 8
  | 1 => 8
  | 2 => 8
  | 3 => 8
  | 4 => 8
  | 5 => 8
  | 6 => 8
  | 7 => 8
  | 8 => 8
  | 9 => 8
  | 10 => 8
  | 11 => 2
  | 12 => 4
  | 13 => 2
  | 14 => 8
  | 15 => 2
  | _ => 8

def oddAlign (level : Nat) : Nat :=
  match level with
  | 0 => 4
  | 1 => 4
  | 2 => 4
  | 3 => 4
  | 4 => 4
  | 5 => 4
  | 6 => 4
  | 7 => 4
  | 8 => 4
  | 9 => 4
  | 10 => 4
  | 11 => 2
  | 12 => 8
  | 13 => 2
  | 14 => 4
  | 15 => 2
  | _ => 8

/-- The chunk plan of each level. -/
def compactWs (odd : Bool) (level : Nat) : List Width := if odd then oddWs level else evenWs level

/-- Destination alignment of each level's field. -/
def compactAlign (odd : Bool) (level : Nat) : Nat := if odd then oddAlign level else evenAlign level

def levelLength (odd : Bool) (level : Nat) : Nat := 4 + 2 * (compactWs odd level).length

def levelStart (odd : Bool) : Nat → Nat
  | 0 => compactBase odd + 1
  | l+1 => levelStart odd l + levelLength odd l

/-- Word offset of the final jump's target: the original record tail at `lowerPC 16`. -/
def compactExitJump (odd : Bool) : Nat := if odd then 2097152 - 6084 else 2097152 - 4648

def compactExitCode (odd : Bool) : List Instr :=
  [.ADDI .x21 .x21 (BitVec.ofNat 12 recordBytes), .JAL .x0 (BitVec.ofNat 21 (compactExitJump odd))]

set_option maxRecDepth 16384 in
theorem compact_entry_code : ∀ odd : Bool, (openingImage.code[compactBase odd]?).bind Opening.decodeBase = some (.ADD .x6 .x6 .x19) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_head_code : ∀ odd : Bool, ∀ l : Fin 16, CodeAt (levelStart odd l.val) headCode := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_chunk_code : ∀ odd : Bool, ∀ l : Fin 16,
    CodeAt (levelStart odd l.val+3) (chunkInstrsD (siblingOffset l.val) 0 (compactWs odd l.val)) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_srli_code : ∀ odd : Bool, ∀ l : Fin 16,
    (openingImage.code[levelStart odd l.val+3+2*(compactWs odd l.val).length]?).bind Opening.decodeBase =
      some (.SRLI .x6 .x6 1) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_exit_code : ∀ odd : Bool, CodeAt (levelStart odd 16) (compactExitCode odd) := by
  decide +kernel

theorem level_bound : ∀ odd : Bool, ∀ l, l < 17 → levelStart odd l + 40 < 4096 := by decide

theorem compact_ws_facts : ∀ odd : Bool, ∀ l : Fin 16,
    ChunksAligned (compactAlign odd l.val) 0 (compactWs odd l.val) ∧ chunkBytes (compactWs odd l.val) = siblingWidth l.val ∧
      halves (compactWs odd l.val) * 2 = siblingWidth l.val ∧ (compactWs odd l.val).length ≤ 15 := by
  decide

theorem compact_dest_aligned (odd : Bool) (ordinal : Nat) (parity : ordinal % 2 = if odd then 1 else 0) :
    ∀ l : Fin 16, (recordBase ordinal + siblingOffset l.val) % compactAlign odd l.val = 0 := by
  intro l
  have pa : proofBase % 8 = 0 := by decide
  have offs : ∀ odd : Bool, ∀ l : Fin 16,
      (siblingOffset l.val + (if odd then 4 else 0)) % compactAlign odd l.val = 0 ∧
      (compactAlign odd l.val = 2 ∨ compactAlign odd l.val = 4 ∨ compactAlign odd l.val = 8) := by decide
  obtain ⟨o, al⟩ := offs odd l
  unfold recordBase recordBytes
  generalize compactAlign odd l.val = A at o al ⊢
  generalize siblingOffset l.val = S at o ⊢
  generalize proofBase = P at pa ⊢
  cases odd <;> simp only [ite_true, Bool.false_eq_true, ite_false] at o parity <;>
    rcases al with rfl | rfl | rfl <;> omega

theorem compact_offset_small : ∀ l : Fin 16, siblingOffset l.val + siblingWidth l.val ≤ 2048 := by decide

/-- One level: head, displaced chunks, node halving. -/
def compactLevel (odd : Bool) (level : Nat) (s : MachineState) : MachineState :=
  let h := headPrefix s 3
  let c := chunkRunD (siblingOffset level) 0 (compactWs odd level) h
  execInstrBr c (.SRLI .x6 .x6 1)

structure CompactCursor (odd : Bool) (state : MachineState) (index : Index) (ordinal level : Nat) : Prop where
  pc : state.pc = BitVec.ofNat 64 (4096+4*levelStart odd level)
  heap : state.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  node : state.getReg .x6 = BitVec.ofNat 64 (lowerNode index level)
  dest : state.getReg .x21 = BitVec.ofNat 64 (recordBase ordinal)

structure LevelTrace (odd : Bool) (state : MachineState) (index : Index) (ordinal : Nat) (level : Fin 16) : Prop where
  run : RunsOpeningBlock state (compactLevel odd level.val state) (levelLength odd level.val)
  next : CompactCursor odd (compactLevel odd level.val state) index ordinal (level.val+1)
  bytes : ByteCopy state (compactLevel odd level.val state) (siblingAddress index level.val)
    (siblingDestination ordinal level.val) (siblingWidth level.val)
  register : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x31 →
    (compactLevel odd level.val state).getReg reg = state.getReg reg
  input : ∀ address < proofBase,
    (compactLevel odd level.val state).getMem (BitVec.ofNat 64 address) = state.getMem (BitVec.ofNat 64 address)

theorem execute_compact_level (odd : Bool) (state : MachineState) (index : Index) (ordinal : Nat) (bounded : ordinal < LENGTH)
    (parity : ordinal % 2 = if odd then 1 else 0)
    (level : Fin 16) (cursor : CompactCursor odd state index ordinal level.val) :
    LevelTrace odd state index ordinal level := by
  have limit : MEMORY_BYTES + 8 < 2^64 := by decide
  let h := headPrefix state 3
  let c := chunkRunD (siblingOffset level.val) 0 (compactWs odd level.val) h
  let done := compactLevel odd level.val state
  have head := sibling_head_post state
  have lb := level_bound odd level.val (by omega)
  have lbn := level_bound odd (level.val+1) (by omega)
  obtain ⟨aligned, cb, hb, wl⟩ := compact_ws_facts odd level
  obtain ⟨fit1, fit2, fit3, fit4⟩ := all_sibling_copies_fit index ordinal level.val bounded level.isLt
  have dalign := compact_dest_aligned odd ordinal parity level
  have small := compact_offset_small level
  have headRun : RunsOpeningBlock state h 3 := by
    intro fuel coins
    apply execute_unit_steps (states := headPrefix state)
    intro i inside
    refine ⟨.base (headCode[i]?.getD .EBREAK), ?_, ?_, ?_⟩
    · apply compact_fetch _ (levelStart odd level.val+i) _ (by omega)
      · have offset : BitVec.ofNat 64 (4096+4*levelStart odd level.val) + BitVec.ofNat 64 (4*i) =
            BitVec.ofNat 64 (4096+4*(levelStart odd level.val+i)) := by rw [← BitVec.ofNat_add]; congr 1; omega
        rw [← offset]
        interval_cases i <;> simp [headPrefix, headCode, execInstrBr, cursor.pc, BitVec.add_assoc]
      · have := compact_head_code odd level ⟨i, by simp [headCode]; omega⟩
        interval_cases i <;> simpa [headCode] using this
    · interval_cases i <;> rfl
    · interval_cases i <;> rfl
  have hpc : h.pc = BitVec.ofNat 64 (4096+4*(levelStart odd level.val+3)) := by
    rw [head.1, cursor.pc]; bv_omega
  have src : h.getReg .x7 = BitVec.ofNat 64 (siblingAddress index level.val) :=
    physical_sibling_source state index level.val cursor.heap cursor.node
  have hdest : h.getReg .x21 = BitVec.ofNat 64 (recordBase ordinal) :=
    (head.2.2.2 .x21 (by decide)).trans cursor.dest
  have srcAligned : siblingAddress index level.val % 8 = 0 := by
    unfold siblingAddress; have : trapdoorBase % 8 = 0 := by decide
    omega
  have chunkCode := compact_chunk_code odd level
  have destEq : recordBase ordinal + siblingOffset level.val = siblingDestination ordinal level.val := rfl
  have w8 : 8 ≤ siblingWidth level.val := by unfold siblingWidth; split <;> omega
  have destEq' : siblingDestination ordinal level.val = recordBase ordinal + siblingOffset level.val := rfl
  have chunkRun := chunksD_run (siblingOffset level.val) 0 (compactWs odd level.val) (levelStart odd level.val+3) h
    (siblingAddress index level.val) (recordBase ordinal) (compactAlign odd level.val) hpc
    (by omega) chunkCode src hdest aligned srcAligned dalign (by omega)
    (by rw [cb]; omega) (by rw [cb]; omega)
  have cpc : c.pc = BitVec.ofNat 64 (4096+4*(levelStart odd level.val+3+2*(compactWs odd level.val).length)) := by
    rw [chunksD_pc, hpc]; bv_omega
  have srliDecode := compact_srli_code odd level
  have srliRun : RunsOpeningBlock c done 1 := by
    intro fuel coins
    have f := compact_fetch c _ (.SRLI .x6 .x6 1) (by omega) cpc srliDecode
    rw [Nat.add_comm, execute_ordinary_step _ _ _ _ _ _ f rfl]
    rfl
  have hb' := halves_eq (compactWs odd level.val)
  have cmem := chunksD_memory (siblingOffset level.val) 0 (compactWs odd level.val) h (siblingAddress index level.val)
    (recordBase ordinal) (compactAlign odd level.val) src hdest aligned srcAligned dalign (by rw [cb]; omega)
    (by rw [destEq]; omega) (by rw [cb, destEq]; omega)
  have doneMem : (compactLevel odd level.val state).mem =
      (copyLoopMemory false (halves (compactWs odd level.val)) h (BitVec.ofNat 64 (siblingAddress index level.val))
        (BitVec.ofNat 64 (siblingDestination ordinal level.val))).mem := by
    change (execInstrBr c (.SRLI .x6 .x6 1)).mem = _
    simp only [execInstrBr, mem_setPC', mem_setReg]
    simpa only [Nat.add_zero, destEq] using cmem
  have hmem : h.mem = state.mem := head.2.1
  obtain ⟨copied, frame⟩ := forward_disjoint_memory (halves (compactWs odd level.val)) h
    (siblingAddress index level.val) (siblingDestination ordinal level.val)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have creg (r : Reg) (keep : r ≠ .x31) : c.getReg r = h.getReg r := chunksD_register _ _ _ h r keep
  have doneReg (r : Reg) (keep : r ≠ .x6) : done.getReg r = c.getReg r := by
    change (execInstrBr c (.SRLI .x6 .x6 1)).getReg r = _
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm keep)]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have total : levelLength odd level.val = 3 + 2*(compactWs odd level.val).length + 1 := by
      unfold levelLength; omega
    rw [total]
    exact (headRun.next chunkRun).next srliRun
  · change (execInstrBr c (.SRLI .x6 .x6 1)).pc = _
    simp only [execInstrBr, pc_setPC']
    rw [cpc]
    have hl : levelLength odd level.val = 4 + 2*(compactWs odd level.val).length := rfl
    change _ = BitVec.ofNat 64 (4096+4*(levelStart odd level.val + levelLength odd level.val))
    rw [hl, show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, pc_step _ _ (by omega)]
    apply congrArg
    omega
  · rw [doneReg .x9 (by decide), creg .x9 (by decide), head.2.2.2 .x9 (by decide)]
    exact cursor.heap
  · change (execInstrBr c (.SRLI .x6 .x6 1)).getReg .x6 = _
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x6 ≠ .x0)]
    rw [creg .x6 (by decide), head.2.2.2 .x6 (by decide), cursor.node, Opening.lower_node_next]
    apply BitVec.eq_of_toNat_eq
    have size := Opening.lower_node_bound index level.val
    have length64 : 2*LENGTH < 2^64 := by decide
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show lowerNode index level.val < 2^64 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    rfl
  · rw [doneReg .x21 (by decide), creg .x21 (by decide)]
    exact hdest
  · intro i inside
    have := copied i (by omega)
    simpa only [MachineState.getByte, MachineState.getMem, doneMem, hmem] using this
  · intro address outside
    have := frame address (fun i hi => outside i (by omega))
    simpa only [MachineState.getByte, MachineState.getMem, doneMem, hmem] using this
  · intro reg a b c'
    rw [doneReg reg a, creg reg c', head.2.2.2 reg b]
  · intro address below
    have above : proofBase ≤ siblingDestination ordinal level.val := by unfold siblingDestination recordBase; omega
    have stable := copyLoop_words_before (halves (compactWs odd level.val)) h (siblingAddress index level.val)
      (siblingDestination ordinal level.val) proofBase address below above (by decide) (by omega)
    simpa only [MachineState.getMem, doneMem, hmem] using stable

/-! ### All sixteen levels -/

def compactRun (odd : Bool) (level : Nat) : Nat → MachineState → MachineState
  | 0, state => state
  | left+1, state => compactRun odd (level+1) left (compactLevel odd level state)

def compactCost (odd : Bool) (level : Nat) : Nat → Nat
  | 0 => 0
  | left+1 => levelLength odd level + compactCost odd (level+1) left

structure CompactTrace (odd : Bool) (before after : MachineState) (index : Index) (ordinal first count : Nat) : Prop where
  run : RunsOpeningBlock before after (compactCost odd first count)
  next : CompactCursor odd after index ordinal (first+count)
  register : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x31 →
    after.getReg reg = before.getReg reg
  input : ∀ address < proofBase,
    after.getMem (BitVec.ofNat 64 address) = before.getMem (BitVec.ofNat 64 address)
  frame : ∀ address < 2^64,
    address < siblingDestination ordinal first ∨ siblingDestination ordinal (first+count) ≤ address →
    after.getByte (BitVec.ofNat 64 address) = before.getByte (BitVec.ofNat 64 address)
  fields : ∀ level, first ≤ level → level < first+count → ∀ byte < siblingWidth level,
    after.getByte (BitVec.ofNat 64 (siblingDestination ordinal level+byte)) =
      before.getByte (BitVec.ofNat 64 (siblingAddress index level+byte))

theorem execute_compact_levels (odd : Bool) (state : MachineState) (index : Index) (ordinal first count : Nat)
    (ordinalBound : ordinal < LENGTH) (parity : ordinal % 2 = if odd then 1 else 0) (limit : first+count ≤ 16)
    (cursor : CompactCursor odd state index ordinal first) :
    CompactTrace odd state (compactRun odd first count state) index ordinal first count := by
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
    let middle := compactLevel odd first state
    have step := execute_compact_level odd state index ordinal ordinalBound parity level cursor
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
      fun reg a b c => (rest.register reg a b c).trans (step.register reg a b c),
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

/-- Where the nonce copy lands: the dispatch stub; the node register still holds the raw index. -/
structure CompactStart (state : MachineState) (index : Index) (ordinal : Nat) : Prop where
  pc : state.pc = BitVec.ofNat 64 (4096+4*dispatchBase)
  heap : state.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  raw : state.getReg .x6 = BitVec.ofNat 64 index.val
  leaves : state.getReg .x19 = BitVec.ofNat 64 LENGTH
  dest : state.getReg .x21 = BitVec.ofNat 64 (recordBase ordinal)

/-- The start of one class's block. -/
structure BlockStart (odd : Bool) (state : MachineState) (index : Index) (ordinal : Nat) : Prop where
  pc : state.pc = BitVec.ofNat 64 (4096+4*compactBase odd)
  heap : state.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  raw : state.getReg .x6 = BitVec.ofNat 64 index.val
  leaves : state.getReg .x19 = BitVec.ofNat 64 LENGTH
  dest : state.getReg .x21 = BitVec.ofNat 64 (recordBase ordinal)

def dispatchSlot (odd : Bool) : Nat := if odd then 3 else 2

def dispatchJump (odd : Bool) : Nat := if odd then 1096 else 8

set_option maxRecDepth 16384 in
theorem dispatch_code : ∀ odd : Bool,
    (openingImage.code[dispatchBase]?).bind Opening.decodeBase = some (.SLLI .x31 .x21 61) ∧
    (openingImage.code[dispatchBase+1]?).bind Opening.decodeBase = some (.BNE .x31 .x0 8) ∧
    (openingImage.code[dispatchBase+dispatchSlot odd]?).bind Opening.decodeBase =
      some (.JAL .x0 (BitVec.ofNat 21 (dispatchJump odd))) := by
  decide +kernel

/-- `SLLI x31, x21, 61`; `BNE x31, x0, 8`; then the class's `JAL`. -/
def dispatchStep (odd : Bool) (state : MachineState) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr state (.SLLI .x31 .x21 61)) (.BNE .x31 .x0 8))
    (.JAL .x0 (BitVec.ofNat 21 (dispatchJump odd)))

private theorem bne_reg (s : MachineState) (a b : Reg) (o : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE a b o)).getReg r = s.getReg r := by
  simp only [execInstrBr]
  split <;> simp [MachineState.getReg_setPC]

private theorem bne_mem (s : MachineState) (a b : Reg) (o : BitVec 13) :
    (execInstrBr s (.BNE a b o)).mem = s.mem := by
  simp only [execInstrBr]
  split <;> rfl

theorem record_shift (odd : Bool) (ordinal : Nat) (bounded : ordinal < LENGTH)
    (parity : ordinal % 2 = if odd then 1 else 0) :
    BitVec.ofNat 64 (recordBase ordinal) <<< (61 : BitVec 6).toNat =
      if odd then BitVec.ofNat 64 (2^63) else 0 := by
  have endFit := all_record_ends_fit ordinal bounded
  have ram : MEMORY_BYTES < 2^64 := by decide
  have pa : proofBase % 8 = 0 := by decide
  have fit : recordBase ordinal < 2^64 := by unfold recordBase recordBytes at *; omega
  have r8 : recordBase ordinal % 8 = (if odd then 4 else 0) := by
    unfold recordBase recordBytes
    cases odd <;> simp only [ite_true, Bool.false_eq_true, ite_false] at parity ⊢ <;> omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt fit]
  generalize recordBase ordinal = R at r8 fit
  cases odd <;> simp at r8 ⊢ <;> omega

theorem execute_dispatch (odd : Bool) (state : MachineState) (index : Index) (ordinal : Nat)
    (bounded : ordinal < LENGTH) (parity : ordinal % 2 = if odd then 1 else 0)
    (start : CompactStart state index ordinal) :
    RunsOpeningBlock state (dispatchStep odd state) 3 ∧ BlockStart odd (dispatchStep odd state) index ordinal ∧
    (∀ reg, reg ≠ .x31 → (dispatchStep odd state).getReg reg = state.getReg reg) ∧
    (dispatchStep odd state).mem = state.mem := by
  let a := execInstrBr state (.SLLI .x31 .x21 61)
  let b := execInstrBr a (.BNE .x31 .x0 8)
  obtain ⟨c0, c1, c2⟩ := dispatch_code odd
  have apc : a.pc = BitVec.ofNat 64 (4096+4*(dispatchBase+1)) := by
    change (execInstrBr state _).pc = _
    simp only [execInstrBr, pc_setPC']
    rw [start.pc]
    rfl
  have aReg (reg : Reg) (keep : reg ≠ .x31) : a.getReg reg = state.getReg reg := by
    change (execInstrBr state _).getReg reg = _
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm keep)]
  have aMem : a.mem = state.mem := by
    change (execInstrBr state _).mem = _
    simp only [execInstrBr, mem_setPC', mem_setReg]
  have a31 : a.getReg .x31 = if odd then BitVec.ofNat 64 (2^63) else 0 := by
    change (execInstrBr state _).getReg .x31 = _
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0)]
    rw [start.dest]
    exact record_shift odd ordinal bounded parity
  have bpc : b.pc = BitVec.ofNat 64 (4096+4*(dispatchBase+dispatchSlot odd)) := by
    change (execInstrBr a (.BNE .x31 .x0 8)).pc = _
    simp only [execInstrBr]
    rw [a31, show a.getReg .x0 = 0#64 from rfl]
    cases odd
    · simp only [ite_false, Bool.false_eq_true, bne_self_eq_false, pc_setPC']
      rw [apc]
      rfl
    · simp only [ite_true, pc_setPC']
      rw [if_pos (by decide), apc]
      rfl
  have run : RunsOpeningBlock state (dispatchStep odd state) 3 := by
    intro fuel coins
    have f0 := compact_fetch state dispatchBase _ (by decide) start.pc c0
    have f1 := compact_fetch a (dispatchBase+1) _ (by decide) apc c1
    have f2 := compact_fetch b (dispatchBase+dispatchSlot odd) _ (by cases odd <;> decide) bpc c2
    rw [show 3 + fuel = ((fuel+1)+1)+1 by omega, execute_ordinary_step _ _ _ _ _ _ f0 rfl,
      execute_ordinary_step _ _ _ _ _ _ f1 rfl, execute_ordinary_step _ _ _ _ _ _ f2 rfl]
    simp only [bind_assoc, pure_bind, Execution.charge, Nat.zero_add, ← Nat.add_assoc]
    rfl
  have dReg (reg : Reg) (keep : reg ≠ .x31) : (dispatchStep odd state).getReg reg = state.getReg reg := by
    change (execInstrBr b (.JAL .x0 _)).getReg reg = _
    simp only [execInstrBr, MachineState.getReg_setPC, setReg_x0]
    change (execInstrBr a (.BNE .x31 .x0 8)).getReg reg = _
    rw [bne_reg]
    exact aReg reg keep
  have dMem : (dispatchStep odd state).mem = state.mem := by
    change (execInstrBr b (.JAL .x0 _)).mem = _
    simp only [execInstrBr, mem_setPC', setReg_x0]
    change (execInstrBr a (.BNE .x31 .x0 8)).mem = _
    rw [bne_mem]
    exact aMem
  refine ⟨run, ⟨?_, ?_, ?_, ?_, ?_⟩, dReg, dMem⟩
  · change (execInstrBr b (.JAL .x0 _)).pc = _
    simp only [execInstrBr, pc_setPC', setReg_x0]
    rw [bpc]
    cases odd <;> decide
  · exact (dReg .x9 (by decide)).trans start.heap
  · exact (dReg .x6 (by decide)).trans start.raw
  · exact (dReg .x19 (by decide)).trans start.leaves
  · exact (dReg .x21 (by decide)).trans start.dest

/-! ### Entry and exit -/

def compactEntry (state : MachineState) : MachineState := execInstrBr state (.ADD .x6 .x6 .x19)

def compactExit (odd : Bool) (state : MachineState) : MachineState :=
  execInstrBr (execInstrBr state (.ADDI .x21 .x21 (BitVec.ofNat 12 recordBytes)))
    (.JAL .x0 (BitVec.ofNat 21 (compactExitJump odd)))

def compactLower (odd : Bool) (state : MachineState) : MachineState :=
  compactExit odd (compactRun odd 0 16 (compactEntry state))

def compactTotal (odd : Bool) : Nat := if odd then 359 else 273

theorem compact_total_cost (odd : Bool) : 1 + compactCost odd 0 16 + 2 = compactTotal odd := by
  cases odd <;> decide

theorem execute_compact (odd : Bool) (state : MachineState) (index : Index) (ordinal : Nat)
    (ordinalBound : ordinal < LENGTH) (parity : ordinal % 2 = if odd then 1 else 0)
    (start : BlockStart odd state index ordinal) :
    RunsOpeningBlock state (compactLower odd state) (compactTotal odd) ∧
    LowerCursor (compactLower odd state) index ordinal 16 ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x21 → reg ≠ .x31 →
      (compactLower odd state).getReg reg = state.getReg reg) ∧
    (∀ address < proofBase,
      (compactLower odd state).getMem (BitVec.ofNat 64 address) = state.getMem (BitVec.ofNat 64 address)) ∧
    (∀ address < 2^64,
      address < siblingDestination ordinal 0 ∨ siblingDestination ordinal 16 ≤ address →
      (compactLower odd state).getByte (BitVec.ofNat 64 address) = state.getByte (BitVec.ofNat 64 address)) ∧
    (∀ level < 16, ∀ byte < siblingWidth level,
      (compactLower odd state).getByte (BitVec.ofNat 64 (siblingDestination ordinal level+byte)) =
        state.getByte (BitVec.ofNat 64 (siblingAddress index level+byte))) := by
  let e := compactEntry state
  let r := compactRun odd 0 16 e
  have epc : e.pc = BitVec.ofNat 64 (4096+4*levelStart odd 0) := by
    change (execInstrBr state (.ADD .x6 .x6 .x19)).pc = _
    simp only [execInstrBr, pc_setPC']
    rw [start.pc, show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, pc_step _ _ (by cases odd <;> decide)]
    cases odd <;> rfl
  have eReg (reg : Reg) (keep : reg ≠ .x6) : e.getReg reg = state.getReg reg := by
    change (execInstrBr state (.ADD .x6 .x6 .x19)).getReg reg = _
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm keep)]
  have eMem : e.mem = state.mem := by
    change (execInstrBr state (.ADD .x6 .x6 .x19)).mem = _
    simp only [execInstrBr, mem_setPC', mem_setReg]
  have eNode : e.getReg .x6 = BitVec.ofNat 64 (lowerNode index 0) := by
    change (execInstrBr state (.ADD .x6 .x6 .x19)).getReg .x6 = _
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x6 ≠ .x0)]
    rw [start.raw, start.leaves, ← BitVec.ofNat_add]
    simp [lowerNode, Nat.add_comm]
  have entryRun : RunsOpeningBlock state e 1 := by
    intro fuel coins
    have f := compact_fetch state (compactBase odd) (.ADD .x6 .x6 .x19) (by cases odd <;> decide) start.pc
      (compact_entry_code odd)
    rw [Nat.add_comm, execute_ordinary_step _ _ _ _ _ _ f rfl]
    rfl
  have cursor : CompactCursor odd e index ordinal 0 :=
    ⟨epc, (eReg .x9 (by decide)).trans start.heap, eNode, (eReg .x21 (by decide)).trans start.dest⟩
  have trace := execute_compact_levels odd e index ordinal 0 16 ordinalBound parity (by decide) cursor
  have rpc := trace.next.pc
  have exitCode := compact_exit_code odd
  have lb16 := level_bound odd 16 (by decide)
  let a := execInstrBr r (.ADDI .x21 .x21 (BitVec.ofNat 12 recordBytes))
  have apc : a.pc = BitVec.ofNat 64 (4096+4*(levelStart odd 16+1)) := by
    change (execInstrBr r _).pc = _
    simp only [execInstrBr, pc_setPC', Nat.zero_add] at rpc ⊢
    rw [rpc, show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, pc_step _ _ (by omega)]
    congr 1
  have exitRun : RunsOpeningBlock r (compactLower odd state) 2 := by
    intro fuel coins
    have f0 := compact_fetch r (levelStart odd 16) (.ADDI .x21 .x21 (BitVec.ofNat 12 recordBytes))
      (by omega) (by simpa only [Nat.zero_add] using rpc) (by simpa [compactExitCode] using exitCode ⟨0, by simp [compactExitCode]⟩)
    have f1 := compact_fetch a (levelStart odd 16+1) (.JAL .x0 (BitVec.ofNat 21 (compactExitJump odd)))
      (by omega) apc (by simpa [compactExitCode] using exitCode ⟨1, by simp [compactExitCode]⟩)
    rw [show 2 + fuel = (fuel+1)+1 by omega, execute_ordinary_step _ _ _ _ _ _ f0 rfl,
      execute_ordinary_step _ _ _ _ _ _ f1 rfl]
    simp only [bind_assoc, pure_bind, Execution.charge, Nat.zero_add, ← Nat.add_assoc]
    rfl
  have xReg (reg : Reg) (keep : reg ≠ .x21) : (compactLower odd state).getReg reg = r.getReg reg := by
    change (execInstrBr (execInstrBr r _) (.JAL .x0 _)).getReg reg = _
    simp only [execInstrBr, MachineState.getReg_setPC, setReg_x0, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm keep)]
  have xMem : (compactLower odd state).mem = r.mem := by
    change (execInstrBr (execInstrBr r _) (.JAL .x0 _)).mem = _
    simp only [execInstrBr, mem_setPC', mem_setReg, setReg_x0]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [← compact_total_cost]
    exact (entryRun.next trace.run).next exitRun
  · change (execInstrBr (execInstrBr r _) (.JAL .x0 _)).pc = _
    simp only [execInstrBr, pc_setPC', pc_setReg', setReg_x0]
    simp only [Nat.zero_add] at rpc
    rw [rpc]
    cases odd <;> decide
  · rw [xReg .x9 (by decide)]
    exact trace.next.heap
  · rw [xReg .x6 (by decide)]
    exact trace.next.node
  · change (execInstrBr (execInstrBr r _) (.JAL .x0 _)).getReg .x21 = _
    simp only [execInstrBr, MachineState.getReg_setPC, setReg_x0, MachineState.getReg_setReg_eq (by decide : Reg.x21 ≠ .x0)]
    rw [trace.next.dest, show signExtend12 (BitVec.ofNat 12 recordBytes) = BitVec.ofNat 64 recordBytes from
      sign_small recordBytes (by decide), ← BitVec.ofNat_add]
    rfl
  · intro reg a' b c d
    rw [xReg reg c, trace.register reg a' b d, eReg reg a']
  · intro address below
    simpa only [MachineState.getMem, xMem, eMem] using
      (show r.getMem (BitVec.ofNat 64 address) = e.getMem (BitVec.ofNat 64 address) from trace.input address below)
  · intro address fit outside
    have := trace.frame address fit outside
    simpa only [MachineState.getByte, MachineState.getMem, xMem, eMem] using this
  · intro level bound byte inside
    have := trace.fields level (Nat.zero_le _) bound byte inside
    simpa only [MachineState.getByte, MachineState.getMem, xMem, eMem] using this

end TwoPermutationPrototype.PackedOpening
