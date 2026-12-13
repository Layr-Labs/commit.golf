import CommitGolfCandidate.TwoPermutationPackedOpeningWordOps

/-! A field copy as a list of aligned chunks. Each chunk is a load into `x31` from `x7+o`
followed by a store from `x31` to `x21+o`, with width 8 (LD/SD), 4 (LW/SW) or 2 (LHU/SH)
bytes. Its memory effect equals the corresponding run of LHU/SH halfword copies, so the copied
bytes and the frame follow from the halfword theorems. -/
namespace TwoPermutationPrototype.PackedOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open TwoPermutationPrototype.Packed
open CommitGolfCandidate.ProjectedHalfword (copyLoopMemory copyLoopMemory_congr advance)
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

inductive Width where
  | d
  | w
  | h
  deriving DecidableEq

def Width.bytes : Width → Nat
  | .d => 8
  | .w => 4
  | .h => 2

def chunkLoad : Width → Nat → Instr
  | .d, o => .LD .x31 .x7 (BitVec.ofNat 12 o)
  | .w, o => .LW .x31 .x7 (BitVec.ofNat 12 o)
  | .h, o => .LHU .x31 .x7 (BitVec.ofNat 12 o)

def chunkStore : Width → Nat → Instr
  | .d, o => .SD .x21 .x31 (BitVec.ofNat 12 o)
  | .w, o => .SW .x21 .x31 (BitVec.ofNat 12 o)
  | .h, o => .SH .x21 .x31 (BitVec.ofNat 12 o)

def chunkInstrs : Nat → List Width → List Instr
  | _, [] => []
  | o, w :: ws => chunkLoad w o :: chunkStore w o :: chunkInstrs (o + w.bytes) ws

def chunkStep (w : Width) (o : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr s (chunkLoad w o)) (chunkStore w o)

def chunkRun : Nat → List Width → MachineState → MachineState
  | _, [], s => s
  | o, w :: ws, s => chunkRun (o + w.bytes) ws (chunkStep w o s)

def halves : List Width → Nat
  | [] => 0
  | w :: ws => w.bytes / 2 + halves ws

/-- Every chunk offset is a multiple of its width, which divides `align`. -/
def ChunksAligned (align : Nat) : Nat → List Width → Prop
  | _, [] => True
  | o, w :: ws => o % w.bytes = 0 ∧ align % w.bytes = 0 ∧ ChunksAligned align (o + w.bytes) ws

instance (align o : Nat) (ws : List Width) : Decidable (ChunksAligned align o ws) := by
  induction ws generalizing o with
  | nil => exact isTrue trivial
  | cons w ws ih => unfold ChunksAligned; exact instDecidableAnd

theorem halves_bytes (o : Nat) (ws : List Width) : (chunkInstrs o ws).length = 2 * ws.length := by
  induction ws generalizing o with
  | nil => rfl
  | cons w ws ih => simp only [chunkInstrs, List.length_cons, ih]; omega

/-! ### Per-chunk facts -/

private theorem reg_setMem (s : MachineState) (a v : Word) (r : Reg) : (s.setMem a v).getReg r = s.getReg r := by
  cases r <;> rfl
private theorem reg_setWord32 (s : MachineState) (a : Word) (v : BitVec 32) (r : Reg) :
    (s.setWord32 a v).getReg r = s.getReg r := by cases r <;> rfl
private theorem reg_setHalfword (s : MachineState) (a : Word) (v : BitVec 16) (r : Reg) :
    (s.setHalfword a v).getReg r = s.getReg r := by cases r <;> rfl

theorem chunk_register (w : Width) (o : Nat) (s : MachineState) (r : Reg) (keep : r ≠ .x31) :
    (chunkStep w o s).getReg r = s.getReg r := by
  cases w <;>
  simp only [chunkStep, chunkLoad, chunkStore, execInstrBr, MachineState.getReg_setPC,
    reg_setMem, reg_setWord32, reg_setHalfword, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm keep)]

theorem chunk_pc (w : Width) (o : Nat) (s : MachineState) : (chunkStep w o s).pc = s.pc + 4 + 4 := by
  cases w <;> (simp only [chunkStep, chunkLoad, chunkStore, execInstrBr]; rfl)

theorem chunk_sign (o : Nat) (bounded : o < 64) :
    signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 o := by
  interval_cases o <;> rfl

private theorem trunc_zext16 (v : BitVec 16) : (v.zeroExtend 64).truncate 16 = v := by
  ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem eight_parts (a : Word) (eight : a.toNat % 8 = 0) (k : Nat) (hk : k < 4) :
    alignToDword (a + BitVec.ofNat 64 (2*k)) = a ∧ byteOffset (a + BitVec.ofNat 64 (2*k)) = 2*k := by
  have lt := a.isLt
  have val : (a + BitVec.ofNat 64 (2*k)).toNat = a.toNat + 2*k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [align_val, val]
    omega
  · rw [offset_val, val]
    omega

private theorem eight_chain (a : Word) (eight : a.toNat % 8 = 0) :
    (alignToDword a = a ∧ byteOffset a = 0) ∧
    (alignToDword (a + BitVec.ofNat 64 2) = a ∧ byteOffset (a + BitVec.ofNat 64 2) = 2) ∧
    (alignToDword (a + BitVec.ofNat 64 2 + BitVec.ofNat 64 2) = a ∧
      byteOffset (a + BitVec.ofNat 64 2 + BitVec.ofNat 64 2) = 4) ∧
    (alignToDword (a + BitVec.ofNat 64 2 + BitVec.ofNat 64 2 + BitVec.ofNat 64 2) = a ∧
      byteOffset (a + BitVec.ofNat 64 2 + BitVec.ofNat 64 2 + BitVec.ofNat 64 2) = 6) := by
  have e0 := eight_parts a eight 0 (by decide)
  have e1 := eight_parts a eight 1 (by decide)
  have e2 := eight_parts a eight 2 (by decide)
  have e3 := eight_parts a eight 3 (by decide)
  have z : a + BitVec.ofNat 64 (2*0) = a := by simp
  rw [z] at e0
  have q2 : a + BitVec.ofNat 64 2 + BitVec.ofNat 64 2 = a + BitVec.ofNat 64 (2*2) := by
    rw [BitVec.add_assoc]; rfl
  have q3 : a + BitVec.ofNat 64 2 + BitVec.ofNat 64 2 + BitVec.ofNat 64 2 = a + BitVec.ofNat 64 (2*3) := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [q3, q2]
  exact ⟨e0, e1, e2, e3⟩

private theorem replace_dword_halves (w m : Word) :
    replaceHalfword (replaceHalfword (replaceHalfword (replaceHalfword w 0 (extractHalfword m 0))
      1 (extractHalfword m 1)) 2 (extractHalfword m 2)) 3 (extractHalfword m 3) = m := by
  simp only [replaceHalfword, extractHalfword]
  ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]; interval_cases i <;> simp

private theorem two_k (a : Nat) (k : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 (2*k) = BitVec.ofNat 64 (a + 2*k) :=
  (BitVec.ofNat_add a (2*k)).symm

/-- Four halfword copies between distinct aligned doublewords replace the target doubleword. -/
theorem dword_as_halves (s : MachineState) (src dst : Nat) (sb : src + 8 ≤ 2^64) (db : dst + 8 ≤ 2^64)
    (s8 : src % 8 = 0) (d8 : dst % 8 = 0) (apart : src ≠ dst) :
    (copyLoopMemory false 4 s (BitVec.ofNat 64 src) (BitVec.ofNat 64 dst)).mem =
      (s.setMem (BitVec.ofNat 64 dst) (s.getMem (BitVec.ofNat 64 src))).mem := by
  have sv : (BitVec.ofNat 64 src).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show src < 2^64 by omega)]; exact s8
  have dv : (BitVec.ofNat 64 dst).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show dst < 2^64 by omega)]; exact d8
  obtain ⟨⟨s0a, s0o⟩, ⟨s1a, s1o⟩, ⟨s2a, s2o⟩, ⟨s3a, s3o⟩⟩ := eight_chain _ sv
  obtain ⟨⟨d0a, d0o⟩, ⟨d1a, d1o⟩, ⟨d2a, d2o⟩, ⟨d3a, d3o⟩⟩ := eight_chain _ dv
  have ne : BitVec.ofNat 64 src ≠ BitVec.ofNat 64 dst := by
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact apart this
  have adv (a : Word) : advance false a = a + BitVec.ofNat 64 2 := rfl
  simp only [copyLoopMemory, adv]
  unfold MachineState.setHalfword MachineState.getHalfword MachineState.getMem MachineState.setMem
  simp only [s0a, s0o, s1a, s1o, s2a, s2o, s3a, s3o, d0a, d0o, d1a, d1o, d2a, d2o, d3a, d3o]
  funext x
  by_cases hx : x = BitVec.ofNat 64 dst
  · subst hx
    simp only [beq_self_eq_true, ite_true, show (BitVec.ofNat 64 src == BitVec.ofNat 64 dst) = false by
      simpa using ne]
    simp only [Bool.false_eq_true, ite_false]
    exact replace_dword_halves _ _
  · simp [hx]

/-- The memory effect of one chunk. -/
theorem chunk_memory (w : Width) (o : Nat) (s : MachineState) (src dst : Nat)
    (sreg : s.getReg .x7 = BitVec.ofNat 64 src) (dreg : s.getReg .x21 = BitVec.ofNat 64 dst)
    (small : o < 64) (sa : (src+o) % w.bytes = 0) (da : (dst+o) % w.bytes = 0)
    (far : src + 8 ≤ dst) (fit : dst + o + 8 < 2^64) :
    (chunkStep w o s).mem =
      (copyLoopMemory false (w.bytes/2) s (BitVec.ofNat 64 (src+o)) (BitVec.ofNat 64 (dst+o))).mem := by
  have sign := chunk_sign o small
  have sAddr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 (src+o) := by
    rw [sreg, sign, ← BitVec.ofNat_add]
  have dAddr (t : MachineState) (same : t.getReg .x21 = s.getReg .x21) :
      t.getReg .x21 + signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 (dst+o) := by
    rw [same, dreg, sign, ← BitVec.ofNat_add]
  cases w with
  | h =>
    simp only [chunkStep, chunkLoad, chunkStore, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x21),
      MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0), sAddr, dAddr s rfl, trunc_zext16,
      mem_setPC', Width.bytes, copyLoopMemory]
    unfold MachineState.setHalfword MachineState.setMem MachineState.getMem
    simp only [mem_setReg]
    rfl
  | w =>
    simp only [Width.bytes] at sa da ⊢
    have loop := word_loop_halves 1 s (src+o) (dst+o) sa da (by omega) (by omega)
    simp only [wordLoopMemory] at loop
    rw [show 4/2 = 2*1 by rfl, ← loop]
    simp only [chunkStep, chunkLoad, chunkStore, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x21),
      MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0), sAddr, dAddr s rfl, trunc_sext,
      mem_setPC']
    unfold MachineState.setWord32 MachineState.setMem MachineState.getMem
    simp only [mem_setPC', mem_setReg]
  | d =>
    simp only [Width.bytes] at sa da ⊢
    rw [show 8/2 = 4 by rfl, dword_as_halves s (src+o) (dst+o) (by omega) (by omega) sa da (by omega)]
    simp only [chunkStep, chunkLoad, chunkStore, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x21),
      MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0), sAddr, dAddr s rfl,
      mem_setPC']
    unfold MachineState.setMem MachineState.getMem
    simp only [mem_setPC', mem_setReg]

/-- Halfword runs compose. -/
theorem copyLoop_append (m n : Nat) (s : MachineState) (a b : Nat) :
    copyLoopMemory false (m + n) s (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
      copyLoopMemory false n (copyLoopMemory false m s (BitVec.ofNat 64 a) (BitVec.ofNat 64 b))
        (BitVec.ofNat 64 (a + 2*m)) (BitVec.ofNat 64 (b + 2*m)) := by
  induction m generalizing s a b with
  | zero => simp [copyLoopMemory]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [copyLoopMemory]
    have adv (x : Nat) : advance false (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x+2) := by
      change BitVec.ofNat 64 x + BitVec.ofNat 64 2 = _
      rw [← BitVec.ofNat_add]
    rw [adv, adv, ih, show a + 2 + 2*m = a + 2*(m+1) by omega, show b + 2 + 2*m = b + 2*(m+1) by omega]

theorem chunks_register (o : Nat) (ws : List Width) (s : MachineState) (r : Reg) (keep : r ≠ .x31) :
    (chunkRun o ws s).getReg r = s.getReg r := by
  induction ws generalizing o s with
  | nil => rfl
  | cons w ws ih => rw [chunkRun, ih, chunk_register _ _ _ r keep]

theorem chunks_pc (o : Nat) (ws : List Width) (s : MachineState) :
    (chunkRun o ws s).pc = s.pc + BitVec.ofNat 64 (8*ws.length) := by
  induction ws generalizing o s with
  | nil => simp [chunkRun]
  | cons w ws ih =>
    rw [chunkRun, ih, chunk_pc]
    simp only [List.length_cons]
    rw [show 8*(ws.length+1) = 8 + 8*ws.length by omega, BitVec.ofNat_add (n := 64) 8, BitVec.add_assoc,
      BitVec.add_assoc, ← BitVec.add_assoc 4]
    rfl

def chunkBytes : List Width → Nat
  | [] => 0
  | w :: ws => w.bytes + chunkBytes ws

theorem halves_eq (ws : List Width) : 2 * halves ws = chunkBytes ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => cases w <;> simp only [halves, chunkBytes, Width.bytes] <;> omega

theorem chunks_memory (o : Nat) (ws : List Width) (s : MachineState) (src dst align : Nat)
    (sreg : s.getReg .x7 = BitVec.ofNat 64 src) (dreg : s.getReg .x21 = BitVec.ofNat 64 dst)
    (aligned : ChunksAligned align o ws) (s8 : src % 8 = 0) (da : dst % align = 0)
    (small : o + chunkBytes ws ≤ 64) (far : src + 8 ≤ dst) (fit : dst + o + chunkBytes ws + 8 < 2^64) :
    (chunkRun o ws s).mem =
      (copyLoopMemory false (halves ws) s (BitVec.ofNat 64 (src+o)) (BitVec.ofNat 64 (dst+o))).mem := by
  induction ws generalizing o s with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨oa, wa, rest⟩ := aligned
    have wb : w.bytes ≤ 8 ∧ 8 % w.bytes = 0 ∧ 0 < w.bytes := by cases w <;> decide
    simp only [chunkBytes] at small fit
    rw [chunkRun, ih (o + w.bytes) (chunkStep w o s) ((chunk_register _ _ _ _ (by decide)).trans sreg)
      ((chunk_register _ _ _ _ (by decide)).trans dreg) rest (by omega) (by omega)]
    rw [halves, copyLoop_append, show src + o + 2*(w.bytes/2) = src + (o + w.bytes) by cases w <;> rfl,
      show dst + o + 2*(w.bytes/2) = dst + (o + w.bytes) by cases w <;> rfl]
    apply copyLoopMemory_congr
    apply chunk_memory w o s src dst sreg dreg (by cases w <;> simp [Width.bytes] at * <;> omega)
    · have : src % w.bytes = 0 := by
        rcases wb with ⟨_, e, _⟩
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero e) (Nat.dvd_of_mod_eq_zero s8))
      cases w <;> simp only [Width.bytes] at oa this ⊢ <;> omega
    · have : dst % w.bytes = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero wa) (Nat.dvd_of_mod_eq_zero da))
      cases w <;> simp only [Width.bytes] at oa this ⊢ <;> omega
    · exact far
    · cases w <;> simp [Width.bytes] at * <;> omega

/-! ### Execution -/

/-- The image holds the listed instructions from word `start`. -/
def CodeAt (start : Nat) (code : List Instr) : Prop :=
  ∀ i : Fin code.length, (openingImage.code[start+i.val]?).bind Opening.decodeBase = some code[i]

instance (start : Nat) (code : List Instr) : Decidable (CodeAt start code) := by
  unfold CodeAt; infer_instance

private theorem valid_of (a b : Nat) (aligned : a % b = 0) (bound : a + b ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) b = true := by
  have limit : MEMORY_BYTES < 2^64 := by decide
  simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2^64),
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨bound, aligned⟩

theorem chunk_run (w : Width) (o : Nat) (start : Nat) (s : MachineState) (src dst : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*start)) (inside : start + 1 < 697)
    (code : CodeAt start [chunkLoad w o, chunkStore w o])
    (sreg : s.getReg .x7 = BitVec.ofNat 64 src) (dreg : s.getReg .x21 = BitVec.ofNat 64 dst)
    (small : o < 64) (sa : (src+o) % w.bytes = 0) (da : (dst+o) % w.bytes = 0)
    (sfit : src + o + w.bytes ≤ MEMORY_BYTES) (dfit : dst + o + w.bytes ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (chunkStep w o s) 2 := by
  have sign := chunk_sign o small
  have sAddr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 (src+o) := by
    rw [sreg, sign, ← BitVec.ofNat_add]
  let l := execInstrBr s (chunkLoad w o)
  have lreg : l.getReg .x21 = s.getReg .x21 := by
    cases w <;> simp only [l, chunkLoad, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x21)]
  have dAddr : l.getReg .x21 + signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 (dst+o) := by
    rw [lreg, dreg, sign, ← BitVec.ofNat_add]
  have lpc : l.pc = BitVec.ofNat 64 (4096+4*(start+1)) := by
    have : l.pc = s.pc + 4 := by cases w <;> (simp only [l, chunkLoad, execInstrBr]; rfl)
    rw [this, pc]; bv_omega
  have f0 := packed_fetch_base s start (chunkLoad w o) (by omega) pc (by simpa using code ⟨0, by simp⟩)
  have f1 := packed_fetch_base l (start+1) (chunkStore w o) inside lpc (by simpa using code ⟨1, by simp⟩)
  have v0 : ordinaryStep s (.base (chunkLoad w o)) = some l := by
    have valid := valid_of (src+o) w.bytes sa (by omega)
    cases w <;> simp only [ordinaryStep, memoryArgumentsValid, memAccess, chunkLoad, sAddr, Width.bytes] at valid ⊢ <;>
      simp only [valid, ite_true, l, chunkLoad]
  have v1 : ordinaryStep l (.base (chunkStore w o)) = some (chunkStep w o s) := by
    have valid := valid_of (dst+o) w.bytes da (by omega)
    cases w <;> simp only [ordinaryStep, memoryArgumentsValid, memAccess, chunkStore, dAddr, Width.bytes] at valid ⊢ <;>
      simp only [valid, ite_true, chunkStep, l, chunkStore]
  have c0 : instructionCycles (.base (chunkLoad w o)) = 1 := by cases w <;> rfl
  have c1 : instructionCycles (.base (chunkStore w o)) = 1 := by cases w <;> rfl
  intro fuel coins
  rw [show 2 + fuel = (fuel+1)+1 by omega, execute_ordinary_step _ _ _ _ _ _ f0 v0,
    execute_ordinary_step _ _ _ _ _ _ f1 v1, c0, c1]
  simp only [bind_assoc, pure_bind, Execution.charge, Nat.zero_add, ← Nat.add_assoc]

theorem chunks_run (o : Nat) (ws : List Width) (start : Nat) (s : MachineState) (src dst align : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*start)) (inside : start + 2*ws.length ≤ 697)
    (code : CodeAt start (chunkInstrs o ws))
    (sreg : s.getReg .x7 = BitVec.ofNat 64 src) (dreg : s.getReg .x21 = BitVec.ofNat 64 dst)
    (aligned : ChunksAligned align o ws) (s8 : src % 8 = 0) (da : dst % align = 0)
    (small : o + chunkBytes ws ≤ 64)
    (sfit : src + o + chunkBytes ws ≤ MEMORY_BYTES) (dfit : dst + o + chunkBytes ws ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (chunkRun o ws s) (2*ws.length) := by
  induction ws generalizing o s start with
  | nil => intro fuel coins; simp [chunkRun, Execution.charge]
  | cons w ws ih =>
    obtain ⟨oa, wa, rest⟩ := aligned
    have wb : 8 % w.bytes = 0 := by cases w <;> decide
    simp only [chunkBytes] at small sfit dfit
    simp only [List.length_cons] at inside
    have headCode : CodeAt start [chunkLoad w o, chunkStore w o] := by
      intro i
      have := code ⟨i.val, by simp [chunkInstrs, halves_bytes]; omega⟩
      fin_cases i <;> simpa [chunkInstrs] using this
    have tailCode : CodeAt (start+2) (chunkInstrs (o + w.bytes) ws) := by
      intro i
      have := code ⟨i.val+2, by
        have h : i.val < 2 * ws.length := (halves_bytes _ ws) ▸ i.isLt
        simp only [chunkInstrs, List.length_cons, halves_bytes]; omega⟩
      simpa [chunkInstrs, Nat.add_assoc, Nat.add_comm 2] using this
    have sa : (src+o) % w.bytes = 0 := by
      have : src % w.bytes = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero wb) (Nat.dvd_of_mod_eq_zero s8))
      cases w <;> simp only [Width.bytes] at oa this ⊢ <;> omega
    have dA : (dst+o) % w.bytes = 0 := by
      have : dst % w.bytes = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero wa) (Nat.dvd_of_mod_eq_zero da))
      cases w <;> simp only [Width.bytes] at oa this ⊢ <;> omega
    have pos : 0 < w.bytes := by cases w <;> decide
    have head := chunk_run w o start s src dst pc (by omega) headCode sreg dreg (by omega) sa dA (by omega) (by omega)
    have npc : (chunkStep w o s).pc = BitVec.ofNat 64 (4096+4*(start+2)) := by
      rw [chunk_pc, pc]; bv_omega
    have tail := ih (o + w.bytes) (start+2) (chunkStep w o s) npc (by omega) tailCode
      ((chunk_register _ _ _ _ (by decide)).trans sreg) ((chunk_register _ _ _ _ (by decide)).trans dreg)
      rest (by omega) (by omega) (by omega)
    rw [chunkRun, List.length_cons, show 2*(ws.length+1) = 2 + 2*ws.length by omega]
    exact head.next tail

/-! ### A whole field: chunks, then a forward jump over the unused halfword block -/

def chunkField (ws : List Width) (jump : Nat) (s : MachineState) : MachineState :=
  (chunkRun 0 ws s).setPC ((chunkRun 0 ws s).pc + BitVec.ofNat 64 jump)

theorem chunk_field_trace (ws : List Width) (jump start : Nat) (s : MachineState) (src dst align : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*start)) (inside : start + 2*ws.length + 1 ≤ 697)
    (code : CodeAt start (chunkInstrs 0 ws ++ [.JAL .x0 (BitVec.ofNat 21 jump)]))
    (jumped : ∀ t : MachineState, execInstrBr t (.JAL .x0 (BitVec.ofNat 21 jump)) =
      t.setPC (t.pc + BitVec.ofNat 64 jump))
    (sreg : s.getReg .x7 = BitVec.ofNat 64 src) (dreg : s.getReg .x21 = BitVec.ofNat 64 dst)
    (aligned : ChunksAligned align 0 ws) (s8 : src % 8 = 0) (da : dst % align = 0)
    (small : chunkBytes ws ≤ 64) (far : src + 8 ≤ dst) (sfit : src + chunkBytes ws ≤ MEMORY_BYTES)
    (dfit : dst + chunkBytes ws ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (chunkField ws jump s) (2*ws.length+1) ∧
    (chunkField ws jump s).pc = s.pc + BitVec.ofNat 64 (8*ws.length + jump) ∧
    (∀ r, r ≠ .x31 → (chunkField ws jump s).getReg r = s.getReg r) ∧
    (chunkField ws jump s).mem =
      (copyLoopMemory false (halves ws) s (BitVec.ofNat 64 src) (BitVec.ofNat 64 dst)).mem := by
  have limit : MEMORY_BYTES + 8 < 2^64 := by decide
  have body := chunks_run 0 ws start s src dst align pc (by omega)
    (fun i => by
      have := code ⟨i.val, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
      simpa [List.getElem_append_left i.isLt] using this)
    sreg dreg aligned s8 da (by omega) (by omega) (by omega)
  let t := chunkRun 0 ws s
  have tpc : t.pc = BitVec.ofNat 64 (4096+4*(start+2*ws.length)) := by
    rw [chunks_pc, pc]; bv_omega
  have jf : fetch openingImage t = some (.base (.JAL .x0 (BitVec.ofNat 21 jump))) := by
    apply packed_fetch_base t (start+2*ws.length) _ (by omega) tpc
    have := code ⟨2*ws.length, by simp only [List.length_append, List.length_cons, List.length_nil, halves_bytes]; omega⟩
    simpa [List.getElem_append_right, halves_bytes] using this
  have js : ordinaryStep t (.base (.JAL .x0 (BitVec.ofNat 21 jump))) = some (chunkField ws jump s) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, ite_true]
    rw [jumped]; rfl
  have last : RunsOpeningBlock t (chunkField ws jump s) 1 := by
    intro fuel coins
    rw [Nat.add_comm, execute_ordinary_step _ _ _ _ _ _ jf js]
    rfl
  refine ⟨body.next last, ?_, ?_, ?_⟩
  · change t.pc + BitVec.ofNat 64 jump = _
    rw [chunks_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · intro r keep
    exact chunks_register 0 ws s r keep
  · change t.mem = _
    simpa using chunks_memory 0 ws s src dst align sreg dreg aligned s8 da (by omega) (by omega) (by omega)

theorem chunk_field_copy (ws : List Width) (jump start : Nat) (s : MachineState) (src dst align : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*start)) (inside : start + 2*ws.length + 1 ≤ 697)
    (code : CodeAt start (chunkInstrs 0 ws ++ [.JAL .x0 (BitVec.ofNat 21 jump)]))
    (jumped : ∀ t : MachineState, execInstrBr t (.JAL .x0 (BitVec.ofNat 21 jump)) =
      t.setPC (t.pc + BitVec.ofNat 64 jump))
    (sreg : s.getReg .x7 = BitVec.ofNat 64 src) (dreg : s.getReg .x21 = BitVec.ofNat 64 dst)
    (aligned : ChunksAligned align 0 ws) (s8 : src % 8 = 0) (da : dst % align = 0)
    (small : chunkBytes ws ≤ 64) (far : src + chunkBytes ws ≤ dst) (far8 : src + 8 ≤ dst)
    (dfit : dst + chunkBytes ws ≤ MEMORY_BYTES) (dEven : dst % 2 = 0) :
    RunsOpeningBlock s (chunkField ws jump s) (2*ws.length+1) ∧
    (chunkField ws jump s).pc = s.pc + BitVec.ofNat 64 (8*ws.length + jump) ∧
    (∀ r, r ≠ .x31 → (chunkField ws jump s).getReg r = s.getReg r) ∧
    ByteCopy s (chunkField ws jump s) src dst (chunkBytes ws) ∧
    ∀ base address : Nat, address < base → base ≤ dst → base%8 = 0 →
      (chunkField ws jump s).getMem (BitVec.ofNat 64 address) = s.getMem (BitVec.ofNat 64 address) := by
  have limit : MEMORY_BYTES < 2^64 := by decide
  obtain ⟨run, npc, regs, mem⟩ := chunk_field_trace ws jump start s src dst align pc inside code jumped
    sreg dreg aligned s8 da small far8 (by omega) dfit
  have hb := halves_eq ws
  obtain ⟨copied, frame⟩ := forward_disjoint_memory (halves ws) s src dst
    (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨run, npc, regs, ⟨fun index inside => ?_, fun address outside => ?_⟩, ?_⟩
  · simpa only [MachineState.getByte, MachineState.getMem, mem] using copied index (by omega)
  · simpa only [MachineState.getByte, MachineState.getMem, mem] using
      frame address (fun i hi => outside i (by omega))
  · intro base address below upper aligned8
    simpa only [MachineState.getMem, mem] using
      copyLoop_words_before (halves ws) s src dst base address below upper aligned8 (by omega)

end TwoPermutationPrototype.PackedOpening
