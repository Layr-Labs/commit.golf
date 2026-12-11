import CommitGolfCandidate.GradedReference.C7Trace
import CommitGolfCandidate.GradedReference.C3CommitMemory
import CommitGolfCandidate.GradedReference.C6Bytes

/-! # C7: an abstract register/word-memory machine simulated by the official machine

Symbolic execution of the frozen check image is carried out on `AS`, a register file and a
doubleword-indexed memory (`Memory = Nat → Word`). `Sim st a` says the official state `st` has the
registers of `a` and, at every aligned doubleword below `2^36` bytes, the memory of `a`.

* `sim_step`: one straight (fall-through, non-control) instruction of the official machine is
  simulated by `astep`, provided its memory access is valid (`avalid`, which is exactly the
  official `memoryArgumentsValid` read through `Sim`).
* `run_abs`: a straight run of the check image is `dstepN` of the official step relation, and its
  final state is simulated by `arun`.
* `call_comp`, `call_perm`: one official compression/permutation `ECALL`, its recorded row, and the
  reply written into the abstract memory.
* `branch_step`, `jal_step`: control transfers.

The abstraction is proved once against the unchanged official semantics; the check image enters
only through `C6.fetch_check` and the kernel-checked instruction list `C6.prog`. -/

namespace GradedParent.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open GradedTwoPermutation GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open GradedTwoPermutation.RV64.C3Leaves (c3_read_compression compression_write_memory)

set_option autoImplicit false

abbrev img : Image := GradedReferenceImage.submission.image .check

/-! ### Abstract states -/

structure AS where
  r : Reg → Word
  m : Memory

namespace AS

def get (a : AS) : Reg → Word
  | .x0 => 0
  | r => a.r r

def set (a : AS) (rd : Reg) (v : Word) : AS :=
  match rd with
  | .x0 => a
  | _ => ⟨Function.update a.r rd v, a.m⟩

/-- Store one doubleword. -/
def st8 (a : AS) (w : Nat) (v : Word) : AS := ⟨a.r, writeWord a.m w v⟩

theorem get_x0 (a : AS) : a.get .x0 = 0 := rfl

theorem get_ne {a : AS} {r : Reg} (h : r ≠ .x0) : a.get r = a.r r := by
  cases r <;> first | exact absurd rfl h | rfl

theorem get_set (a : AS) (rd r : Reg) (v : Word) :
    (a.set rd v).get r = if r = rd ∧ rd ≠ .x0 then v else a.get r := by
  by_cases h0 : rd = .x0
  · subst h0; simp [set]
  · have e : a.set rd v = ⟨Function.update a.r rd v, a.m⟩ := by cases rd <;> first | exact absurd rfl h0 | rfl
    rw [e]
    by_cases hr : r = .x0
    · subst hr
      have : ¬ (Reg.x0 = rd ∧ rd ≠ .x0) := fun ⟨e, _⟩ => h0 e.symm
      rw [ite_eq_right this]; rfl
    · rw [get_ne hr, get_ne hr]
      simp only [Function.update_apply, h0, ne_eq, not_false_eq_true, and_true]

@[simp] theorem m_set (a : AS) (rd : Reg) (v : Word) : (a.set rd v).m = a.m := by
  cases rd <;> rfl

@[simp] theorem get_st8 (a : AS) (w : Nat) (v : Word) (r : Reg) : (a.st8 w v).get r = a.get r := by
  cases r <;> rfl

@[simp] theorem m_st8 (a : AS) (w : Nat) (v : Word) : (a.st8 w v).m = writeWord a.m w v := rfl

end AS

/-! ### Simulation -/

/-- The official state's aligned doublewords (below `2^36` bytes) are `M`. -/
def MEq (st : MachineState) (M : Memory) : Prop := ∀ w, w < 2 ^ 33 → memoryView st w = M w

def Sim (st : MachineState) (a : AS) : Prop := (∀ r, st.getReg r = a.get r) ∧ MEq st a.m

theorem setReg_mem (st : MachineState) (r : Reg) (v : Word) : (st.setReg r v).mem = st.mem := by
  cases r <;> rfl

theorem memoryView_mem {s t : MachineState} (h : s.mem = t.mem) : memoryView s = memoryView t := by
  funext w; simp only [memoryView, MachineState.getMem, h]

theorem sim_set {st : MachineState} {a : AS} (h : Sim st a) (rd : Reg) (v : Word) (p : Word) :
    Sim ((st.setReg rd v).setPC p) (a.set rd v) := by
  refine ⟨fun r => ?_, fun w hw => ?_⟩
  · rw [MachineState.getReg_setPC, GradedTwoPermutation.Opening.getReg_setReg, AS.get_set]
    by_cases e : r = rd
    · subst e
      by_cases h0 : r = .x0
      · subst h0; rfl
      · simp [h0]
    · have : ¬ (rd = r ∧ rd ≠ .x0) := fun ⟨x, _⟩ => e x.symm
      have : ¬ (r = rd ∧ rd ≠ .x0) := fun ⟨x, _⟩ => e x
      rw [ite_eq_right (by tauto), ite_eq_right this]
      exact h.1 r
  · rw [show memoryView ((st.setReg rd v).setPC p) = memoryView st from
      memoryView_mem (setReg_mem st rd v), AS.m_set]
    exact h.2 w hw

theorem word_of_aligned {ad : Word} (h8 : ad.toNat % 8 = 0) : ad = wordAddress (ad.toNat / 8) := by
  have hb : ad.toNat < 18446744073709551616 := ad.isLt
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  apply BitVec.eq_of_toNat_eq
  rw [wordAddress, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem align_word (ad : Word) : alignToDword ad = wordAddress (ad.toNat / 8) := by
  have hb : ad.toNat < 18446744073709551616 := ad.isLt
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  apply BitVec.eq_of_toNat_eq
  rw [C6.align_toNat, wordAddress, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * (ad.toNat / 8)) (by omega)]
  omega

theorem byteOffset_toNat (ad : Word) : byteOffset ad = ad.toNat % 8 := by
  rw [C6.byteOffset_mod]

theorem MEq.store {st : MachineState} {M : Memory} (h : MEq st M) {A : Nat} (hA : A < 2 ^ 33) (v : Word) :
    MEq (st.setMem (wordAddress A) v) (writeWord M A v) := by
  intro w hw
  rw [memory_at_store (by omega) (by omega)]
  unfold writeWord
  split
  · rfl
  · exact h w hw

theorem MEq.read {st : MachineState} {M : Memory} (h : MEq st M) {A : Nat} (hA : A < 2 ^ 33) :
    st.getMem (wordAddress A) = M A := h A hA

theorem MEq.mem {st : MachineState} {M : Memory} (h : MEq st M) {A : Nat} (hA : A < 2 ^ 33) :
    st.mem (wordAddress A) = M A := h A hA

theorem MEq.setPC {st : MachineState} {M : Memory} (h : MEq st M) (p : Word) : MEq (st.setPC p) M := h

/-! ### Abstract instruction semantics -/

def ea (a : AS) (rb : Reg) (off : BitVec 12) : Word := a.get rb + signExtend12 off

/-- Straight instructions: ordinary, falling through to `pc + 4`. -/
def Straight : Instr → Bool
  | .ADD .. => true | .SUB .. => true | .SLL .. => true | .SRL .. => true | .AND .. => true
  | .OR .. => true | .SLTU .. => true | .MUL .. => true | .ADDI .. => true | .ANDI .. => true
  | .SLTIU .. => true | .SLLI .. => true | .SRLI .. => true | .LUI .. => true | .LD .. => true
  | .SD .. => true | .LWU .. => true | .SW .. => true | .SH .. => true | .LBU .. => true
  | .SB .. => true
  | _ => false

def astep (a : AS) : Instr → AS
  | .ADD rd r1 r2 => a.set rd (a.get r1 + a.get r2)
  | .SUB rd r1 r2 => a.set rd (a.get r1 - a.get r2)
  | .SLL rd r1 r2 => a.set rd (a.get r1 <<< ((a.get r2).toNat % 64))
  | .SRL rd r1 r2 => a.set rd (a.get r1 >>> ((a.get r2).toNat % 64))
  | .AND rd r1 r2 => a.set rd (a.get r1 &&& a.get r2)
  | .OR rd r1 r2 => a.set rd (a.get r1 ||| a.get r2)
  | .SLTU rd r1 r2 => a.set rd (if BitVec.ult (a.get r1) (a.get r2) then 1 else 0)
  | .MUL rd r1 r2 => a.set rd (a.get r1 * a.get r2)
  | .ADDI rd rs imm => a.set rd (a.get rs + signExtend12 imm)
  | .ANDI rd rs imm => a.set rd (a.get rs &&& signExtend12 imm)
  | .SLTIU rd rs imm => a.set rd (if BitVec.ult (a.get rs) (signExtend12 imm) then 1 else 0)
  | .SLLI rd rs sh => a.set rd (a.get rs <<< sh.toNat)
  | .SRLI rd rs sh => a.set rd (a.get rs >>> sh.toNat)
  | .LUI rd imm => a.set rd (((imm.zeroExtend 32 <<< 12 : BitVec 32)).signExtend 64)
  | .LD rd rb off => a.set rd (a.m ((ea a rb off).toNat / 8))
  | .SD rb rv off => a.st8 ((ea a rb off).toNat / 8) (a.get rv)
  | .LWU rd rb off =>
      a.set rd ((extractWord32 (a.m ((ea a rb off).toNat / 8)) ((ea a rb off).toNat % 8 / 4)).zeroExtend 64)
  | .SW rb rv off =>
      a.st8 ((ea a rb off).toNat / 8)
        (replaceWord32 (a.m ((ea a rb off).toNat / 8)) ((ea a rb off).toNat % 8 / 4) ((a.get rv).truncate 32))
  | .SH rb rv off =>
      a.st8 ((ea a rb off).toNat / 8)
        (replaceHalfword (a.m ((ea a rb off).toNat / 8)) ((ea a rb off).toNat % 8 / 2) ((a.get rv).truncate 16))
  | .LBU rd rb off =>
      a.set rd ((extractByte (a.m ((ea a rb off).toNat / 8)) ((ea a rb off).toNat % 8)).zeroExtend 64)
  | .SB rb rv off =>
      a.st8 ((ea a rb off).toNat / 8)
        (replaceByte (a.m ((ea a rb off).toNat / 8)) ((ea a rb off).toNat % 8) ((a.get rv).truncate 8))
  | _ => a

/-- The official access check, read through the abstraction. -/
def avalid (a : AS) : Instr → Prop
  | .LD _ rb off => (ea a rb off).toNat + 8 ≤ 2 ^ 36 ∧ (ea a rb off).toNat % 8 = 0
  | .SD rb _ off => (ea a rb off).toNat + 8 ≤ 2 ^ 36 ∧ (ea a rb off).toNat % 8 = 0
  | .LWU _ rb off => (ea a rb off).toNat + 4 ≤ 2 ^ 36 ∧ (ea a rb off).toNat % 4 = 0
  | .SW rb _ off => (ea a rb off).toNat + 4 ≤ 2 ^ 36 ∧ (ea a rb off).toNat % 4 = 0
  | .SH rb _ off => (ea a rb off).toNat + 2 ≤ 2 ^ 36 ∧ (ea a rb off).toNat % 2 = 0
  | .LBU _ rb off => (ea a rb off).toNat + 1 ≤ 2 ^ 36
  | .SB rb _ off => (ea a rb off).toNat + 1 ≤ 2 ^ 36
  | _ => True

theorem straight_ne {i : Instr} (h : Straight i = true) : Instruction.base i ≠ .base .ECALL := by
  intro e
  cases Instruction.base.inj e
  simp [Straight] at h

theorem straight_pc {i : Instr} (h : Straight i = true) (st : MachineState) :
    (execInstrBr st i).pc = st.pc + 4 := by
  cases i <;> first | rfl | exact absurd h (by simp [Straight])

theorem ea_sim {st : MachineState} {a : AS} (h : Sim st a) (rb : Reg) (off : BitVec 12) :
    st.getReg rb + signExtend12 off = ea a rb off := by
  rw [h.1 rb]; rfl

theorem valid_of {st : MachineState} {a : AS} (h : Sim st a) {i : Instr} (hs : Straight i = true)
    (hv : avalid a i) : memoryArgumentsValid st i = true := by
  have M : (2 : Nat) ^ 36 = MEMORY_BYTES := rfl
  cases i <;> (try simp [Straight] at hs) <;> simp only [memoryArgumentsValid, memAccess, accessValid, rangeValid, avalid] at hv ⊢ <;>
    simp only [ea_sim h, ← M, hv, decide_true, Bool.and_self, Nat.mod_one]

theorem sim_step {st : MachineState} {a : AS} (h : Sim st a) {i : Instr} (hs : Straight i = true)
    (hv : avalid a i) : Sim (execInstrBr st i) (astep a i) := by
  have e36 : (2 : Nat) ^ 36 = 68719476736 := by norm_num
  have e33 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  cases i <;> (try simp [Straight] at hs) <;> simp only [avalid] at hv
  -- register-only instructions
  case ADD rd r1 r2 => simp only [execInstrBr, astep]; rw [h.1 r1, h.1 r2]; exact sim_set h _ _ _
  case SUB rd r1 r2 => simp only [execInstrBr, astep]; rw [h.1 r1, h.1 r2]; exact sim_set h _ _ _
  case SLL rd r1 r2 => simp only [execInstrBr, astep]; rw [h.1 r1, h.1 r2]; exact sim_set h _ _ _
  case SRL rd r1 r2 => simp only [execInstrBr, astep]; rw [h.1 r1, h.1 r2]; exact sim_set h _ _ _
  case AND rd r1 r2 => simp only [execInstrBr, astep]; rw [h.1 r1, h.1 r2]; exact sim_set h _ _ _
  case OR rd r1 r2 => simp only [execInstrBr, astep]; rw [h.1 r1, h.1 r2]; exact sim_set h _ _ _
  case SLTU rd r1 r2 => simp only [execInstrBr, astep]; rw [h.1 r1, h.1 r2]; exact sim_set h _ _ _
  case MUL rd r1 r2 => simp only [execInstrBr, astep]; rw [h.1 r1, h.1 r2]; exact sim_set h _ _ _
  case ADDI rd rs imm => simp only [execInstrBr, astep]; rw [h.1 rs]; exact sim_set h _ _ _
  case ANDI rd rs imm => simp only [execInstrBr, astep]; rw [h.1 rs]; exact sim_set h _ _ _
  case SLTIU rd rs imm => simp only [execInstrBr, astep]; rw [h.1 rs]; exact sim_set h _ _ _
  case SLLI rd rs sh => simp only [execInstrBr, astep]; rw [h.1 rs]; exact sim_set h _ _ _
  case SRLI rd rs sh => simp only [execInstrBr, astep]; rw [h.1 rs]; exact sim_set h _ _ _
  case LUI rd imm => exact sim_set h _ _ _
  case LD rd rb off =>
    show Sim ((st.setReg rd (st.getMem (st.getReg rb + signExtend12 off))).setPC (st.pc + 4)) _
    rw [ea_sim h, word_of_aligned hv.2, h.2.read (by omega)]
    exact sim_set h _ _ _
  case LWU rd rb off =>
    show Sim ((st.setReg rd ((st.getWord32 (st.getReg rb + signExtend12 off)).zeroExtend 64)).setPC (st.pc + 4)) _
    rw [ea_sim h]
    unfold MachineState.getWord32
    rw [align_word, h.2.read (A := (ea a rb off).toNat / 8) (by omega), byteOffset_toNat]
    exact sim_set h _ _ _
  case LBU rd rb off =>
    show Sim ((st.setReg rd ((st.getByte (st.getReg rb + signExtend12 off)).zeroExtend 64)).setPC (st.pc + 4)) _
    rw [ea_sim h]
    unfold MachineState.getByte
    rw [align_word, h.2.read (A := (ea a rb off).toNat / 8) (by omega), byteOffset_toNat]
    exact sim_set h _ _ _
  case SD rb rv off =>
    show Sim ((st.setMem (st.getReg rb + signExtend12 off) (st.getReg rv)).setPC (st.pc + 4)) _
    rw [ea_sim h, h.1 rv, word_of_aligned hv.2]
    refine ⟨fun r => ?_, ((h.2.store (by omega) _).setPC _)⟩
    rw [MachineState.getReg_setPC, GradedTwoPermutation.Opening.getReg_setMem, h.1 r]
    exact (AS.get_st8 _ _ _ _).symm
  case SW rb rv off =>
    show Sim ((st.setWord32 (st.getReg rb + signExtend12 off) ((st.getReg rv).truncate 32)).setPC (st.pc + 4)) _
    rw [ea_sim h, h.1 rv]
    unfold MachineState.setWord32
    simp only
    rw [align_word, h.2.read (A := (ea a rb off).toNat / 8) (by omega), byteOffset_toNat]
    refine ⟨fun r => ?_, ((h.2.store (by omega) _).setPC _)⟩
    rw [MachineState.getReg_setPC, GradedTwoPermutation.Opening.getReg_setMem, h.1 r]
    exact (AS.get_st8 _ _ _ _).symm
  case SH rb rv off =>
    show Sim ((st.setHalfword (st.getReg rb + signExtend12 off) ((st.getReg rv).truncate 16)).setPC (st.pc + 4)) _
    rw [ea_sim h, h.1 rv]
    unfold MachineState.setHalfword
    simp only
    rw [align_word, h.2.read (A := (ea a rb off).toNat / 8) (by omega), byteOffset_toNat]
    refine ⟨fun r => ?_, ((h.2.store (by omega) _).setPC _)⟩
    rw [MachineState.getReg_setPC, GradedTwoPermutation.Opening.getReg_setMem, h.1 r]
    exact (AS.get_st8 _ _ _ _).symm
  case SB rb rv off =>
    show Sim ((st.setByte (st.getReg rb + signExtend12 off) ((st.getReg rv).truncate 8)).setPC (st.pc + 4)) _
    rw [ea_sim h, h.1 rv]
    unfold MachineState.setByte
    simp only
    rw [align_word, h.2.read (A := (ea a rb off).toNat / 8) (by omega), byteOffset_toNat]
    refine ⟨fun r => ?_, ((h.2.store (by omega) _).setPC _)⟩
    rw [MachineState.getReg_setPC, GradedTwoPermutation.Opening.getReg_setMem, h.1 r]
    exact (AS.get_st8 _ _ _ _).symm

end GradedParent.C7
