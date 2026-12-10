import CommitGolf.Riscv

/-! # C6: a checked interval analysis for RISC-V images

An abstract state assigns each register an interval of natural numbers (its `toNat` value). The
transfer function `absStep` is evaluated by the kernel over the concrete check image (module
`C6Table`); this module proves it sound once against the unchanged official step semantics
(`CommitGolf.Riscv.ordinaryStep`, `execInstrBr`) and the oracle reply write (`writeOracleAnswer`).

The analysis is not trusted: every table it is applied to is re-checked by `decide +kernel`, and
every conclusion below is a theorem about `ordinaryStep`.

Memory facts used: `G2` (every 64-bit cell at an address in `[512, 2560)` holds a value below
`512`), and `LowFrame` (no cell below `2560` changes). -/

namespace CommitGolfCandidate.C6
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

set_option autoImplicit false

local notation "WORD" => (18446744073709551616 : Nat)

theorem two_pow_64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num

theorem word_lt (x : Word) : x.toNat < 18446744073709551616 := by
  rw [← two_pow_64]; exact x.isLt

/-! ### Registers by number -/

def regOfNat : Nat → Reg
  | 1 => .x1 | 2 => .x2 | 3 => .x3 | 4 => .x4 | 5 => .x5 | 6 => .x6 | 7 => .x7 | 8 => .x8
  | 9 => .x9 | 10 => .x10 | 11 => .x11 | 12 => .x12 | 13 => .x13 | 14 => .x14 | 15 => .x15
  | 16 => .x16 | 17 => .x17 | 18 => .x18 | 19 => .x19 | 20 => .x20 | 21 => .x21 | 22 => .x22
  | 23 => .x23 | 24 => .x24 | 25 => .x25 | 26 => .x26 | 27 => .x27 | 28 => .x28 | 29 => .x29
  | 30 => .x30 | 31 => .x31 | _ => .x0

theorem regOfNat_toNat (r : Reg) : regOfNat r.toNat = r := by cases r <;> rfl

theorem reg_toNat_inj {r s : Reg} (h : r.toNat = s.toNat) : r = s := by
  rw [← regOfNat_toNat r, h, regOfNat_toNat]

/-! ### Intervals -/

structure Itv where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

namespace Itv

def top : Itv := ⟨0, 18446744073709551615⟩

def Mem (i : Itv) (x : Nat) : Prop := i.lo ≤ x ∧ x ≤ i.hi

/-- `a ⊆ b`. -/
def sub (a b : Itv) : Bool := decide (b.lo ≤ a.lo) && decide (a.hi ≤ b.hi)

theorem mem_top (x : Word) : top.Mem x.toNat := by
  have := word_lt x
  exact ⟨Nat.zero_le _, by simp only [top]; omega⟩

theorem mem_of_sub {a b : Itv} {x : Nat} (h : a.sub b = true) (m : a.Mem x) : b.Mem x := by
  simp only [sub, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨m1, m2⟩ := m
  exact ⟨by omega, by omega⟩

end Itv

/-! ### Abstract states -/

abbrev AState := List (Nat × Itv)

def aget : AState → Nat → Itv
  | [], _ => Itv.top
  | p :: rest, n => if p.1 = n then p.2 else aget rest n

def aset (a : AState) (r : Reg) (v : Itv) : AState :=
  if r = .x0 then a else (r.toNat, v) :: a

/-- Every constraint of `b` is implied by `a`. -/
def ale (a b : AState) : Bool := b.all (fun p => (aget a p.1).sub p.2)

def Holds (a : AState) (st : MachineState) : Prop :=
  ∀ r : Reg, (aget a r.toNat).Mem (st.getReg r).toNat

/-- Operand read; `x0` reads zero. -/
def rv (a : AState) (r : Reg) : Itv := if r = .x0 then ⟨0, 0⟩ else aget a r.toNat

theorem rv_mem {a : AState} {st : MachineState} (h : Holds a st) (r : Reg) :
    (rv a r).Mem (st.getReg r).toNat := by
  unfold rv
  split
  · rename_i hr; subst hr
    exact ⟨Nat.le_refl _, by simp [MachineState.getReg]⟩
  · exact h r

theorem aget_cases (b : AState) (n : Nat) :
    aget b n = Itv.top ∨ ∃ p ∈ b, p.1 = n ∧ aget b n = p.2 := by
  induction b with
  | nil => left; rfl
  | cons p rest ih =>
    simp only [aget]
    split
    · rename_i hp
      exact Or.inr ⟨p, List.mem_cons_self, hp, rfl⟩
    · rcases ih with e | ⟨q, hq, h1, h2⟩
      · exact Or.inl e
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩

theorem holds_of_ale {a b : AState} {st : MachineState} (h : Holds a st) (le : ale a b = true) :
    Holds b st := by
  intro r
  rcases aget_cases b r.toNat with e | ⟨p, hp, h1, h2⟩
  · rw [e]; exact Itv.mem_top _
  · rw [h2]
    unfold ale at le
    rw [List.all_eq_true] at le
    have hs := le p hp
    rw [h1] at hs
    exact Itv.mem_of_sub hs (h r)

theorem holds_aset {a : AState} {st nxt : MachineState} {rd : Reg} {v : Itv}
    (h : Holds a st) (other : ∀ r, r ≠ rd → nxt.getReg r = st.getReg r)
    (new : rd ≠ .x0 → v.Mem (nxt.getReg rd).toNat) (zero : rd = .x0 → nxt.getReg rd = st.getReg rd) :
    Holds (aset a rd v) nxt := by
  intro r
  unfold aset
  split
  · rename_i h0
    by_cases hr : r = rd
    · subst hr; rw [zero h0]; exact h r
    · rw [other r hr]; exact h r
  · rename_i h0
    simp only [aget]
    split
    · rename_i heq
      have := reg_toNat_inj heq
      subst this
      exact new h0
    · rename_i hne
      have : r ≠ rd := fun e => hne (by rw [e])
      rw [other r this]; exact h r

theorem holds_same {a : AState} {st nxt : MachineState} (h : Holds a st)
    (same : ∀ r, nxt.getReg r = st.getReg r) : Holds a nxt := by
  intro r; rw [same r]; exact h r

/-! ### Memory predicates -/

/-- Cells at addresses in `[512, 2560)` hold values below `512` (the frontier list and its zero tail). -/
def G2 (st : MachineState) : Prop :=
  ∀ a : Word, 512 ≤ a.toNat → a.toNat < 2560 → (st.mem a).toNat < 512

/-- No memory cell below `2560` changes (the mark array and the frontier list). -/
def LowFrame (st nxt : MachineState) : Prop := ∀ a : Word, a.toNat < 2560 → nxt.mem a = st.mem a

theorem LowFrame.refl (st : MachineState) : LowFrame st st := fun _ _ => rfl

theorem LowFrame.trans {a b c : MachineState} (ab : LowFrame a b) (bc : LowFrame b c) : LowFrame a c :=
  fun x hx => (bc x hx).trans (ab x hx)

theorem G2.of_frame {st nxt : MachineState} (g : G2 st) (f : LowFrame st nxt) : G2 nxt := by
  intro a h1 h2; rw [f a h2]; exact g a h1 h2

/-! ### Alignment -/

theorem byteOffset_mod (address : Word) : byteOffset address = address.toNat % 8 := by
  unfold byteOffset
  rw [BitVec.toNat_and]
  change address.toNat &&& (2^3-1) = address.toNat % 2^3
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem align_add_offset (address : Word) :
    alignToDword address + BitVec.ofNat 64 (byteOffset address) = address := by
  unfold alignToDword byteOffset
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have disjoint : (address &&& ~~~7#64) &&& (address &&& 7#64) = 0 := by
    ext i
    simp only [BitVec.getElem_and, BitVec.getElem_not]
    cases h : (7#64)[i] <;> simp
  have combined : (address &&& ~~~7#64) ||| (address &&& 7#64) = address := by
    ext i
    simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
    cases h : (7#64)[i] <;> simp
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ disjoint, combined]

theorem align_toNat (address : Word) :
    (alignToDword address).toNat = address.toNat - address.toNat % 8 := by
  have parts := congrArg BitVec.toNat (align_add_offset address)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, byteOffset_mod, two_pow_64] at parts
  have le : (alignToDword address).toNat ≤ address.toNat := by
    unfold alignToDword; rw [BitVec.toNat_and]; exact Nat.and_le_left
  have small : address.toNat % 8 % 18446744073709551616 = address.toNat % 8 := by omega
  rw [small] at parts
  have := word_lt address
  have := word_lt (alignToDword address)
  omega

/-- A write whose containing doubleword starts at or above an 8-aligned bound `L` keeps every cell
below `L`. -/
theorem align_ge {address : Word} {L : Nat} (hL : L % 8 = 0) (h : L ≤ address.toNat) :
    L ≤ (alignToDword address).toNat := by
  rw [align_toNat]; omega

theorem setMem_low {st : MachineState} {x : Word} {v : Word} {L : Nat} (h : L ≤ x.toNat)
    (a : Word) (ha : a.toNat < L) : (st.setMem x v).mem a = st.mem a := by
  have : a ≠ x := fun e => by rw [e] at ha; omega
  simp [MachineState.setMem, this]

theorem setByte_low {st : MachineState} {x : Word} {b : BitVec 8} {L : Nat} (hL : L % 8 = 0)
    (h : L ≤ x.toNat) (a : Word) (ha : a.toNat < L) : (st.setByte x b).mem a = st.mem a :=
  setMem_low (align_ge hL h) a ha

theorem setHalfword_low {st : MachineState} {x : Word} {b : BitVec 16} {L : Nat} (hL : L % 8 = 0)
    (h : L ≤ x.toNat) (a : Word) (ha : a.toNat < L) : (st.setHalfword x b).mem a = st.mem a :=
  setMem_low (align_ge hL h) a ha

theorem setWord32_low {st : MachineState} {x : Word} {b : BitVec 32} {L : Nat} (hL : L % 8 = 0)
    (h : L ≤ x.toNat) (a : Word) (ha : a.toNat < L) : (st.setWord32 x b).mem a = st.mem a :=
  setMem_low (align_ge hL h) a ha

/-! ### Interval transfer functions -/

def iAddC (a : Itv) (c : Nat) : Itv :=
  if a.hi + c < 18446744073709551616 then ⟨a.lo + c, a.hi + c⟩
  else if 18446744073709551616 ≤ a.lo + c ∧ a.hi + c < 36893488147419103232 then
    ⟨a.lo + c - 18446744073709551616, a.hi + c - 18446744073709551616⟩
  else Itv.top

theorem iAddC_mem {a : Itv} {c x : Nat} (hx : a.Mem x) (_hxw : x < 18446744073709551616)
    (hc : c < 18446744073709551616) : (iAddC a c).Mem ((x + c) % 18446744073709551616) := by
  obtain ⟨h1, h2⟩ := hx
  unfold iAddC
  split
  · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  · split
    · rename_i hb
      obtain ⟨hb1, hb2⟩ := hb
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨Nat.zero_le _, by simp only [Itv.top]; omega⟩

def iAdd (a b : Itv) : Itv :=
  if a.hi + b.hi < 18446744073709551616 then ⟨a.lo + b.lo, a.hi + b.hi⟩ else Itv.top

theorem iAdd_mem {a b : Itv} {x y : Nat} (hx : a.Mem x) (hy : b.Mem y) (_hxw : x < 18446744073709551616)
    (hyw : y < 18446744073709551616) : (iAdd a b).Mem ((x + y) % 18446744073709551616) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  unfold iAdd
  split
  · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  · exact ⟨Nat.zero_le _, by simp only [Itv.top]; omega⟩

def iSub (a b : Itv) : Itv :=
  if b.hi ≤ a.lo then ⟨a.lo - b.hi, a.hi - b.lo⟩ else Itv.top

theorem iSub_mem {a b : Itv} {x y : Nat} (hx : a.Mem x) (hy : b.Mem y) (hxw : x < 18446744073709551616)
    (hyw : y < 18446744073709551616) :
    (iSub a b).Mem ((18446744073709551616 - y + x) % 18446744073709551616) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  unfold iSub
  split
  · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  · exact ⟨Nat.zero_le _, by simp only [Itv.top]; omega⟩

def iShl (a : Itv) (s : Nat) : Itv :=
  if a.hi * 2 ^ s < 18446744073709551616 then ⟨a.lo * 2 ^ s, a.hi * 2 ^ s⟩ else Itv.top

theorem iShl_mem {a : Itv} {x s : Nat} (hx : a.Mem x) :
    (iShl a s).Mem ((x * 2 ^ s) % 18446744073709551616) := by
  obtain ⟨h1, h2⟩ := hx
  unfold iShl
  split
  · rename_i hs
    have m1 := Nat.mul_le_mul_right (2 ^ s) h1
    have m2 := Nat.mul_le_mul_right (2 ^ s) h2
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨m1, m2⟩
  · exact ⟨Nat.zero_le _, by simp only [Itv.top]; omega⟩

def iShr (a : Itv) (s : Nat) : Itv := ⟨a.lo / 2 ^ s, a.hi / 2 ^ s⟩

theorem iShr_mem {a : Itv} {x s : Nat} (hx : a.Mem x) : (iShr a s).Mem (x / 2 ^ s) :=
  ⟨Nat.div_le_div_right hx.1, Nat.div_le_div_right hx.2⟩

def iAndC (a : Itv) (c : Nat) : Itv := ⟨0, min a.hi c⟩

theorem iAndC_mem {a : Itv} {x c : Nat} (hx : a.Mem x) : (iAndC a c).Mem (x &&& c) :=
  ⟨Nat.zero_le _, le_min (Nat.and_le_left.trans hx.2) Nat.and_le_right⟩

/-- Doubleword loads from the frontier list area return frontier node numbers (`G2`). -/
def ldItv (address : Itv) : Itv :=
  if 512 ≤ address.lo ∧ address.hi < 2560 then ⟨0, 511⟩ else Itv.top

def luiWord (imm : BitVec 20) : Word := ((imm.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)

def sx12 (imm : BitVec 12) : Nat := (signExtend12 imm).toNat

/-- The successor word index of a control transfer by `off` bytes from word `pc`. -/
def tgt (pc off : Nat) : Option Nat :=
  if 4096 ≤ (4096 + 4 * pc + off) % 18446744073709551616 ∧
      (4096 + 4 * pc + off) % 18446744073709551616 % 4 = 0 then
    some (((4096 + 4 * pc + off) % 18446744073709551616 - 4096) / 4)
  else none

theorem tgt_spec {pc off t : Nat} (h : tgt pc off = some t) :
    (4096 + 4 * pc + off) % 18446744073709551616 = 4096 + 4 * t := by
  unfold tgt at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    omega
  · simp at h

/-! ### Abstract step -/

structure AStep where
  succs : List (Nat × AState)
  write : Option (Itv × Nat)
  dest : Option Reg

def alu (pc : Nat) (a : AState) (rd : Reg) (v : Itv) : AStep := ⟨[(pc + 1, aset a rd v)], none, some rd⟩

def storeStep (pc : Nat) (a : AState) (address : Itv) (width : Nat) : AStep :=
  ⟨[(pc + 1, a)], some (address, width), none⟩

/-- Branch refinement against `x0`. -/
def refEq (a : AState) (rs1 rs2 : Reg) : AState := if rs2 = .x0 then aset a rs1 ⟨0, 0⟩ else a

def refNe (a : AState) (rs1 rs2 : Reg) : AState :=
  if rs2 = .x0 then aset a rs1 ⟨max 1 (rv a rs1).lo, (rv a rs1).hi⟩ else a

def absStep (pc : Nat) (a : AState) : Instr → Option AStep
  | .ADD rd rs1 rs2 => some (alu pc a rd (iAdd (rv a rs1) (rv a rs2)))
  | .SUB rd rs1 rs2 => some (alu pc a rd (iSub (rv a rs1) (rv a rs2)))
  | .SLL rd _ _ => some (alu pc a rd Itv.top)
  | .SRL rd _ _ => some (alu pc a rd Itv.top)
  | .AND rd _ _ => some (alu pc a rd Itv.top)
  | .OR rd _ _ => some (alu pc a rd Itv.top)
  | .SLTU rd _ _ => some (alu pc a rd Itv.top)
  | .MUL rd _ _ => some (alu pc a rd Itv.top)
  | .ADDI rd rs1 imm => some (alu pc a rd (iAddC (rv a rs1) (sx12 imm)))
  | .ANDI rd rs1 imm => some (alu pc a rd (iAndC (rv a rs1) (sx12 imm)))
  | .SLTIU rd _ _ => some (alu pc a rd Itv.top)
  | .SLLI rd rs1 sh => some (alu pc a rd (iShl (rv a rs1) sh.toNat))
  | .SRLI rd rs1 sh => some (alu pc a rd (iShr (rv a rs1) sh.toNat))
  | .LUI rd imm => some (alu pc a rd ⟨(luiWord imm).toNat, (luiWord imm).toNat⟩)
  | .LD rd rs1 off => some (alu pc a rd (ldItv (iAddC (rv a rs1) (sx12 off))))
  | .LWU rd _ _ => some (alu pc a rd Itv.top)
  | .LBU rd _ _ => some (alu pc a rd Itv.top)
  | .SD rs1 _ off => some (storeStep pc a (iAddC (rv a rs1) (sx12 off)) 8)
  | .SW rs1 _ off => some (storeStep pc a (iAddC (rv a rs1) (sx12 off)) 4)
  | .SH rs1 _ off => some (storeStep pc a (iAddC (rv a rs1) (sx12 off)) 2)
  | .SB rs1 _ off => some (storeStep pc a (iAddC (rv a rs1) (sx12 off)) 1)
  | .BEQ rs1 rs2 off => (tgt pc (signExtend13 off).toNat).map fun t =>
      ⟨[(pc + 1, refNe a rs1 rs2), (t, refEq a rs1 rs2)], none, none⟩
  | .BNE rs1 rs2 off => (tgt pc (signExtend13 off).toNat).map fun t =>
      ⟨[(pc + 1, refEq a rs1 rs2), (t, refNe a rs1 rs2)], none, none⟩
  | .BLTU _ _ off => (tgt pc (signExtend13 off).toNat).map fun t => ⟨[(pc + 1, a), (t, a)], none, none⟩
  | .BGEU _ _ off => (tgt pc (signExtend13 off).toNat).map fun t => ⟨[(pc + 1, a), (t, a)], none, none⟩
  | .JAL rd off => if rd = .x0 then
      (tgt pc (signExtend21 off).toNat).map fun t => ⟨[(t, a)], none, none⟩ else none
  | _ => none

/-- Writes are confined to `[2560, 2^64)` without wraparound. -/
def writeOK : Option (Itv × Nat) → Bool
  | none => true
  | some (address, width) => decide (2560 ≤ address.lo) && decide (address.hi + width ≤ 18446744073709551616)

/-! ### Soundness of one ordinary step -/

theorem ordinary_base {st nxt : MachineState} {i : Instr} (h : ordinaryStep st (.base i) = some nxt)
    (supported : ∃ s pc a, absStep pc a i = some s) :
    memoryArgumentsValid st i = true ∧ execInstrBr st i = nxt := by
  obtain ⟨s, pc, a, hs⟩ := supported
  cases i <;> simp only [absStep, reduceCtorEq] at hs <;>
    (simp only [ordinaryStep] at h; split at h <;> simp_all)

theorem pc_next {st : MachineState} {pc : Nat} (hpc : st.pc.toNat = 4096 + 4 * pc)
    (small : 4096 + 4 * pc + 4 < 18446744073709551616) :
    (st.pc + 4).toNat = 4096 + 4 * (pc + 1) := by
  rw [BitVec.toNat_add, hpc]
  change (4096 + 4 * pc + 4 % 2 ^ 64) % 2 ^ 64 = _
  rw [two_pow_64]
  omega

theorem pc_branch {st : MachineState} {pc off t : Nat} (hpc : st.pc.toNat = 4096 + 4 * pc)
    (w : Word) (hw : w.toNat = off) (h : tgt pc off = some t) :
    (st.pc + w).toNat = 4096 + 4 * t := by
  rw [BitVec.toNat_add, hpc, hw, two_pow_64]
  exact tgt_spec h

theorem alu_sound {pc : Nat} {a : AState} {rd : Reg} {v : Itv} {st : MachineState} {value : Word}
    (hpc : st.pc.toNat = 4096 + 4 * pc) (small : 4096 + 4 * pc + 4 < 18446744073709551616)
    (hH : Holds a st) (hv : rd ≠ .x0 → v.Mem value.toNat) :
    let nxt := (st.setReg rd value).setPC (st.pc + 4)
    ∃ q ∈ (alu pc a rd v).succs, nxt.pc.toNat = 4096 + 4 * q.1 ∧ Holds q.2 nxt ∧
      (∀ r : Reg, (alu pc a rd v).dest ≠ some r → nxt.getReg r = st.getReg r) ∧ nxt.mem = st.mem := by
  intro nxt
  refine ⟨(pc + 1, aset a rd v), List.mem_singleton_self _, ?_, ?_, ?_, ?_⟩
  · exact pc_next hpc small
  · apply holds_aset hH
    · intro r hr
      simp only [nxt, MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)
    · intro h0
      simp only [nxt, MachineState.getReg_setPC, MachineState.getReg_setReg_eq h0]
      exact hv h0
    · intro h0
      subst h0
      simp only [nxt, MachineState.getReg_setPC]
      rfl
  · intro r hr
    simp only [alu, ne_eq, Option.some.injEq] at hr
    simp only [nxt, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ _ _ _ hr
  · cases rd <;> rfl


theorem getReg_setMem (st : MachineState) (x v : Word) (r : Reg) : (st.setMem x v).getReg r = st.getReg r := by
  cases r <;> rfl

theorem getReg_setByte (st : MachineState) (x : Word) (b : BitVec 8) (r : Reg) :
    (st.setByte x b).getReg r = st.getReg r := by cases r <;> rfl

theorem getReg_setHalfword (st : MachineState) (x : Word) (b : BitVec 16) (r : Reg) :
    (st.setHalfword x b).getReg r = st.getReg r := by cases r <;> rfl

theorem getReg_setWord32 (st : MachineState) (x : Word) (b : BitVec 32) (r : Reg) :
    (st.setWord32 x b).getReg r = st.getReg r := by cases r <;> rfl

theorem alu_case {pc : Nat} {a : AState} {rd : Reg} {v : Itv} {st : MachineState} {value : Word}
    (hpc : st.pc.toNat = 4096 + 4 * pc) (small : 4096 + 4 * pc + 4 < 18446744073709551616)
    (hH : Holds a st) (hv : rd ≠ .x0 → v.Mem value.toNat) :
    ∃ q ∈ (alu pc a rd v).succs, ((st.setReg rd value).setPC (st.pc + 4)).pc.toNat = 4096 + 4 * q.1 ∧
      Holds q.2 ((st.setReg rd value).setPC (st.pc + 4)) ∧
      (∀ r : Reg, (alu pc a rd v).dest ≠ some r →
        ((st.setReg rd value).setPC (st.pc + 4)).getReg r = st.getReg r) ∧
      LowFrame st ((st.setReg rd value).setPC (st.pc + 4)) := by
  obtain ⟨q, hq, h1, h2, h3, h4⟩ := alu_sound (v := v) hpc small hH hv
  exact ⟨q, hq, h1, h2, h3, fun x _ => by rw [h4]⟩

/-- The address of a load or store: base register plus sign-extended offset. -/
theorem address_mem {a : AState} {st : MachineState} (hH : Holds a st) (rs1 : Reg) (off : BitVec 12) :
    (iAddC (rv a rs1) (sx12 off)).Mem (st.getReg rs1 + signExtend12 off).toNat := by
  rw [BitVec.toNat_add, two_pow_64]
  exact iAddC_mem (rv_mem hH rs1) (word_lt _) (word_lt _)

theorem store_case {pc : Nat} {a : AState} {address : Itv} {width : Nat} {st nxt : MachineState}
    (hpc : st.pc.toNat = 4096 + 4 * pc) (small : 4096 + 4 * pc + 4 < 18446744073709551616)
    (hH : Holds a st) (x : Word) (hx : address.Mem x.toNat)
    (hw : writeOK (storeStep pc a address width).write = true)
    (shape : nxt.pc = st.pc + 4) (regs : ∀ r, nxt.getReg r = st.getReg r)
    (frame : 2560 ≤ x.toNat → LowFrame st nxt) :
    ∃ q ∈ (storeStep pc a address width).succs, nxt.pc.toNat = 4096 + 4 * q.1 ∧ Holds q.2 nxt ∧
      (∀ r : Reg, (storeStep pc a address width).dest ≠ some r → nxt.getReg r = st.getReg r) ∧
      LowFrame st nxt := by
  simp only [storeStep, writeOK, Bool.and_eq_true, decide_eq_true_eq] at hw
  refine ⟨(pc + 1, a), List.mem_singleton_self _, ?_, holds_same hH regs, fun r _ => regs r, ?_⟩
  · rw [shape]; exact pc_next hpc small
  · exact frame (le_trans hw.1 hx.1)

theorem branch_case {pc t : Nat} {pa pb : AState} {st : MachineState} (cond : Bool) (off : Word)
    (hpc : st.pc.toNat = 4096 + 4 * pc) (small : 4096 + 4 * pc + 4 < 18446744073709551616)
    (ht : tgt pc off.toNat = some t)
    (hfall : cond = false → Holds pa (st.setPC (st.pc + 4)))
    (htake : cond = true → Holds pb (st.setPC (st.pc + off))) :
    ∃ q ∈ [(pc + 1, pa), (t, pb)],
      (if cond then st.setPC (st.pc + off) else st.setPC (st.pc + 4)).pc.toNat = 4096 + 4 * q.1 ∧
      Holds q.2 (if cond then st.setPC (st.pc + off) else st.setPC (st.pc + 4)) ∧
      (∀ r : Reg, (none : Option Reg) ≠ some r →
        (if cond then st.setPC (st.pc + off) else st.setPC (st.pc + 4)).getReg r = st.getReg r) ∧
      LowFrame st (if cond then st.setPC (st.pc + off) else st.setPC (st.pc + 4)) := by
  cases cond with
  | false =>
    refine ⟨(pc + 1, pa), by simp, ?_, hfall rfl, fun r _ => by simp, fun _ _ => rfl⟩
    exact pc_next hpc small
  | true =>
    refine ⟨(t, pb), by simp, ?_, htake rfl, fun r _ => by simp, fun _ _ => rfl⟩
    exact pc_branch hpc off rfl ht

theorem refEq_holds {a : AState} {st : MachineState} {rs1 rs2 : Reg} (hH : Holds a st) (nxt : MachineState)
    (same : ∀ r, nxt.getReg r = st.getReg r) (eq : st.getReg rs1 = st.getReg rs2) :
    Holds (refEq a rs1 rs2) nxt := by
  unfold refEq
  split
  · rename_i h2
    subst h2
    apply holds_aset hH (fun r _ => same r)
    · intro _
      rw [same, eq]
      exact ⟨by simp [MachineState.getReg], by simp [MachineState.getReg]⟩
    · intro _; exact same _
  · exact holds_same hH same

theorem refNe_holds {a : AState} {st : MachineState} {rs1 rs2 : Reg} (hH : Holds a st) (nxt : MachineState)
    (same : ∀ r, nxt.getReg r = st.getReg r) (ne : st.getReg rs1 ≠ st.getReg rs2) :
    Holds (refNe a rs1 rs2) nxt := by
  unfold refNe
  split
  · rename_i h2
    subst h2
    apply holds_aset hH (fun r _ => same r)
    · intro _
      rw [same]
      have m := rv_mem hH rs1
      have pos : 1 ≤ (st.getReg rs1).toNat := by
        by_contra hz
        apply ne
        have : (st.getReg rs1).toNat = 0 := by omega
        have z : st.getReg rs1 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using this)
        rw [z]; rfl
      exact ⟨max_le pos m.1, m.2⟩
    · intro _; exact same _
  · exact holds_same hH same

/-- **Soundness of the abstract step** for every supported ordinary instruction. -/
theorem absStep_sound {pc : Nat} {a : AState} {i : Instr} {s : AStep} (hs : absStep pc a i = some s)
    {st nxt : MachineState} (hpc : st.pc.toNat = 4096 + 4 * pc)
    (small : 4096 + 4 * pc + 4 < 18446744073709551616)
    (hH : Holds a st) (hG : G2 st) (hw : writeOK s.write = true)
    (hstep : ordinaryStep st (.base i) = some nxt) :
    ∃ q ∈ s.succs, nxt.pc.toNat = 4096 + 4 * q.1 ∧ Holds q.2 nxt ∧
      (∀ r : Reg, s.dest ≠ some r → nxt.getReg r = st.getReg r) ∧ LowFrame st nxt := by
  obtain ⟨_, exec⟩ := ordinary_base hstep ⟨s, pc, a, hs⟩
  subst exec
  cases i with
  | ADD rd rs1 rs2 =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => by
      rw [BitVec.toNat_add, two_pow_64]
      exact iAdd_mem (rv_mem hH rs1) (rv_mem hH rs2) (word_lt _) (word_lt _)
  | SUB rd rs1 rs2 =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => by
      rw [BitVec.toNat_sub, two_pow_64]
      exact iSub_mem (rv_mem hH rs1) (rv_mem hH rs2) (word_lt _) (word_lt _)
  | SLL rd _ _ =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => Itv.mem_top _
  | SRL rd _ _ =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => Itv.mem_top _
  | AND rd _ _ =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => Itv.mem_top _
  | OR rd _ _ =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => Itv.mem_top _
  | SLTU rd _ _ =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => Itv.mem_top _
  | MUL rd _ _ =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => Itv.mem_top _
  | SLTIU rd _ _ =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => Itv.mem_top _
  | LWU rd _ _ =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => Itv.mem_top _
  | LBU rd _ _ =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => Itv.mem_top _
  | ADDI rd rs1 imm =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => by
      rw [BitVec.toNat_add, two_pow_64]
      exact iAddC_mem (rv_mem hH rs1) (word_lt _) (word_lt _)
  | ANDI rd rs1 imm =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => by
      rw [BitVec.toNat_and]
      exact iAndC_mem (rv_mem hH rs1)
  | SLLI rd rs1 sh =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, two_pow_64]
      exact iShl_mem (rv_mem hH rs1)
  | SRLI rd rs1 sh =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact iShr_mem (rv_mem hH rs1)
  | LUI rd imm =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | LD rd rs1 off =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact alu_case hpc small hH fun _ => by
      have am := address_mem hH rs1 off
      unfold ldItv
      split
      · rename_i hb
        obtain ⟨hb1, hb2⟩ := hb
        have := hG (st.getReg rs1 + signExtend12 off) (le_trans hb1 am.1) (lt_of_le_of_lt am.2 hb2)
        exact ⟨Nat.zero_le _, by
          change (st.getMem (st.getReg rs1 + signExtend12 off)).toNat ≤ 511
          simp only [MachineState.getMem]; omega⟩
      · exact Itv.mem_top _
  | SD rs1 rs2 off =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact store_case hpc small hH _ (address_mem hH rs1 off) hw rfl
      (fun r => by simp [execInstrBr, getReg_setMem])
      (fun h x hx => by
        change (st.setMem (st.getReg rs1 + signExtend12 off) (st.getReg rs2)).mem x = st.mem x
        exact setMem_low h x hx)
  | SW rs1 rs2 off =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact store_case hpc small hH _ (address_mem hH rs1 off) hw rfl
      (fun r => by simp [execInstrBr, getReg_setWord32])
      (fun h x hx => by
        change (st.setWord32 (st.getReg rs1 + signExtend12 off) _).mem x = st.mem x
        exact setWord32_low (by norm_num) h x hx)
  | SH rs1 rs2 off =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact store_case hpc small hH _ (address_mem hH rs1 off) hw rfl
      (fun r => by simp [execInstrBr, getReg_setHalfword])
      (fun h x hx => by
        change (st.setHalfword (st.getReg rs1 + signExtend12 off) _).mem x = st.mem x
        exact setHalfword_low (by norm_num) h x hx)
  | SB rs1 rs2 off =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact store_case hpc small hH _ (address_mem hH rs1 off) hw rfl
      (fun r => by simp [execInstrBr, getReg_setByte])
      (fun h x hx => by
        change (st.setByte (st.getReg rs1 + signExtend12 off) _).mem x = st.mem x
        exact setByte_low (by norm_num) h x hx)
  | BEQ rs1 rs2 off =>
    simp only [absStep] at hs
    cases ht : tgt pc (signExtend13 off).toNat with
    | none => rw [ht] at hs; simp at hs
    | some t =>
      rw [ht] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
      have := branch_case (pa := refNe a rs1 rs2) (pb := refEq a rs1 rs2)
        (st.getReg rs1 == st.getReg rs2) (signExtend13 off) hpc small ht
        (fun c => refNe_holds hH _ (fun r => by simp) (by simpa using c))
        (fun c => refEq_holds hH _ (fun r => by simp) (by simpa using c))
      simpa [execInstrBr] using this
  | BNE rs1 rs2 off =>
    simp only [absStep] at hs
    cases ht : tgt pc (signExtend13 off).toNat with
    | none => rw [ht] at hs; simp at hs
    | some t =>
      rw [ht] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
      have := branch_case (pa := refEq a rs1 rs2) (pb := refNe a rs1 rs2)
        (st.getReg rs1 != st.getReg rs2) (signExtend13 off) hpc small ht
        (fun c => refEq_holds hH _ (fun r => by simp) (by simpa using c))
        (fun c => refNe_holds hH _ (fun r => by simp) (by simpa using c))
      simpa [execInstrBr] using this
  | BLTU rs1 rs2 off =>
    simp only [absStep] at hs
    cases ht : tgt pc (signExtend13 off).toNat with
    | none => rw [ht] at hs; simp at hs
    | some t =>
      rw [ht] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
      have := branch_case (pa := a) (pb := a)
        (BitVec.ult (st.getReg rs1) (st.getReg rs2)) (signExtend13 off) hpc small ht
        (fun _ => holds_same hH (fun r => by simp)) (fun _ => holds_same hH (fun r => by simp))
      simpa [execInstrBr] using this
  | BGEU rs1 rs2 off =>
    simp only [absStep] at hs
    cases ht : tgt pc (signExtend13 off).toNat with
    | none => rw [ht] at hs; simp at hs
    | some t =>
      rw [ht] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
      have := branch_case (pa := a) (pb := a)
        (!BitVec.ult (st.getReg rs1) (st.getReg rs2)) (signExtend13 off) hpc small ht
        (fun _ => holds_same hH (fun r => by simp)) (fun _ => holds_same hH (fun r => by simp))
      simpa [execInstrBr] using this
  | JAL rd off =>
    simp only [absStep] at hs
    split at hs
    · rename_i h0
      subst h0
      cases ht : tgt pc (signExtend21 off).toNat with
      | none => rw [ht] at hs; simp at hs
      | some t =>
        rw [ht] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
        refine ⟨(t, a), List.mem_singleton_self _, ?_, ?_, ?_, fun _ _ => rfl⟩
        · exact pc_branch hpc (signExtend21 off) rfl ht
        · exact holds_same hH (fun r => by simp [execInstrBr, MachineState.setReg])
        · intro r _; simp [execInstrBr, MachineState.setReg]
    · simp at hs
  | _ => simp [absStep] at hs

/-! ### The oracle reply write -/

theorem foldl_setByte_frame (f : Nat → BitVec 8) (addr : Word)
    (hlo : 2560 ≤ addr.toNat) (hhi : addr.toNat + 200 ≤ 18446744073709551616) :
    ∀ (l : List Nat) (st : MachineState), (∀ i ∈ l, i < 200) →
      (l.foldl (fun s i => s.setByte (addr + BitVec.ofNat 64 i) (f i)) st).regs = st.regs ∧
      (l.foldl (fun s i => s.setByte (addr + BitVec.ofNat 64 i) (f i)) st).pc = st.pc ∧
      LowFrame st (l.foldl (fun s i => s.setByte (addr + BitVec.ofNat 64 i) (f i)) st) := by
  intro l
  induction l with
  | nil => intro st _; exact ⟨rfl, rfl, LowFrame.refl _⟩
  | cons i rest ih =>
    intro st hl
    simp only [List.foldl_cons]
    obtain ⟨r1, r2, r3⟩ := ih (st.setByte (addr + BitVec.ofNat 64 i) (f i))
      (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    have hi := hl i List.mem_cons_self
    have at_ : (addr + BitVec.ofNat 64 i).toNat = addr.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, two_pow_64]; omega
    refine ⟨r1.trans rfl, r2.trans rfl, ?_⟩
    exact LowFrame.trans (fun x hx => setByte_low (by norm_num) (by omega) x hx) r3

theorem writeBits_frame {bits : Nat} (st : MachineState) (addr : Word) (answer : BitVec bits)
    (hb : (bits + 7) / 8 ≤ 200) (hlo : 2560 ≤ addr.toNat) (hhi : addr.toNat + 200 ≤ 18446744073709551616) :
    (writeBits st addr answer).pc = st.pc + 4 ∧ (∀ r, (writeBits st addr answer).getReg r = st.getReg r) ∧
      LowFrame st (writeBits st addr answer) := by
  obtain ⟨r1, _, r3⟩ := foldl_setByte_frame (fun i => BitVec.ofNat 8 (answer.toNat / 2 ^ (8 * i))) addr hlo hhi
    (List.range ((bits + 7) / 8)) st (fun i hi => by rw [List.mem_range] at hi; omega)
  refine ⟨rfl, fun r => ?_, fun x hx => ?_⟩
  · unfold writeBits
    rw [MachineState.getReg_setPC]
    cases r <;> simp [MachineState.getReg, r1]
  · unfold writeBits
    exact r3 x hx

/-- **Soundness of a public call**: the reply write changes no register and no cell below `2560`. -/
theorem ecall_sound {a : AState} {st : MachineState} {pc : Nat}
    (hpc : st.pc.toNat = 4096 + 4 * pc) (small : 4096 + 4 * pc + 4 < 18446744073709551616)
    (hH : Holds a st) (hw : writeOK (some (rv a .x12, 200)) = true)
    (input : PublicSpec.Domain) (answer : PublicSpec.Range input) :
    (writeOracleAnswer st (st.getReg .x12) input answer).pc.toNat = 4096 + 4 * (pc + 1) ∧
      Holds a (writeOracleAnswer st (st.getReg .x12) input answer) ∧
      (∀ r, (writeOracleAnswer st (st.getReg .x12) input answer).getReg r = st.getReg r) ∧
      LowFrame st (writeOracleAnswer st (st.getReg .x12) input answer) := by
  simp only [writeOK, Bool.and_eq_true, decide_eq_true_eq] at hw
  have m := rv_mem hH .x12
  have hlo : 2560 ≤ (st.getReg .x12).toNat := le_trans hw.1 m.1
  have hhi : (st.getReg .x12).toNat + 200 ≤ 18446744073709551616 := by have := m.2; omega
  have key : ∀ {bits : Nat} (answer' : BitVec bits), (bits + 7) / 8 ≤ 200 →
      (writeBits st (st.getReg .x12) answer').pc.toNat = 4096 + 4 * (pc + 1) ∧
      Holds a (writeBits st (st.getReg .x12) answer') ∧
      (∀ r, (writeBits st (st.getReg .x12) answer').getReg r = st.getReg r) ∧
      LowFrame st (writeBits st (st.getReg .x12) answer') := by
    intro bits answer' hb
    obtain ⟨p1, p2, p3⟩ := writeBits_frame st (st.getReg .x12) answer' hb hlo hhi
    exact ⟨by rw [p1]; exact pc_next hpc small, holds_same hH p2, p2, p3⟩
  rcases input with q | q | q
  · exact key (bits := COMPRESSION_OUTPUT_LENGTH) answer (by decide)
  · exact key (bits := PERMUTATION_WIDTH) answer (by decide)
  · exact key (bits := PERMUTATION_WIDTH) answer (by decide)

end CommitGolfCandidate.C6
