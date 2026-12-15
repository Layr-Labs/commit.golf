import CommitGolfCandidate.TwoPermutationPackedOpeningFieldBytes
import CommitGolfCandidate.TwoPermutationPackedOpeningBytes
import CommitGolfCandidate.TwoPermutationPackedOpeningChunkCore

/-! Field copies by shift-merged doublewords. A field program is a list of `FOp`s: aligned `LD`s
from the source pointer `x7`, byte shifts and `OR`s in the scratch registers `x31`, `x1`, `x2`, and
`SD`/`SW`/`SH` stores at a constant displacement `d` from the record base in `x21`. `symRun` tracks, for
each scratch register, which source byte (or zero, or junk) each of its eight bytes holds, and checks that
the stores write source bytes `0, 1, …, S-1` in order with admissible alignment. `fops_run` proves that a
checked program behaves as `symRun` says on the machine: it copies the field, touches no other byte and no
doubleword below the record, changes only the scratch registers and takes one cycle per operation. -/
namespace TwoPermutationPrototype.PackedOpening.FieldOps
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open TwoPermutationPrototype.PackedOpening.Pack (load_dword_byte store_dword_byte store_half_byte eb_srl eb_sll
  eb_or eb_trunc16 toNat_w w_inj w_add getByte_of_mem getByte_setPC' shamt8 align_eq off_eq mem_setReg')
set_option maxRecDepth 8192

inductive FOp where
  | ld (rd : Reg) (o : Nat)
  | srli (rd rs : Reg) (a : Nat)
  | slli (rd rs : Reg) (a : Nat)
  | or (rd r1 r2 : Reg)
  | sd (rs : Reg) (o : Nat)
  | sw (rs : Reg) (o : Nat)
  | sh (rs : Reg) (o : Nat)
deriving DecidableEq

/-- The instruction of an operation whose stores are displaced by `d` from `x21`. -/
def fInstr (d : Nat) : FOp → Instr
  | .ld rd o => .LD rd .x7 (BitVec.ofNat 12 o)
  | .srli rd rs a => .SRLI rd rs (BitVec.ofNat 6 (8*a))
  | .slli rd rs a => .SLLI rd rs (BitVec.ofNat 6 (8*a))
  | .or rd r1 r2 => .OR rd r1 r2
  | .sd rs o => .SD .x21 rs (BitVec.ofNat 12 (d+o))
  | .sw rs o => .SW .x21 rs (BitVec.ofNat 12 (d+o))
  | .sh rs o => .SH .x21 rs (BitVec.ofNat 12 (d+o))

def scratch : Reg → Bool
  | .x31 | .x1 | .x2 => true
  | _ => false

theorem scratch_ne (rd : Reg) (h : scratch rd = true) : rd ≠ .x7 ∧ rd ≠ .x21 ∧ rd ≠ .x0 := by
  cases rd <;> simp [scratch] at h ⊢

inductive BD where
  | z
  | j
  | s (i : Nat)
deriving DecidableEq

structure Sym where
  n : Nat
  regs : List (Reg × List BD)

def look (regs : List (Reg × List BD)) (r : Reg) : Option (List BD) := (regs.find? (·.1 == r)).map (·.2)

def setR (regs : List (Reg × List BD)) (r : Reg) (d : List BD) : List (Reg × List BD) :=
  (r, d) :: regs.filter (·.1 != r)

def orBD : BD → BD → BD
  | .z, y => y
  | y, .z => y
  | _, _ => .j

def ldDesc (S o : Nat) : List BD := (List.range 8).map fun i => if o + i < S then .s (o + i) else .j

def stOK (d : List BD) (o w : Nat) : Bool := (List.range w).all fun i => d.getD i .j == .s (o + i)

/-- `r`: destination start modulo 8; `S`: field bytes; `W`: readable source bytes. -/
def symStep (r S W : Nat) (st : Sym) : FOp → Option Sym
  | .ld rd o => if scratch rd ∧ o % 8 = 0 ∧ o + 8 ≤ W then some ⟨st.n, setR st.regs rd (ldDesc S o)⟩ else none
  | .srli rd rs a =>
      match look st.regs rs with
      | some d => if scratch rd ∧ a < 8 then
          some ⟨st.n, setR st.regs rd ((List.range 8).map fun i => if i + a < 8 then d.getD (i + a) .j else .z)⟩
          else none
      | none => none
  | .slli rd rs a =>
      match look st.regs rs with
      | some d => if scratch rd ∧ a < 8 then
          some ⟨st.n, setR st.regs rd ((List.range 8).map fun i => if a ≤ i then d.getD (i - a) .j else .z)⟩
          else none
      | none => none
  | .or rd r1 r2 =>
      match look st.regs r1, look st.regs r2 with
      | some d1, some d2 => if scratch rd then
          some ⟨st.n, setR st.regs rd ((List.range 8).map fun i => orBD (d1.getD i .j) (d2.getD i .j))⟩
          else none
      | _, _ => none
  | .sd rs o =>
      match look st.regs rs with
      | some d => if o = st.n ∧ (r + o) % 8 = 0 ∧ o + 8 ≤ S ∧ stOK d o 8 then some ⟨o + 8, st.regs⟩ else none
      | none => none
  | .sw rs o =>
      match look st.regs rs with
      | some d => if o = st.n ∧ (r + o) % 4 = 0 ∧ o + 4 ≤ S ∧ stOK d o 4 then some ⟨o + 4, st.regs⟩ else none
      | none => none
  | .sh rs o =>
      match look st.regs rs with
      | some d => if o = st.n ∧ (r + o) % 2 = 0 ∧ o + 2 ≤ S ∧ stOK d o 2 then some ⟨o + 2, st.regs⟩ else none
      | none => none

def symRun (r S W : Nat) : List FOp → Sym → Option Sym
  | [], st => some st
  | op :: ops, st => (symStep r S W st op).bind (symRun r S W ops)

/-- A checked program writes exactly the field. -/
def Checked (r S W : Nat) (ops : List FOp) : Bool :=
  match symRun r S W ops ⟨0, []⟩ with
  | some st => st.n == S
  | none => false

def fRun (d : Nat) : List FOp → MachineState → MachineState
  | [], s => s
  | op :: ops, s => fRun d ops (execInstrBr s (fInstr d op))

/-! ### Byte facts -/

private theorem replace_word_read (word : Word) (v : BitVec 32) (slot index : Nat)
    (slotBound : slot < 2) (indexBound : index < 8) :
    extractByte (replaceWord32 word slot v) index =
      if index / 4 = slot then (v >>> ((index % 4) * 8)).truncate 8
      else extractByte word index := by
  interval_cases slot <;> interval_cases index <;>
    simp (config := {decide := true}) [extractByte, replaceWord32] <;>
    apply BitVec.eq_of_getLsbD_eq <;>
    intro bit bitBound <;> interval_cases bit <;>
    simp

theorem store_word_byte (s : MachineState) (A : Nat) (v : BitVec 32) (hA : A % 4 = 0) (hA' : A + 4 < 2^64)
    (a : Word) :
    (s.setWord32 (BitVec.ofNat 64 A) v).getByte a =
      if A ≤ a.toNat ∧ a.toNat < A + 4 then (v >>> ((a.toNat - A) * 8)).truncate 8 else s.getByte a := by
  have ha := a.isLt
  unfold MachineState.setWord32 MachineState.getByte
  simp only [MachineState.getMem, MachineState.setMem]
  rw [align_eq a, align_eq (BitVec.ofNat 64 A), off_eq a, off_eq (BitVec.ofNat 64 A), toNat_w _ (by omega : A < 2^64)]
  by_cases g : A ≤ a.toNat ∧ a.toNat < A + 4
  · have same : 8*(a.toNat/8) = 8*(A/8) := by omega
    rw [same, if_pos (beq_self_eq_true _), if_pos g, replace_word_read _ _ _ _ (by omega) (by omega),
      if_pos (by omega)]
    congr 2; omega
  · rw [if_neg g]
    by_cases same : 8*(a.toNat/8) = 8*(A/8)
    · rw [same, if_pos (beq_self_eq_true _), replace_word_read _ _ _ _ (by omega) (by omega), if_neg (by omega)]
    · rw [if_neg (by rw [beq_iff_eq, w_inj _ _ (by omega) (by omega)]; exact same)]

theorem eb_trunc32 (v : Word) (j : Nat) (hj : j < 4) :
    ((v.truncate 32) >>> (j * 8)).truncate 8 = extractByte v j := by
  unfold extractByte
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp [BitVec.getLsbD_ushiftRight, ht]
  intro _; omega

theorem setWord32_key (s : MachineState) (A : Nat) (v : BitVec 32) (L : Nat) (hL : L % 8 = 0) (le : L ≤ A)
    (hA : A + 8 ≤ 2^64) (k : Word) (hk : k.toNat < L) :
    (s.setWord32 (BitVec.ofNat 64 A) v).mem k = s.mem k := by
  have above := aligned_dword_above L A hL le hA
  unfold MachineState.setWord32 MachineState.setMem
  simp only
  rw [if_neg]
  intro e; rw [beq_iff_eq] at e; rw [e] at hk; omega

theorem setHalfword_key (s : MachineState) (A : Nat) (v : BitVec 16) (L : Nat) (hL : L % 8 = 0) (le : L ≤ A)
    (hA : A + 8 ≤ 2^64) (k : Word) (hk : k.toNat < L) :
    (s.setHalfword (BitVec.ofNat 64 A) v).mem k = s.mem k := by
  have above := aligned_dword_above L A hL le hA
  unfold MachineState.setHalfword MachineState.setMem
  simp only
  rw [if_neg]
  intro e; rw [beq_iff_eq] at e; rw [e] at hk; omega

theorem setMem_key (s : MachineState) (A : Nat) (v : Word) (L : Nat) (le : L ≤ A) (hA : A < 2^64)
    (k : Word) (hk : k.toNat < L) :
    (s.setMem (BitVec.ofNat 64 A) v).mem k = s.mem k := by
  unfold MachineState.setMem
  simp only
  rw [if_neg]
  intro e; rw [beq_iff_eq] at e; rw [e, toNat_w _ hA] at hk; omega

@[simp] theorem getReg_setWord32 (s : MachineState) (a : Word) (v : BitVec 32) (r : Reg) :
    (s.setWord32 a v).getReg r = s.getReg r := by
  cases r <;> rfl

@[simp] theorem getReg_setHalfword (s : MachineState) (a : Word) (v : BitVec 16) (r : Reg) :
    (s.setHalfword a v).getReg r = s.getReg r := by
  cases r <;> rfl

@[simp] theorem getReg_setMem (s : MachineState) (a v : Word) (r : Reg) : (s.setMem a v).getReg r = s.getReg r := by
  cases r <;> rfl

theorem mem_setReg_setPC (s : MachineState) (r : Reg) (v p : Word) : ((s.setReg r v).setPC p).mem = s.mem :=
  mem_setReg' s r v

theorem sext_small (o : Nat) (bounded : o < 2048) :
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

/-! ### Symbolic bookkeeping -/

theorem find_filter_ne (regs : List (Reg × List BD)) (r q : Reg) (h : q ≠ r) :
    (regs.filter (·.1 != r)).find? (·.1 == q) = regs.find? (·.1 == q) := by
  induction regs with
  | nil => rfl
  | cons p rest ih =>
    by_cases hp : p.1 = r
    · have hq : (r == q) = false := beq_false_of_ne (Ne.symm h)
      simp [List.filter_cons, hp, List.find?_cons, hq, ih]
    · simp [List.filter_cons, hp, List.find?_cons, ih]

theorem look_setR (regs : List (Reg × List BD)) (r q : Reg) (d : List BD) :
    look (setR regs r d) q = if q = r then some d else look regs q := by
  unfold look setR
  by_cases h : q = r
  · subst h; simp
  · rw [if_neg h, List.find?_cons]
    have hb : ((r, d).1 == q) = false := beq_false_of_ne (Ne.symm h)
    rw [hb]
    simp only
    rw [find_filter_ne regs r q h]

theorem getD_map_range (f : Nat → BD) (i : Nat) (hi : i < 8) :
    ((List.range 8).map f).getD i .j = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem stOK_get {d : List BD} {o w : Nat} (h : stOK d o w = true) (i : Nat) (hi : i < w) :
    d.getD i .j = .s (o + i) := by
  unfold stOK at h
  rw [List.all_eq_true] at h
  have := h i (List.mem_range.mpr hi)
  simpa using this

/-! ### The invariant -/

/-- The fixed data of one field copy. `s0` is the state before the program. -/
structure Env (s0 : MachineState) (d src base S W L r : Nat) : Prop where
  x7 : s0.getReg .x7 = BitVec.ofNat 64 src
  x21 : s0.getReg .x21 = BitVec.ofNat 64 base
  s8 : src % 8 = 0
  cls : (base + d) % 8 = r
  small : d + S ≤ 2048
  wsmall : W ≤ 2048
  far : src + W ≤ base + d
  fit : base + d + S ≤ MEMORY_BYTES
  l8 : L % 8 = 0
  lle : L ≤ base + d

def bdOK (s0 : MachineState) (src : Nat) (v : Byte) : BD → Prop
  | .z => v = 0
  | .j => True
  | .s x => v = s0.getByte (BitVec.ofNat 64 (src + x))

def RegOK (s0 : MachineState) (src : Nat) (v : Word) (d : List BD) : Prop :=
  ∀ i < 8, bdOK s0 src (extractByte v i) (d.getD i .j)

structure Inv (s0 : MachineState) (src dst L : Nat) (st : Sym) (s : MachineState) : Prop where
  x7 : s.getReg .x7 = s0.getReg .x7
  x21 : s.getReg .x21 = s0.getReg .x21
  bytes : ∀ a : Word, s.getByte a =
    if dst ≤ a.toNat ∧ a.toNat < dst + st.n then s0.getByte (BitVec.ofNat 64 (src + (a.toNat - dst)))
    else s0.getByte a
  keys : ∀ k : Word, k.toNat < L → s.mem k = s0.mem k
  regs : ∀ rg d, look st.regs rg = some d → RegOK s0 src (s.getReg rg) d

theorem regs_setR {s0 : MachineState} {src : Nat} {s s' : MachineState} {regs : List (Reg × List BD)} {rd : Reg}
    {d : List BD} (old : ∀ rg d, look regs rg = some d → RegOK s0 src (s.getReg rg) d)
    (keep : ∀ q, q ≠ rd → s'.getReg q = s.getReg q) (new : RegOK s0 src (s'.getReg rd) d) :
    ∀ rg d', look (setR regs rd d) rg = some d' → RegOK s0 src (s'.getReg rg) d' := by
  intro rg d' h
  rw [look_setR] at h
  by_cases e : rg = rd
  · rw [if_pos e] at h; cases h; subst e; exact new
  · rw [if_neg e] at h; rw [keep rg e]; exact old rg d' h

/-- Extending the copied prefix by a store of `w` bytes at `dst + n`. -/
theorem extend_bytes (s s' s0 : MachineState) (src dst n w : Nat)
    (hs : ∀ a : Word, s.getByte a =
      if dst ≤ a.toNat ∧ a.toNat < dst + n then s0.getByte (BitVec.ofNat 64 (src + (a.toNat - dst))) else s0.getByte a)
    (hs' : ∀ a : Word, s'.getByte a =
      if dst + n ≤ a.toNat ∧ a.toNat < dst + n + w then s0.getByte (BitVec.ofNat 64 (src + (a.toNat - dst)))
      else s.getByte a) :
    ∀ a : Word, s'.getByte a =
      if dst ≤ a.toNat ∧ a.toNat < dst + (n + w) then s0.getByte (BitVec.ofNat 64 (src + (a.toNat - dst)))
      else s0.getByte a := by
  intro a
  rw [hs', hs]
  by_cases g1 : dst + n ≤ a.toNat ∧ a.toNat < dst + n + w
  · rw [if_pos g1, if_pos (by omega)]
  · rw [if_neg g1]
    by_cases g2 : dst ≤ a.toNat ∧ a.toNat < dst + n
    · rw [if_pos g2, if_pos (by omega)]
    · rw [if_neg g2, if_neg (by omega)]

set_option maxHeartbeats 3200000 in
theorem op_step (s0 : MachineState) (d src base S W L r : Nat) (E : Env s0 d src base S W L r)
    (op : FOp) (st st' : Sym) (hst : symStep r S W st op = some st')
    (s : MachineState) (inv : Inv s0 src (base + d) L st s) :
    memoryArgumentsValid s (fInstr d op) = true ∧
      Inv s0 src (base + d) L st' (execInstrBr s (fInstr d op)) ∧
      (execInstrBr s (fInstr d op)).pc = s.pc + 4 ∧
      (∀ q, scratch q = false → (execInstrBr s (fInstr d op)).getReg q = s.getReg q) ∧
      instructionCycles (.base (fInstr d op)) = 1 := by
  have fit := E.fit
  have far := E.far
  have small := E.small
  have ws := E.wsmall
  have cl := E.cls
  have s8 := E.s8
  have lle := E.lle
  have l8 := E.l8
  have mem64 : MEMORY_BYTES + 8 < 2^64 := by decide
  have sx7 : s.getReg .x7 = BitVec.ofNat 64 src := inv.x7.trans E.x7
  have sx21 : s.getReg .x21 = BitVec.ofNat 64 base := inv.x21.trans E.x21
  cases op with
  | ld rd o =>
    simp only [symStep] at hst
    split_ifs at hst with g
    cases hst
    obtain ⟨sr, al, ow⟩ := g
    have addr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 (src + o) := by
      rw [sx7, sext_small o (by omega), w_add]
    have A8 : (src + o) % 8 = 0 := by omega
    have ne := scratch_ne rd sr
    refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, rfl⟩
    · simp only [fInstr, memoryArgumentsValid, memAccess, addr]
      simp [accessValid, rangeValid, toNat_w _ (show src + o < 2^64 by omega)]
      omega
    · simp only [fInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ ne.1]; exact inv.x7
    · simp only [fInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ ne.2.1]; exact inv.x21
    · intro a; simp only [fInstr, execInstrBr, addr]; rw [getByte_of_mem (mem_setReg_setPC _ _ _ _)]; exact inv.bytes a
    · intro k hk; simp only [fInstr, execInstrBr, addr]; rw [mem_setReg_setPC]; exact inv.keys k hk
    · apply regs_setR inv.regs
      · intro q hq; simp only [fInstr, execInstrBr, addr]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hq)]
      · intro i hi
        simp only [fInstr, execInstrBr, addr]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq ne.2.2]
        rw [ldDesc, getD_map_range _ _ hi]
        split_ifs with g2
        · show _ = _
          rw [← load_dword_byte s _ i A8 hi (by omega), inv.bytes, toNat_w _ (by omega), if_neg (by omega)]
          congr 2; omega
        · trivial
    · intro q hq; simp only [fInstr, execInstrBr, addr]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
      intro e; subst e; rw [sr] at hq; exact absurd hq (by decide)
  | srli rd rs a =>
    simp only [symStep] at hst
    split at hst
    · rename_i dd hd
      split_ifs at hst with g
      cases hst
      obtain ⟨sr, ha⟩ := g
      have sh := shamt8 ⟨a, ha⟩
      have ne := scratch_ne rd sr
      refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, rfl⟩
      · simp only [fInstr, execInstrBr]; rw [MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ ne.1]; exact inv.x7
      · simp only [fInstr, execInstrBr]; rw [MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ ne.2.1]; exact inv.x21
      · intro b; simp only [fInstr, execInstrBr]; rw [getByte_of_mem (mem_setReg_setPC _ _ _ _)]; exact inv.bytes b
      · intro k hk; simp only [fInstr, execInstrBr]; rw [mem_setReg_setPC]; exact inv.keys k hk
      · apply regs_setR inv.regs
        · intro q hq; simp only [fInstr, execInstrBr]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hq)]
        · intro i hi
          simp only [fInstr, execInstrBr]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq ne.2.2, sh,
            eb_srl, getD_map_range _ _ hi]
          split_ifs with g2
          · exact inv.regs rs dd hd (i + a) g2
          · rfl
      · intro q hq; simp only [fInstr, execInstrBr]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
        intro e; subst e; rw [sr] at hq; exact absurd hq (by decide)
    · cases hst
  | slli rd rs a =>
    simp only [symStep] at hst
    split at hst
    · rename_i dd hd
      split_ifs at hst with g
      cases hst
      obtain ⟨sr, ha⟩ := g
      have sh := shamt8 ⟨a, ha⟩
      have ne := scratch_ne rd sr
      refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, rfl⟩
      · simp only [fInstr, execInstrBr]; rw [MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ ne.1]; exact inv.x7
      · simp only [fInstr, execInstrBr]; rw [MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ ne.2.1]; exact inv.x21
      · intro b; simp only [fInstr, execInstrBr]; rw [getByte_of_mem (mem_setReg_setPC _ _ _ _)]; exact inv.bytes b
      · intro k hk; simp only [fInstr, execInstrBr]; rw [mem_setReg_setPC]; exact inv.keys k hk
      · apply regs_setR inv.regs
        · intro q hq; simp only [fInstr, execInstrBr]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hq)]
        · intro i hi
          simp only [fInstr, execInstrBr]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq ne.2.2, sh,
            eb_sll _ _ _ hi, getD_map_range _ _ hi]
          split_ifs with g2
          · exact inv.regs rs dd hd (i - a) (by omega)
          · rfl
      · intro q hq; simp only [fInstr, execInstrBr]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
        intro e; subst e; rw [sr] at hq; exact absurd hq (by decide)
    · cases hst
  | or rd r1 r2 =>
    simp only [symStep] at hst
    split at hst
    · rename_i d1 d2 h1 h2
      split_ifs at hst with sr
      cases hst
      have ne := scratch_ne rd sr
      refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, rfl⟩
      · simp only [fInstr, execInstrBr]; rw [MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ ne.1]; exact inv.x7
      · simp only [fInstr, execInstrBr]; rw [MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ ne.2.1]; exact inv.x21
      · intro b; simp only [fInstr, execInstrBr]; rw [getByte_of_mem (mem_setReg_setPC _ _ _ _)]; exact inv.bytes b
      · intro k hk; simp only [fInstr, execInstrBr]; rw [mem_setReg_setPC]; exact inv.keys k hk
      · apply regs_setR inv.regs
        · intro q hq; simp only [fInstr, execInstrBr]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hq)]
        · intro i hi
          simp only [fInstr, execInstrBr]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq ne.2.2, eb_or,
            getD_map_range _ _ hi]
          have o1 := inv.regs r1 d1 h1 i hi
          have o2 := inv.regs r2 d2 h2 i hi
          revert o1 o2
          generalize d1.getD i .j = y1
          generalize d2.getD i .j = y2
          intro o1 o2
          cases y1 <;> cases y2 <;> simp only [orBD, bdOK] at o1 o2 ⊢ <;> simp [o1, o2]
      · intro q hq; simp only [fInstr, execInstrBr]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
        intro e; subst e; rw [sr] at hq; exact absurd hq (by decide)
    · cases hst
  | sd rs o =>
    simp only [symStep] at hst
    split at hst
    · rename_i dd hd
      split_ifs at hst with g
      cases hst
      obtain ⟨on, al, oS, ok⟩ := g
      subst on
      have addr : s.getReg .x21 + signExtend12 (BitVec.ofNat 12 (d + st.n)) = BitVec.ofNat 64 (base + d + st.n) := by
        rw [sx21, sext_small _ (by omega), w_add, Nat.add_assoc]
      have A8 : (base + d + st.n) % 8 = 0 := by omega
      refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, rfl⟩
      · simp only [fInstr, memoryArgumentsValid, memAccess, addr]
        simp [accessValid, rangeValid, toNat_w _ (show base + d + st.n < 2^64 by omega)]
        omega
      · simp only [fInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setMem]; exact inv.x7
      · simp only [fInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setMem]; exact inv.x21
      · have hw : ∀ a : Word, (execInstrBr s (fInstr d (.sd rs st.n))).getByte a =
            if base + d + st.n ≤ a.toNat ∧ a.toNat < base + d + st.n + 8 then
              s0.getByte (BitVec.ofNat 64 (src + (a.toNat - (base + d)))) else s.getByte a := by
          intro a
          simp only [fInstr, execInstrBr, addr]
          rw [getByte_setPC', store_dword_byte s _ _ A8 (by omega)]
          split_ifs with g2
          · have hi : a.toNat - (base + d + st.n) < 8 := by omega
            have := inv.regs rs dd hd _ hi
            rw [stOK_get ok _ hi] at this
            simp only [bdOK] at this
            rw [this]
            congr 2; omega
          · rfl
        exact extend_bytes s _ s0 src (base + d) st.n 8 inv.bytes hw
      · intro k hk; simp only [fInstr, execInstrBr, addr]
        rw [MachineState.setPC, setMem_key s (base + d + st.n) _ L (by omega) (by omega) k hk]; exact inv.keys k hk
      · intro rg d' h'; simp only [fInstr, execInstrBr, addr]
        rw [MachineState.getReg_setPC, getReg_setMem]; exact inv.regs rg d' h'
      · intro q hq; simp only [fInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setMem]
    · cases hst
  | sw rs o =>
    simp only [symStep] at hst
    split at hst
    · rename_i dd hd
      split_ifs at hst with g
      cases hst
      obtain ⟨on, al, oS, ok⟩ := g
      subst on
      have addr : s.getReg .x21 + signExtend12 (BitVec.ofNat 12 (d + st.n)) = BitVec.ofNat 64 (base + d + st.n) := by
        rw [sx21, sext_small _ (by omega), w_add, Nat.add_assoc]
      have A4 : (base + d + st.n) % 4 = 0 := by omega
      refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, rfl⟩
      · simp only [fInstr, memoryArgumentsValid, memAccess, addr]
        simp [accessValid, rangeValid, toNat_w _ (show base + d + st.n < 2^64 by omega)]
        omega
      · simp only [fInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setWord32]; exact inv.x7
      · simp only [fInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setWord32]; exact inv.x21
      · have hw : ∀ a : Word, (execInstrBr s (fInstr d (.sw rs st.n))).getByte a =
            if base + d + st.n ≤ a.toNat ∧ a.toNat < base + d + st.n + 4 then
              s0.getByte (BitVec.ofNat 64 (src + (a.toNat - (base + d)))) else s.getByte a := by
          intro a
          simp only [fInstr, execInstrBr, addr]
          rw [getByte_setPC', store_word_byte s _ _ A4 (by omega)]
          split_ifs with g2
          · have hi : a.toNat - (base + d + st.n) < 4 := by omega
            rw [eb_trunc32 _ _ hi]
            have := inv.regs rs dd hd (a.toNat - (base + d + st.n)) (by omega)
            rw [stOK_get ok _ hi] at this
            simp only [bdOK] at this
            rw [this]
            congr 2; omega
          · rfl
        exact extend_bytes s _ s0 src (base + d) st.n 4 inv.bytes hw
      · intro k hk; simp only [fInstr, execInstrBr, addr]
        rw [MachineState.setPC, setWord32_key s (base + d + st.n) _ L l8 (by omega) (by omega) k hk]; exact inv.keys k hk
      · intro rg d' h'; simp only [fInstr, execInstrBr, addr]
        rw [MachineState.getReg_setPC, getReg_setWord32]; exact inv.regs rg d' h'
      · intro q hq; simp only [fInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setWord32]
    · cases hst
  | sh rs o =>
    simp only [symStep] at hst
    split at hst
    · rename_i dd hd
      split_ifs at hst with g
      cases hst
      obtain ⟨on, al, oS, ok⟩ := g
      subst on
      have addr : s.getReg .x21 + signExtend12 (BitVec.ofNat 12 (d + st.n)) = BitVec.ofNat 64 (base + d + st.n) := by
        rw [sx21, sext_small _ (by omega), w_add, Nat.add_assoc]
      have A2 : (base + d + st.n) % 2 = 0 := by omega
      refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, rfl⟩
      · simp only [fInstr, memoryArgumentsValid, memAccess, addr]
        simp [accessValid, rangeValid, toNat_w _ (show base + d + st.n < 2^64 by omega)]
        omega
      · simp only [fInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setHalfword]; exact inv.x7
      · simp only [fInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setHalfword]; exact inv.x21
      · have hw : ∀ a : Word, (execInstrBr s (fInstr d (.sh rs st.n))).getByte a =
            if base + d + st.n ≤ a.toNat ∧ a.toNat < base + d + st.n + 2 then
              s0.getByte (BitVec.ofNat 64 (src + (a.toNat - (base + d)))) else s.getByte a := by
          intro a
          simp only [fInstr, execInstrBr, addr]
          rw [getByte_setPC', store_half_byte s _ _ A2 (by omega)]
          split_ifs with g2
          · have hi : a.toNat - (base + d + st.n) < 2 := by omega
            rw [eb_trunc16 _ _ hi]
            have := inv.regs rs dd hd (a.toNat - (base + d + st.n)) (by omega)
            rw [stOK_get ok _ hi] at this
            simp only [bdOK] at this
            rw [this]
            congr 2; omega
          · rfl
        exact extend_bytes s _ s0 src (base + d) st.n 2 inv.bytes hw
      · intro k hk; simp only [fInstr, execInstrBr, addr]
        rw [MachineState.setPC, setHalfword_key s (base + d + st.n) _ L l8 (by omega) (by omega) k hk]; exact inv.keys k hk
      · intro rg d' h'; simp only [fInstr, execInstrBr, addr]
        rw [MachineState.getReg_setPC, getReg_setHalfword]; exact inv.regs rg d' h'
      · intro q hq; simp only [fInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setHalfword]
    · cases hst

/-! ### Running a checked program -/

theorem fetch_at (state : MachineState) (index : Nat) (instruction : Instr)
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

theorem ordinary_of_valid (s : MachineState) (d : Nat) (op : FOp)
    (valid : memoryArgumentsValid s (fInstr d op) = true) :
    ordinaryStep s (.base (fInstr d op)) = some (execInstrBr s (fInstr d op)) := by
  cases op <;> simp only [ordinaryStep, fInstr] at valid ⊢ <;> simp [valid]

theorem fops_run (s0 : MachineState) (d src base S W L r : Nat) (E : Env s0 d src base S W L r) :
    ∀ (ops : List FOp) (start : Nat) (st st' : Sym) (s : MachineState),
    symRun r S W ops st = some st' → Inv s0 src (base + d) L st s →
    s.pc = BitVec.ofNat 64 (4096+4*start) → start + ops.length < 16384 →
    PackedOpening.CodeAt start (ops.map (fInstr d)) →
    PackedOpening.RunsOpeningBlock s (fRun d ops s) ops.length ∧
      Inv s0 src (base + d) L st' (fRun d ops s) ∧
      (fRun d ops s).pc = BitVec.ofNat 64 (4096+4*(start+ops.length)) ∧
      (∀ q, scratch q = false → (fRun d ops s).getReg q = s.getReg q)
  | [], start, st, st', s, h, inv, pc, _, _ => by
    simp only [symRun, Option.some.injEq] at h
    subst h
    refine ⟨?_, inv, by simpa [fRun] using pc, fun _ _ => rfl⟩
    intro fuel coins
    simp [fRun, Execution.charge]
  | op :: ops, start, st, st', s, h, inv, pc, inside, code => by
    simp only [symRun] at h
    cases hs : symStep r S W st op with
    | none => rw [hs] at h; cases h
    | some mid =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      obtain ⟨valid, inv1, pc1, reg1, cyc⟩ := op_step s0 d src base S W L r E op st mid hs s inv
      simp only [List.length_cons] at inside
      have headCode : (openingImage.code[start]?).bind Opening.decodeBase = some (fInstr d op) := by
        have := code ⟨0, by simp⟩
        simpa using this
      have tailCode : PackedOpening.CodeAt (start+1) (ops.map (fInstr d)) := by
        intro i
        have := code ⟨i.val+1, by have := i.isLt; simp at this ⊢; omega⟩
        simpa [Nat.add_assoc, Nat.add_comm 1] using this
      have npc : (execInstrBr s (fInstr d op)).pc = BitVec.ofNat 64 (4096+4*(start+1)) := by
        rw [pc1, pc]; bv_omega
      obtain ⟨run, inv2, pc2, reg2⟩ := fops_run s0 d src base S W L r E ops (start+1) mid st' _ h inv1 npc
        (by omega) tailCode
      have f := fetch_at s start (fInstr d op) (by omega) pc headCode
      have stepRun : PackedOpening.RunsOpeningBlock s (execInstrBr s (fInstr d op)) 1 := by
        intro fuel coins
        rw [Nat.add_comm, execute_ordinary_step _ _ _ _ _ _ f (ordinary_of_valid s d op valid), cyc]
      refine ⟨?_, inv2, ?_, ?_⟩
      · rw [List.length_cons, Nat.add_comm]
        exact stepRun.next run
      · rw [fRun, pc2]; congr 2; simp only [List.length_cons]; omega
      · intro q hq
        rw [fRun, reg2 q hq, reg1 q hq]

theorem inv_start (s0 : MachineState) (src dst L : Nat) : Inv s0 src dst L ⟨0, []⟩ s0 := by
  refine ⟨rfl, rfl, ?_, fun _ _ => rfl, ?_⟩
  · intro a
    rw [if_neg (by simp)]
  · intro rg d h
    simp [look] at h

/-- The whole effect of a checked field program. -/
theorem field_copy (s0 : MachineState) (d src base S W L r : Nat) (E : Env s0 d src base S W L r)
    (ops : List FOp) (checked : Checked r S W ops = true) (start : Nat)
    (pc : s0.pc = BitVec.ofNat 64 (4096+4*start)) (inside : start + ops.length < 16384)
    (code : PackedOpening.CodeAt start (ops.map (fInstr d))) :
    PackedOpening.RunsOpeningBlock s0 (fRun d ops s0) ops.length ∧
      (fRun d ops s0).pc = BitVec.ofNat 64 (4096+4*(start+ops.length)) ∧
      (∀ q, scratch q = false → (fRun d ops s0).getReg q = s0.getReg q) ∧
      ByteCopy s0 (fRun d ops s0) src (base + d) S ∧
      (∀ k : Word, k.toNat < L → (fRun d ops s0).mem k = s0.mem k) := by
  unfold Checked at checked
  split at checked
  · rename_i st' hrun
    have nS : st'.n = S := by simpa using checked
    obtain ⟨run, inv, pc', reg⟩ := fops_run s0 d src base S W L r E ops start ⟨0, []⟩ st' s0 hrun
      (inv_start s0 src (base + d) L) pc inside code
    have fit := E.fit
    have mem64 : MEMORY_BYTES + 8 < 2^64 := by decide
    refine ⟨run, pc', reg, ⟨?_, ?_⟩, inv.keys⟩
    · intro i hi
      rw [inv.bytes, nS, toNat_w _ (by omega), if_pos (by omega)]
      congr 2; omega
    · intro a outside
      rw [inv.bytes, nS, if_neg]
      intro g
      apply outside (a.toNat - (base + d)) (by omega)
      apply BitVec.eq_of_toNat_eq
      rw [toNat_w _ (by omega)]
      omega
  · cases checked

end TwoPermutationPrototype.PackedOpening.FieldOps
