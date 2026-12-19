import CommitGolfCandidate.QuadOpeningImage
import CommitGolfCandidate.Execution
import CommitGolfCandidate.TwoPermutationOpeningCopy
import CommitGolfCandidate.PentaGroupedPacket
import CommitGolfCandidate.TwoPermutationSyscall
import CommitGolfCandidate.TwoPermutationPinnedWindows
import CommitGolfCandidate.CounterSaltWindows
import CommitGolfCandidate.TwoPermutationBindingLeaf

/-! Penta linked-chain (`L = 34`, K1 paired in-place) opener: salt-materialising prefix loop
(words 30,364 .. 30,393). Computes `chainHead = i - i % 374`, queries
`B_0 = P(4352 + 256 * chainHead || key || 0)` into `[1536..1736)`, chains `P` in-place
`step = (i % 374) / 11` times (`0..33`), extracts the K1 salt for `rank = (i % 374) % 11`
(`rank = 0 -> off 0`, `rank = 1 -> off 184`, `rank >= 2 -> off 16*(rank - 1)`), writes it to
`nonceBase + 16*i` (`6106914848 + 16*i`), and jumps to word 11 after the last position. -/
namespace TwoPermutationPrototype.PentaOpening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64
open TwoPermutationPrototype.PentaGrouped (rank msgWord rank_eq_mod)
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

abbrev openingImage : Image := QuadOpening.openingImage

def address (i : Nat) : Word := BitVec.ofNat 64 (4096 + 4 * i)
abbrev Row := Nat × Instr

def walkRows (s : MachineState) (rows : List Row) := rows.foldl (fun t p => execInstrBr t p.2) s
def price (rows : List Row) := (rows.map fun p => instructionCycles (.base p.2)).sum

def legal : List Row → MachineState → Prop
  | [], _ => True
  | (i, op) :: tail, s =>
      s.pc = address i ∧ ordinaryStep s (.base op) = some (execInstrBr s op) ∧ legal tail (execInstrBr s op)

def presentRows (rows : List Row) :=
  ∀ p ∈ rows, ∀ st : MachineState, st.pc = address p.1 → fetch openingImage st = some (.base p.2)

theorem walk_rows_run (s : MachineState) (rows : List Row) (valid : legal rows s) (code : presentRows rows)
    (fuel : Nat) (coins : Bool) :
    execute openingImage (rows.length + fuel) s coins =
      (do let z ← execute openingImage fuel (walkRows s rows) coins; return z.charge (price rows) 0) := by
  induction rows generalizing s with
  | nil => simp [walkRows, price, Execution.charge]
  | cons p tail ih =>
    rcases p with ⟨i, op⟩
    obtain ⟨pc, ord, more⟩ := valid
    have fetch := code (i, op) (by simp) s pc
    rw [show ((i, op) :: tail).length + fuel = (tail.length + fuel) + 1 by simp; omega,
      execute_ordinary_step _ _ _ _ _ _ fetch ord, ih _ more (fun p hp => code p (List.mem_cons_of_mem _ hp))]
    simp [walkRows, price, Execution.charge, bind_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem prefix_at (j : Nat) (hj : j < 387) :
    QuadOpening.program[30336 + j]? = QuadOpening.linkedPrefixCode[j]? := by
  have eq : ∃ head : List Instr, QuadOpening.program = head ++ QuadOpening.linkedPrefixCode := by
    unfold QuadOpening.program
    generalize QuadOpening.pairsList = p
    generalize QuadOpening.hybCode = f
    generalize QuadOpening.recCode = r
    generalize QuadOpening.setupCode = s
    generalize QuadOpening.prefixCode = pr
    generalize QuadOpening.exitCode = ex
    exact ⟨_, rfl⟩
  obtain ⟨head, h⟩ := eq
  have hlen : head.length = 30336 := by
    have hp := QuadOpening.program_length
    rw [h, List.length_append] at hp
    have hl : QuadOpening.linkedPrefixCode.length = 387 := by decide
    omega
  rw [h, List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]

theorem prefix_fetch_prog (state : MachineState) (index : Nat) (instruction : Instr)
    (code : QuadOpening.program[index]? = some instruction)
    (pc : state.pc = address index) :
    fetch openingImage state = some (.base instruction) :=
  QuadOpening.fetch_program state index instruction code pc

attribute [local irreducible] execute QuadOpening.openingImage QuadOpening.program

theorem linked_row_fetch (j : Nat) (hj : j < 387) (op : Instr)
    (eq : QuadOpening.linkedPrefixCode[j]? = some op) :
    ∀ st : MachineState, st.pc = address (30336 + j) → fetch openingImage st = some (.base op) :=
  fun st pc => prefix_fetch_prog st (30336 + j) op ((prefix_at j hj).trans eq) pc

def preRows : List Row :=
  [(30364, .LD .x6 .x14 0), (30365, .REMU .x7 .x6 .x27),
   (30366, .SUB .x28 .x6 .x7), (30367, .SLLI .x28 .x28 8),
   (30368, .ADD .x28 .x28 .x24), (30369, .SD .x10 .x28 0)]

def midRows : List Row :=
  [(30371, .DIVU .x30 .x7 .x29), (30372, .ADDI .x10 .x12 0), (30373, .SLLI .x30 .x30 2),
   (30374, .LUI .x28 31), (30375, .SUB .x28 .x28 .x30), (30376, .JALR .x0 .x28 0)]

def selectRows (r0 r1 : Bool) : List Row :=
  [(30379, .SLLI .x7 .x28 4), (30380, .BNE .x28 .x0 8)] ++
  (if r0 then [(30381, .ADDI .x7 .x0 16)] else []) ++
  [(30382, .ADDI .x30 .x28 (-1)), (30383, .BNE .x30 .x0 8)] ++
  (if r1 then [(30384, .ADDI .x7 .x0 200)] else []) ++
  [(30385, .SLLI .x30 .x6 4), (30386, .ADD .x30 .x30 .x22)]

def copyRows : List Row :=
  [(30387, .LD .x31 .x7 1520), (30388, .SD .x30 .x31 0),
   (30389, .LD .x31 .x7 1528), (30390, .SD .x30 .x31 8)]

def nextRows (last : Bool) : List Row :=
  [(30391, .ADDI .x14 .x14 8), (30392, .BNE .x14 .x17 8080)] ++
  (if last then [(30393, .JAL .x0 1975624)] else [])

def postRows (r0 r1 last : Bool) : List Row := selectRows r0 r1 ++ copyRows ++ nextRows last

theorem post_parts (r0 r1 last : Bool) : postRows r0 r1 last = selectRows r0 r1 ++ copyRows ++ nextRows last := rfl

private theorem present_of_linked (rows : List Row)
    (ok : ∀ p ∈ rows, 30336 ≤ p.1 ∧ p.1 < 30723 ∧ QuadOpening.linkedPrefixCode[p.1 - 30336]? = some p.2) :
    presentRows rows := by
  intro p hp st pc
  obtain ⟨lo, hi, dec⟩ := ok p hp
  have h := linked_row_fetch (p.1 - 30336) (by omega) p.2 dec st (by rw [pc, show 30336 + (p.1 - 30336) = p.1 by omega])
  exact h

theorem pre_row_fetch : presentRows preRows :=
  present_of_linked preRows (by decide)

theorem mid_row_fetch : presentRows midRows :=
  present_of_linked midRows (by decide)

theorem post_row_fetch (r0 r1 last : Bool) : presentRows (postRows r0 r1 last) := by
  have all : ∀ a b c : Bool, ∀ p ∈ postRows a b c,
      30336 ≤ p.1 ∧ p.1 < 30723 ∧ QuadOpening.linkedPrefixCode[p.1 - 30336]? = some p.2 := by decide
  exact present_of_linked (postRows r0 r1 last) (all r0 r1 last)

def indexAt (j : Nat) := BitVec.ofNat 64 (6375350304 + 8 * j)
def destAt (i : Index) := BitVec.ofNat 64 (6106914848 + 16 * i.val)
def chainHead (i : Index) : Nat := i.val - i.val % 374
def chainStep (i : Index) : Nat := (i.val % 374) / 11
def offAt (i : Index) := if rank i.val = 0 then 0 else if rank i.val = 1 then 184 else 16 * (rank i.val - 1)
def readAt (i : Index) := BitVec.ofNat 64 (1536 + offAt i)
/-- The biased salt offset in x7. The loads supply `1520` / `1528` in their immediates. -/
def selAt (i : Index) := BitVec.ofNat 64 (offAt i + 16)
def ctrAt (i : Index) := wordAddress (msgWord (chainHead i + 1))

structure Registers (s : MachineState) (ord left : Nat) : Prop where
  input : s.getReg .x10 = 1024
  output : s.getReg .x12 = 1536
  selector : s.getReg .x5 = 0
  width : s.getReg .x11 = 200
  primitive : s.getReg .x13 = 1
  index : s.getReg .x14 = indexAt ord
  leftReg : s.getReg .x17 = indexAt (ord + left)
  salt : s.getReg .x22 = 6106914848
  base : s.getReg .x24 = 4352
  periodReg : s.getReg .x27 = 374
  divReg : s.getReg .x29 = 11

theorem decoded_mod374 (i : Index) :
    rv64_remu (BitVec.ofNat 64 i.val) 374 = BitVec.ofNat 64 (i.val % 374) := by
  have h : i.val < 16777216 := i.isLt
  unfold rv64_remu
  change BitVec.ofNat 64 _ % 374#64 = _
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_umod, BitVec.toNat_ofNat]; omega

theorem decoded_step (i : Index) :
    rv64_divu (BitVec.ofNat 64 (i.val % 374)) 11 = BitVec.ofNat 64 (chainStep i) := by
  unfold rv64_divu chainStep
  change BitVec.ofNat 64 _ / 11#64 = _
  apply BitVec.eq_of_toNat_eq
  have h1 : i.val % 374 < 374 := Nat.mod_lt _ (by decide)
  simp [BitVec.toNat_udiv, BitVec.toNat_ofNat]; omega

theorem decoded_rank_mod374 (i : Index) :
    rv64_remu (BitVec.ofNat 64 (i.val % 374)) 11 = BitVec.ofNat 64 (rank i.val) := by
  have congruence : rank i.val = (i.val % 374) % 11 := by rw [rank_eq_mod]; omega
  rw [congruence]
  unfold rv64_remu
  change BitVec.ofNat 64 _ % 11#64 = _
  apply BitVec.eq_of_toNat_eq
  have h1 : i.val % 374 < 374 := Nat.mod_lt _ (by decide)
  simp [BitVec.toNat_umod, BitVec.toNat_ofNat]; omega

theorem counter_address (i : Index) :
    ((BitVec.ofNat 64 i.val - BitVec.ofNat 64 (i.val % 374)) <<< (8 : Nat)) + 4352 = ctrAt i := by
  have hi : i.val < 16777216 := i.isLt
  have sub : i.val % 374 ≤ i.val := Nat.mod_le i.val 374
  rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) sub, BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 _ * BitVec.ofNat 64 256 + BitVec.ofNat 64 4352 = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  unfold ctrAt chainHead wordAddress msgWord; congr 1; omega

theorem salt_address (i : Index) : ((BitVec.ofNat 64 i.val) <<< (4 : Nat)) + 6106914848 = destAt i := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 i.val * BitVec.ofNat 64 16 + BitVec.ofNat 64 6106914848 = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]; unfold destAt; congr 1 <;> omega

theorem output_address (i : Index) (n0 : rank i.val ≠ 0) (n1 : rank i.val ≠ 1) :
    ((BitVec.ofNat 64 (rank i.val)) <<< (4 : Nat)) = selAt i := by
  have two : 2 ≤ rank i.val := by omega
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 _ * BitVec.ofNat 64 16 = _
  rw [← BitVec.ofNat_mul]; unfold selAt offAt; rw [if_neg n0, if_neg n1]; congr 1; omega

def beforeCall (s : MachineState) := walkRows s preRows

structure Input (s : MachineState) (i : Index) (ord left : Nat) extends Registers s ord left where
  pc : s.pc = address 30364
  loaded : s.getMem (indexAt ord) = BitVec.ofNat 64 i.val
  access : accessValid (indexAt ord) 8 = true

attribute [local simp] Opening.getReg_setReg Opening.getReg_setMem MachineState.getReg_setPC
attribute [local irreducible] wordAddress

@[local simp] theorem pc_of_set (s : MachineState) (p : Word) : (s.setPC p).pc = p := by cases s; rfl
@[local simp] theorem mem_of_set (s : MachineState) (p : Word) : (s.setPC p).mem = s.mem := by cases s; rfl
@[local simp] theorem regs_of_set (s : MachineState) (p : Word) : (s.setPC p).regs = s.regs := by cases s; rfl
@[local simp] theorem mem_of_reg (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  cases s; unfold MachineState.setReg; split <;> rfl
@[local simp] theorem mem_of_store (s : MachineState) (a v : Word) : (s.setMem a v).mem = fun w => if w == a then v else s.mem w := by cases s; rfl
@[local simp] theorem open_zero (s : MachineState) : s.getReg .x0 = 0 := rfl

private theorem room_input (i : Index) (s : MachineState) (ord left : Nat) (r : Input s i ord left) :
    legal preRows s := by
  simp [preRows, legal, ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
    r.pc, address, r.index, r.access, r.input, signExtend12] <;> decide

theorem pre_run (i : Index) (s : MachineState) (ord left fuel : Nat) (r : Input s i ord left) :
    execute openingImage (6 + fuel) s true =
      (do let z ← execute openingImage fuel (beforeCall s) true; return z.charge 9 0) :=
  walk_rows_run s preRows (room_input i s ord left r) pre_row_fetch fuel true

theorem before_keep (s : MachineState) (r : Reg) (a : r ≠ .x6) (b : r ≠ .x7) (c : r ≠ .x28) :
    (beforeCall s).getReg r = s.getReg r := by
  simp [beforeCall, walkRows, preRows, execInstrBr, Ne.symm a, Ne.symm b, Ne.symm c]

theorem before_regs (s : MachineState) (i : Index) (ord left : Nat) (r : Input s i ord left) :
    let t := beforeCall s
    Registers t ord left ∧ t.getReg .x6 = BitVec.ofNat 64 i.val ∧
      t.getReg .x7 = BitVec.ofNat 64 (i.val % 374) ∧ t.pc = address 30370 ∧
      t.mem = (s.setMem 1024 (ctrAt i)).mem := by
  dsimp only
  refine ⟨⟨(before_keep s _ (by decide) (by decide) (by decide)).trans r.input,
    (before_keep s _ (by decide) (by decide) (by decide)).trans r.output,
    (before_keep s _ (by decide) (by decide) (by decide)).trans r.selector,
    (before_keep s _ (by decide) (by decide) (by decide)).trans r.width,
    (before_keep s _ (by decide) (by decide) (by decide)).trans r.primitive,
    (before_keep s _ (by decide) (by decide) (by decide)).trans r.index,
    (before_keep s _ (by decide) (by decide) (by decide)).trans r.leftReg,
    (before_keep s _ (by decide) (by decide) (by decide)).trans r.salt,
    (before_keep s _ (by decide) (by decide) (by decide)).trans r.base,
    (before_keep s _ (by decide) (by decide) (by decide)).trans r.periodReg,
    (before_keep s _ (by decide) (by decide) (by decide)).trans r.divReg⟩, ?_, ?_, ?_, ?_⟩
  all_goals simp [beforeCall, walkRows, preRows, execInstrBr, r.pc, r.index, r.input, r.periodReg, r.divReg,
    r.base, r.loaded, decoded_mod374, counter_address, address,
    show signExtend12 0 = 0#64 by decide, MachineState.getMem_setPC, MachineState.getMem_setReg]
  all_goals simp only [show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero, r.loaded, r.base, r.periodReg]
  all_goals simp only [show rv64_remu (BitVec.ofNat 64 i.val) 374#64 = BitVec.ofNat 64 (i.val % 374) from decoded_mod374 i,
    show ((BitVec.ofNat 64 i.val - BitVec.ofNat 64 (i.val % 374)) <<< (8 : Nat)) + 4352#64 = ctrAt i from counter_address i]

/-! ### Frame helpers for the computed jump and the in-place permutation run -/

private def SameAux (a b : MachineState) : Prop :=
  a.code = b.code ∧ a.committed = b.committed ∧ a.publicValues = b.publicValues ∧
  a.privateInput = b.privateInput ∧ a.inputBufBase = b.inputBufBase

private theorem sameAux_refl (s : MachineState) : SameAux s s := ⟨rfl, rfl, rfl, rfl, rfl⟩
private theorem sameAux_trans {a b c : MachineState} (h1 : SameAux a b) (h2 : SameAux b c) : SameAux a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩
private theorem sameAux_setReg (s : MachineState) (r : Reg) (v : Word) : SameAux (s.setReg r v) s := by
  cases r <;> exact sameAux_refl s
private theorem sameAux_setPC (s : MachineState) (p : Word) : SameAux (s.setPC p) s := sameAux_refl s
private theorem sameAux_setByte (s : MachineState) (a : Word) (v : BitVec 8) : SameAux (s.setByte a v) s := sameAux_refl s

private theorem sameAux_writeBits {bits : Nat} (s : MachineState) (a : Word) (y : BitVec bits) :
    SameAux (writeBits s a y) s := by
  unfold writeBits
  have aux (l : List Nat) (t : MachineState) :
      SameAux (l.foldl (fun st i => st.setByte (a + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (y.toNat / 2 ^ (8 * i)))) t) t := by
    induction l generalizing t with
    | nil => exact sameAux_refl t
    | cons _ _ ih => exact sameAux_trans (ih _) (sameAux_setByte ..)
  exact sameAux_trans (sameAux_setPC ..) (aux _ s)

private theorem machineState_ext {a b : MachineState}
    (hregs : ∀ r, a.regs r = b.regs r) (hmem : a.mem = b.mem) (hpc : a.pc = b.pc) (haux : SameAux a b) : a = b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := haux
  cases a; cases b; simp only at *
  subst hmem hpc h1 h2 h3 h4 h5
  congr; exact funext hregs

private theorem writeBits_regs_eq {bits : Nat} (s : MachineState) (a : Word) (y : BitVec bits) :
    (writeBits s a y).regs = s.regs := by
  unfold writeBits
  have aux (l : List Nat) (t : MachineState) :
      (l.foldl (fun st i => st.setByte (a + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (y.toNat / 2 ^ (8 * i)))) t).regs = t.regs := by
    induction l generalizing t with
    | nil => rfl
    | cons _ _ ih => rw [List.foldl_cons, ih]; rfl
  exact aux _ s

private theorem align_192 (i : Fin 200) :
    alignToDword (wordAddress 192 + BitVec.ofNat 64 i.val) = wordAddress (192 + i.val / 8) := by
  unfold wordAddress; revert i; decide +kernel

private theorem reply_pack_local (v : BitVec 1600) : packBuffer (replyWords v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  let j : Fin 25 := ⟨k / 64, by omega⟩
  have h := congrArg (fun w : BitVec 64 => w.getLsbD (k % 64)) (TwoPermutationPrototype.Sampling.packed_word (replyWords v) j)
  have b : k % 64 < 64 := by omega
  unfold replyWords at h
  dsimp only [j] at h
  change ((packBuffer (replyWords v)).extractLsb' (64 * (k / 64)) 64).getLsbD (k % 64) =
    (v.extractLsb' (64 * (k / 64)) 64).getLsbD (k % 64) at h
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb'] at h
  simpa [b, Nat.div_add_mod] using h

theorem writeBits_overwrite_192 (s t : MachineState) (y₁ y₂ : BitVec 1600)
    (hmem : t.mem = (writeBits s (wordAddress 192) y₁).mem) :
    (writeBits t (wordAddress 192) y₂).mem = (writeBits s (wordAddress 192) y₂).mem := by
  funext w
  by_cases h : ∃ k < 25, w = wordAddress (192 + k)
  · obtain ⟨k, hk, rfl⟩ := h
    have ht := permutation_write_memory t 192 (192 + k) y₂ (by decide) (by omega)
    have hs := permutation_write_memory s 192 (192 + k) y₂ (by decide) (by omega)
    change memoryView (writeBits t (wordAddress 192) y₂) (192 + k) =
      memoryView (writeBits s (wordAddress 192) y₂) (192 + k)
    rw [ht, hs, writeWindow, dite_eq_left (by omega), writeWindow, dite_eq_left (by omega)]
  · have out : ∀ i < (1600 + 7) / 8, w ≠ alignToDword (wordAddress 192 + BitVec.ofNat 64 i) := by
      intro i hi heq
      apply h; refine ⟨i / 8, by omega, ?_⟩
      exact heq.trans (align_192 ⟨i, hi⟩)
    change (writeBits t (wordAddress 192) y₂).getMem w = (writeBits s (wordAddress 192) y₂).getMem w
    rw [writeBits_memory_outside t _ w y₂ out, writeBits_memory_outside s _ w y₂ out]
    change t.mem w = s.mem w
    rw [hmem]
    exact writeBits_memory_outside s _ w y₁ out

private theorem pack_window_192 (s base : MachineState) (y : BitVec 1600)
    (hmem : s.mem = (writeBits base (wordAddress 192) y).mem) :
    packBuffer (window (memoryView s) 192) = y := by
  have eqW : window (memoryView s) 192 = replyWords y := by
    funext j
    have hj := j.isLt
    change s.mem (wordAddress (192 + j.val)) = replyWords y j
    rw [hmem]
    have h := permutation_write_memory base 192 (192 + j.val) y (by decide) (by omega)
    change memoryView (writeBits base (wordAddress 192) y) (192 + j.val) = _
    rw [h, writeWindow, dite_eq_left (by omega)]
    congr 1; apply Fin.ext; simp
  rw [eqW]
  exact reply_pack_local y

def iterPerm : Nat → BitVec 1600 → OracleComp World (BitVec 1600)
  | 0, y => pure y
  | n + 1, y => do
      let y' ← World.query (.inr (.inr (.inl y)))
      iterPerm n y'

attribute [local irreducible] writeBits

private theorem exec_bne_eq (u : MachineState) (a b : Reg) (imm : BitVec 13) :
    execInstrBr u (.BNE a b imm) =
      if (u.getReg a != u.getReg b) then u.setPC (u.pc + signExtend13 imm) else u.setPC (u.pc + 4) := rfl

private theorem exec_beq_eq (u : MachineState) (a b : Reg) (imm : BitVec 13) :
    execInstrBr u (.BEQ a b imm) =
      if (u.getReg a == u.getReg b) then u.setPC (u.pc + signExtend13 imm) else u.setPC (u.pc + 4) := rfl

private theorem exec_bne_regs (u : MachineState) (a b : Reg) (imm : BitVec 13) :
    (execInstrBr u (.BNE a b imm)).regs = u.regs := by rw [exec_bne_eq]; split <;> exact regs_of_set ..

private theorem exec_bne_mem (u : MachineState) (a b : Reg) (imm : BitVec 13) :
    (execInstrBr u (.BNE a b imm)).mem = u.mem := by rw [exec_bne_eq]; split <;> exact mem_of_set ..

private theorem exec_bne_getReg (u : MachineState) (a b : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr u (.BNE a b imm)).getReg r = u.getReg r := by rw [exec_bne_eq]; split <;> exact MachineState.getReg_setPC ..

private theorem exec_bne_sameAux (u : MachineState) (a b : Reg) (imm : BitVec 13) :
    SameAux (execInstrBr u (.BNE a b imm)) u := by rw [exec_bne_eq]; split <;> exact sameAux_setPC ..

private theorem exec_beq_regs (u : MachineState) (a b : Reg) (imm : BitVec 13) :
    (execInstrBr u (.BEQ a b imm)).regs = u.regs := by rw [exec_beq_eq]; split <;> exact regs_of_set ..

private theorem exec_beq_mem (u : MachineState) (a b : Reg) (imm : BitVec 13) :
    (execInstrBr u (.BEQ a b imm)).mem = u.mem := by rw [exec_beq_eq]; split <;> exact mem_of_set ..

private theorem exec_beq_getReg (u : MachineState) (a b : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr u (.BEQ a b imm)).getReg r = u.getReg r := by rw [exec_beq_eq]; split <;> exact MachineState.getReg_setPC ..

private theorem exec_beq_sameAux (u : MachineState) (a b : Reg) (imm : BitVec 13) :
    SameAux (execInstrBr u (.BEQ a b imm)) u := by rw [exec_beq_eq]; split <;> exact sameAux_setPC ..

private theorem exec_addi_pc (u : MachineState) (rd r1 : Reg) (imm : BitVec 12) :
    (execInstrBr u (.ADDI rd r1 imm)).pc = u.pc + 4 := by simp only [execInstrBr, pc_of_set]

private theorem exec_addi_mem (u : MachineState) (rd r1 : Reg) (imm : BitVec 12) :
    (execInstrBr u (.ADDI rd r1 imm)).mem = u.mem := by simp only [execInstrBr, mem_of_set, mem_of_reg]

private theorem exec_addi_sameAux (u : MachineState) (rd r1 : Reg) (imm : BitVec 12) :
    SameAux (execInstrBr u (.ADDI rd r1 imm)) u :=
  sameAux_trans (sameAux_setPC ..) (sameAux_setReg ..)

private theorem exec_divu_mem (u : MachineState) (rd r1 r2 : Reg) :
    (execInstrBr u (.DIVU rd r1 r2)).mem = u.mem := by simp only [execInstrBr, mem_of_set, mem_of_reg]

private theorem exec_remu_mem (u : MachineState) (rd r1 r2 : Reg) :
    (execInstrBr u (.REMU rd r1 r2)).mem = u.mem := by simp only [execInstrBr, mem_of_set, mem_of_reg]

private theorem setReg_regs_eq (s : MachineState) (rd : Reg) (v : Word) (h : rd ≠ .x0) :
    (s.setReg rd v).regs rd = v := by
  cases rd <;> first | exact absurd rfl h | simp [MachineState.setReg]

private theorem setReg_regs_ne (s : MachineState) (rd r : Reg) (v : Word) (h : r ≠ rd) :
    (s.setReg rd v).regs r = s.regs r := by
  cases rd <;> simp [MachineState.setReg, h]

private theorem sx12_m1 : signExtend12 (-1 : BitVec 12) = -(1#64) := by
  apply BitVec.eq_of_toInt_eq; rw [signExtend12, BitVec.toInt_signExtend]; decide

private theorem sx12_4095 : signExtend12 4095#12 = -(1#64) := sx12_m1

private theorem sx13_8184 : signExtend13 8184 = -(8#64) := by
  apply BitVec.eq_of_toInt_eq; rw [signExtend13, BitVec.toInt_signExtend]; decide

private theorem sx13_8080 : signExtend13 8080 = -(112#64) := by
  apply BitVec.eq_of_toInt_eq; rw [signExtend13, BitVec.toInt_signExtend]; decide

private theorem sx21_1975624 : signExtend21 1975624 = -(121528#64) := by
  apply BitVec.eq_of_toInt_eq; rw [signExtend21, BitVec.toInt_signExtend]; decide

private theorem sameAux_symm {a b : MachineState} (h : SameAux a b) : SameAux b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

/-! ### Computed jump into the run of 33 in-place permutation calls (words 30,687 .. 30,719)

Words 30,371 .. 30,376 compute `n = (i % 374) / 11`, set `x10 = 1536` and jump with `jalr` to word
`30,720 - n` (`x28 = (31 <<< 12) - 4 n`). The run of `ECALL`s ending at word 30,719 then performs
exactly `n` in-place permutation calls on `[1536 .. 1736)`. Words 30,720 .. 30,722 restore
`x10 = 1024`, compute the rank into `x28` and jump back to the K1 selector at word 30,379. -/

private theorem run_ecall : ∀ j : Nat, j < 33 → QuadOpening.linkedPrefixCode[351 + j]? = some .ECALL := by
  decide

private def runEnd (s base : MachineState) (y : BitVec 1600) : MachineState :=
  { s with mem := (writeBits base (wordAddress 192) y).mem, pc := address 30720 }

private theorem runEnd_regs (s base : MachineState) (y : BitVec 1600) : (runEnd s base y).regs = s.regs := by
  cases s; rfl

private theorem runEnd_mem (s base : MachineState) (y : BitVec 1600) :
    (runEnd s base y).mem = (writeBits base (wordAddress 192) y).mem := by
  cases s; rfl

private theorem runEnd_pc (s base : MachineState) (y : BitVec 1600) : (runEnd s base y).pc = address 30720 := by
  cases s; rfl

private theorem runEnd_sameAux (s base : MachineState) (y : BitVec 1600) : SameAux (runEnd s base y) s := by
  cases s; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem runEnd_getReg (s base : MachineState) (y : BitVec 1600) (r : Reg) :
    (runEnd s base y).getReg r = s.getReg r := by
  cases s; rfl

private theorem address_succ (m : Nat) (h : m < 33) : address (30720 - (m + 1)) + 4 = address (30720 - m) := by
  unfold address
  rw [show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  congr 1; omega

private theorem charge_zero (z : Execution) : z.charge 0 0 = z := by
  cases z; simp [Execution.charge]

private theorem ecall_run (base : MachineState) :
    ∀ n : Nat, n ≤ 33 → ∀ (s : MachineState) (y : BitVec 1600) (fuel : Nat),
      s.pc = address (30720 - n) → s.getReg .x10 = 1536 → s.getReg .x12 = 1536 →
      s.getReg .x5 = 0 → s.getReg .x11 = 200 → s.getReg .x13 = 1 →
      s.mem = (writeBits base (wordAddress 192) y).mem →
      execute openingImage (n + fuel) s true = (do
        let y' ← iterPerm n y
        let z ← execute openingImage fuel (runEnd s base y') true
        return z.charge (8 * n) n) := by
  intro n
  induction n with
  | zero =>
    intro _ s y fuel hpc _ _ _ _ _ hmem
    have e : runEnd s base y = s := by
      apply machineState_ext
      · intro r; rw [runEnd_regs]
      · rw [runEnd_mem]; exact hmem.symm
      · rw [runEnd_pc]; exact hpc.symm
      · exact runEnd_sameAux s base y
    dsimp only [iterPerm]
    simp only [pure_bind, e, Nat.mul_zero, charge_zero, Nat.zero_add, bind_pure]
  | succ m ih =>
    intro hm s y fuel hpc h10 h12 h5 h11 h13 hmem
    have fCall : fetch openingImage s = some (.base .ECALL) :=
      linked_row_fetch (351 + (32 - m)) (by omega) .ECALL (run_ecall (32 - m) (by omega)) s
        (by rw [hpc, show 30720 - (m + 1) = 30336 + (351 + (32 - m)) by omega])
    have call := execute_permutation_call openingImage (m + fuel) s true 192 192
      (by decide) (by decide) (h10.trans (by unfold wordAddress; rfl))
      (h12.trans (by unfold wordAddress; rfl)) h5 h11 h13 fCall
    rw [show m + 1 + fuel = (m + fuel) + 1 by omega, call, pack_window_192 s base y hmem, iterPerm]
    simp only [bind_assoc]
    apply bind_congr; intro (y₁ : BitVec 1600)
    let w := writeBits s (wordAddress 192) y₁
    have hw : w = writeBits s (wordAddress 192) y₁ := rfl
    clear_value w
    have wpc : w.pc = address (30720 - m) := by
      rw [hw, show (writeBits s (wordAddress 192) y₁).pc = s.pc + 4 from written_pc .., hpc]
      exact address_succ m (by omega)
    have wmem : w.mem = (writeBits base (wordAddress 192) y₁).mem := by
      rw [hw]; exact writeBits_overwrite_192 base s y y₁ hmem
    have wget (r : Reg) : w.getReg r = s.getReg r := by rw [hw]; exact writeBits_register s _ y₁ r
    have hw' : writeBits (bits := PERMUTATION_WIDTH) s (wordAddress 192) y₁ = w := hw.symm
    rw [hw', ih (by omega) w y₁ fuel wpc ((wget _).trans h10) ((wget _).trans h12) ((wget _).trans h5)
      ((wget _).trans h11) ((wget _).trans h13) wmem]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro y'
    have endEq : runEnd w base y' = runEnd s base y' := by
      apply machineState_ext
      · intro r; rw [runEnd_regs, runEnd_regs, hw]; exact congrFun (writeBits_regs_eq s _ y₁) r
      · rw [runEnd_mem, runEnd_mem]
      · rw [runEnd_pc, runEnd_pc]
      · exact sameAux_trans (runEnd_sameAux w base y')
          (sameAux_trans (by rw [hw]; exact sameAux_writeBits ..) (sameAux_symm (runEnd_sameAux s base y')))
    rw [endEq]
    apply bind_congr; intro z; apply congrArg pure; cases z
    simp [Execution.charge]; omega

def settled (s : MachineState) (i : Index) (y : BitVec 1600) : MachineState :=
  (((writeBits (beforeCall s) (wordAddress 192) y).setReg .x30 (BitVec.ofNat 64 (4 * chainStep i))).setReg .x28
    (BitVec.ofNat 64 (rank i.val))).setPC (address 30379)

private theorem settled_pc (s : MachineState) (i : Index) (y : BitVec 1600) :
    (settled s i y).pc = address 30379 := by
  dsimp only [settled]; exact pc_of_set ..

private theorem settled_mem (s : MachineState) (i : Index) (y : BitVec 1600) :
    (settled s i y).mem = (writeBits (beforeCall s) (wordAddress 192) y).mem := by
  dsimp only [settled]; rw [mem_of_set, mem_of_reg, mem_of_reg]

private theorem settled_regs (s : MachineState) (i : Index) (y : BitVec 1600) (k : Reg) :
    (settled s i y).regs k =
      if k = .x28 then BitVec.ofNat 64 (rank i.val)
      else if k = .x30 then BitVec.ofNat 64 (4 * chainStep i)
      else (beforeCall s).regs k := by
  dsimp only [settled]
  rw [regs_of_set]
  by_cases h28 : k = .x28
  · subst h28; simp only [ite_true]; exact setReg_regs_eq _ _ _ (by decide)
  · simp only [h28, ite_false]; rw [setReg_regs_ne _ _ _ _ h28]
    by_cases h30 : k = .x30
    · subst h30; simp only [ite_true]; exact setReg_regs_eq _ _ _ (by decide)
    · simp only [h30, ite_false]; rw [setReg_regs_ne _ _ _ _ h30, writeBits_regs_eq]

private theorem settled_getReg (s : MachineState) (i : Index) (y : BitVec 1600) (k : Reg) :
    (settled s i y).getReg k =
      if k = .x28 then BitVec.ofNat 64 (rank i.val)
      else if k = .x30 then BitVec.ofNat 64 (4 * chainStep i)
      else (beforeCall s).getReg k := by
  cases k <;> simp [MachineState.getReg, settled_regs]

private theorem settled_sameAux (s : MachineState) (i : Index) (y : BitVec 1600) :
    SameAux (settled s i y) (beforeCall s) := by
  unfold settled
  refine sameAux_trans (sameAux_setPC _ _) ?_
  refine sameAux_trans (sameAux_setReg _ _ _) ?_
  refine sameAux_trans (sameAux_setReg _ _ _) ?_
  exact sameAux_writeBits _ _ _

def chainSteps (n : Nat) : Nat := 6 + n
def chainCycles (n : Nat) : Nat := 6 + 8 * n

private theorem sx21_2095780 : signExtend21 2095780 = -(1372#64) := by
  apply BitVec.eq_of_toInt_eq; rw [signExtend21, BitVec.toInt_signExtend]; decide

private theorem jump_target : ∀ n : Nat, n < 34 →
    ((126976#64 - BitVec.ofNat 64 (4 * n)) + signExtend12 0) &&& ~~~1#64 = address (30720 - n) := by
  decide +kernel

private theorem shift_four (n : Nat) (h : n < 34) : BitVec.ofNat 64 n <<< (2 : Nat) = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem mid_and_chain_run (s : MachineState) (i : Index) (ord left fuel : Nat)
    (r : Input s i ord left) (y₀ : BitVec 1600) :
    let w := writeBits (beforeCall s) (wordAddress 192) y₀
    execute openingImage (3 + chainSteps (chainStep i) + fuel) w true = (do
      let y ← iterPerm (chainStep i) y₀
      let z ← execute openingImage fuel (settled s i y) true
      return z.charge (9 + chainCycles (chainStep i)) (chainStep i)) := by
  dsimp only
  obtain ⟨pr, idx, mod374, pc, _⟩ := before_regs s i ord left r
  have hStepLt : chainStep i < 34 := by unfold chainStep; omega
  let b := beforeCall s
  have hb : b = beforeCall s := rfl
  let w := writeBits b (wordAddress 192) y₀
  have hw : w = writeBits b (wordAddress 192) y₀ := rfl
  clear_value b w
  have wpc : w.pc = address 30371 := by
    rw [hw, show (writeBits b (wordAddress 192) y₀).pc = b.pc + 4 from written_pc .., hb, pc]; rfl
  have wget (k : Reg) : w.getReg k = b.getReg k := by rw [hw]; exact writeBits_register ..
  have wregs : w.regs = b.regs := by rw [hw]; exact writeBits_regs_eq ..
  have waux : SameAux w b := by rw [hw]; exact sameAux_writeBits ..
  -- the six jump rows
  let t1 := execInstrBr w (.DIVU .x30 .x7 .x29)
  have ht1 : t1 = execInstrBr w (.DIVU .x30 .x7 .x29) := rfl
  let t2 := execInstrBr t1 (.ADDI .x10 .x12 0)
  have ht2 : t2 = execInstrBr t1 (.ADDI .x10 .x12 0) := rfl
  let t3 := execInstrBr t2 (.SLLI .x30 .x30 2)
  have ht3 : t3 = execInstrBr t2 (.SLLI .x30 .x30 2) := rfl
  let t4 := execInstrBr t3 (.LUI .x28 31)
  have ht4 : t4 = execInstrBr t3 (.LUI .x28 31) := rfl
  let t5 := execInstrBr t4 (.SUB .x28 .x28 .x30)
  have ht5 : t5 = execInstrBr t4 (.SUB .x28 .x28 .x30) := rfl
  let t6 := execInstrBr t5 (.JALR .x0 .x28 0)
  have ht6 : t6 = execInstrBr t5 (.JALR .x0 .x28 0) := rfl
  clear_value t1 t2 t3 t4 t5 t6
  have t1pc : t1.pc = address 30372 := by rw [ht1]; simp only [execInstrBr, pc_of_set, wpc]; rfl
  have t2pc : t2.pc = address 30373 := by rw [ht2]; simp only [execInstrBr, pc_of_set, t1pc]; rfl
  have t3pc : t3.pc = address 30374 := by rw [ht3]; simp only [execInstrBr, pc_of_set, t2pc]; rfl
  have t4pc : t4.pc = address 30375 := by rw [ht4]; simp only [execInstrBr, pc_of_set, t3pc]; rfl
  have t5pc : t5.pc = address 30376 := by rw [ht5]; simp only [execInstrBr, pc_of_set, t4pc]; rfl
  have t1_30 : t1.getReg .x30 = BitVec.ofNat 64 (chainStep i) := by
    rw [ht1]; simp [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg, wget, hb, mod374, pr.divReg]
    exact decoded_step i
  have t1_keep (k : Reg) (hk : k ≠ .x30) : t1.regs k = w.regs k := by
    rw [ht1]; simp only [execInstrBr, regs_of_set, setReg_regs_ne _ _ _ _ hk]
  have t2_10 : t2.getReg .x10 = 1536 := by
    rw [ht2]; simp [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg]
    rw [show t1.getReg .x12 = w.getReg .x12 from t1_keep .x12 (by decide), wget, hb, pr.output]
    decide
  have t2_keep (k : Reg) (hk : k ≠ .x10) : t2.regs k = t1.regs k := by
    rw [ht2]; simp only [execInstrBr, regs_of_set, setReg_regs_ne _ _ _ _ hk]
  have t3_30 : t3.getReg .x30 = BitVec.ofNat 64 (4 * chainStep i) := by
    rw [ht3]; simp only [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg]
    rw [show t2.getReg .x30 = t1.getReg .x30 from t2_keep .x30 (by decide), t1_30]
    simp only [show Reg.x30 ≠ Reg.x0 by decide, ne_eq, not_false_eq_true, true_and, ite_true]
    exact shift_four _ hStepLt
  have t3_keep (k : Reg) (hk : k ≠ .x30) : t3.regs k = t2.regs k := by
    rw [ht3]; simp only [execInstrBr, regs_of_set, setReg_regs_ne _ _ _ _ hk]
  have t4_28 : t4.getReg .x28 = 126976#64 := by
    rw [ht4]; simp only [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg]
    rw [if_pos ⟨trivial, by decide⟩]; decide
  have t4_keep (k : Reg) (hk : k ≠ .x28) : t4.regs k = t3.regs k := by
    rw [ht4]; simp only [execInstrBr, regs_of_set, setReg_regs_ne _ _ _ _ hk]
  have t5_28 : t5.getReg .x28 = 126976#64 - BitVec.ofNat 64 (4 * chainStep i) := by
    rw [ht5]; simp only [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg]
    rw [t4_28, show t4.getReg .x30 = t3.getReg .x30 from t4_keep .x30 (by decide), t3_30]
    simp
  have t5_keep (k : Reg) (hk : k ≠ .x28) : t5.regs k = t4.regs k := by
    rw [ht5]; simp only [execInstrBr, regs_of_set, setReg_regs_ne _ _ _ _ hk]
  have t6pc : t6.pc = address (30720 - chainStep i) := by
    rw [ht6]; simp only [execInstrBr, pc_of_set]
    rw [t5_28]; exact jump_target _ hStepLt
  have t6_regs (k : Reg) : t6.regs k = t5.regs k := by
    rw [ht6]; simp only [execInstrBr, regs_of_set]
    cases k <;> rfl
  have t6mem : t6.mem = w.mem := by
    rw [ht6, ht5, ht4, ht3, ht2, ht1]; simp only [execInstrBr, mem_of_set, mem_of_reg]
  have t6aux : SameAux t6 w := by
    rw [ht6, ht5, ht4, ht3, ht2, ht1]
    simp only [execInstrBr]
    repeat first | exact sameAux_refl _ | refine sameAux_trans (sameAux_setPC _ _) ?_ |
      refine sameAux_trans (sameAux_setReg _ _ _) ?_
  -- registers of t6 relative to b
  have t6get (k : Reg) (h10 : k ≠ .x10) (h28 : k ≠ .x28) (h30 : k ≠ .x30) : t6.regs k = b.regs k := by
    rw [t6_regs, t5_keep k h28, t4_keep k h28, t3_keep k h30, t2_keep k h10, t1_keep k h30, wregs]
  have t6_10 : t6.getReg .x10 = 1536 := by
    rw [show t6.getReg .x10 = t2.getReg .x10 by
      simp only [MachineState.getReg, t6_regs, t5_keep .x10 (by decide), t4_keep .x10 (by decide),
        t3_keep .x10 (by decide)]]
    exact t2_10
  have t6_x (k : Reg) (h10 : k ≠ .x10) (h28 : k ≠ .x28) (h30 : k ≠ .x30) : t6.getReg k = b.getReg k := by
    cases k <;> simp only [MachineState.getReg] <;> first | rfl | exact t6get _ h10 h28 h30
  have t6_30 : t6.regs .x30 = BitVec.ofNat 64 (4 * chainStep i) := by
    rw [t6_regs, t5_keep .x30 (by decide), t4_keep .x30 (by decide)]; exact t3_30
  have jumpCost : (List.map (fun p : Row => instructionCycles (.base p.2))
      [((0 : Nat), Instr.DIVU .x30 .x7 .x29), (0, .ADDI .x10 .x12 0), (0, .SLLI .x30 .x30 2), (0, .LUI .x28 31),
       (0, .SUB .x28 .x28 .x30), (0, .JALR .x0 .x28 0)]).sum = 9 := by decide
  have f1 : fetch openingImage w = some (.base (.DIVU .x30 .x7 .x29)) :=
    linked_row_fetch 35 (by decide) _ rfl w wpc
  have f2 : fetch openingImage t1 = some (.base (.ADDI .x10 .x12 0)) :=
    linked_row_fetch 36 (by decide) _ rfl t1 t1pc
  have f3 : fetch openingImage t2 = some (.base (.SLLI .x30 .x30 2)) :=
    linked_row_fetch 37 (by decide) _ rfl t2 t2pc
  have f4 : fetch openingImage t3 = some (.base (.LUI .x28 31)) :=
    linked_row_fetch 38 (by decide) _ rfl t3 t3pc
  have f5 : fetch openingImage t4 = some (.base (.SUB .x28 .x28 .x30)) :=
    linked_row_fetch 39 (by decide) _ rfl t4 t4pc
  have f6 : fetch openingImage t5 = some (.base (.JALR .x0 .x28 0)) :=
    linked_row_fetch 40 (by decide) _ rfl t5 t5pc
  rw [show 3 + chainSteps (chainStep i) + fuel =
      ((((((chainStep i + (3 + fuel)) + 1) + 1) + 1) + 1) + 1) + 1 by unfold chainSteps; omega,
    ← hb, ← hw,
    execute_ordinary_step _ _ _ _ _ _ f1 rfl, ← ht1,
    execute_ordinary_step _ _ _ _ _ _ f2 rfl, ← ht2,
    execute_ordinary_step _ _ _ _ _ _ f3 rfl, ← ht3,
    execute_ordinary_step _ _ _ _ _ _ f4 rfl, ← ht4,
    execute_ordinary_step _ _ _ _ _ _ f5 rfl, ← ht5,
    execute_ordinary_step _ _ _ _ _ _ f6 rfl, ← ht6]
  simp only [instructionCycles, bind_assoc, pure_bind]
  rw [ecall_run b (chainStep i) (by omega) t6 y₀ (3 + fuel) t6pc t6_10
    ((t6_x .x12 (by decide) (by decide) (by decide)).trans (by rw [hb]; exact pr.output))
    ((t6_x .x5 (by decide) (by decide) (by decide)).trans (by rw [hb]; exact pr.selector))
    ((t6_x .x11 (by decide) (by decide) (by decide)).trans (by rw [hb]; exact pr.width))
    ((t6_x .x13 (by decide) (by decide) (by decide)).trans (by rw [hb]; exact pr.primitive))
    (t6mem.trans (by rw [hw]))]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y
  -- the three return rows
  let e := runEnd t6 b y
  have he : e = runEnd t6 b y := rfl
  let u1 := execInstrBr e (.ADDI .x10 .x0 1024)
  have hu1 : u1 = execInstrBr e (.ADDI .x10 .x0 1024) := rfl
  let u2 := execInstrBr u1 (.REMU .x28 .x7 .x29)
  have hu2 : u2 = execInstrBr u1 (.REMU .x28 .x7 .x29) := rfl
  let u3 := execInstrBr u2 (.JAL .x0 2095780)
  have hu3 : u3 = execInstrBr u2 (.JAL .x0 2095780) := rfl
  clear_value e u1 u2 u3
  have epc : e.pc = address 30720 := by rw [he, runEnd_pc]
  have u1pc : u1.pc = address 30721 := by rw [hu1]; simp only [execInstrBr, pc_of_set, epc]; rfl
  have u2pc : u2.pc = address 30722 := by rw [hu2]; simp only [execInstrBr, pc_of_set, u1pc]; rfl
  have g1 : fetch openingImage e = some (.base (.ADDI .x10 .x0 1024)) :=
    linked_row_fetch 384 (by decide) _ rfl e epc
  have g2 : fetch openingImage u1 = some (.base (.REMU .x28 .x7 .x29)) :=
    linked_row_fetch 385 (by decide) _ rfl u1 u1pc
  have g3 : fetch openingImage u2 = some (.base (.JAL .x0 2095780)) :=
    linked_row_fetch 386 (by decide) _ rfl u2 u2pc
  rw [show 3 + fuel = ((fuel + 1) + 1) + 1 by omega, ← he,
    execute_ordinary_step _ _ _ _ _ _ g1 rfl, ← hu1,
    execute_ordinary_step _ _ _ _ _ _ g2 rfl, ← hu2,
    execute_ordinary_step _ _ _ _ _ _ g3 rfl, ← hu3]
  simp only [instructionCycles, bind_assoc, pure_bind]
  have eget (k : Reg) : e.getReg k = t6.getReg k := by rw [he]; exact runEnd_getReg ..
  have u1get (k : Reg) (hk : k ≠ .x10) : u1.getReg k = e.getReg k := by
    rw [hu1]; simp only [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg, Ne.symm hk, false_and, ite_false]
  have u3eq : u3 = settled s i y := by
    apply machineState_ext
    · intro k; rw [settled_regs]
      by_cases k28 : k = .x28
      · subst k28; simp only [ite_true]
        rw [hu3]; simp only [execInstrBr, regs_of_set]
        rw [show (u2.setReg .x0 (u2.pc + 4)).regs .x28 = u2.regs .x28 by
          simp [MachineState.setReg]]
        rw [hu2]; simp only [execInstrBr, regs_of_set, setReg_regs_eq _ .x28 _ (by decide)]
        rw [u1get .x7 (by decide), u1get .x29 (by decide), eget, eget,
          t6_x .x7 (by decide) (by decide) (by decide), t6_x .x29 (by decide) (by decide) (by decide),
          hb, mod374, pr.divReg]
        exact decoded_rank_mod374 i
      · simp only [k28, ite_false]
        have u3k : u3.regs k = u1.regs k := by
          rw [hu3, hu2]; simp only [execInstrBr, regs_of_set]
          rw [show ((u1.setReg .x28 (rv64_remu (u1.getReg .x7) (u1.getReg .x29))).setPC (u1.pc + 4)).setReg .x0 _ =
            ((u1.setReg .x28 (rv64_remu (u1.getReg .x7) (u1.getReg .x29))).setPC (u1.pc + 4)) by
              simp [MachineState.setReg]]
          rw [regs_of_set, setReg_regs_ne _ _ _ _ k28]
        rw [u3k]
        by_cases k10 : k = .x10
        · subst k10
          have x10b : (beforeCall s).regs .x10 = 1024 := pr.input
          simp only [show Reg.x10 ≠ Reg.x30 by decide, ite_false, x10b]
          rw [hu1]; simp only [execInstrBr, regs_of_set, setReg_regs_eq _ .x10 _ (by decide),
            show e.getReg .x0 = 0#64 from rfl, show signExtend12 1024 = 1024#64 by decide, BitVec.zero_add]; rfl
        · have u1k : u1.regs k = e.regs k := by
            rw [hu1]; simp only [execInstrBr, regs_of_set, setReg_regs_ne _ _ _ _ k10]
          rw [u1k, he, runEnd_regs]
          by_cases k30 : k = .x30
          · subst k30; simp only [ite_true]; exact t6_30
          · simp only [k30, ite_false, ← hb]; exact t6get k k10 k28 k30
    · rw [settled_mem, hu3, hu2, hu1]
      simp only [execInstrBr, mem_of_set, mem_of_reg]
      rw [he, runEnd_mem, hb]
    · rw [settled_pc, hu3]; simp only [execInstrBr, pc_of_set, u2pc]
      rw [sx21_2095780]; decide
    · have hAux : SameAux u3 b := by
        rw [hu3, hu2, hu1]; simp only [execInstrBr]
        refine sameAux_trans (sameAux_setPC _ _) ?_
        refine sameAux_trans (sameAux_setReg _ _ _) ?_
        refine sameAux_trans (sameAux_setPC _ _) ?_
        refine sameAux_trans (sameAux_setReg _ _ _) ?_
        refine sameAux_trans (sameAux_setPC _ _) ?_
        refine sameAux_trans (sameAux_setReg _ _ _) ?_
        rw [he]; exact sameAux_trans (runEnd_sameAux _ _ _) (sameAux_trans t6aux waux)
      rw [hb] at hAux; exact sameAux_trans hAux (sameAux_symm (settled_sameAux s i y))
  rw [u3eq]
  apply bind_congr; intro z; apply congrArg pure; cases z
  simp [Execution.charge, chainCycles]; omega

/-! ### K1 salt selection, copy, and loop advance (words 30,379 .. 30,393) -/

theorem legal_append (s : MachineState) (a b : List Row) (head : legal a s) (tail : legal b (walkRows s a)) :
    legal (a ++ b) s := by
  induction a generalizing s with
  | nil => exact tail
  | cons p a ih =>
    rcases p with ⟨i, op⟩
    exact ⟨head.1, head.2.1, ih _ head.2.2 tail⟩

def IsRank0 (i : Index) := decide (rank i.val = 0)
def IsRank1 (i : Index) := decide (rank i.val = 1)

attribute [local simp] MachineState.getMem_setPC MachineState.getMem_setReg

theorem rank_zero (i : Index) : BitVec.ofNat 64 (rank i.val) = 0#64 ↔ rank i.val = 0 := by
  constructor
  · intro h; have e := congrArg BitVec.toNat h
    have small : rank i.val < 2^64 := by unfold rank; omega
    change rank i.val % 2^64 = 0 at e; omega
  · intro h; rw [h]

theorem rank_sub_one_zero (i : Index) :
    BitVec.ofNat 64 (rank i.val) + signExtend12 (-1 : BitVec 12) = 0#64 ↔ rank i.val = 1 := by
  have small : rank i.val < 11 := by unfold rank; omega
  rw [sx12_m1, BitVec.add_neg_eq_sub]
  constructor
  · intro h
    have eq : BitVec.ofNat 64 (rank i.val) = 1#64 := by
      have := congrArg (· + 1#64) h
      simpa [BitVec.sub_add_cancel] using this
    have e := congrArg BitVec.toNat eq
    change rank i.val % 2^64 = 1 at e; omega
  · intro h; rw [h]; decide

private theorem sx4095_eq : signExtend12 (4095#12) = -(1#64) := sx12_4095

private theorem sxm1_eq : signExtend12 (-1 : BitVec 12) = -(1#64) := sx12_m1

theorem choose_legal (s : MachineState) (i : Index) (pc : s.pc = address 30379)
    (sub : s.getReg .x28 = BitVec.ofNat 64 (rank i.val)) :
    legal (selectRows (IsRank0 i) (IsRank1 i)) s := by
  have sx8 : signExtend13 8#13 = 8#64 := by decide
  by_cases r0 : rank i.val = 0
  · have r1 : rank i.val ≠ 1 := by omega
    simp [selectRows, IsRank0, IsRank1, r0, r1, legal, ordinaryStep, memoryArgumentsValid, memAccess,
      execInstrBr, pc, sub, address, beq_iff_eq, bne_iff_ne, sx8, sx4095_eq, sxm1_eq]
  · by_cases r1 : rank i.val = 1
    · have ne0 : BitVec.ofNat 64 (rank i.val) ≠ 0#64 := mt (rank_zero i).mp r0
      simp [selectRows, IsRank0, IsRank1, r0, r1, ne0, legal, ordinaryStep, memoryArgumentsValid, memAccess,
        execInstrBr, pc, sub, address, beq_iff_eq, bne_iff_ne, sx8, sx4095_eq, sxm1_eq]
    · have ne0 : BitVec.ofNat 64 (rank i.val) ≠ 0#64 := mt (rank_zero i).mp r0
      have ne1 : BitVec.ofNat 64 (rank i.val) + 18446744073709551615#64 ≠ 0#64 := by
        change BitVec.ofNat 64 (rank i.val) + -(1#64) ≠ 0#64
        rw [← sxm1_eq]; exact mt (rank_sub_one_zero i).mp r1
      simp [selectRows, IsRank0, IsRank1, r0, r1, ne0, ne1, legal, ordinaryStep, memoryArgumentsValid, memAccess,
        execInstrBr, pc, sub, address, beq_iff_eq, bne_iff_ne, sx8, sx4095_eq, sxm1_eq]

def choose (s : MachineState) (i : Index) := walkRows s (selectRows (IsRank0 i) (IsRank1 i))

private theorem rows_preserve (rows : List Row) (s : MachineState) (r : Reg)
    (each : ∀ p ∈ rows, ∀ st : MachineState, (execInstrBr st p.2).getReg r = st.getReg r) :
    (walkRows s rows).getReg r = s.getReg r := by
  induction rows generalizing s with
  | nil => unfold walkRows; rfl
  | cons p rest ih =>
    unfold walkRows
    exact (ih (execInstrBr s p.2) (fun t h => each t (List.mem_cons_of_mem _ h))).trans (each p (by simp) s)

private theorem rows_mem (rows : List Row) (s : MachineState)
    (each : ∀ p ∈ rows, ∀ st : MachineState, (execInstrBr st p.2).mem = st.mem) :
    (walkRows s rows).mem = s.mem := by
  induction rows generalizing s with
  | nil => unfold walkRows; rfl
  | cons p rest ih =>
    unfold walkRows
    exact (ih (execInstrBr s p.2) (fun t h => each t (List.mem_cons_of_mem _ h))).trans (each p (by simp) s)

private theorem bne_reg (u : MachineState) (r a b : Reg) (imm : BitVec 13) :
    (execInstrBr u (.BNE a b imm)).getReg r = u.getReg r := by
  rw [exec_bne_eq]; split <;> exact MachineState.getReg_setPC ..

private theorem bne_mem (u : MachineState) (a b : Reg) (imm : BitVec 13) :
    (execInstrBr u (.BNE a b imm)).mem = u.mem := by
  rw [exec_bne_eq]; split <;> exact mem_of_set ..

theorem choose_keeps (s : MachineState) (i : Index) (r : Reg) (a : r ≠ .x7) (b : r ≠ .x30) :
    (choose s i).getReg r = s.getReg r := by
  unfold choose; apply rows_preserve; intro p h u
  unfold selectRows at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (((((h | h) | h) | (h | h)) | h) | (h | h))
  · subst p; simp [execInstrBr, Ne.symm a, Ne.symm b]
  · subst p; exact bne_reg u r ..
  · split_ifs at h with hr0
    · simp only [List.mem_singleton] at h; subst p; simp [execInstrBr, Ne.symm a, Ne.symm b]
    · cases h
  · subst p; simp [execInstrBr, Ne.symm a, Ne.symm b]
  · subst p; exact bne_reg u r ..
  · split_ifs at h with hr1
    · simp only [List.mem_singleton] at h; subst p; simp [execInstrBr, Ne.symm a, Ne.symm b]
    · cases h
  · subst p; simp [execInstrBr, Ne.symm a, Ne.symm b]
  · subst p; simp [execInstrBr, Ne.symm a, Ne.symm b]

theorem chosen_memory (s : MachineState) (i : Index) : (choose s i).mem = s.mem := by
  unfold choose; apply rows_mem; intro p h u
  unfold selectRows at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (((((h | h) | h) | (h | h)) | h) | (h | h))
  · subst p; simp only [execInstrBr, mem_of_set, mem_of_reg]
  · subst p; exact bne_mem u ..
  · split_ifs at h with hr0
    · simp only [List.mem_singleton] at h; subst p; simp only [execInstrBr, mem_of_set, mem_of_reg]
    · cases h
  · subst p; simp only [execInstrBr, mem_of_set, mem_of_reg]
  · subst p; exact bne_mem u ..
  · split_ifs at h with hr1
    · simp only [List.mem_singleton] at h; subst p; simp only [execInstrBr, mem_of_set, mem_of_reg]
    · cases h
  · subst p; simp only [execInstrBr, mem_of_set, mem_of_reg]
  · subst p; simp only [execInstrBr, mem_of_set, mem_of_reg]

private theorem exec_slli_pc (u : MachineState) (rd r1 : Reg) (sh : BitVec 6) :
    (execInstrBr u (.SLLI rd r1 sh)).pc = u.pc + 4 := by simp only [execInstrBr, pc_of_set]

private theorem exec_add_pc (u : MachineState) (rd r1 r2 : Reg) :
    (execInstrBr u (.ADD rd r1 r2)).pc = u.pc + 4 := by simp only [execInstrBr, pc_of_set]

private theorem exec_slli_getReg (u : MachineState) (rd r1 r : Reg) (sh : BitVec 6) :
    (execInstrBr u (.SLLI rd r1 sh)).getReg r =
      if rd = r ∧ rd ≠ .x0 then u.getReg r1 <<< sh.toNat else u.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg]

private theorem exec_addi_getReg (u : MachineState) (rd r1 r : Reg) (imm : BitVec 12) :
    (execInstrBr u (.ADDI rd r1 imm)).getReg r =
      if rd = r ∧ rd ≠ .x0 then u.getReg r1 + signExtend12 imm else u.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg]

private theorem exec_add_getReg (u : MachineState) (rd r1 r2 r : Reg) :
    (execInstrBr u (.ADD rd r1 r2)).getReg r =
      if rd = r ∧ rd ≠ .x0 then u.getReg r1 + u.getReg r2 else u.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg]

private theorem walkRows_cons (s : MachineState) (p : Row) (rest : List Row) :
    walkRows s (p :: rest) = walkRows (execInstrBr s p.2) rest := rfl

private theorem chosen_tail (u : MachineState) (i : Index) (pc : u.pc = address 30385)
    (h6 : u.getReg .x6 = BitVec.ofNat 64 i.val) (h7 : u.getReg .x7 = selAt i) (h22 : u.getReg .x22 = 6106914848) :
    let v := execInstrBr (execInstrBr u (.SLLI .x30 .x6 4)) (.ADD .x30 .x30 .x22)
    v.pc = address 30387 ∧ v.getReg .x7 = selAt i ∧ v.getReg .x30 = destAt i := by
  dsimp only
  let u1 := execInstrBr u (.SLLI .x30 .x6 4)
  have hu1 : u1 = execInstrBr u (.SLLI .x30 .x6 4) := rfl
  let u2 := execInstrBr u1 (.ADD .x30 .x30 .x22)
  have hu2 : u2 = execInstrBr u1 (.ADD .x30 .x30 .x22) := rfl
  clear_value u1 u2
  have pc1 : u1.pc = address 30386 := by rw [hu1, exec_slli_pc, pc]; rfl
  have pc2 : u2.pc = address 30387 := by rw [hu2, exec_add_pc, pc1]; rfl
  have u1_7 : u1.getReg .x7 = selAt i := by
    rw [hu1, exec_slli_getReg]; simp only [show Reg.x30 ≠ Reg.x7 by decide, false_and, ite_false, h7]
  have u1_22 : u1.getReg .x22 = 6106914848 := by
    rw [hu1, exec_slli_getReg]; simp only [show Reg.x30 ≠ Reg.x22 by decide, false_and, ite_false, h22]
  have u1_30 : u1.getReg .x30 = BitVec.ofNat 64 i.val <<< (4 : Nat) := by
    rw [hu1, exec_slli_getReg]; simp [h6]
  have u2_7 : u2.getReg .x7 = selAt i := by
    rw [hu2, exec_add_getReg]; simp only [show Reg.x30 ≠ Reg.x7 by decide, false_and, ite_false, u1_7]
  have u2_30 : u2.getReg .x30 = destAt i := by
    rw [hu2, exec_add_getReg]; simp only [show Reg.x30 = Reg.x30 ∧ Reg.x30 ≠ Reg.x0 by decide, ite_true, u1_30, u1_22]
    exact salt_address i
  rw [← hu1, ← hu2]; exact ⟨pc2, u2_7, u2_30⟩

theorem chosen (s : MachineState) (i : Index) (pc : s.pc = address 30379)
    (idx : s.getReg .x6 = BitVec.ofNat 64 i.val) (sub : s.getReg .x28 = BitVec.ofNat 64 (rank i.val))
    (salts : s.getReg .x22 = 6106914848) :
    (choose s i).pc = address 30387 ∧ (choose s i).getReg .x7 = selAt i ∧ (choose s i).getReg .x30 = destAt i := by
  have sx8 : signExtend13 8 = 8#64 := by decide
  let s1 := execInstrBr s (.SLLI .x7 .x28 4)
  have hs1 : s1 = execInstrBr s (.SLLI .x7 .x28 4) := rfl
  let s2 := execInstrBr s1 (.BNE .x28 .x0 8)
  have hs2 : s2 = execInstrBr s1 (.BNE .x28 .x0 8) := rfl
  clear_value s1 s2
  have s1pc : s1.pc = address 30380 := by rw [hs1, exec_slli_pc, pc]; rfl
  have s1_28 : s1.getReg .x28 = BitVec.ofNat 64 (rank i.val) := by
    rw [hs1, exec_slli_getReg]; simp only [show Reg.x7 ≠ Reg.x28 by decide, false_and, ite_false, sub]
  have s1_6 : s1.getReg .x6 = BitVec.ofNat 64 i.val := by
    rw [hs1, exec_slli_getReg]; simp only [show Reg.x7 ≠ Reg.x6 by decide, false_and, ite_false, idx]
  have s1_22 : s1.getReg .x22 = 6106914848 := by
    rw [hs1, exec_slli_getReg]; simp only [show Reg.x7 ≠ Reg.x22 by decide, false_and, ite_false, salts]
  have s1_7 : s1.getReg .x7 = BitVec.ofNat 64 (rank i.val) <<< (4 : Nat) := by
    rw [hs1, exec_slli_getReg]; simp [sub]
  have s2_r (r : Reg) : s2.getReg r = s1.getReg r := by rw [hs2, exec_bne_getReg]
  by_cases r0 : rank i.val = 0
  · have r1 : rank i.val ≠ 1 := by omega
    have hsel : selectRows (IsRank0 i) (IsRank1 i) =
        [(30379, .SLLI .x7 .x28 4), (30380, .BNE .x28 .x0 8), (30381, .ADDI .x7 .x0 16),
         (30382, .ADDI .x30 .x28 (-1)), (30383, .BNE .x30 .x0 8),
         (30385, .SLLI .x30 .x6 4), (30386, .ADD .x30 .x30 .x22)] := by
      simp [selectRows, IsRank0, IsRank1, r0, r1]
    have s2pc : s2.pc = address 30381 := by
      have eq0 : (s1.getReg .x28 != s1.getReg .x0) = false := by rw [s1_28, r0, open_zero]; rfl
      rw [hs2, exec_bne_eq, eq0]; simp only [Bool.false_eq_true, ite_false, pc_of_set, s1pc]; rfl
    let s3 := execInstrBr s2 (.ADDI .x7 .x0 16)
    have hs3 : s3 = execInstrBr s2 (.ADDI .x7 .x0 16) := rfl
    let s4 := execInstrBr s3 (.ADDI .x30 .x28 (-1))
    have hs4 : s4 = execInstrBr s3 (.ADDI .x30 .x28 (-1)) := rfl
    let s5 := execInstrBr s4 (.BNE .x30 .x0 8)
    have hs5 : s5 = execInstrBr s4 (.BNE .x30 .x0 8) := rfl
    clear_value s3 s4 s5
    have s3pc : s3.pc = address 30382 := by rw [hs3, exec_addi_pc, s2pc]; rfl
    have s4pc : s4.pc = address 30383 := by rw [hs4, exec_addi_pc, s3pc]; rfl
    have s3_7 : s3.getReg .x7 = selAt i := by
      rw [hs3, exec_addi_getReg]; simp [open_zero, show signExtend12 16 = 16#64 by decide, selAt, offAt, r0]; decide
    have s3_28 : s3.getReg .x28 = 0#64 := by
      rw [hs3, exec_addi_getReg]; simp only [show Reg.x7 ≠ Reg.x28 by decide, false_and, ite_false, s2_r, s1_28, r0]
    have s3_6 : s3.getReg .x6 = BitVec.ofNat 64 i.val := by
      rw [hs3, exec_addi_getReg]; simp only [show Reg.x7 ≠ Reg.x6 by decide, false_and, ite_false, s2_r, s1_6]
    have s3_22 : s3.getReg .x22 = 6106914848 := by
      rw [hs3, exec_addi_getReg]; simp only [show Reg.x7 ≠ Reg.x22 by decide, false_and, ite_false, s2_r, s1_22]
    have s4_30 : s4.getReg .x30 = -(1#64) := by
      rw [hs4, exec_addi_getReg]; simp [s3_28, sx12_4095]
    have s5pc : s5.pc = address 30385 := by
      have ne0 : (s4.getReg .x30 != s4.getReg .x0) = true := by
        rw [s4_30, open_zero]; apply bne_iff_ne.mpr; intro h
        have := congrArg BitVec.toNat h; simp at this
      rw [hs5, exec_bne_eq, ne0]; simp only [ite_true, pc_of_set, s4pc, sx8]; decide
    have s5_7 : s5.getReg .x7 = selAt i := by
      rw [hs5, exec_bne_getReg, hs4, exec_addi_getReg]; simp only [show Reg.x30 ≠ Reg.x7 by decide, false_and, ite_false, s3_7]
    have s5_6 : s5.getReg .x6 = BitVec.ofNat 64 i.val := by
      rw [hs5, exec_bne_getReg, hs4, exec_addi_getReg]; simp only [show Reg.x30 ≠ Reg.x6 by decide, false_and, ite_false, s3_6]
    have s5_22 : s5.getReg .x22 = 6106914848 := by
      rw [hs5, exec_bne_getReg, hs4, exec_addi_getReg]; simp only [show Reg.x30 ≠ Reg.x22 by decide, false_and, ite_false, s3_22]
    have hwalk : choose s i = execInstrBr (execInstrBr s5 (.SLLI .x30 .x6 4)) (.ADD .x30 .x30 .x22) := by
      unfold choose; rw [hsel, walkRows_cons, ← hs1, walkRows_cons, ← hs2, walkRows_cons, ← hs3,
        walkRows_cons, ← hs4, walkRows_cons, ← hs5]; rfl
    rw [hwalk]; exact chosen_tail s5 i s5pc s5_6 s5_7 s5_22
  · have s2pc : s2.pc = address 30382 := by
      have ne0 : (s1.getReg .x28 != s1.getReg .x0) = true := by
        rw [s1_28, open_zero]; exact bne_iff_ne.mpr (mt (rank_zero i).mp r0)
      rw [hs2, exec_bne_eq, ne0]; simp only [ite_true, pc_of_set, s1pc, sx8]; decide
    let s4 := execInstrBr s2 (.ADDI .x30 .x28 (-1))
    have hs4 : s4 = execInstrBr s2 (.ADDI .x30 .x28 (-1)) := rfl
    let s5 := execInstrBr s4 (.BNE .x30 .x0 8)
    have hs5 : s5 = execInstrBr s4 (.BNE .x30 .x0 8) := rfl
    clear_value s4 s5
    have s4pc : s4.pc = address 30383 := by rw [hs4, exec_addi_pc, s2pc]; rfl
    have s4_30 : s4.getReg .x30 = BitVec.ofNat 64 (rank i.val) + signExtend12 (-1 : BitVec 12) := by
      rw [hs4, exec_addi_getReg]; simp [s2_r, s1_28]
    have s5_6 : s5.getReg .x6 = BitVec.ofNat 64 i.val := by
      rw [hs5, exec_bne_getReg, hs4, exec_addi_getReg]; simp only [show Reg.x30 ≠ Reg.x6 by decide, false_and, ite_false, s2_r, s1_6]
    have s5_22 : s5.getReg .x22 = 6106914848 := by
      rw [hs5, exec_bne_getReg, hs4, exec_addi_getReg]; simp only [show Reg.x30 ≠ Reg.x22 by decide, false_and, ite_false, s2_r, s1_22]
    have s5_7 : s5.getReg .x7 = BitVec.ofNat 64 (rank i.val) <<< (4 : Nat) := by
      rw [hs5, exec_bne_getReg, hs4, exec_addi_getReg]; simp only [show Reg.x30 ≠ Reg.x7 by decide, false_and, ite_false, s2_r, s1_7]
    by_cases r1 : rank i.val = 1
    · have hsel : selectRows (IsRank0 i) (IsRank1 i) =
          [(30379, .SLLI .x7 .x28 4), (30380, .BNE .x28 .x0 8),
           (30382, .ADDI .x30 .x28 (-1)), (30383, .BNE .x30 .x0 8), (30384, .ADDI .x7 .x0 200),
           (30385, .SLLI .x30 .x6 4), (30386, .ADD .x30 .x30 .x22)] := by
        simp [selectRows, IsRank0, IsRank1, r0, r1]
      have s5pc : s5.pc = address 30384 := by
        have eq0 : (s4.getReg .x30 != s4.getReg .x0) = false := by
          rw [s4_30, (rank_sub_one_zero i).mpr r1, open_zero]; rfl
        rw [hs5, exec_bne_eq, eq0]; simp only [Bool.false_eq_true, ite_false, pc_of_set, s4pc]; rfl
      let s6 := execInstrBr s5 (.ADDI .x7 .x0 200)
      have hs6 : s6 = execInstrBr s5 (.ADDI .x7 .x0 200) := rfl
      clear_value s6
      have s6pc : s6.pc = address 30385 := by rw [hs6, exec_addi_pc, s5pc]; rfl
      have s6_7 : s6.getReg .x7 = selAt i := by
        rw [hs6, exec_addi_getReg]; simp [open_zero, show signExtend12 200 = 200#64 by decide, selAt, offAt, r0, r1]; decide
      have s6_6 : s6.getReg .x6 = BitVec.ofNat 64 i.val := by
        rw [hs6, exec_addi_getReg]; simp only [show Reg.x7 ≠ Reg.x6 by decide, false_and, ite_false, s5_6]
      have s6_22 : s6.getReg .x22 = 6106914848 := by
        rw [hs6, exec_addi_getReg]; simp only [show Reg.x7 ≠ Reg.x22 by decide, false_and, ite_false, s5_22]
      have hwalk : choose s i = execInstrBr (execInstrBr s6 (.SLLI .x30 .x6 4)) (.ADD .x30 .x30 .x22) := by
        unfold choose; rw [hsel, walkRows_cons, ← hs1, walkRows_cons, ← hs2, walkRows_cons, ← hs4,
          walkRows_cons, ← hs5, walkRows_cons, ← hs6]; rfl
      rw [hwalk]; exact chosen_tail s6 i s6pc s6_6 s6_7 s6_22
    · have hsel : selectRows (IsRank0 i) (IsRank1 i) =
          [(30379, .SLLI .x7 .x28 4), (30380, .BNE .x28 .x0 8),
           (30382, .ADDI .x30 .x28 (-1)), (30383, .BNE .x30 .x0 8),
           (30385, .SLLI .x30 .x6 4), (30386, .ADD .x30 .x30 .x22)] := by
        simp [selectRows, IsRank0, IsRank1, r0, r1]
      have s5pc : s5.pc = address 30385 := by
        have ne0 : (s4.getReg .x30 != s4.getReg .x0) = true := by
          rw [s4_30, open_zero]; exact bne_iff_ne.mpr (mt (rank_sub_one_zero i).mp r1)
        rw [hs5, exec_bne_eq, ne0]; simp only [ite_true, pc_of_set, s4pc, sx8]; decide
      have s5_7' : s5.getReg .x7 = selAt i := s5_7.trans (output_address i r0 r1)
      have hwalk : choose s i = execInstrBr (execInstrBr s5 (.SLLI .x30 .x6 4)) (.ADD .x30 .x30 .x22) := by
        unfold choose; rw [hsel, walkRows_cons, ← hs1, walkRows_cons, ← hs2, walkRows_cons, ← hs4,
          walkRows_cons, ← hs5]; rfl
      rw [hwalk]; exact chosen_tail s5 i s5pc s5_6 s5_7' s5_22

theorem copy_addresses (i : Index) :
    accessValid (readAt i) 8 = true ∧ accessValid (readAt i + 8) 8 = true ∧
    accessValid (destAt i) 8 = true ∧ accessValid (destAt i + 8) 8 = true ∧ readAt i + 8 ≠ destAt i := by
  have hi : i.val < 16777216 := i.isLt
  have r : rank i.val < 11 := by unfold rank; omega
  have off : offAt i < 200 ∧ offAt i % 8 = 0 := by
    unfold offAt; split_ifs <;> constructor <;> omega
  unfold readAt destAt
  rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  have valid (a : Nat) (al : a % 8 = 0) (room : a + 8 ≤ 2^36) : accessValid (BitVec.ofNat 64 a) 8 = true :=
    Opening.aligned_access a al room
  refine ⟨valid _ (by omega) (by omega), valid _ (by omega) (by omega),
    valid _ (by omega) (by omega), valid _ (by omega) (by omega), ?_⟩
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1536 + offAt i + 8 < 2^64),
    Nat.mod_eq_of_lt (by omega : 6106914848 + 16 * i.val < 2^64)] at this
  omega

theorem sel_lo (i : Index) : selAt i + signExtend12 1520#12 = readAt i := by
  have : offAt i < 200 := by unfold offAt; split_ifs <;> (try unfold rank) <;> omega
  unfold selAt readAt
  rw [show signExtend12 1520#12 = BitVec.ofNat 64 1520 by decide, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega

theorem sel_hi (i : Index) : selAt i + signExtend12 1528#12 = readAt i + 8 := by
  have : offAt i < 200 := by unfold offAt; split_ifs <;> (try unfold rank) <;> omega
  unfold selAt readAt
  rw [show signExtend12 1528#12 = BitVec.ofNat 64 1528 by decide, ← BitVec.ofNat_add,
    show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega

def copied (s : MachineState) := walkRows s copyRows
def installed (s : MachineState) (i : Index) :=
  (s.setMem (destAt i) (s.getMem (readAt i))).setMem (destAt i + 8) (s.getMem (readAt i + 8))

theorem copy_legal (s : MachineState) (i : Index) (pc : s.pc = address 30387) (r : s.getReg .x7 = selAt i)
    (d : s.getReg .x30 = destAt i) : legal copyRows s := by
  obtain ⟨a, b, c, e, _⟩ := copy_addresses i
  have lo := sel_lo i
  have hi := sel_hi i
  simp [copyRows, legal, ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, pc, r, d, address, a, b, c, e,
    lo, hi, show signExtend12 8#12 = 8#64 by decide, show signExtend12 0#12 = 0#64 by decide] <;> exact ⟨b, e⟩

theorem copied_mem (s : MachineState) (i : Index) (r : s.getReg .x7 = selAt i) (d : s.getReg .x30 = destAt i) :
    (copied s).mem = (installed s i).mem := by
  obtain ⟨_, _, _, _, ne⟩ := copy_addresses i
  have ne' : readAt i + 8#64 ≠ destAt i := ne
  have lo := sel_lo i
  have hi := sel_hi i
  simp [copied, walkRows, copyRows, execInstrBr, r, d, installed, MachineState.getMem_setMem_ne ne', mem_of_store,
    lo, hi, show signExtend12 8#12 = 8#64 by decide, show signExtend12 0#12 = 0#64 by decide]

theorem copied_keeps (s : MachineState) (r : Reg) (ne : r ≠ .x31) : (copied s).getReg r = s.getReg r := by
  simp [copied, walkRows, copyRows, execInstrBr, Ne.symm ne]

theorem copied_pc (s : MachineState) (pc : s.pc = address 30387) : (copied s).pc = address 30391 := by
  simp [copied, walkRows, copyRows, execInstrBr, pc, address]

def finalPC (left : Nat) := if left = 1 then address 11 else address 30364
def advanced (s : MachineState) (left : Nat) := walkRows s (nextRows (decide (left = 1)))

private theorem index_bump (ord : Nat) : indexAt ord + signExtend12 8 = indexAt (ord + 1) := by
  change BitVec.ofNat 64 _ + BitVec.ofNat 64 8 = _
  rw [← BitVec.ofNat_add]; unfold indexAt; congr 1 <;> omega

private theorem index_eq (a b : Nat) (ha : a ≤ 16777216) (hb : b ≤ 16777216) :
    indexAt a = indexAt b ↔ a = b := by
  constructor
  · intro h; have z := congrArg BitVec.toNat h
    unfold indexAt at z; simp only [BitVec.toNat_ofNat] at z; omega
  · intro h; rw [h]

private def bump (s : MachineState) := execInstrBr s (.ADDI .x14 .x14 8)

private theorem bump_info (s : MachineState) (ord : Nat)
    (pc : s.pc = address 30391) (idx : s.getReg .x14 = indexAt ord) :
    (bump s).pc = address 30392 ∧ (bump s).getReg .x14 = indexAt (ord + 1) ∧
    ∀ r, r ≠ .x14 → (bump s).getReg r = s.getReg r ∧ (bump s).mem = s.mem := by
  refine ⟨?_, ?_, ?_⟩
  · change s.pc + 4 = _; rw [pc]; rfl
  · change s.getReg .x14 + signExtend12 8 = _; rw [idx]; exact index_bump ord
  · intro r ne; exact ⟨by simp [bump, execInstrBr, Ne.symm ne], rfl⟩

private theorem back (s : MachineState) (pc : s.pc = address 30392) (nz : s.getReg .x14 ≠ s.getReg .x17) :
    execInstrBr s (.BNE .x14 .x17 8080) = s.setPC (address 30364) := by
  have yes : (s.getReg .x14 != s.getReg .x17) = true := by simp [nz]
  simp only [execInstrBr, yes, ite_true, pc]
  exact congrArg s.setPC (by rw [sx13_8080]; decide : address 30392 + signExtend13 8080 = address 30364)

private theorem fall (s : MachineState) (pc : s.pc = address 30392) (z : s.getReg .x14 = s.getReg .x17) :
    execInstrBr s (.BNE .x14 .x17 8080) = s.setPC (address 30393) := by
  simp only [execInstrBr, z, bne_self_eq_false, Bool.false_eq_true, ite_false, pc]
  exact congrArg s.setPC (by decide : address 30392 + 4 = address 30393)

private theorem exit_jump (s : MachineState) (pc : s.pc = address 30393) :
    execInstrBr s (.JAL .x0 1975624) = s.setPC (address 11) := by
  change s.setPC (s.pc + signExtend21 1975624) = _
  rw [pc]; exact congrArg s.setPC (by rw [sx21_1975624]; decide : address 30393 + signExtend21 1975624 = address 11)

private def firstMoves : List Row := [(30391, .ADDI .x14 .x14 8)]
private def lastMoves (last : Bool) : List Row :=
  if last then [(30392, .BNE .x14 .x17 8080), (30393, .JAL .x0 1975624)] else [(30392, .BNE .x14 .x17 8080)]

private theorem next_parts (last : Bool) : nextRows last = firstMoves ++ lastMoves last := by cases last <;> rfl
private theorem first_value (s : MachineState) : walkRows s firstMoves = bump s := rfl
private theorem first_legal (s : MachineState) (pc : s.pc = address 30391) : legal firstMoves s :=
  ⟨pc, rfl, trivial⟩

private theorem last_done (s : MachineState) (pc : s.pc = address 30392) (z : s.getReg .x14 = s.getReg .x17) :
    legal (lastMoves true) s ∧ walkRows s (lastMoves true) = s.setPC (address 11) := by
  have first := fall s pc z
  have atJump := congrArg MachineState.pc first
  refine ⟨⟨pc, rfl, atJump, rfl, trivial⟩, ?_⟩
  simp only [lastMoves, ite_true, walkRows, List.foldl_cons, List.foldl_nil, first,
    exit_jump _ (show (s.setPC (address 30393)).pc = address 30393 from rfl)]
  rfl

private theorem last_again (s : MachineState) (pc : s.pc = address 30392) (z : s.getReg .x14 ≠ s.getReg .x17) :
    legal (lastMoves false) s ∧ walkRows s (lastMoves false) = s.setPC (address 30364) :=
  ⟨⟨pc, rfl, trivial⟩, back s pc z⟩

private theorem walk_join (s : MachineState) (xs ys : List Row) :
    walkRows s (xs ++ ys) = walkRows (walkRows s xs) ys := by
  simp only [walkRows, List.foldl_append]

private theorem next_value (s : MachineState) (last : Bool) :
    walkRows s (nextRows last) = walkRows (bump s) (lastMoves last) := by
  rw [next_parts, walk_join, first_value]

private theorem next_legal (s : MachineState) (last : Bool) (pc : s.pc = address 30391)
    (good : legal (lastMoves last) (bump s)) : legal (nextRows last) s := by
  rw [next_parts]; apply legal_append _ _ _ (first_legal s pc); rw [first_value]; exact good

attribute [local irreducible] bump walkRows nextRows

theorem next_ok (s : MachineState) (ord left : Nat) (pc : s.pc = address 30391) (l : 0 < left)
    (hi : ord + left ≤ 16777216)
    (index : s.getReg .x14 = indexAt ord) (counter : s.getReg .x17 = indexAt (ord + left)) :
    legal (nextRows (decide (left = 1))) s ∧ (advanced s left).pc = finalPC left ∧
      (advanced s left).getReg .x14 = indexAt (ord + 1) ∧
      (advanced s left).getReg .x17 = indexAt (ord + 1 + (left - 1)) ∧
      (advanced s left).mem = s.mem := by
  obtain ⟨bpc, bidx, bkeep⟩ := bump_info s ord pc index
  have b17 : (bump s).getReg .x17 = indexAt (ord + left) := (bkeep .x17 (by decide)).1.trans counter
  have bmem : (bump s).mem = s.mem := (bkeep .x17 (by decide)).2
  have test : (bump s).getReg .x14 = (bump s).getReg .x17 ↔ left = 1 := by
    rw [bidx, b17, index_eq _ _ (by omega) hi]; omega
  have e17 : indexAt (ord + left) = indexAt (ord + 1 + (left - 1)) := by congr 1; omega
  by_cases last : left = 1
  · have d := last_done (bump s) bpc (test.mpr last)
    rw [decide_eq_true last, advanced, decide_eq_true last, next_value, d.2, finalPC, if_pos last]
    exact ⟨next_legal s true pc d.1, rfl, bidx, b17.trans e17, bmem⟩
  · have d := last_again (bump s) bpc (mt test.mp last)
    rw [decide_eq_false last, advanced, decide_eq_false last, next_value, d.2, finalPC, if_neg last]
    exact ⟨next_legal s false pc d.1, rfl, bidx, b17.trans e17, bmem⟩

attribute [local semireducible] walkRows nextRows

private theorem jump_reg (u : MachineState) (r : Reg) (imm : BitVec 21) :
    (execInstrBr u (.JAL .x0 imm)).getReg r = u.getReg r := MachineState.getReg_setPC ..

theorem next_keeps (s : MachineState) (left : Nat) (r : Reg) (a : r ≠ .x14) (b : r ≠ .x17) :
    (advanced s left).getReg r = s.getReg r := by
  unfold advanced; apply rows_preserve; intro p h u
  unfold nextRows at h; cases tag : (decide (left = 1)) <;>
    simp only [tag, Bool.false_eq_true, ite_false, ite_true, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with h | h <;> subst p <;> first | exact bne_reg u r .. | simp [execInstrBr, Ne.symm a, Ne.symm b]
  · rcases h with h | h | h <;> subst p
    all_goals first | exact bne_reg u r .. | exact jump_reg u r _ |
      simp [execInstrBr, Ne.symm a, Ne.symm b]

def finishOne (s : MachineState) (i : Index) (left : Nat) (y : BitVec 1600) :=
  advanced (copied (choose (settled s i y) i)) left

def perTrace (s : MachineState) (i : Index) (left : Nat) : OracleComp World MachineState := do
  let y₀ ← World.query (.inr (.inr (.inl (packBuffer (window (memoryView (beforeCall s)) 128)))))
  let y ← iterPerm (chainStep i) y₀
  return finishOne s i left y

def perSteps (i : Index) (left : Nat) :=
  22 + chainSteps (chainStep i) + (if rank i.val ≤ 1 then 1 else 0) + (if left = 1 then 1 else 0)

def perCycles (i : Index) (left : Nat) :=
  38 + chainCycles (chainStep i) + (if rank i.val ≤ 1 then 1 else 0) + (if left = 1 then 1 else 0)

def perCalls (i : Index) := 1 + chainStep i

theorem per_bounds (i : Index) (left : Nat) :
    perSteps i left ≤ 62 + (if left = 1 then 1 else 0) ∧
    perCycles i left ≤ 309 + (if left = 1 then 1 else 0) ∧
    perCalls i ≤ 34 := by
  have hs : chainStep i < 34 := by unfold chainStep; omega
  unfold perSteps perCycles perCalls chainSteps chainCycles
  split_ifs <;> omega

theorem per_run (s : MachineState) (i : Index) (ord left fuel : Nat) (l : 0 < left) (hi : ord + left ≤ 16777216)
    (r : Input s i ord left) : execute openingImage (perSteps i left + fuel) s true =
      (do let t ← perTrace s i left; let z ← execute openingImage fuel t true;
          return z.charge (perCycles i left) (perCalls i)) := by
  let rows := postRows (IsRank0 i) (IsRank1 i) (decide (left = 1))
  have lengths : perSteps i left = 6 + 1 + (3 + chainSteps (chainStep i)) + rows.length ∧
      perCycles i left = 9 + 8 + (9 + chainCycles (chainStep i)) + price rows := by
    dsimp [rows, IsRank0, IsRank1, perSteps, perCycles, postRows, selectRows, copyRows, nextRows, price]
    by_cases r0 : rank i.val = 0 <;> by_cases r1 : rank i.val = 1 <;> by_cases x : left = 1 <;>
      simp [r0, r1, x, instructionCycles] <;> (try split_ifs) <;> omega
  obtain ⟨pr, idx, mod374, pc, _⟩ := before_regs s i ord left r
  have fetch : fetch openingImage (beforeCall s) = some (.base .ECALL) :=
    linked_row_fetch 34 (by decide) .ECALL rfl _ pc
  have call := execute_permutation_call openingImage (3 + chainSteps (chainStep i) + (rows.length + fuel))
    (beforeCall s) true 128 192 (by decide) (by decide)
    (pr.input.trans (by unfold wordAddress; rfl)) (pr.output.trans (by unfold wordAddress; rfl))
    pr.selector pr.width pr.primitive fetch
  rw [show perSteps i left + fuel = 6 + ((3 + chainSteps (chainStep i) + (rows.length + fuel)) + 1) by omega,
    pre_run i s ord left _ r, call]
  simp only [perTrace, bind_assoc]
  apply bind_congr; intro (y₀ : BitVec 1600)
  have hmid := mid_and_chain_run s i ord left (rows.length + fuel) r y₀
  dsimp only at hmid
  have hwb : writeBits (bits := PERMUTATION_WIDTH) (beforeCall s) (wordAddress 192) y₀ =
      writeBits (bits := 1600) (beforeCall s) (wordAddress 192) y₀ := rfl
  rw [hwb, hmid]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y
  let w := settled s i y
  let a := choose w i
  let b := copied a
  have wreg (k : Reg) (h28 : k ≠ .x28) (h30 : k ≠ .x30) : w.getReg k = (beforeCall s).getReg k := by
    rw [show w = settled s i y from rfl, settled_getReg]; simp only [h28, h30, ite_false]
  have w28 : w.getReg .x28 = BitVec.ofNat 64 (rank i.val) := by
    rw [show w = settled s i y from rfl, settled_getReg]; simp only [ite_true]
  have wp : w.pc = address 30379 := settled_pc s i y
  have chooseOk := choose_legal w i wp w28
  obtain ⟨ap, ar, ad⟩ := chosen w i wp
    ((wreg .x6 (by decide) (by decide)).trans idx) w28 ((wreg .x22 (by decide) (by decide)).trans pr.salt)
  have keep (k : Reg) (h7 : k ≠ .x7 := by decide) (h28 : k ≠ .x28 := by decide)
      (h30 : k ≠ .x30 := by decide) (h31 : k ≠ .x31 := by decide) :
      b.getReg k = (beforeCall s).getReg k :=
    (copied_keeps a k h31).trans ((choose_keeps w i k h7 h30).trans (wreg k h28 h30))
  have t := next_ok b ord left (copied_pc a ap) l hi ((keep .x14).trans pr.index) ((keep .x17).trans pr.leftReg)
  have ok : legal rows w := by
    rw [show rows = selectRows (IsRank0 i) (IsRank1 i) ++ copyRows ++ nextRows (decide (left = 1)) from post_parts ..]
    apply legal_append
    · exact legal_append w _ _ chooseOk (copy_legal a i ap ar ad)
    · simpa only [b, a, copied, choose, walkRows, List.foldl_append] using t.1
  rw [walk_rows_run w rows ok (post_row_fetch (IsRank0 i) (IsRank1 i) (decide (left = 1))) fuel true]
  have same : walkRows w rows = finishOne s i left y := by
    rw [show rows = selectRows (IsRank0 i) (IsRank1 i) ++ copyRows ++ nextRows (decide (left = 1)) from post_parts ..]
    simp only [finishOne, advanced, copied, choose, walkRows, List.foldl_append]; rfl
  rw [same, lengths.2]; simp only [bind_assoc, pure_bind]
  apply bind_congr; intro z; apply congrArg pure; cases z
  simp [Execution.charge, perCalls]; omega

end TwoPermutationPrototype.PentaOpening
