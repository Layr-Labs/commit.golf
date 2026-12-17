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

theorem prefix_at (j : Nat) (hj : j < 58) :
    QuadOpening.program[30336 + j]? = QuadOpening.linkedPrefixCode[j]? := by
  have eq : ∃ head : List Instr, QuadOpening.program = head ++ (QuadOpening.linkedPrefixCode ++ QuadOpening.k1CapCode) := by
    unfold QuadOpening.program
    generalize QuadOpening.pairsList = p
    generalize QuadOpening.footerCode = f
    generalize QuadOpening.recCode = r
    generalize QuadOpening.setupCode = s
    generalize QuadOpening.prefixCode = pr
    generalize QuadOpening.exitCode = ex
    exact ⟨_, by simp only [← List.append_assoc]; rfl⟩
  obtain ⟨head, h⟩ := eq
  have hlen : head.length = 30336 := by
    have hp := QuadOpening.program_length
    rw [h, List.length_append, List.length_append] at hp
    have hl : QuadOpening.linkedPrefixCode.length = 58 := rfl
    have hk : QuadOpening.k1CapCode.length = 19 := rfl
    omega
  rw [h, List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by change j < 58; exact hj)]

theorem prefix_fetch_prog (state : MachineState) (index : Nat) (instruction : Instr)
    (code : QuadOpening.program[index]? = some instruction)
    (pc : state.pc = address index) :
    fetch openingImage state = some (.base instruction) :=
  QuadOpening.fetch_program state index instruction code pc

attribute [local irreducible] execute QuadOpening.openingImage QuadOpening.program

theorem linked_row_fetch (j : Nat) (hj : j < 58) (op : Instr)
    (eq : QuadOpening.linkedPrefixCode[j]? = some op) :
    ∀ st : MachineState, st.pc = address (30336 + j) → fetch openingImage st = some (.base op) :=
  fun st pc => prefix_fetch_prog st (30336 + j) op ((prefix_at j hj).trans eq) pc

def preRows : List Row :=
  [(30364, .LD .x6 .x14 0), (30365, .REMU .x7 .x6 .x27),
   (30366, .SUB .x28 .x6 .x7), (30367, .SLLI .x28 .x28 8),
   (30368, .ADD .x28 .x28 .x24), (30369, .SD .x10 .x28 0)]

def midRows : List Row :=
  [(30371, .DIVU .x30 .x7 .x29), (30372, .REMU .x28 .x7 .x29), (30373, .BEQ .x30 .x0 24)]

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
    (ok : ∀ p ∈ rows, 30336 ≤ p.1 ∧ p.1 < 30394 ∧ QuadOpening.linkedPrefixCode[p.1 - 30336]? = some p.2) :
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
      30336 ≤ p.1 ∧ p.1 < 30394 ∧ QuadOpening.linkedPrefixCode[p.1 - 30336]? = some p.2 := by decide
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

/-! ### In-place permutation chain (words 30,371 .. 30,378) -/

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

private def withChainMem (s : MachineState) (m : Word → Word) : MachineState :=
  { s with regs := (s.setReg .x30 0).regs, mem := m, pc := address 30378 }

private theorem withChainMem_pc (s : MachineState) (m : Word → Word) :
    (withChainMem s m).pc = address 30378 := by cases s; rfl

private theorem withChainMem_mem (s : MachineState) (m : Word → Word) :
    (withChainMem s m).mem = m := by cases s; rfl

private theorem withChainMem_regs (s : MachineState) (m : Word → Word) (k : Reg) :
    (withChainMem s m).regs k = if k = .x30 then 0 else s.regs k := by
  cases s; dsimp only [withChainMem]
  by_cases h : k = .x30
  · subst h; simp only [ite_true]; exact setReg_regs_eq _ _ _ (by decide)
  · simp only [h, ite_false]; exact setReg_regs_ne _ _ _ _ h

private theorem withChainMem_sameAux (s : MachineState) (m : Word → Word) :
    SameAux (withChainMem s m) s := by cases s; exact sameAux_refl _

private def chainEndState (s base : MachineState) (y : BitVec 1600) : MachineState :=
  withChainMem s (writeBits base (wordAddress 192) y).mem

private theorem sameAux_symm {a b : MachineState} (h : SameAux a b) : SameAux b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

private theorem chainEndState_pc (s base : MachineState) (y : BitVec 1600) :
    (chainEndState s base y).pc = address 30378 := withChainMem_pc s _

private theorem chainEndState_mem (s base : MachineState) (y : BitVec 1600) :
    (chainEndState s base y).mem = (writeBits base (wordAddress 192) y).mem := withChainMem_mem s _

private theorem chainEndState_regs (s base : MachineState) (y : BitVec 1600) (k : Reg) :
    (chainEndState s base y).regs k = if k = .x30 then 0 else s.regs k := withChainMem_regs s _ k

private theorem chainEndState_sameAux (s base : MachineState) (y : BitVec 1600) :
    SameAux (chainEndState s base y) s := withChainMem_sameAux s _

private theorem chain_loop_run (base : MachineState) :
    ∀ n : Nat, 0 < n → n < 2^64 → ∀ (s : MachineState) (y : BitVec 1600) (fuel : Nat),
      s.pc = address 30375 → s.getReg .x10 = 1536 → s.getReg .x12 = 1536 →
      s.getReg .x5 = 0 → s.getReg .x11 = 200 → s.getReg .x13 = 1 →
      s.getReg .x30 = BitVec.ofNat 64 n → s.mem = (writeBits base (wordAddress 192) y).mem →
      execute openingImage (3 * n + fuel) s true = (do
        let y' ← iterPerm n y
        let z ← execute openingImage fuel (chainEndState s base y') true
        return z.charge (10 * n) n) := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ hlt s y fuel hpc h10 h12 h5 h11 h13 h30 hmem
    have fCall : fetch openingImage s = some (.base .ECALL) :=
      linked_row_fetch 39 (by decide) .ECALL rfl s hpc
    have call := execute_permutation_call openingImage (2 + (3 * m + fuel)) s true 192 192
      (by decide) (by decide) (h10.trans (by unfold wordAddress; rfl))
      (h12.trans (by unfold wordAddress; rfl)) h5 h11 h13 fCall
    rw [show 3 * (m + 1) + fuel = (2 + (3 * m + fuel)) + 1 by omega, call,
      pack_window_192 s base y hmem, iterPerm]
    simp only [bind_assoc]
    apply bind_congr; intro (y₁ : BitVec 1600)
    let w := writeBits s (wordAddress 192) y₁
    have hw : w = writeBits s (wordAddress 192) y₁ := rfl
    let u := execInstrBr w (.ADDI .x30 .x30 (-1))
    have hu : u = execInstrBr w (.ADDI .x30 .x30 (-1)) := rfl
    let v := execInstrBr u (.BNE .x30 .x0 8184)
    have hv : v = execInstrBr u (.BNE .x30 .x0 8184) := rfl
    clear_value w u v
    have wpc : w.pc = address 30376 := by rw [hw, show (writeBits s (wordAddress 192) y₁).pc = s.pc + 4 from written_pc .., hpc]; rfl
    have wmem : w.mem = (writeBits base (wordAddress 192) y₁).mem := by rw [hw]; exact writeBits_overwrite_192 base s y y₁ hmem
    have wregs : w.regs = s.regs := by rw [hw]; exact writeBits_regs_eq s _ y₁
    have wget (r : Reg) : w.getReg r = s.getReg r := by rw [hw]; exact writeBits_register s _ y₁ r
    have fDec : fetch openingImage w = some (.base (.ADDI .x30 .x30 (-1))) :=
      linked_row_fetch 40 (by decide) (.ADDI .x30 .x30 (-1)) rfl w wpc
    have upc : u.pc = address 30377 := by rw [hu, exec_addi_pc, wpc]; rfl
    have u30 : u.getReg .x30 = BitVec.ofNat 64 m := by
      have h : u.getReg .x30 = BitVec.ofNat 64 (m + 1) + signExtend12 (-1 : BitVec 12) := by
        rw [hu]; simp [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg, wget, h30]
      rw [h, sx12_m1, BitVec.add_neg_eq_sub, BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.add_sub_cancel]
    have fBr : fetch openingImage u = some (.base (.BNE .x30 .x0 8184)) :=
      linked_row_fetch 41 (by decide) (.BNE .x30 .x0 8184) rfl u upc
    have hw' : writeBits (bits := PERMUTATION_WIDTH) s (wordAddress 192) y₁ = w := hw.symm
    rw [hw', show 2 + (3 * m + fuel) = (1 + (3 * m + fuel)) + 1 by omega,
      execute_ordinary_step _ _ _ _ _ _ fDec rfl, ← hu,
      show 1 + (3 * m + fuel) = (3 * m + fuel) + 1 by omega,
      execute_ordinary_step _ _ _ _ _ _ fBr rfl, ← hv]
    simp only [instructionCycles, bind_assoc, pure_bind]
    have uregs : ∀ r, r ≠ .x30 → u.regs r = s.regs r := by
      intro r hr
      rw [hu]; simp only [execInstrBr, regs_of_set, setReg_regs_ne _ _ _ _ hr]
      exact congrFun wregs r
    have vregs : ∀ r, v.regs r = (u.setReg .x30 (BitVec.ofNat 64 m)).regs r := by
      intro r
      rw [hv, exec_bne_regs]
      by_cases h : r = .x30
      · subst h; rw [setReg_regs_eq _ _ _ (by decide)]; exact u30
      · rw [setReg_regs_ne _ _ _ _ h]
    have vmem : v.mem = (writeBits base (wordAddress 192) y₁).mem := by
      rw [hv, exec_bne_mem, hu, exec_addi_mem]; exact wmem
    have vaux : SameAux v s := by
      have hvu : SameAux v u := by rw [hv]; exact exec_bne_sameAux ..
      have huw : SameAux u w := by rw [hu]; exact exec_addi_sameAux ..
      have hws : SameAux w s := by rw [hw]; exact sameAux_writeBits ..
      exact sameAux_trans hvu (sameAux_trans huw hws)
    cases m with
    | zero =>
      have vpc : v.pc = address 30378 := by
        have eq0 : (u.getReg .x30 != u.getReg .x0) = false := by
          rw [u30, show u.getReg .x0 = 0#64 from rfl]; rfl
        have hv1 : v = u.setPC (u.pc + 4) := by rw [hv, exec_bne_eq, eq0]; rfl
        rw [hv1, pc_of_set, upc]; rfl
      have veq : v = chainEndState s base y₁ := by
        apply machineState_ext
        · intro r; rw [vregs r, chainEndState_regs]
          by_cases h : r = .x30
          · subst h; simp only [ite_true]; exact setReg_regs_eq _ _ _ (by decide)
          · simp only [h, ite_false]; rw [setReg_regs_ne _ _ _ _ h]; exact uregs r h
        · rw [chainEndState_mem]; exact vmem
        · rw [chainEndState_pc]; exact vpc
        · exact sameAux_trans vaux (sameAux_symm (chainEndState_sameAux s base y₁))
      rw [veq, Nat.mul_zero, Nat.zero_add]
      dsimp only [iterPerm]; rw [pure_bind]
      apply bind_congr; intro z; apply congrArg pure; cases z
      simp [Execution.charge]; omega
    | succ m' =>
      have ne0 : (u.getReg .x30 != u.getReg .x0) = true := by
        rw [u30, show u.getReg .x0 = 0#64 from rfl]; apply bne_iff_ne.mpr; intro eq
        have e := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat] at e; omega
      have vpc : v.pc = address 30375 := by
        have hv1 : v = u.setPC (u.pc + signExtend13 8184) := by rw [hv, exec_bne_eq, ne0]; rfl
        rw [hv1, pc_of_set, upc, sx13_8184]; decide
      have vget (r : Reg) (hr : r ≠ .x30) : v.getReg r = s.getReg r := by
        rw [hv, exec_bne_getReg, hu]
        simp only [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg, Ne.symm hr, false_and, ite_false]
        exact wget r
      have v30 : v.getReg .x30 = BitVec.ofNat 64 (m' + 1) := by
        rw [hv, exec_bne_getReg, u30]
      rw [ih (by omega) (by omega) v y₁ fuel vpc (vget _ (by decide) |>.trans h10)
        (vget _ (by decide) |>.trans h12) (vget _ (by decide) |>.trans h5)
        (vget _ (by decide) |>.trans h11) (vget _ (by decide) |>.trans h13) v30 vmem]
      simp only [bind_assoc, pure_bind]
      apply bind_congr; intro y'
      have endEq : chainEndState v base y' = chainEndState s base y' := by
        apply machineState_ext
        · intro r; rw [chainEndState_regs, chainEndState_regs]
          by_cases h : r = .x30
          · simp only [h, ite_true]
          · simp only [h, ite_false]; rw [vregs r, setReg_regs_ne _ _ _ _ h]; exact uregs r h
        · rw [chainEndState_mem, chainEndState_mem]
        · rw [chainEndState_pc, chainEndState_pc]
        · exact sameAux_trans (chainEndState_sameAux v base y')
            (sameAux_trans vaux (sameAux_symm (chainEndState_sameAux s base y')))
      rw [endEq]
      apply bind_congr; intro z; apply congrArg pure; cases z
      simp [Execution.charge]; omega

def settled (s : MachineState) (i : Index) (y : BitVec 1600) : MachineState :=
  (((writeBits (beforeCall s) (wordAddress 192) y).setReg .x30 0).setReg .x28 (BitVec.ofNat 64 (rank i.val))).setPC (address 30379)

private theorem settled_pc (s : MachineState) (i : Index) (y : BitVec 1600) :
    (settled s i y).pc = address 30379 := by
  dsimp only [settled]; exact pc_of_set ..

private theorem settled_mem (s : MachineState) (i : Index) (y : BitVec 1600) :
    (settled s i y).mem = (writeBits (beforeCall s) (wordAddress 192) y).mem := by
  dsimp only [settled]; rw [mem_of_set, mem_of_reg, mem_of_reg]

private theorem settled_regs (s : MachineState) (i : Index) (y : BitVec 1600) (k : Reg) :
    (settled s i y).regs k =
      if k = .x28 then BitVec.ofNat 64 (rank i.val)
      else if k = .x30 then 0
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
      else if k = .x30 then 0
      else (beforeCall s).getReg k := by
  cases k <;> simp [MachineState.getReg, settled_regs]

private theorem settled_sameAux (s : MachineState) (i : Index) (y : BitVec 1600) :
    SameAux (settled s i y) (beforeCall s) := by
  unfold settled
  refine sameAux_trans (sameAux_setPC _ _) ?_
  refine sameAux_trans (sameAux_setReg _ _ _) ?_
  refine sameAux_trans (sameAux_setReg _ _ _) ?_
  exact sameAux_writeBits _ _ _

def chainSteps (n : Nat) : Nat := if n = 0 then 0 else 3 * n + 2
def chainCycles (n : Nat) : Nat := if n = 0 then 0 else 10 * n + 2

private theorem mid_and_chain_run (s : MachineState) (i : Index) (ord left fuel : Nat)
    (r : Input s i ord left) (y₀ : BitVec 1600) :
    let w := writeBits (beforeCall s) (wordAddress 192) y₀
    execute openingImage (3 + chainSteps (chainStep i) + fuel) w true = (do
      let y ← iterPerm (chainStep i) y₀
      let z ← execute openingImage fuel (settled s i y) true
      return z.charge (9 + chainCycles (chainStep i)) (chainStep i)) := by
  dsimp only
  obtain ⟨pr, idx, mod374, pc, _⟩ := before_regs s i ord left r
  let b := beforeCall s
  have hb : b = beforeCall s := rfl
  let w := writeBits b (wordAddress 192) y₀
  have hw : w = writeBits b (wordAddress 192) y₀ := rfl
  let m0 := execInstrBr w (.DIVU .x30 .x7 .x29)
  have hm0 : m0 = execInstrBr w (.DIVU .x30 .x7 .x29) := rfl
  let m00 := execInstrBr m0 (.REMU .x28 .x7 .x29)
  have hm00 : m00 = execInstrBr m0 (.REMU .x28 .x7 .x29) := rfl
  let m := execInstrBr m00 (.BEQ .x30 .x0 24)
  have hm : m = execInstrBr m00 (.BEQ .x30 .x0 24) := rfl
  clear_value b w m0 m00 m
  have wpc : w.pc = address 30371 := by
    rw [hw, show (writeBits b (wordAddress 192) y₀).pc = b.pc + 4 from written_pc .., hb, pc]; rfl
  have wget (k : Reg) : w.getReg k = b.getReg k := by rw [hw]; exact writeBits_register ..
  have wregs : w.regs = b.regs := by rw [hw]; exact writeBits_regs_eq ..
  have waux : SameAux w b := by rw [hw]; exact sameAux_writeBits ..
  have fDiv : fetch openingImage w = some (.base (.DIVU .x30 .x7 .x29)) :=
    linked_row_fetch 35 (by decide) (.DIVU .x30 .x7 .x29) rfl w wpc
  have m0pc : m0.pc = address 30372 := by rw [hm0]; simp only [execInstrBr, pc_of_set, wpc]; rfl
  have fRem : fetch openingImage m0 = some (.base (.REMU .x28 .x7 .x29)) :=
    linked_row_fetch 36 (by decide) (.REMU .x28 .x7 .x29) rfl m0 m0pc
  have m00pc : m00.pc = address 30373 := by rw [hm00]; simp only [execInstrBr, pc_of_set, m0pc]; rfl
  have fBeq : fetch openingImage m00 = some (.base (.BEQ .x30 .x0 24)) :=
    linked_row_fetch 37 (by decide) (.BEQ .x30 .x0 24) rfl m00 m00pc
  rw [show 3 + chainSteps (chainStep i) + fuel = ((chainSteps (chainStep i) + fuel) + 1 + 1) + 1 by omega,
    ← hb, ← hw,
    execute_ordinary_step _ _ _ _ _ _ fDiv rfl, ← hm0,
    execute_ordinary_step _ _ _ _ _ _ fRem rfl, ← hm00,
    execute_ordinary_step _ _ _ _ _ _ fBeq rfl, ← hm]
  simp only [instructionCycles, bind_assoc, pure_bind]
  have m0_30 : m0.getReg .x30 = BitVec.ofNat 64 (chainStep i) := by
    rw [hm0]; simp [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg, wget, hb, mod374, pr.divReg]
    exact decoded_step i
  have m0_keep (k : Reg) (hk : k ≠ .x30) : m0.getReg k = w.getReg k := by
    rw [hm0]; simp only [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg, Ne.symm hk, false_and, ite_false]
  have m0_regs (k : Reg) (hk : k ≠ .x30) : m0.regs k = w.regs k := by
    rw [hm0]; simp only [execInstrBr, regs_of_set, setReg_regs_ne _ _ _ _ hk]
  have m00_30 : m00.getReg .x30 = BitVec.ofNat 64 (chainStep i) := by
    rw [hm00]; simp only [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg,
      show Reg.x28 ≠ Reg.x30 by decide, false_and, ite_false, m0_30]
  have m00_28 : m00.getReg .x28 = BitVec.ofNat 64 (rank i.val) := by
    rw [hm00]; simp [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg, m0_keep .x7 (by decide),
      m0_keep .x29 (by decide), wget, hb, mod374, pr.divReg]
    exact decoded_rank_mod374 i
  have m00_keep (k : Reg) (h30 : k ≠ .x30) (h28 : k ≠ .x28) : m00.getReg k = w.getReg k := by
    rw [hm00]; simp only [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg, Ne.symm h28, false_and, ite_false]
    exact m0_keep k h30
  have m00_regs (k : Reg) (h30 : k ≠ .x30) (h28 : k ≠ .x28) : m00.regs k = w.regs k := by
    rw [hm00]; simp only [execInstrBr, regs_of_set, setReg_regs_ne _ _ _ _ h28]
    exact m0_regs k h30
  have m30 : m.getReg .x30 = BitVec.ofNat 64 (chainStep i) := by rw [hm, exec_beq_getReg, m00_30]
  have m28 : m.getReg .x28 = BitVec.ofNat 64 (rank i.val) := by rw [hm, exec_beq_getReg, m00_28]
  have mKeep (k : Reg) (h30 : k ≠ .x30) (h28 : k ≠ .x28) : m.getReg k = b.getReg k := by
    rw [hm, exec_beq_getReg, m00_keep k h30 h28, wget]
  have mRegs (k : Reg) (h30 : k ≠ .x30) (h28 : k ≠ .x28) : m.regs k = b.regs k := by
    rw [hm, exec_beq_regs, m00_regs k h30 h28, wregs]
  have mMem : m.mem = w.mem := by
    rw [hm, exec_beq_mem, hm00, exec_remu_mem, hm0, exec_divu_mem]
  have mAux : SameAux m b := by
    have h1 : SameAux m0 w := by rw [hm0]; exact sameAux_trans (sameAux_setPC ..) (sameAux_setReg ..)
    have h2 : SameAux m00 m0 := by rw [hm00]; exact sameAux_trans (sameAux_setPC ..) (sameAux_setReg ..)
    have h3 : SameAux m m00 := by rw [hm]; exact exec_beq_sameAux ..
    exact sameAux_trans h3 (sameAux_trans h2 (sameAux_trans h1 waux))
  have hStepLt : chainStep i < 34 := by unfold chainStep; omega
  by_cases z0 : chainStep i = 0
  · have mpc : m.pc = address 30379 := by
      have eq0 : (m00.getReg .x30 == m00.getReg .x0) = true := by
        rw [m00_30, show m00.getReg .x0 = 0#64 from rfl, z0]; rfl
      have hms : m = m00.setPC (m00.pc + signExtend13 24) := by rw [hm, exec_beq_eq, eq0]; rfl
      rw [hms, pc_of_set, m00pc, show signExtend13 24 = 24#64 by decide]; decide
    have meq : m = settled s i y₀ := by
      apply machineState_ext
      · intro k; rw [settled_regs]
        by_cases k28 : k = .x28
        · subst k28; simp only [ite_true]; exact m28
        · simp only [k28, ite_false]
          by_cases k30 : k = .x30
          · subst k30; simp only [ite_true]; rw [show m.regs .x30 = m.getReg .x30 from rfl, m30, z0]; rfl
          · simp only [k30, ite_false, ← hb]; exact mRegs k k30 k28
      · rw [settled_mem, mMem, hw, hb]
      · rw [settled_pc, mpc]
      · rw [hb] at mAux; exact sameAux_trans mAux (sameAux_symm (settled_sameAux s i y₀))
    rw [z0, chainSteps, chainCycles, if_pos rfl, meq]
    dsimp only [iterPerm]; simp only [Nat.zero_add, Nat.add_zero, pure_bind]
    apply bind_congr; intro z; apply congrArg pure; cases z; simp [Execution.charge]; omega
  · have mpc : m.pc = address 30374 := by
      have ne0 : (m00.getReg .x30 == m00.getReg .x0) = false := by
        rw [m00_30, show m00.getReg .x0 = 0#64 from rfl]; apply beq_false_of_ne; intro eq
        have e := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat] at e; omega
      have hms : m = m00.setPC (m00.pc + 4) := by rw [hm, exec_beq_eq, ne0]; rfl
      rw [hms, pc_of_set, m00pc]; rfl
    rw [chainSteps, chainCycles, if_neg z0, if_neg z0]
    have fSet : fetch openingImage m = some (.base (.ADDI .x10 .x12 0)) :=
      linked_row_fetch 38 (by decide) (.ADDI .x10 .x12 0) rfl m mpc
    let m1 := execInstrBr m (.ADDI .x10 .x12 0)
    have hm1 : m1 = execInstrBr m (.ADDI .x10 .x12 0) := rfl
    clear_value m1
    have m1pc : m1.pc = address 30375 := by rw [hm1, exec_addi_pc, mpc]; rfl
    have m1_10 : m1.getReg .x10 = 1536 := by
      rw [hm1]; simp [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg,
        mKeep .x12 (by decide) (by decide), hb, pr.output, show signExtend12 0#12 = 0#64 by decide]
    have m1_keep (k : Reg) (hk : k ≠ .x10) : m1.getReg k = m.getReg k := by
      rw [hm1]; simp only [execInstrBr, MachineState.getReg_setPC, Opening.getReg_setReg, Ne.symm hk, false_and, ite_false]
    have m1_regs (k : Reg) (hk : k ≠ .x10) : m1.regs k = m.regs k := by
      rw [hm1]; simp only [execInstrBr, regs_of_set, setReg_regs_ne _ _ _ _ hk]
    have m1Mem : m1.mem = (writeBits b (wordAddress 192) y₀).mem := by
      rw [hm1, exec_addi_mem, mMem, hw]
    have m1Aux : SameAux m1 b :=
      sameAux_trans (by rw [hm1]; exact exec_addi_sameAux ..) mAux
    rw [show 3 * chainStep i + 2 + fuel = (3 * chainStep i + (1 + fuel)) + 1 by omega,
      execute_ordinary_step _ _ _ _ _ _ fSet rfl, ← hm1,
      chain_loop_run b (chainStep i) (by omega) (by omega) m1 y₀ (1 + fuel) m1pc m1_10
        ((m1_keep .x12 (by decide)).trans ((mKeep .x12 (by decide) (by decide)).trans (by rw [hb]; exact pr.output)))
        ((m1_keep .x5 (by decide)).trans ((mKeep .x5 (by decide) (by decide)).trans (by rw [hb]; exact pr.selector)))
        ((m1_keep .x11 (by decide)).trans ((mKeep .x11 (by decide) (by decide)).trans (by rw [hb]; exact pr.width)))
        ((m1_keep .x13 (by decide)).trans ((mKeep .x13 (by decide) (by decide)).trans (by rw [hb]; exact pr.primitive)))
        ((m1_keep .x30 (by decide)).trans m30) m1Mem]
    simp only [instructionCycles, bind_assoc, pure_bind]
    apply bind_congr; intro y
    let e := chainEndState m1 b y
    have he : e = chainEndState m1 b y := rfl
    let e' := execInstrBr e (.ADDI .x10 .x0 1024)
    have he' : e' = execInstrBr e (.ADDI .x10 .x0 1024) := rfl
    clear_value e e'
    have epc : e.pc = address 30378 := by rw [he, chainEndState_pc]
    have fRes : fetch openingImage e = some (.base (.ADDI .x10 .x0 1024)) :=
      linked_row_fetch 42 (by decide) (.ADDI .x10 .x0 1024) rfl e epc
    rw [show 1 + fuel = fuel + 1 by omega, ← he, execute_ordinary_step _ _ _ _ _ _ fRes rfl, ← he']
    simp only [instructionCycles, bind_assoc, pure_bind]
    have finEq : e' = settled s i y := by
      apply machineState_ext
      · intro k; rw [settled_regs]
        by_cases k10 : k = .x10
        · subst k10
          have x10b : (beforeCall s).regs .x10 = 1024 := pr.input
          simp only [show Reg.x10 ≠ Reg.x28 by decide, show Reg.x10 ≠ Reg.x30 by decide, ite_false, x10b]
          rw [he']; simp only [execInstrBr, regs_of_set, setReg_regs_eq _ .x10 _ (by decide),
            show e.getReg .x0 = 0#64 from rfl, show signExtend12 1024 = 1024#64 by decide, BitVec.zero_add]; rfl
        · have e'k : e'.regs k = e.regs k := by
            rw [he']; simp only [execInstrBr, regs_of_set, setReg_regs_ne _ _ _ _ k10]
          rw [e'k, he, chainEndState_regs]
          by_cases k28 : k = .x28
          · subst k28; simp only [ite_true, show Reg.x28 ≠ Reg.x30 by decide, ite_false]
            rw [m1_regs .x28 (by decide), show m.regs .x28 = m.getReg .x28 from rfl, m28]
          · simp only [k28, ite_false]
            by_cases k30 : k = .x30
            · subst k30; simp only [ite_true]
            · simp only [k30, ite_false, m1_regs k k10, mRegs k k30 k28, hb]
      · rw [he', exec_addi_mem, he, chainEndState_mem, settled_mem, hb]
      · rw [he', exec_addi_pc, epc, settled_pc]; rfl
      · have hAux : SameAux e' b :=
          sameAux_trans (by rw [he']; exact exec_addi_sameAux ..)
            (sameAux_trans (by rw [he]; exact chainEndState_sameAux ..) m1Aux)
        rw [hb] at hAux; exact sameAux_trans hAux (sameAux_symm (settled_sameAux s i y))
    rw [finEq]
    apply bind_congr; intro z; apply congrArg pure; cases z
    simp [Execution.charge]; omega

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
    perSteps i left ≤ 124 + (if left = 1 then 1 else 0) ∧
    perCycles i left ≤ 371 + (if left = 1 then 1 else 0) ∧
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
