import CommitGolfCandidate.QuadOpeningRecord

/-! The level-7 table copy of the cap opener (words 106 and 527-2820). After the last record the
latch falls through to word 106, which jumps to word 527. The footer copies the 43 level-7 groups
(160 bytes each, at `pentaGroupBase 7 + 40 + 368 g`) through the permutation: 43 forward calls
write `P(group g)` to a scratch area 8,192 bytes past the table start, then 43 inverse calls write
`P⁻¹(P(group g)) = group g` to the proof at `160 g` past the table start. Each 200-byte reply
also covers the next 40 bytes, which the following group overwrites. The exit follows at
words 796-799. -/

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 TwoPermutationPrototype.Sampling
open QOpening (trapdoorBase proofBase nonceBase)

attribute [local simp] QOpening.getReg_setReg MachineState.getReg_setPC

/-! ### Table layout -/

/-- First table group of table level `L` (trapdoor level `7 + L`). -/
def tableFirst (L : Nat) : Nat := match L with | 0 => 0 | 1 => 43 | 2 => 52 | _ => 54

/-- Table level of table group `G < 55`. -/
def tableLevel (G : Nat) : Nat := if G < 43 then 0 else if G < 52 then 1 else if G < 54 then 2 else 3

/-- Initial address of table doubleword `x < 1100`: doubleword `x % 4` of slot `x % 20 / 4` of
group `x / 20 - tableFirst L` of level `7 + L`. -/
def tableSource (x : Nat) : Nat :=
  trapdoorBase + pentaSlotOffset (7 + tableLevel (x/20)) (5*(x/20 - tableFirst (tableLevel (x/20))) + x%20/4) +
    8*(x%4)

/-- Source of output doubleword `u`: the records, then the table. -/
def proofSource (positions : Positions) (u : Nat) : Nat :=
  if u < 142*positions.card then wordSource positions u else tableSource (u - 142*positions.card)

theorem penta_counts : pentaCount 8 = 43 ∧ pentaCount 9 = 9 ∧ pentaCount 10 = 2 ∧ pentaCount 11 = 1 := by
  decide

theorem table_first_next (L : Nat) (hL : L < 4) :
    tableFirst L + pentaCount (7+L+1) = if L = 3 then 55 else tableFirst (L+1) := by
  obtain ⟨c8, c9, c10, c11⟩ := penta_counts
  interval_cases L <;> simp [tableFirst, c8, c9, c10, c11]

theorem table_level_first (L g : Nat) (hL : L < 4) (hg : g < pentaCount (7+L+1)) :
    tableLevel (tableFirst L + g) = L := by
  obtain ⟨c8, c9, c10, c11⟩ := penta_counts
  interval_cases L <;> simp only [Nat.reduceAdd, c8, c9, c10, c11] at hg <;>
    simp only [tableFirst, tableLevel] <;> split_ifs <;> omega

theorem table_source_group (L g m : Nat) (hL : L < 4) (hg : g < pentaCount (7+L+1)) (hm : m < 20) :
    tableSource (20*(tableFirst L + g) + m) = trapdoorBase + pentaGroupBase (7+L) + 40 + 368*g + 8*m := by
  unfold tableSource
  rw [show (20*(tableFirst L + g) + m)/20 = tableFirst L + g by omega,
    show (20*(tableFirst L + g) + m)%20 = m by omega, table_level_first L g hL hg, Nat.add_sub_cancel_left]
  unfold pentaSlotOffset
  rw [show (5*g + m/4)/5 = g by omega, show (5*g + m/4)%5 = m/4 by omega]
  omega


theorem group_aligned' : ∀ L < 4, (pentaGroupBase (7+L)+40) % 8 = 0 := by decide

/-! ### Code layout -/

set_option maxRecDepth 100000 in
theorem footer_length : footerCode.length = 2294 := by decide +kernel

set_option maxRecDepth 100000 in
theorem program_split : ∃ head tail : List Instr, head.length = 527 ∧ program = head ++ footerCode ++ tail := by
  have eq : ∃ tail : List Instr, program = (setupCode ++ recCode ++
      [footerJump] ++ List.replicate 41 (.ADDI .x0 .x0 0) ++ exitCode ++ List.replicate 7 (.ADDI .x0 .x0 0) ++
      (List.range 5).flatMap variantCode ++ prefixCode) ++ footerCode ++ tail := by
    unfold program
    generalize pairsList = p
    generalize footerCode = f
    generalize recCode = r
    generalize setupCode = s
    generalize prefixCode = pr
    generalize exitCode = ex
    exact ⟨_, by simp only [List.append_assoc]; rfl⟩
  obtain ⟨tail, h⟩ := eq
  exact ⟨_, tail, by decide, h⟩

theorem program_footer (i : Nat) (hi : i < 2294) : program[527+i]? = footerCode[i]? := by
  obtain ⟨head, tail, len, split⟩ := program_split
  rw [split, List.append_assoc, List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [footer_length]; exact hi)]

/-- `code` sits at footer offset `start`. -/
def FootAt (start : Nat) (code : List Instr) : Prop := ∀ i < code.length, footerCode[start+i]? = code[i]?

instance (start : Nat) (code : List Instr) : Decidable (FootAt start code) := by
  unfold FootAt
  infer_instance

theorem code_of_foot {start : Nat} {code : List Instr} (h : FootAt start code)
    (fits : start + code.length ≤ 2294) : CodeAt (527+start) code := by
  intro i hi
  rw [Nat.add_assoc, program_footer _ (by omega)]
  exact h i hi

set_option maxRecDepth 100000 in
theorem foot_codes : FootAt 0 footHead ∧ (∀ g < 42, FootAt (7+3*g) fwdBlock) ∧ FootAt 133 footMid ∧
    (∀ g < 42, FootAt (138+3*g) invBlock) ∧ FootAt 264 lastCode ∧ FootAt 304 footExit := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem jump_code : program[106]? = some footerJump := by decide +kernel

set_option maxRecDepth 22000 in
theorem linked_prefix_split : ∃ head : List Instr, head.length = 30336 ∧
    program = head ++ (linkedPrefixCode ++ (k1CapCode ++ stubTail)) := by
  have eq : ∃ head : List Instr, program = head ++ (linkedPrefixCode ++ (k1CapCode ++ stubTail)) := by
    unfold program
    generalize pairsList = p
    generalize footerCode = f
    generalize recCode = r
    generalize setupCode = s
    generalize prefixCode = pr
    generalize exitCode = ex
    exact ⟨_, by simp only [← List.append_assoc]; rfl⟩
  obtain ⟨head, h⟩ := eq
  refine ⟨head, ?_, h⟩
  have hp := program_length
  rw [h] at hp; simp only [List.length_append] at hp
  have hl : linkedPrefixCode.length = 58 := rfl
  have hk : k1CapCode.length = 19 := rfl
  have ht : stubTail.length = 1090 := by decide
  omega

theorem k1_cap_split : ∃ head : List Instr, head.length = 30394 ∧ program = head ++ (k1CapCode ++ stubTail) := by
  obtain ⟨head, hlen, h⟩ := linked_prefix_split
  refine ⟨head ++ linkedPrefixCode, ?_, ?_⟩
  · rw [List.length_append, hlen]; rfl
  · rw [h, List.append_assoc]

theorem k1_cap_at (i : Nat) (hi : i < 19) : program[30394+i]? = k1CapCode[i]? := by
  obtain ⟨head, len, split⟩ := k1_cap_split
  rw [split, List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by change i < 19; exact hi)]

private theorem k1_code (idx i : Nat) (h : idx = 30394 + i) (hi : i < 19) (op : Instr)
    (eq : k1CapCode[i]? = some op) : program[idx]? = some op :=
  h ▸ (k1_cap_at i hi).trans eq

attribute [local irreducible] execute openingImage program

theorem linked_prefix_at (i : Nat) (hi : i < 58) : program[30336+i]? = linkedPrefixCode[i]? := by
  obtain ⟨head, len, split⟩ := linked_prefix_split
  rw [split, List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by change i < 58; exact hi)]

theorem head_code : CodeAt 527 footHead := code_of_foot foot_codes.1 (by decide)
theorem fwd_code (g : Nat) (hg : g < 42) : CodeAt (534+3*g) fwdBlock := by
  have h := code_of_foot (foot_codes.2.1 g hg) (by simp [fwdBlock]; omega)
  rw [show 534+3*g = 527+(7+3*g) by omega]; exact h
theorem mid_code : CodeAt 660 footMid := code_of_foot foot_codes.2.2.1 (by decide)
theorem inv_code (g : Nat) (hg : g < 42) : CodeAt (665+3*g) invBlock := by
  have h := code_of_foot (foot_codes.2.2.2.1 g hg) (by simp [invBlock]; omega)
  rw [show 665+3*g = 527+(138+3*g) by omega]; exact h
theorem last_code : CodeAt 791 lastCode := code_of_foot foot_codes.2.2.2.2.1 (by decide)
theorem exit_code : CodeAt 831 footExit := code_of_foot foot_codes.2.2.2.2.2 (by decide)

theorem code_tail {start : Nat} {first : Instr} {rest : List Instr} (code : CodeAt start (first :: rest)) :
    CodeAt (start+1) rest := by
  intro i hi
  have := code (i+1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem code_head {start : Nat} {first : Instr} {rest : List Instr} (code : CodeAt start (first :: rest)) :
    program[start]? = some first := by
  simpa using code 0 (by simp)

/-! ### Syscall steps -/

/-! ### Forward and inverse blocks -/

open TwoPermutationPrototype.RV64 OracleComp

def fwdAdv (t : MachineState) : MachineState :=
  ([.ADDI .x10 .x10 368, .ADDI .x12 .x12 200] : List Instr).foldl execInstrBr t

def invAdv (t : MachineState) : MachineState :=
  ([.ADDI .x10 .x10 200, .ADDI .x12 .x12 160] : List Instr).foldl execInstrBr t

theorem fwd_adv_regs (t : MachineState) :
    (fwdAdv t).getReg .x10 = t.getReg .x10 + wordAddress 46 ∧
    (fwdAdv t).getReg .x12 = t.getReg .x12 + wordAddress 25 ∧
    (fwdAdv t).mem = t.mem ∧ (fwdAdv t).pc = t.pc + 8 ∧
    ∀ r, r ≠ .x10 → r ≠ .x12 → (fwdAdv t).getReg r = t.getReg r := by
  refine ⟨?_, ?_, pure_mem _ _ rfl, ?_, ?_⟩
  · simp [fwdAdv, execInstrBr, signExtend12]; rfl
  · simp [fwdAdv, execInstrBr, signExtend12]; rfl
  · rw [fwdAdv, pure_pc _ _ rfl]; rfl
  · intro r a b
    simp [fwdAdv, execInstrBr, Ne.symm a, Ne.symm b]

theorem inv_adv_regs (t : MachineState) :
    (invAdv t).getReg .x10 = t.getReg .x10 + wordAddress 25 ∧
    (invAdv t).getReg .x12 = t.getReg .x12 + wordAddress 20 ∧
    (invAdv t).mem = t.mem ∧ (invAdv t).pc = t.pc + 8 ∧
    ∀ r, r ≠ .x10 → r ≠ .x12 → (invAdv t).getReg r = t.getReg r := by
  refine ⟨?_, ?_, pure_mem _ _ rfl, ?_, ?_⟩
  · simp [invAdv, execInstrBr, signExtend12]; rfl
  · simp [invAdv, execInstrBr, signExtend12]; rfl
  · rw [invAdv, pure_pc _ _ rfl]; rfl
  · intro r a b
    simp [invAdv, execInstrBr, Ne.symm a, Ne.symm b]

/-- Registers at the start of forward block `g`. -/
structure FwdAt (S T g : Nat) (s : MachineState) : Prop where
  pc : s.pc = BitVec.ofNat 64 (4096+4*(534+3*g))
  src : s.getReg .x10 = wordAddress (S+46*g)
  dst : s.getReg .x12 = wordAddress (T+25*g)
  sel : s.getReg .x5 = 0
  size : s.getReg .x11 = 200
  prim : s.getReg .x13 = 1

/-- Registers at the start of inverse block `g`. -/
structure InvAt (A D g : Nat) (s : MachineState) : Prop where
  pc : s.pc = BitVec.ofNat 64 (4096+4*(665+3*g))
  src : s.getReg .x10 = wordAddress (A+25*g)
  dst : s.getReg .x12 = wordAddress (D+20*g)
  sel : s.getReg .x5 = 0
  size : s.getReg .x11 = 200
  prim : s.getReg .x13 = 2

theorem fwd_step (S T g fuel : Nat) (s : MachineState) (hg : g < 42) (at_ : FwdAt S T g s)
    (sb : S+46*g+25 ≤ 2^33) (tb : T+25*g+25 ≤ 2^33) :
    execute openingImage (3+fuel) s true = (do
      let y ← World.query (.inr (.inr (.inl (packBuffer (window (memoryView s) (S+46*g))))))
      let r ← execute openingImage fuel (fwdAdv (writeBits s (wordAddress (T+25*g)) y)) true
      pure (r.charge 10 1)) := by
  have code := fwd_code g hg
  have fetched : fetch openingImage s = some (.base .ECALL) :=
    fetch_program s (534+3*g) .ECALL (code_head code) at_.pc
  rw [show 3+fuel = (2+fuel)+1 by omega,
    execute_permutation_call openingImage (2+fuel) s true (S+46*g) (T+25*g) sb tb at_.src at_.dst
      at_.sel at_.size at_.prim fetched]
  apply bind_congr; intro y
  have pcw : (writeBits s (wordAddress (T+25*g)) y).pc = BitVec.ofNat 64 (4096+4*(534+3*g+1)) := by
    rw [write_pc, pc_next _ _ at_.pc]
  have run : Runs _ (fwdAdv (writeBits s (wordAddress (T+25*g)) y)) 2 2 :=
    (runs_pure _ _ _ (code_tail code) pcw rfl).cast rfl rfl
  rw [run fuel true]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro r
  rw [charge_merge]

theorem inv_step (A D g fuel : Nat) (s : MachineState) (hg : g < 42) (at_ : InvAt A D g s)
    (ab : A+25*g+25 ≤ 2^33) (db : D+20*g+25 ≤ 2^33) :
    execute openingImage (3+fuel) s true = (do
      let y ← World.query (.inr (.inr (.inr (packBuffer (window (memoryView s) (A+25*g))))))
      let r ← execute openingImage fuel (invAdv (writeBits s (wordAddress (D+20*g)) y)) true
      pure (r.charge 10 1)) := by
  have code := inv_code g hg
  have fetched : fetch openingImage s = some (.base .ECALL) :=
    fetch_program s (665+3*g) .ECALL (code_head code) at_.pc
  rw [show 3+fuel = (2+fuel)+1 by omega,
    execute_inverse_call openingImage (2+fuel) s true (A+25*g) (D+20*g) ab db at_.src at_.dst
      at_.sel at_.size at_.prim fetched]
  apply bind_congr; intro y
  have pcw : (writeBits s (wordAddress (D+20*g)) y).pc = BitVec.ofNat 64 (4096+4*(665+3*g+1)) := by
    rw [write_pc, pc_next _ _ at_.pc]
  have run : Runs _ (invAdv (writeBits s (wordAddress (D+20*g)) y)) 2 2 :=
    (runs_pure _ _ _ (code_tail code) pcw rfl).cast rfl rfl
  rw [run fuel true]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro r
  rw [charge_merge]

theorem fwd_next {bits : Nat} (S T g : Nat) (s : MachineState) (at_ : FwdAt S T g s) (y : BitVec bits) :
    FwdAt S T (g+1) (fwdAdv (writeBits s (wordAddress (T+25*g)) y)) ∧
      ∀ r, r ≠ .x10 → r ≠ .x12 → (fwdAdv (writeBits s (wordAddress (T+25*g)) y)).getReg r = s.getReg r := by
  obtain ⟨a10, a12, _, apc, keep⟩ := fwd_adv_regs (writeBits s (wordAddress (T+25*g)) y)
  have w (r : Reg) := writeBits_register s (wordAddress (T+25*g)) y r
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun r a b => (keep r a b).trans (w r)⟩
  · rw [apc, write_pc, at_.pc, BitVec.add_assoc]
    rw [show (4 : Word) + 8 = BitVec.ofNat 64 12 from rfl, ← BitVec.ofNat_add]
    congr 1
  · rw [a10, w, at_.src, ← wordAddress_add]; congr 1
  · rw [a12, w, at_.dst, ← wordAddress_add]; congr 1
  · rw [keep _ (by decide) (by decide), w, at_.sel]
  · rw [keep _ (by decide) (by decide), w, at_.size]
  · rw [keep _ (by decide) (by decide), w, at_.prim]

theorem inv_next {bits : Nat} (A D g : Nat) (s : MachineState) (at_ : InvAt A D g s) (y : BitVec bits) :
    InvAt A D (g+1) (invAdv (writeBits s (wordAddress (D+20*g)) y)) ∧
      ∀ r, r ≠ .x10 → r ≠ .x12 → (invAdv (writeBits s (wordAddress (D+20*g)) y)).getReg r = s.getReg r := by
  obtain ⟨a10, a12, _, apc, keep⟩ := inv_adv_regs (writeBits s (wordAddress (D+20*g)) y)
  have w (r : Reg) := writeBits_register s (wordAddress (D+20*g)) y r
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun r a b => (keep r a b).trans (w r)⟩
  · rw [apc, write_pc, at_.pc, BitVec.add_assoc]
    rw [show (4 : Word) + 8 = BitVec.ofNat 64 12 from rfl, ← BitVec.ofNat_add]
    congr 1
  · rw [a10, w, at_.src, ← wordAddress_add]; congr 1
  · rw [a12, w, at_.dst, ← wordAddress_add]; congr 1
  · rw [keep _ (by decide) (by decide), w, at_.sel]
  · rw [keep _ (by decide) (by decide), w, at_.size]
  · rw [keep _ (by decide) (by decide), w, at_.prim]

/-! ### The two loops as oracle computations -/

def fwdTrace (S T : Nat) : Nat → Nat → MachineState → OracleComp World MachineState
  | 0, _, s => pure s
  | n+1, g, s => do
      let y ← World.query (.inr (.inr (.inl (packBuffer (window (memoryView s) (S+46*g))))))
      fwdTrace S T n (g+1) (fwdAdv (writeBits s (wordAddress (T+25*g)) y))

def invTrace (A D : Nat) : Nat → Nat → MachineState → OracleComp World MachineState
  | 0, _, s => pure s
  | n+1, g, s => do
      let y ← World.query (.inr (.inr (.inr (packBuffer (window (memoryView s) (A+25*g))))))
      invTrace A D n (g+1) (invAdv (writeBits s (wordAddress (D+20*g)) y))

theorem fwd_run (S T : Nat) (sb : S+46*42 ≤ 2^33) (tb : T+25*42 ≤ 2^33) :
    ∀ n g fuel (s : MachineState), g+n ≤ 42 → FwdAt S T g s →
      execute openingImage (3*n+fuel) s true = (do
        let t ← fwdTrace S T n g s
        let r ← execute openingImage fuel t true
        pure (r.charge (10*n) n)) := by
  intro n
  induction n with
  | zero =>
    intro g fuel s _ _
    simp only [fwdTrace, pure_bind, Nat.mul_zero, Nat.zero_add]
    rw [show (do let r ← execute openingImage fuel s true; pure (r.charge 0 0)) =
      execute openingImage fuel s true from by
        conv => rhs; rw [← bind_pure (execute openingImage fuel s true)]
        apply bind_congr; intro r; cases r; simp [Execution.charge]]
  | succ n ih =>
    intro g fuel s le at_
    rw [show 3*(n+1)+fuel = 3+(3*n+fuel) by omega, fwd_step S T g _ s (by omega) at_ (by omega) (by omega)]
    simp only [fwdTrace, bind_assoc]
    apply bind_congr; intro y
    rw [ih (g+1) fuel _ (by omega) (fwd_next S T g s at_ y).1]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro t
    apply bind_congr; intro r
    rw [charge_merge, show 10 + 10*n = 10*(n+1) by omega, show 1 + n = n+1 by omega]

theorem inv_run (A D : Nat) (ab : A+25*42 ≤ 2^33) (db : D+20*42+5 ≤ 2^33) :
    ∀ n g fuel (s : MachineState), g+n ≤ 42 → InvAt A D g s →
      execute openingImage (3*n+fuel) s true = (do
        let t ← invTrace A D n g s
        let r ← execute openingImage fuel t true
        pure (r.charge (10*n) n)) := by
  intro n
  induction n with
  | zero =>
    intro g fuel s _ _
    simp only [invTrace, pure_bind, Nat.mul_zero, Nat.zero_add]
    rw [show (do let r ← execute openingImage fuel s true; pure (r.charge 0 0)) =
      execute openingImage fuel s true from by
        conv => rhs; rw [← bind_pure (execute openingImage fuel s true)]
        apply bind_congr; intro r; cases r; simp [Execution.charge]]
  | succ n ih =>
    intro g fuel s le at_
    rw [show 3*(n+1)+fuel = 3+(3*n+fuel) by omega, inv_step A D g _ s (by omega) at_ (by omega) (by omega)]
    simp only [invTrace, bind_assoc]
    apply bind_congr; intro y
    rw [ih (g+1) fuel _ (by omega) (inv_next A D g s at_ y).1]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro t
    apply bind_congr; intro r
    rw [charge_merge, show 10 + 10*n = 10*(n+1) by omega, show 1 + n = n+1 by omega]

theorem fwd_post (S T : Nat) : ∀ n g (s t : MachineState), FwdAt S T g s →
    t ∈ support (fwdTrace S T n g s) →
      FwdAt S T (g+n) t ∧ ∀ r, r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r := by
  intro n
  induction n with
  | zero =>
    intro g s t at_ hit
    simp only [fwdTrace, support_pure, Set.mem_singleton_iff] at hit
    subst t; exact ⟨at_, fun _ _ _ => rfl⟩
  | succ n ih =>
    intro g s t at_ hit
    simp only [fwdTrace, mem_support_bind_iff] at hit
    obtain ⟨y, _, rest⟩ := hit
    obtain ⟨next, keep⟩ := fwd_next S T g s at_ y
    obtain ⟨fin, keep'⟩ := ih (g+1) _ t next rest
    exact ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 n] using fin, fun r a b => (keep' r a b).trans (keep r a b)⟩

theorem inv_post (A D : Nat) : ∀ n g (s t : MachineState), InvAt A D g s →
    t ∈ support (invTrace A D n g s) →
      InvAt A D (g+n) t ∧ ∀ r, r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r := by
  intro n
  induction n with
  | zero =>
    intro g s t at_ hit
    simp only [invTrace, support_pure, Set.mem_singleton_iff] at hit
    subst t; exact ⟨at_, fun _ _ _ => rfl⟩
  | succ n ih =>
    intro g s t at_ hit
    simp only [invTrace, mem_support_bind_iff] at hit
    obtain ⟨y, _, rest⟩ := hit
    obtain ⟨next, keep⟩ := inv_next A D g s at_ y
    obtain ⟨fin, keep'⟩ := ih (g+1) _ t next rest
    exact ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 n] using fin, fun r a b => (keep' r a b).trans (keep r a b)⟩

/-! ### Fixed-oracle semantics -/

def fixedFwd (o : Oracle) (S T : Nat) : Nat → Nat → MachineState → MachineState
  | 0, _, s => s
  | n+1, g, s => fixedFwd o S T n (g+1)
      (fwdAdv (writeBits s (wordAddress (T+25*g)) (o.permutation (packBuffer (window (memoryView s) (S+46*g))))))

def fixedInv (o : Oracle) (A D : Nat) : Nat → Nat → MachineState → MachineState
  | 0, _, s => s
  | n+1, g, s => fixedInv o A D n (g+1)
      (invAdv (writeBits s (wordAddress (D+20*g)) (o.permutation.symm (packBuffer (window (memoryView s) (A+25*g))))))

theorem fwd_fixed (o : Oracle) (S T : Nat) : ∀ n g (s : MachineState),
    o.run (fwdTrace S T n g s) = pure (fixedFwd o S T n g s, n) := by
  intro n
  induction n with
  | zero => intro g s; exact oracle_run_pure ..
  | succ n ih =>
    intro g s
    rw [fwdTrace, oracle_run_public_bind]
    simp only [Oracle.answer]
    rw [ih]
    simp [fixedFwd, Nat.add_comm]
    rfl

theorem inv_fixed (o : Oracle) (A D : Nat) : ∀ n g (s : MachineState),
    o.run (invTrace A D n g s) = pure (fixedInv o A D n g s, n) := by
  intro n
  induction n with
  | zero => intro g s; exact oracle_run_pure ..
  | succ n ih =>
    intro g s
    rw [invTrace, oracle_run_public_bind]
    simp only [Oracle.answer]
    rw [ih]
    simp [fixedInv, Nat.add_comm]
    rfl

theorem fwd_mem (o : Oracle) (S T : Nat) (s0 : MachineState) (sep : S+46*42 ≤ T) (tb : T+25*42 ≤ 2^33) :
    ∀ n g (s : MachineState), g+n ≤ 42 →
      (∀ w < T, memoryView s w = memoryView s0 w) →
      (∀ h < g, window (memoryView s) (T+25*h) =
        (replyWords (o.permutation (packBuffer (window (memoryView s0) (S+46*h)))) : Words 25)) →
      (∀ w < T, memoryView (fixedFwd o S T n g s) w = memoryView s0 w) ∧
      (∀ h < g+n, window (memoryView (fixedFwd o S T n g s)) (T+25*h) =
        (replyWords (o.permutation (packBuffer (window (memoryView s0) (S+46*h)))) : Words 25)) := by
  intro n
  induction n with
  | zero => intro g s _ low done; exact ⟨low, done⟩
  | succ n ih =>
    intro g s le low done
    let y := o.permutation (packBuffer (window (memoryView s) (S+46*g)))
    let s' := fwdAdv (writeBits s (wordAddress (T+25*g)) y)
    have view : ∀ w < 2^33, memoryView s' w = writeWindow (memoryView s) (T+25*g) (replyWords y) w := by
      intro w big
      rw [view_of_mem (fwd_adv_regs _).2.2.1]
      exact permutation_write_memory s (T+25*g) w y (by omega) big
    have srcSame : window (memoryView s) (S+46*g) = (window (memoryView s0) (S+46*g) : Words 25) := by
      funext j; exact low _ (by have := j.isLt; omega)
    have low' : ∀ w < T, memoryView s' w = memoryView s0 w := by
      intro w hw
      rw [view w (by omega), writeWindow, dite_eq_right (by omega)]
      exact low w hw
    have done' : ∀ h < g+1, window (memoryView s') (T+25*h) =
        (replyWords (o.permutation (packBuffer (window (memoryView s0) (S+46*h)))) : Words 25) := by
      intro h hh
      funext j
      have jb := j.isLt
      by_cases last : h = g
      · subst h
        simp only [window]
        rw [view _ (by omega), writeWindow, dite_eq_left (by omega)]
        simp only [y, srcSame]
        congr 2
        first | omega | (apply Fin.ext; simp; omega)
      · have old := congrFun (done h (by omega)) j
        simp only [window] at old ⊢
        rw [view _ (by omega), writeWindow, dite_eq_right (by omega)]
        exact old
    have rest := ih (g+1) s' (by omega) low' done'
    simpa [fixedFwd, Nat.add_assoc, Nat.add_comm 1 n] using rest

theorem inv_mem (o : Oracle) (A D : Nat) (src : Nat → BitVec 1600) (s0 : MachineState)
    (sep : D+20*42+5 ≤ A) (ab : A+25*42 ≤ 2^33) :
    ∀ n g (s : MachineState), g+n ≤ 42 →
      (∀ w < D, memoryView s w = memoryView s0 w) →
      (∀ h, g ≤ h → h < 42 → window (memoryView s) (A+25*h) = (replyWords (o.permutation (src h)) : Words 25)) →
      (∀ h < g, ∀ m < 20, memoryView s (D+20*h+m) = (src h).extractLsb' (64*m) 64) →
      (∀ w < D, memoryView (fixedInv o A D n g s) w = memoryView s0 w) ∧
      (∀ h < g+n, ∀ m < 20, memoryView (fixedInv o A D n g s) (D+20*h+m) = (src h).extractLsb' (64*m) 64) := by
  intro n
  induction n with
  | zero => intro g s _ low _ done; exact ⟨low, done⟩
  | succ n ih =>
    intro g s le low pending done
    let y := o.permutation.symm (packBuffer (window (memoryView s) (A+25*g)))
    have answer : y = src g := by
      have rp := reply_pack' (o.permutation (src g))
      simp only [y, pending g le_rfl (by omega)]
      rw [rp]
      exact Equiv.symm_apply_apply _ _
    let s' := invAdv (writeBits s (wordAddress (D+20*g)) y)
    have view : ∀ w < 2^33, memoryView s' w = writeWindow (memoryView s) (D+20*g) (replyWords y) w := by
      intro w big
      rw [view_of_mem (inv_adv_regs _).2.2.1]
      exact permutation_write_memory s (D+20*g) w y (by omega) big
    have low' : ∀ w < D, memoryView s' w = memoryView s0 w := by
      intro w hw
      rw [view w (by omega), writeWindow, dite_eq_right (by omega)]
      exact low w hw
    have pending' : ∀ h, g+1 ≤ h → h < 42 →
        window (memoryView s') (A+25*h) = (replyWords (o.permutation (src h)) : Words 25) := by
      intro h lo hi
      funext j
      have jb := j.isLt
      have old := congrFun (pending h (by omega) hi) j
      simp only [window] at old ⊢
      rw [view _ (by omega), writeWindow, dite_eq_right (by omega)]
      exact old
    have done' : ∀ h < g+1, ∀ m < 20, memoryView s' (D+20*h+m) = (src h).extractLsb' (64*m) 64 := by
      intro h hh m hm
      by_cases last : h = g
      · subst h
        rw [view _ (by omega), writeWindow, dite_eq_left (by omega), answer]
        simp only [replyWords]
        congr 2
        omega
      · rw [view _ (by omega), writeWindow, dite_eq_right (by omega)]
        exact done h (by omega) m hm
    have rest := ih (g+1) s' (by omega) low' pending' done'
    simpa [fixedInv, Nat.add_assoc, Nat.add_comm 1 n] using rest

/-! ### The whole footer -/

/-- Word index of the first level-7 group (`pentaGroupBase 7 + 40` past the trapdoor). -/
def S7 : Nat := (trapdoorBase + pentaGroupBase 7 + 40) / 8
/-- Word index of the table start after `k` records. -/
def tableWord (k : Nat) : Nat := proofBase / 8 + 142*k
/-- Word index of the scratch area. -/
def scratchWord (k : Nat) : Nat := tableWord k + 1024

theorem s7_address : 8*S7 = trapdoorBase + pentaGroupBase 7 + 40 := by decide
theorem s7_value : S7 = 536871428 + (pentaGroupBase 7 + 40) / 8 := by decide
theorem s7_room : 8*(S7+46*43) ≤ proofBase := by decide

theorem s7_num : S7 = 729812996 := by decide

theorem s7_lt (k : Nat) : S7+46*43 ≤ tableWord k := by
  have pb : proofBase / 8 = 1350566924 := by decide
  unfold tableWord
  rw [s7_num, pb]
  omega

theorem s7_below (k : Nat) : S7+46*42 + 20 ≤ tableWord k + 20*42 := by
  have pb : proofBase / 8 = 1350566924 := by decide
  unfold tableWord
  rw [s7_num, pb]
  omega

def dispGe2 (s0 : MachineState) : MachineState :=
  let s1 := execInstrBr s0 footerJump
  let s2 := execInstrBr s1 (.SUB .x31 .x21 .x15)
  let s3 := execInstrBr s2 (.ADDI .x31 .x31 (-1136))
  let s4 := execInstrBr s3 (.BEQ .x31 .x0 8)
  execInstrBr s4 (.JAL .x0 1977672)

def headState (s0 : MachineState) : MachineState :=
  footHead.foldl execInstrBr (dispGe2 s0)

def k1Enter (s0 : MachineState) : MachineState :=
  let s1 := execInstrBr s0 footerJump
  let s2 := execInstrBr s1 (.SUB .x31 .x21 .x15)
  let s3 := execInstrBr s2 (.ADDI .x31 .x31 (-1136))
  let s4 := execInstrBr s3 (.BEQ .x31 .x0 8)
  ([.LUI .x11 376839, .ADD .x10 .x11 .x9, .ADDI .x12 .x21 0, .ADDI .x29 .x0 43] : List Instr).foldl execInstrBr s4

def k1WordStep (s : MachineState) : MachineState :=
  let t1 := execInstrBr s (.LD .x31 .x10 0)
  let t2 := execInstrBr t1 (.SD .x12 .x31 0)
  let t3 := execInstrBr t2 (.ADDI .x10 .x10 8)
  let t4 := execInstrBr t3 (.ADDI .x12 .x12 8)
  let t5 := execInstrBr t4 (.ADDI .x28 .x28 (-1))
  execInstrBr t5 (.BNE .x28 .x0 8172)

def iterState (f : MachineState → MachineState) : Nat → MachineState → MachineState
  | 0, s => s
  | n + 1, s => iterState f n (f s)

private theorem iterState_zero (f : MachineState → MachineState) (s : MachineState) :
    iterState f 0 s = s := rfl

private theorem iterState_succ (f : MachineState → MachineState) (n : Nat) (s : MachineState) :
    iterState f (n + 1) s = iterState f n (f s) := rfl

def k1WordLoop (n : Nat) (s : MachineState) : MachineState := iterState k1WordStep n s

def k1CellStep (s : MachineState) : MachineState :=
  let s1 := execInstrBr s (.ADDI .x28 .x0 20)
  let s2 := k1WordLoop 20 s1
  let t1 := execInstrBr s2 (.ADDI .x10 .x10 208)
  let t2 := execInstrBr t1 (.ADDI .x29 .x29 (-1))
  execInstrBr t2 (.BNE .x29 .x0 8156)

def k1CellLoop (n : Nat) (s : MachineState) : MachineState := iterState k1CellStep n s

def k1Exit (s : MachineState) : MachineState :=
  let m1 := execInstrBr s (.JAL .x0 1978832)
  ([.SUB .x11 .x12 .x15, .ADDI .x5 .x0 1, .ADDI .x10 .x0 0] : List Instr).foldl execInstrBr m1

def k1FooterState (s0 : MachineState) : MachineState :=
  k1Exit (k1CellLoop 43 (k1Enter s0))

def footerSteps (k : Nat) : Nat := if k = 1 then 5345 else 314
def footerCycles (k : Nat) : Nat := if k = 1 then 5345 else 902
def footerCalls (k : Nat) : Nat := if k = 1 then 0 else 84
def midState (t : MachineState) : MachineState := footMid.foldl execInstrBr t
def exitList : List Instr := [.ADDI .x12 .x12 160, .SUB .x11 .x12 .x15, .ADDI .x5 .x0 1, .ADDI .x10 .x0 0]
def lastState (u : MachineState) : MachineState := lastCode.foldl execInstrBr u
def exitState (u : MachineState) : MachineState := exitList.foldl execInstrBr (lastState u)

def lastPairs (n : Nat) : List Instr :=
  (List.range n).flatMap fun m => [.LD .x31 .x30 (BitVec.ofNat 12 (8*m)), .SD .x12 .x31 (BitVec.ofNat 12 (8*m))]

theorem last_pairs_succ (n : Nat) : lastPairs (n+1) =
    lastPairs n ++ [.LD .x31 .x30 (BitVec.ofNat 12 (8*n)), .SD .x12 .x31 (BitVec.ofNat 12 (8*n))] := by
  simp [lastPairs, List.range_succ, List.flatMap_append]

theorem last_pairs_length (n : Nat) : (lastPairs n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [last_pairs_succ, List.length_append, ih]; simp; omega

set_option maxRecDepth 100000 in
theorem last_codes : ∀ m < 20, program[791+2*m]? = some (.LD .x31 .x30 (BitVec.ofNat 12 (8*m))) ∧
    program[791+2*m+1]? = some (.SD .x12 .x31 (BitVec.ofNat 12 (8*m))) := by
  decide +kernel

/-- The last group: `n ≤ 20` doublewords from `x30 = Src` to `x12 = Dst`. -/
theorem last_copy (Src Dst : Nat) (sep : Src + 20 ≤ Dst) (db : Dst + 20 ≤ 2^33) :
    ∀ n ≤ 20, ∀ state : MachineState, state.pc = BitVec.ofNat 64 (4096+4*791) →
      state.getReg .x30 = wordAddress Src → state.getReg .x12 = wordAddress Dst →
      Runs state ((lastPairs n).foldl execInstrBr state) (2*n) (2*n) ∧
      ((lastPairs n).foldl execInstrBr state).pc = BitVec.ofNat 64 (4096+4*(791+2*n)) ∧
      (∀ r, r ≠ .x31 → ((lastPairs n).foldl execInstrBr state).getReg r = state.getReg r) ∧
      ∀ w < 2^33, memoryView ((lastPairs n).foldl execInstrBr state) w =
        if Dst ≤ w ∧ w < Dst + n then memoryView state (Src + (w - Dst)) else memoryView state w := by
  intro n
  induction n with
  | zero =>
    intro _ state pc _ _
    refine ⟨Runs.zero state, by simp [lastPairs]; exact pc, fun _ _ => rfl, fun w _ => ?_⟩
    rw [if_neg (by omega)]; rfl
  | succ n ih =>
    intro le state pc x30 x12
    obtain ⟨run, pcN, keepN, viewN⟩ := ih (by omega) state pc x30 x12
    have room : MEMORY_BYTES = 68719476736 := rfl
    obtain ⟨c1, c2⟩ := last_codes n (by omega)
    have offs : signExtend12 (BitVec.ofNat 12 (8*n)) = BitVec.ofNat 64 (8*n) := by
      have : ∀ m < 20, signExtend12 (BitVec.ofNat 12 (8*m)) = BitVec.ofNat 64 (8*m) := by decide
      exact this n (by omega)
    generalize hm : (lastPairs n).foldl execInstrBr state = mid at run pcN keepN viewN
    obtain ⟨r1, v1, k1, m1, p1⟩ := run_ld mid .x31 .x30 _ (791+2*n) c1 pcN (8*(Src+n))
      (by rw [keepN .x30 (by decide), x30, offs]; unfold wordAddress; rw [← BitVec.ofNat_add]; congr 1; omega)
      (by omega) (by omega) (by decide)
    generalize h1 : execInstrBr mid (.LD .x31 .x30 (BitVec.ofNat 12 (8*n))) = s1 at r1 v1 k1 m1 p1
    obtain ⟨r2, k2, v2, p2⟩ := run_sd s1 .x12 .x31 _ (791+2*n+1) c2 p1 (Dst+n)
      (by rw [k1 .x12 (by decide), keepN .x12 (by decide), x12, offs]; unfold wordAddress; rw [← BitVec.ofNat_add]
          congr 1; omega) (by omega)
    generalize h2 : execInstrBr s1 (.SD .x12 .x31 (BitVec.ofNat 12 (8*n))) = s2 at r2 k2 v2 p2
    have shape : (lastPairs (n+1)).foldl execInstrBr state = s2 := by
      rw [last_pairs_succ, List.foldl_append, hm]; simp [← h1, ← h2]
    rw [shape]
    refine ⟨(run.trans (r1.trans r2)).cast (by omega) (by omega), by rw [p2]; congr 1, fun r a => ?_, fun w hw => ?_⟩
    · rw [k2, k1 r a, keepN r a]
    · rw [v2 w (by omega)]
      by_cases here : w = Dst + n
      · rw [if_pos here, if_pos (by omega), v1, view_get, viewN _ (by omega), if_neg (by omega)]
        congr 1; omega
      · rw [if_neg here, view_of_mem m1, viewN w hw]
        by_cases inside : Dst ≤ w ∧ w < Dst + n
        · rw [if_pos inside, if_pos (by omega)]
        · rw [if_neg inside, if_neg (by omega)]


def footerTrace (k : Nat) (s0 : MachineState) : OracleComp World MachineState :=
  if k = 1 then pure (k1FooterState s0)
  else do
    let t ← fwdTrace S7 (scratchWord k) 42 0 (headState s0)
    let u ← invTrace (scratchWord k) (tableWord k) 42 0 (midState t)
    pure (exitState u)

private theorem exec_bne_eq (u : MachineState) (a b : Reg) (imm : BitVec 13) :
    execInstrBr u (.BNE a b imm) =
      if (u.getReg a != u.getReg b) then u.setPC (u.pc + signExtend13 imm) else u.setPC (u.pc + 4) := rfl

private theorem exec_beq_eq (u : MachineState) (a b : Reg) (imm : BitVec 13) :
    execInstrBr u (.BEQ a b imm) =
      if (u.getReg a == u.getReg b) then u.setPC (u.pc + signExtend13 imm) else u.setPC (u.pc + 4) := rfl

private theorem setPC_mem (u : MachineState) (pc : Word) : (u.setPC pc).mem = u.mem := by
  cases u; rfl

private theorem setPC_pc (u : MachineState) (pc : Word) : (u.setPC pc).pc = pc := by
  cases u; rfl

private theorem setReg_mem (u : MachineState) (r : Reg) (v : Word) : (u.setReg r v).mem = u.mem := by
  cases u; cases r <;> rfl

private theorem setMem_mem_congr {u v : MachineState} (h : u.mem = v.mem) (a val : Word) :
    (u.setMem a val).mem = (v.setMem a val).mem := by
  cases u; cases v; cases h; rfl

private theorem exec_sd_mem (u : MachineState) (r1 r2 : Reg) (imm : BitVec 12) :
    (execInstrBr u (.SD r1 r2 imm)).mem = (u.setMem (u.getReg r1 + signExtend12 imm) (u.getReg r2)).mem := by
  cases u; rfl

private theorem exec_ld_mem (u : MachineState) (rd r1 : Reg) (imm : BitVec 12) :
    (execInstrBr u (.LD rd r1 imm)).mem = u.mem := by
  simp only [execInstrBr, setPC_mem, setReg_mem]

private theorem exec_ld_reg_eq (u : MachineState) (rd r1 : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr u (.LD rd r1 imm)).getReg rd = u.getMem (u.getReg r1 + signExtend12 imm) := by
  simp [execInstrBr, h]

private theorem exec_ld_reg_ne (u : MachineState) (rd r1 r : Reg) (imm : BitVec 12) (h : r ≠ rd) :
    (execInstrBr u (.LD rd r1 imm)).getReg r = u.getReg r := by
  simp [execInstrBr, Ne.symm h]

private theorem getReg_setMem' (u : MachineState) (a v : Word) (r : Reg) :
    (u.setMem a v).getReg r = u.getReg r := by cases u; rfl

private theorem exec_sd_reg (u : MachineState) (r1 r2 r : Reg) (imm : BitVec 12) :
    (execInstrBr u (.SD r1 r2 imm)).getReg r = u.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC]
  exact getReg_setMem' ..

private theorem exec_addi_reg_eq (u : MachineState) (rd r1 : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr u (.ADDI rd r1 imm)).getReg rd = u.getReg r1 + signExtend12 imm := by
  simp [execInstrBr, h]

private theorem exec_addi_reg_ne (u : MachineState) (rd r1 r : Reg) (imm : BitVec 12) (h : r ≠ rd) :
    (execInstrBr u (.ADDI rd r1 imm)).getReg r = u.getReg r := by
  simp [execInstrBr, Ne.symm h]

private theorem word_access_valid (word : Nat) (bounded : word < 2 ^ 33) :
    accessValid (wordAddress word) 8 = true := by
  have w := word_address_value (word := word) (by omega)
  simp [accessValid, rangeValid, w, MEMORY_BYTES]
  omega

private theorem exec_bne_reg (u : MachineState) (a b : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr u (.BNE a b imm)).getReg r = u.getReg r := by
  rw [exec_bne_eq]; split <;> exact MachineState.getReg_setPC ..

private theorem exec_bne_mem (u : MachineState) (a b : Reg) (imm : BitVec 13) :
    (execInstrBr u (.BNE a b imm)).mem = u.mem := by
  rw [exec_bne_eq]; split <;> exact setPC_mem ..

private theorem exec_jal_x0_eq (u : MachineState) (imm : BitVec 21) :
    execInstrBr u (.JAL .x0 imm) = (u.setReg .x0 (u.pc + 4)).setPC (u.pc + signExtend21 imm) := rfl

private theorem exec_jal_x0_pc (u : MachineState) (imm : BitVec 21) :
    (execInstrBr u (.JAL .x0 imm)).pc = u.pc + signExtend21 imm := rfl

private theorem exec_jal_x0_mem (u : MachineState) (imm : BitVec 21) :
    (execInstrBr u (.JAL .x0 imm)).mem = u.mem := by cases u; rfl

private theorem exec_jal_x0_reg (u : MachineState) (imm : BitVec 21) (r : Reg) :
    (execInstrBr u (.JAL .x0 imm)).getReg r = u.getReg r := by cases r <;> rfl

private theorem exec_sub_pc (u : MachineState) (rd r1 r2 : Reg) :
    (execInstrBr u (.SUB rd r1 r2)).pc = u.pc + 4 := rfl

private theorem exec_sub_mem (u : MachineState) (rd r1 r2 : Reg) :
    (execInstrBr u (.SUB rd r1 r2)).mem = u.mem := by cases u; cases rd <;> rfl

private theorem exec_addi_pc (u : MachineState) (rd r1 : Reg) (imm : BitVec 12) :
    (execInstrBr u (.ADDI rd r1 imm)).pc = u.pc + 4 := rfl

private theorem exec_addi_mem (u : MachineState) (rd r1 : Reg) (imm : BitVec 12) :
    (execInstrBr u (.ADDI rd r1 imm)).mem = u.mem := by cases u; cases rd <;> rfl

private theorem exec_ld_pc (u : MachineState) (rd r1 : Reg) (imm : BitVec 12) :
    (execInstrBr u (.LD rd r1 imm)).pc = u.pc + 4 := rfl

private theorem exec_sd_pc (u : MachineState) (r1 r2 : Reg) (imm : BitVec 12) :
    (execInstrBr u (.SD r1 r2 imm)).pc = u.pc + 4 := rfl

private theorem disp_diff (k : Nat) (hk : k ≤ 2^24) :
    (wordAddress (tableWord k) - BitVec.ofNat 64 proofBase) + signExtend12 (-1136) = 0#64 ↔ k = 1 := by
  have pb : proofBase = 10804535392 := rfl
  have e : wordAddress (tableWord k) - BitVec.ofNat 64 proofBase = BitVec.ofNat 64 (1136 * k) := by
    unfold wordAddress tableWord
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e]
  have s : signExtend12 (-1136 : BitVec 12) = -(BitVec.ofNat 64 1136) := by
    apply BitVec.eq_of_toNat_eq; simp [signExtend12]
  rw [s, BitVec.add_neg_eq_sub]
  constructor
  · intro h
    have eq : BitVec.ofNat 64 (1136 * k) = BitVec.ofNat 64 1136 := by
      have := congrArg (· + BitVec.ofNat 64 1136) h
      simpa [BitVec.sub_add_cancel] using this
    have hv := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1136 * k < 2^64)] at hv
    omega
  · intro h; subst h; decide

private theorem k1_step_unit (idx : Nat) (op : Instr) (code : program[idx]? = some op)
    (s : MachineState) (pc : s.pc = BitVec.ofNat 64 (4096+4*idx))
    (step : ordinaryStep s (.base op) = some (execInstrBr s op)) (cost : instructionCycles (.base op) = 1) :
    Runs s (execInstrBr s op) 1 1 := by
  intro fuel coins
  rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ _ (fetch_program s idx op code pc) step, cost]

theorem disp_ge2_facts (k : Nat) (hk : k ≤ 2^24) (ne1 : k ≠ 1) (s0 : MachineState)
    (pc : s0.pc = BitVec.ofNat 64 (4096+4*106))
    (to_ : s0.getReg .x21 = wordAddress (tableWord k))
    (begin : s0.getReg .x15 = BitVec.ofNat 64 proofBase) :
    Runs s0 (dispGe2 s0) 5 5 ∧ (dispGe2 s0).pc = BitVec.ofNat 64 (4096+4*527) ∧
    (dispGe2 s0).mem = s0.mem ∧ ∀ r, r ≠ .x31 → (dispGe2 s0).getReg r = s0.getReg r := by
  let s1 := execInstrBr s0 footerJump
  let s2 := execInstrBr s1 (.SUB .x31 .x21 .x15)
  let s3 := execInstrBr s2 (.ADDI .x31 .x31 (-1136))
  let s4 := execInstrBr s3 (.BEQ .x31 .x0 8)
  have p1 : s1.pc = BitVec.ofNat 64 (4096+4*30394) := by
    rw [show s1 = execInstrBr s0 (.JAL .x0 121152) from rfl, exec_jal_x0_pc, pc]
    apply BitVec.eq_of_toNat_eq; simp [signExtend21]
  have p2 : s2.pc = BitVec.ofNat 64 (4096+4*30395) := by
    rw [show s2 = execInstrBr s1 (.SUB .x31 .x21 .x15) from rfl, exec_sub_pc, p1]; decide
  have p3 : s3.pc = BitVec.ofNat 64 (4096+4*30396) := by
    rw [show s3 = execInstrBr s2 (.ADDI .x31 .x31 (-1136)) from rfl, exec_addi_pc, p2]; decide
  have r31 : s3.getReg .x31 ≠ 0#64 := by
    have v : s3.getReg .x31 = (wordAddress (tableWord k) - BitVec.ofNat 64 proofBase) + signExtend12 (-1136) := by
      simp [s3, s2, s1, footerJump, execInstrBr, to_, begin]
    rw [v]; exact mt (disp_diff k hk).mp ne1
  have eqf : (s3.getReg .x31 == 0#64) = false := beq_false_of_ne r31
  have h4 : s4 = s3.setPC (s3.pc + 4) := by
    rw [show s4 = execInstrBr s3 (.BEQ .x31 .x0 8) from rfl, exec_beq_eq, show s3.getReg .x0 = 0#64 from rfl, eqf]; rfl
  have p4 : s4.pc = BitVec.ofNat 64 (4096+4*30397) := by
    rw [h4]; change s3.pc + 4 = _; rw [p3]; decide
  have hdisp : dispGe2 s0 = execInstrBr s4 (.JAL .x0 1977672) := rfl
  have p5 : (dispGe2 s0).pc = BitVec.ofNat 64 (4096+4*527) := by
    rw [hdisp, exec_jal_x0_pc, p4]; apply BitVec.eq_of_toNat_eq; simp [signExtend21]
  have r1 := k1_step_unit 106 footerJump jump_code s0 pc rfl rfl
  have r2 := k1_step_unit 30394 (.SUB .x31 .x21 .x15) (k1_code 30394 0 rfl (by decide) (.SUB .x31 .x21 .x15) rfl) s1 p1 rfl rfl
  have r3 := k1_step_unit 30395 (.ADDI .x31 .x31 (-1136)) (k1_code 30395 1 rfl (by decide) (.ADDI .x31 .x31 (-1136)) rfl) s2 p2 rfl rfl
  have r4 := k1_step_unit 30396 (.BEQ .x31 .x0 8) (k1_code 30396 2 rfl (by decide) (.BEQ .x31 .x0 8) rfl) s3 p3 rfl rfl
  have r5 := k1_step_unit 30397 (.JAL .x0 1977672) (k1_code 30397 3 rfl (by decide) (.JAL .x0 1977672) rfl) s4 p4 rfl rfl
  refine ⟨(((r1.trans r2).trans r3).trans r4).trans r5, p5, ?_, ?_⟩
  · rw [hdisp, exec_jal_x0_mem, h4, setPC_mem]
    rw [show s3 = execInstrBr s2 (.ADDI .x31 .x31 (-1136)) from rfl, exec_addi_mem,
      show s2 = execInstrBr s1 (.SUB .x31 .x21 .x15) from rfl, exec_sub_mem,
      show s1 = execInstrBr s0 (.JAL .x0 121152) from rfl, exec_jal_x0_mem]
  · intro r hr
    rw [hdisp, exec_jal_x0_reg, h4]; simp [s3, s2, s1, footerJump, execInstrBr, Ne.symm hr]

private theorem k1_word_loop_facts (Src Dst : Nat) (sep : Src + 20 ≤ Dst) (db : Dst + 20 ≤ 2^33) :
    ∀ n j (s : MachineState), j + n = 20 → 0 < n →
      s.pc = BitVec.ofNat 64 (4096+4*30403) →
      s.getReg .x10 = wordAddress (Src + j) →
      s.getReg .x12 = wordAddress (Dst + j) →
      s.getReg .x28 = BitVec.ofNat 64 n →
      Runs s (k1WordLoop n s) (6*n) (6*n) ∧
      (k1WordLoop n s).pc = BitVec.ofNat 64 (4096+4*30409) ∧
      (k1WordLoop n s).getReg .x10 = wordAddress (Src + 20) ∧
      (k1WordLoop n s).getReg .x12 = wordAddress (Dst + 20) ∧
      (∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x31 → (k1WordLoop n s).getReg r = s.getReg r) ∧
      (∀ w < 2^33, memoryView (k1WordLoop n s) w =
        if Dst + j ≤ w ∧ w < Dst + 20 then memoryView s (Src + (w - Dst)) else memoryView s w) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h0; omega
  | succ n ih =>
    intro j s hjn _ pc r10 r12 r28
    let t1 := execInstrBr s (.LD .x31 .x10 0)
    have ht1 : t1 = execInstrBr s (.LD .x31 .x10 0) := rfl
    let t2 := execInstrBr t1 (.SD .x12 .x31 0)
    have ht2 : t2 = execInstrBr t1 (.SD .x12 .x31 0) := rfl
    let t3 := execInstrBr t2 (.ADDI .x10 .x10 8)
    have ht3 : t3 = execInstrBr t2 (.ADDI .x10 .x10 8) := rfl
    let t4 := execInstrBr t3 (.ADDI .x12 .x12 8)
    have ht4 : t4 = execInstrBr t3 (.ADDI .x12 .x12 8) := rfl
    let t5 := execInstrBr t4 (.ADDI .x28 .x28 (-1))
    have ht5 : t5 = execInstrBr t4 (.ADDI .x28 .x28 (-1)) := rfl
    let t6 := execInstrBr t5 (.BNE .x28 .x0 8172)
    have ht6eq : t6 = execInstrBr t5 (.BNE .x28 .x0 8172) := rfl
    have ht6 : t6 = k1WordStep s := rfl
    clear_value t1 t2 t3 t4 t5 t6
    have aSrc : accessValid (s.getReg .x10 + signExtend12 0) 8 = true := by
      rw [r10, show signExtend12 0 = 0#64 by decide, BitVec.add_zero]
      exact word_access_valid (Src + j) (by omega)
    have ht1_12 : t1.getReg .x12 = wordAddress (Dst + j) := by
      rw [ht1]; exact (exec_ld_reg_ne s .x31 .x10 .x12 0 (by decide)).trans r12
    have aDst : accessValid (t1.getReg .x12 + signExtend12 0) 8 = true := by
      rw [ht1_12, show signExtend12 0 = 0#64 by decide, BitVec.add_zero]
      exact word_access_valid (Dst + j) (by omega)
    have p1 : t1.pc = BitVec.ofNat 64 (4096+4*30404) := by rw [ht1, exec_ld_pc, pc]; decide
    have p2 : t2.pc = BitVec.ofNat 64 (4096+4*30405) := by rw [ht2, exec_sd_pc, p1]; decide
    have p3 : t3.pc = BitVec.ofNat 64 (4096+4*30406) := by rw [ht3, exec_addi_pc, p2]; decide
    have p4 : t4.pc = BitVec.ofNat 64 (4096+4*30407) := by rw [ht4, exec_addi_pc, p3]; decide
    have p5 : t5.pc = BitVec.ofNat 64 (4096+4*30408) := by rw [ht5, exec_addi_pc, p4]; decide
    have run1 : Runs s t6 6 6 := by
      have s1 : Runs s t1 1 1 := ht1.symm ▸ k1_step_unit 30403 (.LD .x31 .x10 0) (k1_code 30403 9 rfl (by decide) (.LD .x31 .x10 0) rfl) s pc (straight_step s (.LD .x31 .x10 0) rfl aSrc) rfl
      have s2 : Runs t1 t2 1 1 := ht2.symm ▸ k1_step_unit 30404 (.SD .x12 .x31 0) (k1_code 30404 10 rfl (by decide) (.SD .x12 .x31 0) rfl) t1 p1 (straight_step t1 (.SD .x12 .x31 0) rfl aDst) rfl
      have s3 : Runs t2 t3 1 1 := ht3.symm ▸ k1_step_unit 30405 (.ADDI .x10 .x10 8) (k1_code 30405 11 rfl (by decide) (.ADDI .x10 .x10 8) rfl) t2 p2 rfl rfl
      have s4 : Runs t3 t4 1 1 := ht4.symm ▸ k1_step_unit 30406 (.ADDI .x12 .x12 8) (k1_code 30406 12 rfl (by decide) (.ADDI .x12 .x12 8) rfl) t3 p3 rfl rfl
      have s5 : Runs t4 t5 1 1 := ht5.symm ▸ k1_step_unit 30407 (.ADDI .x28 .x28 (-1)) (k1_code 30407 13 rfl (by decide) (.ADDI .x28 .x28 (-1)) rfl) t4 p4 rfl rfl
      have s6 : Runs t5 t6 1 1 := ht6eq.symm ▸ k1_step_unit 30408 (.BNE .x28 .x0 8172) (k1_code 30408 14 rfl (by decide) (.BNE .x28 .x0 8172) rfl) t5 p5 rfl rfl
      exact ((((s1.trans s2).trans s3).trans s4).trans s5).trans s6
    have t5_x28 : t5.getReg .x28 = BitVec.ofNat 64 n := by
      have : t5.getReg .x28 = BitVec.ofNat 64 (n + 1) + signExtend12 (-1) := by
        rw [ht5, exec_addi_reg_eq _ _ _ _ (by decide), ht4, exec_addi_reg_ne _ _ _ _ _ (by decide),
          ht3, exec_addi_reg_ne _ _ _ _ _ (by decide), ht2, exec_sd_reg, ht1, exec_ld_reg_ne _ _ _ _ _ (by decide), r28]
      rw [this, show signExtend12 (-1 : BitVec 12) = BitVec.ofNat 64 (2^64 - 1) by apply BitVec.eq_of_toNat_eq; simp [signExtend12], ← BitVec.ofNat_add]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    have t6_x10 : t6.getReg .x10 = wordAddress (Src + (j + 1)) := by
      rw [ht6eq, exec_bne_reg, ht5, exec_addi_reg_ne _ _ _ _ _ (by decide),
        ht4, exec_addi_reg_ne _ _ _ _ _ (by decide), ht3, exec_addi_reg_eq _ _ _ _ (by decide),
        ht2, exec_sd_reg, ht1, exec_ld_reg_ne _ _ _ _ _ (by decide), r10,
        show signExtend12 8 = wordAddress 1 by decide, ← wordAddress_add]; congr 1
    have t6_x12 : t6.getReg .x12 = wordAddress (Dst + (j + 1)) := by
      rw [ht6eq, exec_bne_reg, ht5, exec_addi_reg_ne _ _ _ _ _ (by decide),
        ht4, exec_addi_reg_eq _ _ _ _ (by decide), ht3, exec_addi_reg_ne _ _ _ _ _ (by decide),
        ht2, exec_sd_reg, ht1_12, show signExtend12 8 = wordAddress 1 by decide, ← wordAddress_add]; congr 1
    have t6_x28 : t6.getReg .x28 = BitVec.ofNat 64 n := by
      rw [ht6eq, exec_bne_reg, t5_x28]
    have t6_keep : ∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x31 → t6.getReg r = s.getReg r := by
      intro r h10 h12 h28 h31
      rw [ht6eq, exec_bne_reg, ht5, exec_addi_reg_ne _ _ _ _ _ h28, ht4, exec_addi_reg_ne _ _ _ _ _ h12,
        ht3, exec_addi_reg_ne _ _ _ _ _ h10, ht2, exec_sd_reg, ht1, exec_ld_reg_ne _ _ _ _ _ h31]
    have t6_view : ∀ w < 2^33, memoryView t6 w = if w = Dst + j then memoryView s (Src + j) else memoryView s w := by
      intro w hw
      have m6 : t6.mem = t5.mem := by rw [ht6eq]; exact exec_bne_mem t5 .x28 .x0 8172
      have m5 : t5.mem = t2.mem := by
        rw [ht5, exec_addi_mem, ht4, exec_addi_mem, ht3, exec_addi_mem]
      have ht1m : t1.mem = s.mem := by rw [ht1]; exact exec_ld_mem s .x31 .x10 0
      have ht1_31 : t1.getReg .x31 = memoryView s (Src + j) := by
        rw [ht1, exec_ld_reg_eq s .x31 .x10 0 (by decide), r10, show signExtend12 0 = 0#64 by decide, BitVec.add_zero]; rfl
      have m2 : t2.mem = (s.setMem (wordAddress (Dst + j)) (memoryView s (Src + j))).mem := by
        rw [ht2, exec_sd_mem, ht1_12, ht1_31, show signExtend12 0 = 0#64 by decide, BitVec.add_zero]
        exact setMem_mem_congr ht1m _ _
      have mall : t6.mem = (s.setMem (wordAddress (Dst + j)) (memoryView s (Src + j))).mem :=
        m6.trans (m5.trans m2)
      rw [view_of_mem mall]
      exact memory_at_store (by omega) (by omega)
    cases n with
    | zero =>
      have p6 : t6.pc = BitVec.ofNat 64 (4096+4*30409) := by
        have bf : (t5.getReg .x28 != 0#64) = false := by rw [t5_x28]; decide
        have h6 : t6 = t5.setPC (t5.pc + 4) := by
          rw [ht6eq, exec_bne_eq, show t5.getReg .x0 = 0#64 from rfl, bf]; rfl
        rw [h6, setPC_pc, p5]; decide
      have body :
          Runs s t6 (6 * 1) (6 * 1) ∧ t6.pc = BitVec.ofNat 64 (4096+4*30409) ∧
          t6.getReg .x10 = wordAddress (Src + 20) ∧ t6.getReg .x12 = wordAddress (Dst + 20) ∧
          (∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x31 → t6.getReg r = s.getReg r) ∧
          (∀ w < 2^33, memoryView t6 w =
            if Dst + j ≤ w ∧ w < Dst + 20 then memoryView s (Src + (w - Dst)) else memoryView s w) := by
        refine ⟨run1, p6, by simpa [show j + 1 = 20 by omega] using t6_x10,
          by simpa [show j + 1 = 20 by omega] using t6_x12, t6_keep, fun w hw => ?_⟩
        rw [t6_view w hw]
        by_cases h : w = Dst + j
        · subst h; rw [if_pos rfl, if_pos (by omega)]; congr 1; omega
        · rw [if_neg h, if_neg (by omega)]
      have stepEq : t6 = k1WordLoop 1 s :=
        ht6.trans ((iterState_zero k1WordStep (k1WordStep s)).symm.trans (iterState_succ k1WordStep 0 s).symm)
      exact Eq.ndrec (motive := fun x =>
          Runs s x (6 * 1) (6 * 1) ∧ x.pc = BitVec.ofNat 64 (4096+4*30409) ∧
          x.getReg .x10 = wordAddress (Src + 20) ∧ x.getReg .x12 = wordAddress (Dst + 20) ∧
          (∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x31 → x.getReg r = s.getReg r) ∧
          (∀ w < 2^33, memoryView x w =
            if Dst + j ≤ w ∧ w < Dst + 20 then memoryView s (Src + (w - Dst)) else memoryView s w))
        body stepEq
    | succ m =>
      have p6 : t6.pc = BitVec.ofNat 64 (4096+4*30403) := by
        have bt : (t5.getReg .x28 != 0#64) = true := by
          rw [t5_x28]; apply bne_iff_ne.mpr; intro eq
          have hv := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat] at hv; omega
        have h6 : t6 = t5.setPC (t5.pc + signExtend13 8172) := by
          rw [ht6eq, exec_bne_eq, show t5.getReg .x0 = 0#64 from rfl, bt]; rfl
        rw [h6, setPC_pc, p5]; apply BitVec.eq_of_toNat_eq; simp [signExtend13]
      obtain ⟨rTail, pcTail, x10Tail, x12Tail, keepTail, viewTail⟩ :=
        ih (j + 1) t6 (by omega) (by omega) p6 t6_x10 t6_x12 t6_x28
      have body :
          Runs s (k1WordLoop (m + 1) t6) (6 * (m + 1 + 1)) (6 * (m + 1 + 1)) ∧
          (k1WordLoop (m + 1) t6).pc = BitVec.ofNat 64 (4096+4*30409) ∧
          (k1WordLoop (m + 1) t6).getReg .x10 = wordAddress (Src + 20) ∧
          (k1WordLoop (m + 1) t6).getReg .x12 = wordAddress (Dst + 20) ∧
          (∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x31 → (k1WordLoop (m + 1) t6).getReg r = s.getReg r) ∧
          (∀ w < 2^33, memoryView (k1WordLoop (m + 1) t6) w =
            if Dst + j ≤ w ∧ w < Dst + 20 then memoryView s (Src + (w - Dst)) else memoryView s w) := by
        refine ⟨(run1.trans rTail).cast (by omega) (by omega), pcTail, x10Tail, x12Tail,
          fun r h10 h12 h28 h31 => (keepTail r h10 h12 h28 h31).trans (t6_keep r h10 h12 h28 h31), fun w hw => ?_⟩
        rw [viewTail w hw]
        by_cases inTail : Dst + (j + 1) ≤ w ∧ w < Dst + 20
        · rw [if_pos inTail, if_pos (by omega), t6_view _ (by omega), if_neg (by omega)]
        · rw [if_neg inTail, t6_view w hw]
          by_cases here : w = Dst + j
          · rw [if_pos here, if_pos (by omega)]; congr 1; omega
          · rw [if_neg here, if_neg (by omega)]
      have stepEq : k1WordLoop (m + 1) t6 = k1WordLoop (m + 1 + 1) s :=
        (congrArg (iterState k1WordStep (m + 1)) ht6).trans (iterState_succ k1WordStep (m + 1) s).symm
      exact Eq.ndrec (motive := fun x =>
          Runs s x (6 * (m + 1 + 1)) (6 * (m + 1 + 1)) ∧
          x.pc = BitVec.ofNat 64 (4096+4*30409) ∧
          x.getReg .x10 = wordAddress (Src + 20) ∧
          x.getReg .x12 = wordAddress (Dst + 20) ∧
          (∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x31 → x.getReg r = s.getReg r) ∧
          (∀ w < 2^33, memoryView x w =
            if Dst + j ≤ w ∧ w < Dst + 20 then memoryView s (Src + (w - Dst)) else memoryView s w))
        body stepEq

private theorem k1_cell_loop_facts :
    ∀ n h (s : MachineState), h + n = 43 → 0 < n →
      s.pc = BitVec.ofNat 64 (4096+4*30402) →
      s.getReg .x10 = wordAddress (S7 + 46 * h) →
      s.getReg .x12 = wordAddress (tableWord 1 + 20 * h) →
      s.getReg .x29 = BitVec.ofNat 64 n →
      Runs s (k1CellLoop n s) (124*n) (124*n) ∧
      (k1CellLoop n s).pc = BitVec.ofNat 64 (4096+4*30412) ∧
      (k1CellLoop n s).getReg .x12 = wordAddress (tableWord 1 + 20 * 43) ∧
      (∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → (k1CellLoop n s).getReg r = s.getReg r) ∧
      (∀ w < 2^33, memoryView (k1CellLoop n s) w =
        if tableWord 1 + 20 * h ≤ w ∧ w < tableWord 1 + 20 * 43 then
          let off := w - tableWord 1
          memoryView s (S7 + 46 * (off / 20) + off % 20)
        else memoryView s w) := by
  intro n
  have hS7 := s7_num
  have hPb : proofBase / 8 = 1350566924 := by decide
  induction n with
  | zero => intro _ _ _ _ h0; omega
  | succ n ih =>
    intro h s hhn _ pc r10 r12 r29
    have sep : (S7 + 46 * h) + 20 ≤ tableWord 1 + 20 * h := by unfold tableWord; omega
    have db : (tableWord 1 + 20 * h) + 20 ≤ 2^33 := by unfold tableWord; omega
    let s1 := execInstrBr s (.ADDI .x28 .x0 20)
    have hs1 : s1 = execInstrBr s (.ADDI .x28 .x0 20) := rfl
    let s2 := k1WordLoop 20 s1
    have hs2 : s2 = k1WordLoop 20 s1 := rfl
    let t1 := execInstrBr s2 (.ADDI .x10 .x10 208)
    have ht1 : t1 = execInstrBr s2 (.ADDI .x10 .x10 208) := rfl
    let t2 := execInstrBr t1 (.ADDI .x29 .x29 (-1))
    have ht2 : t2 = execInstrBr t1 (.ADDI .x29 .x29 (-1)) := rfl
    let t3 := execInstrBr t2 (.BNE .x29 .x0 8156)
    have ht3eq : t3 = execInstrBr t2 (.BNE .x29 .x0 8156) := rfl
    have ht3 : t3 = k1CellStep s := rfl
    clear_value s1 s2 t1 t2 t3
    have p1 : s1.pc = BitVec.ofNat 64 (4096+4*30403) := by rw [hs1, exec_addi_pc, pc]; decide
    have r1_10 : s1.getReg .x10 = wordAddress (S7 + 46 * h + 0) := by
      rw [hs1, exec_addi_reg_ne _ _ _ _ _ (by decide), r10, Nat.add_zero]
    have r1_12 : s1.getReg .x12 = wordAddress (tableWord 1 + 20 * h + 0) := by
      rw [hs1, exec_addi_reg_ne _ _ _ _ _ (by decide), r12, Nat.add_zero]
    have r1_28 : s1.getReg .x28 = BitVec.ofNat 64 20 := by
      rw [hs1, exec_addi_reg_eq _ _ _ _ (by decide), show s.getReg .x0 = 0#64 from rfl, BitVec.zero_add]; decide
    have run0 : Runs s s1 1 1 := hs1.symm ▸ k1_step_unit 30402 (.ADDI .x28 .x0 20) (k1_code 30402 8 rfl (by decide) (.ADDI .x28 .x0 20) rfl) s pc rfl rfl
    obtain ⟨runW, pcW, x10W, x12W, keepW, viewW⟩ :=
      k1_word_loop_facts (S7 + 46 * h) (tableWord 1 + 20 * h) sep db 20 0 s1 rfl (by decide) p1 r1_10 r1_12 r1_28
    rw [← hs2] at runW pcW x10W x12W keepW viewW
    have pt1 : t1.pc = BitVec.ofNat 64 (4096+4*30410) := by rw [ht1, exec_addi_pc, pcW]; decide
    have pt2 : t2.pc = BitVec.ofNat 64 (4096+4*30411) := by rw [ht2, exec_addi_pc, pt1]; decide
    have runT : Runs s2 t3 3 3 := by
      have u1 : Runs s2 t1 1 1 := ht1.symm ▸ k1_step_unit 30409 (.ADDI .x10 .x10 208) (k1_code 30409 15 rfl (by decide) (.ADDI .x10 .x10 208) rfl) s2 pcW rfl rfl
      have u2 : Runs t1 t2 1 1 := ht2.symm ▸ k1_step_unit 30410 (.ADDI .x29 .x29 (-1)) (k1_code 30410 16 rfl (by decide) (.ADDI .x29 .x29 (-1)) rfl) t1 pt1 rfl rfl
      have u3 : Runs t2 t3 1 1 := ht3eq.symm ▸ k1_step_unit 30411 (.BNE .x29 .x0 8156) (k1_code 30411 17 rfl (by decide) (.BNE .x29 .x0 8156) rfl) t2 pt2 rfl rfl
      exact (u1.trans u2).trans u3
    have runCell : Runs s t3 124 124 := ((run0.trans runW).trans runT).cast (by omega) (by omega)
    have t2_x29 : t2.getReg .x29 = BitVec.ofNat 64 n := by
      have r29W : s2.getReg .x29 = BitVec.ofNat 64 (n + 1) :=
        (keepW .x29 (by decide) (by decide) (by decide) (by decide)).trans (by rw [hs1, exec_addi_reg_ne _ _ _ _ _ (by decide), r29])
      have : t2.getReg .x29 = BitVec.ofNat 64 (n + 1) + signExtend12 (-1) := by
        rw [ht2, exec_addi_reg_eq _ _ _ _ (by decide), ht1, exec_addi_reg_ne _ _ _ _ _ (by decide), r29W]
      rw [this, show signExtend12 (-1 : BitVec 12) = BitVec.ofNat 64 (2^64 - 1) by apply BitVec.eq_of_toNat_eq; simp [signExtend12], ← BitVec.ofNat_add]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    have t3_x10 : t3.getReg .x10 = wordAddress (S7 + 46 * (h + 1)) := by
      rw [ht3eq, exec_bne_reg, ht2, exec_addi_reg_ne _ _ _ _ _ (by decide), ht1, exec_addi_reg_eq _ _ _ _ (by decide),
        x10W, show signExtend12 208 = wordAddress 26 by decide, ← wordAddress_add]; congr 1
    have t3_x12 : t3.getReg .x12 = wordAddress (tableWord 1 + 20 * (h + 1)) := by
      rw [ht3eq, exec_bne_reg, ht2, exec_addi_reg_ne _ _ _ _ _ (by decide), ht1, exec_addi_reg_ne _ _ _ _ _ (by decide), x12W]; congr 1
    have t3_x29 : t3.getReg .x29 = BitVec.ofNat 64 n := by rw [ht3eq, exec_bne_reg, t2_x29]
    have t3_keep : ∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → t3.getReg r = s.getReg r := by
      intro r h10 h12 h28 h29 h31
      rw [ht3eq, exec_bne_reg, ht2, exec_addi_reg_ne _ _ _ _ _ h29, ht1, exec_addi_reg_ne _ _ _ _ _ h10,
        keepW r h10 h12 h28 h31, hs1, exec_addi_reg_ne _ _ _ _ _ h28]
    have t3_view : ∀ w < 2^33, memoryView t3 w =
        if tableWord 1 + 20 * h ≤ w ∧ w < tableWord 1 + 20 * (h + 1) then
          memoryView s (S7 + 46 * h + (w - (tableWord 1 + 20 * h)))
        else memoryView s w := by
      intro w hw
      have mt3 : t3.mem = s2.mem := by rw [ht3eq, exec_bne_mem, ht2, exec_addi_mem, ht1, exec_addi_mem]
      have ms1 : s1.mem = s.mem := by rw [hs1, exec_addi_mem]
      rw [view_of_mem mt3, viewW w hw, view_of_mem ms1]
      simp only [Nat.add_zero, show tableWord 1 + 20 * h + 20 = tableWord 1 + 20 * (h + 1) by omega]
    cases n with
    | zero =>
      have pt3 : t3.pc = BitVec.ofNat 64 (4096+4*30412) := by
        have bf : (t2.getReg .x29 != 0#64) = false := by rw [t2_x29]; decide
        have h3 : t3 = t2.setPC (t2.pc + 4) := by
          rw [ht3eq, exec_bne_eq, show t2.getReg .x0 = 0#64 from rfl, bf]; rfl
        rw [h3, setPC_pc, pt2]; decide
      have body :
          Runs s t3 (124 * 1) (124 * 1) ∧ t3.pc = BitVec.ofNat 64 (4096+4*30412) ∧
          t3.getReg .x12 = wordAddress (tableWord 1 + 20 * 43) ∧
          (∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → t3.getReg r = s.getReg r) ∧
          (∀ w < 2^33, memoryView t3 w =
            if tableWord 1 + 20 * h ≤ w ∧ w < tableWord 1 + 20 * 43 then
              let off := w - tableWord 1
              memoryView s (S7 + 46 * (off / 20) + off % 20)
            else memoryView s w) := by
        refine ⟨runCell, pt3, by simpa [show h + 1 = 43 by omega] using t3_x12, t3_keep, fun w hw => ?_⟩
        rw [t3_view w hw]
        by_cases inH : tableWord 1 + 20 * h ≤ w ∧ w < tableWord 1 + 20 * 43
        · rw [if_pos (by omega), if_pos inH]
          apply congrArg (memoryView s); omega
        · rw [if_neg (by omega), if_neg inH]
      have stepEq : t3 = k1CellLoop 1 s :=
        ht3.trans ((iterState_zero k1CellStep (k1CellStep s)).symm.trans (iterState_succ k1CellStep 0 s).symm)
      exact Eq.ndrec (motive := fun x =>
          Runs s x (124 * 1) (124 * 1) ∧ x.pc = BitVec.ofNat 64 (4096+4*30412) ∧
          x.getReg .x12 = wordAddress (tableWord 1 + 20 * 43) ∧
          (∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → x.getReg r = s.getReg r) ∧
          (∀ w < 2^33, memoryView x w =
            if tableWord 1 + 20 * h ≤ w ∧ w < tableWord 1 + 20 * 43 then
              let off := w - tableWord 1
              memoryView s (S7 + 46 * (off / 20) + off % 20)
            else memoryView s w))
        body stepEq
    | succ m =>
      have pt3 : t3.pc = BitVec.ofNat 64 (4096+4*30402) := by
        have bt : (t2.getReg .x29 != 0#64) = true := by
          rw [t2_x29]; apply bne_iff_ne.mpr; intro eq
          have hv := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat] at hv; omega
        have h3 : t3 = t2.setPC (t2.pc + signExtend13 8156) := by
          rw [ht3eq, exec_bne_eq, show t2.getReg .x0 = 0#64 from rfl, bt]; rfl
        rw [h3, setPC_pc, pt2]; apply BitVec.eq_of_toNat_eq; simp [signExtend13]
      obtain ⟨rTail, pcTail, x12Tail, keepTail, viewTail⟩ :=
        ih (h + 1) t3 (by omega) (by omega) pt3 t3_x10 t3_x12 t3_x29
      have body :
          Runs s (k1CellLoop (m + 1) t3) (124 * (m + 1 + 1)) (124 * (m + 1 + 1)) ∧
          (k1CellLoop (m + 1) t3).pc = BitVec.ofNat 64 (4096+4*30412) ∧
          (k1CellLoop (m + 1) t3).getReg .x12 = wordAddress (tableWord 1 + 20 * 43) ∧
          (∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → (k1CellLoop (m + 1) t3).getReg r = s.getReg r) ∧
          (∀ w < 2^33, memoryView (k1CellLoop (m + 1) t3) w =
            if tableWord 1 + 20 * h ≤ w ∧ w < tableWord 1 + 20 * 43 then
              let off := w - tableWord 1
              memoryView s (S7 + 46 * (off / 20) + off % 20)
            else memoryView s w) := by
        refine ⟨(runCell.trans rTail).cast (by omega) (by omega), pcTail, x12Tail,
          fun r h10 h12 h28 h29 h31 => (keepTail r h10 h12 h28 h29 h31).trans (t3_keep r h10 h12 h28 h29 h31), fun w hw => ?_⟩
        rw [viewTail w hw]
        by_cases inTail : tableWord 1 + 20 * (h + 1) ≤ w ∧ w < tableWord 1 + 20 * 43
        · rw [if_pos inTail, if_pos (by omega),
            t3_view _ (by unfold tableWord at inTail ⊢; omega),
            if_neg (by unfold tableWord at inTail ⊢; omega)]
        · rw [if_neg inTail, t3_view w hw]
          by_cases inH : tableWord 1 + 20 * h ≤ w ∧ w < tableWord 1 + 20 * (h + 1)
          · rw [if_pos inH, if_pos (by omega)]
            apply congrArg (memoryView s)
            have dq : (w - tableWord 1) / 20 = h := by omega
            have dr : (w - tableWord 1) % 20 = w - (tableWord 1 + 20 * h) := by omega
            rw [dq, dr]
          · rw [if_neg inH, if_neg (by omega)]
      have stepEq : k1CellLoop (m + 1) t3 = k1CellLoop (m + 1 + 1) s :=
        (congrArg (iterState k1CellStep (m + 1)) ht3).trans (iterState_succ k1CellStep (m + 1) s).symm
      exact Eq.ndrec (motive := fun x =>
          Runs s x (124 * (m + 1 + 1)) (124 * (m + 1 + 1)) ∧
          x.pc = BitVec.ofNat 64 (4096+4*30412) ∧
          x.getReg .x12 = wordAddress (tableWord 1 + 20 * 43) ∧
          (∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → x.getReg r = s.getReg r) ∧
          (∀ w < 2^33, memoryView x w =
            if tableWord 1 + 20 * h ≤ w ∧ w < tableWord 1 + 20 * 43 then
              let off := w - tableWord 1
              memoryView s (S7 + 46 * (off / 20) + off % 20)
            else memoryView s w))
        body stepEq

theorem k1_footer_facts (s0 : MachineState) (pc : s0.pc = BitVec.ofNat 64 (4096+4*106))
    (heap : s0.getReg .x9 = BitVec.ofNat 64 trapdoorBase)
    (to_ : s0.getReg .x21 = wordAddress (tableWord 1))
    (begin : s0.getReg .x15 = BitVec.ofNat 64 proofBase) :
    Runs s0 (k1FooterState s0) 5344 5344 ∧
    (k1FooterState s0).pc = BitVec.ofNat 64 (4096+4*835) ∧
    (k1FooterState s0).getReg .x11 = (wordAddress (tableWord 1 + 20 * 42) + signExtend12 160) - s0.getReg .x15 ∧
    (k1FooterState s0).getReg .x5 = 1 ∧ (k1FooterState s0).getReg .x10 = 0 ∧
    ∀ w < 2^33, memoryView (k1FooterState s0) w =
      if tableWord 1 ≤ w ∧ w < tableWord 1 + 20 * 43 then
        let off := w - tableWord 1
        memoryView s0 (S7 + 46 * (off / 20) + off % 20)
      else memoryView s0 w := by
  let s1 := execInstrBr s0 footerJump
  let s2 := execInstrBr s1 (.SUB .x31 .x21 .x15)
  let s3 := execInstrBr s2 (.ADDI .x31 .x31 (-1136))
  let s4 := execInstrBr s3 (.BEQ .x31 .x0 8)
  have p1 : s1.pc = BitVec.ofNat 64 (4096+4*30394) := by
    rw [show s1 = execInstrBr s0 (.JAL .x0 121152) from rfl, exec_jal_x0_pc, pc]
    apply BitVec.eq_of_toNat_eq; simp [signExtend21]
  have p2 : s2.pc = BitVec.ofNat 64 (4096+4*30395) := by
    rw [show s2 = execInstrBr s1 (.SUB .x31 .x21 .x15) from rfl, exec_sub_pc, p1]; decide
  have p3 : s3.pc = BitVec.ofNat 64 (4096+4*30396) := by
    rw [show s3 = execInstrBr s2 (.ADDI .x31 .x31 (-1136)) from rfl, exec_addi_pc, p2]; decide
  have r31 : s3.getReg .x31 = 0#64 := by
    have v : s3.getReg .x31 = (wordAddress (tableWord 1) - BitVec.ofNat 64 proofBase) + signExtend12 (-1136) := by
      simp [s3, s2, s1, footerJump, execInstrBr, to_, begin]
    rw [v]; exact (disp_diff 1 (by decide)).mpr rfl
  have h4 : s4 = s3.setPC (s3.pc + signExtend13 8) := by
    rw [show s4 = execInstrBr s3 (.BEQ .x31 .x0 8) from rfl, exec_beq_eq, show s3.getReg .x0 = 0#64 from rfl, r31]; rfl
  have p4 : s4.pc = BitVec.ofNat 64 (4096+4*30398) := by
    rw [h4]; change s3.pc + signExtend13 8 = _; rw [p3]; decide
  let setupList : List Instr := [.LUI .x11 376839, .ADD .x10 .x11 .x9, .ADDI .x12 .x21 0, .ADDI .x29 .x0 43]
  have setupCode : CodeAt 30398 setupList := by
    intro i hi
    have : i < 4 := by simpa [setupList] using hi
    have h := k1_cap_at (4 + i) (by omega)
    rw [show 30398 + i = 30394 + (4 + i) by omega, h]
    interval_cases i <;> rfl
  have rDisp : Runs s0 s4 4 4 := by
    have a1 := k1_step_unit 106 footerJump jump_code s0 pc rfl rfl
    have a2 := k1_step_unit 30394 (.SUB .x31 .x21 .x15) (k1_code 30394 0 rfl (by decide) (.SUB .x31 .x21 .x15) rfl) s1 p1 rfl rfl
    have a3 := k1_step_unit 30395 (.ADDI .x31 .x31 (-1136)) (k1_code 30395 1 rfl (by decide) (.ADDI .x31 .x31 (-1136)) rfl) s2 p2 rfl rfl
    have a4 := k1_step_unit 30396 (.BEQ .x31 .x0 8) (k1_code 30396 2 rfl (by decide) (.BEQ .x31 .x0 8) rfl) s3 p3 rfl rfl
    exact ((a1.trans a2).trans a3).trans a4
  have rSetup : Runs s4 (k1Enter s0) 4 4 :=
    (runs_pure setupList 30398 s4 setupCode p4 rfl).cast rfl rfl
  have s4m : s4.mem = s0.mem := by
    rw [h4, setPC_mem]
    rw [show s3 = execInstrBr s2 (.ADDI .x31 .x31 (-1136)) from rfl, exec_addi_mem,
      show s2 = execInstrBr s1 (.SUB .x31 .x21 .x15) from rfl, exec_sub_mem,
      show s1 = execInstrBr s0 (.JAL .x0 121152) from rfl, exec_jal_x0_mem]
  have s4r (r : Reg) (hr : r ≠ .x31) : s4.getReg r = s0.getReg r := by
    rw [h4]; simp [s3, s2, s1, footerJump, execInstrBr, Ne.symm hr]
  have hEnt : k1Enter s0 = setupList.foldl execInstrBr s4 := rfl
  have entPc : (k1Enter s0).pc = BitVec.ofNat 64 (4096+4*30402) := by
    rw [hEnt, pure_pc setupList s4 rfl, p4]; decide
  have entMem : (k1Enter s0).mem = s0.mem := (pure_mem setupList s4 rfl).trans s4m
  have ent10 : (k1Enter s0).getReg .x10 = wordAddress (S7 + 46 * 0) := by
    have page := lui_page 7 (by decide)
    have h9 : s4.getReg .x9 = BitVec.ofNat 64 trapdoorBase := (s4r .x9 (by decide)).trans heap
    rw [hEnt]
    simp [setupList, execInstrBr, h9, page]
    rw [wordAddress, s7_address, ← BitVec.ofNat_add]; congr 1
  have ent12 : (k1Enter s0).getReg .x12 = wordAddress (tableWord 1 + 20 * 0) := by
    have h21 : s4.getReg .x21 = wordAddress (tableWord 1) := (s4r .x21 (by decide)).trans to_
    rw [hEnt]
    simp [setupList, execInstrBr, h21, signExtend12]
  have ent29 : (k1Enter s0).getReg .x29 = BitVec.ofNat 64 43 := by
    rw [hEnt]
    simp [setupList, execInstrBr, signExtend12]; rfl
  have ent15 : (k1Enter s0).getReg .x15 = s0.getReg .x15 := by
    have h15 : s4.getReg .x15 = s0.getReg .x15 := s4r .x15 (by decide)
    rw [hEnt]
    simp [setupList, execInstrBr, h15]
  obtain ⟨rLoop, pcLoop, x12Loop, keepLoop, viewLoop⟩ :=
    k1_cell_loop_facts 43 0 (k1Enter s0) rfl (by decide) entPc ent10 ent12 ent29
  let mid := k1CellLoop 43 (k1Enter s0)
  let m1 := execInstrBr mid (.JAL .x0 1978832)
  have pm1 : m1.pc = BitVec.ofNat 64 (4096+4*832) := by
    rw [show m1 = execInstrBr mid (.JAL .x0 1978832) from rfl, exec_jal_x0_pc, pcLoop]; apply BitVec.eq_of_toNat_eq; simp [signExtend21]
  have rJ := k1_step_unit 30412 (.JAL .x0 1978832) (k1_code 30412 18 rfl (by decide) (.JAL .x0 1978832) rfl) mid pcLoop rfl rfl
  let tailList : List Instr := [.SUB .x11 .x12 .x15, .ADDI .x5 .x0 1, .ADDI .x10 .x0 0]
  have tailCode : CodeAt 832 tailList := by
    intro i hi
    have : i < 3 := by simpa [tailList] using hi
    have h := exit_code (i + 1) (by simp [footExit]; omega)
    rw [show 832 + i = 831 + (i + 1) by omega, h]
    interval_cases i <;> rfl
  have hk1 : k1FooterState s0 = tailList.foldl execInstrBr m1 := rfl
  have rTail : Runs m1 (k1FooterState s0) 3 3 := by
    rw [hk1]; exact (runs_pure tailList 832 m1 tailCode pm1 rfl).cast rfl rfl
  have finPc : (k1FooterState s0).pc = BitVec.ofNat 64 (4096+4*835) := by
    rw [hk1, pure_pc tailList m1 rfl, pm1]; decide
  have finMem : (k1FooterState s0).mem = mid.mem := by
    rw [hk1, pure_mem tailList m1 rfl, show m1 = execInstrBr mid (.JAL .x0 1978832) from rfl, exec_jal_x0_mem]
  refine ⟨((((rDisp.trans rSetup).trans rLoop).trans rJ).trans rTail).cast (by omega) (by omega),
    finPc, ?_, ?_, ?_, fun w hw => ?_⟩
  · have m15 : mid.getReg .x15 = s0.getReg .x15 :=
      (keepLoop .x15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ent15
    have x11 : (k1FooterState s0).getReg .x11 = mid.getReg .x12 - mid.getReg .x15 := by
      rw [hk1]
      simp [tailList, execInstrBr, show m1.getReg .x12 = mid.getReg .x12 from exec_jal_x0_reg mid 1978832 .x12,
        show m1.getReg .x15 = mid.getReg .x15 from exec_jal_x0_reg mid 1978832 .x15]
    rw [x11, x12Loop, m15]
    congr 1
  · rw [hk1]
    simp [tailList, execInstrBr, signExtend12]; rfl
  · rw [hk1]
    simp [tailList, execInstrBr, signExtend12]; rfl
  · rw [view_of_mem finMem, viewLoop w hw, view_of_mem entMem]; simp only [Nat.mul_zero, Nat.add_zero]

theorem lui_two : ((BitVec.ofNat 20 2).zeroExtend 32 <<< 12).signExtend 64 = wordAddress 1024 := by decide

theorem head_facts (k : Nat) (hk : k ≤ 2^24) (ne1 : k ≠ 1) (s0 : MachineState)
    (pc : s0.pc = BitVec.ofNat 64 (4096+4*106))
    (heap : s0.getReg .x9 = BitVec.ofNat 64 trapdoorBase)
    (to_ : s0.getReg .x21 = wordAddress (tableWord k))
    (begin : s0.getReg .x15 = BitVec.ofNat 64 proofBase) :
    FwdAt S7 (scratchWord k) 0 (headState s0) ∧ (headState s0).mem = s0.mem ∧
      ∀ r, r ≠ .x5 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x31 → (headState s0).getReg r = s0.getReg r := by
  obtain ⟨_, dpc, dmem, dkeep⟩ := disp_ge2_facts k hk ne1 s0 pc to_ begin
  have page := lui_page 7 (by decide)
  have h9 : (dispGe2 s0).getReg .x9 = BitVec.ofNat 64 trapdoorBase := (dkeep .x9 (by decide)).trans heap
  have h21 : (dispGe2 s0).getReg .x21 = wordAddress (tableWord k) := (dkeep .x21 (by decide)).trans to_
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [headState, pure_pc _ _ rfl, dpc]
    rw [show (4*footHead.length) = 28 from rfl, ← BitVec.ofNat_add]
  · simp [headState, footHead, execInstrBr, h9, page]
    rw [wordAddress, s7_address, ← BitVec.ofNat_add]
    congr 1
  · simp [headState, footHead, execInstrBr, h21]
    rw [scratchWord, wordAddress_add, show wordAddress 1024 = 8192#64 from rfl]
    exact BitVec.add_comm _ _
  · simp [headState, footHead, execInstrBr, signExtend12]; rfl
  · simp [headState, footHead, execInstrBr, signExtend12]; rfl
  · simp [headState, footHead, execInstrBr, signExtend12]; rfl
  · rw [headState, pure_mem _ _ rfl, dmem]
  · intro r a b c d e f
    have h : (headState s0).getReg r = (dispGe2 s0).getReg r := by
      simp [headState, footHead, execInstrBr, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d, Ne.symm e]
    exact h.trans (dkeep r f)

theorem mid_facts (k : Nat) (t : MachineState) (at_ : FwdAt S7 (scratchWord k) 42 t)
    (to_ : t.getReg .x21 = wordAddress (tableWord k)) :
    InvAt (scratchWord k) (tableWord k) 0 (midState t) ∧ (midState t).mem = t.mem ∧
      (midState t).getReg .x30 = wordAddress (S7+46*42) ∧
      ∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x30 → (midState t).getReg r = t.getReg r := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [midState, pure_pc _ _ rfl, at_.pc, show (4*footMid.length) = 20 from rfl, ← BitVec.ofNat_add]
  · simp [midState, footMid, execInstrBr, to_]
    rw [scratchWord, wordAddress_add, show wordAddress 1024 = 8192#64 from rfl]
    exact BitVec.add_comm _ _
  · simp [midState, footMid, execInstrBr, to_, signExtend12]
  · simp [midState, footMid, execInstrBr, at_.sel]
  · simp [midState, footMid, execInstrBr, at_.size]
  · simp [midState, footMid, execInstrBr, signExtend12]; rfl
  · rw [midState, pure_mem _ _ rfl]
  · simp [midState, footMid, execInstrBr, at_.src, show signExtend12 0#12 = 0#64 by decide]
  · intro r a b c d
    simp [midState, footMid, execInstrBr, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]

theorem exit_facts (A D Src : Nat) (u : MachineState) (at_ : InvAt A D 42 u)
    (x30 : u.getReg .x30 = wordAddress Src) (sep : Src + 20 ≤ D + 20*42) (db : D + 20*42 + 20 ≤ 2^33) :
    Runs u (lastState u) 40 40 ∧
    (exitState u).pc = BitVec.ofNat 64 (4096+4*835) ∧
    (∀ w < 2^33, memoryView (exitState u) w =
      if D + 20*42 ≤ w ∧ w < D + 20*42 + 20 then memoryView u (Src + (w - (D + 20*42))) else memoryView u w) ∧
    (exitState u).getReg .x11 = (u.getReg .x12 + signExtend12 160) - u.getReg .x15 ∧
    (exitState u).getReg .x5 = 1 ∧ (exitState u).getReg .x10 = 0 ∧
    (lastState u).pc = BitVec.ofNat 64 (4096+4*831) := by
  obtain ⟨run, pcL, keepL, viewL⟩ := last_copy Src (D+20*42) sep db 20 le_rfl u (by simpa using at_.pc) x30
    (by simpa using at_.dst)
  have same : (lastPairs 20).foldl execInstrBr u = lastState u := rfl
  rw [same] at run pcL keepL viewL
  have pureE : exitList.all pureOp = true := rfl
  refine ⟨run, ?_, ?_, ?_, ?_, ?_, pcL⟩
  · rw [exitState, pure_pc _ _ pureE, pcL, show (4*exitList.length) = 16 from rfl, ← BitVec.ofNat_add]
  · intro w hw
    rw [exitState, view_of_mem (pure_mem _ _ pureE), viewL w hw]
  · rw [exitState]
    simp [exitList, execInstrBr]
    rw [keepL _ (by decide), keepL _ (by decide)]
  · simp [exitState, exitList, execInstrBr, signExtend12]; rfl
  · simp [exitState, exitList, execInstrBr, signExtend12]; rfl

theorem exit_list_code : CodeAt 831 exitList := by
  intro i hi
  rw [exit_code i (by simp [exitList, footExit] at hi ⊢; omega)]
  have : i < 4 := by simpa [exitList] using hi
  interval_cases i <;> rfl

theorem table_bounds (k : Nat) (hk : k ≤ 2^24) :
    S7+46*42 ≤ scratchWord k ∧ scratchWord k+25*42 ≤ 2^33 ∧ tableWord k+20*42+5 ≤ scratchWord k ∧
      tableWord k + 20*42 + 5 ≤ 2^33 := by
  have pb : proofBase = 10804535392 := rfl
  have : S7 = 536871428 + (pentaGroupBase 7 + 40) / 8 := s7_value
  have room := s7_room
  unfold scratchWord tableWord
  omega

/-- From word 106 to the halt at word 835: `k = 1` runs the 0-call LD/SD cap copy (5,345 steps/cycles);
`k ≥ 2` runs the 43-group permutation cap copy (314 steps, 902 cycles, 84 calls). -/
theorem footer_exec (k : Nat) (hk : k ≤ 2^24) (s0 : MachineState)
    (pc : s0.pc = BitVec.ofNat 64 (4096+4*106))
    (heap : s0.getReg .x9 = BitVec.ofNat 64 trapdoorBase)
    (to_ : s0.getReg .x21 = wordAddress (tableWord k))
    (begin : s0.getReg .x15 = BitVec.ofNat 64 proofBase) (fuel : Nat) :
    execute openingImage (footerSteps k + fuel) s0 true =
      (fun u => (⟨.success, u, footerCycles k, footerCalls k⟩ : Execution)) <$> footerTrace k s0 := by
  by_cases h1 : k = 1
  · subst h1
    obtain ⟨runK, pcK, _, x5, x10, _⟩ := k1_footer_facts s0 pc heap to_ begin
    rw [footerSteps, footerCycles, footerCalls, footerTrace, if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl,
      show 5345 + fuel = 5344 + (fuel + 1) by omega, runK]
    have halted := fetch_program (k1FooterState s0) 835 .ECALL (by
      have := exit_code 4 (by decide); simpa [footExit] using this) pcK
    simp [execute, halted, x5, x10, Execution.charge]
  · obtain ⟨b1, b2, b3, b4⟩ := table_bounds k hk
    obtain ⟨run1, dpc, _, _⟩ := disp_ge2_facts k hk h1 s0 pc to_ begin
    obtain ⟨at2, mem2, keep2⟩ := head_facts k hk h1 s0 pc heap to_ begin
    have run2 : Runs (dispGe2 s0) (headState s0) 7 7 :=
      (runs_pure footHead 527 (dispGe2 s0) head_code dpc rfl).cast rfl rfl
    rw [footerSteps, footerCycles, footerCalls, footerTrace, if_neg h1, if_neg h1, if_neg h1, if_neg h1,
      show 314+fuel = 5+(7+(3*42+(5+(3*42+(40+(4+(fuel+1))))))) by omega, run1, run2]
    simp only [bind_assoc, pure_bind]
    rw [fwd_run S7 (scratchWord k) (by omega) b2 42 0 _ (headState s0) (by omega) at2]
    simp only [map_bind, bind_assoc, pure_bind]
    apply bind_congr_of_forall_mem_support; intro t ht
    obtain ⟨at3, keep3⟩ := fwd_post S7 (scratchWord k) 42 0 _ t at2 ht
    have x21t : t.getReg .x21 = wordAddress (tableWord k) := by
      rw [keep3 _ (by decide) (by decide), keep2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), to_]
    obtain ⟨at4, mem4, x30m, keep4⟩ := mid_facts k t at3 x21t
    have run3 : Runs t (midState t) 5 5 :=
      (runs_pure footMid 660 t mid_code (by simpa using at3.pc) rfl).cast rfl rfl
    rw [run3]
    simp only [bind_assoc, pure_bind]
    rw [inv_run (scratchWord k) (tableWord k) b2 b4 42 0 _ (midState t) (by omega) at4]
    simp only [bind_assoc, map_bind, pure_bind]
    apply bind_congr_of_forall_mem_support; intro u hu
    obtain ⟨at5, keep5⟩ := inv_post (scratchWord k) (tableWord k) 42 0 _ u at4 hu
    have x30u : u.getReg .x30 = wordAddress (S7+46*42) := by rw [keep5 _ (by decide) (by decide), x30m]
    have sep := s7_below k
    obtain ⟨runL, pc6, _, x11, x5, x10, pcL⟩ := exit_facts _ _ (S7+46*42) u at5 x30u sep (by omega)
    have run4 : Runs (lastState u) (exitState u) 4 4 :=
      (runs_pure exitList 831 (lastState u) exit_list_code pcL rfl).cast rfl rfl
    rw [runL, run4]
    have halted := fetch_program (exitState u) 835 .ECALL (by
      have := exit_code 4 (by decide); simpa [footExit] using this) pc6
    simp [execute, halted, x5, x10, Execution.charge]

def fixedFooter (o : Oracle) (k : Nat) (s0 : MachineState) : MachineState :=
  if k = 1 then k1FooterState s0
  else exitState (fixedInv o (scratchWord k) (tableWord k) 42 0
    (midState (fixedFwd o S7 (scratchWord k) 42 0 (headState s0))))

theorem footer_fixed (o : Oracle) (k : Nat) (s0 : MachineState) :
    o.run (footerTrace k s0) = pure (fixedFooter o k s0, footerCalls k) := by
  by_cases h1 : k = 1
  · subst h1; unfold footerTrace fixedFooter footerCalls; simp [oracle_run_pure]
  · unfold footerTrace fixedFooter footerCalls
    rw [if_neg h1, if_neg h1, if_neg h1, oracle_run_bind, fwd_fixed]
    simp only [pure_bind]
    rw [oracle_run_bind, inv_fixed]
    simp only [pure_bind, oracle_run_pure]

/-- On every reply sequence, the exit reports the table end minus the proof base. -/
theorem footer_length_reg (k : Nat) (hk : k ≤ 2^24) (s0 z : MachineState)
    (pc : s0.pc = BitVec.ofNat 64 (4096+4*106))
    (heap : s0.getReg .x9 = BitVec.ofNat 64 trapdoorBase)
    (to_ : s0.getReg .x21 = wordAddress (tableWord k))
    (begin : s0.getReg .x15 = BitVec.ofNat 64 proofBase)
    (hit : z ∈ support (footerTrace k s0)) :
    z.getReg .x11 = (wordAddress (tableWord k + 20*42) + signExtend12 160) - s0.getReg .x15 := by
  by_cases h1 : k = 1
  · subst h1
    simp only [footerTrace, if_pos rfl, support_pure, Set.mem_singleton_iff] at hit
    subst hit
    exact (k1_footer_facts s0 pc heap to_ begin).2.2.1
  · obtain ⟨b1, b2, b3, b4⟩ := table_bounds k hk
    obtain ⟨at2, _, keep2⟩ := head_facts k hk h1 s0 pc heap to_ begin
    simp only [footerTrace, if_neg h1, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hit
    obtain ⟨t, ht, u, hu, rfl⟩ := hit
    obtain ⟨at3, keep3⟩ := fwd_post S7 (scratchWord k) 42 0 _ t at2 ht
    have x21t : t.getReg .x21 = wordAddress (tableWord k) := by
      rw [keep3 _ (by decide) (by decide), keep2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), to_]
    obtain ⟨at4, _, x30m, keep4⟩ := mid_facts k t at3 x21t
    obtain ⟨at5, keep5⟩ := inv_post (scratchWord k) (tableWord k) 42 0 _ u at4 hu
    have x30u : u.getReg .x30 = wordAddress (S7+46*42) := by rw [keep5 _ (by decide) (by decide), x30m]
    have sep := s7_below k
    obtain ⟨_, _, _, x11, _, _, _⟩ := exit_facts _ _ (S7+46*42) u at5 x30u sep (by omega)
    rw [x11, at5.dst, keep5 _ (by decide) (by decide), keep4 _ (by decide) (by decide) (by decide) (by decide),
      keep3 _ (by decide) (by decide), keep2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]

theorem fixed_fwd_regs (o : Oracle) (S T : Nat) : ∀ n g (s : MachineState), FwdAt S T g s →
    FwdAt S T (g+n) (fixedFwd o S T n g s) ∧
      ∀ r, r ≠ .x10 → r ≠ .x12 → (fixedFwd o S T n g s).getReg r = s.getReg r := by
  intro n
  induction n with
  | zero => intro g s at_; exact ⟨at_, fun _ _ _ => rfl⟩
  | succ n ih =>
    intro g s at_
    obtain ⟨next, keep⟩ := fwd_next S T g s at_ (o.permutation (packBuffer (window (memoryView s) (S+46*g))))
    obtain ⟨fin, keep'⟩ := ih (g+1) _ next
    exact ⟨by simpa [fixedFwd, Nat.add_assoc, Nat.add_comm 1 n] using fin,
      fun r a b => by simpa [fixedFwd] using (keep' r a b).trans (keep r a b)⟩

theorem fixed_inv_regs (o : Oracle) (A D : Nat) : ∀ n g (s : MachineState), InvAt A D g s →
    InvAt A D (g+n) (fixedInv o A D n g s) ∧
      ∀ r, r ≠ .x10 → r ≠ .x12 → (fixedInv o A D n g s).getReg r = s.getReg r := by
  intro n
  induction n with
  | zero => intro g s at_; exact ⟨at_, fun _ _ _ => rfl⟩
  | succ n ih =>
    intro g s at_
    obtain ⟨next, keep⟩ := inv_next A D g s at_ (o.permutation.symm (packBuffer (window (memoryView s) (A+25*g))))
    obtain ⟨fin, keep'⟩ := ih (g+1) _ next
    exact ⟨by simpa [fixedInv, Nat.add_assoc, Nat.add_comm 1 n] using fin,
      fun r a b => by simpa [fixedInv] using (keep' r a b).trans (keep r a b)⟩

set_option maxRecDepth 20000 in
/-- With the fixed oracle, the footer leaves the records alone and emits the 43 level-7 groups. -/
theorem footer_output (o : Oracle) (init s0 : MachineState) (positions : Positions) (k : Nat)
    (hk : k = positions.card)
    (pc : s0.pc = BitVec.ofNat 64 (4096+4*106))
    (heap : s0.getReg .x9 = BitVec.ofNat 64 trapdoorBase)
    (to_ : s0.getReg .x21 = wordAddress (tableWord k))
    (begin : s0.getReg .x15 = BitVec.ofNat 64 proofBase)
    (inv : Inv init s0 (wordSource positions) (142*k)) :
    Inv init (fixedFooter o k s0) (proofSource positions) (142*k+860) := by
  have card := card_le positions
  have hL : LENGTH = 16777216 := rfl
  have pb : proofBase = 8 * (proofBase / 8) := by decide
  have tb : trapdoorBase = 4294971424 := rfl
  have pbv : proofBase = 10804535392 := rfl
  have s7v := s7_value
  have memProps :
      (∀ w, w < tableWord k → memoryView (fixedFooter o k s0) w = memoryView s0 w) ∧
      (∀ h m, h < 43 → m < 20 → memoryView (fixedFooter o k s0) (tableWord k + 20*h + m) = memoryView s0 (S7+46*h+m)) := by
    by_cases h1 : k = 1
    · subst h1
      obtain ⟨_, _, _, _, _, viewK⟩ := k1_footer_facts s0 pc heap to_ begin
      unfold fixedFooter; rw [if_pos rfl]
      refine ⟨fun w hw => ?_, fun h m hh hm => ?_⟩
      · rw [viewK w (by unfold tableWord at hw; omega), if_neg (by omega)]
      · rw [viewK _ (by unfold tableWord; omega), if_pos (by omega)]
        apply congrArg (memoryView s0); omega
    · obtain ⟨b1, b2, b3, b4⟩ := table_bounds k (by omega)
      obtain ⟨at2, mem2, keep2⟩ := head_facts k (by omega) h1 s0 pc heap to_ begin
      let s2 := headState s0
      let t := fixedFwd o S7 (scratchWord k) 42 0 s2
      let s3 := midState t
      let u := fixedInv o (scratchWord k) (tableWord k) 42 0 s3
      let src : Nat → BitVec 1600 := fun h => packBuffer (window (memoryView s2) (S7+46*h))
      have v2 : memoryView s2 = memoryView s0 := view_of_mem mem2
      obtain ⟨fLow, fWin⟩ := fwd_mem o S7 (scratchWord k) s2 b1 b2 42 0 s2 (by omega) (fun _ _ => rfl)
        (fun h hh => absurd hh (Nat.not_lt_zero _))
      have v3 : memoryView s3 = memoryView t := view_of_mem (pure_mem _ _ rfl)
      obtain ⟨iLow, iOut⟩ := inv_mem o (scratchWord k) (tableWord k) src s3 b3 b2 42 0 s3 (by omega)
        (fun _ _ => rfl) (fun h _ hh => by rw [v3]; exact fWin h hh) (fun h hh => absurd hh (Nat.not_lt_zero _))
      obtain ⟨at3, keep3⟩ := fixed_fwd_regs o S7 (scratchWord k) 42 0 s2 at2
      have x21t : t.getReg .x21 = wordAddress (tableWord k) := by
        rw [keep3 _ (by decide) (by decide), keep2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), to_]
      obtain ⟨at4, _, x30m, keep4⟩ := mid_facts k t (by simpa using at3) x21t
      obtain ⟨at5, keep5⟩ := fixed_inv_regs o (scratchWord k) (tableWord k) 42 0 s3 at4
      have x30u : u.getReg .x30 = wordAddress (S7+46*42) := by rw [keep5 _ (by decide) (by decide), x30m]
      have sep := s7_below k
      obtain ⟨_, _, viewE, _, _, _, _⟩ := exit_facts _ _ (S7+46*42) u (by simpa using at5) x30u sep (by omega)
      have vf : ∀ w < 2^33, memoryView (fixedFooter o k s0) w =
          if tableWord k + 20*42 ≤ w ∧ w < tableWord k + 20*42 + 20 then memoryView u (S7+46*42 + (w - (tableWord k + 20*42)))
          else memoryView u w := by unfold fixedFooter; rw [if_neg h1]; exact viewE
      refine ⟨fun w hw => ?_, fun h m hh hm => ?_⟩
      · rw [vf w (by unfold tableWord at hw; omega), if_neg (by omega), iLow w hw, v3, fLow w (by unfold scratchWord; omega), v2]
      · rw [vf _ (by unfold tableWord; omega)]
        by_cases top : h = 42
        · have below := s7_lt k
          have fb : S7+46*42 + m < scratchWord k := by unfold scratchWord; omega
          rw [if_pos (by omega), show tableWord k + 20*h + m - (tableWord k + 20*42) = m by omega,
            iLow _ (by omega), v3, fLow _ fb, v2]
          apply congrArg (memoryView s0); omega
        · rw [if_neg (by omega), iOut h (by omega) m hm]
          have packed := packed_word (window (memoryView s2) (S7+46*h)) ⟨m, by omega⟩
          simp only [src] at packed ⊢
          rw [packed]
          simp only [window, v2]
  obtain ⟨low, highVal⟩ := memProps
  refine ⟨fun a lo hi al => ?_, fun v hv => ?_⟩
  · have e : (fixedFooter o k s0).getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a) := by
      obtain ⟨w, rfl⟩ : ∃ w, a = 8*w := ⟨a/8, by omega⟩
      exact low w (by unfold tableWord; omega)
    exact e.trans (inv.input a lo hi al)
  · by_cases rec : v < 142*k
    · have e : (fixedFooter o k s0).getMem (BitVec.ofNat 64 (proofBase+8*v)) =
          s0.getMem (BitVec.ofNat 64 (proofBase+8*v)) := by
        rw [show proofBase+8*v = 8*(proofBase/8+v) by omega]
        exact low _ (by unfold tableWord; omega)
      rw [e, inv.output v rec]
      unfold proofSource
      rw [if_pos (by omega)]
    · let v' := v - 142*k
      have hv' : v' < 860 := by omega
      let h := v' / 20
      let m := v' % 20
      have hh : h < 43 := by omega
      have hm : m < 20 := by omega
      have addr : proofBase+8*v = 8*(tableWord k + 20*h + m) := by unfold tableWord; omega
      have value : memoryView (fixedFooter o k s0) (tableWord k + 20*h + m) = memoryView s0 (S7+46*h+m) :=
        highVal h m hh hm
      rw [addr, view_get, value]
      have srcAddr : proofSource positions v = 8*(S7+46*h+m) := by
        unfold proofSource
        rw [if_neg (by omega)]
        have g := table_source_group 0 h m (by decide) (by rw [(penta_counts).1]; exact hh) hm
        simp only [tableFirst, Nat.add_zero, Nat.zero_add] at g
        rw [show v - 142*positions.card = 20*h + m by omega, g]
        have := s7_address
        omega
      rw [srcAddr]
      have e1 := s7_address
      have e2 := s7_room
      have lo : trapdoorBase ≤ 8*(S7+46*h+m) := by omega
      have hi : 8*(S7+46*h+m) < proofBase :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega : S7+46*h+m < S7+46*43) (by decide)) e2
      have al : 8*(S7+46*h+m) % 8 = 0 := by omega
      exact inv.input _ lo hi al

end TwoPermutationPrototype.QuadOpening
