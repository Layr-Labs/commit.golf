import CommitGolfCandidate.TwoPermutationPackedOpeningCapEmit
import CommitGolfCandidate.TwoPermutationPackedOpeningGeometry

namespace TwoPermutationPrototype.PackedOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open Opening (lowerNode trapdoorBase proofBase)

def lowerPC (level : Nat) : Word :=
  if bounded : level < 16 then BitVec.ofNat 64 (4096+4*siblingStart ⟨level,bounded⟩) else 0x1950

structure LowerCursor (state : MachineState) (index : Index) (ordinal level : Nat) : Prop where
  pc : state.pc = lowerPC level
  heap : state.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  node : state.getReg .x6 = BitVec.ofNat 64 (lowerNode index level)
  dest : state.getReg .x21 = BitVec.ofNat 64 (siblingDestination ordinal level)

def jumpIn (level : Fin 16) (state : MachineState) : MachineState :=
  if 1 ≤ level.val ∧ level.val ≤ 2 then execInstrBr state (leaveSite (level.val-1)) else state

def jumpBack (level : Fin 16) (state : MachineState) : MachineState :=
  if 1 ≤ level.val ∧ level.val ≤ 2 then execInstrBr state (returnSite (level.val-1)) else state

def jumpCycles (level : Fin 16) : Nat := if 1 ≤ level.val ∧ level.val ≤ 2 then 1 else 0

def siblingBlock (level : Fin 16) (state : MachineState) : MachineState :=
  tailPrefix (jumpBack level (copyState (siblingSite level) (jumpIn level (headPrefix state 3)))) level 2

private theorem runs_stay (state : MachineState) : RunsOpeningBlock state state 0 := by
  intro fuel coins
  simp [Execution.charge]

private theorem runs_jump (state : MachineState) (index : Nat) (instr : Instr) (bounded : index < 4425)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*index))
    (decoded : (openingImage.code[index]?).bind Opening.decodeBase = some instr)
    (step : ordinaryStep state (.base instr) = some (execInstrBr state instr))
    (unit : instructionCycles (.base instr) = 1) :
    RunsOpeningBlock state (execInstrBr state instr) 1 := by
  intro fuel coins
  apply execute_unit_steps (states := fun i => ([instr].take i).foldl execInstrBr state)
  intro i inside
  have zero : i = 0 := by omega
  subst zero
  exact ⟨.base instr, packed_fetch_base _ _ _ bounded pc decoded, step, unit⟩

private theorem jump_frame (state : MachineState) (offset : BitVec 21) :
    (execInstrBr state (.JAL .x0 offset)).mem = state.mem ∧
      ∀ reg, (execInstrBr state (.JAL .x0 offset)).getReg reg = state.getReg reg := by
  refine ⟨rfl, fun reg => ?_⟩
  simp [execInstrBr, MachineState.setReg]

theorem jump_in_post (level : Fin 16) (state : MachineState)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*(siblingStart level+3))) :
    RunsOpeningBlock state (jumpIn level state) (jumpCycles level) ∧
      (jumpIn level state).pc = BitVec.ofNat 64 (4096+4*(siblingSite level).start) ∧
      (jumpIn level state).mem = state.mem ∧
      ∀ reg, (jumpIn level state).getReg reg = state.getReg reg := by
  by_cases second : 1 ≤ level.val ∧ level.val ≤ 2
  · let j := level.val-1
    have hj : j < 2 := by omega
    have at74 : state.pc = BitVec.ofNat 64 (4096+4*(74+35*j)) := by
      rw [pc]; simp only [siblingStart, if_pos second]; congr 2; omega
    have frame := jump_frame state (BitVec.ofNat 21 (leaveOffset j))
    have e : jumpIn level state = execInstrBr state (leaveSite j) := if_pos second
    have c : jumpCycles level = 1 := if_pos second
    rw [e, c]
    refine ⟨runs_jump state (74+35*j) (leaveSite j) (by omega) at74 (leave_decode ⟨j, hj⟩) rfl rfl, ?_, frame.1, frame.2⟩
    have site : siblingSite level = .fullSibling ⟨j, hj⟩ := by
      simp only [siblingSite, show level.val ≠ 0 by omega, if_false, dif_pos second.2]
      rfl
    rw [site]
    show state.pc + signExtend21 (BitVec.ofNat 21 (leaveOffset j)) = _
    rw [at74]
    exact leave_target ⟨j, hj⟩
  · have e : jumpIn level state = state := if_neg second
    have c : jumpCycles level = 0 := if_neg second
    rw [e, c]
    exact ⟨runs_stay state, pc.trans (by rw [sibling_copy_start level second]), rfl, fun _ => rfl⟩

theorem jump_back_post (level : Fin 16) (state : MachineState)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*((siblingSite level).start+2*(siblingSite level).halfwords))) :
    RunsOpeningBlock state (jumpBack level state) (jumpCycles level) ∧
      (jumpBack level state).pc = BitVec.ofNat 64 (4096+4*siblingEnd level) ∧
      (jumpBack level state).mem = state.mem ∧
      ∀ reg, (jumpBack level state).getReg reg = state.getReg reg := by
  by_cases second : 1 ≤ level.val ∧ level.val ≤ 2
  · let j := level.val-1
    have hj : j < 2 := by omega
    have site : siblingSite level = .fullSibling ⟨j, hj⟩ := by
      simp only [siblingSite, show level.val ≠ 0 by omega, if_false, dif_pos second.2]
      rfl
    have atEnd : state.pc = BitVec.ofNat 64 (4096+4*(4359+33*j+32)) := by
      rw [pc, site]; simp only [CopySite.start, CopySite.halfwords]
    have frame := jump_frame state (BitVec.ofNat 21 (returnOffset j))
    have e : jumpBack level state = execInstrBr state (returnSite j) := if_pos second
    have c : jumpCycles level = 1 := if_pos second
    rw [e, c]
    refine ⟨runs_jump state (4359+33*j+32) (returnSite j) (by omega) atEnd (return_decode ⟨j, hj⟩) rfl rfl, ?_, frame.1, frame.2⟩
    have fin : siblingEnd level = 104+35*j := if_pos second
    rw [fin]
    show state.pc + signExtend21 (BitVec.ofNat 21 (returnOffset j)) = _
    rw [atEnd]
    exact return_target ⟨j, hj⟩
  · have e : jumpBack level state = state := if_neg second
    have c : jumpCycles level = 0 := if_neg second
    rw [e, c]
    exact ⟨runs_stay state, pc.trans (by rw [sibling_copy_end level second]), rfl, fun _ => rfl⟩

theorem lower_pc_next (level : Fin 16) :
    BitVec.ofNat 64 (4096+4*(siblingEnd level+2)) = lowerPC (level.val+1) := by
  unfold lowerPC
  split
  · rw [sibling_next]
  · have last : level.val = 15 := by have := level.isLt; omega
    have eq : level = 15 := Fin.ext last
    subst level
    rfl

structure SiblingTrace (state : MachineState) (index : Index) (ordinal : Nat) (level : Fin 16) : Prop where
  run : RunsOpeningBlock state (siblingBlock level state) (siblingBlockCost level.val)
  next : LowerCursor (siblingBlock level state) index ordinal (level.val+1)
  bytes : ByteCopy state (siblingBlock level state) (siblingAddress index level.val)
    (siblingDestination ordinal level.val) (siblingWidth level.val)
  register : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x21 → reg ≠ .x31 →
    (siblingBlock level state).getReg reg = state.getReg reg
  input : ∀ address < proofBase,
    (siblingBlock level state).getMem (BitVec.ofNat 64 address) = state.getMem (BitVec.ofNat 64 address)

theorem execute_sibling (state : MachineState) (index : Index) (ordinal : Nat) (bounded : ordinal < LENGTH)
    (level : Fin 16) (cursor : LowerCursor state index ordinal level.val) :
    SiblingTrace state index ordinal level := by
  let site := siblingSite level
  let prepared := headPrefix state 3
  let entered := jumpIn level prepared
  let copied := copyState site entered
  let back := jumpBack level copied
  let done := siblingBlock level state
  have head := sibling_head_post state
  have tail := sibling_tail_post back level
  have ordinalFit := all_sibling_copies_fit index ordinal level.val bounded level.isLt
  have start : state.pc = BitVec.ofNat 64 (4096+4*siblingStart level) := by
    simpa only [lowerPC, dif_pos level.isLt, Fin.eta] using cursor.pc
  have afterHead : prepared.pc = BitVec.ofNat 64 (4096+4*(siblingStart level+3)) := by
    rw [head.1, start]
    change BitVec.ofNat 64 _+BitVec.ofNat 64 12 = _
    rw [← BitVec.ofNat_add]
    congr 1
  have enter := jump_in_post level prepared afterHead
  have field : FieldInputs site entered (siblingAddress index level.val)
      (siblingDestination ordinal level.val) := by
    refine ⟨enter.2.1, (enter.2.2.2 .x7).trans (physical_sibling_source state index _ cursor.heap cursor.node),
      (enter.2.2.2 .x21).trans ((head.2.2.2 .x21 (by decide)).trans cursor.dest), ?_, ?_, ordinalFit.1, ordinalFit.2.1⟩
    · simpa only [site, sibling_width_exact] using ordinalFit.2.2.1
    · simpa only [site, sibling_width_exact] using ordinalFit.2.2.2
  have leave := jump_back_post level copied field.final_pc
  have tailPC : back.pc = BitVec.ofNat 64 (4096+4*siblingEnd level) := leave.2.1
  have ranHead : RunsOpeningBlock state prepared 3 :=
    fun fuel coins => execute_sibling_head state level start fuel coins
  have ranTail : RunsOpeningBlock back done 2 :=
    fun fuel coins => execute_sibling_tail back level tailPC fuel coins
  have trace := ((((ranHead.next enter.1).next field.run).next leave.1).next ranTail)
  have kept (reg : Reg) (a : reg ≠ .x6) (b : reg ≠ .x7) (c : reg ≠ .x21) (d : reg ≠ .x31) :
      done.getReg reg = state.getReg reg :=
    (tail.2.2.2.2 reg c a).trans ((leave.2.2.2 reg).trans
      ((copy_register site entered reg d).trans ((enter.2.2.2 reg).trans (head.2.2.2 reg b))))
  refine ⟨?_, ⟨?_, (kept .x9 (by decide) (by decide) (by decide) (by decide)).trans cursor.heap, ?_, ?_⟩,
    ?_, kept, ?_⟩
  · change RunsOpeningBlock state done (siblingBlockCost level.val)
    rw [show siblingBlockCost level.val = 3+jumpCycles level+2*site.halfwords+jumpCycles level+2 by
      rw [show 2*site.halfwords = siblingWidth level.val from sibling_width_exact level]
      simp only [siblingBlockCost, jumpCycles]
      split_ifs <;> omega]
    exact trace
  · have final : done.pc = BitVec.ofNat 64 (4096+4*(siblingEnd level+2)) := by
      change (tailPrefix back level 2).pc = _
      rw [tail.1, tailPC]
      change BitVec.ofNat 64 _+BitVec.ofNat 64 8 = _
      rw [← BitVec.ofNat_add]
      congr 1
    exact final.trans (lower_pc_next level)
  · apply physical_sibling_parent
    exact (leave.2.2.2 .x6).trans ((copy_register site entered .x6 (by decide)).trans
      ((enter.2.2.2 .x6).trans ((head.2.2.2 .x6 (by decide)).trans cursor.node)))
  · apply physical_sibling_destination
    exact (leave.2.2.2 .x21).trans ((copy_register site entered .x21 (by decide)).trans
      ((enter.2.2.2 .x21).trans ((head.2.2.2 .x21 (by decide)).trans cursor.dest)))
  · change ByteCopy state (tailPrefix back level 2) _ _ _
    simpa only [site, sibling_width_exact] using
      field.bytes.move (enter.2.2.1.trans head.2.1).symm (tail.2.1.trans leave.2.2.1)
  · intro address below
    have above : proofBase ≤ siblingDestination ordinal level.val := by unfold siblingDestination recordBase; omega
    have stable := field.words_before proofBase address below above (by decide)
    have saved : done.mem = copied.mem := tail.2.1.trans leave.2.2.1
    have reads : entered.mem = state.mem := enter.2.2.1.trans head.2.1
    change done.getMem _ = _
    simpa only [MachineState.getMem, saved, reads] using stable

end TwoPermutationPrototype.PackedOpening
