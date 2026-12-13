import CommitGolfCandidate.TwoPermutationPackedOpeningWide
import CommitGolfCandidate.TwoPermutationPackedOpeningCapEmit
import CommitGolfCandidate.TwoPermutationPackedOpeningGeometry

namespace TwoPermutationPrototype.PackedOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open Opening (lowerNode trapdoorBase proofBase)

def siblingCycles (level : Nat) := if level ≤ 11 then 9 else 30

def fieldCycles (site : CopySite) :=
  if site.halfwords = 16 then 9 else 2 * site.halfwords

theorem sibling_cycles_exact (level : Fin 16) :
    fieldCycles (siblingSite level) = siblingCycles level.val := by
  fin_cases level <;> rfl

def selectedCopy (site : CopySite) (s : MachineState) :=
  if full : site.halfwords = 16 then wideState s else copyState site s full

theorem selected_register (site : CopySite) (s : MachineState) (r : Reg) (keep : r ≠ .x31) :
    (selectedCopy site s).getReg r = s.getReg r := by
  unfold selectedCopy
  split
  · exact wide_register s r keep
  · exact copy_register site s (by assumption) r keep

theorem selected_trace {site : CopySite} {s : MachineState} {source target : Nat}
    (input : FieldInputs site s source target)
    (alignment : site.halfwords = 16 → source % 8 = 0 ∧ target % 8 = 0) :
    RunsOpeningBlock s (selectedCopy site s) (fieldCycles site) ∧
    (selectedCopy site s).pc = BitVec.ofNat 64 (4096+4*(site.start+2*site.halfwords)) ∧
    ByteCopy s (selectedCopy site s) source target (2*site.halfwords) ∧
    ∀ base address : Nat, address < base → base ≤ target → base%8 = 0 →
      (selectedCopy site s).getMem (BitVec.ofNat 64 address) =
        s.getMem (BitVec.ofNat 64 address) := by
  by_cases full : site.halfwords = 16
  · obtain ⟨sa, da⟩ := alignment full
    have a := input.disjoint
    have b := input.targetFit
    rw [full] at a b
    have mem := wide_memory s source target input.sourceReg input.targetReg sa da a b
    rw [selectedCopy, dite_eq_left full, fieldCycles, ite_eq_left full, full]
    exact ⟨wide_run site s full input.pc source target input.sourceReg input.targetReg sa da a b,
      wide_pc s site.start input.pc, mem.1,
      fun _ address before high _ => mem.2 address (lt_of_lt_of_le before high)⟩
  · rw [selectedCopy, dif_neg full, fieldCycles, if_neg full]
    exact ⟨input.run full, input.final_pc full, input.bytes full, input.words_before full⟩

theorem aligned_sibling (index : Index) (ordinal : Nat) (level : Fin 16)
    (full : (siblingSite level).halfwords = 16) :
    siblingAddress index level.val % 8 = 0 ∧ siblingDestination ordinal level.val % 8 = 0 := by
  have size := sibling_width_exact level
  rw [full] at size
  have early : level.val ≤ 11 := by unfold siblingWidth at size; split at size <;> omega
  have ta : trapdoorBase % 8 = 0 := by decide
  have pa : proofBase % 8 = 0 := by decide
  unfold siblingAddress siblingDestination recordBase recordBytes siblingOffset
  rw [ite_eq_left (show level.val ≤ 12 by omega)]
  constructor <;> omega

def lowerPC (level : Nat) : Word :=
  if bounded : level < 16 then BitVec.ofNat 64 (4096+4*siblingStart ⟨level,bounded⟩) else 0x19a8

structure LowerCursor (state : MachineState) (index : Index) (ordinal level : Nat) : Prop where
  pc : state.pc = lowerPC level
  heap : state.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  node : state.getReg .x6 = BitVec.ofNat 64 (lowerNode index level)
  dest : state.getReg .x21 = BitVec.ofNat 64 (siblingDestination ordinal level)

def siblingBlock (level : Fin 16) (state : MachineState) : MachineState :=
  tailPrefix (selectedCopy (siblingSite level) (headPrefix state 3)) level 2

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
  run : RunsOpeningBlock state (siblingBlock level state) (5+siblingCycles level.val)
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
  let copied := selectedCopy site prepared
  let done := siblingBlock level state
  have head := sibling_head_post state
  have tail := sibling_tail_post copied level
  have ordinalFit := all_sibling_copies_fit index ordinal level.val bounded level.isLt
  have start : state.pc = BitVec.ofNat 64 (4096+4*siblingStart level) := by
    simpa only [lowerPC, dif_pos level.isLt, Fin.eta] using cursor.pc
  have before : prepared.pc = BitVec.ofNat 64 (4096+4*site.start) := by
    rw [head.1, start]
    change BitVec.ofNat 64 _+BitVec.ofNat 64 12 = _
    rw [← BitVec.ofNat_add, ← sibling_copy_start level]
    congr 1
  have field : FieldInputs site prepared (siblingAddress index level.val)
      (siblingDestination ordinal level.val) := by
    refine ⟨before, physical_sibling_source state index _ cursor.heap cursor.node,
      (head.2.2.2 .x21 (by decide)).trans cursor.dest, ?_, ?_, ordinalFit.1, ordinalFit.2.1⟩
    · simpa only [site, sibling_width_exact] using ordinalFit.2.2.1
    · simpa only [site, sibling_width_exact] using ordinalFit.2.2.2
  obtain ⟨copyRun, copyPC, byteProof, untouched⟩ :=
    selected_trace field (aligned_sibling index ordinal level)
  have tailPC : copied.pc = BitVec.ofNat 64 (4096+4*siblingEnd level) := copyPC
  have ranHead : RunsOpeningBlock state prepared 3 :=
    fun fuel coins => execute_sibling_head state level start fuel coins
  have ranTail : RunsOpeningBlock copied done 2 :=
    fun fuel coins => execute_sibling_tail copied level tailPC fuel coins
  have trace := (ranHead.next copyRun).next ranTail
  have kept (reg : Reg) (a : reg ≠ .x6) (b : reg ≠ .x7) (c : reg ≠ .x21) (d : reg ≠ .x31) :
      done.getReg reg = state.getReg reg :=
    (tail.2.2.2.2 reg c a).trans
      ((selected_register site prepared reg d).trans (head.2.2.2 reg b))
  refine ⟨?_, ⟨?_, (kept .x9 (by decide) (by decide) (by decide) (by decide)).trans cursor.heap, ?_, ?_⟩,
    ?_, kept, ?_⟩
  · change RunsOpeningBlock state done (5+siblingCycles level.val)
    rw [show 5+siblingCycles level.val = 3+fieldCycles site+2 by
      rw [show fieldCycles site = siblingCycles level.val from sibling_cycles_exact level]
      omega]
    exact trace
  · have final : done.pc = BitVec.ofNat 64 (4096+4*(siblingEnd level+2)) := by
      change (tailPrefix copied level 2).pc = _
      rw [tail.1, tailPC]
      change BitVec.ofNat 64 _+BitVec.ofNat 64 8 = _
      rw [← BitVec.ofNat_add]
      congr 1
    exact final.trans (lower_pc_next level)
  · apply physical_sibling_parent
    exact (selected_register site prepared .x6 (by decide)).trans
      ((head.2.2.2 .x6 (by decide)).trans cursor.node)
  · apply physical_sibling_destination
    exact (selected_register site prepared .x21 (by decide)).trans ((head.2.2.2 .x21 (by decide)).trans cursor.dest)
  · change ByteCopy state (tailPrefix copied level 2) _ _ _
    simpa only [site, sibling_width_exact] using byteProof.move head.2.1.symm tail.2.1
  · intro address below
    have above : proofBase ≤ siblingDestination ordinal level.val := by unfold siblingDestination recordBase; omega
    have stable := untouched proofBase address below above (by decide)
    have saved : done.mem = copied.mem := tail.2.1
    have reads : prepared.mem = state.mem := head.2.1
    change done.getMem _ = _
    simpa only [MachineState.getMem, saved, reads] using stable

end TwoPermutationPrototype.PackedOpening
