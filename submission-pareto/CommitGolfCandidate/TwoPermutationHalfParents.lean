import CommitGolfCandidate.TwoPermutationPackedParentMeaning
import CommitGolfCandidate.ProjectedMask

/-! The 240-bit level-one parent loop: each parent is the compression call, a halfword
store of x0 over the reply's top 16 bits (keeping 240 digest bits) and both pointer
decrements; the group latch compares x12 against a stop address held in x28. -/

namespace TwoPermutationPrototype.RV64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Sampling
open CommitGolfCandidate (read_buffer_memory_congr checkEvaluation check_evaluation_bind
  check_evaluation_pure write_bits_read_outside write_bits_digest)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
attribute [local irreducible] execute

structure HalfParentWordsAt (image : Image) (pc : Word) : Prop where
  call : ∀ s : MachineState, s.pc=pc → fetch image s=some (.base .ECALL)
  store : ∀ s : MachineState, s.pc=pc+4 → fetch image s=some (.base (.SH .x12 .x0 30))
  source : ∀ s : MachineState, s.pc=pc+8 →
    fetch image s=some (.base (.ADDI .x10 .x10 4032))
  target : ∀ s : MachineState, s.pc=pc+12 →
    fetch image s=some (.base (.ADDI .x12 .x12 4064))

def halfParentStore (s : MachineState) (n : Nat) (answer : BitVec 256) :=
  execInstrBr (parentWritten s n answer) (.SH .x12 .x0 30)

def halfParentAfter (s : MachineState) (n : Nat) (answer : BitVec 256) :=
  execInstrBr (execInstrBr (halfParentStore s n answer) (.ADDI .x10 .x10 4032)) (.ADDI .x12 .x12 4064)

def halfParentsTrace (remaining : Nat) : Nat → MachineState → OracleComp World MachineState
  | 0, state => pure state
  | count+1, state => do
    let answer ← (liftM (World.query (.inr (.inl (parentInput state (remaining+(count+1)))))) : OracleComp World (BitVec 256))
    halfParentsTrace remaining count (halfParentAfter state (remaining+(count+1)) answer)

theorem half_parent_pc (state : MachineState) (n : Nat) (answer : BitVec 256) :
    (halfParentAfter state n answer).pc=state.pc+16 := by
  change (parentWritten state n answer).pc+4+4+4=state.pc+16
  rw [parentWritten,written_pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
  rfl

private theorem register_after_half (s : MachineState) (a : Word) (v : BitVec 16) (r : Reg) :
    (s.setHalfword a v).getReg r=s.getReg r := rfl

private theorem store_register (state : MachineState) (n : Nat) (answer : BitVec 256) (reg : Reg) :
    (halfParentStore state n answer).getReg reg=(parentWritten state n answer).getReg reg := by
  simp only [halfParentStore,execInstrBr,MachineState.getReg_setPC,register_after_half]

private theorem half_after_source (state : MachineState) (n : Nat) (answer : BitVec 256) :
    (halfParentAfter state n answer).getReg .x10=(parentWritten state n answer).getReg .x10+signExtend12 4032 := by
  simp only [halfParentAfter,execInstrBr,MachineState.getReg_setPC,
    MachineState.getReg_setReg_ne _ _ _ _ (show Reg.x12≠Reg.x10 by decide),MachineState.getReg_setReg_eq (show Reg.x10≠Reg.x0 by decide)]
  rw [store_register]

private theorem half_after_target (state : MachineState) (n : Nat) (answer : BitVec 256) :
    (halfParentAfter state n answer).getReg .x12=(parentWritten state n answer).getReg .x12+signExtend12 4064 := by
  simp only [halfParentAfter,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (show Reg.x12≠Reg.x0 by decide),
    MachineState.getReg_setReg_ne _ _ _ _ (show Reg.x10≠Reg.x12 by decide)]
  rw [store_register]

private theorem plain_after_source (state : MachineState) (n : Nat) (answer : BitVec 256) :
    (parentAfter state n answer).getReg .x10=(parentWritten state n answer).getReg .x10+signExtend12 4032 := by
  simp only [parentAfter,execInstrBr,MachineState.getReg_setPC,
    MachineState.getReg_setReg_ne _ _ _ _ (show Reg.x12≠Reg.x10 by decide),MachineState.getReg_setReg_eq (show Reg.x10≠Reg.x0 by decide)]

private theorem plain_after_target (state : MachineState) (n : Nat) (answer : BitVec 256) :
    (parentAfter state n answer).getReg .x12=(parentWritten state n answer).getReg .x12+signExtend12 4064 := by
  simp only [parentAfter,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (show Reg.x12≠Reg.x0 by decide),
    MachineState.getReg_setReg_ne _ _ _ _ (show Reg.x10≠Reg.x12 by decide)]

section opaqueParents
attribute [local irreducible] parentWritten halfParentStore

theorem half_parent_keeps_register (state : MachineState) (n : Nat) (answer : BitVec 256) (reg : Reg)
    (keptSource : .x10≠reg) (keptTarget : .x12≠reg) :
    (halfParentAfter state n answer).getReg reg=state.getReg reg := by
  simp only [halfParentAfter,execInstrBr,MachineState.getReg_setPC,
    MachineState.getReg_setReg_ne _ _ _ _ keptSource,MachineState.getReg_setReg_ne _ _ _ _ keptTarget]
  rw [store_register,parentWritten,CommitGolfCandidate.writeBits_register]

theorem half_next_parent_regs (state : MachineState) (n : Nat) (answer : BitVec 256)
    (regs : ParentRegs state (n+1)) : ParentRegs (halfParentAfter state (n+1) answer) n := by
  have next := next_parent_regs state n answer regs
  constructor
  · rw [half_after_source,← plain_after_source]
    exact next.source
  · rw [half_after_target,← plain_after_target]
    exact next.target
  · exact (half_parent_keeps_register state _ answer .x5 (by decide) (by decide)).trans regs.selector
  · exact (half_parent_keeps_register state _ answer .x11 (by decide) (by decide)).trans regs.size
  · exact (half_parent_keeps_register state _ answer .x13 (by decide) (by decide)).trans regs.primitive
  · exact (half_parent_keeps_register state _ answer .x9 (by decide) (by decide)).trans regs.heap

private theorem half_call_at (image : Image) (s : MachineState) (n fuel : Nat)
    (bound : n < 2^24) (regs : ParentRegs s n)
    (fetched : fetch image s=some (.base .ECALL)) :
    execute image (fuel+1) s true =
      (do let answer ← (liftM (World.query (.inr (.inl (parentInput s n)))) : OracleComp World (BitVec 256))
          let result ← execute image fuel (parentWritten s n answer) true
          return result.charge 8 1) := by
  have source := word_address_value (word := treeWord (2*n)) (by unfold treeWord; omega)
  have target := word_address_value (word := treeWord n) (by unfold treeWord; omega)
  have inputRange : 8*treeWord (2*n)+64 ≤ MEMORY_BYTES := by unfold treeWord MEMORY_BYTES; omega
  have outputRange : 8*treeWord n+32 ≤ MEMORY_BYTES := by unfold treeWord MEMORY_BYTES; omega
  have query : oracleInput s=some (.inl (parentInput s n)) := by
    have kind : (s.getReg .x13).toNat=0 := by rw [regs.primitive]; rfl
    unfold oracleInput
    dsimp only
    rw [kind]
    simp [regs.source,regs.target,regs.size,COMPRESSION_INPUT_LENGTH,COMPRESSION_OUTPUT_LENGTH,
      rangeValid,source,target,inputRange,outputRange,parentInput]
  simp [execute,fetched,regs.selector,query,writeOracleAnswer,regs.target,parentWritten,
    oracleCycles,COMPRESSION_CYCLES]
  rfl

theorem half_parent_step (image : Image) (s : MachineState) (n fuel : Nat) (pc : Word)
    (here : s.pc=pc) (bound : n<2^24) (regs : ParentRegs s n)
    (fetched : HalfParentWordsAt image pc) :
    execute image (4+fuel) s true =
      (do let answer ← (liftM (World.query (.inr (.inl (parentInput s n)))) : OracleComp World (BitVec 256))
          let result ← execute image fuel (halfParentAfter s n answer) true
          return result.charge 11 1) := by
  rw [show 4+fuel=(fuel+3)+1 by omega,half_call_at image s n _ bound regs (fetched.call s here)]
  apply bind_congr_of_forall_mem_support
  intro answer _
  let first := parentWritten s n answer
  let stored := halfParentStore s n answer
  let moved := execInstrBr stored (.ADDI .x10 .x10 4032)
  have firstPC : first.pc=pc+4 := by simp only [first,parentWritten,written_pc,here]
  have storedPC : stored.pc=pc+8 := by
    unfold stored halfParentStore
    change first.pc+4=_
    rw [firstPC,BitVec.add_assoc]
    rfl
  have movedPC : moved.pc=pc+12 := by
    change stored.pc+4=_
    rw [storedPC,BitVec.add_assoc]
    rfl
  have target : first.getReg .x12=wordAddress (treeWord n) := by
    unfold first parentWritten
    rw [CommitGolfCandidate.writeBits_register,regs.target]
  have address : first.getReg .x12 + signExtend12 30 = BitVec.ofNat 64 (8*treeWord n+30) := by
    rw [target]
    change BitVec.ofNat 64 (8*treeWord n)+BitVec.ofNat 64 30=_
    rw [←BitVec.ofNat_add]
  have limit : 8*treeWord n+32 ≤ MEMORY_BYTES := by unfold MEMORY_BYTES treeWord; omega
  have address64 : 8*treeWord n+30<2^64 := by unfold MEMORY_BYTES at limit; omega
  have valid : accessValid (BitVec.ofNat 64 (8*treeWord n+30)) 2=true := by
    have nat : (BitVec.ofNat 64 (8*treeWord n+30)).toNat=8*treeWord n+30 := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt address64]
    simp only [accessValid,rangeValid,nat,Bool.and_eq_true,decide_eq_true_eq]
    constructor <;> omega
  have store : ordinaryStep first (.base (.SH .x12 .x0 30))=some stored := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,address,valid,↓reduceIte]
    unfold stored halfParentStore
    rfl
  rw [CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetched.store first firstPC) store,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetched.source stored storedPC)
      (show ordinaryStep stored _=some moved from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetched.target moved movedPC)
      (show ordinaryStep moved _=some (halfParentAfter s n answer) from rfl)]
  simp [instructionCycles,Execution.charge,←Nat.add_assoc]

def halfParentPC (base : Word) (slot : Nat) : Word := base+BitVec.ofNat 64 (16*slot)

private theorem half_parent_pc_succ (base : Word) (slot : Nat) :
    halfParentPC base slot+16=halfParentPC base (slot+1) := by
  change base+BitVec.ofNat 64 (16*slot)+BitVec.ofNat 64 16 =
    base+BitVec.ofNat 64 (16*(slot+1))
  rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [show 16*slot+16=16*(slot+1) by omega]

theorem half_parent_segment (image : Image) (base : Word) (span : Nat)
    (fetches : ∀ i < span, HalfParentWordsAt image (halfParentPC base i))
    (remaining count slot fuel : Nat) (s : MachineState)
    (bound : remaining+count<2^24) (inside : slot+count ≤ span)
    (regs : ParentRegs s (remaining+count)) (pc : s.pc=halfParentPC base slot) :
    execute image (4*count+fuel) s true =
      (do let mid ← halfParentsTrace remaining count s
          let result ← execute image fuel mid true
          return result.charge (11*count) count) := by
  induction count generalizing slot s with
  | zero => simp [halfParentsTrace,Execution.charge]
  | succ count ih =>
    rw [show 4*(count+1)+fuel=4+(4*count+fuel) by omega,
      half_parent_step image s _ _ _ pc bound regs (fetches slot (by omega))]
    simp only [halfParentsTrace,bind_assoc]
    apply bind_congr_of_forall_mem_support
    intro answer _
    have next := half_next_parent_regs s (remaining+count) answer (by simpa only [Nat.add_assoc] using regs)
    have atNext := (half_parent_pc s (remaining+(count+1)) answer).trans
      ((congrArg (·+16) pc).trans (half_parent_pc_succ base slot))
    rw [ih (slot+1) _ (by omega) (by omega) (by simpa only [Nat.add_assoc] using next) atNext]
    simp [Execution.charge,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem half_parent_segment_post (base : Word) (remaining count slot : Nat) (stop : Word)
    (s : MachineState) (regs : ParentRegs s (remaining+count)) (pc : s.pc=halfParentPC base slot)
    (stopReg : s.getReg .x28=stop)
    {out : MachineState} (reached : out ∈ support (halfParentsTrace remaining count s)) :
    ParentRegs out remaining ∧ out.pc=halfParentPC base (slot+count) ∧ out.getReg .x28=stop ∧
      out.getReg .x8=s.getReg .x8 ∧ out.getReg .x30=s.getReg .x30 := by
  induction count generalizing slot s with
  | zero =>
    simp only [halfParentsTrace,support_pure,Set.mem_singleton_iff] at reached
    subst out
    exact ⟨regs,pc,stopReg,rfl,rfl⟩
  | succ count ih =>
    simp only [halfParentsTrace,mem_support_bind_iff] at reached
    obtain ⟨answer,_,tail⟩ := reached
    have next := half_next_parent_regs s (remaining+count) answer (by simpa only [Nat.add_assoc] using regs)
    have atNext := (half_parent_pc s (remaining+(count+1)) answer).trans
      ((congrArg (·+16) pc).trans (half_parent_pc_succ base slot))
    rw [show slot+(count+1)=slot+1+count by omega]
    have keep28 := half_parent_keeps_register s (remaining+(count+1)) answer .x28 (by decide) (by decide)
    have keep8 := half_parent_keeps_register s (remaining+(count+1)) answer .x8 (by decide) (by decide)
    have keep30 := half_parent_keeps_register s (remaining+(count+1)) answer .x30 (by decide) (by decide)
    obtain ⟨a,b,c,d,e⟩ := ih (slot+1) _ (by simpa only [Nat.add_assoc] using next) atNext
      (keep28.trans stopReg) tail
    exact ⟨a,b,c,d.trans keep8,e.trans keep30⟩

/-! The latch: `BEQ x12 x28 8` leaves after the group that reaches the stop node. -/

structure HalfParentControl (image : Image) (base : Word) (span : Nat) where
  backOffset : BitVec 21
  backTarget : halfParentPC base span+4+signExtend21 backOffset=base
  branch : ∀ state : MachineState, state.pc=halfParentPC base span →
    fetch image state=some (.base (.BEQ .x12 .x28 8))
  jump : ∀ state : MachineState, state.pc=halfParentPC base span+4 →
    fetch image state=some (.base (.JAL .x0 backOffset))

def halfParentNextPC (base : Word) (span left : Nat) : Word :=
  if left=0 then halfParentPC base span+8 else base

private theorem half_at_stop (state : MachineState) (stop left : Nat)
    (limit : stop+left<2^24) (regs : ParentRegs state (stop+left))
    (stopReg : state.getReg .x28=wordAddress (treeWord stop)) :
    state.getReg .x12=state.getReg .x28 ↔ left=0 := by
  rw [regs.target,stopReg]
  constructor
  · intro same
    have index := wordAddress_injective_of_bound (a := treeWord (stop+left)) (b := treeWord stop)
      (by unfold treeWord; omega) (by unfold treeWord; omega) same
    unfold treeWord at index
    omega
  · rintro rfl
    rfl

theorem half_parent_latch (image : Image) (base : Word) (span : Nat)
    (control : HalfParentControl image base span) (stop left fuel : Nat) (state : MachineState)
    (bound : stop+left<2^24) (regs : ParentRegs state (stop+left))
    (stopReg : state.getReg .x28=wordAddress (treeWord stop)) (pc : state.pc=halfParentPC base span) :
    execute image (longParentLatchCost left+fuel) state true =
      (do let result ← execute image fuel (state.setPC (halfParentNextPC base span left)) true
          return result.charge (longParentLatchCost left) 0) := by
  have equal := half_at_stop state stop left bound regs stopReg
  by_cases last : left=0
  · have branch : ordinaryStep state (.base (.BEQ .x12 .x28 8)) =
        some (state.setPC (halfParentPC base span+8)) := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,equal.mpr last,signExtend13]
    rw [longParentLatchCost,if_pos last,halfParentNextPC,if_pos last,Nat.add_comm 1 fuel,
      CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (control.branch state pc) branch]
    rfl
  · let branchState := state.setPC (halfParentPC base span+4)
    have different : state.getReg .x12≠state.getReg .x28 := fun same => last (equal.mp same)
    have branch : ordinaryStep state (.base (.BEQ .x12 .x28 8))=some branchState := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,different,branchState]
    have jump : ordinaryStep branchState (.base (.JAL .x0 control.backOffset)) =
        some (state.setPC base) := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,branchState,
        MachineState.setReg,MachineState.setPC]
      exact control.backTarget
    have branchPC : branchState.pc=halfParentPC base span+4 := rfl
    rw [longParentLatchCost,if_neg last,halfParentNextPC,if_neg last,
      show 2+fuel=(fuel+1)+1 by omega,
      CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (control.branch state pc) branch,
      CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (control.jump branchState branchPC) jump]
    simp [instructionCycles,Execution.charge,←Nat.add_assoc]

def halfParentGroups (base : Word) (span stop : Nat) :
    Nat → MachineState → OracleComp World MachineState
  | 0, state => pure state
  | groups+1, state => do
    let body ← halfParentsTrace (stop+span*groups) span state
    halfParentGroups base span stop groups (body.setPC (halfParentNextPC base span (span*groups)))

def halfCount (baseCost span groups : Nat) : Nat :=
  baseCost*span*groups + (if groups=0 then 0 else 2*groups-1)

private theorem half_count_step (baseCost span groups : Nat) (positive : 0<span) :
    halfCount baseCost span (groups+1) =
      baseCost*span+longParentLatchCost (span*groups)+halfCount baseCost span groups := by
  cases groups with
  | zero => simp [halfCount,longParentLatchCost]
  | succ groups =>
    have nonzero : span*(groups+1)≠0 := Nat.ne_of_gt (Nat.mul_pos positive (Nat.succ_pos _))
    simp only [halfCount,longParentLatchCost,Nat.succ_ne_zero,ite_false,nonzero]
    rw [Nat.mul_succ (baseCost*span) (groups+1)]
    omega

theorem half_count_eq (baseCost span groups : Nat) (positive : 0 < groups) :
    halfCount baseCost span groups = baseCost*span*groups + (2*groups-1) := by
  simp [halfCount, Nat.pos_iff_ne_zero.mp positive]

theorem half_group_execution (image : Image) (base : Word) (span stop : Nat)
    (fetches : ∀ i < span, HalfParentWordsAt image (halfParentPC base i))
    (control : HalfParentControl image base span) (positive : 0<span)
    (groups fuel : Nat) (state : MachineState) (bound : stop+span*groups<2^24)
    (regs : ParentRegs state (stop+span*groups))
    (stopReg : state.getReg .x28=wordAddress (treeWord stop)) (pc : 0<groups → state.pc=base) :
    execute image (halfCount 4 span groups+fuel) state true =
      (do let out ← halfParentGroups base span stop groups state
          let result ← execute image fuel out true
          return result.charge (halfCount 11 span groups) (span*groups)) := by
  induction groups generalizing state with
  | zero => simp [halfParentGroups,halfCount,Execution.charge]
  | succ groups ih =>
    rw [Nat.mul_succ] at bound regs
    have enter : state.pc=halfParentPC base 0 := by
      rw [pc (by omega)]
      simp [halfParentPC]
    rw [half_count_step 4 span groups positive,
      show 4*span+longParentLatchCost (span*groups)+halfCount 4 span groups+fuel =
        4*span+(longParentLatchCost (span*groups)+(halfCount 4 span groups+fuel)) by omega,
      half_parent_segment image base span fetches (stop+span*groups) span 0 _ state (by omega)
        (by omega) (by simpa only [Nat.add_assoc] using regs) enter]
    simp only [halfParentGroups,bind_assoc]
    apply bind_congr_of_forall_mem_support
    intro body reached
    have after := half_parent_segment_post base (stop+span*groups) span 0 _ state
      (by simpa only [Nat.add_assoc] using regs) enter stopReg reached
    have ending : body.pc=halfParentPC base span := by simpa only [Nat.zero_add] using after.2.1
    rw [half_parent_latch image base span control stop (span*groups) _ body (by omega) after.1
      after.2.2.1 ending]
    let next := body.setPC (halfParentNextPC base span (span*groups))
    have continued : ParentRegs next (stop+span*groups) :=
      ⟨after.1.source,after.1.target,after.1.selector,after.1.size,after.1.primitive,after.1.heap⟩
    have again (notLast : 0<groups) : next.pc=base := by
      have notZero : span*groups≠0 := Nat.ne_of_gt (Nat.mul_pos positive notLast)
      simp only [next,MachineState.setPC,halfParentNextPC,notZero,ite_false]
    rw [show body.setPC (halfParentNextPC base span (span*groups))=next from rfl,
      ih next (by omega) continued after.2.2.1 again,half_count_step 11 span groups positive]
    simp [Execution.charge,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.mul_succ]

theorem half_groups_post (base : Word) (span stop groups : Nat) (state : MachineState)
    (positive : 0<span) (entry : 0<groups → state.pc=base)
    (regs : ParentRegs state (stop+span*groups)) (stopReg : state.getReg .x28=wordAddress (treeWord stop))
    {out : MachineState} (reached : out ∈ support (halfParentGroups base span stop groups state)) :
    ParentRegs out stop ∧ (0<groups → out.pc=halfParentPC base span+8) ∧
      out.getReg .x8=state.getReg .x8 ∧ out.getReg .x30=state.getReg .x30 := by
  induction groups generalizing state with
  | zero =>
    simp only [halfParentGroups,support_pure,Set.mem_singleton_iff] at reached
    subst out
    exact ⟨by simpa only [Nat.mul_zero,Nat.add_zero] using regs,by omega,rfl,rfl⟩
  | succ groups ih =>
    simp only [halfParentGroups,mem_support_bind_iff] at reached
    obtain ⟨body,path,tail⟩ := reached
    have start : state.pc=halfParentPC base 0 := by
      rw [entry (by omega)]
      simp [halfParentPC]
    have ready : ParentRegs state (stop+span*groups+span) := by
      simpa only [Nat.mul_succ,Nat.add_assoc] using regs
    have after := half_parent_segment_post base (stop+span*groups) span 0 _ state ready start stopReg path
    let next := body.setPC (halfParentNextPC base span (span*groups))
    have stillReady : ParentRegs next (stop+span*groups) :=
      ⟨after.1.source,after.1.target,after.1.selector,after.1.size,after.1.primitive,after.1.heap⟩
    have again (notLast : 0<groups) : next.pc=base := by
      have notZero : span*groups≠0 := Nat.ne_of_gt (Nat.mul_pos positive notLast)
      simp only [next,MachineState.setPC,halfParentNextPC,notZero,ite_false]
    have rest := ih next again stillReady after.2.2.1 tail
    refine ⟨rest.1,fun _ => ?_,rest.2.2.1.trans after.2.2.2.1,rest.2.2.2.trans after.2.2.2.2⟩
    by_cases last : groups=0
    · subst groups
      simp only [halfParentGroups,support_pure,Set.mem_singleton_iff] at tail
      rw [tail]
      simp [halfParentNextPC,MachineState.setPC]
    · exact rest.2.1 (Nat.pos_of_ne_zero last)

end opaqueParents

/-! Meaning: every half parent stores the 240-bit padded reply. -/

attribute [local irreducible] writeBits checkEvaluation readBuffer

theorem half_parent_memory (state : MachineState) (n : Nat) (answer : BitVec 256)
    (regs : ParentRegs state n) (inside : n<2^24) :
    (halfParentAfter state n answer).mem=(parentWritten state n (CommitGolfCandidate.ShortTree.pad240 answer)).mem := by
  have base : wordAddress (treeWord n) = BitVec.ofNat 64 (8*treeWord n) := rfl
  have target : (parentWritten state n answer).getReg .x12 = BitVec.ofNat 64 (8*treeWord n) := by
    rw [parentWritten,CommitGolfCandidate.writeBits_register,regs.target]
    rfl
  have address : (parentWritten state n answer).getReg .x12 + signExtend12 30 =
      BitVec.ofNat 64 (8*treeWord n+30) := by
    rw [target]
    change BitVec.ofNat 64 (8*treeWord n)+BitVec.ofNat 64 30=_
    rw [←BitVec.ofNat_add]
  have value : ((parentWritten state n answer).getReg .x0).truncate 16 = 0 := rfl
  have step1 : (halfParentAfter state n answer).mem=(halfParentStore state n answer).mem := rfl
  have step2 : (halfParentStore state n answer).mem =
      ((parentWritten state n answer).setHalfword (BitVec.ofNat 64 (8*treeWord n+30)) 0).mem := by
    rw [← address, ← value]
    rfl
  rw [step1,step2,parentWritten,parentWritten,base]
  exact CommitGolfCandidate.ShortTree.half_reply_memory state (8*treeWord n) answer (by omega)
    (by unfold treeWord; omega)

theorem half_parent_content_step (oracle : Oracle) (s : MachineState) (heap : Nat → BitVec 256)
    (salts : Index → BitVec 128) (n : Nat) (inside : n+1<LENGTH)
    (here : heap (n+1)=CommitGolfCandidate.ShortTree.pad240
      (oracle.compression (heap (2*(n+1)+1) ++ heap (2*(n+1)))))
    (prior : ParentContent s heap salts (n+1)) (regs : ParentRegs s (n+1)) :
    ParentContent (halfParentAfter s (n+1) (oracle.compression (parentInput s (n+1)))) heap salts n := by
  let cur := n+1
  let raw : BitVec 256 := oracle.compression (parentInput s cur)
  let reply := CommitGolfCandidate.ShortTree.pad240 raw
  have intBound : n+1<2^24 := inside
  have memory : (halfParentAfter s cur raw).mem=(parentWritten s cur reply).mem :=
    half_parent_memory s cur raw regs inside
  have writeRange : 8*treeWord cur+32 ≤ 2^64 := by dsimp [treeWord,cur];omega
  constructor
  · intro j larger small
    unfold nodeDigest
    rw [read_buffer_memory_congr _ (parentWritten s cur reply) memory]
    by_cases last : j=cur
    · subst j
      have written := write_bits_digest (bits := 256) s (8*treeWord cur) 0 reply (by decide) (by decide)
      simp only [Nat.add_zero,Nat.mul_zero,BitVec.extractLsb'_eq_self] at written
      apply written.trans
      unfold reply raw
      rw [child_pair,prior.nodes (2*cur+1) (by dsimp [cur];omega) (by dsimp [cur];omega),
        prior.nodes (2*cur) (by dsimp [cur];omega) (by dsimp [cur];omega),here]
    · have diff : cur<j := by dsimp [cur] at *;omega
      apply Eq.trans _ (prior.nodes j diff small)
      apply write_bits_read_outside (bits := 256) s reply (8*treeWord cur) (8*treeWord j) 32 writeRange
      · change j<2*2^24 at small;unfold treeWord;omega
      · right;unfold treeWord;omega
  · intro i
    apply Eq.trans _ (prior.nonces i)
    unfold nonceBuffer
    rw [read_buffer_memory_congr _ (parentWritten s cur reply) memory]
    apply write_bits_read_outside (bits := 256) s reply (8*treeWord cur) (8*leafSalt i.val) 16 writeRange
    · have small : i.val<2^24 := i.isLt;unfold leafSalt;omega
    · right;dsimp [treeWord,leafSalt,cur];omega

theorem half_sequence_semantics (oracle : Oracle) (state : MachineState) (heap : Nat → BitVec 256)
    (salts : Index → BitVec 128) (remaining count : Nat) (inside : remaining+count<LENGTH)
    (tree : ∀ node, remaining<node → node≤remaining+count →
      heap node=CommitGolfCandidate.ShortTree.pad240 (oracle.compression (heap (2*node+1) ++ heap (2*node))))
    (prior : ParentContent state heap salts (remaining+count))
    (regs : ParentRegs state (remaining+count)) :
    let result := (checkEvaluation oracle (halfParentsTrace remaining count state)).1
    ParentContent result heap salts remaining ∧ ParentRegs result remaining := by
  induction count generalizing state with
  | zero =>
    simpa only [halfParentsTrace,check_evaluation_pure,Nat.add_zero] using And.intro prior regs
  | succ count ih =>
    rw [halfParentsTrace,check_evaluation_bind]
    have evaluated : checkEvaluation oracle (liftM
        (World.query (.inr (.inl (parentInput state (remaining+(count+1)))))) : OracleComp World (BitVec 256)) =
          (oracle.compression (parentInput state (remaining+(count+1))),1) :=
      CommitGolfCandidate.check_evaluation_public oracle _
    rw [evaluated]
    apply ih _ (by omega) (fun node lo hi => tree node lo (by omega))
    · exact half_parent_content_step oracle state heap salts (remaining+count) (by omega)
        (tree _ (by omega) (by omega)) prior regs
    · exact half_next_parent_regs state (remaining+count) _ regs

theorem half_parent_content (oracle : Oracle) (base : Word) (span stop groups : Nat)
    (state : MachineState) (heap : Nat → BitVec 256) (salts : Index → BitVec 128)
    (inside : stop+span*groups < LENGTH)
    (tree : ∀ node, stop<node → node ≤ stop+span*groups →
      heap node=CommitGolfCandidate.ShortTree.pad240 (oracle.compression (heap (2*node+1) ++ heap (2*node))))
    (prior : ParentContent state heap salts (stop+span*groups)) (regs : ParentRegs state (stop+span*groups)) :
    ParentContent (checkEvaluation oracle (halfParentGroups base span stop groups state)).1 heap salts stop := by
  induction groups generalizing state with
  | zero => simpa only [halfParentGroups,check_evaluation_pure,Nat.mul_zero,Nat.add_zero] using prior
  | succ groups ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at inside prior regs
    have body := half_sequence_semantics oracle state heap salts (stop+span*groups) span inside
      (fun node lo hi => tree node (by omega) (by rw [Nat.mul_succ]; omega)) prior regs
    rw [halfParentGroups,check_evaluation_bind]
    apply ih _ (by omega) (fun node lo hi => tree node lo (by rw [Nat.mul_succ]; omega))
    · exact content_setpc _ _ heap salts (stop+span*groups) body.1
    · exact ⟨body.2.source,body.2.target,body.2.selector,body.2.size,body.2.primitive,body.2.heap⟩

theorem counted_half_parents (oracle : Oracle) (state : MachineState) (remaining count : Nat) :
    RunPublic oracle (halfParentsTrace remaining count state) count := by
  induction count generalizing state with
  | zero => exact run_pure_public oracle state
  | succ count ih =>
    rw [halfParentsTrace]
    simpa only [Nat.add_comm 1 count] using
      (run_bind_public oracle (liftM (World.query (.inr (.inl (parentInput state (remaining+(count+1)))))) :
        OracleComp World (BitVec 256))
        (fun answer => halfParentsTrace remaining count (halfParentAfter state (remaining+(count+1)) answer))
        1 count (run_query_public ..) (fun _ => ih _))

theorem counted_half_groups (oracle : Oracle) (base : Word) (span stop groups : Nat)
    (state : MachineState) :
    RunPublic oracle (halfParentGroups base span stop groups state) (span*groups) := by
  induction groups generalizing state with
  | zero => exact run_pure_public oracle state
  | succ groups ih =>
    rw [halfParentGroups, show span*(groups+1)=span+span*groups by rw [Nat.mul_succ,Nat.add_comm]]
    exact run_bind_public oracle _ _ span (span*groups) (counted_half_parents ..) (fun out => ih _)

end TwoPermutationPrototype.RV64
