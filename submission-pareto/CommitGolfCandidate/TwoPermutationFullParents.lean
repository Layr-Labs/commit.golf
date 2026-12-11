import CommitGolfCandidate.TwoPermutationHalfParents

/-! The full-width (256-bit) level-one parent loop: each parent is the compression call and
both pointer decrements (no projection store); the group latch compares x12 against a stop
address held in x31. -/

namespace TwoPermutationPrototype.RV64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Sampling
open CommitGolfCandidate (read_buffer_memory_congr checkEvaluation check_evaluation_bind
  check_evaluation_pure write_bits_read_outside write_bits_digest)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
attribute [local irreducible] execute

structure FullParentWordsAt (image : Image) (pc : Word) : Prop where
  call : ∀ s : MachineState, s.pc=pc → fetch image s=some (.base .ECALL)
  source : ∀ s : MachineState, s.pc=pc+4 →
    fetch image s=some (.base (.ADDI .x10 .x10 4032))
  target : ∀ s : MachineState, s.pc=pc+8 →
    fetch image s=some (.base (.ADDI .x12 .x12 4064))

def fullParentsTrace (remaining : Nat) : Nat → MachineState → OracleComp World MachineState
  | 0, state => pure state
  | count+1, state => do
    let answer ← (liftM (World.query (.inr (.inl (parentInput state (remaining+(count+1)))))) : OracleComp World (BitVec 256))
    fullParentsTrace remaining count (parentAfter state (remaining+(count+1)) answer)

section opaqueParents
attribute [local irreducible] parentWritten

theorem full_parent_keeps_register (state : MachineState) (n : Nat) (answer : BitVec 256) (reg : Reg)
    (keptSource : .x10≠reg) (keptTarget : .x12≠reg) :
    (parentAfter state n answer).getReg reg=state.getReg reg := by
  simp only [parentAfter,execInstrBr,MachineState.getReg_setPC,
    MachineState.getReg_setReg_ne _ _ _ _ keptSource,MachineState.getReg_setReg_ne _ _ _ _ keptTarget]
  rw [parentWritten,CommitGolfCandidate.writeBits_register]

private theorem full_call_at (image : Image) (s : MachineState) (n fuel : Nat)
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

theorem full_parent_step (image : Image) (s : MachineState) (n fuel : Nat) (pc : Word)
    (here : s.pc=pc) (bound : n<2^24) (regs : ParentRegs s n)
    (fetched : FullParentWordsAt image pc) :
    execute image (3+fuel) s true =
      (do let answer ← (liftM (World.query (.inr (.inl (parentInput s n)))) : OracleComp World (BitVec 256))
          let result ← execute image fuel (parentAfter s n answer) true
          return result.charge 10 1) := by
  rw [show 3+fuel=(fuel+2)+1 by omega,full_call_at image s n _ bound regs (fetched.call s here)]
  apply bind_congr_of_forall_mem_support
  intro answer _
  let first := parentWritten s n answer
  let moved := execInstrBr first (.ADDI .x10 .x10 4032)
  have firstPC : first.pc=pc+4 := by simp only [first,parentWritten,written_pc,here]
  have movedPC : moved.pc=pc+8 := by
    change first.pc+4=_
    rw [firstPC,BitVec.add_assoc]
    rfl
  rw [CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetched.source first firstPC)
      (show ordinaryStep first _=some moved from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetched.target moved movedPC)
      (show ordinaryStep moved _=some (parentAfter s n answer) from rfl)]
  simp [instructionCycles,Execution.charge,←Nat.add_assoc]

def fullParentPC (base : Word) (slot : Nat) : Word := base+BitVec.ofNat 64 (12*slot)

private theorem full_parent_pc_succ (base : Word) (slot : Nat) :
    fullParentPC base slot+12=fullParentPC base (slot+1) := by
  change base+BitVec.ofNat 64 (12*slot)+BitVec.ofNat 64 12 =
    base+BitVec.ofNat 64 (12*(slot+1))
  rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [show 12*slot+12=12*(slot+1) by omega]

theorem full_parent_segment (image : Image) (base : Word) (span : Nat)
    (fetches : ∀ i < span, FullParentWordsAt image (fullParentPC base i))
    (remaining count slot fuel : Nat) (s : MachineState)
    (bound : remaining+count<2^24) (inside : slot+count ≤ span)
    (regs : ParentRegs s (remaining+count)) (pc : s.pc=fullParentPC base slot) :
    execute image (3*count+fuel) s true =
      (do let mid ← fullParentsTrace remaining count s
          let result ← execute image fuel mid true
          return result.charge (10*count) count) := by
  induction count generalizing slot s with
  | zero => simp [fullParentsTrace,Execution.charge]
  | succ count ih =>
    rw [show 3*(count+1)+fuel=3+(3*count+fuel) by omega,
      full_parent_step image s _ _ _ pc bound regs (fetches slot (by omega))]
    simp only [fullParentsTrace,bind_assoc]
    apply bind_congr_of_forall_mem_support
    intro answer _
    have next := next_parent_regs s (remaining+count) answer (by simpa only [Nat.add_assoc] using regs)
    have atNext := (parent_pc s (remaining+(count+1)) answer).trans
      ((congrArg (·+12) pc).trans (full_parent_pc_succ base slot))
    rw [ih (slot+1) _ (by omega) (by omega) (by simpa only [Nat.add_assoc] using next) atNext]
    simp [Execution.charge,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem full_parent_segment_post (base : Word) (remaining count slot : Nat) (stop : Word)
    (s : MachineState) (regs : ParentRegs s (remaining+count)) (pc : s.pc=fullParentPC base slot)
    (stopReg : s.getReg .x31=stop)
    {out : MachineState} (reached : out ∈ support (fullParentsTrace remaining count s)) :
    ParentRegs out remaining ∧ out.pc=fullParentPC base (slot+count) ∧ out.getReg .x31=stop ∧
      out.getReg .x8=s.getReg .x8 := by
  induction count generalizing slot s with
  | zero =>
    simp only [fullParentsTrace,support_pure,Set.mem_singleton_iff] at reached
    subst out
    exact ⟨regs,pc,stopReg,rfl⟩
  | succ count ih =>
    simp only [fullParentsTrace,mem_support_bind_iff] at reached
    obtain ⟨answer,_,tail⟩ := reached
    have next := next_parent_regs s (remaining+count) answer (by simpa only [Nat.add_assoc] using regs)
    have atNext := (parent_pc s (remaining+(count+1)) answer).trans
      ((congrArg (·+12) pc).trans (full_parent_pc_succ base slot))
    rw [show slot+(count+1)=slot+1+count by omega]
    have keep31 := full_parent_keeps_register s (remaining+(count+1)) answer .x31 (by decide) (by decide)
    have keep8 := full_parent_keeps_register s (remaining+(count+1)) answer .x8 (by decide) (by decide)
    obtain ⟨a,b,c,d⟩ := ih (slot+1) _ (by simpa only [Nat.add_assoc] using next) atNext
      (keep31.trans stopReg) tail
    exact ⟨a,b,c,d.trans keep8⟩

/-! The latch: `BEQ x12 x31 8` leaves after the group that reaches the stop node. -/

structure FullParentControl (image : Image) (base : Word) (span : Nat) where
  backOffset : BitVec 21
  backTarget : fullParentPC base span+4+signExtend21 backOffset=base
  branch : ∀ state : MachineState, state.pc=fullParentPC base span →
    fetch image state=some (.base (.BEQ .x12 .x31 8))
  jump : ∀ state : MachineState, state.pc=fullParentPC base span+4 →
    fetch image state=some (.base (.JAL .x0 backOffset))

def fullParentNextPC (base : Word) (span left : Nat) : Word :=
  if left=0 then fullParentPC base span+8 else base

private theorem full_at_stop (state : MachineState) (stop left : Nat)
    (limit : stop+left<2^24) (regs : ParentRegs state (stop+left))
    (stopReg : state.getReg .x31=wordAddress (treeWord stop)) :
    state.getReg .x12=state.getReg .x31 ↔ left=0 := by
  rw [regs.target,stopReg]
  constructor
  · intro same
    have index := wordAddress_injective_of_bound (a := treeWord (stop+left)) (b := treeWord stop)
      (by unfold treeWord; omega) (by unfold treeWord; omega) same
    unfold treeWord at index
    omega
  · rintro rfl
    rfl

theorem full_parent_latch (image : Image) (base : Word) (span : Nat)
    (control : FullParentControl image base span) (stop left fuel : Nat) (state : MachineState)
    (bound : stop+left<2^24) (regs : ParentRegs state (stop+left))
    (stopReg : state.getReg .x31=wordAddress (treeWord stop)) (pc : state.pc=fullParentPC base span) :
    execute image (longParentLatchCost left+fuel) state true =
      (do let result ← execute image fuel (state.setPC (fullParentNextPC base span left)) true
          return result.charge (longParentLatchCost left) 0) := by
  have equal := full_at_stop state stop left bound regs stopReg
  by_cases last : left=0
  · have branch : ordinaryStep state (.base (.BEQ .x12 .x31 8)) =
        some (state.setPC (fullParentPC base span+8)) := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,equal.mpr last,signExtend13]
    rw [longParentLatchCost,if_pos last,fullParentNextPC,if_pos last,Nat.add_comm 1 fuel,
      CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (control.branch state pc) branch]
    rfl
  · let branchState := state.setPC (fullParentPC base span+4)
    have different : state.getReg .x12≠state.getReg .x31 := fun same => last (equal.mp same)
    have branch : ordinaryStep state (.base (.BEQ .x12 .x31 8))=some branchState := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,different,branchState]
    have jump : ordinaryStep branchState (.base (.JAL .x0 control.backOffset)) =
        some (state.setPC base) := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,branchState,
        MachineState.setReg,MachineState.setPC]
      exact control.backTarget
    have branchPC : branchState.pc=fullParentPC base span+4 := rfl
    rw [longParentLatchCost,if_neg last,fullParentNextPC,if_neg last,
      show 2+fuel=(fuel+1)+1 by omega,
      CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (control.branch state pc) branch,
      CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (control.jump branchState branchPC) jump]
    simp [instructionCycles,Execution.charge,←Nat.add_assoc]

def fullParentGroups (base : Word) (span stop : Nat) :
    Nat → MachineState → OracleComp World MachineState
  | 0, state => pure state
  | groups+1, state => do
    let body ← fullParentsTrace (stop+span*groups) span state
    fullParentGroups base span stop groups (body.setPC (fullParentNextPC base span (span*groups)))

private theorem full_count_step (baseCost span groups : Nat) (positive : 0<span) :
    halfCount baseCost span (groups+1) =
      baseCost*span+longParentLatchCost (span*groups)+halfCount baseCost span groups := by
  cases groups with
  | zero => simp [halfCount,longParentLatchCost]
  | succ groups =>
    have nonzero : span*(groups+1)≠0 := Nat.ne_of_gt (Nat.mul_pos positive (Nat.succ_pos _))
    simp only [halfCount,longParentLatchCost,Nat.succ_ne_zero,ite_false,nonzero]
    rw [Nat.mul_succ (baseCost*span) (groups+1)]
    omega

theorem full_group_execution (image : Image) (base : Word) (span stop : Nat)
    (fetches : ∀ i < span, FullParentWordsAt image (fullParentPC base i))
    (control : FullParentControl image base span) (positive : 0<span)
    (groups fuel : Nat) (state : MachineState) (bound : stop+span*groups<2^24)
    (regs : ParentRegs state (stop+span*groups))
    (stopReg : state.getReg .x31=wordAddress (treeWord stop)) (pc : 0<groups → state.pc=base) :
    execute image (halfCount 3 span groups+fuel) state true =
      (do let out ← fullParentGroups base span stop groups state
          let result ← execute image fuel out true
          return result.charge (halfCount 10 span groups) (span*groups)) := by
  induction groups generalizing state with
  | zero => simp [fullParentGroups,halfCount,Execution.charge]
  | succ groups ih =>
    rw [Nat.mul_succ] at bound regs
    have enter : state.pc=fullParentPC base 0 := by
      rw [pc (by omega)]
      simp [fullParentPC]
    rw [full_count_step 3 span groups positive,
      show 3*span+longParentLatchCost (span*groups)+halfCount 3 span groups+fuel =
        3*span+(longParentLatchCost (span*groups)+(halfCount 3 span groups+fuel)) by omega,
      full_parent_segment image base span fetches (stop+span*groups) span 0 _ state (by omega)
        (by omega) (by simpa only [Nat.add_assoc] using regs) enter]
    simp only [fullParentGroups,bind_assoc]
    apply bind_congr_of_forall_mem_support
    intro body reached
    have after := full_parent_segment_post base (stop+span*groups) span 0 _ state
      (by simpa only [Nat.add_assoc] using regs) enter stopReg reached
    have ending : body.pc=fullParentPC base span := by simpa only [Nat.zero_add] using after.2.1
    rw [full_parent_latch image base span control stop (span*groups) _ body (by omega) after.1
      after.2.2.1 ending]
    let next := body.setPC (fullParentNextPC base span (span*groups))
    have continued : ParentRegs next (stop+span*groups) :=
      ⟨after.1.source,after.1.target,after.1.selector,after.1.size,after.1.primitive,after.1.heap⟩
    have again (notLast : 0<groups) : next.pc=base := by
      have notZero : span*groups≠0 := Nat.ne_of_gt (Nat.mul_pos positive notLast)
      simp only [next,MachineState.setPC,fullParentNextPC,notZero,ite_false]
    rw [show body.setPC (fullParentNextPC base span (span*groups))=next from rfl,
      ih next (by omega) continued after.2.2.1 again,full_count_step 10 span groups positive]
    simp [Execution.charge,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.mul_succ]

theorem full_groups_post (base : Word) (span stop groups : Nat) (state : MachineState)
    (positive : 0<span) (entry : 0<groups → state.pc=base)
    (regs : ParentRegs state (stop+span*groups)) (stopReg : state.getReg .x31=wordAddress (treeWord stop))
    {out : MachineState} (reached : out ∈ support (fullParentGroups base span stop groups state)) :
    ParentRegs out stop ∧ (0<groups → out.pc=fullParentPC base span+8) ∧
      out.getReg .x8=state.getReg .x8 := by
  induction groups generalizing state with
  | zero =>
    simp only [fullParentGroups,support_pure,Set.mem_singleton_iff] at reached
    subst out
    exact ⟨by simpa only [Nat.mul_zero,Nat.add_zero] using regs,by omega,rfl⟩
  | succ groups ih =>
    simp only [fullParentGroups,mem_support_bind_iff] at reached
    obtain ⟨body,path,tail⟩ := reached
    have start : state.pc=fullParentPC base 0 := by
      rw [entry (by omega)]
      simp [fullParentPC]
    have ready : ParentRegs state (stop+span*groups+span) := by
      simpa only [Nat.mul_succ,Nat.add_assoc] using regs
    have after := full_parent_segment_post base (stop+span*groups) span 0 _ state ready start stopReg path
    let next := body.setPC (fullParentNextPC base span (span*groups))
    have stillReady : ParentRegs next (stop+span*groups) :=
      ⟨after.1.source,after.1.target,after.1.selector,after.1.size,after.1.primitive,after.1.heap⟩
    have again (notLast : 0<groups) : next.pc=base := by
      have notZero : span*groups≠0 := Nat.ne_of_gt (Nat.mul_pos positive notLast)
      simp only [next,MachineState.setPC,fullParentNextPC,notZero,ite_false]
    have rest := ih next again stillReady after.2.2.1 tail
    refine ⟨rest.1,fun _ => ?_,rest.2.2.trans after.2.2.2⟩
    by_cases last : groups=0
    · subst groups
      simp only [fullParentGroups,support_pure,Set.mem_singleton_iff] at tail
      rw [tail]
      simp [fullParentNextPC,MachineState.setPC]
    · exact rest.2.1 (Nat.pos_of_ne_zero last)

end opaqueParents

/-! Meaning: every full parent stores the whole reply. -/

attribute [local irreducible] writeBits checkEvaluation readBuffer

theorem full_parent_content_step (oracle : Oracle) (s : MachineState) (heap : Nat → BitVec 256)
    (salts : Index → BitVec 128) (n : Nat) (inside : n+1<LENGTH)
    (here : heap (n+1)=oracle.compression (heap (2*(n+1)+1) ++ heap (2*(n+1))))
    (prior : ParentContent s heap salts (n+1)) :
    ParentContent (parentAfter s (n+1) (oracle.compression (parentInput s (n+1)))) heap salts n := by
  let cur := n+1
  let reply : BitVec 256 := oracle.compression (parentInput s cur)
  have intBound : n+1<2^24 := inside
  have memory : (parentAfter s cur reply).mem=(parentWritten s cur reply).mem := rfl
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
      unfold reply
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

theorem full_sequence_semantics (oracle : Oracle) (state : MachineState) (heap : Nat → BitVec 256)
    (salts : Index → BitVec 128) (remaining count : Nat) (inside : remaining+count<LENGTH)
    (tree : ∀ node, remaining<node → node≤remaining+count →
      heap node=oracle.compression (heap (2*node+1) ++ heap (2*node)))
    (prior : ParentContent state heap salts (remaining+count))
    (regs : ParentRegs state (remaining+count)) :
    let result := (checkEvaluation oracle (fullParentsTrace remaining count state)).1
    ParentContent result heap salts remaining ∧ ParentRegs result remaining := by
  induction count generalizing state with
  | zero =>
    simpa only [fullParentsTrace,check_evaluation_pure,Nat.add_zero] using And.intro prior regs
  | succ count ih =>
    rw [fullParentsTrace,check_evaluation_bind]
    have evaluated : checkEvaluation oracle (liftM
        (World.query (.inr (.inl (parentInput state (remaining+(count+1)))))) : OracleComp World (BitVec 256)) =
          (oracle.compression (parentInput state (remaining+(count+1))),1) :=
      CommitGolfCandidate.check_evaluation_public oracle _
    rw [evaluated]
    apply ih _ (by omega) (fun node lo hi => tree node lo (by omega))
    · exact full_parent_content_step oracle state heap salts (remaining+count) (by omega)
        (tree _ (by omega) (by omega)) prior
    · exact next_parent_regs state (remaining+count) _ regs

theorem full_parent_content (oracle : Oracle) (base : Word) (span stop groups : Nat)
    (state : MachineState) (heap : Nat → BitVec 256) (salts : Index → BitVec 128)
    (inside : stop+span*groups < LENGTH)
    (tree : ∀ node, stop<node → node ≤ stop+span*groups →
      heap node=oracle.compression (heap (2*node+1) ++ heap (2*node)))
    (prior : ParentContent state heap salts (stop+span*groups)) (regs : ParentRegs state (stop+span*groups)) :
    ParentContent (checkEvaluation oracle (fullParentGroups base span stop groups state)).1 heap salts stop ∧
      ParentRegs (checkEvaluation oracle (fullParentGroups base span stop groups state)).1 stop := by
  induction groups generalizing state with
  | zero =>
    simpa only [fullParentGroups,check_evaluation_pure,Nat.mul_zero,Nat.add_zero] using And.intro prior regs
  | succ groups ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at inside prior regs
    have body := full_sequence_semantics oracle state heap salts (stop+span*groups) span inside
      (fun node lo hi => tree node (by omega) (by rw [Nat.mul_succ]; omega)) prior regs
    rw [fullParentGroups,check_evaluation_bind]
    apply ih _ (by omega) (fun node lo hi => tree node lo (by rw [Nat.mul_succ]; omega))
    · exact content_setpc _ _ heap salts (stop+span*groups) body.1
    · exact ⟨body.2.source,body.2.target,body.2.selector,body.2.size,body.2.primitive,body.2.heap⟩

theorem counted_wide_parents (oracle : Oracle) (state : MachineState) (remaining count : Nat) :
    RunPublic oracle (fullParentsTrace remaining count state) count := by
  induction count generalizing state with
  | zero => exact run_pure_public oracle state
  | succ count ih =>
    rw [fullParentsTrace]
    simpa only [Nat.add_comm 1 count] using
      (run_bind_public oracle (liftM (World.query (.inr (.inl (parentInput state (remaining+(count+1)))))) :
        OracleComp World (BitVec 256))
        (fun answer => fullParentsTrace remaining count (parentAfter state (remaining+(count+1)) answer))
        1 count (run_query_public ..) (fun _ => ih _))

theorem counted_wide_groups (oracle : Oracle) (base : Word) (span stop groups : Nat)
    (state : MachineState) :
    RunPublic oracle (fullParentGroups base span stop groups state) (span*groups) := by
  induction groups generalizing state with
  | zero => exact run_pure_public oracle state
  | succ groups ih =>
    rw [fullParentGroups, show span*(groups+1)=span+span*groups by rw [Nat.mul_succ,Nat.add_comm]]
    exact run_bind_public oracle _ _ span (span*groups) (counted_wide_parents ..) (fun out => ih _)

end TwoPermutationPrototype.RV64
