import CommitGolfCandidate.TwoPermutationPackedParentImage

/-! The parent phase of the delivered commit image: the prelude, 4096 groups of 2048
240-bit level-one parents (nodes 2^24-1 down to 2^23), a jump into the 238-bit loop
at slot 3739 for the 11194 leftover parents, then 292 full groups of 14933 parents. -/
namespace TwoPermutationPrototype.RV64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private theorem wide_parent_opcode (state : MachineState) (slot : Nat)
    (bounded : slot<14933) (part : Fin 6)
    (pc : state.pc=packedParentPC 578156 slot+BitVec.ofNat 64 (4*part.val)) :
    fetch packedWideCommitImage state=decodeInstruction (mixedParentWord part.val) := by
  have inside := part.isLt
  have address : state.pc=BitVec.ofNat 64 (4096+4*(143515+6*slot+part.val)) := by
    rw [pc,packedParentPC]
    change BitVec.ofNat 64 578156+BitVec.ofNat 64 (24*slot)+BitVec.ofNat 64 (4*part.val)=_
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
    congr 1
    omega
  rw [packed_index_fetch state (143515+6*slot+part.val) address (by omega) (by omega) (by omega)]
  rw [mixedExpectedWord,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_pos (by omega)]
  simp only [mixedParentWord]
  have phase : ((143515+6*slot+part.val)-45133)%6=part.val%6 := by omega
  rw [phase]

theorem packed_parent_words (slot : Nat) (bounded : slot<14933) :
    PackedParentWordsAt packedWideCommitImage (packedParentPC 578156 slot) := by
  refine ⟨fun state pc => ?_,fun state pc => ?_,fun state pc => ?_,fun state pc => ?_,
    fun state pc => ?_,fun state pc => ?_⟩
  · have fetched := wide_parent_opcode state slot bounded 0 (by simpa using pc)
    exact fetched
  · exact wide_parent_opcode state slot bounded 1 pc
  · exact wide_parent_opcode state slot bounded 2 pc
  · exact wide_parent_opcode state slot bounded 3 pc
  · exact wide_parent_opcode state slot bounded 4 pc
  · exact wide_parent_opcode state slot bounded 5 pc

def fixedWideParentControl : PackedParentControl packedWideCommitImage 578156 14933 where
  backOffset := 1738756
  backTarget := by decide
  branch state pc := packed_index_fetch state 233113 pc (by decide) (by decide) (by decide)
  jump state pc := packed_index_fetch state 233114 pc (by decide) (by decide) (by decide)

private theorem half_opcode (state : MachineState) (slot : Nat)
    (bounded : slot<4096) (part : Fin 4)
    (pc : state.pc=halfParentPC 937416 slot+BitVec.ofNat 64 (4*part.val)) :
    fetch packedWideCommitImage state=decodeInstruction (mixedHalfWord part.val) := by
  have inside := part.isLt
  have address : state.pc=BitVec.ofNat 64 (4096+4*(233330+4*slot+part.val)) := by
    rw [pc,halfParentPC]
    change BitVec.ofNat 64 937416+BitVec.ofNat 64 (16*slot)+BitVec.ofNat 64 (4*part.val)=_
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
    congr 1
    omega
  rw [hw_index_fetch state (233330+4*slot+part.val) address (by omega) (by omega)]
  rw [hwExpectedWord,if_neg (by omega),if_pos (by omega)]
  simp only [mixedHalfWord]
  have phase : ((233330+4*slot+part.val)-233330)%4=part.val%4 := by omega
  rw [phase]

theorem half_parent_words (slot : Nat) (bounded : slot<4096) :
    HalfParentWordsAt packedWideCommitImage (halfParentPC 937416 slot) := by
  refine ⟨fun state pc => ?_,fun state pc => ?_,fun state pc => ?_,fun state pc => ?_⟩
  · have fetched := half_opcode state slot bounded 0 (by simpa using pc)
    exact fetched
  · exact half_opcode state slot bounded 1 pc
  · exact half_opcode state slot bounded 2 pc
  · exact half_opcode state slot bounded 3 pc

def fixedHalfControl : HalfParentControl packedWideCommitImage 937416 4096 where
  backOffset := 2031612
  backTarget := by decide
  branch state pc := hw_index_fetch state 249714 pc (by decide) (by decide)
  jump state pc := hw_index_fetch state 249715 pc (by decide) (by decide)

/-- The prelude: x30 := all ones >>> 18 (the 238-bit mask), x28 := the address of node 2^23-1. -/
def parentPrelude (state : MachineState) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (state.setPC 937396) (.ADDI .x30 .x0 4095))
    (.SRLI .x30 .x30 18)) (.LUI .x28 0x10000)) (.ADD .x28 .x28 .x9)) (.ADDI .x28 .x28 4064)

theorem parent_prelude_register (state : MachineState) (r : Reg) (kept : r ≠ .x30) (kept' : r ≠ .x28) :
    (parentPrelude state).getReg r=state.getReg r := by
  cases r <;> first | exact absurd rfl kept | exact absurd rfl kept' | rfl

theorem parent_prelude_mask (state : MachineState) :
    (parentPrelude state).getReg .x30=CommitGolfCandidate.ShortTree.digestMaskWord := by
  change (BitVec.ofNat 64 0 + signExtend12 4095) >>> (18 : BitVec 6).toNat = _
  decide

theorem parent_prelude_stop (state : MachineState) (heap : state.getReg .x9=wordAddress (treeWord 0)) :
    (parentPrelude state).getReg .x28=wordAddress (treeWord 8388607) := by
  change ((((0x10000 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64)+
    state.getReg .x9)+signExtend12 4064 = _
  rw [heap]
  decide

theorem parent_prelude_pc (state : MachineState) (pc : state.pc=184628) :
    (parentPrelude state).pc=BitVec.ofNat 64 937416 := by
  change (937396 : Word)+4+4+4+4+4=_
  decide

theorem parent_prelude_memory (state : MachineState) : (parentPrelude state).mem=state.mem := rfl

theorem parent_prelude_regs (state : MachineState) (n : Nat) (regs : ParentRegs state n) :
    ParentRegs (parentPrelude state) n :=
  ⟨(parent_prelude_register _ _ (by decide) (by decide)).trans regs.source,
   (parent_prelude_register _ _ (by decide) (by decide)).trans regs.target,
   (parent_prelude_register _ _ (by decide) (by decide)).trans regs.selector,
   (parent_prelude_register _ _ (by decide) (by decide)).trans regs.size,
   (parent_prelude_register _ _ (by decide) (by decide)).trans regs.primitive,
   (parent_prelude_register _ _ (by decide) (by decide)).trans regs.heap⟩

private theorem execute_parent_prelude (state : MachineState) (pc : state.pc=184628) (fuel : Nat) :
    execute packedWideCommitImage (6+fuel) state true =
      (do let result ← execute packedWideCommitImage fuel (parentPrelude state) true
          return result.charge 6 0) := by
  let j := state.setPC 937396
  let a := execInstrBr j (.ADDI .x30 .x0 4095)
  let b := execInstrBr a (.SRLI .x30 .x30 18)
  let c := execInstrBr b (.LUI .x28 0x10000)
  let d := execInstrBr c (.ADD .x28 .x28 .x9)
  have pj : j.pc=BitVec.ofNat 64 (4096+4*233325) := rfl
  have pa : a.pc=BitVec.ofNat 64 (4096+4*233326) := by
    change j.pc+4=_; rw [pj]; rfl
  have pb : b.pc=BitVec.ofNat 64 (4096+4*233327) := by
    change a.pc+4=_; rw [pa]; rfl
  have pc' : c.pc=BitVec.ofNat 64 (4096+4*233328) := by
    change b.pc+4=_; rw [pb]; rfl
  have pd : d.pc=BitVec.ofNat 64 (4096+4*233329) := by
    change c.pc+4=_; rw [pc']; rfl
  have f0 := packed_index_fetch state 45133 (by rw [pc]; rfl) (by decide) (by decide) (by decide)
  have fj := hw_index_fetch j 233325 pj (by decide) (by decide)
  have f1 := hw_index_fetch a 233326 pa (by decide) (by decide)
  have f2 := hw_index_fetch b 233327 pb (by decide) (by decide)
  have f3 := hw_index_fetch c 233328 pc' (by decide) (by decide)
  have f4 := hw_index_fetch d 233329 pd (by decide) (by decide)
  have d0 : decodeInstruction (mixedExpectedWord 45133) = some (.base (.JAL .x0 752768)) := by rfl
  have dj : decodeInstruction (hwExpectedWord 233325) = some (.base (.ADDI .x30 .x0 4095)) := by rfl
  have d1 : decodeInstruction (hwExpectedWord 233326) = some (.base (.SRLI .x30 .x30 18)) := by rfl
  have d2 : decodeInstruction (hwExpectedWord 233327) = some (.base (.LUI .x28 0x10000)) := by rfl
  have d3 : decodeInstruction (hwExpectedWord 233328) = some (.base (.ADD .x28 .x28 .x9)) := by rfl
  have d4 : decodeInstruction (hwExpectedWord 233329) = some (.base (.ADDI .x28 .x28 4064)) := by rfl
  rw [d0] at f0
  rw [dj] at fj
  rw [d1] at f1
  rw [d2] at f2
  rw [d3] at f3
  rw [d4] at f4
  have target : state.pc+signExtend21 752768=937396 := by rw [pc]; decide
  have jumped : ordinaryStep state (.base (.JAL .x0 752768)) = some j := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,MachineState.setPC,j]
    exact target
  rw [show 6+fuel=(((((fuel+1)+1)+1)+1)+1)+1 by omega,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ f0 jumped,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ fj (show ordinaryStep j _=some a from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ f1 (show ordinaryStep a _=some b from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ f2 (show ordinaryStep b _=some c from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ f3 (show ordinaryStep c _=some d from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ f4
      (show ordinaryStep d _=some (parentPrelude state) from rfl)]
  simp [instructionCycles,Execution.charge,←Nat.add_assoc]

/-- The whole parent phase as an oracle computation. -/
def mixedParents (state : MachineState) : OracleComp World MachineState := do
  let low ← halfParentGroups 937416 4096 8388607 2048 (parentPrelude state)
  let mid ← packedParentsTrace (14933*561) 11194 (low.setPC 667892)
  packedParentGroups 578156 14933 561 (mid.setPC (packedParentNextPC 578156 14933 (14933*561)))

private theorem jump_step (low : MachineState) (pc : low.pc=halfParentPC 937416 4096+8) (fuel : Nat) :
    execute packedWideCommitImage (fuel+1) low true =
      (do let result ← execute packedWideCommitImage fuel (low.setPC 667892) true
          return result.charge 1 0) := by
  have address : low.pc=BitVec.ofNat 64 (4096+4*249716) := by rw [pc]; decide
  have fetched := hw_index_fetch low 249716 address (by decide) (by decide)
  have decoded : decodeInstruction (hwExpectedWord 249716) = some (.base (.JAL .x0 1762084)) := by rfl
  rw [decoded] at fetched
  have target : low.pc+signExtend21 1762084=667892 := by rw [address]; decide
  have stepped : ordinaryStep low (.base (.JAL .x0 1762084)) = some (low.setPC 667892) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,MachineState.setPC]
    exact target
  rw [CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ fetched stepped]
  simp [instructionCycles]

attribute [local irreducible] execute

theorem mixed_parent_phase (state : MachineState) (fuel : Nat)
    (regs : ParentRegs state (2^24-1)) (pc : state.pc=184628) :
    execute packedWideCommitImage (83891299+fuel) state true =
      (do let out ← mixedParents state
          let result ← execute packedWideCommitImage fuel out true
          return result.charge 201331804 16777215) := by
  rw [show 83891299+fuel=6+(33558527+((67164+(2+(50265599+fuel)))+1)) by omega,
    execute_parent_prelude state pc]
  have half := half_group_execution packedWideCommitImage 937416 4096 8388607 half_parent_words
      fixedHalfControl (by decide) 2048 ((67164+(2+(50265599+fuel)))+1) (parentPrelude state) (by decide)
      (parent_prelude_regs state _ regs) (parent_prelude_stop state regs.heap)
      (fun _ => parent_prelude_pc state pc)
  rw [half_count_eq _ _ _ (by decide),half_count_eq _ _ _ (by decide)] at half
  simp only [show 4*4096*2048+(2*2048-1)=33558527 by norm_num,
    show 11*4096*2048+(2*2048-1)=92278783 by norm_num,
    show 4096*2048=8388608 by norm_num] at half
  rw [half]
  simp only [mixedParents,bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro low reached
  obtain ⟨lowRegs,lowPC,_,_⟩ := half_groups_post 937416 4096 8388607 2048 (parentPrelude state) (by decide)
    (fun _ => parent_prelude_pc state pc) (parent_prelude_regs state _ regs)
    (parent_prelude_stop state regs.heap) reached
  rw [jump_step low (lowPC (by decide))]
  have entryRegs : ParentRegs (low.setPC 667892) (14933*561+11194) :=
    ⟨lowRegs.source,lowRegs.target,lowRegs.selector,lowRegs.size,lowRegs.primitive,lowRegs.heap⟩
  have entryPC : (low.setPC 667892).pc=packedParentPC 578156 3739 := by
    change (667892 : Word)=packedParentPC 578156 3739
    decide
  rw [packed_parent_segment packedWideCommitImage 578156 14933 packed_parent_words (14933*561) 11194 3739
    (2+(50265599+fuel)) (low.setPC 667892) (by decide) (by decide) entryRegs entryPC]
  simp only [bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro mid midReached
  obtain ⟨midRegs,midPC⟩ := packed_parent_segment_post 578156 (14933*561) 11194 3739 _ entryRegs entryPC midReached
  have latch := packed_parent_latch packedWideCommitImage 578156 14933 fixedWideParentControl (14933*561)
    (50265599+fuel) mid (by decide) midRegs midPC
  rw [show longParentLatchCost (14933*561)=2 by decide] at latch
  rw [latch]
  let next := mid.setPC (packedParentNextPC 578156 14933 (14933*561))
  have nextRegs : ParentRegs next (14933*561) :=
    ⟨midRegs.source,midRegs.target,midRegs.selector,midRegs.size,midRegs.primitive,midRegs.heap⟩
  have nextPC : 0<561 → next.pc=578156 := fun _ => by
    simp only [next,MachineState.setPC,packedParentNextPC,show 14933*561≠0 by decide,ite_false]
  have groups := packed_group_execution packedWideCommitImage 578156 14933 packed_parent_words
      fixedWideParentControl (by decide) 561 fuel next (by decide) nextRegs nextPC
  rw [packed_count_eq _ _ _ (by decide),packed_count_eq _ _ _ (by decide)] at groups
  simp only [show 6*14933*561+(2*561-1)=50265599 by norm_num,
    show 13*14933*561+(2*561-1)=108907490 by norm_num] at groups
  rw [show mid.setPC (packedParentNextPC 578156 14933 (14933*561))=next from rfl,groups]
  simp only [bind_assoc,pure_bind,Execution.charge,←Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul,Nat.zero_add]

private theorem packed_sequence_keeps_output (remaining count : Nat) (state : MachineState) {out : MachineState}
    (reached : out ∈ support (packedParentsTrace remaining count state)) :
    out.getReg .x8=state.getReg .x8 := by
  induction count generalizing state with
  | zero =>
    simp only [packedParentsTrace,support_pure,Set.mem_singleton_iff] at reached
    rw [reached]
  | succ count ih =>
    simp only [packedParentsTrace,mem_support_bind_iff] at reached
    obtain ⟨answer,_,tail⟩ := reached
    exact (ih _ tail).trans (packed_parent_keeps_register state _ answer .x8 (by decide) (by decide) (by decide))

private theorem wide_parent_full_register (base : Word) (span groups : Nat)
    (state : MachineState) {out : MachineState}
    (reached : out ∈ support (packedParentGroups base span groups state)) :
    out.getReg .x8=state.getReg .x8 := by
  induction groups generalizing state with
  | zero =>
    simp only [packedParentGroups,support_pure,Set.mem_singleton_iff] at reached
    rw [reached]
  | succ groups ih =>
    simp only [packedParentGroups,mem_support_bind_iff] at reached
    obtain ⟨body,path,tail⟩ := reached
    have later := ih _ tail
    rw [MachineState.getReg_setPC] at later
    exact later.trans (packed_sequence_keeps_output _ _ _ (out := body) path)

theorem mixed_parent_phase_post (state : MachineState)
    (regs : ParentRegs state (2^24-1)) (pc : state.pc=184628) {out : MachineState}
    (reached : out ∈ support (mixedParents state)) :
    ParentRegs out 0 ∧ out.pc=936556 ∧ out.getReg .x8=state.getReg .x8 := by
  simp only [mixedParents,mem_support_bind_iff] at reached
  obtain ⟨low,lowReached,mid,midReached,tail⟩ := reached
  obtain ⟨lowRegs,_,low8,_⟩ := half_groups_post 937416 4096 8388607 2048 (parentPrelude state) (by decide)
    (fun _ => parent_prelude_pc state pc) (parent_prelude_regs state _ regs)
    (parent_prelude_stop state regs.heap) lowReached
  have entryRegs : ParentRegs (low.setPC 667892) (14933*561+11194) :=
    ⟨lowRegs.source,lowRegs.target,lowRegs.selector,lowRegs.size,lowRegs.primitive,lowRegs.heap⟩
  have entryPC : (low.setPC 667892).pc=packedParentPC 578156 3739 := by
    change (667892 : Word)=packedParentPC 578156 3739
    decide
  obtain ⟨midRegs,_⟩ := packed_parent_segment_post 578156 (14933*561) 11194 3739 _ entryRegs entryPC midReached
  have mid8 := packed_sequence_keeps_output _ _ _ midReached
  let next := mid.setPC (packedParentNextPC 578156 14933 (14933*561))
  have nextRegs : ParentRegs next (14933*561) :=
    ⟨midRegs.source,midRegs.target,midRegs.selector,midRegs.size,midRegs.primitive,midRegs.heap⟩
  have nextPC : 0<561 → next.pc=578156 := fun _ => by
    simp only [next,MachineState.setPC,packedParentNextPC,show 14933*561≠0 by decide,ite_false]
  have step := packed_groups_post 578156 14933 561 next (by decide) nextPC nextRegs tail
  have out8 := wide_parent_full_register _ _ _ _ tail
  refine ⟨step.1,step.2 (by decide),?_⟩
  rw [out8]
  change mid.getReg .x8=_
  rw [mid8]
  change low.getReg .x8=_
  rw [low8]
  exact parent_prelude_register _ _ (by decide) (by decide)

open CommitGolfCandidate (checkEvaluation check_evaluation_bind check_evaluation_support)

theorem parent_prelude_content (s : MachineState) (heap : Nat → BitVec 256) (salts : Index → BitVec 128)
    (count : Nat) (prev : ParentContent s heap salts count) : ParentContent (parentPrelude s) heap salts count := by
  constructor
  · intro n lo hi
    rw [nodeDigest,CommitGolfCandidate.read_buffer_memory_congr _ s (parent_prelude_memory s)]
    exact prev.nodes n lo hi
  · intro i
    rw [nonceBuffer,CommitGolfCandidate.read_buffer_memory_congr _ s (parent_prelude_memory s)]
    exact prev.nonces i

private theorem check_bind_fst (oracle : Oracle) {α β : Type} (p : OracleComp World α) (f : α → OracleComp World β) :
    (checkEvaluation oracle (p >>= f)).1=(checkEvaluation oracle (f (checkEvaluation oracle p).1)).1 := by
  rw [check_evaluation_bind]

theorem parent_regs_setpc (s : MachineState) (pc : Word) (n : Nat) (r : ParentRegs s n) : ParentRegs (s.setPC pc) n :=
  ⟨r.source,r.target,r.selector,r.size,r.primitive,r.heap⟩

theorem mask_setpc (s : MachineState) (pc : Word) (m : s.getReg .x30=CommitGolfCandidate.ShortTree.digestMaskWord) :
    (s.setPC pc).getReg .x30=CommitGolfCandidate.ShortTree.digestMaskWord := m

attribute [local irreducible] checkEvaluation halfParentGroups packedParentsTrace packedParentGroups

theorem mixed_low_facts (oracle : Oracle) (state : MachineState) (heap : Nat → BitVec 256)
    (salts : Index → BitVec 128)
    (low : ∀ node, 8388607<node → node ≤ 8388607+4096*2048 →
      heap node=CommitGolfCandidate.ShortTree.pad240 (oracle.compression (heap (2*node+1) ++ heap (2*node))))
    (prior : ParentContent state heap salts (8388607+4096*2048)) (regs : ParentRegs state (8388607+4096*2048))
    (pc : state.pc=184628) :
    ParentContent (checkEvaluation oracle (halfParentGroups 937416 4096 8388607 2048 (parentPrelude state))).1 heap salts 8388607 ∧
    ParentRegs (checkEvaluation oracle (halfParentGroups 937416 4096 8388607 2048 (parentPrelude state))).1 8388607 ∧
    (checkEvaluation oracle (halfParentGroups 937416 4096 8388607 2048 (parentPrelude state))).1.getReg .x30 =
      CommitGolfCandidate.ShortTree.digestMaskWord := by
  have lowContent :=
    half_parent_content oracle 937416 4096 8388607 2048 (parentPrelude state) heap salts (by decide)
      low (parent_prelude_content _ _ _ _ prior) (parent_prelude_regs state _ regs)
  obtain ⟨lowRegs,_,_,low30⟩ := half_groups_post 937416 4096 8388607 2048 (parentPrelude state) (by decide)
    (fun _ => parent_prelude_pc state pc) (parent_prelude_regs state _ regs)
    (parent_prelude_stop state regs.heap) (check_evaluation_support oracle _)
  exact ⟨lowContent,lowRegs,low30.trans (parent_prelude_mask state)⟩

theorem mixed_high_facts (oracle : Oracle) (lowOut : MachineState) (heap : Nat → BitVec 256)
    (salts : Index → BitVec 128)
    (high : ∀ node, 0<node → node ≤ 14933*561+11194 →
      heap node=projectReply (oracle.compression (heap (2*node+1) ++ heap (2*node))))
    (lowContent : ParentContent lowOut heap salts (14933*561+11194))
    (lowRegs : ParentRegs lowOut (14933*561+11194))
    (low30 : lowOut.getReg .x30=CommitGolfCandidate.ShortTree.digestMaskWord) :
    ParentContent (checkEvaluation oracle (packedParentGroups 578156 14933 561
      ((checkEvaluation oracle (packedParentsTrace (14933*561) 11194 (lowOut.setPC 667892))).1.setPC
        (packedParentNextPC 578156 14933 (14933*561))))).1 heap salts 0 := by
  have mask : (lowOut.setPC 667892).getReg .x30=CommitGolfCandidate.ShortTree.digestMaskWord := by
    rw [MachineState.getReg_setPC]
    exact low30
  have entryRegs : ParentRegs (lowOut.setPC 667892) (14933*561+11194) :=
    ⟨lowRegs.source,lowRegs.target,lowRegs.selector,lowRegs.size,lowRegs.primitive,lowRegs.heap⟩
  have entryContent : ParentContent (lowOut.setPC 667892) heap salts (14933*561+11194) :=
    content_setpc _ _ heap salts _ lowContent
  have body := packed_sequence_semantics oracle (lowOut.setPC 667892) heap salts (14933*561) 11194 (by decide)
    (fun node lo hi => high node (by omega) hi) entryContent entryRegs mask
  exact packed_parent_content oracle 578156 14933 561 _ heap salts (by decide)
    (fun node lo hi => high node lo (by omega)) (content_setpc _ _ heap salts _ body.1)
    (parent_regs_setpc _ _ _ body.2.1) (mask_setpc _ _ body.2.2)

theorem mixed_parent_content (oracle : Oracle) (state : MachineState) (heap : Nat → BitVec 256)
    (salts : Index → BitVec 128)
    (low : ∀ node, 8388607<node → node ≤ 8388607+4096*2048 →
      heap node=CommitGolfCandidate.ShortTree.pad240 (oracle.compression (heap (2*node+1) ++ heap (2*node))))
    (high : ∀ node, 0<node → node ≤ 14933*561+11194 →
      heap node=projectReply (oracle.compression (heap (2*node+1) ++ heap (2*node))))
    (prior : ParentContent state heap salts (8388607+4096*2048)) (regs : ParentRegs state (8388607+4096*2048))
    (pc : state.pc=184628) :
    ParentContent (checkEvaluation oracle (mixedParents state)).1 heap salts 0 := by
  obtain ⟨c,r,m⟩ := mixed_low_facts oracle state heap salts low prior regs pc
  unfold mixedParents
  simp only [check_bind_fst]
  exact mixed_high_facts oracle _ heap salts high c r m

theorem counted_mixed_parents (oracle : Oracle) (state : MachineState) :
    RunPublic oracle (mixedParents state) 16777215 := by
  unfold mixedParents
  rw [show 16777215=4096*2048+(11194+14933*561) by norm_num]
  exact run_bind_public oracle _ _ _ _ (counted_half_groups ..)
    (fun low => run_bind_public oracle _ _ _ _ (counted_packed_parents ..) (fun mid => counted_packed_groups ..))

private theorem wide_root_fetch (state : MachineState) (i : Nat) (inside : i < 11)
    (pc : state.pc=BitVec.ofNat 64 (936556+4*i)) :
    fetch packedWideCommitImage state=some (.base ((rootOps[i]?).getD .ECALL)) := by
  have address : state.pc=BitVec.ofNat 64 (4096+4*(233115+i)) := by
    rw [pc]
    congr 1
    omega
  rw [packed_index_fetch state (233115+i) address (by omega) (by omega) (by omega)]
  interval_cases i <;> rfl

private theorem wide_root_access (state : MachineState) (heap : state.getReg .x9=4294971424)
    (out : state.getReg .x8=4294971392) (i : Nat) (inside : i<10) :
    memoryArgumentsValid (rootPrefix state i) ((rootOps[i]?).getD .EBREAK)=true := by
  interval_cases i
  · change accessValid (state.getReg .x9+32) 8=true; rw [heap]; decide
  · change accessValid (state.getReg .x8+0) 8=true; rw [out]; decide
  · change accessValid (state.getReg .x9+40) 8=true; rw [heap]; decide
  · change accessValid (state.getReg .x8+8) 8=true; rw [out]; decide
  · change accessValid (state.getReg .x9+48) 8=true; rw [heap]; decide
  · change accessValid (state.getReg .x8+16) 8=true; rw [out]; decide
  · change accessValid (state.getReg .x9+56) 8=true; rw [heap]; decide
  · change accessValid (state.getReg .x8+24) 8=true; rw [out]; decide
  · rfl
  · rfl

theorem execute_packed_root (state : MachineState) (pc : state.pc=936556)
    (heap : state.getReg .x9=4294971424) (out : state.getReg .x8=4294971392) (fuel : Nat) :
    execute packedWideCommitImage (11+fuel) state true = pure ⟨.success,rootPrefix state 10,11,0⟩ := by
  have prefixPC (i : Nat) (inside : i<11) :
      (rootPrefix state i).pc=BitVec.ofNat 64 (936556+4*i) := by
    interval_cases i <;>
      simp only [rootPrefix,rootOps,List.take,List.foldl,execInstrBr,MachineState.setPC,pc] <;> rfl
  have run (left : Nat) :
      execute packedWideCommitImage (10+left) state true =
        (do let result ← execute packedWideCommitImage left (rootPrefix state 10) true
            return result.charge 10 0) := by
    apply CommitGolfCandidate.execute_unit_steps (states := rootPrefix state)
    intro i inside
    refine ⟨.base ((rootOps[i]?).getD .EBREAK),?_,?_,?_⟩
    · have fetched := wide_root_fetch (rootPrefix state i) i (by omega) (prefixPC i (by omega))
      interval_cases i <;> exact fetched
    · have access := wide_root_access state heap out i inside
      interval_cases i <;>
        simp only [rootOps,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at access ⊢ <;>
        simp only [ordinaryStep,access,↓reduceIte] <;> rfl
    · interval_cases i <;> rfl
  have fetched : fetch packedWideCommitImage (rootPrefix state 10)=some (.base .ECALL) :=
    wide_root_fetch (rootPrefix state 10) 10 (by decide) (prefixPC 10 (by decide))
  have halt : (rootPrefix state 10).getReg .x5=1 := rfl
  have success : (rootPrefix state 10).getReg .x10=0 := rfl
  rw [show 11+fuel=10+(fuel+1) by omega,run,execute,fetched]
  simp only [halt,success]
  rfl

end TwoPermutationPrototype.RV64
