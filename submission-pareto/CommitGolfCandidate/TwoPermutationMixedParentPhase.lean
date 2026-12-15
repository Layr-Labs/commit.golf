import CommitGolfCandidate.TwoPermutationPackedParentImage
import CommitGolfCandidate.TwoPermutationFullParents

/-! The parent phase of the delivered commit image: the prelude, 4352 groups of 3840
240-bit level-one parents (nodes 2^24-1 down to 2^23), a jump into the 238-bit loop
at slot 3155 for the 10583 leftover parents, then 2 full groups of 13738 parents. -/
namespace TwoPermutationPrototype.RV64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private theorem wide_parent_opcode (state : MachineState) (slot : Nat)
    (bounded : slot<13738) (part : Fin 6)
    (pc : state.pc=packedParentPC 606836 slot+BitVec.ofNat 64 (4*part.val)) :
    fetch packedWideCommitImage state=decodeInstruction (mixedParentWord part.val) := by
  have inside := part.isLt
  have address : state.pc=BitVec.ofNat 64 (4096+4*(150685+6*slot+part.val)) := by
    rw [pc,packedParentPC]
    change BitVec.ofNat 64 606836+BitVec.ofNat 64 (24*slot)+BitVec.ofNat 64 (4*part.val)=_
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
    congr 1
    omega
  rw [packed_index_fetch state (150685+6*slot+part.val) address (by omega) (by omega) (by omega)]
  rw [mixedExpectedWord,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_pos (by omega)]
  simp only [mixedParentWord]
  have phase : ((150685+6*slot+part.val)-45133)%6=part.val%6 := by omega
  rw [phase]

theorem packed_parent_words (slot : Nat) (bounded : slot<13738) :
    PackedParentWordsAt packedWideCommitImage (packedParentPC 606836 slot) := by
  refine ⟨fun state pc => ?_,fun state pc => ?_,fun state pc => ?_,fun state pc => ?_,
    fun state pc => ?_,fun state pc => ?_⟩
  · have fetched := wide_parent_opcode state slot bounded 0 (by simpa using pc)
    exact fetched
  · exact wide_parent_opcode state slot bounded 1 pc
  · exact wide_parent_opcode state slot bounded 2 pc
  · exact wide_parent_opcode state slot bounded 3 pc
  · exact wide_parent_opcode state slot bounded 4 pc
  · exact wide_parent_opcode state slot bounded 5 pc

def fixedWideParentControl : PackedParentControl packedWideCommitImage 606836 13738 where
  backOffset := 1767436
  backTarget := by decide
  branch state pc := packed_index_fetch state 233113 pc (by decide) (by decide) (by decide)
  jump state pc := packed_index_fetch state 233114 pc (by decide) (by decide) (by decide)

private theorem half_opcode (state : MachineState) (slot : Nat)
    (bounded : slot<3840) (part : Fin 4)
    (pc : state.pc=halfParentPC 184648 slot+BitVec.ofNat 64 (4*part.val)) :
    fetch packedWideCommitImage state=decodeInstruction (mixedHalfWord part.val) := by
  have inside := part.isLt
  have address : state.pc=BitVec.ofNat 64 (4096+4*(45138+4*slot+part.val)) := by
    rw [pc,halfParentPC]
    change BitVec.ofNat 64 184648+BitVec.ofNat 64 (16*slot)+BitVec.ofNat 64 (4*part.val)=_
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
    congr 1
    omega
  rw [packed_index_fetch state (45138+4*slot+part.val) address (by omega) (by omega) (by omega)]
  rw [mixedExpectedWord,if_neg (by omega),if_pos (by omega)]
  simp only [mixedHalfWord]
  have phase : ((45138+4*slot+part.val)-45138)%4=part.val%4 := by omega
  rw [phase]

theorem half_parent_words (slot : Nat) (bounded : slot<3840) :
    HalfParentWordsAt packedWideCommitImage (halfParentPC 184648 slot) := by
  refine ⟨fun state pc => ?_,fun state pc => ?_,fun state pc => ?_,fun state pc => ?_⟩
  · have fetched := half_opcode state slot bounded 0 (by simpa using pc)
    exact fetched
  · exact half_opcode state slot bounded 1 pc
  · exact half_opcode state slot bounded 2 pc
  · exact half_opcode state slot bounded 3 pc

def fixedHalfControl : HalfParentControl packedWideCommitImage 184648 3840 where
  backOffset := 2035708
  backTarget := by decide
  branch state pc := packed_index_fetch state 60498 pc (by decide) (by decide) (by decide)
  jump state pc := packed_index_fetch state 60499 pc (by decide) (by decide) (by decide)

/-- The prelude: x30 := all ones >>> 18 (the 238-bit mask), x28 := the address of node 2^23-1. -/
def parentPrelude (state : MachineState) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr state (.ADDI .x30 .x0 4095))
    (.SRLI .x30 .x30 18)) (.LUI .x28 0x200)) (.ADD .x28 .x28 .x9)) (.ADDI .x28 .x28 4064)

theorem parent_prelude_register (state : MachineState) (r : Reg) (kept : r ≠ .x30) (kept' : r ≠ .x28) :
    (parentPrelude state).getReg r=state.getReg r := by
  cases r <;> first | exact absurd rfl kept | exact absurd rfl kept' | rfl

theorem parent_prelude_mask (state : MachineState) :
    (parentPrelude state).getReg .x30=CommitGolfCandidate.ShortTree.digestMaskWord := by
  change (BitVec.ofNat 64 0 + signExtend12 4095) >>> (18 : BitVec 6).toNat = _
  decide

theorem parent_prelude_stop (state : MachineState) (heap : state.getReg .x9=wordAddress (treeWord 0)) :
    (parentPrelude state).getReg .x28=wordAddress (treeWord 65535) := by
  change ((((0x200 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64)+
    state.getReg .x9)+signExtend12 4064 = _
  rw [heap]
  decide

theorem parent_prelude_pc (state : MachineState) (pc : state.pc=184628) :
    (parentPrelude state).pc=BitVec.ofNat 64 184648 := by
  change state.pc+4+4+4+4+4=_
  rw [pc]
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

/-! Full-width level one: word 45133 jumps to the appended block at word 233325, which
loads the level-one stop address into x31, runs 1024 groups of 8192 unrolled three-word
parents (nodes 2^24-1 down to 2^23) from word 233328 with their latch at 257904, then a
copy of the prelude and a jump into the 240-bit loop at slot 2048. -/

private theorem full_opcode (state : MachineState) (slot : Nat)
    (bounded : slot<8192) (part : Fin 3)
    (pc : state.pc=fullParentPC 937408 slot+BitVec.ofNat 64 (4*part.val)) :
    fetch packedWideCommitImage state=decodeInstruction (fullLoopWord part.val) := by
  have inside := part.isLt
  have address : state.pc=BitVec.ofNat 64 (4096+4*(233328+3*slot+part.val)) := by
    rw [pc,fullParentPC]
    change BitVec.ofNat 64 937408+BitVec.ofNat 64 (12*slot)+BitVec.ofNat 64 (4*part.val)=_
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
    congr 1
    omega
  rw [full_index_fetch state (233328+3*slot+part.val) address (by omega) (by omega)]
  rw [fullExpectedWord,if_neg (by omega),if_pos (by omega)]
  simp only [fullLoopWord]
  have phase : ((233328+3*slot+part.val)-233328)%3=part.val%3 := by omega
  rw [phase]

theorem full_parent_words (slot : Nat) (bounded : slot<8192) :
    FullParentWordsAt packedWideCommitImage (fullParentPC 937408 slot) := by
  refine ⟨fun state pc => ?_,fun state pc => ?_,fun state pc => ?_⟩
  · have fetched := full_opcode state slot bounded 0 (by simpa using pc)
    exact fetched
  · exact full_opcode state slot bounded 1 pc
  · exact full_opcode state slot bounded 2 pc

def fixedFullControl : FullParentControl packedWideCommitImage 937408 8192 where
  backOffset := 1998844
  backTarget := by decide
  branch state pc := full_index_fetch state 257904 pc (by decide) (by decide)
  jump state pc := full_index_fetch state 257905 pc (by decide) (by decide)

/-- The jump into the block and the stop setup: x31 := the address of node 2^23-1. -/
def fullEntry (state : MachineState) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr (state.setPC 937396) (.LUI .x31 0x10000)) (.ADD .x31 .x31 .x9))
    (.ADDI .x31 .x31 4064)

theorem full_entry_register (state : MachineState) (r : Reg) (kept : r ≠ .x31) :
    (fullEntry state).getReg r=state.getReg r := by
  cases r <;> first | exact absurd rfl kept | rfl

theorem full_entry_stop (state : MachineState) (heap : state.getReg .x9=wordAddress (treeWord 0)) :
    (fullEntry state).getReg .x31=wordAddress (treeWord 8388607) := by
  change ((((0x10000 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64)+
    state.getReg .x9)+signExtend12 4064 = _
  rw [heap]
  decide

theorem full_entry_pc (state : MachineState) : (fullEntry state).pc=BitVec.ofNat 64 937408 := by
  change (937396 : Word)+4+4+4=_
  decide

theorem full_entry_memory (state : MachineState) : (fullEntry state).mem=state.mem := rfl

theorem full_entry_regs (state : MachineState) (n : Nat) (regs : ParentRegs state n) :
    ParentRegs (fullEntry state) n :=
  ⟨(full_entry_register _ _ (by decide)).trans regs.source,
   (full_entry_register _ _ (by decide)).trans regs.target,
   (full_entry_register _ _ (by decide)).trans regs.selector,
   (full_entry_register _ _ (by decide)).trans regs.size,
   (full_entry_register _ _ (by decide)).trans regs.primitive,
   (full_entry_register _ _ (by decide)).trans regs.heap⟩

private theorem execute_full_entry (state : MachineState) (pc : state.pc=184628) (fuel : Nat) :
    execute packedWideCommitImage (4+fuel) state true =
      (do let result ← execute packedWideCommitImage fuel (fullEntry state) true
          return result.charge 4 0) := by
  let j := state.setPC 937396
  let a := execInstrBr j (.LUI .x31 0x10000)
  let b := execInstrBr a (.ADD .x31 .x31 .x9)
  have pj : j.pc=BitVec.ofNat 64 (4096+4*233325) := rfl
  have pa : a.pc=BitVec.ofNat 64 (4096+4*233326) := by
    change j.pc+4=_; rw [pj]; rfl
  have pb : b.pc=BitVec.ofNat 64 (4096+4*233327) := by
    change a.pc+4=_; rw [pa]; rfl
  have f0 := packed_index_fetch state 45133 (by rw [pc]; rfl) (by decide) (by decide) (by decide)
  have f1 := full_index_fetch j 233325 pj (by decide) (by decide)
  have f2 := full_index_fetch a 233326 pa (by decide) (by decide)
  have f3 := full_index_fetch b 233327 pb (by decide) (by decide)
  have d0 : decodeInstruction (mixedExpectedWord 45133) = some (.base (.JAL .x0 752768)) := by rfl
  have d1 : decodeInstruction (fullExpectedWord 233325) = some (.base (.LUI .x31 0x10000)) := by rfl
  have d2 : decodeInstruction (fullExpectedWord 233326) = some (.base (.ADD .x31 .x31 .x9)) := by rfl
  have d3 : decodeInstruction (fullExpectedWord 233327) = some (.base (.ADDI .x31 .x31 4064)) := by rfl
  rw [d0] at f0
  rw [d1] at f1
  rw [d2] at f2
  rw [d3] at f3
  have target : state.pc+signExtend21 752768=937396 := by rw [pc]; decide
  have jumped : ordinaryStep state (.base (.JAL .x0 752768)) = some j := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,MachineState.setPC,j]
    exact target
  rw [show 4+fuel=(((fuel+1)+1)+1)+1 by omega,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ f0 jumped,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ f1 (show ordinaryStep j _=some a from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ f2 (show ordinaryStep a _=some b from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ f3
      (show ordinaryStep b _=some (fullEntry state) from rfl)]
  simp [instructionCycles,Execution.charge,←Nat.add_assoc]

/-- The prelude copy at words 257906..257910 and the jump to 240-bit slot 2048. -/
private theorem execute_prelude_copy (state : MachineState) (pc : state.pc=1035720) (fuel : Nat) :
    execute packedWideCommitImage (6+fuel) state true =
      (do let result ← execute packedWideCommitImage fuel ((parentPrelude state).setPC 217416) true
          return result.charge 6 0) := by
  let a := execInstrBr state (.ADDI .x30 .x0 4095)
  let b := execInstrBr a (.SRLI .x30 .x30 18)
  let c := execInstrBr b (.LUI .x28 0x200)
  let d := execInstrBr c (.ADD .x28 .x28 .x9)
  have pa : a.pc=BitVec.ofNat 64 (4096+4*257907) := by
    change state.pc+4=_; rw [pc]; rfl
  have pb : b.pc=BitVec.ofNat 64 (4096+4*257908) := by
    change a.pc+4=_; rw [pa]; rfl
  have pc' : c.pc=BitVec.ofNat 64 (4096+4*257909) := by
    change b.pc+4=_; rw [pb]; rfl
  have pd : d.pc=BitVec.ofNat 64 (4096+4*257910) := by
    change c.pc+4=_; rw [pc']; rfl
  have pe : (parentPrelude state).pc=BitVec.ofNat 64 (4096+4*257911) := by
    change d.pc+4=_; rw [pd]; rfl
  have f0 := full_index_fetch state 257906 (by rw [pc]; rfl) (by decide) (by decide)
  have f1 := full_index_fetch a 257907 pa (by decide) (by decide)
  have f2 := full_index_fetch b 257908 pb (by decide) (by decide)
  have f3 := full_index_fetch c 257909 pc' (by decide) (by decide)
  have f4 := full_index_fetch d 257910 pd (by decide) (by decide)
  have f5 := full_index_fetch (parentPrelude state) 257911 pe (by decide) (by decide)
  have d0 : decodeInstruction (fullExpectedWord 257906) = some (.base (.ADDI .x30 .x0 4095)) := by rfl
  have d1 : decodeInstruction (fullExpectedWord 257907) = some (.base (.SRLI .x30 .x30 18)) := by rfl
  have d2 : decodeInstruction (fullExpectedWord 257908) = some (.base (.LUI .x28 0x200)) := by rfl
  have d3 : decodeInstruction (fullExpectedWord 257909) = some (.base (.ADD .x28 .x28 .x9)) := by rfl
  have d4 : decodeInstruction (fullExpectedWord 257910) = some (.base (.ADDI .x28 .x28 4064)) := by rfl
  have d5 : decodeInstruction (fullExpectedWord 257911) = some (.base (.JAL .x0 1278828)) := by rfl
  rw [d0] at f0
  rw [d1] at f1
  rw [d2] at f2
  rw [d3] at f3
  rw [d4] at f4
  rw [d5] at f5
  have target : (parentPrelude state).pc+signExtend21 1278828=217416 := by rw [pe]; decide
  have jumped : ordinaryStep (parentPrelude state) (.base (.JAL .x0 1278828)) =
      some ((parentPrelude state).setPC 217416) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,MachineState.setPC]
    exact target
  rw [show 6+fuel=(((((fuel+1)+1)+1)+1)+1)+1 by omega,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ f0 (show ordinaryStep state _=some a from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ f1 (show ordinaryStep a _=some b from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ f2 (show ordinaryStep b _=some c from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ f3 (show ordinaryStep c _=some d from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ f4
      (show ordinaryStep d _=some (parentPrelude state) from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ f5 jumped]
  simp [instructionCycles,Execution.charge,←Nat.add_assoc]

theorem parent_prelude_content (s : MachineState) (heap : Nat → BitVec 256) (salts : Index → BitVec 128)
    (count : Nat) (prev : ParentContent s heap salts count) : ParentContent (parentPrelude s) heap salts count := by
  constructor
  · intro n lo hi
    rw [nodeDigest,CommitGolfCandidate.read_buffer_memory_congr _ s (parent_prelude_memory s)]
    exact prev.nodes n lo hi
  · intro i
    rw [nonceBuffer,CommitGolfCandidate.read_buffer_memory_congr _ s (parent_prelude_memory s)]
    exact prev.nonces i

theorem parent_regs_setpc (s : MachineState) (pc : Word) (n : Nat) (r : ParentRegs s n) : ParentRegs (s.setPC pc) n :=
  ⟨r.source,r.target,r.selector,r.size,r.primitive,r.heap⟩

theorem mask_setpc (s : MachineState) (pc : Word) (m : s.getReg .x30=CommitGolfCandidate.ShortTree.digestMaskWord) :
    (s.setPC pc).getReg .x30=CommitGolfCandidate.ShortTree.digestMaskWord := m


/-- The whole parent phase as an oracle computation. -/
def mixedParents (state : MachineState) : OracleComp World MachineState := do
  let full ← fullParentGroups 937408 8192 8388607 1024 (fullEntry state)
  let part ← halfParentsTrace (65535+3840*2167) 1792 ((parentPrelude full).setPC 217416)
  let low ← halfParentGroups 184648 3840 65535 2167 (part.setPC (halfParentNextPC 184648 3840 (3840*2167)))
  let mid ← packedParentsTrace (13738*4) 10583 (low.setPC 682556)
  packedParentGroups 606836 13738 4 (mid.setPC (packedParentNextPC 606836 13738 (13738*4)))

private theorem jump_step (low : MachineState) (pc : low.pc=halfParentPC 184648 3840+8) (fuel : Nat) :
    execute packedWideCommitImage (fuel+1) low true =
      (do let result ← execute packedWideCommitImage fuel (low.setPC 682556) true
          return result.charge 1 0) := by
  have address : low.pc=BitVec.ofNat 64 (4096+4*60500) := by rw [pc]; decide
  have fetched := packed_index_fetch low 60500 address (by decide) (by decide) (by decide)
  have decoded : decodeInstruction (mixedExpectedWord 60500) = some (.base (.JAL .x0 436460)) := by rfl
  rw [decoded] at fetched
  have target : low.pc+signExtend21 436460=682556 := by rw [address]; decide
  have stepped : ordinaryStep low (.base (.JAL .x0 436460)) = some (low.setPC 682556) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,MachineState.setPC]
    exact target
  rw [CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ fetched stepped]
  simp [instructionCycles]

attribute [local irreducible] execute

theorem mixed_parent_phase (state : MachineState) (fuel : Nat)
    (regs : ParentRegs state (2^24-1)) (pc : state.pc=184628) :
    execute packedWideCommitImage (58857724+fuel) state true =
      (do let out ← mixedParents state
          let result ← execute packedWideCommitImage fuel out true
          return result.charge 176298229 16777215) := by
  rw [show 58857724+fuel=4+(25167871+(6+(4*1792+(2+(33289453+((63498+(2+(329719+fuel)))+1)))))) by omega,
    execute_full_entry state pc]
  have entryRegs : ParentRegs (fullEntry state) (8388607+8192*1024) := full_entry_regs state _ regs
  have full := full_group_execution packedWideCommitImage 937408 8192 8388607 full_parent_words
      fixedFullControl (by decide) 1024 (6+(4*1792+(2+(33289453+((63498+(2+(329719+fuel)))+1)))))
      (fullEntry state) (by decide) entryRegs (full_entry_stop state regs.heap) (fun _ => full_entry_pc state)
  rw [half_count_eq _ _ _ (by decide),half_count_eq _ _ _ (by decide)] at full
  simp only [show 3*8192*1024+(2*1024-1)=25167871 by norm_num,
    show 10*8192*1024+(2*1024-1)=83888127 by norm_num,
    show 8192*1024=8388608 by norm_num] at full
  rw [full]
  simp only [mixedParents,bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro fullOut fullReached
  obtain ⟨fullRegs,fullPC,_⟩ := full_groups_post 937408 8192 8388607 1024 (fullEntry state) (by decide)
    (fun _ => full_entry_pc state) entryRegs (full_entry_stop state regs.heap) fullReached
  rw [execute_prelude_copy fullOut ((fullPC (by decide)).trans (by decide))]
  let pre := (parentPrelude fullOut).setPC 217416
  have preRegs : ParentRegs pre (65535+3840*2167+1792) :=
    parent_regs_setpc _ _ _ (parent_prelude_regs fullOut _ fullRegs)
  have prePC : pre.pc=halfParentPC 184648 2048 := by
    change (217416 : Word)=_
    decide
  have preStop : pre.getReg .x28=wordAddress (treeWord 65535) := by
    simp only [pre,MachineState.getReg_setPC]
    exact parent_prelude_stop fullOut fullRegs.heap
  rw [show (parentPrelude fullOut).setPC 217416=pre from rfl,
    half_parent_segment packedWideCommitImage 184648 3840 half_parent_words (65535+3840*2167) 1792 2048
      (2+(33289453+((63498+(2+(329719+fuel)))+1))) pre (by decide) (by decide) preRegs prePC]
  simp only [bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro part partReached
  obtain ⟨partRegs,partPC,part28,_,_⟩ :=
    half_parent_segment_post 184648 (65535+3840*2167) 1792 2048 _ pre preRegs prePC preStop partReached
  have latch := half_parent_latch packedWideCommitImage 184648 3840 fixedHalfControl 65535 (3840*2167)
    (33289453+((63498+(2+(329719+fuel)))+1)) part (by decide) partRegs part28 partPC
  rw [show longParentLatchCost (3840*2167)=2 by decide] at latch
  rw [latch]
  let next := part.setPC (halfParentNextPC 184648 3840 (3840*2167))
  have nextRegs : ParentRegs next (65535+3840*2167) :=
    ⟨partRegs.source,partRegs.target,partRegs.selector,partRegs.size,partRegs.primitive,partRegs.heap⟩
  have nextPC : 0<2167 → next.pc=184648 := fun _ => by
    simp only [next,MachineState.setPC,halfParentNextPC,show 3840*2167≠0 by decide,ite_false]
  have half := half_group_execution packedWideCommitImage 184648 3840 65535 half_parent_words
      fixedHalfControl (by decide) 2167 ((63498+(2+(329719+fuel)))+1) next (by decide) nextRegs part28 nextPC
  rw [half_count_eq _ _ _ (by decide),half_count_eq _ _ _ (by decide)] at half
  simp only [show 4*3840*2167+(2*2167-1)=33289453 by norm_num,
    show 11*3840*2167+(2*2167-1)=91538413 by norm_num,
    show 3840*2167=8321280 by norm_num] at half
  rw [show part.setPC (halfParentNextPC 184648 3840 (3840*2167))=next from rfl,half]
  simp only [bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro low reached
  obtain ⟨lowRegs,lowPC,_,_⟩ := half_groups_post 184648 3840 65535 2167 next (by decide)
    nextPC nextRegs part28 reached
  rw [jump_step low (lowPC (by decide))]
  have entryRegs : ParentRegs (low.setPC 682556) (13738*4+10583) :=
    ⟨lowRegs.source,lowRegs.target,lowRegs.selector,lowRegs.size,lowRegs.primitive,lowRegs.heap⟩
  have entryPC : (low.setPC 682556).pc=packedParentPC 606836 3155 := by
    change (682556 : Word)=packedParentPC 606836 3155
    decide
  rw [packed_parent_segment packedWideCommitImage 606836 13738 packed_parent_words (13738*4) 10583 3155
    (2+(329719+fuel)) (low.setPC 682556) (by decide) (by decide) entryRegs entryPC]
  simp only [bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro mid midReached
  obtain ⟨midRegs,midPC⟩ := packed_parent_segment_post 606836 (13738*4) 10583 3155 _ entryRegs entryPC midReached
  have latch := packed_parent_latch packedWideCommitImage 606836 13738 fixedWideParentControl (13738*4)
    (329719+fuel) mid (by decide) midRegs midPC
  rw [show longParentLatchCost (13738*4)=2 by decide] at latch
  rw [latch]
  let next := mid.setPC (packedParentNextPC 606836 13738 (13738*4))
  have nextRegs : ParentRegs next (13738*4) :=
    ⟨midRegs.source,midRegs.target,midRegs.selector,midRegs.size,midRegs.primitive,midRegs.heap⟩
  have nextPC : 0<4 → next.pc=606836 := fun _ => by
    simp only [next,MachineState.setPC,packedParentNextPC,show 13738*4≠0 by decide,ite_false]
  have groups := packed_group_execution packedWideCommitImage 606836 13738 packed_parent_words
      fixedWideParentControl (by decide) 4 fuel next (by decide) nextRegs nextPC
  rw [packed_count_eq _ _ _ (by decide),packed_count_eq _ _ _ (by decide)] at groups
  simp only [show 6*13738*4+(2*4-1)=329719 by norm_num,
    show 13*13738*4+(2*4-1)=714383 by norm_num] at groups
  rw [show mid.setPC (packedParentNextPC 606836 13738 (13738*4))=next from rfl,groups]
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
  obtain ⟨fullOut,fullReached,part,partReached,low,lowReached,mid,midReached,tail⟩ := reached
  have entryRegs : ParentRegs (fullEntry state) (8388607+8192*1024) := full_entry_regs state _ regs
  obtain ⟨fullRegs,_,full8⟩ := full_groups_post 937408 8192 8388607 1024 (fullEntry state) (by decide)
    (fun _ => full_entry_pc state) entryRegs (full_entry_stop state regs.heap) fullReached
  let pre := (parentPrelude fullOut).setPC 217416
  have preRegs : ParentRegs pre (65535+3840*2167+1792) :=
    parent_regs_setpc _ _ _ (parent_prelude_regs fullOut _ fullRegs)
  have prePC : pre.pc=halfParentPC 184648 2048 := by
    change (217416 : Word)=_
    decide
  have preStop : pre.getReg .x28=wordAddress (treeWord 65535) := by
    simp only [pre,MachineState.getReg_setPC]
    exact parent_prelude_stop fullOut fullRegs.heap
  obtain ⟨partRegs,_,part28,part8,_⟩ :=
    half_parent_segment_post 184648 (65535+3840*2167) 1792 2048 _ pre preRegs prePC preStop partReached
  let next := part.setPC (halfParentNextPC 184648 3840 (3840*2167))
  have nextRegs : ParentRegs next (65535+3840*2167) :=
    ⟨partRegs.source,partRegs.target,partRegs.selector,partRegs.size,partRegs.primitive,partRegs.heap⟩
  have nextPC : 0<2167 → next.pc=184648 := fun _ => by
    simp only [next,MachineState.setPC,halfParentNextPC,show 3840*2167≠0 by decide,ite_false]
  obtain ⟨lowRegs,_,low8,_⟩ := half_groups_post 184648 3840 65535 2167 next (by decide)
    nextPC nextRegs part28 lowReached
  have entryRegs : ParentRegs (low.setPC 682556) (13738*4+10583) :=
    ⟨lowRegs.source,lowRegs.target,lowRegs.selector,lowRegs.size,lowRegs.primitive,lowRegs.heap⟩
  have entryPC : (low.setPC 682556).pc=packedParentPC 606836 3155 := by
    change (682556 : Word)=packedParentPC 606836 3155
    decide
  obtain ⟨midRegs,_⟩ := packed_parent_segment_post 606836 (13738*4) 10583 3155 _ entryRegs entryPC midReached
  have mid8 := packed_sequence_keeps_output _ _ _ midReached
  let next := mid.setPC (packedParentNextPC 606836 13738 (13738*4))
  have nextRegs : ParentRegs next (13738*4) :=
    ⟨midRegs.source,midRegs.target,midRegs.selector,midRegs.size,midRegs.primitive,midRegs.heap⟩
  have nextPC : 0<4 → next.pc=606836 := fun _ => by
    simp only [next,MachineState.setPC,packedParentNextPC,show 13738*4≠0 by decide,ite_false]
  have step := packed_groups_post 606836 13738 4 next (by decide) nextPC nextRegs tail
  have out8 := wide_parent_full_register _ _ _ _ tail
  refine ⟨step.1,step.2 (by decide),?_⟩
  rw [out8]
  change mid.getReg .x8=_
  rw [mid8]
  change low.getReg .x8=_
  rw [low8]
  change part.getReg .x8=_
  rw [part8]
  simp only [pre,MachineState.getReg_setPC]
  rw [parent_prelude_register _ _ (by decide) (by decide),full8]
  exact full_entry_register _ _ (by decide)

open CommitGolfCandidate (checkEvaluation check_evaluation_bind check_evaluation_support)

private theorem check_bind_fst (oracle : Oracle) {α β : Type} (p : OracleComp World α) (f : α → OracleComp World β) :
    (checkEvaluation oracle (p >>= f)).1=(checkEvaluation oracle (f (checkEvaluation oracle p).1)).1 := by
  rw [check_evaluation_bind]

attribute [local irreducible] checkEvaluation halfParentGroups packedParentsTrace packedParentGroups
  fullParentGroups halfParentsTrace

theorem mixed_full_stage (oracle : Oracle) (state : MachineState) (heap : Nat → BitVec 256)
    (salts : Index → BitVec 128)
    (full : ∀ node, 8388607<node → node ≤ 8388607+8192*1024 →
      heap node=oracle.compression (heap (2*node+1) ++ heap (2*node)))
    (prior : ParentContent state heap salts (8388607+8192*1024)) (regs : ParentRegs state (8388607+8192*1024)) :
    ParentContent (checkEvaluation oracle (fullParentGroups 937408 8192 8388607 1024 (fullEntry state))).1
        heap salts 8388607 ∧
      ParentRegs (checkEvaluation oracle (fullParentGroups 937408 8192 8388607 1024 (fullEntry state))).1 8388607 := by
  have entryContent : ParentContent (fullEntry state) heap salts (8388607+8192*1024) := by
    constructor
    · intro n lo hi
      rw [nodeDigest,CommitGolfCandidate.read_buffer_memory_congr _ state (full_entry_memory state)]
      exact prior.nodes n lo hi
    · intro i
      rw [nonceBuffer,CommitGolfCandidate.read_buffer_memory_congr _ state (full_entry_memory state)]
      exact prior.nonces i
  exact full_parent_content oracle 937408 8192 8388607 1024 (fullEntry state) heap salts
    (by decide) full entryContent (full_entry_regs state _ regs)

theorem mixed_part_stage (oracle : Oracle) (fullOut : MachineState) (heap : Nat → BitVec 256)
    (salts : Index → BitVec 128)
    (low : ∀ node, 65535<node → node ≤ 8388607 →
      heap node=CommitGolfCandidate.ShortTree.pad240 (oracle.compression (heap (2*node+1) ++ heap (2*node))))
    (fullContent : ParentContent fullOut heap salts (65535+3840*2167+1792))
    (fullRegs : ParentRegs fullOut (65535+3840*2167+1792)) :
    ParentContent (checkEvaluation oracle (halfParentsTrace (65535+3840*2167) 1792
        ((parentPrelude fullOut).setPC 217416))).1 heap salts (65535+3840*2167) ∧
      ParentRegs (checkEvaluation oracle (halfParentsTrace (65535+3840*2167) 1792
        ((parentPrelude fullOut).setPC 217416))).1 (65535+3840*2167) ∧
      (checkEvaluation oracle (halfParentsTrace (65535+3840*2167) 1792
        ((parentPrelude fullOut).setPC 217416))).1.getReg .x28=wordAddress (treeWord 65535) ∧
      (checkEvaluation oracle (halfParentsTrace (65535+3840*2167) 1792
        ((parentPrelude fullOut).setPC 217416))).1.getReg .x30=CommitGolfCandidate.ShortTree.digestMaskWord := by
  have preRegs : ParentRegs ((parentPrelude fullOut).setPC 217416) (65535+3840*2167+1792) :=
    parent_regs_setpc _ _ _ (parent_prelude_regs fullOut _ fullRegs)
  have preContent : ParentContent ((parentPrelude fullOut).setPC 217416) heap salts (65535+3840*2167+1792) :=
    content_setpc _ _ heap salts _ (parent_prelude_content _ _ _ _ fullContent)
  have body := half_sequence_semantics oracle ((parentPrelude fullOut).setPC 217416) heap salts
    (65535+3840*2167) 1792 (by decide) (fun node lo hi => low node (by omega) (by omega)) preContent preRegs
  have prePC : ((parentPrelude fullOut).setPC 217416).pc=halfParentPC 184648 2048 := by
    change (217416 : Word)=_
    decide
  have preStop : ((parentPrelude fullOut).setPC 217416).getReg .x28=wordAddress (treeWord 65535) := by
    simp only [MachineState.getReg_setPC]
    exact parent_prelude_stop fullOut fullRegs.heap
  have preMask : ((parentPrelude fullOut).setPC 217416).getReg .x30=CommitGolfCandidate.ShortTree.digestMaskWord := by
    simp only [MachineState.getReg_setPC]
    exact parent_prelude_mask fullOut
  obtain ⟨_,_,part28,_,part30⟩ := half_parent_segment_post 184648 (65535+3840*2167) 1792 2048 _
    ((parentPrelude fullOut).setPC 217416) preRegs prePC preStop (check_evaluation_support oracle _)
  exact ⟨body.1,body.2,part28,part30.trans preMask⟩

theorem mixed_half_stage (oracle : Oracle) (part : MachineState) (heap : Nat → BitVec 256)
    (salts : Index → BitVec 128)
    (low : ∀ node, 65535<node → node ≤ 8388607 →
      heap node=CommitGolfCandidate.ShortTree.pad240 (oracle.compression (heap (2*node+1) ++ heap (2*node))))
    (partContent : ParentContent part heap salts (65535+3840*2167))
    (partRegs : ParentRegs part (65535+3840*2167))
    (part28 : part.getReg .x28=wordAddress (treeWord 65535))
    (part30 : part.getReg .x30=CommitGolfCandidate.ShortTree.digestMaskWord) :
    ParentContent (checkEvaluation oracle (halfParentGroups 184648 3840 65535 2167
        (part.setPC (halfParentNextPC 184648 3840 (3840*2167))))).1 heap salts 65535 ∧
      ParentRegs (checkEvaluation oracle (halfParentGroups 184648 3840 65535 2167
        (part.setPC (halfParentNextPC 184648 3840 (3840*2167))))).1 65535 ∧
      (checkEvaluation oracle (halfParentGroups 184648 3840 65535 2167
        (part.setPC (halfParentNextPC 184648 3840 (3840*2167))))).1.getReg .x30 =
        CommitGolfCandidate.ShortTree.digestMaskWord := by
  have lowContent := half_parent_content oracle 184648 3840 65535 2167
    (part.setPC (halfParentNextPC 184648 3840 (3840*2167))) heap salts (by decide)
    (fun node lo hi => low node lo (by omega)) (content_setpc _ _ heap salts _ partContent)
    (parent_regs_setpc _ _ _ partRegs)
  have nextPC : 0<2167 → (part.setPC (halfParentNextPC 184648 3840 (3840*2167))).pc=184648 := fun _ => by
    simp only [MachineState.setPC,halfParentNextPC,show 3840*2167≠0 by decide,ite_false]
  have next28 : (part.setPC (halfParentNextPC 184648 3840 (3840*2167))).getReg .x28=wordAddress (treeWord 65535) := by
    simp only [MachineState.getReg_setPC]
    exact part28
  obtain ⟨lowRegs,_,_,low30⟩ := half_groups_post 184648 3840 65535 2167
    (part.setPC (halfParentNextPC 184648 3840 (3840*2167))) (by decide) nextPC
    (parent_regs_setpc _ _ _ partRegs) next28 (check_evaluation_support oracle _)
  refine ⟨lowContent,lowRegs,?_⟩
  rw [low30,MachineState.getReg_setPC]
  exact part30

theorem mixed_high_facts (oracle : Oracle) (lowOut : MachineState) (heap : Nat → BitVec 256)
    (salts : Index → BitVec 128)
    (high : ∀ node, 0<node → node ≤ 13738*4+10583 →
      heap node=projectReply (oracle.compression (heap (2*node+1) ++ heap (2*node))))
    (lowContent : ParentContent lowOut heap salts (13738*4+10583))
    (lowRegs : ParentRegs lowOut (13738*4+10583))
    (low30 : lowOut.getReg .x30=CommitGolfCandidate.ShortTree.digestMaskWord) :
    ParentContent (checkEvaluation oracle (packedParentGroups 606836 13738 4
      ((checkEvaluation oracle (packedParentsTrace (13738*4) 10583 (lowOut.setPC 682556))).1.setPC
        (packedParentNextPC 606836 13738 (13738*4))))).1 heap salts 0 := by
  have mask : (lowOut.setPC 682556).getReg .x30=CommitGolfCandidate.ShortTree.digestMaskWord := by
    rw [MachineState.getReg_setPC]
    exact low30
  have entryRegs : ParentRegs (lowOut.setPC 682556) (13738*4+10583) :=
    ⟨lowRegs.source,lowRegs.target,lowRegs.selector,lowRegs.size,lowRegs.primitive,lowRegs.heap⟩
  have entryContent : ParentContent (lowOut.setPC 682556) heap salts (13738*4+10583) :=
    content_setpc _ _ heap salts _ lowContent
  have body := packed_sequence_semantics oracle (lowOut.setPC 682556) heap salts (13738*4) 10583 (by decide)
    (fun node lo hi => high node (by omega) hi) entryContent entryRegs mask
  exact packed_parent_content oracle 606836 13738 4 _ heap salts (by decide)
    (fun node lo hi => high node lo (by omega)) (content_setpc _ _ heap salts _ body.1)
    (parent_regs_setpc _ _ _ body.2.1) (mask_setpc _ _ body.2.2)

theorem mixed_parent_content (oracle : Oracle) (state : MachineState) (heap : Nat → BitVec 256)
    (salts : Index → BitVec 128)
    (full : ∀ node, 8388607<node → node ≤ 8388607+8192*1024 →
      heap node=oracle.compression (heap (2*node+1) ++ heap (2*node)))
    (low : ∀ node, 65535<node → node ≤ 8388607 →
      heap node=CommitGolfCandidate.ShortTree.pad240 (oracle.compression (heap (2*node+1) ++ heap (2*node))))
    (high : ∀ node, 0<node → node ≤ 13738*4+10583 →
      heap node=projectReply (oracle.compression (heap (2*node+1) ++ heap (2*node))))
    (prior : ParentContent state heap salts (8388607+8192*1024)) (regs : ParentRegs state (8388607+8192*1024)) :
    ParentContent (checkEvaluation oracle (mixedParents state)).1 heap salts 0 := by
  obtain ⟨fc,fr⟩ := mixed_full_stage oracle state heap salts full prior regs
  obtain ⟨pc,pr,p28,p30⟩ := mixed_part_stage oracle _ heap salts low fc fr
  obtain ⟨c,r,m⟩ := mixed_half_stage oracle _ heap salts low pc pr p28 p30
  unfold mixedParents
  simp only [check_bind_fst]
  exact mixed_high_facts oracle _ heap salts high c r m

theorem counted_mixed_parents (oracle : Oracle) (state : MachineState) :
    RunPublic oracle (mixedParents state) 16777215 := by
  unfold mixedParents
  rw [show 16777215=8192*1024+(1792+(3840*2167+(10583+13738*4))) by norm_num]
  exact run_bind_public oracle _ _ _ _ (counted_wide_groups ..)
    (fun full => run_bind_public oracle _ _ _ _ (counted_half_parents ..)
      (fun part => run_bind_public oracle _ _ _ _ (counted_half_groups ..)
        (fun low => run_bind_public oracle _ _ _ _ (counted_packed_parents ..) (fun mid => counted_packed_groups ..))))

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
