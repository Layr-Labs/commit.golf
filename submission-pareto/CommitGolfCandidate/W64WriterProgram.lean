import CommitGolfCandidate.CapBChunkCode
import CommitGolfCandidate.W64WriterImage
import CommitGolfCandidate.CapBFlowWords
import CommitGolfCandidate.CapBNavStep
import CommitGolfCandidate.CapBFlowAtoms
import CommitGolfCandidate.CapBFlow
import CommitGolfCandidate.CapBCopy
import CommitGolfCandidate.CapBFlushCore
import CommitGolfCandidate.CapBFlush
import CommitGolfCandidate.CapBGuard
import CommitGolfCandidate.CapBHandlerCode
import CommitGolfCandidate.CapBHandler
import CommitGolfCandidate.CapBWalkApi
import CommitGolfCandidate.CapBInvariant
import CommitGolfCandidate.CapBPrepCode
import CommitGolfCandidate.CapBPrep
import CommitGolfCandidate.CapBWalk
import CommitGolfCandidate.CapBStart
import CommitGolfCandidate.H21OpenPost
import CommitGolfCandidate.CapBResult
import CommitGolfCandidate.GroupOpenCapMoves
import CommitGolfCandidate.GroupOpenWalk
import CommitGolfCandidate.K3OpenChainRows
import CommitGolfCandidate.K3OpenChainLink
import CommitGolfCandidate.K3OpenChainRun
import CommitGolfCandidate.Layout2Loop
import CommitGolfCandidate.Layout2FusedRows
import CommitGolfCandidate.Layout2FusedStep
import CommitGolfCandidate.Layout2Steps
import CommitGolfCandidate.Layout2FusedLoop
import CommitGolfCandidate.Layout2CapBridge
import CommitGolfCandidate.Layout2Full

set_option pp.maxSteps 180

set_option Elab.async false

namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.GroupedOpening

open TwoPermutationPrototype.GroupedOpening.CapB (entryLen)

set_option maxRecDepth 20000

set_option maxHeartbeats 4000000

/-- The 4096 block words of the image decode to the block table (one kernel pass). -/
theorem w64_block_table_code :
    ((CommitGolfCandidate.W64.WriterImage.im.code.drop 8224).take 4096).map CommitGolfCandidate.CapB.decodeBase=blockTable.map some := by
  exact (congrArg (List.map CommitGolfCandidate.CapB.decodeBase) (CommitGolfCandidate.W64.WriterImage.slice 8224 4096 (by decide) (by decide))).trans block_table_code

private theorem w64_flat_uniform {β : Type} (f : Nat → List β) (L : Nat) : ∀ (xs : List Nat),
    (∀ a ∈ xs, (f a).length=L) → ∀ m j, (hm : m<xs.length) → j<L → (xs.flatMap f)[L*m+j]?=(f xs[m])[j]?
  | [], _, m, j, hm, _ => absurd hm (by simp)
  | x :: rest, hL, m, j, hm, hj => by
    have hx : (f x).length=L := hL x (by simp)
    rw [List.flatMap_cons]
    cases m with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by omega)]
      rfl
    | succ m =>
      rw [List.getElem?_append_right (by rw [hx]; nlinarith), hx,
        show L*(m+1)+j-L=L*m+j by rw [Nat.mul_succ]; omega]
      exact w64_flat_uniform f L rest (fun a ha => hL a (List.mem_cons_of_mem _ ha)) m j
        (by simpa using hm) hj

private theorem w64_bind_of_map {α β : Type} (o : Option α) (f : α → Option β) (p : Option β)
    (h : o.map f=p.map some) : o.bind f=p := by
  cases o <;> cases p <;> simp_all

/-- Word `j` of block `mask` decodes to word `j` of the padded block. -/
theorem w64_block_decode (mask j : Nat) (hm : mask<256) (hj : j<16) :
    (CommitGolfCandidate.W64.WriterImage.im.code[chunkBlockWord mask+j]?).bind CommitGolfCandidate.CapB.decodeBase=(paddedBlock mask)[j]? := by
  have eq := congrArg (fun l => l[16*mask+j]?) w64_block_table_code
  simp only [List.getElem?_map] at eq
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at eq
  have table : blockTable[16*mask+j]?=(paddedBlock mask)[j]? := by
    have h := w64_flat_uniform paddedBlock 16 (List.range 256)
      (fun a ha => padded_length a (List.mem_range.mp ha)) mask j (by simpa using hm) hj
    simpa [blockTable] using h
  rw [table] at eq
  unfold chunkBlockWord
  rw [show 8224+16*mask+j=8224+(16*mask+j) by omega]
  exact w64_bind_of_map _ _ _ eq

/-- Instruction `j` of the block code of a marked mask. -/
theorem w64_block_instr (mask j : Nat) (hm : mask<256) (nz : mask ≠ 0)
    (hj : j<(blockCode (chunkEntries mask) (chunkBlockWord mask)).length) :
    (CommitGolfCandidate.W64.WriterImage.im.code[chunkBlockWord mask+j]?).bind CommitGolfCandidate.CapB.decodeBase=
      (blockCode (chunkEntries mask) (chunkBlockWord mask))[j]? := by
  have fits := block_fits mask hm nz
  rw [w64_block_decode mask j hm (by omega), paddedBlock]
  simp only [nz, ite_false]
  rw [List.getElem?_append_left hj]

/-- The block code from word `w` decodes as listed. -/
def w64_BlockAt (rs : List Nat) (w : Nat) : Prop :=
  ∀ j<(blockCode rs w).length, (CommitGolfCandidate.W64.WriterImage.im.code[w+j]?).bind CommitGolfCandidate.CapB.decodeBase=(blockCode rs w)[j]?

theorem w64_block_at_tail (r : Nat) (rest : List Nat) (w : Nat) (code : w64_BlockAt (r :: rest) w) :
    w64_BlockAt rest (w+entryLen r) := by
  intro j hj
  have total : (blockCode (r :: rest) w).length=entryLen r+(blockCode rest (w+entryLen r)).length := by
    simp [blockCode, entry_code_length]
  have h := code (entryLen r+j) (by omega)
  rw [show w+(entryLen r+j)=w+entryLen r+j by omega] at h
  rw [h, blockCode, List.getElem?_append_right (by rw [entry_code_length]; omega), entry_code_length,
    show entryLen r+j-entryLen r=j by omega]

theorem w64_block_at_head (r : Nat) (rest : List Nat) (w : Nat) (code : w64_BlockAt (r :: rest) w) (j : Nat)
    (hj : j<entryLen r) :
    (CommitGolfCandidate.W64.WriterImage.im.code[w+j]?).bind CommitGolfCandidate.CapB.decodeBase=(entryCode r w)[j]? := by
  have h := code j (by simp [blockCode, entry_code_length]; omega)
  rw [h, blockCode, List.getElem?_append_left (by rw [entry_code_length]; exact hj)]

end CommitGolfCandidate.CapB

set_option Elab.async false

namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

open TwoPermutationPrototype.GroupedOpening (openingImage)

open TwoPermutationPrototype.Opening (getReg_setReg getReg_setMem)

set_option maxRecDepth 12000

set_option maxHeartbeats 1100000

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

theorem w64_word661 : (CommitGolfCandidate.W64.WriterImage.im.code[661]?).bind decodeInstruction=some (.base (.SLLI .x16 .x6 3)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word661

theorem w64_word662 : (CommitGolfCandidate.W64.WriterImage.im.code[662]?).bind decodeInstruction=some (.base (.ADD .x7 .x26 .x16)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word662

theorem w64_word663 : (CommitGolfCandidate.W64.WriterImage.im.code[663]?).bind decodeInstruction=some (.base (.LD .x28 .x7 0)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word663

theorem w64_word664 : (CommitGolfCandidate.W64.WriterImage.im.code[664]?).bind decodeInstruction=some (.base (.BEQ .x28 .x0 152)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word664

theorem w64_word665 : (CommitGolfCandidate.W64.WriterImage.im.code[665]?).bind decodeInstruction=some (.base (.BGEU .x16 .x27 12)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word665

theorem w64_word666 : (CommitGolfCandidate.W64.WriterImage.im.code[666]?).bind decodeInstruction=some (.base (.SLLI .x6 .x6 1)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word666

theorem w64_word667 : (CommitGolfCandidate.W64.WriterImage.im.code[667]?).bind decodeInstruction=some (.base (.JAL .x0 2097128)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word667

theorem w64_word668 : (CommitGolfCandidate.W64.WriterImage.im.code[668]?).bind decodeInstruction=some (.base (.SLLI .x28 .x28 6)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word668

theorem w64_word669 : (CommitGolfCandidate.W64.WriterImage.im.code[669]?).bind decodeInstruction=some (.base (.LUI .x11 9)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word669

theorem w64_word670 : (CommitGolfCandidate.W64.WriterImage.im.code[670]?).bind decodeInstruction=some (.base (.ADD .x11 .x11 .x28)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word670

theorem w64_word671 : (CommitGolfCandidate.W64.WriterImage.im.code[671]?).bind decodeInstruction=some (.base (.JALR .x0 .x11 128)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word671

theorem w64_word703 : (CommitGolfCandidate.W64.WriterImage.im.code[703]?).bind decodeInstruction=some (.base (.ANDI .x7 .x6 1)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word703

theorem w64_word704 : (CommitGolfCandidate.W64.WriterImage.im.code[704]?).bind decodeInstruction=some (.base (.BEQ .x7 .x0 8016)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word704

theorem w64_word660 : (CommitGolfCandidate.W64.WriterImage.im.code[660]?).bind decodeInstruction=some (.base (.ADDI .x6 .x6 1)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word660

theorem w64_word705 : (CommitGolfCandidate.W64.WriterImage.im.code[705]?).bind decodeInstruction=some (.base (.SRLI .x6 .x6 1)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word705

theorem w64_word706 : (CommitGolfCandidate.W64.WriterImage.im.code[706]?).bind decodeInstruction=some (.base (.BNE .x6 .x23 8180)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word706

theorem w64_word707 : (CommitGolfCandidate.W64.WriterImage.im.code[707]?).bind decodeInstruction=some (.base (.JAL .x0 23796)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word707

theorem w64_word7155 : (CommitGolfCandidate.W64.WriterImage.im.code[7155]?).bind decodeInstruction=some (.base (.ADDI .x6 .x0 1)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word7155

theorem w64_word7156 : (CommitGolfCandidate.W64.WriterImage.im.code[7156]?).bind decodeInstruction=some (.base (.LUI .x19 7)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word7156

theorem w64_word7157 : (CommitGolfCandidate.W64.WriterImage.im.code[7157]?).bind decodeInstruction=some (.base (.ADDI .x24 .x19 0)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word7157

theorem w64_word7158 : (CommitGolfCandidate.W64.WriterImage.im.code[7158]?).bind decodeInstruction=some (.base (.ANDI .x14 .x21 7)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word7158

theorem w64_word7159 : (CommitGolfCandidate.W64.WriterImage.im.code[7159]?).bind decodeInstruction=some (.base (.BEQ .x14 .x0 12)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word7159

theorem w64_word7160 : (CommitGolfCandidate.W64.WriterImage.im.code[7160]?).bind decodeInstruction=some (.base (.ADDI .x14 .x21 0)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word7160

theorem w64_word7161 : (CommitGolfCandidate.W64.WriterImage.im.code[7161]?).bind decodeInstruction=some (.base (.LUI .x21 3)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word7161

theorem w64_word7162 : (CommitGolfCandidate.W64.WriterImage.im.code[7162]?).bind decodeInstruction=some (.base (.JAL .x0 2071148)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word7162

theorem w64_word6656 : (CommitGolfCandidate.W64.WriterImage.im.code[6656]?).bind decodeInstruction=some (.base (.BEQ .x19 .x24 24)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word6656

theorem w64_word6657 : (CommitGolfCandidate.W64.WriterImage.im.code[6657]?).bind decodeInstruction=some (.base (.SUB .x6 .x19 .x24)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word6657

theorem w64_word6658 : (CommitGolfCandidate.W64.WriterImage.im.code[6658]?).bind decodeInstruction=some (.base (.SRLI .x6 .x6 1)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word6658

theorem w64_word6659 : (CommitGolfCandidate.W64.WriterImage.im.code[6659]?).bind decodeInstruction=some (.base (.LUI .x7 8)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word6659

theorem w64_word6660 : (CommitGolfCandidate.W64.WriterImage.im.code[6660]?).bind decodeInstruction=some (.base (.ADD .x7 .x7 .x6)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word6660

theorem w64_word6661 : (CommitGolfCandidate.W64.WriterImage.im.code[6661]?).bind decodeInstruction=some (.base (.JALR .x0 .x7 2144)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word6661

theorem w64_word6662 : (CommitGolfCandidate.W64.WriterImage.im.code[6662]?).bind decodeInstruction=some (.base (.BEQ .x14 .x0 36)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word6662

theorem w64_word6663 : (CommitGolfCandidate.W64.WriterImage.im.code[6663]?).bind decodeInstruction=some (.base (.LUI .x6 3)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word6663

theorem w64_word6664 : (CommitGolfCandidate.W64.WriterImage.im.code[6664]?).bind decodeInstruction=some (.base (.BEQ .x6 .x21 24)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word6664

theorem w64_word6665 : (CommitGolfCandidate.W64.WriterImage.im.code[6665]?).bind decodeInstruction=some (.base (.LBU .x7 .x6 0)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word6665

theorem w64_word6666 : (CommitGolfCandidate.W64.WriterImage.im.code[6666]?).bind decodeInstruction=some (.base (.SB .x14 .x7 0)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word6666

theorem w64_word6667 : (CommitGolfCandidate.W64.WriterImage.im.code[6667]?).bind decodeInstruction=some (.base (.ADDI .x6 .x6 1)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word6667

theorem w64_word6668 : (CommitGolfCandidate.W64.WriterImage.im.code[6668]?).bind decodeInstruction=some (.base (.ADDI .x14 .x14 1)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word6668

theorem w64_word6669 : (CommitGolfCandidate.W64.WriterImage.im.code[6669]?).bind decodeInstruction=some (.base (.BNE .x6 .x21 8176)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word6669

theorem w64_word6670 : (CommitGolfCandidate.W64.WriterImage.im.code[6670]?).bind decodeInstruction=some (.base (.ADDI .x21 .x14 0)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word6670

theorem w64_word6671 : (CommitGolfCandidate.W64.WriterImage.im.code[6671]?).bind decodeInstruction=some (.base (.JAL .x0 22596)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word6671

end CommitGolfCandidate.CapB

set_option Elab.async false

namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

open TwoPermutationPrototype.Opening (getReg_setReg)

open TwoPermutationPrototype.GroupedOpening (openingImage)

set_option maxRecDepth 12000

attribute [local irreducible] execute openingImage

theorem w64_assignNav (s : MachineState) (w : Nat) (inst : Instr) (d : Reg) (v : Word)
    (here : s.pc=pc w) (small : w<2^40) (code : (CommitGolfCandidate.W64.WriterImage.im.code[w]?).bind decodeInstruction=some (.base inst))
    (ok : ordinaryStep s (.base inst)=some (execInstrBr s inst)) (cost : instructionCycles (.base inst)=1)
    (effect : execInstrBr s inst=(s.setReg d v).setPC (s.pc+4)) (nz : d≠.x0) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=pc (w+1) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if d=r then v else s.getReg r) := by
  have h:=one small here code ok
  rw [cost,effect] at h
  refine ⟨_,h,?_,?_,?_⟩
  · exact (congrArg (fun a : Word=>a+4) here).trans (pc_add w)
  · cases d <;> rfl
  · intro r;simp [getReg_setReg,nz]

theorem w64_branchNav (s : MachineState) (w d : Nat) (inst : Instr) (flag : Bool)
    (here : s.pc=pc w) (small : w<2^40) (code : (CommitGolfCandidate.W64.WriterImage.im.code[w]?).bind decodeInstruction=some (.base inst))
    (ok : ordinaryStep s (.base inst)=some (execInstrBr s inst)) (cost : instructionCycles (.base inst)=1)
    (effect : execInstrBr s inst=s.setPC (if flag then pc d else pc (w+1))) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(if flag then pc d else pc (w+1)) ∧ t.mem=s.mem ∧ ∀r,t.getReg r=s.getReg r := by
  have h:=one small here code ok;rw [cost,effect] at h
  exact ⟨_,h,rfl,rfl,fun _=>rfl⟩

theorem w64_jumpNav (s : MachineState) (w : Nat) (inst : Instr) (dest : Word)
    (here : s.pc=pc w) (small : w<2^40) (code : (CommitGolfCandidate.W64.WriterImage.im.code[w]?).bind decodeInstruction=some (.base inst))
    (ok : ordinaryStep s (.base inst)=some (execInstrBr s inst)) (cost : instructionCycles (.base inst)=1)
    (effect : execInstrBr s inst=s.setPC dest) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=dest ∧ t.mem=s.mem ∧ ∀r,t.getReg r=s.getReg r := by
  have h:=one small here code ok;rw [cost,effect] at h;exact ⟨_,h,rfl,rfl,fun _=>rfl⟩

end CommitGolfCandidate.CapB

set_option Elab.async false

namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

open TwoPermutationPrototype.GroupedOpening (openingImage)

set_option maxRecDepth 12000

set_option maxHeartbeats 900000

theorem w64_leaf661 (s : MachineState) (here : s.pc=pc 661) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 662) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x16=r then ((s.getReg .x6) <<< (3:Nat)) else s.getReg r) := by
  apply w64_assignNav s 661 (.SLLI .x16 .x6 3) .x16 (((s.getReg .x6) <<< (3:Nat))) here (by decide) w64_word661 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf662 (s : MachineState) (here : s.pc=pc 662) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 663) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x7=r then ((s.getReg .x26)+(s.getReg .x16)) else s.getReg r) := by
  apply w64_assignNav s 662 (.ADD .x7 .x26 .x16) .x7 (((s.getReg .x26)+(s.getReg .x16))) here (by decide) w64_word662 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf663 (s : MachineState) (here : s.pc=pc 663) (valid : accessValid (s.getReg .x7) 8=true) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 664) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x28=r then (s.getMem (s.getReg .x7)) else s.getReg r) := by
  have ok : ordinaryStep s (.base (.LD .x28 .x7 0))=some (execInstrBr s (.LD .x28 .x7 0)) := by
    have a : memoryArgumentsValid s (.LD .x28 .x7 0)=true := by simpa [memoryArgumentsValid,memAccess,signExtend12] using valid
    simp only [ordinaryStep,a,ite_true]
  apply w64_assignNav s 663 (.LD .x28 .x7 0) .x28 ((s.getMem (s.getReg .x7))) here (by decide) w64_word663 ok rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf664 (s : MachineState) (here : s.pc=pc 664) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(if (s.getReg .x28) == 0#64 then pc 702 else pc 665) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_branchNav s 664 702 (.BEQ .x28 .x0 152) ((s.getReg .x28) == 0#64) here (by decide) w64_word664 rfl rfl
  have yes : s.pc+signExtend13 152=pc 702 := (congrArg (fun a : Word=>a+signExtend13 152) here).trans (by decide +kernel)
  have no : s.pc+4=pc 665 := (congrArg (fun a : Word=>a+4) here).trans (pc_add 664)
  simp only [execInstrBr,yes,no ,show s.getReg .x0=0#64 from rfl] <;> split <;> simp_all

theorem w64_leaf665 (s : MachineState) (here : s.pc=pc 665) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(if !(BitVec.ult (s.getReg .x16) (s.getReg .x27)) then pc 668 else pc 666) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_branchNav s 665 668 (.BGEU .x16 .x27 12) (!(BitVec.ult (s.getReg .x16) (s.getReg .x27))) here (by decide) w64_word665 rfl rfl
  have yes : s.pc+signExtend13 12=pc 668 := (congrArg (fun a : Word=>a+signExtend13 12) here).trans (by decide +kernel)
  have no : s.pc+4=pc 666 := (congrArg (fun a : Word=>a+4) here).trans (pc_add 665)
  simp only [execInstrBr,yes,no,Bool.not_eq_true',Bool.eq_false_iff ,show s.getReg .x0=0#64 from rfl] <;> split <;> simp_all

theorem w64_leaf666 (s : MachineState) (here : s.pc=pc 666) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 667) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x6=r then ((s.getReg .x6) <<< (1:Nat)) else s.getReg r) := by
  apply w64_assignNav s 666 (.SLLI .x6 .x6 1) .x6 (((s.getReg .x6) <<< (1:Nat))) here (by decide) w64_word666 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf667 (s : MachineState) (here : s.pc=pc 667) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 661) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_jumpNav s 667 (.JAL .x0 2097128) (pc 661) here (by decide) w64_word667 rfl rfl
  have eq : s.pc+signExtend21 2097128=pc 661 := (congrArg (fun v : Word=>v+signExtend21 2097128) here).trans (by decide +kernel)
  change s.setPC _=s.setPC _;rw [eq]

theorem w64_leaf668 (s : MachineState) (here : s.pc=pc 668) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 669) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x28=r then ((s.getReg .x28) <<< (6:Nat)) else s.getReg r) := by
  apply w64_assignNav s 668 (.SLLI .x28 .x28 6) .x28 (((s.getReg .x28) <<< (6:Nat))) here (by decide) w64_word668 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf669 (s : MachineState) (here : s.pc=pc 669) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 670) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x11=r then 36864#64 else s.getReg r) := by
  apply w64_assignNav s 669 (.LUI .x11 9) .x11 (36864#64) here (by decide) w64_word669 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf670 (s : MachineState) (here : s.pc=pc 670) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 671) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x11=r then ((s.getReg .x11)+(s.getReg .x28)) else s.getReg r) := by
  apply w64_assignNav s 670 (.ADD .x11 .x11 .x28) .x11 (((s.getReg .x11)+(s.getReg .x28))) here (by decide) w64_word670 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf671 (s : MachineState) (here : s.pc=pc 671) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(((s.getReg .x11)+128#64) &&& ~~~1#64) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_jumpNav s 671 (.JALR .x0 .x11 128) _ here (by decide) w64_word671 rfl rfl
  simp [execInstrBr,signExtend12,MachineState.setReg]

theorem w64_leaf703 (s : MachineState) (here : s.pc=pc 703) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 704) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x7=r then ((s.getReg .x6) &&& 1#64) else s.getReg r) := by
  apply w64_assignNav s 703 (.ANDI .x7 .x6 1) .x7 (((s.getReg .x6) &&& 1#64)) here (by decide) w64_word703 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf704 (s : MachineState) (here : s.pc=pc 704) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(if (s.getReg .x7) == 0#64 then pc 660 else pc 705) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_branchNav s 704 660 (.BEQ .x7 .x0 8016) ((s.getReg .x7) == 0#64) here (by decide) w64_word704 rfl rfl
  have yes : s.pc+signExtend13 8016=pc 660 := (congrArg (fun a : Word=>a+signExtend13 8016) here).trans (by decide +kernel)
  have no : s.pc+4=pc 705 := (congrArg (fun a : Word=>a+4) here).trans (pc_add 704)
  simp only [execInstrBr,yes,no ,show s.getReg .x0=0#64 from rfl] <;> split <;> simp_all

theorem w64_leaf660 (s : MachineState) (here : s.pc=pc 660) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 661) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x6=r then ((s.getReg .x6)+1#64) else s.getReg r) := by
  apply w64_assignNav s 660 (.ADDI .x6 .x6 1) .x6 (((s.getReg .x6)+1#64)) here (by decide) w64_word660 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf705 (s : MachineState) (here : s.pc=pc 705) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 706) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x6=r then ((s.getReg .x6) >>> (1:Nat)) else s.getReg r) := by
  apply w64_assignNav s 705 (.SRLI .x6 .x6 1) .x6 (((s.getReg .x6) >>> (1:Nat))) here (by decide) w64_word705 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf706 (s : MachineState) (here : s.pc=pc 706) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(if (s.getReg .x6) != (s.getReg .x23) then pc 703 else pc 707) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_branchNav s 706 703 (.BNE .x6 .x23 8180) ((s.getReg .x6) != (s.getReg .x23)) here (by decide) w64_word706 rfl rfl
  have yes : s.pc+signExtend13 8180=pc 703 := (congrArg (fun a : Word=>a+signExtend13 8180) here).trans (by decide +kernel)
  have no : s.pc+4=pc 707 := (congrArg (fun a : Word=>a+4) here).trans (pc_add 706)
  simp only [execInstrBr,yes,no ,show s.getReg .x0=0#64 from rfl] <;> split <;> simp_all

theorem w64_leaf707 (s : MachineState) (here : s.pc=pc 707) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 6656) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_jumpNav s 707 (.JAL .x0 23796) (pc 6656) here (by decide) w64_word707 rfl rfl
  have eq : s.pc+signExtend21 23796=pc 6656 := (congrArg (fun v : Word=>v+signExtend21 23796) here).trans (by decide +kernel)
  change s.setPC _=s.setPC _;rw [eq]

theorem w64_leaf7155 (s : MachineState) (here : s.pc=pc 7155) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 7156) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x6=r then 1#64 else s.getReg r) := by
  apply w64_assignNav s 7155 (.ADDI .x6 .x0 1) .x6 (1#64) here (by decide) w64_word7155 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf7156 (s : MachineState) (here : s.pc=pc 7156) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 7157) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x19=r then 28672#64 else s.getReg r) := by
  apply w64_assignNav s 7156 (.LUI .x19 7) .x19 (28672#64) here (by decide) w64_word7156 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf7157 (s : MachineState) (here : s.pc=pc 7157) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 7158) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x24=r then (s.getReg .x19) else s.getReg r) := by
  apply w64_assignNav s 7157 (.ADDI .x24 .x19 0) .x24 ((s.getReg .x19)) here (by decide) w64_word7157 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf7158 (s : MachineState) (here : s.pc=pc 7158) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 7159) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x14=r then ((s.getReg .x21) &&& 7#64) else s.getReg r) := by
  apply w64_assignNav s 7158 (.ANDI .x14 .x21 7) .x14 (((s.getReg .x21) &&& 7#64)) here (by decide) w64_word7158 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf7159 (s : MachineState) (here : s.pc=pc 7159) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(if (s.getReg .x14) == 0#64 then pc 7162 else pc 7160) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_branchNav s 7159 7162 (.BEQ .x14 .x0 12) ((s.getReg .x14) == 0#64) here (by decide) w64_word7159 rfl rfl
  have yes : s.pc+signExtend13 12=pc 7162 := (congrArg (fun a : Word=>a+signExtend13 12) here).trans (by decide +kernel)
  have no : s.pc+4=pc 7160 := (congrArg (fun a : Word=>a+4) here).trans (pc_add 7159)
  simp only [execInstrBr,yes,no ,show s.getReg .x0=0#64 from rfl] <;> split <;> simp_all

theorem w64_leaf7160 (s : MachineState) (here : s.pc=pc 7160) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 7161) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x14=r then (s.getReg .x21) else s.getReg r) := by
  apply w64_assignNav s 7160 (.ADDI .x14 .x21 0) .x14 ((s.getReg .x21)) here (by decide) w64_word7160 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf7161 (s : MachineState) (here : s.pc=pc 7161) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 7162) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x21=r then 12288#64 else s.getReg r) := by
  apply w64_assignNav s 7161 (.LUI .x21 3) .x21 (12288#64) here (by decide) w64_word7161 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf7162 (s : MachineState) (here : s.pc=pc 7162) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 661) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_jumpNav s 7162 (.JAL .x0 2071148) (pc 661) here (by decide) w64_word7162 rfl rfl
  have eq : s.pc+signExtend21 2071148=pc 661 := (congrArg (fun v : Word=>v+signExtend21 2071148) here).trans (by decide +kernel)
  change s.setPC _=s.setPC _;rw [eq]

theorem w64_leaf6656 (s : MachineState) (here : s.pc=pc 6656) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(if (s.getReg .x19) == (s.getReg .x24) then pc 6662 else pc 6657) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_branchNav s 6656 6662 (.BEQ .x19 .x24 24) ((s.getReg .x19) == (s.getReg .x24)) here (by decide) w64_word6656 rfl rfl
  have yes : s.pc+signExtend13 24=pc 6662 := (congrArg (fun a : Word=>a+signExtend13 24) here).trans (by decide +kernel)
  have no : s.pc+4=pc 6657 := (congrArg (fun a : Word=>a+4) here).trans (pc_add 6656)
  simp only [execInstrBr,yes,no ,show s.getReg .x0=0#64 from rfl] <;> split <;> simp_all

theorem w64_leaf6657 (s : MachineState) (here : s.pc=pc 6657) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 6658) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x6=r then ((s.getReg .x19)-(s.getReg .x24)) else s.getReg r) := by
  apply w64_assignNav s 6657 (.SUB .x6 .x19 .x24) .x6 (((s.getReg .x19)-(s.getReg .x24))) here (by decide) w64_word6657 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf6658 (s : MachineState) (here : s.pc=pc 6658) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 6659) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x6=r then ((s.getReg .x6) >>> (1:Nat)) else s.getReg r) := by
  apply w64_assignNav s 6658 (.SRLI .x6 .x6 1) .x6 (((s.getReg .x6) >>> (1:Nat))) here (by decide) w64_word6658 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf6659 (s : MachineState) (here : s.pc=pc 6659) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 6660) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x7=r then 32768#64 else s.getReg r) := by
  apply w64_assignNav s 6659 (.LUI .x7 8) .x7 (32768#64) here (by decide) w64_word6659 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf6660 (s : MachineState) (here : s.pc=pc 6660) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 6661) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x7=r then ((s.getReg .x7)+(s.getReg .x6)) else s.getReg r) := by
  apply w64_assignNav s 6660 (.ADD .x7 .x7 .x6) .x7 (((s.getReg .x7)+(s.getReg .x6))) here (by decide) w64_word6660 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf6661 (s : MachineState) (here : s.pc=pc 6661) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(((s.getReg .x7)+(signExtend12 2144)) &&& ~~~1#64) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_jumpNav s 6661 (.JALR .x0 .x7 2144) _ here (by decide) w64_word6661 rfl rfl
  simp [execInstrBr,signExtend12,MachineState.setReg]

theorem w64_leaf6662 (s : MachineState) (here : s.pc=pc 6662) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(if (s.getReg .x14) == 0#64 then pc 6671 else pc 6663) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_branchNav s 6662 6671 (.BEQ .x14 .x0 36) ((s.getReg .x14) == 0#64) here (by decide) w64_word6662 rfl rfl
  have yes : s.pc+signExtend13 36=pc 6671 := (congrArg (fun a : Word=>a+signExtend13 36) here).trans (by decide +kernel)
  have no : s.pc+4=pc 6663 := (congrArg (fun a : Word=>a+4) here).trans (pc_add 6662)
  simp only [execInstrBr,yes,no ,show s.getReg .x0=0#64 from rfl] <;> split <;> simp_all

theorem w64_leaf6663 (s : MachineState) (here : s.pc=pc 6663) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 6664) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x6=r then 12288#64 else s.getReg r) := by
  apply w64_assignNav s 6663 (.LUI .x6 3) .x6 (12288#64) here (by decide) w64_word6663 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf6664 (s : MachineState) (here : s.pc=pc 6664) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(if (s.getReg .x6) == (s.getReg .x21) then pc 6670 else pc 6665) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_branchNav s 6664 6670 (.BEQ .x6 .x21 24) ((s.getReg .x6) == (s.getReg .x21)) here (by decide) w64_word6664 rfl rfl
  have yes : s.pc+signExtend13 24=pc 6670 := (congrArg (fun a : Word=>a+signExtend13 24) here).trans (by decide +kernel)
  have no : s.pc+4=pc 6665 := (congrArg (fun a : Word=>a+4) here).trans (pc_add 6664)
  simp only [execInstrBr,yes,no ,show s.getReg .x0=0#64 from rfl] <;> split <;> simp_all

theorem w64_leaf6665 (s : MachineState) (here : s.pc=pc 6665) (valid : accessValid (s.getReg .x6) 1=true) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 6666) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x7=r then ((s.getByte (s.getReg .x6)).zeroExtend 64) else s.getReg r) := by
  have ok : ordinaryStep s (.base (.LBU .x7 .x6 0))=some (execInstrBr s (.LBU .x7 .x6 0)) := by
    have a : memoryArgumentsValid s (.LBU .x7 .x6 0)=true := by simpa [memoryArgumentsValid,memAccess,signExtend12] using valid
    simp only [ordinaryStep,a,ite_true]
  apply w64_assignNav s 6665 (.LBU .x7 .x6 0) .x7 (((s.getByte (s.getReg .x6)).zeroExtend 64)) here (by decide) w64_word6665 ok rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf6666 (s : MachineState) (here : s.pc=pc 6666) (valid : accessValid (s.getReg .x14) 1=true) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 6667) ∧ t.mem=(s.setByte (s.getReg .x14) ((s.getReg .x7).truncate 8)).mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  have ok : ordinaryStep s (.base (.SB .x14 .x7 0))=some (execInstrBr s (.SB .x14 .x7 0)) := by
    have a : memoryArgumentsValid s (.SB .x14 .x7 0)=true := by simpa [memoryArgumentsValid,memAccess,signExtend12] using valid
    simp only [ordinaryStep,a,ite_true]
  let t:=execInstrBr s (.SB .x14 .x7 0);exact ⟨t,one (by decide : 6666<2^40) here w64_word6666 ok,(congrArg (fun v : Word=>v+4) here).trans (pc_add 6666),by simp [t,execInstrBr,signExtend12,MachineState.setPC],by intro r;cases r <;> rfl⟩

theorem w64_leaf6667 (s : MachineState) (here : s.pc=pc 6667) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 6668) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x6=r then ((s.getReg .x6)+1#64) else s.getReg r) := by
  apply w64_assignNav s 6667 (.ADDI .x6 .x6 1) .x6 (((s.getReg .x6)+1#64)) here (by decide) w64_word6667 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf6668 (s : MachineState) (here : s.pc=pc 6668) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 6669) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x14=r then ((s.getReg .x14)+1#64) else s.getReg r) := by
  apply w64_assignNav s 6668 (.ADDI .x14 .x14 1) .x14 (((s.getReg .x14)+1#64)) here (by decide) w64_word6668 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf6669 (s : MachineState) (here : s.pc=pc 6669) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(if (s.getReg .x6) != (s.getReg .x21) then pc 6665 else pc 6670) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_branchNav s 6669 6665 (.BNE .x6 .x21 8176) ((s.getReg .x6) != (s.getReg .x21)) here (by decide) w64_word6669 rfl rfl
  have yes : s.pc+signExtend13 8176=pc 6665 := (congrArg (fun a : Word=>a+signExtend13 8176) here).trans (by decide +kernel)
  have no : s.pc+4=pc 6670 := (congrArg (fun a : Word=>a+4) here).trans (pc_add 6669)
  simp only [execInstrBr,yes,no ,show s.getReg .x0=0#64 from rfl] <;> split <;> simp_all

theorem w64_leaf6670 (s : MachineState) (here : s.pc=pc 6670) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 6671) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x21=r then (s.getReg .x14) else s.getReg r) := by
  apply w64_assignNav s 6670 (.ADDI .x21 .x14 0) .x21 ((s.getReg .x14)) here (by decide) w64_word6670 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf6671 (s : MachineState) (here : s.pc=pc 6671) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 12320) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_jumpNav s 6671 (.JAL .x0 22596) (pc 12320) here (by decide) w64_word6671 rfl rfl
  have eq : s.pc+signExtend21 22596=pc 12320 := (congrArg (fun v : Word=>v+signExtend21 22596) here).trans (by decide +kernel)
  change s.setPC _=s.setPC _;rw [eq]

end CommitGolfCandidate.CapB

set_option Elab.async false

namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

open TwoPermutationPrototype.GroupedOpening (openingImage)

open TwoPermutationPrototype.Opening (getReg_setReg getReg_setMem)

set_option maxRecDepth 12000

set_option maxHeartbeats 1100000

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

theorem w64_nav_visit (s : MachineState) (here : s.pc=pc 661) (valid : accessValid ((s.getReg .x26)+((s.getReg .x6) <<< (3:Nat))) 8=true) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 4 4 ∧ t.pc=(if (s.getMem ((s.getReg .x26)+((s.getReg .x6) <<< (3:Nat)))) == 0#64 then pc 702 else pc 665) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x28=r then (s.getMem ((s.getReg .x26)+((s.getReg .x6) <<< (3:Nat)))) else if .x7=r then ((s.getReg .x26)+((s.getReg .x6) <<< (3:Nat))) else if .x16=r then ((s.getReg .x6) <<< (3:Nat)) else s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf661 s here
  obtain ⟨u1,h1,p1,m1,r1⟩:=w64_leaf662 u0 p0
  obtain ⟨u2,h2,p2,m2,r2⟩:=w64_leaf663 u1 p1 (by simpa [r1,r0,BitVec.add_assoc] using valid)
  obtain ⟨u3,h3,p3,m3,r3⟩:=w64_leaf664 u2 p2
  refine ⟨u3,(((h0.thenDo h1).thenDo h2).thenDo h3),?_,(m3.trans (m2.trans (m1.trans m0))),?_⟩
  · simpa [r3,r2,r1,r0,m3,m2,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p3
  · intro r;cases r <;> simp [r3,r2,r1,r0,m3,m2,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_level (s : MachineState) (here : s.pc=pc 665) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(if !(BitVec.ult (s.getReg .x16) (s.getReg .x27)) then pc 668 else pc 666) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf665 s here
  refine ⟨u0,h0,?_,m0,?_⟩
  · simpa [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p0
  · intro r;cases r <;> simp [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_descend (s : MachineState) (here : s.pc=pc 666) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 2 2 ∧ t.pc=(pc 661) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x6=r then ((s.getReg .x6) <<< (1:Nat)) else s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf666 s here
  obtain ⟨u1,h1,p1,m1,r1⟩:=w64_leaf667 u0 p0
  refine ⟨u1,(h0.thenDo h1),?_,(m1.trans m0),?_⟩
  · simpa [r1,r0,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p1
  · intro r;cases r <;> simp [r1,r0,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_dispatch (s : MachineState) (here : s.pc=pc 668) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 4 4 ∧ t.pc=(((36864#64+((s.getReg .x28) <<< (6:Nat)))+128#64) &&& ~~~1#64) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x11=r then (36864#64+((s.getReg .x28) <<< (6:Nat))) else if .x28=r then ((s.getReg .x28) <<< (6:Nat)) else s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf668 s here
  obtain ⟨u1,h1,p1,m1,r1⟩:=w64_leaf669 u0 p0
  obtain ⟨u2,h2,p2,m2,r2⟩:=w64_leaf670 u1 p1
  obtain ⟨u3,h3,p3,m3,r3⟩:=w64_leaf671 u2 p2
  refine ⟨u3,(((h0.thenDo h1).thenDo h2).thenDo h3),?_,(m3.trans (m2.trans (m1.trans m0))),?_⟩
  · simpa [r3,r2,r1,r0,m3,m2,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p3
  · intro r;cases r <;> simp [r3,r2,r1,r0,m3,m2,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_parity (s : MachineState) (here : s.pc=pc 703) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 2 2 ∧ t.pc=(if ((s.getReg .x6) &&& 1#64) == 0#64 then pc 660 else pc 705) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x7=r then ((s.getReg .x6) &&& 1#64) else s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf703 s here
  obtain ⟨u1,h1,p1,m1,r1⟩:=w64_leaf704 u0 p0
  refine ⟨u1,(h0.thenDo h1),?_,(m1.trans m0),?_⟩
  · simpa [r1,r0,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p1
  · intro r;cases r <;> simp [r1,r0,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_right (s : MachineState) (here : s.pc=pc 660) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 661) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x6=r then ((s.getReg .x6)+1#64) else s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf660 s here
  refine ⟨u0,h0,?_,m0,?_⟩
  · simpa [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p0
  · intro r;cases r <;> simp [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_climb (s : MachineState) (here : s.pc=pc 705) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 2 2 ∧ t.pc=(if ((s.getReg .x6) >>> (1:Nat)) != (s.getReg .x23) then pc 703 else pc 707) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x6=r then ((s.getReg .x6) >>> (1:Nat)) else s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf705 s here
  obtain ⟨u1,h1,p1,m1,r1⟩:=w64_leaf706 u0 p0
  refine ⟨u1,(h0.thenDo h1),?_,(m1.trans m0),?_⟩
  · simpa [r1,r0,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p1
  · intro r;cases r <;> simp [r1,r0,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_finishJump (s : MachineState) (here : s.pc=pc 707) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 6656) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf707 s here
  refine ⟨u0,h0,?_,m0,?_⟩
  · simpa [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p0
  · intro r;cases r <;> simp [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_init (s : MachineState) (here : s.pc=pc 7155) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 5 5 ∧ t.pc=(if ((s.getReg .x21) &&& 7#64) == 0#64 then pc 7162 else pc 7160) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x14=r then ((s.getReg .x21) &&& 7#64) else if .x24=r then 28672#64 else if .x19=r then 28672#64 else if .x6=r then 1#64 else s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf7155 s here
  obtain ⟨u1,h1,p1,m1,r1⟩:=w64_leaf7156 u0 p0
  obtain ⟨u2,h2,p2,m2,r2⟩:=w64_leaf7157 u1 p1
  obtain ⟨u3,h3,p3,m3,r3⟩:=w64_leaf7158 u2 p2
  obtain ⟨u4,h4,p4,m4,r4⟩:=w64_leaf7159 u3 p3
  refine ⟨u4,((((h0.thenDo h1).thenDo h2).thenDo h3).thenDo h4),?_,(m4.trans (m3.trans (m2.trans (m1.trans m0)))),?_⟩
  · simpa [r4,r3,r2,r1,r0,m4,m3,m2,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p4
  · intro r;cases r <;> simp [r4,r3,r2,r1,r0,m4,m3,m2,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_useScratch (s : MachineState) (here : s.pc=pc 7160) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 2 2 ∧ t.pc=(pc 7162) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x21=r then 12288#64 else if .x14=r then (s.getReg .x21) else s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf7160 s here
  obtain ⟨u1,h1,p1,m1,r1⟩:=w64_leaf7161 u0 p0
  refine ⟨u1,(h0.thenDo h1),?_,(m1.trans m0),?_⟩
  · simpa [r1,r0,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p1
  · intro r;cases r <;> simp [r1,r0,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_enter (s : MachineState) (here : s.pc=pc 7162) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 661) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf7162 s here
  refine ⟨u0,h0,?_,m0,?_⟩
  · simpa [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p0
  · intro r;cases r <;> simp [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_flushTest (s : MachineState) (here : s.pc=pc 6656) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(if (s.getReg .x19) == (s.getReg .x24) then pc 6662 else pc 6657) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf6656 s here
  refine ⟨u0,h0,?_,m0,?_⟩
  · simpa [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p0
  · intro r;cases r <;> simp [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_flushJump (s : MachineState) (here : s.pc=pc 6657) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 5 5 ∧ t.pc=(((32768#64+(((s.getReg .x19)-(s.getReg .x24)) >>> (1:Nat)))+(signExtend12 2144)) &&& ~~~1#64) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x7=r then (32768#64+(((s.getReg .x19)-(s.getReg .x24)) >>> (1:Nat))) else if .x6=r then (((s.getReg .x19)-(s.getReg .x24)) >>> (1:Nat)) else s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf6657 s here
  obtain ⟨u1,h1,p1,m1,r1⟩:=w64_leaf6658 u0 p0
  obtain ⟨u2,h2,p2,m2,r2⟩:=w64_leaf6659 u1 p1
  obtain ⟨u3,h3,p3,m3,r3⟩:=w64_leaf6660 u2 p2
  obtain ⟨u4,h4,p4,m4,r4⟩:=w64_leaf6661 u3 p3
  refine ⟨u4,((((h0.thenDo h1).thenDo h2).thenDo h3).thenDo h4),?_,(m4.trans (m3.trans (m2.trans (m1.trans m0)))),?_⟩
  · simpa [r4,r3,r2,r1,r0,m4,m3,m2,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p4
  · intro r;cases r <;> simp [r4,r3,r2,r1,r0,m4,m3,m2,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_copyTest (s : MachineState) (here : s.pc=pc 6662) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(if (s.getReg .x14) == 0#64 then pc 6671 else pc 6663) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf6662 s here
  refine ⟨u0,h0,?_,m0,?_⟩
  · simpa [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p0
  · intro r;cases r <;> simp [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_copyStart (s : MachineState) (here : s.pc=pc 6663) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 2 2 ∧ t.pc=(if 12288#64 == (s.getReg .x21) then pc 6670 else pc 6665) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x6=r then 12288#64 else s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf6663 s here
  obtain ⟨u1,h1,p1,m1,r1⟩:=w64_leaf6664 u0 p0
  refine ⟨u1,(h0.thenDo h1),?_,(m1.trans m0),?_⟩
  · simpa [r1,r0,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p1
  · intro r;cases r <;> simp [r1,r0,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_copyRead (s : MachineState) (here : s.pc=pc 6665) (valid : accessValid (s.getReg .x6) 1=true) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 6666) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x7=r then ((s.getByte (s.getReg .x6)).zeroExtend 64) else s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf6665 s here valid
  refine ⟨u0,h0,?_,m0,?_⟩
  · simpa [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p0
  · intro r;cases r <;> simp [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_copyWrite (s : MachineState) (here : s.pc=pc 6666) (valid : accessValid (s.getReg .x14) 1=true) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 6667) ∧ t.mem=(s.setByte (s.getReg .x14) ((s.getReg .x7).truncate 8)).mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf6666 s here valid
  refine ⟨u0,h0,?_,m0,?_⟩
  · simpa [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p0
  · intro r;cases r <;> simp [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_copyNext (s : MachineState) (here : s.pc=pc 6667) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 3 3 ∧ t.pc=(if ((s.getReg .x6)+1#64) != (s.getReg .x21) then pc 6665 else pc 6670) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x14=r then ((s.getReg .x14)+1#64) else if .x6=r then ((s.getReg .x6)+1#64) else s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf6667 s here
  obtain ⟨u1,h1,p1,m1,r1⟩:=w64_leaf6668 u0 p0
  obtain ⟨u2,h2,p2,m2,r2⟩:=w64_leaf6669 u1 p1
  refine ⟨u2,((h0.thenDo h1).thenDo h2),?_,(m2.trans (m1.trans m0)),?_⟩
  · simpa [r2,r1,r0,m2,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p2
  · intro r;cases r <;> simp [r2,r1,r0,m2,m1,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_copyDone (s : MachineState) (here : s.pc=pc 6670) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 6671) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x21=r then (s.getReg .x14) else s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf6670 s here
  refine ⟨u0,h0,?_,m0,?_⟩
  · simpa [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p0
  · intro r;cases r <;> simp [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

theorem w64_nav_haltJump (s : MachineState) (here : s.pc=pc 6671) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 12320) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  obtain ⟨u0,h0,p0,m0,r0⟩:=w64_leaf6671 s here
  refine ⟨u0,h0,?_,m0,?_⟩
  · simpa [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12] using p0
  · intro r;cases r <;> simp [r0,m0,MachineState.getMem,BitVec.add_assoc,signExtend12]

end CommitGolfCandidate.CapB

set_option Elab.async false

namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Layout2Helpers

open TwoPermutationPrototype.GroupedOpening (openingImage)

set_option maxRecDepth 12000

set_option maxHeartbeats 1400000

theorem w64_copyLoop (s : MachineState) (a b N i : Nat) (bound : i≤N) (space : a+N≤b ∧ b+N≤MEMORY_BYTES)
    (here : s.pc=(if i=N then pc 6670 else pc 6665))
    (src : s.getReg .x6=addr (a+i)) (dst : s.getReg .x14=addr (b+i)) (stop : s.getReg .x21=addr (a+N))
    (orig : MachineState) (buff : Layout2.Writes orig s b i (fun j=>gbyte orig (a+j))) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t (5*(N-i)) (5*(N-i)) ∧ t.pc=pc 6670 ∧
      t.getReg .x14=addr (b+N) ∧ t.getReg .x20=s.getReg .x20 ∧ Layout2.Writes orig t b N (fun j=>gbyte orig (a+j)) := by
  by_cases end_ : i=N
  · subst i;exact ⟨s,by simpa using Run.zero CommitGolfCandidate.W64.WriterImage.im s,by simpa using here,dst,rfl,buff⟩
  have lim : MEMORY_BYTES<2^64 := by decide
  obtain ⟨u,ru,pu,mu,rU⟩:=w64_nav_copyRead s (by simpa [end_] using here) (by rw [src];exact access_ok _ _ (by omega) (by omega))
  obtain ⟨v,rv,pv,mv,rV⟩:=w64_nav_copyWrite u pu (by rw [rU];change accessValid (s.getReg .x14) 1=true;rw [dst];exact access_ok _ _ (by omega) (by omega))
  obtain ⟨w,rw_,pw,mw,rW⟩:=w64_nav_copyNext v pv
  have read : s.getByte (s.getReg .x6)=gbyte orig (a+i) := by rw [src];exact buff.outside _ (by omega) (Or.inl (by omega))
  have store : w.mem=(s.setByte (addr (b+i)) (gbyte orig (a+i))).mem := by
    rw [mw,mv];simp only [rU,ite_true,ite_false,reduceCtorEq,dst,read,BitVec.setWidth_setWidth_of_le]
    have shrink (v : Byte) : (v.zeroExtend 64).truncate 8=v := by change (v.setWidth 64).setWidth 8=v;rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
    rw [shrink]
    change (u.setByte _ _).mem=(s.setByte _ _).mem
    simp only [MachineState.setByte,MachineState.setMem,MachineState.getMem,mu]
  have nextW := (buff.store (gbyte orig (a+i)) rfl (by omega)).move (s':=orig) rfl store
  have advance (x : Nat) : addr (x+i)+1#64=addr (x+(i+1)) := by change addr (x+i)+addr 1=_;rw [add_addr];congr 1
  have x6 : w.getReg .x6=addr (a+(i+1)) := by simp [rW,rV,rU,src,advance]
  have x14 : w.getReg .x14=addr (b+(i+1)) := by simp [rW,rV,rU,dst,advance]
  have endW : w.getReg .x21=addr (a+N) := by simp [rW,rV,rU,stop]
  have atW : w.pc=if i+1=N then pc 6670 else pc 6665 := by
    rw [pw];simp only [rV,rU,reduceCtorEq,ite_false,src,advance,stop]
    by_cases done_ : i+1=N
    · simp [done_]
    · have diff : addr (a+(i+1))≠addr (a+N) := by rw [ne_eq,addr_inj (by omega) (by omega)];omega
      simp [done_,diff]
  obtain ⟨t,rt,pt,dt,keep,out⟩:=w64_copyLoop w a b N (i+1) (by omega) space atW x6 x14 endW orig nextW
  have len : 1+1+3+5*(N-(i+1))=5*(N-i) := by omega
  exact ⟨t,by simpa only [len] using ((ru.thenDo rv).thenDo rw_).thenDo rt,pt,dt,
    keep.trans (by simp [rW,rV,rU]),out⟩
termination_by N-i

theorem w64_scratchCopy (s : MachineState) (b N : Nat) (space : 12288+N≤b ∧ b+N≤MEMORY_BYTES)
    (here : s.pc=pc 6663) (dst : s.getReg .x14=addr b) (stop : s.getReg .x21=addr (12288+N)) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t (3+5*N) (3+5*N) ∧ t.pc=pc 6671 ∧ t.getReg .x21=addr (b+N) ∧
    t.getReg .x20=s.getReg .x20 ∧ Layout2.Writes s t b N (fun j=>gbyte s (12288+j)) ∧ t.getReg .x14=addr (b+N) := by
  have lim : MEMORY_BYTES<2^64 := by decide
  obtain ⟨u,ru,pu,mu,rU⟩:=w64_nav_copyStart s here
  have atU : u.pc=if 0=N then pc 6670 else pc 6665 := by
    rw [pu,stop];by_cases z : 0=N
    · subst N;rfl
    · have ne : 12288#64≠addr (12288+N) := by change addr 12288≠_;rw [ne_eq,addr_inj (by decide) (by omega)];omega
      simp [z,ne]
  obtain ⟨v,rv,pv,dv,ov,bv⟩:=w64_copyLoop u 12288 b N 0 (by omega) space atU (by simp [rU,addr]) (by simp [rU,dst]) (by simp [rU,stop]) s
    ((Layout2.writes_zero s _ _).move rfl mu)
  obtain ⟨t,rt,pt,regM,regT⟩:=w64_nav_copyDone v pv
  have len : 2+5*(N-0)+1=3+5*N := by omega
  exact ⟨t,by simpa only [len] using (ru.thenDo rv).thenDo rt,pt,by simp [regT,dv],by simp [regT,ov,rU],bv.move rfl regM,by simp [regT,dv]⟩

end CommitGolfCandidate.CapB

set_option Elab.async false

namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Layout2Helpers

open TwoPermutationPrototype.GroupedOpening (openingImage)

open TwoPermutationPrototype.GroupedOpening.CapB (flushBytes flushPrice)

set_option maxRecDepth 12000

set_option maxHeartbeats 1800000

theorem w64_flushCode : ∀ p : Fin 32,Slice CommitGolfCandidate.W64.WriterImage.im (slotWord p.val) (flushOps p.val) := by
  intro v
  unfold Slice
  rewrite [CommitGolfCandidate.W64.WriterImage.slice _ _ (by fin_cases v <;> decide) (by fin_cases v <;> decide)]
  exact flushCode v

attribute [local simp] Layout2.mem_pc Layout2.mem_reg Layout2.pc_pc MachineState.getReg_setPC TwoPermutationPrototype.Opening.getReg_setReg

theorem w64_core2 (s : MachineState) (w B : Nat) (v : Word) (here : s.pc=pc w) (small : w<7000)
    (dest : s.getReg .x21=addr B) (carry : s.getReg .x22=v) (alg : B%8=0) (room : B+8≤MEMORY_BYTES)
    (code : CodeAt CommitGolfCandidate.W64.WriterImage.im w (flushCore 2)) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 2 2 ∧ t.pc=pc (w+2) ∧ t.getReg .x21=addr (B+2) ∧
      t.getReg .x20=s.getReg .x20 ∧ t.getReg .x14=s.getReg .x14 ∧
      t.mem=(s.setMem (addr B) (patch 2 (gword s B) v)).mem := by
  have fit : B+8<2^64 := by unfold MEMORY_BYTES at room;omega
  have al : alignToDword (addr B)=addr B := by rw [align_eq _ (by omega),alg,Nat.sub_zero]
  have off : byteOffset (addr B)=0 := (offset_nat _ (by omega)).trans alg
  have al4 : alignToDword (addr (B+4))=addr B := by rw [align_eq _ (by omega)];congr 1;omega
  have off4 : byteOffset (addr (B+4))=4 := by rw [offset_nat _ (by omega)];omega
  let s1:=execInstrBr s (.SH .x21 .x22 0)
  have ins0 : (CommitGolfCandidate.W64.WriterImage.im.code[(w+0)]?).bind decodeInstruction=some (.base (.SH .x21 .x22 0)) := code ⟨0,by decide⟩
  have ok0 : ordinaryStep s (.base (.SH .x21 .x22 0))=some s1 := by
    have valid:=access_ok B 2 (by omega) (by omega)
    simp [ordinaryStep,memoryArgumentsValid,memAccess,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,add_addr,valid]
  have r0 : Run CommitGolfCandidate.W64.WriterImage.im s s1 1 1 := one (by omega) here ins0 ok0
  have p0 : s1.pc=pc (w+1) := (congrArg (fun a : Word=>a+4) here).trans (pc_add _)
  let s2:=execInstrBr s1 (.ADDI .x21 .x21 2)
  have ins1 : (CommitGolfCandidate.W64.WriterImage.im.code[(w+1)]?).bind decodeInstruction=some (.base (.ADDI .x21 .x21 2)) := code ⟨1,by decide⟩
  have ok1 : ordinaryStep s1 (.base (.ADDI .x21 .x21 2))=some s2 := rfl
  have r1 : Run CommitGolfCandidate.W64.WriterImage.im s1 s2 1 1 := one (by omega) p0 ins1 ok1
  have p1 : s2.pc=pc (w+2) := (congrArg (fun a : Word=>a+4) p0).trans (pc_add _)
  refine ⟨_,(r0.thenDo r1),p1,?_,?_,?_,?_⟩
  · simp [s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,al,off,al4,off4,Layout2.mem_pc,Layout2.mem_reg,gword,patch,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,show (2#64)=addr 2 from rfl,add_addr]
  · simp [s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,al,off,al4,off4,Layout2.mem_pc,Layout2.mem_reg,gword,patch,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,show (2#64)=addr 2 from rfl,add_addr]
  · simp [s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,al,off,al4,off4,Layout2.mem_pc,Layout2.mem_reg,gword,patch,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,show (2#64)=addr 2 from rfl,add_addr]
  · funext q;change s2.getMem q=(s.setMem (addr B) _).getMem q
    by_cases eq : q=addr B <;> simp [s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,al,off,al4,off4,Layout2.mem_pc,Layout2.mem_reg,gword,patch,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,show (2#64)=addr 2 from rfl,add_addr,eq,MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.getMem_setMem_eq,MachineState.getMem_setMem_ne]

theorem w64_core4 (s : MachineState) (w B : Nat) (v : Word) (here : s.pc=pc w) (small : w<7000)
    (dest : s.getReg .x21=addr B) (carry : s.getReg .x22=v) (alg : B%8=0) (room : B+8≤MEMORY_BYTES)
    (code : CodeAt CommitGolfCandidate.W64.WriterImage.im w (flushCore 4)) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 2 2 ∧ t.pc=pc (w+2) ∧ t.getReg .x21=addr (B+4) ∧
      t.getReg .x20=s.getReg .x20 ∧ t.getReg .x14=s.getReg .x14 ∧
      t.mem=(s.setMem (addr B) (patch 4 (gword s B) v)).mem := by
  have fit : B+8<2^64 := by unfold MEMORY_BYTES at room;omega
  have al : alignToDword (addr B)=addr B := by rw [align_eq _ (by omega),alg,Nat.sub_zero]
  have off : byteOffset (addr B)=0 := (offset_nat _ (by omega)).trans alg
  have al4 : alignToDword (addr (B+4))=addr B := by rw [align_eq _ (by omega)];congr 1;omega
  have off4 : byteOffset (addr (B+4))=4 := by rw [offset_nat _ (by omega)];omega
  let s1:=execInstrBr s (.SW .x21 .x22 0)
  have ins0 : (CommitGolfCandidate.W64.WriterImage.im.code[(w+0)]?).bind decodeInstruction=some (.base (.SW .x21 .x22 0)) := code ⟨0,by decide⟩
  have ok0 : ordinaryStep s (.base (.SW .x21 .x22 0))=some s1 := by
    have valid:=access_ok B 4 (by omega) (by omega)
    simp [ordinaryStep,memoryArgumentsValid,memAccess,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,add_addr,valid]
  have r0 : Run CommitGolfCandidate.W64.WriterImage.im s s1 1 1 := one (by omega) here ins0 ok0
  have p0 : s1.pc=pc (w+1) := (congrArg (fun a : Word=>a+4) here).trans (pc_add _)
  let s2:=execInstrBr s1 (.ADDI .x21 .x21 4)
  have ins1 : (CommitGolfCandidate.W64.WriterImage.im.code[(w+1)]?).bind decodeInstruction=some (.base (.ADDI .x21 .x21 4)) := code ⟨1,by decide⟩
  have ok1 : ordinaryStep s1 (.base (.ADDI .x21 .x21 4))=some s2 := rfl
  have r1 : Run CommitGolfCandidate.W64.WriterImage.im s1 s2 1 1 := one (by omega) p0 ins1 ok1
  have p1 : s2.pc=pc (w+2) := (congrArg (fun a : Word=>a+4) p0).trans (pc_add _)
  refine ⟨_,(r0.thenDo r1),p1,?_,?_,?_,?_⟩
  · simp [s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,al,off,al4,off4,Layout2.mem_pc,Layout2.mem_reg,gword,patch,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,show (4#64)=addr 4 from rfl,add_addr]
  · simp [s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,al,off,al4,off4,Layout2.mem_pc,Layout2.mem_reg,gword,patch,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,show (4#64)=addr 4 from rfl,add_addr]
  · simp [s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,al,off,al4,off4,Layout2.mem_pc,Layout2.mem_reg,gword,patch,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,show (4#64)=addr 4 from rfl,add_addr]
  · funext q;change s2.getMem q=(s.setMem (addr B) _).getMem q
    by_cases eq : q=addr B <;> simp [s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,al,off,al4,off4,Layout2.mem_pc,Layout2.mem_reg,gword,patch,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,show (4#64)=addr 4 from rfl,add_addr,eq,MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.getMem_setMem_eq,MachineState.getMem_setMem_ne]

theorem w64_core6 (s : MachineState) (w B : Nat) (v : Word) (here : s.pc=pc w) (small : w<7000)
    (dest : s.getReg .x21=addr B) (carry : s.getReg .x22=v) (alg : B%8=0) (room : B+8≤MEMORY_BYTES)
    (code : CodeAt CommitGolfCandidate.W64.WriterImage.im w (flushCore 6)) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 4 4 ∧ t.pc=pc (w+4) ∧ t.getReg .x21=addr (B+6) ∧
      t.getReg .x20=s.getReg .x20 ∧ t.getReg .x14=s.getReg .x14 ∧
      t.mem=(s.setMem (addr B) (patch 6 (gword s B) v)).mem := by
  have fit : B+8<2^64 := by unfold MEMORY_BYTES at room;omega
  have al : alignToDword (addr B)=addr B := by rw [align_eq _ (by omega),alg,Nat.sub_zero]
  have off : byteOffset (addr B)=0 := (offset_nat _ (by omega)).trans alg
  have al4 : alignToDword (addr (B+4))=addr B := by rw [align_eq _ (by omega)];congr 1;omega
  have off4 : byteOffset (addr (B+4))=4 := by rw [offset_nat _ (by omega)];omega
  let s1:=execInstrBr s (.SW .x21 .x22 0)
  have ins0 : (CommitGolfCandidate.W64.WriterImage.im.code[(w+0)]?).bind decodeInstruction=some (.base (.SW .x21 .x22 0)) := code ⟨0,by decide⟩
  have ok0 : ordinaryStep s (.base (.SW .x21 .x22 0))=some s1 := by
    have valid:=access_ok B 4 (by omega) (by omega)
    simp [ordinaryStep,memoryArgumentsValid,memAccess,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,add_addr,valid]
  have r0 : Run CommitGolfCandidate.W64.WriterImage.im s s1 1 1 := one (by omega) here ins0 ok0
  have p0 : s1.pc=pc (w+1) := (congrArg (fun a : Word=>a+4) here).trans (pc_add _)
  let s2:=execInstrBr s1 (.SRLI .x22 .x22 32)
  have ins1 : (CommitGolfCandidate.W64.WriterImage.im.code[(w+1)]?).bind decodeInstruction=some (.base (.SRLI .x22 .x22 32)) := code ⟨1,by decide⟩
  have ok1 : ordinaryStep s1 (.base (.SRLI .x22 .x22 32))=some s2 := rfl
  have r1 : Run CommitGolfCandidate.W64.WriterImage.im s1 s2 1 1 := one (by omega) p0 ins1 ok1
  have p1 : s2.pc=pc (w+2) := (congrArg (fun a : Word=>a+4) p0).trans (pc_add _)
  let s3:=execInstrBr s2 (.SH .x21 .x22 4)
  have ins2 : (CommitGolfCandidate.W64.WriterImage.im.code[(w+2)]?).bind decodeInstruction=some (.base (.SH .x21 .x22 4)) := code ⟨2,by decide⟩
  have ok2 : ordinaryStep s2 (.base (.SH .x21 .x22 4))=some s3 := by
    have valid:=access_ok (B+4) 2 (by omega) (by omega)
    simp [ordinaryStep,memoryArgumentsValid,memAccess,s3,s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,add_addr,valid]
  have r2 : Run CommitGolfCandidate.W64.WriterImage.im s2 s3 1 1 := one (by omega) p1 ins2 ok2
  have p2 : s3.pc=pc (w+3) := (congrArg (fun a : Word=>a+4) p1).trans (pc_add _)
  let s4:=execInstrBr s3 (.ADDI .x21 .x21 6)
  have ins3 : (CommitGolfCandidate.W64.WriterImage.im.code[(w+3)]?).bind decodeInstruction=some (.base (.ADDI .x21 .x21 6)) := code ⟨3,by decide⟩
  have ok3 : ordinaryStep s3 (.base (.ADDI .x21 .x21 6))=some s4 := rfl
  have r3 : Run CommitGolfCandidate.W64.WriterImage.im s3 s4 1 1 := one (by omega) p2 ins3 ok3
  have p3 : s4.pc=pc (w+4) := (congrArg (fun a : Word=>a+4) p2).trans (pc_add _)
  refine ⟨_,(((r0.thenDo r1).thenDo r2).thenDo r3),p3,?_,?_,?_,?_⟩
  · simp [s4,s3,s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,al,off,al4,off4,Layout2.mem_pc,Layout2.mem_reg,gword,patch,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,show (6#64)=addr 6 from rfl,add_addr]
  · simp [s4,s3,s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,al,off,al4,off4,Layout2.mem_pc,Layout2.mem_reg,gword,patch,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,show (6#64)=addr 6 from rfl,add_addr]
  · simp [s4,s3,s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,al,off,al4,off4,Layout2.mem_pc,Layout2.mem_reg,gword,patch,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,show (6#64)=addr 6 from rfl,add_addr]
  · funext q;change s4.getMem q=(s.setMem (addr B) _).getMem q
    by_cases eq : q=addr B <;> simp [s4,s3,s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,al,off,al4,off4,Layout2.mem_pc,Layout2.mem_reg,gword,patch,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,show (6#64)=addr 6 from rfl,add_addr,eq,MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.getMem_setMem_eq,MachineState.getMem_setMem_ne]

theorem w64_core8 (s : MachineState) (w B : Nat) (v : Word) (here : s.pc=pc w) (small : w<7000)
    (dest : s.getReg .x21=addr B) (carry : s.getReg .x22=v) (alg : B%8=0) (room : B+8≤MEMORY_BYTES)
    (code : CodeAt CommitGolfCandidate.W64.WriterImage.im w (flushCore 8)) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t 2 2 ∧ t.pc=pc (w+2) ∧ t.getReg .x21=addr (B+8) ∧
      t.getReg .x20=s.getReg .x20 ∧ t.getReg .x14=s.getReg .x14 ∧
      t.mem=(s.setMem (addr B) (patch 8 (gword s B) v)).mem := by
  have fit : B+8<2^64 := by unfold MEMORY_BYTES at room;omega
  have al : alignToDword (addr B)=addr B := by rw [align_eq _ (by omega),alg,Nat.sub_zero]
  have off : byteOffset (addr B)=0 := (offset_nat _ (by omega)).trans alg
  have al4 : alignToDword (addr (B+4))=addr B := by rw [align_eq _ (by omega)];congr 1;omega
  have off4 : byteOffset (addr (B+4))=4 := by rw [offset_nat _ (by omega)];omega
  let s1:=execInstrBr s (.SD .x21 .x22 0)
  have ins0 : (CommitGolfCandidate.W64.WriterImage.im.code[(w+0)]?).bind decodeInstruction=some (.base (.SD .x21 .x22 0)) := code ⟨0,by decide⟩
  have ok0 : ordinaryStep s (.base (.SD .x21 .x22 0))=some s1 := by
    have valid:=access_ok B 8 (by omega) (by omega)
    simp [ordinaryStep,memoryArgumentsValid,memAccess,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,add_addr,valid]
  have r0 : Run CommitGolfCandidate.W64.WriterImage.im s s1 1 1 := one (by omega) here ins0 ok0
  have p0 : s1.pc=pc (w+1) := (congrArg (fun a : Word=>a+4) here).trans (pc_add _)
  let s2:=execInstrBr s1 (.ADDI .x21 .x21 8)
  have ins1 : (CommitGolfCandidate.W64.WriterImage.im.code[(w+1)]?).bind decodeInstruction=some (.base (.ADDI .x21 .x21 8)) := code ⟨1,by decide⟩
  have ok1 : ordinaryStep s1 (.base (.ADDI .x21 .x21 8))=some s2 := rfl
  have r1 : Run CommitGolfCandidate.W64.WriterImage.im s1 s2 1 1 := one (by omega) p0 ins1 ok1
  have p1 : s2.pc=pc (w+2) := (congrArg (fun a : Word=>a+4) p0).trans (pc_add _)
  refine ⟨_,(r0.thenDo r1),p1,?_,?_,?_,?_⟩
  · simp [s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,al,off,al4,off4,Layout2.mem_pc,Layout2.mem_reg,gword,patch,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,show (8#64)=addr 8 from rfl,add_addr]
  · simp [s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,al,off,al4,off4,Layout2.mem_pc,Layout2.mem_reg,gword,patch,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,show (8#64)=addr 8 from rfl,add_addr]
  · simp [s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,al,off,al4,off4,Layout2.mem_pc,Layout2.mem_reg,gword,patch,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,show (8#64)=addr 8 from rfl,add_addr]
  · funext q;change s2.getMem q=(s.setMem (addr B) _).getMem q
    by_cases eq : q=addr B <;> simp [s2,s1,execInstrBr,MachineState.setHalfword,MachineState.setWord32,TwoPermutationPrototype.Opening.getReg_setMem,dest,carry,al,off,al4,off4,Layout2.mem_pc,Layout2.mem_reg,gword,patch,signExtend12,BitVec.add_zero,show (4#64)=addr 4 from rfl,show (8#64)=addr 8 from rfl,add_addr,eq,MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.getMem_setMem_eq,MachineState.getMem_setMem_ne]

end CommitGolfCandidate.CapB

set_option Elab.async false

namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

open TwoPermutationPrototype.GroupedOpening (openingImage)

open TwoPermutationPrototype.GroupedOpening.CapB (flushBytes flushPrice)

set_option maxRecDepth 14000

set_option maxHeartbeats 1600000

private theorem w64_flush_lengths : ∀ p : Fin 32,p.val≠0 → 5+(flushCore (flushBytes p.val)).length+1=flushPrice p.val := by decide +kernel

theorem w64_slot (p : Fin 32) (nonzero : p.val≠0) (s : MachineState) (B : Nat) (v : Word)
    (here : s.pc=pc (slotWord p.val)) (dst : s.getReg .x21=addr B) (carry : s.getReg .x22=v)
    (alg : B%8=0) (room : B+8≤MEMORY_BYTES) :
    let n:=flushBytes p.val
    let cost:=(flushCore n).length+1
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t cost cost ∧ t.pc=pc 6662 ∧
      t.getReg .x21=addr (B+n) ∧ t.getReg .x20=s.getReg .x20 ∧ t.getReg .x14=s.getReg .x14 ∧
      Layout2.Writes s t B n (extractByte v) := by
  obtain ⟨code,last⟩:=code_snoc (slice_code (w64_flushCode p))
  let n:=flushBytes p.val
  let w:=slotWord p.val
  have low : w<7000 := by dsimp [w,slotWord];have:=p.isLt;omega
  have choice:= (flushTargets p).2.2.2 nonzero
  have body : ∃ u,Run CommitGolfCandidate.W64.WriterImage.im s u (flushCore n).length (flushCore n).length ∧
      u.pc=pc (w+(flushCore n).length) ∧ u.getReg .x21=addr (B+n) ∧ u.getReg .x20=s.getReg .x20 ∧
      u.getReg .x14=s.getReg .x14 ∧ u.mem=(s.setMem (addr B) (patch n (gword s B) v)).mem := by
    change CodeAt CommitGolfCandidate.W64.WriterImage.im w (flushCore n) at code
    change n=2 ∨ n=4 ∨ n=6 ∨ n=8 at choice
    rcases choice with eq|eq|eq|eq <;> rw [eq] at code ⊢
    · exact w64_core2 s w B v here low dst carry alg room code
    · exact w64_core4 s w B v here low dst carry alg room code
    · exact w64_core6 s w B v here low dst carry alg room code
    · exact w64_core8 s w B v here low dst carry alg room code
  obtain ⟨u,ru,pu,du,ou,cu,mu⟩:=body
  let loc:=w+(flushCore n).length
  let t:=execInstrBr u (.JAL .x0 (jalOffset loc 6662))
  have bound : loc<2^40 := by dsimp [loc];rcases choice with a|a|a|a <;> change flushBytes p.val=_ at a <;> simp [n,a,flushCore] <;> omega
  have endRun : Run CommitGolfCandidate.W64.WriterImage.im u t 1 1 := one bound pu last rfl
  have pt : t.pc=pc 6662 := by change u.pc+signExtend21 (jalOffset loc 6662)=_;rw [pu];exact (flushTargets p).2.2.1
  exact ⟨t,ru.thenDo endRun,pt,du,ou,cu,flushWrites choice alg room (by exact mu)⟩

theorem w64_flush (f B : Nat) (s : MachineState) (v : Word) (here : s.pc=pc 707)
    (phase : s.getReg .x19=pc (startHandler f)) (first : s.getReg .x24=pc 6144)
    (dest : s.getReg .x21=addr B) (carry : s.getReg .x22=v) (align : B%8=0) (room : B+8≤MEMORY_BYTES) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t (2+flushPrice f) (2+flushPrice f) ∧ t.pc=pc 6662 ∧
      t.getReg .x21=addr (B+flushBytes (f%32)) ∧ t.getReg .x20=s.getReg .x20 ∧ t.getReg .x14=s.getReg .x14 ∧
      WritesList s t B ((wordBytes v).take (flushBytes (f%32))) := by
  let p : Fin 32:=⟨f%32,by omega⟩
  have ph : startHandler f=startHandler p.val := by simp [p,startHandler]
  have eqPrice : flushPrice f=flushPrice p.val := by simp [flushPrice,p]
  obtain ⟨a,ra,pa,ma,rA⟩:=w64_nav_finishJump s here
  obtain ⟨b,rb,pb,mb,rB⟩:=w64_nav_flushTest a pa
  rw [rA,rA,phase,ph,first] at pb
  by_cases z : p.val=0
  · have same:=(flushTargets p).2.1.2 z
    have bytes : flushBytes (f%32)=0 := by change flushBytes p.val=0;rw [z];rfl
    have cost : flushPrice f=0 := by rw [eqPrice,z];rfl
    refine ⟨b,by simpa [cost] using ra.thenDo rb,by simpa [same] using pb,by simp [bytes,rB,rA,dest],by simp [rB,rA],by simp [rB,rA],?_⟩
    rw [bytes,List.take_zero];exact (Layout2.writes_zero s _ _).move rfl (mb.trans ma)
  · have diff:=mt (flushTargets p).2.1.1 z
    obtain ⟨c,rc,pcC,mc,rC⟩:=w64_nav_flushJump b (by simpa [diff] using pb)
    have pos : c.pc=pc (slotWord p.val) := by rw [pcC,rB,rB,rA,rA,phase,ph,first];exact (flushTargets p).1
    obtain ⟨t,rt,pt,dt,ot,ct,write⟩:=w64_slot p z c B v pos (by simp [rC,rB,rA,dest]) (by simp [rC,rB,rA,carry]) align room
    have cost:=w64_flush_lengths p z
    have len : 1+1+5+((flushCore (flushBytes p.val)).length+1)=2+flushPrice f := by omega
    exact ⟨t,by simpa only [len] using ((ra.thenDo rb).thenDo rc).thenDo rt,pt,dt,by simpa [rC,rB,rA] using ot,by simpa [rC,rB,rA] using ct,
      carryWrites (flush_range p).1 (write.move (mc.trans (mb.trans ma)).symm rfl)⟩

end CommitGolfCandidate.CapB

set_option Elab.async false

namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

open TwoPermutationPrototype.GroupedOpening (openingImage)

set_option maxRecDepth 30000

set_option maxHeartbeats 1100000

/-! One-byte search, opener side (Opus): the length guard at words 12320..12328, reached from the cap stage's return
`jal` at 6671. It computes `a1 = s5 - s4`, drops the final proof byte exactly when the copy destination `x14` is 0
(k % 4 = 0) and the length is 72,160, and HALTs with `a0 = 0`. -/

theorem w64_word12320 : (CommitGolfCandidate.W64.WriterImage.im.code[12320]?).bind decodeInstruction=some (.base (.SUB .x11 .x21 .x20)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word12320

theorem w64_word12321 : (CommitGolfCandidate.W64.WriterImage.im.code[12321]?).bind decodeInstruction=some (.base (.BNE .x14 .x0 20)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word12321

theorem w64_word12322 : (CommitGolfCandidate.W64.WriterImage.im.code[12322]?).bind decodeInstruction=some (.base (.LUI .x7 18)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word12322

theorem w64_word12323 : (CommitGolfCandidate.W64.WriterImage.im.code[12323]?).bind decodeInstruction=some (.base (.ADDI .x7 .x7 2528)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word12323

theorem w64_word12324 : (CommitGolfCandidate.W64.WriterImage.im.code[12324]?).bind decodeInstruction=some (.base (.BNE .x11 .x7 8)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word12324

theorem w64_word12325 : (CommitGolfCandidate.W64.WriterImage.im.code[12325]?).bind decodeInstruction=some (.base (.ADDI .x11 .x11 4095)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word12325

theorem w64_word12326 : (CommitGolfCandidate.W64.WriterImage.im.code[12326]?).bind decodeInstruction=some (.base (.JAL .x0 0x4f0)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans word12326

theorem w64_leaf12320 (s : MachineState) (here : s.pc=pc 12320) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 12321) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x11=r then ((s.getReg .x21)-(s.getReg .x20)) else s.getReg r) := by
  apply w64_assignNav s 12320 (.SUB .x11 .x21 .x20) .x11 (((s.getReg .x21)-(s.getReg .x20))) here (by decide) w64_word12320 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf12321 (s : MachineState) (here : s.pc=pc 12321) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(if (s.getReg .x14) != 0#64 then pc 12326 else pc 12322) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_branchNav s 12321 12326 (.BNE .x14 .x0 20) ((s.getReg .x14) != 0#64) here (by decide) w64_word12321 rfl rfl
  have yes : s.pc+signExtend13 20=pc 12326 := (congrArg (fun a : Word=>a+signExtend13 20) here).trans (by decide +kernel)
  have no : s.pc+4=pc 12322 := (congrArg (fun a : Word=>a+4) here).trans (pc_add 12321)
  simp only [execInstrBr,yes,no ,show s.getReg .x0=0#64 from rfl] <;> split <;> simp_all

theorem w64_leaf12322 (s : MachineState) (here : s.pc=pc 12322) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 12323) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x7=r then 73728#64 else s.getReg r) := by
  apply w64_assignNav s 12322 (.LUI .x7 18) .x7 (73728#64) here (by decide) w64_word12322 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem w64_leaf12323 (s : MachineState) (here : s.pc=pc 12323) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 12324) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x7=r then ((s.getReg .x7)+(signExtend12 2528)) else s.getReg r) := by
  apply w64_assignNav s 12323 (.ADDI .x7 .x7 2528) .x7 (((s.getReg .x7)+(signExtend12 2528))) here (by decide) w64_word12323 rfl rfl _ (by decide)
  simp only [execInstrBr] <;> rfl

theorem w64_leaf12324 (s : MachineState) (here : s.pc=pc 12324) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(if (s.getReg .x11) != (s.getReg .x7) then pc 12326 else pc 12325) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_branchNav s 12324 12326 (.BNE .x11 .x7 8) ((s.getReg .x11) != (s.getReg .x7)) here (by decide) w64_word12324 rfl rfl
  have yes : s.pc+signExtend13 8=pc 12326 := (congrArg (fun a : Word=>a+signExtend13 8) here).trans (by decide +kernel)
  have no : s.pc+4=pc 12325 := (congrArg (fun a : Word=>a+4) here).trans (pc_add 12324)
  simp only [execInstrBr,yes,no ,show s.getReg .x0=0#64 from rfl] <;> split <;> simp_all

theorem w64_leaf12325 (s : MachineState) (here : s.pc=pc 12325) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 12326) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x11=r then ((s.getReg .x11)+(signExtend12 4095)) else s.getReg r) := by
  apply w64_assignNav s 12325 (.ADDI .x11 .x11 4095) .x11 (((s.getReg .x11)+(signExtend12 4095))) here (by decide) w64_word12325 rfl rfl _ (by decide)
  simp only [execInstrBr] <;> rfl

theorem w64_leaf12326 (s : MachineState) (here : s.pc=pc 12326) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=(pc 12642) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply w64_jumpNav s 12326 (.JAL .x0 0x4f0) (pc 12642) here (by decide) w64_word12326 rfl rfl
  have eq : s.pc+signExtend21 0x4f0=pc 12642 := (congrArg (fun v : Word=>v+signExtend21 0x4f0) here).trans (by decide +kernel)
  change s.setPC _=s.setPC _;rw [eq]

/-- Whether the guard drops the final byte. -/

private theorem w64_sign4095 : signExtend12 4095=(18446744073709551615#64 : Word) := by decide

private theorem w64_minus_one (x : Word) : x+18446744073709551615#64=x-1#64 := by rw [BitVec.sub_eq_add_neg];rfl

/-- The guard from word 12320 to the jump into the postpass (word 12329): `x11` is the length, less one when the byte
is dropped. -/

theorem w64_guard_run (s : MachineState) (here : s.pc=pc 12320) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t (guardCost s) (guardCost s) ∧ t.pc=pc 12642 ∧
      t.getReg .x11=(if dropsByte s then (s.getReg .x21)-(s.getReg .x20)-1#64 else (s.getReg .x21)-(s.getReg .x20)) ∧
      t.mem=s.mem := by
  obtain ⟨a,ra,pa,ma,rA⟩:=w64_leaf12320 s here
  obtain ⟨b,rb,pb,mb,rB⟩:=w64_leaf12321 a pa
  by_cases aligned : s.getReg .x14=0#64
  · have notTaken : (a.getReg .x14 != 0#64)=false := by simp [rA,aligned]
    rw [notTaken] at pb;simp only [Bool.false_eq_true,ite_false] at pb
    obtain ⟨c,rc,pc_,mc,rC⟩:=w64_leaf12322 b pb
    obtain ⟨d,rd,pd,md,rD⟩:=w64_leaf12323 c pc_
    have d7 : d.getReg .x7=72160#64 := by rw [rD, if_pos rfl, rC, if_pos rfl]; decide
    obtain ⟨e,re,pe,me,rE⟩:=w64_leaf12324 d pd
    have d11 : d.getReg .x11=(s.getReg .x21)-(s.getReg .x20) := by simp [rD,rC,rB,rA]
    by_cases long : (s.getReg .x21)-(s.getReg .x20)=72160#64
    · have drop : dropsByte s := ⟨aligned,long⟩
      have equal : (d.getReg .x11 != d.getReg .x7)=false := by simp [d11,d7,long]
      rw [equal] at pe;simp only [Bool.false_eq_true,ite_false] at pe
      obtain ⟨f,rf,pf,mf,rF⟩:=w64_leaf12325 e pe
      obtain ⟨t,rt,pt,mt,rT⟩:=w64_leaf12326 f pf
      have cost : guardCost s=7 := by unfold guardCost;simp [aligned,drop]
      refine ⟨t,?_,pt,?_,?_⟩
      · rw [cost];exact ((((((ra.thenDo rb).thenDo rc).thenDo rd).thenDo re).thenDo rf).thenDo rt)
      · rw [if_pos drop];simp [rT,rF,rE,d11,w64_sign4095,w64_minus_one]
        generalize s.getReg .x21 - s.getReg .x20 = x
        rw [BitVec.sub_eq_add_neg]
        congr 1
        all_goals decide
      · rw [mt,mf,me,md,mc,mb,ma]
    · have drop : ¬dropsByte s := fun h=>long h.2
      have differ : (d.getReg .x11 != d.getReg .x7)=true := by simp [d11,d7,long]
      rw [differ] at pe;simp only [ite_true] at pe
      obtain ⟨t,rt,pt,mt,rT⟩:=w64_leaf12326 e pe
      have cost : guardCost s=6 := by unfold guardCost;simp [aligned,drop]
      refine ⟨t,?_,pt,?_,?_⟩
      · rw [cost];exact (((((ra.thenDo rb).thenDo rc).thenDo rd).thenDo re).thenDo rt)
      · rw [if_neg drop];simp [rT,rE,d11]
      · rw [mt,me,md,mc,mb,ma]
  · have taken : (a.getReg .x14 != 0#64)=true := by simp [rA,aligned]
    rw [taken] at pb;simp only [ite_true] at pb
    obtain ⟨t,rt,pt,mt,rT⟩:=w64_leaf12326 b pb
    have drop : ¬dropsByte s := fun h=>aligned h.1
    have cost : guardCost s=3 := by unfold guardCost;simp [aligned]
    refine ⟨t,?_,pt,?_,?_⟩
    · rw [cost];exact ((ra.thenDo rb).thenDo rt)
    · rw [if_neg drop];simp [rT,rB,rA]
    · rw [mt,mb,ma]

end CommitGolfCandidate.CapB


namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Layout2Helpers

open TwoPermutationPrototype.GroupedOpening (openingImage)

open TwoPermutationPrototype.GroupedOpening.CapB (carryBits handlerLen)

set_option maxRecDepth 16000

set_option maxHeartbeats 1800000

theorem w64_handler_code : ∀ j : Fin 32, Slice CommitGolfCandidate.W64.WriterImage.im (startHandler j) (handlerOps j) := by
  intro v
  unfold Slice
  rewrite [CommitGolfCandidate.W64.WriterImage.slice _ _ (by fin_cases v <;> decide) (by fin_cases v <;> decide)]
  exact handler_code v

end CommitGolfCandidate.CapB

set_option Elab.async false

namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Layout2Helpers

open TwoPermutationPrototype.GroupedOpening (openingImage)

open TwoPermutationPrototype.GroupedOpening.CapB (carryBits handlerLen)

set_option maxRecDepth 14000

set_option maxHeartbeats 1200000

private theorem w64_handler_offset : ∀ j : Fin 32,
    pc (startHandler j)+signExtend12 (BitVec.ofNat 12 (phaseDelta j))=pc (startHandler (j.val+1)) := by decide +kernel

/-- One handler from its first instruction through its return. Inputs may contain dirty high bits. -/
theorem w64_emit (s : MachineState) (j : Fin 32) (ret dst src : Nat) (lim : ret<2^40)
    (here : s.pc=pc (startHandler j)) (phase : s.getReg .x19=pc (startHandler j))
    (link : s.getReg .x18=pc ret) (dest : s.getReg .x21=addr dst)
    (input : s.getReg .x25+(s.getReg .x6 <<< (5:Nat))=addr src)
    (safe : Safe ⟨dst,src,width j,4⟩) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t (handlerLen j) (handlerLen j) ∧ t.pc=pc ret ∧
      t.getReg .x19=pc (startHandler (j.val+1)) ∧ t.getReg .x21=addr (dst+8*width j) ∧
      t.getReg .x22=nextCarry j (s.getReg .x22) (gword s (src+24)) ∧
      (∀ i,i<width j → gword t (dst+8*i)=nextWord j (s.getReg .x22) (fun k=>gword s (src+8*k)) i) ∧
      (∀ r,r∉[.x7,.x28,.x31,.x22,.x21,.x19] → t.getReg r=s.getReg r) ∧
      (∀ w : Word,(∀ i,i<width j → w≠addr (dst+8*i)) → t.getMem w=s.getMem w) := by
  let a : Areas:=⟨dst,src,width j,4⟩
  let rs:=handlerRows j
  let w:=startHandler j
  have valid:=handler_valid j
  obtain ⟨ok,len,cost,carry,dstOut,phaseOut,words⟩:=valid
  obtain ⟨code,tail⟩:=code_snoc (slice_code (w64_handler_code j))
  simp only [List.length_map] at tail
  have bound : w+rs.length<2^40 := by
    have small : handlerLen j≤16 := (show ∀ i : Fin 32,handlerLen i≤16 by decide +kernel) j
    dsimp [w,startHandler,rs];have:=j.isLt;omega
  obtain ⟨u,ran,atU,m⟩:=run (a:=a) (l:=handlerLayout j) safe (by intro r;cases r <;> first | exact dest | exact input)
    (by intro r;cases r <;> rfl) rs w s initial (track_zero ..) here bound code ok
  change Tracks s u a (handlerModel j) at m
  have keep (r : Reg) (h : r∉[.x7,.x28,.x31,.x22,.x21,.x19]) : u.getReg r=s.getReg r := by
    have eq:=m.reg r;rw [handler_keep j r h] at eq;exact eq
  let t:=execInstrBr u (.JALR .x0 .x18 0)
  have last : Run CommitGolfCandidate.W64.WriterImage.im u t 1 1 := one bound atU tail rfl
  have pcT : t.pc=pc ret := by
    change ((u.getReg .x18+signExtend12 0) &&& ~~~1#64)=_
    rw [keep _ (by decide),link,show signExtend12 0=0#64 from rfl,BitVec.add_zero,pc_mask ret]
  have joined:=ran.thenDo last
  change Run CommitGolfCandidate.W64.WriterImage.im s t ((handlerRows j).length+1) (price (handlerRows j)+1) at joined
  rw [len,cost] at joined
  refine ⟨t,joined,pcT,?_,?_,?_,?_,?_,m.frame⟩
  · change u.getReg .x19=_;rw [m.reg,phaseOut];simpa only [val,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,phase] using w64_handler_offset j
  · change u.getReg .x21=_;rw [m.reg,dstOut];simp only [val,dest,addr,←BitVec.ofNat_add]
  · change u.getReg .x22=_;rw [m.reg,carry];unfold carryE nextCarry mergedE merged;split_ifs <;> simp only [val,Areas.key,Areas.start,a,gword]
  · intro i hi;have value:=m.out i hi
    rw [words ⟨i,hi⟩] at value
    change u.getMem (addr (dst+8*i))=_
    unfold nextWord;split <;> rename_i test <;>
      simpa only [test,ite_true,ite_false,val,mergedE,merged,a,Areas.key,Areas.start,gword] using value
  · intro r free;change u.getReg r=_;exact keep r free

end CommitGolfCandidate.CapB

set_option Elab.async false

namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

open TwoPermutationPrototype.GroupedOpening (openingImage leafMask chunkEntries chunkNode depthOf)

open TwoPermutationPrototype.GroupedOpening.CapB (handlerLen handlers entryLen)

open TwoPermutationPrototype.Sampling (capIsMarked cap_marked_children)

set_option maxRecDepth 16000

set_option maxHeartbeats 1400000

/-- Local contract for a walk callback; the same handler is invoked at word 702 and from a chunk block. -/
structure w64_API (gs : List Nat) where
  inv : List Nat → MachineState → Prop
  move : ∀ {xs s t},inv xs s → Moved s t → inv xs t
  constants : ∀ {xs s},inv xs s → s.getReg .x26=addr markBase ∧ s.getReg .x27=256 ∧ s.getReg .x23=1
  mark : ∀ {xs s},inv xs s → ∀ n h,32≤n*2^h → (n+1)*2^h≤64 → s.getMem (addr (markBase+8*n))=treeWord gs n h
  call : ∀ {xs s w n},inv xs s → xs.length<256 → w<12320 → n<512 → s.getReg .x6=addr n → s.pc=pc w →
    (CommitGolfCandidate.W64.WriterImage.im.code[w]?).bind decodeInstruction=some (.base (.JALR .x18 .x19 0)) →
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t (1+handlerLen xs.length) (1+handlerLen xs.length) ∧ t.pc=pc (w+1) ∧
      inv (xs++[n]) t ∧ t.getReg .x6=addr n ∧ t.getReg .x16=s.getReg .x16

theorem w64_widen {w : Nat} {op : Instr} (f : (CommitGolfCandidate.W64.WriterImage.im.code[w]?).bind decodeBase=some op) :
    (CommitGolfCandidate.W64.WriterImage.im.code[w]?).bind decodeInstruction=some (.base op) := by
  cases v : CommitGolfCandidate.W64.WriterImage.im.code[w]? with
  | none => simp [v] at f
  | some x =>
    simp only [v,Option.bind_some,decodeBase] at f
    cases d : decodeInstruction x with
    | none => simp [d] at f
    | some o => cases o <;> simp_all

/-- Single-register, unit-priced arithmetic with an independent code lookup. -/
theorem w64_set6 {s : MachineState} {w : Nat} {op : Instr} {v : Word}
    (lim : w<2^40) (here : s.pc=pc w) (code : (CommitGolfCandidate.W64.WriterImage.im.code[w]?).bind decodeInstruction=some (.base op))
    (ok : ordinaryStep s (.base op)=some (execInstrBr s op)) (cost : instructionCycles (.base op)=1)
    (effect : execInstrBr s op=(s.setReg .x6 v).setPC (s.pc+4)) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 1 1 ∧ t.pc=pc (w+1) ∧ Moved s t ∧ t.getReg .x6=v ∧ t.getReg .x16=s.getReg .x16 := by
  let t:=execInstrBr s op
  have run:=one lim here code ok
  rw [cost] at run
  refine ⟨t,run,?_,?_,?_,?_⟩ <;> dsimp only [t] <;> rw [effect]
  · change s.pc+4=_;rw [here,pc_add]
  · refine ⟨rfl,?_⟩;intro r h;have neq : Reg.x6≠r := by intro eq;subst r;exact (by decide : Reg.x6∉savedRegs) h
    simp [MachineState.getReg_setReg_ne _ _ _ _ neq]
  · simp [MachineState.getReg_setReg_eq (by decide : Reg.x6≠.x0)]
  · simp [MachineState.getReg_setReg_ne s .x6 .x16 v (by decide)]

theorem w64_entries {gs} (api : w64_API gs) (node : Nat) (hn : node<64) (rs : List Nat) (w : Nat) (xs : List Nat)
    (s : MachineState) (atBlock : w64_BlockAt rs w) (low : 8224≤w) (high : w+(blockCode rs w).length≤12320)
    (range : ∀ r∈rs,2≤r ∧ r<16) (size : xs.length+rs.length≤256)
    (here : s.pc=pc w) (level : s.getReg .x16=addr (8*node)) (inv : api.inv xs s) :
    ∃ t, let cost:=entriesPrice rs+2+(handlers (xs.length+rs.length)-handlers xs.length)
         Run CommitGolfCandidate.W64.WriterImage.im s t cost cost ∧ t.pc=pc 703 ∧ api.inv (xs++rs.map (chunkNode node)) t ∧ t.getReg .x6=addr node := by
  induction rs generalizing w xs s with
  | nil =>
    have code0:=atBlock 0 (by simp [blockCode])
    have cd0:=w64_widen (op:=.SRLI .x6 .x16 3) (by simpa [blockCode] using code0)
    obtain ⟨u,ru,pu,move,reg,_⟩:=w64_set6 (by have:=block_code_two [] w;omega) here cd0 rfl rfl rfl
    have nodeR : u.getReg .x6=addr node := by
      rw [reg,level];apply BitVec.eq_of_toNat_eq
      simp [addr,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (show 8*node<2^64 by omega),Nat.mod_eq_of_lt (show node<2^64 by omega)] <;> omega
    have code1:=atBlock 1 (by simp [blockCode])
    have cd1:=w64_widen (op:=.JAL .x0 (jalOffset (w+1) 703)) (by simpa [blockCode] using code1)
    let t:=execInstrBr u (.JAL .x0 (jalOffset (w+1) 703))
    have ret : Run CommitGolfCandidate.W64.WriterImage.im u t 1 1 := one (by have:=block_code_two [] w;omega) pu cd1 rfl
    have delta:=exit_jump_code ⟨w+1-8224,by have:=block_code_two [] w;omega⟩
    simp only [show 8224+(w+1-8224)=w+1 by omega] at delta
    have pcT : t.pc=pc 703 := (congrArg (fun v : Word=>v+signExtend21 (jalOffset (w+1) 703)) pu).trans delta
    exact ⟨t,by simpa [entriesPrice] using ru.thenDo ret,pcT,by simpa using (api.move (t:=t) (api.move inv move) ⟨rfl,fun _ _=>rfl⟩),nodeR⟩
  | cons r rest ih =>
    have rrange:=range r (by simp)
    obtain ⟨index,off⟩:=entry_node node r rrange.1 rrange.2
    have sn:=chunk_node_lt node r hn rrange.1 rrange.2
    have length : (blockCode (r::rest) w).length=entryLen r+(blockCode rest (w+entryLen r)).length := by simp [blockCode,entry_code_length]
    have inside:=block_code_two rest (w+entryLen r)
    have inst:=w64_block_at_head r rest w atBlock
    have cd0 : (CommitGolfCandidate.W64.WriterImage.im.code[w]?).bind decodeInstruction=some (.base (.ADDI .x6 .x16 (BitVec.ofNat 12 (entryOffset r)))) := by
      apply w64_widen;have h:=inst 0 (by unfold entryLen;split <;> decide);unfold entryCode at h;split at h <;> simpa using h
    obtain ⟨a,ra,pa,ma,regA,levA⟩:=w64_set6 (by omega) here cd0 rfl rfl rfl
    rw [level,small_imm _ off,←BitVec.ofNat_add] at regA
    have sh : entryShift r<4 := by unfold entryShift;omega
    have after : ∃ b, Run CommitGolfCandidate.W64.WriterImage.im s b (entryLen r-1) (entryLen r-1) ∧ b.pc=pc (w+entryLen r-1) ∧
        api.inv xs b ∧ b.getReg .x6=addr (chunkNode node r) ∧ b.getReg .x16=addr (8*node) ∧
        (CommitGolfCandidate.W64.WriterImage.im.code[w+entryLen r-1]?).bind decodeInstruction=some (.base (.JALR .x18 .x19 0)) := by
      by_cases leaf : depthOf r=3
      · have len : entryLen r=2 := by simp [entryLen,leaf]
        have e : entryShift r=0 := by simp [entryShift,leaf]
        simp [e] at index
        have h:=inst 1 (by omega)
        rw [len,show w+2-1=w+1 by omega]
        exact ⟨a,ra,pa,api.move inv ma,by simpa [index] using regA,levA.trans level,w64_widen (by simpa [entryCode,leaf] using h)⟩
      · have len : entryLen r=3 := by simp [entryLen,leaf]
        have cd:=inst 1 (by omega)
        have ci:=w64_widen (op:=.SRLI .x6 .x6 (BitVec.ofNat 6 (entryShift r))) (by simpa [entryCode,leaf] using cd)
        obtain ⟨b,rb,pb,mb,regB,levB⟩:=w64_set6 (by omega) pa ci rfl rfl rfl
        have value : b.getReg .x6=addr (chunkNode node r) := by
          rw [regB,regA];apply BitVec.eq_of_toNat_eq
          simp only [addr,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show 8*node+entryOffset r<2^64 by omega),Nat.mod_eq_of_lt (show entryShift r<64 by omega),
            Nat.mod_eq_of_lt (show chunkNode node r<2^64 by omega)]
          exact index
        have h:=inst 2 (by omega)
        rw [len,show w+3-1=w+2 by omega]
        exact ⟨b,ra.thenDo rb,pb,api.move (api.move inv ma) mb,value,levB.trans (levA.trans level),w64_widen (by simpa [entryCode,leaf] using h)⟩
    obtain ⟨b,rb,pb,ib,xb,lb,cb⟩:=after
    obtain ⟨c,rc,pcC,ic,_,lc⟩:=api.call ib (by simp only [List.length_cons] at size;omega) (by omega) sn xb pb cb
    have en : 0<entryLen r := by unfold entryLen;split <;> decide
    have pcC' : c.pc=pc (w+entryLen r) := by convert pcC using 2 <;> omega
    have len' : (xs++[chunkNode node r]).length=xs.length+1 := by simp
    obtain ⟨d,rd,pd,id,xd⟩:=ih (w+entryLen r) (xs++[chunkNode node r]) c (w64_block_at_tail r rest w atBlock)
      (by omega) (by omega) (fun z hz=>range z (List.mem_cons_of_mem _ hz))
      (by rw [len'];simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using size) pcC' (lc.trans lb) ic
    have mono (a n : Nat) : handlers a≤handlers (a+n) := by
      induction n with | zero=>rfl | succ k ih=>rw [Nat.add_succ,handlers];omega
    have bound:=mono ((xs++[chunkNode node r]).length) rest.length
    rw [len',handlers] at bound
    dsimp only at rd ⊢
    have trace:=(rb.thenDo rc).thenDo rd
    refine ⟨d,?_,pd,by simpa [List.append_assoc] using id,xd⟩
    rw [len',handlers] at trace
    unfold entriesPrice at *;simp only [List.map_cons,List.sum_cons,List.length_cons] at *
    rw [show xs.length+(rest.length+1)=xs.length+1+rest.length by omega]
    have eq : entryLen r-1+(1+handlerLen xs.length)+
        (((rest.map entryLen).sum+2)+(handlers (xs.length+1+rest.length)-(handlers xs.length+handlerLen xs.length))) =
        (entryLen r+(rest.map entryLen).sum)+2+(handlers (xs.length+1+rest.length)-handlers xs.length) := by omega
    simpa only [eq] using trace

end CommitGolfCandidate.CapB

set_option Elab.async false

namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

open TwoPermutationPrototype.GroupedOpening (openingImage)

open TwoPermutationPrototype.GroupedOpening.CapB (handlerLen carryBits)

set_option maxRecDepth 12000

set_option maxHeartbeats 1600000

private theorem w64_height_good : ∀ n : Fin 64, ∀ h : Fin 6, 32≤n.val*2^h.val → (n.val+1)*2^h.val≤64 → height n.val=h.val := by decide +kernel

private theorem w64_mark_at {gs H k ref z xs s} (env : Env gs H k ref) (inv : Inv H k ref z xs s) (n h : Nat)
    (lo : 32≤n*2^h) (hi : (n+1)*2^h≤64) :
    s.getMem (addr (markBase+8*n))=treeWord gs n h := by
  have power:=Nat.one_le_two_pow (n:=h)
  have pos : 0<n := by by_contra! a;simp [Nat.eq_zero_of_le_zero a] at lo
  have hn : n<64 := by nlinarith
  have small : h<6 := by
    by_contra! b
    have bound : 64≤2^h := Nat.pow_le_pow_right (by decide : 0<2) b
    nlinarith
  have geo:=work_geo k env.count
  have same:=inv.data.frame (addr (markBase+8*n)) (Or.inl (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show markBase+8*n<2^64 by unfold markBase;omega)];omega))
  exact same.trans ((env.marks n pos hn).trans (congrArg (treeWord gs n) (w64_height_good ⟨n,hn⟩ ⟨h,small⟩ lo hi)))

theorem w64_call_handler {gs H k ref z xs s w n} (env : Env gs H k ref) (inv : Inv H k ref z xs s)
    (num : xs.length<256) (small : w<12320) (node : n<512) (x6 : s.getReg .x6=addr n) (here : s.pc=pc w)
    (code : (CommitGolfCandidate.W64.WriterImage.im.code[w]?).bind decodeInstruction=some (.base (.JALR .x18 .x19 0))) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t (1+handlerLen xs.length) (1+handlerLen xs.length) ∧ t.pc=pc (w+1) ∧
      Inv H k ref z (xs++[n]) t ∧ t.getReg .x6=addr n ∧ t.getReg .x16=s.getReg .x16 := by
  let j : Fin 32:=⟨xs.length%32,by omega⟩
  let raw:=streamOf z H xs
  let base:=work k
  let dst:=base+8*raw.out.length
  let src:=heapBase+32*n
  have phase : startHandler j=startHandler xs.length := by simp [j,startHandler]
  let a:=execInstrBr s (.JALR .x18 .x19 0)
  have call : Run CommitGolfCandidate.W64.WriterImage.im s a 1 1 := one (by omega) here code rfl
  have pcA : a.pc=pc (startHandler j) := by
    change ((s.getReg .x19+signExtend12 0) &&& ~~~1#64)=_
    rw [inv.phase,show signExtend12 0=0#64 from rfl,BitVec.add_zero,pc_mask,phase]
  have link : a.getReg .x18=pc (w+1) := by
    change ((s.setReg .x18 (s.pc+4)).setPC _).getReg .x18=_
    simp [MachineState.getReg_setReg_eq (by decide : Reg.x18≠.x0),here];exact pc_add w
  have stable (r : Reg) (free : r≠.x18) : a.getReg r=s.getReg r := by
    simp [a,execInstrBr,MachineState.getReg_setReg_ne _ _ _ _ free.symm]
  have mem : a.mem=s.mem := rfl
  have geo:=work_geo k env.count
  have bsz:=stream_size z (xs.map H)
  change 8*raw.out.length=Layout2.Cap.body (xs.map H).length at bsz
  rw [List.length_map] at bsz
  have fit : 8*raw.out.length+32≤8192 := by unfold Layout2.Cap.body at bsz;omega
  have wid : width j≤4 := by unfold width;split <;> decide
  have safe : Safe ⟨dst,src,width j,4⟩ := by
    constructor
    · intro b;cases b <;> dsimp [Areas.start,src,dst,base,heapBase] <;> omega
    · intro b;cases b <;> dsimp [Areas.start,Areas.words,src,dst,base,heapBase,MEMORY_BYTES] <;> first | omega | (unfold MEMORY_BYTES at geo;omega)
    · change src+32≤dst ∨ dst+8*width j≤src
      dsimp [src,dst,base];omega
  obtain ⟨t,ran,pt,ph,dend,carry,outputs,keep,frame⟩:=w64_emit a j (w+1) dst src (by omega) pcA
    ((stable _ (by decide)).trans (phase.symm ▸ inv.phase)) link ((stable _ (by decide)).trans inv.dest)
    (by rw [stable _ (by decide),stable _ (by decide),inv.source,x6,BitVec.shiftLeft_eq_mul_twoPow]
        change addr heapBase+addr n*addr 32=addr src
        change BitVec.ofNat 64 heapBase+(BitVec.ofNat 64 n*BitVec.ofNat 64 32)=BitVec.ofNat 64 src
        rw [←BitVec.ofNat_mul,←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);dsimp only [src];omega) safe
  have heapWord (i : Nat) (bound : i<4) : gword a (src+8*i)=dw (H n) i := by
    have address : (addr (src+8*i)).toNat=src+8*i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show src+8*i<2^64 by dsimp [src,heapBase];omega)]
    have fromMem:=inv.data.frame (addr (src+8*i)) (by rw [address];change src+8*i<work k ∨ work k+8*raw.out.length≤src+8*i;unfold src;omega)
    exact fromMem.trans (env.source n node i bound)
  have cnt : raw.count=xs.length := by simp [raw,streamOf,stream_count]
  have append : streamOf z H (xs++[n])=push raw (H n) := by simp [streamOf,raw,stream_snoc]
  have ylen : (emittedWords j raw.carry (H n)).length=width j := by simp [emittedWords]
  have buf : Buffer ref t base (raw.out++emittedWords j raw.carry (H n)) := by
    apply inv.data.append (m:=s) (by rw [ylen];change work k+8*(raw.out.length+width j)≤MEMORY_BYTES;omega)
    · intro i hi;rw [ylen] at hi
      have eq:=outputs i hi
      simp only [stable _ (by decide : Reg.x11≠.x18),stable _ (by decide : Reg.x22≠.x18),inv.acc] at eq
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rwa [ylen]),Option.getD_some]
      simp only [emittedWords,List.getElem_ofFn]
      apply eq.trans
      unfold nextWord
      split
      · rename_i small;exact heapWord i (by omega)
      · change merged _ _ (gword a (src+8*3))=_;rw [heapWord 3 (by decide)]
    · intro w free;exact (frame w (by simpa [dst,ylen] using free)).trans (by simp only [MachineState.getMem,mem])
  have outside (r : Reg) (free : r∉[.x7,.x28,.x31,.x22,.x21,.x19]) (n18 : r≠.x18) : t.getReg r=s.getReg r :=
    (keep r free).trans (stable r n18)
  have nextPhase : startHandler (j.val+1)=startHandler (xs.length+1) := by
    have eq : (xs.length%32+1)%32=(xs.length+1)%32 := by omega
    exact congrArg (fun a=>6144+16*a) eq
  refine ⟨t,?_,pt,?_,(outside _ (by decide) (by decide)).trans x6,outside _ (by decide) (by decide)⟩
  · have eq : handlerLen j=handlerLen xs.length := by simp [handlerLen,carryBits,j] <;> rfl
    simpa only [eq] using call.thenDo ran
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [append,push,cnt] using buf
    · simpa only [List.length_append,List.length_singleton,←nextPhase] using ph
    · rw [append];simp only [push,cnt,List.length_append,emittedWords,List.length_ofFn]
      rw [dend];apply congrArg addr;dsimp only [dst,base,j];omega
    · rw [append];simp only [push,cnt]
      simpa only [stable _ (by decide : Reg.x22≠.x18),inv.acc,show src+24=src+8*3 by omega,heapWord 3 (by decide)] using carry
    all_goals first
      | exact (outside _ (by decide) (by decide)).trans inv.output
      | exact (outside _ (by decide) (by decide)).trans inv.one
      | exact (outside _ (by decide) (by decide)).trans inv.first
      | exact (outside _ (by decide) (by decide)).trans inv.source
      | exact (outside _ (by decide) (by decide)).trans inv.marks
      | exact (outside _ (by decide) (by decide)).trans inv.leaf
      | exact (outside _ (by decide) (by decide)).trans inv.copy

def w64_walk_api {gs H k ref} (seed : Word) (env : Env gs H k ref) : w64_API gs where
  inv:=Inv H k ref seed
  move:=fun h move=>h.move move
  constants:=fun h=>⟨h.marks,h.leaf,h.one⟩
  mark:=fun inv n h lo hi=>w64_mark_at env inv n h lo hi
  call:=fun inv n w node x pc code=>w64_call_handler env inv n w node x pc code

end CommitGolfCandidate.CapB

set_option Elab.async false

namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Layout2Helpers

open TwoPermutationPrototype.GroupedOpening (openingImage)

set_option maxRecDepth 20000

set_option maxHeartbeats 1800000

theorem w64_prep_code : Slice CommitGolfCandidate.W64.WriterImage.im 6960 (prepRows.map op) := by
  unfold Slice
  rewrite [CommitGolfCandidate.W64.WriterImage.slice _ _ (by decide) (by decide)]
  exact prep_code

end CommitGolfCandidate.CapB

set_option Elab.async false

namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Layout2Helpers TwoPermutationPrototype

open TwoPermutationPrototype.GroupedOpening (openingImage leafMask leafBit)

open TwoPermutationPrototype.Sampling (capIsMarked)

set_option maxHeartbeats 1600000

set_option maxRecDepth 14000

theorem w64_prep_done (s : MachineState) (gs : List Nat) (pcS : s.pc=pc 6960)
    (base : s.getReg .x26=addr markBase) (marks : ByteMarks gs s) :
    ∃ t,Run CommitGolfCandidate.W64.WriterImage.im s t 195 291 ∧ t.pc=pc 7155 ∧
      (∀ n,1≤n → n<64 → t.getMem (addr (markBase+8*n))=treeWord gs n (height n)) ∧
      (∀ r,r∉[.x5,.x6,.x7,.x28,.x29,.x30,.x31,.x10,.x11,.x12,.x13] → t.getReg r=s.getReg r) ∧
      (∀ w : Word,w.toNat<markBase ∨ markBase+512≤w.toNat → t.getMem w=s.getMem w) := by
  obtain ⟨ok,len,cycles,out,regs⟩:=prep_valid
  have safe : Safe marksArea := by refine ⟨?_,?_,?_⟩ <;> first | (intro b;cases b <;> decide) | decide
  obtain ⟨t,ran,endPC,model⟩:=run (a:=marksArea) (l:=prepLayout) safe (by intro r;cases r <;> exact base)
    (by intro r;cases r <;> rfl) prepRows 6960 s initial (track_zero ..) pcS (by rw [len];decide) (slice_code w64_prep_code) ok
  rw [len,cycles] at ran;rw [len] at endPC
  refine ⟨t,ran,endPC,?_,?_,?_⟩
  · intro n lo hi
    have h:=model.out n hi
    change _=val s marksArea (prepModel.out n) at h
    rw [out ⟨n,hi⟩,if_neg (by simpa using (by omega : n≠0))] at h
    apply h.trans
    have geo : ∀ x : Fin 64,1≤x.val → 32≤x.val*2^(height x.val) ∧ (x.val+1)*2^(height x.val)≤64 := by decide +kernel
    exact tree_value gs s marks n (height n) (geo ⟨n,hi⟩ lo).1 (geo ⟨n,hi⟩ lo).2
  · intro r free;have h:=model.reg r;change _=val s marksArea (prepModel.reg r) at h;rw [regs r free] at h;exact h
  · intro w away;apply model.frame
    intro j hj eq
    rw [eq] at away
    change j<64 at hj
    simp only [Areas.key,Areas.start,marksArea,markBase,addr,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 4096+8*j<2^64 by omega)] at away
    omega

end CommitGolfCandidate.CapB

set_option Elab.async false

namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Layout2Helpers

open TwoPermutationPrototype.GroupedOpening (openingImage leafMask chunkEntries chunkNode)

open TwoPermutationPrototype.GroupedOpening.CapB (handlerLen handlers control entryLen chunkPrice)

open TwoPermutationPrototype.Sampling

set_option maxRecDepth 12000

set_option maxHeartbeats 1800000

private theorem w64_shl_addr (n k : Nat) : addr n <<< k=addr (n*2^k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addr,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod]

private theorem w64_parity0 : ∀ n : Fin 64,(addr (2*n.val) &&& 1#64)=0#64 ∧ (addr (2*n.val+1) &&& 1#64)=1#64 ∧
    (addr (2*n.val+1) >>> (1:Nat))=addr n.val := by decide +kernel

private theorem w64_targetBlock : ∀ n : Fin 256, ((36864#64+(addr n.val <<< (6:Nat)))+128#64 &&& ~~~1#64)=pc (chunkBlockWord n.val) := by decide +kernel

theorem w64_w702 : (CommitGolfCandidate.W64.WriterImage.im.code[702]?).bind decodeInstruction=some (.base (.JALR .x18 .x19 0)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans w702

private theorem w64_sameCost {a b c d} (h : Run CommitGolfCandidate.W64.WriterImage.im a b c c) (eq : c=d) : Run CommitGolfCandidate.W64.WriterImage.im a b d d := eq ▸ h

theorem w64_walk {gs} (api : w64_API gs) (h n : Nat) (xs : List Nat) (s : MachineState)
    (small : h≤5) (span : 32≤n*2^h ∧ (n+1)*2^h≤64) (root : n=1 → capIsMarked gs n (h+3)=true)
    (room : xs.length+(capFrontierNodes gs n (h+3)).length≤256)
    (inv : api.inv xs s) (here : s.pc=pc 661) (node : s.getReg .x6=addr n) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t (walkCost gs n h xs.length) (walkCost gs n h xs.length) ∧
      t.pc=(if n=1 then pc 707 else pc 703) ∧ api.inv (xs++capFrontierNodes gs n (h+3)) t ∧ t.getReg .x6=addr n := by
  induction h using Nat.strong_induction_on generalizing n xs s with
  | h h ih =>
    have zspan:=span.1;have zbound:=span.2
    have nn : 0<n := by by_contra! z;simp [Nat.eq_zero_of_le_zero z] at zspan
    have hn : n<64 := by nlinarith [Nat.one_le_two_pow (n:=h)]
    have constants:=api.constants inv
    have ptr : s.getReg .x26+(s.getReg .x6 <<< (3:Nat))=addr (markBase+8*n) := by
      rw [constants.1,node,w64_shl_addr,add_addr];congr 1;omega
    obtain ⟨a,ra,pa,ma,regA⟩:=w64_nav_visit s here (by rw [ptr];apply access_ok <;> dsimp [markBase,MEMORY_BYTES] <;> omega)
    have ia:=api.move inv (show Moved s a from ⟨ma,by intro r f;cases r <;> first | exact False.elim ((by decide : _∉savedRegs) f) | simp [regA]⟩)
    have lev : a.getReg .x16=addr (8*n) := by simp [regA,node,w64_shl_addr,Nat.mul_comm]
    have a6 : a.getReg .x6=addr n := by simp [regA,node]
    have read:=api.mark inv n h zspan zbound
    rw [ptr,read] at pa regA
    by_cases marked : capIsMarked gs n (h+3)=true
    case neg =>
      have unmarked : capIsMarked gs n (h+3)=false := Bool.eq_false_iff.mpr marked
      have noRoot : n≠1 := fun e=>marked (root e)
      have zero:= (tree_zero gs n _).2 unmarked
      have atA : a.pc=pc 702 := by simpa [zero] using pa
      have single : capFrontierNodes gs n (h+3)=[n] := by rw [show h+3=(h+2)+1 by omega,capFrontierNodes,if_neg marked]
      obtain ⟨b,rb,pb,ib,nb,_⟩:=api.call ia (by rw [single] at room;simp only [List.length_singleton] at room;omega) (by decide) (by omega) a6 atA w64_w702
      refine ⟨b,?_,by simpa [noRoot] using pb,by simpa only [single] using ib,nb⟩
      have joint:=ra.thenDo rb
      unfold walkCost;rw [single];have ctrl : control gs n h=5 := by cases h <;> simp only [TwoPermutationPrototype.GroupedOpening.CapB.control,unmarked,Bool.false_eq_true,ite_false]
      rw [ctrl];simp only [List.length_singleton,handlers,Nat.add_sub_cancel_left]
      simpa only [←Nat.add_assoc] using joint
    have nz : treeWord gs n h≠0#64 := by intro eq;have bad:=(tree_zero gs n _).1 eq;rw [marked] at bad;contradiction
    have atA : a.pc=pc 665 := by simpa [nz] using pa
    obtain ⟨b,rb,pb,mb,regB⟩:=w64_nav_level a atA
    have ib:=api.move ia (show Moved a b from ⟨mb,fun r _=>regB r⟩)
    rw [lev,(api.constants ia).2.1] at pb
    cases h with
    | zero =>
      have bottom : 32≤n := by simpa using zspan
      have u : BitVec.ult (addr (8*n)) 256#64=false := by simp [BitVec.ult,addr,Nat.mod_eq_of_lt (show 8*n<2^64 by omega)];omega
      have toChunk : b.pc=pc 668 := by simpa [u] using pb
      obtain ⟨d,rd,pd,md,regD⟩:=w64_nav_dispatch b toChunk
      have id:=api.move ib (show Moved b d from ⟨md,by intro r f;cases r <;> first | exact False.elim ((by decide : _∉savedRegs) f) | simp [regD]⟩)
      let mask:=leafMask gs n
      have hmask:=TwoPermutationPrototype.GroupedOpening.leaf_mask_lt gs n
      have maskR : b.getReg .x28=addr mask := by rw [regB,regA];rfl
      have begin : d.pc=pc (chunkBlockWord mask) := by rw [pd,maskR];exact w64_targetBlock ⟨mask,hmask⟩
      have nonzero : mask≠0 := (TwoPermutationPrototype.GroupedOpening.mask_marked_iff _ hmask).1 ((TwoPermutationPrototype.GroupedOpening.chunk_marked gs n).symm ▸ marked)
      have frontier:=TwoPermutationPrototype.GroupedOpening.chunk_frontier gs n
      obtain ⟨t,rt,pt,it,nT⟩:=w64_entries api n hn (chunkEntries mask) (chunkBlockWord mask) xs d
        (fun j hj=>w64_block_instr mask j hmask nonzero hj) (by unfold chunkBlockWord;omega)
        (by have fit:=block_fits mask hmask nonzero; have w : chunkBlockWord mask≤12304 := by unfold chunkBlockWord;omega; done
            omega)
        (fun r hr=>chunk_entries_range mask hmask nonzero r hr)
        (by rw [frontier,List.length_map] at room;exact room) begin
        (by simpa [regD,regB] using lev) id
      have joint:=((ra.thenDo rb).thenDo rd).thenDo rt
      refine ⟨t,?_,by simpa [show n≠1 by omega] using pt,by simpa only [frontier] using it,nT⟩
      unfold walkCost;rw [frontier,List.length_map]
      simp only [TwoPermutationPrototype.GroupedOpening.CapB.control,marked,ite_true,chunkPrice,entriesPrice] at joint ⊢
      apply w64_sameCost joint;dsimp only [entriesPrice,mask];omega
    | succ h =>
      have upper : n<32 := by rw [Nat.pow_succ] at zbound;nlinarith [Nat.one_le_two_pow (n:=h)]
      have u : BitVec.ult (addr (8*n)) 256#64=true := by simp [BitVec.ult,addr,Nat.mod_eq_of_lt (show 8*n<2^64 by omega)];omega
      have next : b.pc=pc 666 := by simpa [u] using pb
      obtain ⟨c,rc,pcC,mc,regsC⟩:=w64_nav_descend b next
      have ic:=api.move ib (show Moved b c from ⟨mc,by intro r f;cases r <;> first | exact False.elim ((by decide : _∉savedRegs) f) | simp [regsC]⟩)
      let L:=capFrontierNodes gs (2*n) (h+3);let R:=capFrontierNodes gs (2*n+1) (h+3)
      have front : capFrontierNodes gs n (h+1+3)=L++R := by
        rw [show h+1+3=(h+3)+1 by omega,capFrontierNodes,if_pos marked]
      have room' : xs.length+L.length+R.length≤256 := by rw [front,List.length_append] at room;omega
      rw [Nat.pow_succ] at zspan zbound
      obtain ⟨d,rd,pd,id,nd⟩:=ih h (by omega) (2*n) xs c (by omega) ⟨by nlinarith,by nlinarith [Nat.one_le_two_pow (n:=h)]⟩
        (by intro no;omega) (by change xs.length+L.length≤256;omega) ic pcC (by simp [regsC,regB,a6,w64_shl_addr,Nat.mul_comm])
      have par:=w64_parity0 ⟨n,hn⟩
      have atD : d.pc=pc 703 := by simpa [show 2*n≠1 by omega] using pd
      obtain ⟨e,re,pe,me,regE⟩:=w64_nav_parity d atD
      have ie:=api.move id (show Moved d e from ⟨me,by intro r f;cases r <;> first | exact False.elim ((by decide : _∉savedRegs) f) | simp [regE]⟩)
      have atE : e.pc=pc 660 := by rw [pe,nd,par.1];rfl
      obtain ⟨f,rf,pf,mf,regsF⟩:=w64_nav_right e atE
      have iF:=api.move ie (show Moved e f from ⟨mf,by intro r f;cases r <;> first | exact False.elim ((by decide : _∉savedRegs) f) | simp [regsF]⟩)
      obtain ⟨g,rg,pg,ig,ng⟩:=ih h (by omega) (2*n+1) (xs++L) f (by omega)
        ⟨by nlinarith [Nat.one_le_two_pow (n:=h)],by nlinarith⟩
        (by intro no;omega) (by simpa [L,R] using room') iF pf (by simp [regsF,regE,nd,show (1#64)=addr 1 from rfl,add_addr])
      have atG : g.pc=pc 703 := by simpa only [if_neg (show 2*n+1≠1 by omega)] using pg
      obtain ⟨i,ri,pi,mi,regI⟩:=w64_nav_parity g atG
      have ii:=api.move ig (show Moved g i from ⟨mi,by intro r f;cases r <;> first | exact False.elim ((by decide : _∉savedRegs) f) | simp [regI]⟩)
      have atI : i.pc=pc 705 := by rw [pi,ng,par.2.1];rfl
      obtain ⟨t,rt,pt,mt,regT⟩:=w64_nav_climb i atI
      have it:=api.move ii (show Moved i t from ⟨mt,by intro r f;cases r <;> first | exact False.elim ((by decide : _∉savedRegs) f) | simp [regT]⟩)
      have child : i.getReg .x6=addr (2*n+1) := by simpa [regI] using ng
      rw [child,par.2.2,(api.constants ii).2.2] at pt
      have joint:=(((((((ra.thenDo rb).thenDo rc).thenDo rd).thenDo re).thenDo rf).thenDo rg).thenDo ri).thenDo rt
      refine ⟨t,?_,?_,by simpa [front,List.append_assoc,L,R] using it,by simp [regT,child,par.2.2]⟩
      · have ba:=handlers_mono xs.length L.length
        have bb:=handlers_mono (xs.length+L.length) R.length
        unfold walkCost at joint ⊢;rw [front,List.length_append,TwoPermutationPrototype.GroupedOpening.CapB.control,if_pos marked]
        simp only [List.length_append,←Nat.add_assoc] at joint ⊢
        apply w64_sameCost joint;dsimp only [L,R] at ba bb ⊢;omega
      · by_cases z : n=1
        · simpa [z,addr] using pt
        · have diff : addr n≠1#64 := by intro eq;have q:=congrArg BitVec.toNat eq;change n%2^64=1 at q;omega
          simpa [z,diff] using pt

end CommitGolfCandidate.CapB

set_option Elab.async false

namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

open TwoPermutationPrototype.Sampling

open TwoPermutationPrototype.GroupedOpening (openingImage)

open TwoPermutationPrototype.GroupedOpening.CapB (handlers)

set_option maxRecDepth 12000

set_option maxHeartbeats 1600000

theorem w64_start {gs H k s} (e : CapEntry gs H k s) :
    ∃ ref u z,Run CommitGolfCandidate.W64.WriterImage.im s u (201+extraInit k) (297+extraInit k) ∧
    Env gs H k ref ∧ Inv H k ref z [] u ∧ u.pc=pc 661 ∧ u.getReg .x6=addr 1 ∧
    (∀ w : Word, markBase+512≤w.toNat → ref.getMem w=s.getMem w) := by
  obtain ⟨a,ra,pa,marked,kept,frame⟩:=w64_prep_done s gs e.pcAt e.x26 e.marks
  have env : Env gs H k a := by
    refine ⟨e.count,marked,?_⟩;intro n hn i hi
    have inside : heapBase+32*n+8*i<2^64 := by unfold heapBase;omega
    exact (frame _ (Or.inr (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt inside];unfold heapBase markBase;omega))).trans (e.source n hn i hi)
  obtain ⟨b,rb,pb,mb,regsB⟩:=w64_nav_init a pa
  have x21 : a.getReg .x21=addr (capStart k) := (kept _ (by decide)).trans e.x21
  have mask : ((addr (capStart k)) &&& 7#64)=addr (capStart k%8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,BitVec.toNat_ofNat,show (7#64).toNat=2^3-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    simp [addr,Nat.mod_mod_of_dvd,show 8∣2^64 by decide];omega
  have alg : (addr (capStart k%8)=0#64) ↔ k%4=0 := by
    constructor
    · intro eq;have number:=congrArg BitVec.toNat eq;change (capStart k%8)%2^64=0 at number;unfold capStart proofBase at number;omega
    · intro ok;have zero : capStart k%8=0 := by unfold capStart proofBase;omega
      rw [zero]
  rw [x21,mask] at pb regsB
  have setup {d : MachineState} (pcD : d.pc=pc 7162) (mem : d.mem=a.mem)
      (copy : d.getReg .x14=addr (copyDest k)) (dest : d.getReg .x21=addr (work k))
      (regs : ∀ r,r≠.x21 → r≠.x14 → d.getReg r=b.getReg r) :
      ∃ u,Run CommitGolfCandidate.W64.WriterImage.im d u 1 1 ∧ Inv H k a (u.getReg .x22) [] u ∧ u.pc=pc 661 ∧ u.getReg .x6=addr 1 := by
    obtain ⟨u,ru,pu,mu,regU⟩:=w64_nav_enter d pcD
    refine ⟨u,ru,?_,pu,?_⟩
    · refine ⟨(Buffer.empty a (work k)).mem (mu.trans mem),?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [regU,regs _ (by decide) (by decide),regsB];rfl
      · exact (regU _).trans dest
      · simpa [regU,regs _ (by decide : Reg.x20≠.x21) (by decide),regsB,kept _ (by decide : Reg.x20∉_),e.x20]
      · rw [regU,regs _ (by decide) (by decide),regsB];exact (kept _ (by decide)).trans e.x23
      · rw [regU,regs _ (by decide) (by decide),regsB];rfl
      · rw [regU,regs _ (by decide) (by decide),regsB];exact (kept _ (by decide)).trans e.x25
      · rw [regU,regs _ (by decide) (by decide),regsB];exact (kept _ (by decide)).trans e.x26
      · rw [regU,regs _ (by decide) (by decide),regsB];exact (kept _ (by decide)).trans e.x27
      · exact (regU _).trans copy
    · rw [regU,regs _ (by decide) (by decide),regsB];rfl
  by_cases align : k%4=0
  · have zero:=alg.2 align
    obtain ⟨u,ru,iu,pu,nu⟩:=setup (d:=b) (by simpa [zero] using pb) mb (by simp [regsB,zero,copyDest,align,addr]) (by simp [regsB,work,align,x21]) (fun _ _ _=>rfl)
    exact ⟨a,u,_,by simpa [extraInit,align] using (ra.thenDo rb).thenDo ru,env,iu,pu,nu,fun w h=>frame w (Or.inr h)⟩
  · have nz:=mt alg.1 align
    obtain ⟨d,rd,pd,md,regsD⟩:=w64_nav_useScratch b (by simpa [nz] using pb)
    obtain ⟨u,ru,iu,pu,nu⟩:=setup pd (md.trans mb) (by simp [regsD,regsB,x21,copyDest,align]) (by simp [regsD,work,align,scratch,addr])
      (by intro r h l;simp [regsD,h.symm,l.symm])
    exact ⟨a,u,_,by simpa [extraInit,align] using ((ra.thenDo rb).thenDo rd).thenDo ru,env,iu,pu,nu,fun w h=>frame w (Or.inr h)⟩

theorem w64_walk_root {gs H k s} (e : CapEntry gs H k s) :
    let ns:=capFrontierNodes gs 1 8
    let cost:=walkCost gs 1 5 0
    ∃ ref t z,Run CommitGolfCandidate.W64.WriterImage.im s t (201+extraInit k+cost) (297+extraInit k+cost) ∧
    Inv H k ref z ns t ∧ t.pc=pc 707 ∧ (∀ w : Word,markBase+512≤w.toNat → ref.getMem w=s.getMem w) := by
  obtain ⟨ref,u,z,ru,env,iu,pu,nu,frame⟩:=w64_start e
  obtain ⟨t,rt,pt,it,_⟩:=w64_walk (w64_walk_api z env) 5 1 [] u (by decide) (by decide) (fun _=>e.marked)
    (by have:=limit_frontier gs;change 0+(capFrontierNodes gs 1 8).length≤256;omega) iu pu nu
  exact ⟨ref,t,z,ru.thenDo rt,by change Inv H k ref z ([]++capFrontierNodes gs 1 8) t at it;exact it,by simpa only [if_true] using pt,frame⟩

end CommitGolfCandidate.CapB

set_option Elab.async false

namespace CommitGolfCandidate.H21

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

open CommitGolfCandidate.Layout2 (pc byte addr pc_next proofBase)

open TwoPermutationPrototype.GroupedOpening (openingImage)

set_option maxHeartbeats 4000000

set_option maxRecDepth 20000

theorem w64_ow0 (q : Fin 4) : (CommitGolfCandidate.W64.WriterImage.im.code[12666+8*q.val]?).bind decodeInstruction=some (.base (.LBU .x6 .x29 0)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by have := q.isLt; omega) (by have := q.isLt; omega))).trans (ow0 q)

theorem w64_ow1 (q : Fin 4) : (CommitGolfCandidate.W64.WriterImage.im.code[12666+8*q.val+1]?).bind decodeInstruction=some (.base (.SB .x30 .x6 0)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by have := q.isLt; omega) (by have := q.isLt; omega))).trans (ow1 q)

theorem w64_ow2 (q : Fin 4) : (CommitGolfCandidate.W64.WriterImage.im.code[12666+8*q.val+2]?).bind decodeInstruction=some (.base (.LBU .x6 .x29 1)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by have := q.isLt; omega) (by have := q.isLt; omega))).trans (ow2 q)

theorem w64_ow3 (q : Fin 4) : (CommitGolfCandidate.W64.WriterImage.im.code[12666+8*q.val+3]?).bind decodeInstruction=some (.base (.SB .x30 .x6 1)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by have := q.isLt; omega) (by have := q.isLt; omega))).trans (ow3 q)

theorem w64_ow4 (q : Fin 4) : (CommitGolfCandidate.W64.WriterImage.im.code[12666+8*q.val+4]?).bind decodeInstruction=some (.base (.ADDI .x29 .x29 2)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by have := q.isLt; omega) (by have := q.isLt; omega))).trans (ow4 q)

theorem w64_ow5 (q : Fin 4) : (CommitGolfCandidate.W64.WriterImage.im.code[12666+8*q.val+5]?).bind decodeInstruction=some (.base (.ADDI .x31 .x31 1)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by have := q.isLt; omega) (by have := q.isLt; omega))).trans (ow5 q)

theorem w64_ow6 (q : Fin 4) : (CommitGolfCandidate.W64.WriterImage.im.code[12666+8*q.val+6]?).bind decodeInstruction=some (.base (.ADDI .x30 .x30 (incOf q.val))) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by have := q.isLt; omega) (by have := q.isLt; omega))).trans (ow6 q)

theorem w64_ow7 (q : Fin 4) (lt : q.val < 3) : (CommitGolfCandidate.W64.WriterImage.im.code[12666+8*q.val+7]?).bind decodeInstruction=some (.base (.BEQ .x31 .x7 (obrOf q.val))) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by have := q.isLt; omega) (by have := q.isLt; omega))).trans (ow7 q lt)

theorem w64_ow7' : (CommitGolfCandidate.W64.WriterImage.im.code[12697]?).bind decodeInstruction=some (.base (.BNE .x31 .x7 0x1f84)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans ow7'

theorem w64_oloop_step (s0 : MachineState) (n m j : Nat) (t : MachineState) (here : OLoop s0 n m j t)
    (lt : j < m) (count : s0.getReg .x7 = addr m) (small : m ≤ 128)
    (room' : 0 < m → holeBase m ≤ n) (fit : proofBase+n+2*m+2 ≤ MEMORY_BYTES) :
    ∃ u, (∀ b, RunsB CommitGolfCandidate.W64.WriterImage.im b t u 8 8) ∧ OLoop s0 n m (j+1) u := by
  have room := room' (by omega)
  let q : Fin 4 := ⟨j%4, Nat.mod_lt _ (by decide)⟩
  let w := 12666+8*q.val
  have roomJ : holeBase j+2 ≤ n := by
    have : holeBase j + 528 ≤ holeBase m := by unfold holeBase; omega
    omega
  have hw : t.pc = pc w := by rw [here.pcAt, if_neg (by omega)]
  have memFit : proofBase+n+2*m+2 < 2^64 := by unfold MEMORY_BYTES at fit; omega
  -- lbu x6, 0(x29)
  obtain ⟨a, ra, pa, ma, rA⟩ := atom_lbu CommitGolfCandidate.W64.WriterImage.im t w .x6 .x29 0 (proofBase+n+2*j) (by omega) hw (w64_ow0 q)
    (by rw [here.x29, se0, Layout2.addr_add, Nat.add_zero]) (by omega)
  -- sb x6, 0(x30)
  obtain ⟨b, rb, pb, mb, rB⟩ := atom_sb CommitGolfCandidate.W64.WriterImage.im a (w+1) .x30 .x6 0 (proofBase+holeBase j) (by omega) pa (w64_ow1 q)
    (by rw [rA, if_neg (by decide), here.x30, se0, Layout2.addr_add, Nat.add_zero]) (by omega)
  -- lbu x6, 1(x29)
  obtain ⟨c, rc, pc_, mc, rC⟩ := atom_lbu CommitGolfCandidate.W64.WriterImage.im b (w+2) .x6 .x29 1 (proofBase+n+2*j+1) (by omega) pb (w64_ow2 q)
    (by rw [rB, rA, if_neg (by decide), here.x29, se1, Layout2.addr_add]) (by omega)
  -- sb x6, 1(x30)
  obtain ⟨d, rd, pd, md, rD⟩ := atom_sb CommitGolfCandidate.W64.WriterImage.im c (w+3) .x30 .x6 1 (proofBase+holeBase j+1) (by omega) pc_ (w64_ow3 q)
    (by rw [rC, if_neg (by decide), rB, rA, if_neg (by decide), here.x30, se1, Layout2.addr_add]) (by omega)
  -- addi x29, x29, 2 ; addi x31, x31, 1 ; addi x30, x30, inc
  obtain ⟨f, rf, pf, mf, rF⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im d (w+4) (.ADDI .x29 .x29 2) .x29 (d.getReg .x29 + signExtend12 2)
    (by omega) pd (w64_ow4 q) rfl rfl rfl
  obtain ⟨g, rg, pg, mg, rG⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im f (w+5) (.ADDI .x31 .x31 1) .x31 (f.getReg .x31 + signExtend12 1)
    (by omega) pf (w64_ow5 q) rfl rfl rfl
  obtain ⟨h, rh, ph, mh, rH⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im g (w+6) (.ADDI .x30 .x30 (incOf q.val)) .x30
    (g.getReg .x30 + signExtend12 (incOf q.val)) (by omega) pg (w64_ow6 q) rfl rfl rfl
  have d29 : d.getReg .x29 = addr (proofBase+n+2*j) := by
    rw [rD, rC, if_neg (by decide), rB, rA, if_neg (by decide), here.x29]
  have f31 : f.getReg .x31 = addr j := by
    rw [rF, if_neg (by decide), rD, rC, if_neg (by decide), rB, rA, if_neg (by decide), here.x31]
  have g30 : g.getReg .x30 = addr (proofBase+holeBase j) := by
    rw [rG, if_neg (by decide), rF, if_neg (by decide), rD, rC, if_neg (by decide), rB, rA, if_neg (by decide),
      here.x30]
  have h29 : h.getReg .x29 = addr (proofBase+n+2*(j+1)) := by
    rw [rH, if_neg (by decide), rG, if_neg (by decide), rF, if_pos ⟨rfl, by decide⟩, d29, se2, Layout2.addr_add]
    all_goals (congr 1; try omega)
  have h31 : h.getReg .x31 = addr (j+1) := by
    rw [rH, if_neg (by decide), rG, if_pos ⟨rfl, by decide⟩, f31, se1, Layout2.addr_add]
  have h30 : h.getReg .x30 = addr (proofBase+holeBase (j+1)) := by
    rw [rH, if_pos ⟨rfl, by decide⟩, g30, se_inc, Layout2.addr_add, hole_step]
    congr 1
    have qv : q.val = j%4 := rfl
    split_ifs <;> omega
  have h7 : h.getReg .x7 = addr m := by
    rw [rH, if_neg (by decide), rG, if_neg (by decide), rF, if_neg (by decide), rD, rC, if_neg (by decide), rB,
      rA, if_neg (by decide), here.others _ (by decide) (by decide) (by decide) (by decide), count]
  have hOthers : ∀ r, r ≠ .x6 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → h.getReg r = s0.getReg r := by
    intro r a6 a29 a30 a31
    rw [rH, if_neg (by tauto), rG, if_neg (by tauto), rF, if_neg (by tauto), rD, rC, if_neg (by tauto), rB, rA,
      if_neg (by tauto), here.others r a6 a29 a30 a31]
  have hBytes : ∀ x, x < 2^64 → byte h x = omem (byte s0) n (j+1) x := by
    intro x hx
    have hm : h.mem = d.mem := by rw [mh, mg, mf]
    have he : byte h x = byte d x := by unfold byte MachineState.getByte MachineState.getMem; rw [hm]
    have byteA (y : Nat) : byte a y = byte t y := by unfold byte MachineState.getByte MachineState.getMem; rw [ma]
    have byteC (y : Nat) : byte c y = byte b y := by unfold byte MachineState.getByte MachineState.getMem; rw [mc]
    have v0 : (a.getReg .x6).truncate 8 = byte s0 (proofBase+n+2*j) := by
      rw [rA, if_pos ⟨rfl, by decide⟩, byte_trunc, here.bytes _ (by omega), omem_outside _ _ _ _ (by omega)]
    have v1 : (c.getReg .x6).truncate 8 = byte s0 (proofBase+n+2*j+1) := by
      rw [rC, if_pos ⟨rfl, by decide⟩, byte_trunc, mb _ (by omega), if_neg (by omega), byteA,
        here.bytes _ (by omega), omem_outside _ _ _ _ (by omega)]
    rw [he, md x hx, v1, byteC, mb x hx, v0, byteA, here.bytes x hx, omem_step _ _ _ _ roomJ]
    by_cases e1 : x = proofBase+holeBase j+1
    · rw [if_pos e1, if_neg (by omega), if_pos e1]
    · rw [if_neg e1, if_neg e1]
  -- the branch
  by_cases last : q.val = 3
  · have hw8 : h.pc = pc 12697 := by rw [ph]; show pc (12666+8*q.val+6+1) = _; rw [last]
    obtain ⟨u, ru, pu, mu, rU⟩ := atom_bne CommitGolfCandidate.W64.WriterImage.im h 12697 12666 .x31 .x7 0x1f84 (by omega) hw8 w64_ow7' obr_delta'
    refine ⟨u, fun bb => ((((((((ra bb).thenDo (rb bb)).thenDo (rc bb)).thenDo (rd bb)).thenDo (rf bb)).thenDo
      (rg bb)).thenDo (rh bb)).thenDo (ru bb)), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [pu, h31, h7]
      have qv : j%4 = 3 := last
      by_cases e1 : j+1 = m
      · rw [e1, if_pos rfl, if_pos rfl]
      · rw [if_neg ((Layout2.addr_ne (by omega) (by omega)).mpr e1), if_neg e1]
        congr 1; omega
    · rw [rU]; exact h29
    · rw [rU]; exact h30
    · rw [rU]; exact h31
    · intro r a6 a29 a30 a31; rw [rU]; exact hOthers r a6 a29 a30 a31
    · intro x hx; rw [show byte u x = byte h x by unfold byte MachineState.getByte MachineState.getMem; rw [mu]]
      exact hBytes x hx
  · have l3 : q.val < 3 := by have := q.isLt; omega
    obtain ⟨u, ru, pu, mu, rU⟩ := atom_beq CommitGolfCandidate.W64.WriterImage.im h (w+7) 12698 .x31 .x7 (obrOf q.val) (by omega) ph (w64_ow7 q l3)
      (obr_delta q l3)
    refine ⟨u, fun bb => ((((((((ra bb).thenDo (rb bb)).thenDo (rc bb)).thenDo (rd bb)).thenDo (rf bb)).thenDo
      (rg bb)).thenDo (rh bb)).thenDo (ru bb)), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [pu, h31, h7]
      have qv : q.val = j%4 := rfl
      by_cases e1 : j+1 = m
      · rw [e1, if_pos rfl, if_pos rfl]
      · rw [if_neg ((Layout2.addr_ne (by omega) (by omega)).mpr e1), if_neg e1]
        congr 1; omega
    · rw [rU]; exact h29
    · rw [rU]; exact h30
    · rw [rU]; exact h31
    · intro r a6 a29 a30 a31; rw [rU]; exact hOthers r a6 a29 a30 a31
    · intro x hx; rw [show byte u x = byte h x by unfold byte MachineState.getByte MachineState.getMem; rw [mu]]
      exact hBytes x hx

theorem w64_oloop_run (s0 : MachineState) (n m : Nat) (t0 : MachineState) (start : OLoop s0 n m 0 t0)
    (count : s0.getReg .x7 = addr m) (small : m ≤ 128) (room : 0 < m → holeBase m ≤ n)
    (fit : proofBase+n+2*m+2 ≤ MEMORY_BYTES) :
    ∃ t, (∀ b, RunsB CommitGolfCandidate.W64.WriterImage.im b t0 t (8*m) (8*m)) ∧ OLoop s0 n m m t := by
  have go : ∀ j, j ≤ m → ∃ t, (∀ b, RunsB CommitGolfCandidate.W64.WriterImage.im b t0 t (8*j) (8*j)) ∧ OLoop s0 n m j t := by
    intro j
    induction j with
    | zero => intro _; exact ⟨t0, fun b => by simpa using runsb_zero CommitGolfCandidate.W64.WriterImage.im b t0, start⟩
    | succ j ih =>
      intro le
      obtain ⟨t, rt, ht⟩ := ih (by omega)
      obtain ⟨u, ru, hu⟩ := w64_oloop_step s0 n m j t ht (by omega) count small room fit
      exact ⟨u, fun b => by simpa [Nat.mul_succ] using (rt b).thenDo (ru b), hu⟩
  exact go m le_rfl

end CommitGolfCandidate.H21


namespace CommitGolfCandidate.H21

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

open CommitGolfCandidate.Layout2 (pc byte addr pc_next proofBase)

open TwoPermutationPrototype.GroupedOpening (openingImage)

set_option maxHeartbeats 8000000

set_option maxRecDepth 20000

theorem w64_pw12329 : (CommitGolfCandidate.W64.WriterImage.im.code[12642]?).bind decodeInstruction=some (.base (.LUI .x6 1)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12329

theorem w64_pw12330 : (CommitGolfCandidate.W64.WriterImage.im.code[12643]?).bind decodeInstruction=some (.base (.ADDI .x6 .x6 0xedf)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12330

theorem w64_pw12331 : (CommitGolfCandidate.W64.WriterImage.im.code[12644]?).bind decodeInstruction=some (.base (.ADDI .x7 .x0 0)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12331

theorem w64_pw12332 : (CommitGolfCandidate.W64.WriterImage.im.code[12645]?).bind decodeInstruction=some (.base (.BLTU .x11 .x6 0x1c)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12332

theorem w64_pw12333 : (CommitGolfCandidate.W64.WriterImage.im.code[12646]?).bind decodeInstruction=some (.base (.SUB .x7 .x11 .x6)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12333

theorem w64_pw12334 : (CommitGolfCandidate.W64.WriterImage.im.code[12647]?).bind decodeInstruction=some (.base (.ADDI .x6 .x0 0x216)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12334

theorem w64_pw12335 : (CommitGolfCandidate.W64.WriterImage.im.code[12648]?).bind decodeInstruction=some (.base (.DIVU .x7 .x7 .x6)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12335

theorem w64_pw12336 : (CommitGolfCandidate.W64.WriterImage.im.code[12649]?).bind decodeInstruction=some (.base (.ADDI .x6 .x0 0x080)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12336

theorem w64_pw12337 : (CommitGolfCandidate.W64.WriterImage.im.code[12650]?).bind decodeInstruction=some (.base (.BGEU .x6 .x7 8)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12337

theorem w64_pw12338 : (CommitGolfCandidate.W64.WriterImage.im.code[12651]?).bind decodeInstruction=some (.base (.ADDI .x7 .x0 0x080)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12338

theorem w64_pw12339 : (CommitGolfCandidate.W64.WriterImage.im.code[12652]?).bind decodeInstruction=some (.base (.ADDI .x28 .x0 0x338)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12339

theorem w64_pw12340 : (CommitGolfCandidate.W64.WriterImage.im.code[12653]?).bind decodeInstruction=some (.base (.SLLI .x28 .x28 0x18)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12340

theorem w64_pw12341 : (CommitGolfCandidate.W64.WriterImage.im.code[12654]?).bind decodeInstruction=some (.base (.LUI .x29 1)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12341

theorem w64_pw12342 : (CommitGolfCandidate.W64.WriterImage.im.code[12655]?).bind decodeInstruction=some (.base (.ADDI .x29 .x29 0x060)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12342

theorem w64_pw12343 : (CommitGolfCandidate.W64.WriterImage.im.code[12656]?).bind decodeInstruction=some (.base (.ADD .x28 .x28 .x29)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12343

theorem w64_pw12344 : (CommitGolfCandidate.W64.WriterImage.im.code[12657]?).bind decodeInstruction=some (.base (.ADD .x29 .x28 .x11)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12344

theorem w64_pw12345 : (CommitGolfCandidate.W64.WriterImage.im.code[12658]?).bind decodeInstruction=some (.base (.SLLI .x30 .x7 1)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12345

theorem w64_pw12346 : (CommitGolfCandidate.W64.WriterImage.im.code[12659]?).bind decodeInstruction=some (.base (.SUB .x29 .x29 .x30)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12346

theorem w64_pw12347 : (CommitGolfCandidate.W64.WriterImage.im.code[12660]?).bind decodeInstruction=some (.base (.ADDI .x8 .x29 0)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12347

theorem w64_pw12348 : (CommitGolfCandidate.W64.WriterImage.im.code[12661]?).bind decodeInstruction=some (.base (.SUB .x11 .x11 .x30)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12348

theorem w64_pw12349 : (CommitGolfCandidate.W64.WriterImage.im.code[12662]?).bind decodeInstruction=some (.base (.ADDI .x11 .x11 1)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12349

theorem w64_pw12350 : (CommitGolfCandidate.W64.WriterImage.im.code[12663]?).bind decodeInstruction=some (.base (.ADDI .x30 .x28 0x02e)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12350

theorem w64_pw12351 : (CommitGolfCandidate.W64.WriterImage.im.code[12664]?).bind decodeInstruction=some (.base (.ADDI .x31 .x0 0)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12351

theorem w64_pw12352 : (CommitGolfCandidate.W64.WriterImage.im.code[12665]?).bind decodeInstruction=some (.base (.BEQ .x7 .x0 0x084)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12352

theorem w64_pw12385 : (CommitGolfCandidate.W64.WriterImage.im.code[12698]?).bind decodeInstruction=some (.base (.SB .x8 .x7 0)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12385

theorem w64_pw12386 : (CommitGolfCandidate.W64.WriterImage.im.code[12699]?).bind decodeInstruction=some (.base (.ADDI .x5 .x0 1)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12386

theorem w64_pw12387 : (CommitGolfCandidate.W64.WriterImage.im.code[12700]?).bind decodeInstruction=some (.base (.ADDI .x10 .x0 0)) := by
  exact (congrArg (fun x : Option (BitVec 32) => x.bind decodeInstruction) (CommitGolfCandidate.W64.WriterImage.word _ (by decide) (by decide))).trans pw12387

theorem w64_postpass (s : MachineState) (L : Nat) (here : s.pc = pc 12642) (len : s.getReg .x11 = addr L)
    (fitL : proofBase + L + 8 ≤ MEMORY_BYTES) :
    ∃ t steps c, (∀ surplus, execute CommitGolfCandidate.W64.WriterImage.im (steps+surplus) s true = pure ⟨.success, t, c, 0⟩) ∧
      steps ≤ 1100 ∧ c ≤ postCost L ∧ Squeezed s t L := by
  unfold postCost Squeezed
  have memB : proofBase+L+8 ≤ MEMORY_BYTES := fitL
  have pBig : proofBase + L + 8 < 2^64 := by unfold MEMORY_BYTES at fitL; omega
  have hcle := hole_count_le L
  have room0 := hole_count_room L
  -- 12642 lui x6, 1 ; 12643 addi x6, x6, -289 ; 12644 addi x7, x0, 0
  obtain ⟨a1, ra1, pa1, ma1, rA1⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im s 12642 (.LUI .x6 1) .x6
    (((1 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64) (by decide) here w64_pw12329 rfl rfl rfl
  obtain ⟨a2, ra2, pa2, ma2, rA2⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im a1 12643 (.ADDI .x6 .x6 0xedf) .x6
    (a1.getReg .x6 + signExtend12 0xedf) (by decide) pa1 w64_pw12330 rfl rfl rfl
  obtain ⟨a3, ra3, pa3, ma3, rA3⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im a2 12644 (.ADDI .x7 .x0 0) .x7
    (a2.getReg .x0 + signExtend12 0) (by decide) pa2 w64_pw12331 rfl rfl rfl
  have a3_6 : a3.getReg .x6 = addr 3807 := by
    rw [rA3, if_neg (by decide), rA2, if_pos ⟨rfl, by decide⟩, rA1, if_pos ⟨rfl, by decide⟩]; exact c3807
  have a3_11 : a3.getReg .x11 = addr L := by
    rw [rA3, if_neg (by decide), rA2, if_neg (by decide), rA1, if_neg (by decide), len]
  -- 12645 bltu x11, x6 -> M0
  obtain ⟨b1, rb1, pb1, mb1, rB1⟩ := atom_bltu CommitGolfCandidate.W64.WriterImage.im a3 12645 12652 .x11 .x6 _ (by decide) pa3 w64_pw12332 pd12332
  rw [a3_11, a3_6, toNat_addr _ (by omega), toNat_addr _ (by decide)] at pb1
  -- reach M0 (12652) with x7 = holeCount L, x11 = L, memory unchanged
  obtain ⟨m0, n0, c0, R0, pm0, x7m0, x11m0, keep0, mem0, n0le, c0le⟩ : ∃ m0 n0 c0,
      (∀ bb, RunsB CommitGolfCandidate.W64.WriterImage.im bb s m0 n0 c0) ∧ m0.pc = pc 12652 ∧ m0.getReg .x7 = addr (holeCount L) ∧
      m0.getReg .x11 = addr L ∧ (∀ r, r ≠ .x6 → r ≠ .x7 → m0.getReg r = s.getReg r) ∧ m0.mem = s.mem ∧
      n0 ≤ 10 ∧ c0 ≤ 13 - (if (L-3807)/534 ≤ 128 then 1 else 0) := by
    have frame3 : ∀ r, r ≠ .x6 → r ≠ .x7 → a3.getReg r = s.getReg r := by
      intro r h6 h7
      rw [rA3, if_neg (fun h => h7 h.1), rA2, if_neg (fun h => h6 h.1), rA1, if_neg (fun h => h6 h.1)]
    have mem3 : a3.mem = s.mem := by rw [ma3, ma2, ma1]
    by_cases short : L < 3807
    · rw [if_pos short] at pb1
      have hc : holeCount L = 0 := by unfold holeCount; rw [if_pos short]
      refine ⟨b1, _, _, fun bb => ((((ra1 bb).thenDo (ra2 bb)).thenDo (ra3 bb)).thenDo (rb1 bb)), pb1, ?_, ?_, ?_, ?_,
        by omega, ?_⟩
      · rw [rB1, rA3, if_pos ⟨rfl, by decide⟩, hc, x0z, se_00]
      · rw [rB1, a3_11]
      · intro r h6 h7; rw [rB1, frame3 r h6 h7]
      · rw [mb1, mem3]
      · simp only [instructionCycles]; split <;> omega
    · rw [if_neg short] at pb1
      obtain ⟨b2, rb2, pb2, mb2, rB2⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im b1 12646 (.SUB .x7 .x11 .x6) .x7
        (b1.getReg .x11 - b1.getReg .x6) (by decide) pb1 w64_pw12333 rfl rfl rfl
      obtain ⟨b3, rb3, pb3, mb3, rB3⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im b2 12647 (.ADDI .x6 .x0 0x216) .x6
        (b2.getReg .x0 + signExtend12 0x216) (by decide) pb2 w64_pw12334 rfl rfl rfl
      obtain ⟨b4, rb4, pb4, mb4, rB4⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im b3 12648 (.DIVU .x7 .x7 .x6) .x7
        (rv64_divu (b3.getReg .x7) (b3.getReg .x6)) (by decide) pb3 w64_pw12335 rfl rfl rfl
      obtain ⟨b5, rb5, pb5, mb5, rB5⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im b4 12649 (.ADDI .x6 .x0 0x080) .x6
        (b4.getReg .x0 + signExtend12 0x080) (by decide) pb4 w64_pw12336 rfl rfl rfl
      have b4_7 : b4.getReg .x7 = addr ((L-3807)/534) := by
        rw [rB4, if_pos ⟨rfl, by decide⟩, rB3, if_neg (by decide), rB3, if_pos ⟨rfl, by decide⟩, rB2, if_pos ⟨rfl, by decide⟩,
          rB1, rB1, a3_11, a3_6, addr_sub _ _ (by omega) (by omega), x0z, se_534, addr_divu _ _ (by decide) (by omega) (by decide)]
      have b5_7 : b5.getReg .x7 = addr ((L-3807)/534) := by rw [rB5, if_neg (by decide), b4_7]
      have b5_6 : b5.getReg .x6 = addr 128 := by rw [rB5, if_pos ⟨rfl, by decide⟩, x0z, se_128]
      obtain ⟨b6, rb6, pb6, mb6, rB6⟩ := atom_bgeu CommitGolfCandidate.W64.WriterImage.im b5 12650 12652 .x6 .x7 _ (by decide) pb5 w64_pw12337 pd12337
      rw [b5_6, b5_7, toNat_addr _ (by decide), toNat_addr _ (by omega)] at pb6
      have frame6 : ∀ r, r ≠ .x6 → r ≠ .x7 → b6.getReg r = s.getReg r := by
        intro r h6 h7
        rw [rB6, rB5, if_neg (fun h => h6 h.1), rB4, if_neg (fun h => h7 h.1), rB3, if_neg (fun h => h6 h.1), rB2,
          if_neg (fun h => h7 h.1), rB1, frame3 r h6 h7]
      have mem6 : b6.mem = s.mem := by rw [mb6, mb5, mb4, mb3, mb2, mb1, mem3]
      have b6_11 : b6.getReg .x11 = addr L := by rw [frame6 _ (by decide) (by decide), len]
      by_cases ovr : 128 < (L-3807)/534
      · rw [if_pos ovr] at pb6
        have hc : holeCount L = 128 := by unfold holeCount; rw [if_neg short]; omega
        obtain ⟨b7, rb7, pb7, mb7, rB7⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im b6 12651 (.ADDI .x7 .x0 0x080) .x7
          (b6.getReg .x0 + signExtend12 0x080) (by decide) pb6 w64_pw12338 rfl rfl rfl
        refine ⟨b7, _, _, fun bb => ((((((((((ra1 bb).thenDo (ra2 bb)).thenDo (ra3 bb)).thenDo (rb1 bb)).thenDo (rb2 bb)).thenDo
          (rb3 bb)).thenDo (rb4 bb)).thenDo (rb5 bb)).thenDo (rb6 bb)).thenDo (rb7 bb)), pb7, ?_, ?_, ?_, ?_, by omega, ?_⟩
        · rw [rB7, if_pos ⟨rfl, by decide⟩, hc, x0z, se_128]
        · rw [rB7, if_neg (by decide), b6_11]
        · intro r h6 h7; rw [rB7, if_neg (fun h => h7 h.1), frame6 r h6 h7]
        · rw [mb7, mem6]
        · rw [if_neg (by omega)]; simp only [instructionCycles]; omega
      · rw [if_neg ovr] at pb6
        have hc : holeCount L = (L-3807)/534 := by unfold holeCount; rw [if_neg short]; omega
        refine ⟨b6, _, _, fun bb => (((((((((ra1 bb).thenDo (ra2 bb)).thenDo (ra3 bb)).thenDo (rb1 bb)).thenDo (rb2 bb)).thenDo
          (rb3 bb)).thenDo (rb4 bb)).thenDo (rb5 bb)).thenDo (rb6 bb)), pb6, ?_, b6_11, frame6, mem6, by omega, ?_⟩
        · rw [rB6, b5_7, hc]
        · rw [if_pos (by omega)]; simp only [instructionCycles]; omega
  -- M0: 12339..12351, then 12665 beq x7, x0 -> DONE
  have hcRoom : 0 < holeCount L → 534*holeCount L + 3807 ≤ L := by
    intro h
    by_cases hs : L < 3807
    · simp [holeCount, hs] at h
    · unfold holeCount at h ⊢; rw [if_neg hs] at h ⊢; omega
  have m0B : ∀ q, byte m0 q = byte s q := fun q => byte_of_mem mem0 q
  obtain ⟨e1, re1, pe1, me1, rE1⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im m0 12652 (.ADDI .x28 .x0 0x338) .x28
    (m0.getReg .x0 + signExtend12 0x338) (by decide) pm0 w64_pw12339 rfl rfl rfl
  obtain ⟨e2, re2, pe2, me2, rE2⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im e1 12653 (.SLLI .x28 .x28 0x18) .x28
    (e1.getReg .x28 <<< (0x18 : BitVec 6).toNat) (by decide) pe1 w64_pw12340 rfl rfl rfl
  obtain ⟨e3, re3, pe3, me3, rE3⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im e2 12654 (.LUI .x29 1) .x29
    (((1 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64) (by decide) pe2 w64_pw12341 rfl rfl rfl
  obtain ⟨e4, re4, pe4, me4, rE4⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im e3 12655 (.ADDI .x29 .x29 0x060) .x29
    (e3.getReg .x29 + signExtend12 0x060) (by decide) pe3 w64_pw12342 rfl rfl rfl
  obtain ⟨e5, re5, pe5, me5, rE5⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im e4 12656 (.ADD .x28 .x28 .x29) .x28
    (e4.getReg .x28 + e4.getReg .x29) (by decide) pe4 w64_pw12343 rfl rfl rfl
  obtain ⟨e6, re6, pe6, me6, rE6⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im e5 12657 (.ADD .x29 .x28 .x11) .x29
    (e5.getReg .x28 + e5.getReg .x11) (by decide) pe5 w64_pw12344 rfl rfl rfl
  obtain ⟨e7, re7, pe7, me7, rE7⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im e6 12658 (.SLLI .x30 .x7 1) .x30
    (e6.getReg .x7 <<< (1 : BitVec 6).toNat) (by decide) pe6 w64_pw12345 rfl rfl rfl
  obtain ⟨e8, re8, pe8, me8, rE8⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im e7 12659 (.SUB .x29 .x29 .x30) .x29
    (e7.getReg .x29 - e7.getReg .x30) (by decide) pe7 w64_pw12346 rfl rfl rfl
  obtain ⟨e9, re9, pe9, me9, rE9⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im e8 12660 (.ADDI .x8 .x29 0) .x8
    (e8.getReg .x29 + signExtend12 0) (by decide) pe8 w64_pw12347 rfl rfl rfl
  obtain ⟨e10, re10, pe10, me10, rE10⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im e9 12661 (.SUB .x11 .x11 .x30) .x11
    (e9.getReg .x11 - e9.getReg .x30) (by decide) pe9 w64_pw12348 rfl rfl rfl
  obtain ⟨e11, re11, pe11, me11, rE11⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im e10 12662 (.ADDI .x11 .x11 1) .x11
    (e10.getReg .x11 + signExtend12 1) (by decide) pe10 w64_pw12349 rfl rfl rfl
  obtain ⟨e12, re12, pe12, me12, rE12⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im e11 12663 (.ADDI .x30 .x28 0x02e) .x30
    (e11.getReg .x28 + signExtend12 0x02e) (by decide) pe11 w64_pw12350 rfl rfl rfl
  obtain ⟨e13, re13, pe13, me13, rE13⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im e12 12664 (.ADDI .x31 .x0 0) .x31
    (e12.getReg .x0 + signExtend12 0) (by decide) pe12 w64_pw12351 rfl rfl rfl
  obtain ⟨u0, ru0, pu0, mu0, rU0⟩ := atom_beq CommitGolfCandidate.W64.WriterImage.im e13 12665 12698 .x7 .x0 _ (by decide) pe13 w64_pw12352 pd12352
  have regs : ∀ r, u0.getReg r = e13.getReg r := rU0
  have e5_28 : e5.getReg .x28 = addr proofBase := by
    simp (config := {decide := true}) only [rE5, rE4, rE3, rE2, rE1, ite_true, ite_false, x0z]; try exact cPB
  have e6_7 : e6.getReg .x7 = addr (holeCount L) := by
    simp (config := {decide := true}) only [rE6, rE5, rE4, rE3, rE2, rE1, ite_true, ite_false]; exact x7m0
  have e6_11 : e6.getReg .x11 = addr L := by
    simp (config := {decide := true}) only [rE6, rE5, rE4, rE3, rE2, rE1, ite_true, ite_false]; exact x11m0
  have e7_30 : e7.getReg .x30 = addr (holeCount L * 2) := by
    rw [rE7, if_pos ⟨rfl, by decide⟩, e6_7, shl_one]
  have e7_29 : e7.getReg .x29 = addr (proofBase + L) := by
    rw [rE7, if_neg (by decide), rE6, if_pos ⟨rfl, by decide⟩, e5_28, rE5, if_neg (by decide), rE4, if_neg (by decide),
      rE3, if_neg (by decide), rE2, if_neg (by decide), rE1, if_neg (by decide), x11m0, Layout2.addr_add]
  have e8_29 : e8.getReg .x29 = addr (proofBase + (L - 2*holeCount L)) := by
    rw [rE8, if_pos ⟨rfl, by decide⟩, e7_29, e7_30, addr_sub _ _ (by omega) (by omega)]
    congr 1; omega
  have u0_8 : u0.getReg .x8 = addr (proofBase + (L - 2*holeCount L)) := by
    rw [regs]; simp (config := {decide := true}) only [rE13, rE12, rE11, rE10, rE9, ite_true, ite_false]
    rw [e8_29, se0, Layout2.addr_add, Nat.add_zero]
  have u0_11 : u0.getReg .x11 = addr (L - 2*holeCount L + 1) := by
    rw [regs]; simp (config := {decide := true}) only [rE13, rE12, rE11, rE10, rE9, rE8, ite_true, ite_false]
    rw [e7_30, rE7, if_neg (by decide), e6_11, addr_sub _ _ (by omega) (by omega), se1, Layout2.addr_add]
    congr 1; omega
  have u0_7 : u0.getReg .x7 = addr (holeCount L) := by
    rw [regs]; simp (config := {decide := true}) only [rE13, rE12, rE11, rE10, rE9, rE8, rE7, ite_true, ite_false]; exact e6_7
  have u0_29 : u0.getReg .x29 = addr (proofBase + (L - 2*holeCount L) + 2*0) := by
    rw [regs]; simp (config := {decide := true}) only [rE13, rE12, rE11, rE10, rE9, ite_true, ite_false]; exact e8_29
  have u0_30 : u0.getReg .x30 = addr (proofBase + holeBase 0) := by
    rw [regs]; simp (config := {decide := true}) only [rE13, rE12, ite_true, ite_false]
    rw [rE11, if_neg (by decide), rE10, if_neg (by decide), rE9, if_neg (by decide), rE8, if_neg (by decide),
      rE7, if_neg (by decide), rE6, if_neg (by decide), e5_28, se_46, Layout2.addr_add]
    rfl
  have u0_31 : u0.getReg .x31 = addr 0 := by
    rw [regs]; simp (config := {decide := true}) only [rE13, ite_true, ite_false]; rw [x0z, se_00]
  have u0B : ∀ q, byte u0 q = byte s q := by
    intro q
    rw [byte_of_mem mu0, byte_of_mem me13, byte_of_mem me12, byte_of_mem me11, byte_of_mem me10, byte_of_mem me9,
      byte_of_mem me8, byte_of_mem me7, byte_of_mem me6, byte_of_mem me5, byte_of_mem me4, byte_of_mem me3,
      byte_of_mem me2, byte_of_mem me1, m0B]
  have mz : (u0.pc = if 0 = holeCount L then pc 12698 else pc (12666 + 8*(0%4))) := by
    rw [pu0, show e13.getReg .x7 = addr (holeCount L) by rw [← regs]; exact u0_7, x0z]
    by_cases m0' : holeCount L = 0
    · rw [m0', if_pos (show addr 0 = (0 : Word) from rfl), if_pos rfl]
    · rw [if_neg (fun h => m0' ((addr_eq_zero _ (by omega)).mp h)), if_neg (Ne.symm m0')]
  have start : OLoop u0 (L - 2*holeCount L) (holeCount L) 0 u0 :=
    ⟨mz, u0_29, u0_30, u0_31, fun _ _ _ _ _ => rfl, fun q _ => (omem_zero _ _ _).symm⟩
  obtain ⟨v, rv, hv⟩ := w64_oloop_run u0 (L - 2*holeCount L) (holeCount L) u0 start u0_7 hcle
    (fun h => by have := hcRoom h; unfold holeBase; omega) (by omega)
  have pv : v.pc = pc 12698 := by rw [hv.pcAt, if_pos rfl]
  -- DONE: 12698 sb x7, 0(x8) ; 12699 addi x5, x0, 1 ; 12700 addi x10, x0, 0 ; 12701 ecall
  have v8 : v.getReg .x8 = addr (proofBase + (L - 2*holeCount L)) := by
    rw [hv.others _ (by decide) (by decide) (by decide) (by decide), u0_8]
  have v7 : v.getReg .x7 = addr (holeCount L) := by
    rw [hv.others _ (by decide) (by decide) (by decide) (by decide), u0_7]
  have v11 : v.getReg .x11 = addr (L - 2*holeCount L + 1) := by
    rw [hv.others _ (by decide) (by decide) (by decide) (by decide), u0_11]
  obtain ⟨f1, rf1, pf1, mf1, rF1⟩ := atom_sb CommitGolfCandidate.W64.WriterImage.im v 12698 .x8 .x7 0 (proofBase + (L - 2*holeCount L)) (by decide)
    pv w64_pw12385 (by rw [v8, se0, Layout2.addr_add, Nat.add_zero]) (by omega)
  obtain ⟨f2, rf2, pf2, mf2, rF2⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im f1 12699 (.ADDI .x5 .x0 1) .x5
    (f1.getReg .x0 + signExtend12 1) (by decide) pf1 w64_pw12386 rfl rfl rfl
  obtain ⟨f3, rf3, pf3, mf3, rF3⟩ := atom_reg CommitGolfCandidate.W64.WriterImage.im f2 12700 (.ADDI .x10 .x0 0) .x10
    (f2.getReg .x0 + signExtend12 0) (by decide) pf2 w64_pw12387 rfl rfl rfl
  have x5 : f3.getReg .x5 = 1#64 := by
    rw [rF3, if_neg (by decide), rF2, if_pos ⟨rfl, by decide⟩, x0z]; decide
  have x10 : f3.getReg .x10 = 0#64 := by
    rw [rF3, if_pos ⟨rfl, by decide⟩, x0z]; decide
  have halt : ∀ surplus, execute CommitGolfCandidate.W64.WriterImage.im (1+surplus) f3 true = pure ⟨.success, f3, 1, 0⟩ := by
    have fetch := wide_image_fetch CommitGolfCandidate.W64.WriterImage.im f3 12701 Instr.ECALL (by decide) pf3 (by rfl)
    intro fuel; rw [Nat.add_comm 1, execute, fetch]; simp [x5, x10]
  obtain ⟨N, C, R, hN, hC⟩ : ∃ N C, (∀ bb, RunsB CommitGolfCandidate.W64.WriterImage.im bb s f3 N C) ∧ N = n0+17+8*holeCount L ∧
      C = c0+17+8*holeCount L := by
    refine ⟨_, _, fun bb => ((R0 bb).thenDo (re1 bb) |>.thenDo (re2 bb) |>.thenDo (re3 bb) |>.thenDo (re4 bb)
      |>.thenDo (re5 bb) |>.thenDo (re6 bb) |>.thenDo (re7 bb) |>.thenDo (re8 bb) |>.thenDo (re9 bb) |>.thenDo (re10 bb)
      |>.thenDo (re11 bb) |>.thenDo (re12 bb) |>.thenDo (re13 bb) |>.thenDo (ru0 bb) |>.thenDo (rv bb) |>.thenDo (rf1 bb)
      |>.thenDo (rf2 bb) |>.thenDo (rf3 bb)), ?_, ?_⟩
    · omega
    · simp only [instructionCycles]; omega
  have δle : (if (L-3807)/534 ≤ 128 then 1 else 0) ≤ 1 := by split <;> omega
  generalize (if (L-3807)/534 ≤ 128 then 1 else 0) = δ at *
  refine ⟨f3, N+1, C+1, ?_, by omega, by omega, ?_, ?_⟩
  · intro surplus
    rw [show N+1+surplus = N+(1+surplus) by omega, R true, halt]
    simp [Execution.charge]
  · rw [rF3, if_neg (by decide), rF2, if_neg (by decide), rF1, v11]
  · intro q hq
    rw [byte_of_mem mf3, byte_of_mem mf2, mf1 q hq, v7, trunc_addr, hv.bytes q hq, omem_congr u0B]

theorem w64_omem_miss (base : Nat → Byte) (n m a : Nat) (h : ∀ u, holeOf a = some u → ¬ u < 2*m) :
    omem base n m (proofBase + a) = base (proofBase + a) := by
  unfold omem
  have e : proofBase + a - proofBase = a := Nat.add_sub_cancel_left _ _
  have nh : holeHit m (proofBase + a - proofBase) = false := by
    rw [e]; unfold holeHit
    cases ho : holeOf a with
    | none => rfl
    | some u => simp only [decide_eq_false_iff_not]; exact h u ho
  rw [if_neg (fun x => by rw [nh] at x; exact Bool.false_ne_true x.2.2)]

/-- The opener's proof after the w64_postpass is `squeeze` of the proof before it. -/

theorem w64_squeezed_read (s t : MachineState) (L : Nat) (sq : Squeezed s t L) (fit : proofBase+L+8 < 2^64) :
    (List.range (L - 2*holeCount L + 1)).map (fun j => t.getByte (BitVec.ofNat 64 (proofBase + j))) =
      squeeze ((List.range L).map (fun j => s.getByte (BitVec.ofNat 64 (proofBase + j)))) := by
  let P := (List.range L).map (fun j => s.getByte (BitVec.ofNat 64 (proofBase + j)))
  have pl : P.length = L := by simp [P]
  have room := hole_count_room L
  apply list_ext_at
  · rw [squeeze_length, pl]; simp
  · intro a ha
    simp only [List.length_map, List.length_range] at ha
    rw [at_read t _ a ha, sq.2 _ (by omega)]
    by_cases last : a = L - 2*holeCount L
    · rw [if_pos (by omega)]
      have := at_squeeze_last P
      rw [pl] at this
      rw [last, this]
    · rw [if_neg (by omega)]
      have body := at_squeeze_body P a (by rw [pl]; omega)
      rw [pl] at body
      change _ = at' (squeeze P) a
      rw [body]
      cases ho : holeOf a with
      | none =>
        rw [sq_none _ _ _ _ ho, w64_omem_miss _ _ _ _ (fun u h => by rw [ho] at h; cases h), at_read s _ _ (by omega)]
      | some u =>
        by_cases lt : u < 2*holeCount L
        · rw [sq_lt _ _ _ _ _ ho lt, omem_hit _ _ _ _ _ (by omega) ho lt, at_read s _ _ (by omega), Nat.add_assoc]
        · rw [sq_ge _ _ _ _ _ ho lt, w64_omem_miss _ _ _ _ (fun u' h => by rw [ho] at h; cases h; exact lt),
            at_read s _ _ (by omega)]

end CommitGolfCandidate.H21


namespace CommitGolfCandidate.CapB

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp Layout2Helpers

open TwoPermutationPrototype.GroupedOpening (openingImage bytesAt capOffset)

open TwoPermutationPrototype.GroupedOpening.CapB (handlers flushPrice flushBytes)

open TwoPermutationPrototype.Sampling

set_option maxRecDepth 12000

set_option maxHeartbeats 1800000

theorem w64_afterCopy (s : MachineState) (k : Nat) (xs : List Byte) (ref : MachineState)
    (here : s.pc=pc 6662) (dest : s.getReg .x21=addr (work k+xs.length))
    (copy : s.getReg .x14=addr (copyDest k)) (bytes : WritesList ref s (work k) xs)
    (fit : k≤16777216) (len : xs.length≤8192) :
    ∃ t, Run CommitGolfCandidate.W64.WriterImage.im s t (1+copyCost k xs.length) (1+copyCost k xs.length) ∧
    t.pc=pc 6671 ∧ t.getReg .x21=addr (capStart k+xs.length) ∧ t.getReg .x20=s.getReg .x20 ∧
    (∀ i,i<xs.length → gbyte t (capStart k+i)=xs[i]?.getD 0) ∧
    (∀ q,proofBase≤q → q<capStart k → gbyte t q=gbyte ref q) ∧
    t.getReg .x14=(if k%4=0 then 0#64 else addr (capStart k+xs.length)) := by
  have space : capStart k+8192≤MEMORY_BYTES := by unfold capStart proofBase MEMORY_BYTES;omega
  have geo : scratch+8192≤proofBase := by decide
  obtain ⟨a,ra,pa,ma,rA⟩:=w64_nav_copyTest s here
  have ba:=bytes.move (s':=ref) rfl ma
  by_cases align : k%4=0
  · have b : WritesList ref a (capStart k) xs := by simpa only [WritesList,work,if_pos align] using ba
    refine ⟨a,by simpa [copyCost,align] using ra,by simpa [copy,copyDest,align,addr] using pa,by simpa [rA,work,align] using (rA .x21).trans dest,rA _,?_,?_,?_⟩
    · intro j h;exact b.atIndex _ h (by omega)
    · intro q h h';exact b.outside _ (by omega) (Or.inl h')
    · rw [if_pos align,rA,copy];simp [copyDest,align,addr]
  · have nonzero : addr (capStart k)≠0#64 := by
      change addr (capStart k)≠addr 0;rw [ne_eq,addr_inj (by unfold MEMORY_BYTES at space;omega) (by decide)];unfold capStart proofBase;omega
    have b : WritesList ref a scratch xs := by simpa only [WritesList,work,if_neg align] using ba
    obtain ⟨t,rt,pt,dt,ot,bt,xt⟩:=w64_scratchCopy a (capStart k) xs.length (by change scratch+xs.length≤_ ∧ _;constructor <;> first | omega | (unfold capStart;omega))
      (by simpa [copy,copyDest,align,nonzero] using pa)
      (by simp [rA,copy,copyDest,align]) (by simpa [rA,work,align,scratch] using (rA .x21).trans dest)
    refine ⟨t,by simpa [copyCost,align] using ra.thenDo rt,pt,dt,ot.trans (rA _),?_,?_,?_⟩
    · intro i small;exact (bt.atIndex i small (by omega)).trans (b.atIndex i small (by unfold scratch MEMORY_BYTES;omega))
    · intro q above below;exact (bt.outside _ (by omega) (Or.inl below)).trans (b.outside _ (by omega) (Or.inr (by omega)))
    · rw [if_neg align];exact xt

theorem w64_return_guard (s : MachineState) (B n k : Nat) (here : s.pc=pc 6671) (dest : s.getReg .x21=addr (B+n))
    (out : s.getReg .x20=addr proofBase) (base : B=capStart k) (room : B+n+8≤MEMORY_BYTES)
    (copy : s.getReg .x14=(if k%4=0 then 0#64 else addr (B+n))) :
    ∃ pre final steps cg cp, cg≤8 ∧ steps≤1108 ∧ cp≤H21.postCost ((pre.getReg .x11).toNat) ∧
      (∀ surplus,execute CommitGolfCandidate.W64.WriterImage.im (steps+surplus) s true=pure ⟨.success,final,cg+cp,0⟩) ∧
      (pre.getReg .x11).toNat=534*k+n-(if k%4=0 ∧ 534*k+n=72160 then 1 else 0) ∧ pre.mem=s.mem ∧
      H21.Squeezed pre final ((pre.getReg .x11).toNat) := by
  obtain ⟨a,ra,pa,ma,rA⟩:=w64_nav_haltJump s here
  obtain ⟨t,run,pt,len,mt⟩:=w64_guard_run a pa
  have g:=guard_cost_le a
  have small : 534*k+n<2^64 := by subst base;unfold capStart MEMORY_BYTES at *;omega
  have diff : a.getReg .x21-a.getReg .x20=addr (534*k+n) := by
    rw [rA,rA,dest,out,base];change addr ((proofBase+534*k)+n)-addr proofBase=_
    rw [show proofBase+534*k+n=(534*k+n)+proofBase by omega,←add_addr,BitVec.add_sub_cancel]
  have nz : addr (B+n)≠0#64 := by
    change addr (B+n)≠addr 0;rw [ne_eq,addr_inj (by subst base;unfold capStart MEMORY_BYTES at *;omega) (by decide)]
    subst base;unfold capStart proofBase;omega
  have dropEq : dropsByte a ↔ (k%4=0 ∧ 534*k+n=72160) := by
    unfold dropsByte;rw [rA .x14,copy,diff]
    constructor
    · rintro ⟨h1,h2⟩
      by_cases al : k%4=0
      · refine ⟨al,?_⟩
        have := congrArg BitVec.toNat h2
        rwa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,show (72160#64 : Word).toNat=72160 from rfl] at this
      · rw [if_neg al] at h1;exact absurd h1 nz
    · rintro ⟨al,e⟩;rw [if_pos al,e];exact ⟨rfl,rfl⟩
  have lenEq : (t.getReg .x11).toNat=534*k+n-(if k%4=0 ∧ 534*k+n=72160 then 1 else 0) := by
    rw [len];by_cases d : dropsByte a
    · have both:=dropEq.mp d
      rw [if_pos d,if_pos both,diff,both.2];decide
    · rw [if_neg d,if_neg (fun h=>d (dropEq.mpr h)),diff,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small];simp
  have lt : (t.getReg .x11).toNat ≤ 534*k+n := by rw [lenEq];omega
  have x11 : t.getReg .x11=Layout2.addr ((t.getReg .x11).toNat) := by
    apply BitVec.eq_of_toNat_eq;simp only [Layout2.addr,BitVec.toNat_ofNat];omega
  have fitL : Layout2.proofBase+(t.getReg .x11).toNat+8≤MEMORY_BYTES := by
    subst base;unfold capStart at room;change proofBase+_+8≤_;omega
  obtain ⟨f,ps,cp,ran,psb,cpb,sq⟩:=H21.w64_postpass t _ pt x11 fitL
  have run2:=ra.thenDo run
  refine ⟨t,f,(1+guardCost a)+ps,1+guardCost a,cp,by omega,by omega,cpb,?_,lenEq,mt.trans ma,sq⟩
  intro surplus
  rw [Nat.add_assoc,run2,ran];simp [Execution.charge]

/-- Cap execution on every admitted nonempty record pass, including arbitrary trapdoor padding. -/

theorem w64_cap_stage {gs H k s} (e : CapEntry gs H k s) :
    let ns:=capFrontierNodes gs 1 8
    let ds:=ns.map H
    ∃ t final steps cycles, steps≤70000 ∧ (k=128 → cycles≤4432) ∧
      (∀ surplus,execute CommitGolfCandidate.W64.WriterImage.im (steps+surplus) s true=pure ⟨.success,final,cycles,0⟩) ∧
      H21.Squeezed t final ((t.getReg .x11).toNat) ∧
      (t.getReg .x11).toNat=534*k+capOffset ns.length-(if k=128 ∧ ns.length=128 then 1 else 0) ∧
      (∀ q,proofBase≤q → q<capStart k → gbyte t q=gbyte s q) ∧
      bytesAt t (capStart k) (capOffset ns.length)=capRaw ds := by
  let ns:=capFrontierNodes gs 1 8;let f:=ns.length;let ds:=ns.map H
  have hf : f≤128 := limit_frontier gs
  have geometry:=work_geo k e.count
  obtain ⟨ref,w,z,runW,iw,pw,frame⟩:=w64_walk_root e
  let st:=stream z ds
  let B:=work k+8*st.out.length
  have count : ds.length=f := by simp [ds,f]
  have sz := stream_size z ds
  change 8*st.out.length=Layout2.Cap.body ds.length at sz;rw [count] at sz
  have room : B+8≤MEMORY_BYTES := by dsimp [B];unfold Layout2.Cap.body at sz;omega
  obtain ⟨u,ru,pu,du,ou,cu,tail⟩:=w64_flush f B w st.carry pw iw.phase iw.first iw.dest iw.acc (by dsimp [B];omega) room
  have bodyWrite:=iw.data.bytes geometry.1 (by change work k+8*st.out.length≤_;dsimp [B] at room;omega)
  have blen:=flatWordLength st.out
  have tail' : WritesList w u (work k+(st.out.flatMap wordBytes).length) ((wordBytes st.carry).take (flushBytes (ds.length%32))) := by simpa only [blen,count] using tail
  have bytes : WritesList ref u (work k) (capRaw ds) := by rw [←capRaw_seed z];exact joinWrites bodyWrite tail'
  have xslen : (capRaw ds).length=Layout2.Cap.size f := by rw [capRaw_length,count]
  have lens : 8*st.out.length+flushBytes (f%32)=(capRaw ds).length := by
    rw [←capRaw_seed z];unfold capBytes;simp only [List.length_append,flatWordLength,List.length_take,wordBytes,List.length_ofFn,count]
    rw [Nat.min_eq_left (flush_range ⟨f%32,by omega⟩).1]
  have rawSmall : (capRaw ds).length≤8192 := by rw [xslen];unfold Layout2.Cap.size;omega
  obtain ⟨a,ra,pa,da,oa,out,kept,xa⟩:=w64_afterCopy u k (capRaw ds) ref pu
    (by rw [du,←lens];change addr ((work k+8*st.out.length)+_)=_;rw [Nat.add_assoc]) (cu.trans iw.copy) bytes e.count rawSmall
  have endRoom : capStart k+(capRaw ds).length+8≤MEMORY_BYTES := by have:=e.count;unfold capStart proofBase MEMORY_BYTES;omega
  obtain ⟨t,fin,ps,cg,cp,cgle,psle,cple,halt,len,mem,sq⟩:=w64_return_guard a (capStart k) (capRaw ds).length k pa da ((oa.trans ou).trans iw.output) rfl endRoom xa
  have cn : capOffset f=(capRaw ds).length := by rw [xslen];unfold capOffset Layout2.Cap.size;omega
  let cost:=walkCost gs 1 5 0
  let pre:=((297+extraInit k+cost)+(2+flushPrice f))+(1+copyCost k (capRaw ds).length)
  let step:=((201+extraInit k+cost)+(2+flushPrice f))+(1+copyCost k (capRaw ds).length)
  have billEq : pre+5=bill gs k := by
    unfold pre bill TwoPermutationPrototype.GroupedOpening.CapB.price extraInit copyCost cost walkCost
    change ((297+(if k%4=0 then 0 else 2)+(TwoPermutationPrototype.GroupedOpening.CapB.control gs 1 5+(handlers (0+f)-handlers 0)))+(2+flushPrice f))+(1+(if k%4=0 then 0 else 3+5*(capRaw ds).length))+5=297+_+handlers f+1+7+flushPrice f+_
    rw [xslen];simp only [handlers,Nat.zero_add,Nat.sub_zero];dsimp only [f,ns];split_ifs <;> omega
  have joint : Run CommitGolfCandidate.W64.WriterImage.im s a step pre := (runW.thenDo ru).thenDo ra
  have lenF : (t.getReg .x11).toNat=534*k+capOffset f-(if k=128 ∧ f=128 then 1 else 0) := by
    rw [cn,len,←cn];simp only [drop_iff k f hf]
  refine ⟨t,fin,step+ps,pre+(cg+cp),?_,?_,?_,sq,?_,?_,?_⟩
  · have:=bill_fit gs k;dsimp only [step,pre] at *;omega
  · rintro rfl;have sc:=TwoPermutationPrototype.GroupedOpening.CapB.scored gs hf;unfold bill at billEq
    have pc := post_cost_128 (t.getReg .x11).toNat (by rw [lenF];unfold capOffset;split_ifs <;> omega)
    omega
  · intro surplus;rw [Nat.add_assoc,joint,halt];simp [Execution.charge]
  · exact lenF
  · intro q above below
    have qfit : q<2^64 := by unfold MEMORY_BYTES at endRoom;omega
    have key:=frame (alignToDword (addr q)) (by rw [align_nat _ qfit];unfold markBase proofBase at *;omega)
    exact (show gbyte t q=gbyte a q by simp only [gbyte,MachineState.getByte,MachineState.getMem,mem]).trans
      ((kept _ above below).trans (congrArg (fun x=>extractByte x (byteOffset (addr q))) key))
  · rw [cn];apply List.ext_getElem (by simp [bytesAt,ds,ns]);intro i hi hj
    simp only [bytesAt,List.getElem_map,List.getElem_range]
    have get:=out i hj;rw [List.getElem?_eq_getElem hj,Option.getD_some] at get
    simpa only [gbyte,MachineState.getByte,MachineState.getMem,mem] using get

end CommitGolfCandidate.CapB


namespace TwoPermutationPrototype.GroupedOpening

open CommitGolf CommitGolf.Riscv CommitGolfCandidate TwoPermutationPrototype.Sampling
  RiscvZkvm.Rv64 OracleComp

open Opening (CapSpan markBase cap_span_is_leaf cap_span_node
  cap_span_is_internal nat_address_injective)

attribute [local simp] at_parity_test at_parent_step

attribute [local simp] Opening.getReg_setReg Opening.getReg_setMem

def w64_RunsOpeningBlock (before after : MachineState) (cycles : Nat) : Prop :=
  ∀ fuel allowCoins, execute CommitGolfCandidate.W64.WriterImage.im (cycles + fuel) before allowCoins =
    (do let result ← execute CommitGolfCandidate.W64.WriterImage.im fuel after allowCoins
        return result.charge cycles 0)

attribute [local irreducible] execute

end TwoPermutationPrototype.GroupedOpening

set_option Elab.async false

namespace TwoPermutationPrototype.GroupedOpening

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate

set_option maxRecDepth 16000

set_option maxHeartbeats 1600000

/-- `packed_fetch_all` for every row of the image below word 6144 (the V2a pass phases sit at 3078..3387). -/
theorem w64_packed_fetch_far (state : MachineState) (index : Nat) (instruction : Instr)
    (bounded : index < 6144) (pc : state.pc = BitVec.ofNat 64 (4096+4*index))
    (decoded : (CommitGolfCandidate.W64.WriterImage.im.code[index]?).bind Opening.decodeBase = some instruction) :
    fetch CommitGolfCandidate.W64.WriterImage.im state = some (.base instruction) := by
  have current : state.pc.toNat = 4096+4*index := by
    rw [pc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    omega
  rw [fetch, current, ite_eq_left (by omega), show (4096+4*index-4096)/4=index by omega]
  cases code : CommitGolfCandidate.W64.WriterImage.im.code[index]? with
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

def w64_presentRows := CommitGolfCandidate.W64.WriterImage.present

theorem w64_walk_rows_run (s : MachineState) (rows : List Row) (valid : legal rows s) (code : w64_presentRows rows)
    (fuel : Nat) (coins : Bool) :
    execute CommitGolfCandidate.W64.WriterImage.im (rows.length+fuel) s coins =
      (do let z ← execute CommitGolfCandidate.W64.WriterImage.im fuel (walkRows s rows) coins;return z.charge (price rows) 0) := by
  induction rows generalizing s with
  | nil => simp [walkRows,price,Execution.charge]
  | cons p tail ih =>
    rcases p with ⟨i,op⟩
    obtain ⟨pc,ord,more⟩ := valid
    have fetch := code (i,op) (by simp) s pc
    rw [show ((i,op)::tail).length+fuel=(tail.length+fuel)+1 by simp;omega,
      execute_ordinary_step _ _ _ _ _ _ fetch ord,ih _ more (fun p hp => code p (List.mem_cons_of_mem _ hp))]
    simp [walkRows,price,Execution.charge,bind_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem w64_row_fetch (row : Row) (bounded : row.1<6144) (dec : (CommitGolfCandidate.W64.WriterImage.im.code[row.1]?).bind Opening.decodeBase=some row.2) :
    ∀ st : MachineState, st.pc=address row.1 → fetch CommitGolfCandidate.W64.WriterImage.im st=some (.base row.2) :=
  fun st pc => w64_packed_fetch_far st _ _ (by omega) pc dec

theorem w64_rows_present (rows : List Row)
    (raw : ∀ i : Fin rows.length, rows[i].1<6144 ∧ (CommitGolfCandidate.W64.WriterImage.im.code[rows[i].1]?).bind Opening.decodeBase=some rows[i].2) :
    w64_presentRows rows := by
  intro p hp;obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hp
  subst p
  exact w64_row_fetch _ (raw ⟨i,hi⟩).1 (raw ⟨i,hi⟩).2

end TwoPermutationPrototype.GroupedOpening

set_option Elab.async false

namespace TwoPermutationPrototype.GroupedOpening

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64

open CommitGolfCandidate.Permutation.CounterSalt (coord)

set_option maxRecDepth 16000

set_option maxHeartbeats 1600000

attribute [local simp] Opening.getReg_setReg Opening.getReg_setMem MachineState.getReg_setPC pc_of_set mem_of_set
  mem_of_reg

theorem w64_chain_pre_fetch (ph : Nat) (hp : ph<4) : w64_presentRows (chainPreRows ph) := by
  apply CommitGolfCandidate.W64.WriterImage.transfer_rows _ (chain_pre_fetch ph hp)
  apply CommitGolfCandidate.W64.WriterImage.checked_bounds
  interval_cases ph <;> decide +kernel

theorem w64_chain_enter_fetch (ph : Nat) (hp : ph<4) : w64_presentRows (chainEnterRows ph) := by
  apply CommitGolfCandidate.W64.WriterImage.transfer_rows _ (chain_enter_fetch ph hp)
  apply CommitGolfCandidate.W64.WriterImage.checked_bounds
  interval_cases ph <;> decide +kernel

private theorem w64_keyed_words : ∀ ph : Fin 4,
    (CommitGolfCandidate.W64.WriterImage.im.code[4120+272*ph.val]?).bind Opening.decodeBase=some .ECALL := by
  intro ph
  rewrite [CommitGolfCandidate.W64.WriterImage.word _ (by omega) (by have hp:=ph.isLt;omega)]
  revert ph;decide +kernel

theorem w64_keyed_fetch (s : MachineState) (ph : Nat) (hp : ph<4) (pc : s.pc=address (4120+272*ph)) :
    fetch CommitGolfCandidate.W64.WriterImage.im s=some (.base .ECALL) :=
  w64_packed_fetch_far _ (4120+272*ph) _ (by omega) pc (w64_keyed_words ⟨ph,hp⟩)

private theorem w64_link_words : ∀ ph : Fin 4, ∀ k : Fin 33,
    (CommitGolfCandidate.W64.WriterImage.im.code[4123+272*ph.val+k.val]?).bind Opening.decodeBase=some .ECALL := by
  intro ph j
  rewrite [CommitGolfCandidate.W64.WriterImage.word _ (by omega) (by have hp:=ph.isLt;have hj:=j.isLt;omega)]
  revert ph j;decide +kernel

/-- Words `linkEnd ph-c` (`1 ≤ c ≤ 33`) of phase `ph`'s link block are `ecall`s. -/
theorem w64_link_fetch (s : MachineState) (ph : Nat) (hp : ph<4) (c : Nat) (lo : 0<c) (hc : c<34)
    (pc : s.pc=address (linkEnd ph-c)) : fetch CommitGolfCandidate.W64.WriterImage.im s=some (.base .ECALL) := by
  refine w64_packed_fetch_far _ (linkEnd ph-c) _ (by unfold linkEnd; omega) pc ?_
  have h := w64_link_words ⟨ph,hp⟩ ⟨33-c,by omega⟩
  rwa [show 4123+272*ph+(33-c)=linkEnd ph-c by unfold linkEnd; omega] at h

end TwoPermutationPrototype.GroupedOpening

set_option Elab.async false

namespace TwoPermutationPrototype.GroupedOpening

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64

open CommitGolfCandidate.Permutation.CounterSalt (coord)

set_option maxRecDepth 16000

set_option maxHeartbeats 1600000

set_option pp.deepTerms false

attribute [local simp] Opening.getReg_setReg Opening.getReg_setMem MachineState.getReg_setPC pc_of_set mem_of_set
  mem_of_reg

attribute [local simp] chain_zero_reg

/-- `c` links (one `ecall` per word up to `linkEnd`), falling through to the salt rows. -/
theorem w64_link_run (ph : Nat) : ∀ (c : Nat) (s : MachineState), LinkReady s c ph → c<34 → ∀ fuel,
    execute CommitGolfCandidate.W64.WriterImage.im (c+fuel) s true =
      (do let t ← linkTrace c s; let z ← execute CommitGolfCandidate.W64.WriterImage.im fuel (walkRows t chainExitRows) true
          return z.charge (8*c) c)
  | 0,s,_,_,fuel => by
    simp [linkTrace,chainExitRows,walkRows,Execution.charge]
  | c+1,s,r,hc,fuel => by
    rw [show c+1+fuel=(c+fuel)+1 by omega,
      execute_permutation_call CommitGolfCandidate.W64.WriterImage.im _ s true 192 192 (by decide) (by decide) r.input r.output r.selector
        r.width r.primitive (w64_link_fetch _ ph r.phase (c+1) (by omega) hc r.pc)]
    simp only [linkTrace,bind_assoc,pure_bind]
    apply bind_congr; intro z
    have regs (x : Reg) : (writeBits s (wordAddress 192) z).getReg x=s.getReg x := writeBits_register ..
    have next : LinkReady (writeBits s (wordAddress 192) z) c ph :=
      ⟨r.phase,by rw [write_pc,r.pc,address_succ]; congr 1; unfold linkEnd; omega,
        (regs _).trans r.input,(regs _).trans r.output,(regs _).trans r.selector,(regs _).trans r.width,
        (regs _).trans r.primitive⟩
    rw [w64_link_run ph c _ next (by omega) fuel]
    simp only [bind_assoc,pure_bind]
    apply bind_congr; intro t
    apply bind_congr; intro y; apply congrArg Pure.pure
    simp [Execution.charge]
    first | omega | (constructor <;> omega)

end TwoPermutationPrototype.GroupedOpening

set_option Elab.async false

namespace TwoPermutationPrototype.GroupedOpening

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64

open CommitGolfCandidate.Permutation.CounterSalt (coord)

set_option maxRecDepth 16000

set_option maxHeartbeats 1600000

set_option pp.deepTerms false

attribute [local simp] Opening.getReg_setReg Opening.getReg_setMem MachineState.getReg_setPC pc_of_set mem_of_set
  mem_of_reg

attribute [local simp] chain_zero_reg

theorem w64_chain_run (h : MachineState) (i : Index) (ph : Nat) (e : ChainEntry h i ph) (fuel : Nat) :
    execute CommitGolfCandidate.W64.WriterImage.im (chainSteps i+fuel) h true =
      (do let t ← chainTrace h i ph; let z ← execute CommitGolfCandidate.W64.WriterImage.im fuel t true
          return z.charge (chainCycles i) (chainCalls i)) := by
  have lens := chain_lengths ph
  have lt := links_lt i
  obtain ⟨preOk,bpc,_,_,_,_,bkeep⟩ := chain_before h i ph e
  have breg (x : Reg) (a : x≠.x3) (b : x≠.x7) (c : x≠.x28) (d : x≠.x30) (f : x≠.x31) := bkeep x a b c d f
  rw [show chainSteps i+fuel=(chainPreRows ph).length+(((chainEnterRows ph).length+(chainLinks i+fuel))+1) by
      unfold chainSteps; rw [lens.1,lens.2.2.1]; omega,
    w64_walk_rows_run h (chainPreRows ph) preOk (w64_chain_pre_fetch ph e.phase) _ true,
    pre_walk h ph,
    execute_permutation_call CommitGolfCandidate.W64.WriterImage.im _ (chainBefore h) true 128 192 (by decide) (by decide)
      ((breg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.input)
      ((breg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.output)
      ((breg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.selector)
      ((breg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.width)
      ((breg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.primitive) (w64_keyed_fetch _ ph e.phase bpc)]
  simp only [chainTrace,bind_assoc,pure_bind]
  apply bind_congr; intro z
  obtain ⟨apc,akeep,_,a7,_⟩ := after_keyed h i ph e z
  obtain ⟨ok,epc,e10,ekeep,_⟩ := enter_rows _ ph e.phase (chainLinks i) apc (by rw [a7,tab_t_links]) lt
  rw [w64_walk_rows_run _ (chainEnterRows ph) ok (w64_chain_enter_fetch ph e.phase) _ true]
  have ready : LinkReady (walkRows (writeBits (chainBefore h) (wordAddress 192) z) (chainEnterRows ph)) (chainLinks i) ph :=
    ⟨e.phase,epc,e10.trans ((akeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.output),
      (ekeep _ (by decide)).trans ((akeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.output),
      (ekeep _ (by decide)).trans ((akeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.selector),
      (ekeep _ (by decide)).trans ((akeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.width),
      (ekeep _ (by decide)).trans ((akeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.primitive)⟩
  rw [w64_link_run ph _ _ ready lt fuel]
  simp only [bind_assoc,pure_bind]
  apply bind_congr; intro t
  apply bind_congr; intro y; apply congrArg Pure.pure
  simp [Execution.charge,chainCycles,chainCalls,chainSteps,lens.2.1,lens.2.2.2.1]
  all_goals omega

end TwoPermutationPrototype.GroupedOpening

set_option Elab.async false

namespace TwoPermutationPrototype.GroupedOpening.Layout2

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate

open CommitGolfCandidate.Layout2Phase (stride phaseBase)

open CommitGolfCandidate.Layout2Phase2 (bodyLen)

set_option maxRecDepth 16000

set_option maxHeartbeats 1600000

theorem w64_tail_present (p : Nat) (hp : p<4) (last : Bool) : w64_presentRows (ftailRows p last) := by
  apply CommitGolfCandidate.W64.WriterImage.transfer_rows _ (tail_present p hp last)
  apply CommitGolfCandidate.W64.WriterImage.checked_bounds
  interval_cases p <;> cases last <;> decide +kernel

theorem w64_exit_present (p : Nat) (hp : p<4) : w64_presentRows (fexitRows p) := by
  apply CommitGolfCandidate.W64.WriterImage.transfer_rows _ (exit_present p hp)
  apply CommitGolfCandidate.W64.WriterImage.checked_bounds
  interval_cases p <;> decide +kernel

end TwoPermutationPrototype.GroupedOpening.Layout2

set_option Elab.async false

namespace TwoPermutationPrototype.GroupedOpening.Layout2F

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64

open TwoPermutationPrototype.GroupedOpening TwoPermutationPrototype.GroupedOpening.Layout2

open CommitGolfCandidate.Layout2Phase (stride)

open CommitGolfCandidate.Permutation.CounterSalt (coord)

open TwoPermutationPrototype.Sampling (saltWords)

open TwoPermutationPrototype.GroupedOpening.Layout2V2 (linkedSalts)

set_option maxRecDepth 18000

set_option maxHeartbeats 1800000

attribute [local simp] Opening.getReg_setReg Opening.getReg_setMem MachineState.getReg_setPC

attribute [local simp] pc_of_set mem_of_set mem_of_reg open_zero

attribute [local simp] MachineState.getMem_setPC MachineState.getMem_setReg

theorem w64_head_fetch (ph : Nat) (hp : ph<4) : w64_presentRows (headRows ph) := by
  apply CommitGolfCandidate.W64.WriterImage.transfer_rows _ (head_fetch ph hp)
  apply CommitGolfCandidate.W64.WriterImage.checked_bounds
  interval_cases ph <;> decide +kernel

theorem w64_post_fetch (ph : Nat) (hp : ph<4) : w64_presentRows (postRows ph) := by
  apply CommitGolfCandidate.W64.WriterImage.transfer_rows _ (post_fetch ph hp)
  apply CommitGolfCandidate.W64.WriterImage.checked_bounds
  interval_cases ph <;> decide +kernel

theorem w64_salt_fetch (ph : Nat) (hp : ph<4) : w64_presentRows (saltRows ph) := by
  apply CommitGolfCandidate.W64.WriterImage.transfer_rows _ (salt_fetch ph hp)
  apply CommitGolfCandidate.W64.WriterImage.checked_bounds
  interval_cases ph <;> decide +kernel

/-- Rows `rowsFrom w ops` are present when the image words `w ..< w + |ops|` decode to `ops` (one list check). -/
theorem w64_rows_from_present (w : Nat) (ops : List Instr) (hw : w+ops.length ≤ 6144)
    (img : ((CommitGolfCandidate.W64.WriterImage.im.code.drop w).take ops.length).map Opening.decodeBase=ops.map some) :
    w64_presentRows (Layout2Writer3.rowsFrom w ops) := by
  induction ops generalizing w with
  | nil => intro q hq; simp [Layout2Writer3.rowsFrom] at hq
  | cons op ops ih =>
    intro q hq
    have e0 : (CommitGolfCandidate.W64.WriterImage.im.code[w]?).bind Opening.decodeBase=some op ∧
        ((CommitGolfCandidate.W64.WriterImage.im.code.drop (w+1)).take ops.length).map Opening.decodeBase=ops.map some := by
      have hl : w<CommitGolfCandidate.W64.WriterImage.im.code.length := by
        by_contra h
        rw [List.drop_eq_nil_of_le (by omega)] at img; simp at img
      rw [List.drop_eq_getElem_cons hl] at img
      simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.cons.injEq] at img
      refine ⟨?_, ?_⟩
      · rw [List.getElem?_eq_getElem hl]; simpa using img.1
      · rw [← List.drop_drop]; simpa [List.drop_one] using img.2
    simp only [Layout2Writer3.rowsFrom, List.mem_cons] at hq
    rcases hq with rfl|hq
    · exact fun st pc => w64_packed_fetch_far st _ _ (by simp at hw; omega) pc e0.1
    · exact ih (w+1) (by simp at hw; omega) e0.2 q hq

private theorem w64_writer_image : ∀ ph : Fin 4,
    ((CommitGolfCandidate.W64.WriterImage.im.code.drop (fwriterWord ph.val)).take (Layout2Writer3.listing3 ph.val 0).length).map
      Opening.decodeBase=(Layout2Writer3.listing3 ph.val 0).map some := by
  intro ph
  rewrite [CommitGolfCandidate.W64.WriterImage.slice _ _ (by fin_cases ph <;> decide) (by fin_cases ph <;> decide)]
  revert ph;decide +kernel

theorem w64_writer_fetch (ph : Nat) (hp : ph<4) : w64_presentRows (writerRowsF ph) := by
  have h := w64_writer_image ⟨ph,hp⟩
  have len := Layout2Writer3.listing3_length ⟨ph,hp⟩
  apply w64_rows_from_present _ _ _ h
  rw [len]; unfold fwriterWord Layout2Writer3.writerLen Layout2Phase2.bodyLen; split_ifs <;> omega

private theorem w64_inverse_words : ∀ ph : Fin 4,
    (CommitGolfCandidate.W64.WriterImage.im.code[4110+272*ph.val]?).bind Opening.decodeBase=some .ECALL := by
  intro ph
  rewrite [CommitGolfCandidate.W64.WriterImage.word _ (by omega) (by have hp:=ph.isLt;omega)]
  revert ph;decide +kernel

theorem w64_inverse_fetch (s : MachineState) (ph : Nat) (hp : ph<4) (pc : s.pc=address (4110+272*ph)) :
    fetch CommitGolfCandidate.W64.WriterImage.im s=some (.base .ECALL) :=
  w64_packed_fetch_far _ (4110+272*ph) _ (by omega) pc (w64_inverse_words ⟨ph,hp⟩)

theorem w64_rec_fetch (ph : Nat) (hp : ph<4) (last : Bool) : w64_presentRows (recRows ph last) := by
  intro q hq
  simp only [recRows, List.mem_append] at hq
  rcases hq with (h|h)|h
  · exact w64_salt_fetch ph hp q h
  · exact w64_writer_fetch ph hp q h
  · exact w64_tail_present ph hp last q h

end TwoPermutationPrototype.GroupedOpening.Layout2F

set_option Elab.async false

namespace TwoPermutationPrototype.GroupedOpening.Layout2F

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64

open TwoPermutationPrototype.GroupedOpening TwoPermutationPrototype.GroupedOpening.Layout2

open CommitGolfCandidate.Layout2Phase (stride writerCarry)

open CommitGolfCandidate.Permutation.CounterSalt (coord)

open TwoPermutationPrototype.Sampling (saltWords)

open TwoPermutationPrototype.GroupedOpening.Layout2V2 (linkedSalts)

set_option maxRecDepth 18000

set_option maxHeartbeats 1800000

attribute [local simp] Opening.getReg_setReg Opening.getReg_setMem MachineState.getReg_setPC

attribute [local simp] pc_of_set mem_of_set mem_of_reg open_zero

attribute [local simp] MachineState.getMem_setPC MachineState.getMem_setReg

private theorem w64_charge_comm (e : Execution) (a b c d : Nat) :
    (e.charge a c).charge b d=e.charge (b+a) (d+c) := by
  cases e; simp [Execution.charge,Nat.add_assoc]

/-- One position: its head, the inverse call, the chained generator, the salt rows, the writer and the tail. -/
theorem w64_per_run (s : MachineState) (i : Index) (ord left fuel : Nat) (l : 0<left) (bound : ord+left≤16777216)
    (r : Entry s i ord left) : execute CommitGolfCandidate.W64.WriterImage.im (perSteps i ord left+fuel) s true =
      (do let t ← perTrace s i ord left; let z ← execute CommitGolfCandidate.W64.WriterImage.im fuel t true
          return z.charge (perCycles i ord left) (perCalls i)) := by
  have hj : ord ≤ 16777216 := by omega
  have hp : ord%4<4 := Nat.mod_lt _ (by decide)
  obtain ⟨l1,apc,amem,a10,a12,a13,_,_,_,_,_,_,akeep⟩ := head_run s i ord left r
  have k (x : Reg) (h6 : x≠.x6 := by decide) (h7 : x≠.x7 := by decide) (h10 : x≠.x10 := by decide)
      (h12 : x≠.x12 := by decide) (h13 : x≠.x13 := by decide) (h28 : x≠.x28 := by decide)
      (h30 : x≠.x30 := by decide) (h18 : x≠.x18 := by decide) (h3 : x≠.x3 := by decide) :=
    akeep x h6 h7 h10 h12 h13 h28 h30 h18 h3
  have room := block_room ord hj
  have hix : i.val<16777216 := i.isLt
  have src : replyWord (i.val/4)+25≤2^33 := by unfold replyWord blockWord; omega
  have dst : blockW ord+25≤2^33 := by omega
  have lens := row_lengths (ord%4)
  have rc := rec_cost (ord%4) hp (decide (left=1))
  rw [show perSteps i ord left+fuel=(headRows (ord%4)).length+(((postRows (ord%4)).length+(chainSteps i+
      ((recRows (ord%4) (decide (left=1))).length+fuel)))+1) by
      unfold perSteps; rw [lens.1, lens.2.2.1, rc.1]; omega,
    w64_walk_rows_run s _ l1 (w64_head_fetch _ hp) _ true,
    execute_inverse_call CommitGolfCandidate.W64.WriterImage.im _ (walkRows s (headRows (ord%4))) true (replyWord (i.val/4)) (blockW ord)
      src dst a10 a12 ((k .x5).trans r.selector) ((k .x11).trans r.width) a13 (w64_inverse_fetch _ _ hp apc)]
  have qeq : packBuffer (window (memoryView (walkRows s (headRows (ord%4)))) (replyWord (i.val/4)))=
      inverseQuery s i := by
    unfold inverseQuery; rw [show memoryView (walkRows s (headRows (ord%4)))=memoryView s from funext (view_of_mem amem)]
  rw [qeq]
  simp only [perTrace,bind_assoc,pure_bind]
  apply bind_congr; intro y
  have pl : legal (postRows (ord%4)) (called s ord y) :=
    (post_run _ _ hp (called_pc s i ord left r y)).1
  rw [show writeBits (walkRows s (headRows (ord%4))) (wordAddress (blockW ord)) y=called s ord y from rfl,
    w64_walk_rows_run _ (postRows (ord%4)) pl (w64_post_fetch _ hp) _ true,
    show walkRows (called s ord y) (postRows (ord%4))=headed s ord y from rfl,
    w64_chain_run _ i (ord%4) (headed_entry s i ord left r hj y).1]
  simp only [bind_assoc,pure_bind]
  apply bind_congr_of_forall_mem_support; intro t hit
  obtain ⟨tpc,t28,t6,_,_,t18,_,_⟩ := chain_regs s i ord left r hj y t hit
  obtain ⟨tregs,t21,_⟩ := chain_entry_regs s i ord left r hj y t hit
  have fin := finish_facts t i ord left l bound tpc tregs t28 t21 t6 t18
  rw [w64_walk_rows_run t _ fin.1 (w64_rec_fetch _ hp _) fuel true]
  simp only [bind_assoc,pure_bind]
  apply bind_congr; intro e; apply congrArg Pure.pure
  rw [w64_charge_comm, w64_charge_comm, w64_charge_comm, w64_charge_comm, rc.2, lens.2.1, lens.2.2.2]
  unfold perCycles perCalls
  congr 1 <;> omega

end TwoPermutationPrototype.GroupedOpening.Layout2F

set_option Elab.async false

namespace TwoPermutationPrototype.GroupedOpening.Layout2

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate

open CommitGolfCandidate.Layout2Phase (stride phaseBase)

open CommitGolfCandidate.Layout2Phase2 (bodyLen)

set_option maxRecDepth 16000

set_option maxHeartbeats 3200000

attribute [local simp] Opening.getReg_setReg Opening.getReg_setMem MachineState.getReg_setPC pc_of_set mem_of_set

attribute [local simp] mem_of_reg MachineState.getMem_setPC MachineState.getMem_setReg open_zero

theorem w64_rows_block (st : MachineState) (rows : List Row) (valid : legal rows st) (code : w64_presentRows rows) (n : Nat)
    (len : rows.length=n) (cost : price rows=n) : w64_RunsOpeningBlock st (walkRows st rows) n := by
  intro fuel coins
  have h := w64_walk_rows_run st rows valid code fuel coins
  rw [len, cost] at h
  exact h

@[local simp] private theorem w64_reg_byte8 (t : MachineState) (q : Word) (v : Byte) (r : Reg) :
    (t.setByte q v).getReg r=t.getReg r := rfl

private theorem w64_low_word_byte (a : Word) (b : Nat) (hb : b<4) : (a.truncate 32).extractLsb' (8*b) 8=a.extractLsb' (8*b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h : 8*b+i<32 := by omega
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, h, hi]

private theorem w64_high_half_byte (a : Word) (c : Nat) (hc : c<2) :
    ((a >>> 32).truncate 16).extractLsb' (8*c) 8=a.extractLsb' (8*(4+c)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h : 8*c+i<16 := by omega
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, h, hi,
    show 32+(8*c+i)=8*(4+c)+i by ring]

private theorem w64_low_half_byte (a : Word) (c : Nat) (hc : c<2) : (a.truncate 16).extractLsb' (8*c) 8=a.extractLsb' (8*c) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h : 8*c+i<16 := by omega
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, h, hi]

@[local simp] private theorem w64_reg_word32 (t : MachineState) (q : Word) (v : BitVec 32) (r : Reg) :
    (t.setWord32 q v).getReg r=t.getReg r := rfl

@[local simp] private theorem w64_reg_half16 (t : MachineState) (q : Word) (v : BitVec 16) (r : Reg) :
    (t.setHalfword q v).getReg r=t.getReg r := rfl

@[local simp] private theorem w64_se0 : signExtend12 (0 : BitVec 12)=0#64 := rfl

@[local simp] private theorem w64_se2 : signExtend12 (2 : BitVec 12)=2#64 := rfl

@[local simp] private theorem w64_se4 : signExtend12 (4 : BitVec 12)=4#64 := rfl

@[local simp] private theorem w64_se6 : signExtend12 (6 : BitVec 12)=6#64 := rfl

@[local simp] private theorem w64_se0h : signExtend12 0#12=0#64 := rfl

@[local simp] private theorem w64_se2h : signExtend12 2#12=2#64 := rfl

@[local simp] private theorem w64_se4h : signExtend12 4#12=4#64 := rfl

@[local simp] private theorem w64_se6h : signExtend12 6#12=6#64 := rfl

private theorem w64_jump_back (w : Nat) (hw : w ∈ [4362, 4636, 4908, 5178]) :
    address w+signExtend21 (jumpTo w 6960)=address 6960 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl <;> decide

private theorem w64_word_mem_other (t : MachineState) (A : Word) (v : BitVec 32) (q : Word) (h : q ≠ alignToDword A) :
    (t.setWord32 A v).getMem q=t.getMem q := by
  simp [MachineState.setWord32, MachineState.getMem_setMem_ne h]

private theorem w64_half_mem_other (t : MachineState) (A : Word) (v : BitVec 16) (q : Word) (h : q ≠ alignToDword A) :
    (t.setHalfword A v).getMem q=t.getMem q := by
  simp [MachineState.setHalfword, MachineState.getMem_setMem_ne h]

/-- The exit stub of phase `p`: flush `flushLen p` pending stream bytes of `a1` at the aligned cursor, advance the
cursor, jump to the cap stage at 6960. -/
theorem w64_exit_step (p : Nat) (hp : p<4) (st : MachineState) (D : Nat) (a : Word) (pc : st.pc=address (fexitWord p))
    (dest : st.getReg .x21=BitVec.ofNat 64 D) (al : D%8=0) (fit : D+8 ≤ MEMORY_BYTES) (carry : st.getReg .x4=a) :
    w64_RunsOpeningBlock st (walkRows st (fexitRows p)) (exitCost p) ∧
      (walkRows st (fexitRows p)).pc=address 6960 ∧
      (walkRows st (fexitRows p)).getReg .x21=BitVec.ofNat 64 (D+flushLen p) ∧
      (∀ b<flushLen p, (walkRows st (fexitRows p)).getByte (BitVec.ofNat 64 (D+b))=a.extractLsb' (8*b) 8) ∧
      (∀ x<2^64, x<D ∨ D+flushLen p ≤ x →
        (walkRows st (fexitRows p)).getByte (BitVec.ofNat 64 x)=st.getByte (BitVec.ofNat 64 x)) ∧
      (∀ q : Word, q ≠ BitVec.ofNat 64 D → (walkRows st (fexitRows p)).getMem q=st.getMem q) ∧
      (∀ r, r ≠ .x21 → r ≠ .x4 → (walkRows st (fexitRows p)).getReg r=st.getReg r) := by
  have mem : MEMORY_BYTES=68719476736 := rfl
  have z : st.getReg .x21+0#64=BitVec.ofNat 64 D := by rw [dest, BitVec.add_zero]
  have four : st.getReg .x21+4#64=BitVec.ofNat 64 (D+4) := by
    rw [dest, show (4#64 : Word)=BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  have dz : BitVec.ofNat 64 D+0#64=BitVec.ofNat 64 D := BitVec.add_zero _
  have d4 : BitVec.ofNat 64 D+4#64=BitVec.ofNat 64 (D+4) := by
    rw [show (4#64 : Word)=BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  have vw : accessValid (BitVec.ofNat 64 D) 4=true := by
    simp [accessValid, rangeValid, MEMORY_BYTES, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show D<2^64 by omega)]; omega
  have vh : accessValid (BitVec.ofNat 64 D) 2=true := by
    simp [accessValid, rangeValid, MEMORY_BYTES, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show D<2^64 by omega)]; omega
  have vh4 : accessValid (BitVec.ofNat 64 (D+4)) 2=true := by
    simp [accessValid, rangeValid, MEMORY_BYTES, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show D+4<2^64 by omega)]; omega
  have alignD : alignToDword (BitVec.ofNat 64 D)=BitVec.ofNat 64 D := by
    rw [table_align_eq D (by omega)]; congr 1; omega
  have alignD4 : alignToDword (BitVec.ofNat 64 (D+4))=BitVec.ofNat 64 D := by
    rw [table_align_eq (D+4) (by omega)]; congr 1; omega
  have byteSet (t : MachineState) (r : Reg) (v pcv : Word) (x : Word) : ((t.setReg r v).setPC pcv).getByte x=t.getByte x := by
    unfold MachineState.getByte MachineState.getMem; rw [mem_of_set, mem_of_reg]
  have memSet (t : MachineState) (r : Reg) (v pcv : Word) : ((t.setReg r v).setPC pcv).mem=t.mem := by
    rw [mem_of_set, mem_of_reg]
  have byteJal (t : MachineState) (pcv : Word) (x : Word) : (t.setPC pcv).getByte x=t.getByte x := rfl
  have keyD (q : Word) (h : q ≠ BitVec.ofNat 64 D) : q ≠ alignToDword (BitVec.ofNat 64 D) := by rwa [alignD]
  have keyD4 (q : Word) (h : q ≠ BitVec.ofNat 64 D) : q ≠ alignToDword (BitVec.ofNat 64 (D+4)) := by rwa [alignD4]
  have outW (t : MachineState) (x : Nat) (fx : x<2^64) (away : x<D ∨ D+4 ≤ x) (v : BitVec 32) :
      (t.setWord32 (BitVec.ofNat 64 D) v).getByte (BitVec.ofNat 64 x)=t.getByte (BitVec.ofNat 64 x) :=
    word_outside t D x v al (by omega) fx away
  have outH (t : MachineState) (x A : Nat) (fx : x<2^64) (fa : A+2 ≤ 2^64) (ev : A%2=0) (away : x ≠ A ∧ x ≠ A+1)
      (v : BitVec 16) : (t.setHalfword (BitVec.ofNat 64 A) v).getByte (BitVec.ofNat 64 x)=t.getByte (BitVec.ofNat 64 x) := by
    have tA : (BitVec.ofNat 64 A).toNat=A := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have tx : (BitVec.ofNat 64 x).toNat=x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fx]
    apply ProjectedHalfword.store_outside
    · rw [tA]; exact ev
    · constructor
      · intro e; have := congrArg BitVec.toNat e
        rw [tx, tA] at this
        exact away.1 this
      · intro e; have := congrArg BitVec.toNat e
        rw [BitVec.toNat_add, tx, tA, show (1 : Word).toNat=1 from rfl, Nat.mod_eq_of_lt (by omega)] at this
        exact away.2 this
  interval_cases p
  · -- six bytes: sw, srli, sh, addi, jal
    have hpc : st.pc=address 4358 := pc
    let s1 := execInstrBr st (.SW .x21 .x4 0)
    have b1 (x : Word) : s1.getByte x=(st.setWord32 (BitVec.ofNat 64 D) (a.truncate 32)).getByte x := by
      show ((st.setWord32 (st.getReg .x21+signExtend12 0) ((st.getReg .x4).truncate 32)).setPC (st.pc+4)).getByte x=_
      rw [w64_se0, z, carry]; rfl
    let s2 := execInstrBr s1 (.SRLI .x4 .x4 32)
    have b2 (x : Word) : s2.getByte x=s1.getByte x := byteSet _ _ _ _ x
    have r2 : s2.getReg .x4=a >>> 32 := by simp [s2, s1, execInstrBr, carry]
    have d2 : s2.getReg .x21=BitVec.ofNat 64 D := by simp [s2, s1, execInstrBr, dest]
    let s3 := execInstrBr s2 (.SH .x21 .x4 4)
    have b3 (x : Word) : s3.getByte x=(s2.setHalfword (BitVec.ofNat 64 (D+4)) ((a >>> 32).truncate 16)).getByte x := by
      show ((s2.setHalfword (s2.getReg .x21+signExtend12 4) ((s2.getReg .x4).truncate 16)).setPC (s2.pc+4)).getByte x=_
      rw [w64_se4, d2, d4, r2]; rfl
    have whole : walkRows st (fexitRows 0)=execInstrBr (execInstrBr s3 (.ADDI .x21 .x21 6)) (.JAL .x0 (jumpTo 4362 6960)) := rfl
    have bAll (x : Word) : (walkRows st (fexitRows 0)).getByte x=s3.getByte x := by
      rw [whole]; simp only [execInstrBr]; exact byteSet _ _ _ _ x
    refine ⟨w64_rows_block _ _ ?_ (w64_exit_present 0 (by decide)) 5 rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [fexitRows, if_pos, legal]
      refine ⟨hpc, ?_, ?_, rfl, ?_, ?_, ?_, rfl, ?_, rfl, trivial⟩
      · simp [ordinaryStep, memoryArgumentsValid, memAccess, dest, vw]
      · show st.pc+4=_; rw [hpc, address_succ]
      · show st.pc+4+4=_; rw [hpc, address_succ, address_succ]
      · simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, dest, d4, vh4]
      · show st.pc+4+4+4=_; rw [hpc, address_succ, address_succ, address_succ]
      · show st.pc+4+4+4+4=_; rw [hpc, address_succ, address_succ, address_succ, address_succ]
    · show st.pc+4+4+4+4+signExtend21 (jumpTo 4362 6960)=_
      rw [hpc, address_succ, address_succ, address_succ, address_succ]
      exact w64_jump_back 4362 (by simp)
    · have d3 : s3.getReg .x21=BitVec.ofNat 64 D := by
        show ((s2.setHalfword _ _).setPC _).getReg .x21=_; simp [d2]
      rw [whole]; simp [execInstrBr, d3, flushLen]
      rw [show (6#64 : Word)=BitVec.ofNat 64 6 from rfl, ← BitVec.ofNat_add]
    · intro b hb
      simp only [flushLen, if_pos] at hb
      rw [bAll, b3]
      by_cases low : b<4
      · rw [outH _ (D+b) (D+4) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩, b2, b1,
          word_stored st D b _ al (by omega) low, w64_low_word_byte a b low]
      · obtain ⟨c, rfl, hc⟩ : ∃ c, b=4+c ∧ c<2 := ⟨b-4, by omega, by omega⟩
        rw [show D+(4+c)=D+4+c by omega, half_stored _ (D+4) c _ (by omega) (by omega) hc, w64_high_half_byte a c hc]
    · intro x fx away
      simp only [flushLen, if_pos] at away
      rw [bAll, b3, outH _ x (D+4) fx (by omega) (by omega) ⟨by omega, by omega⟩, b2, b1, outW st x fx (by omega)]
    · intro q hq
      have m1 : s1.getMem q=(st.setWord32 (BitVec.ofNat 64 D) (a.truncate 32)).getMem q := by
        show ((st.setWord32 (st.getReg .x21+signExtend12 0) ((st.getReg .x4).truncate 32)).setPC (st.pc+4)).getMem q=_
        rw [w64_se0, z, carry]; rfl
      have m3 : s3.getMem q=(s2.setHalfword (BitVec.ofNat 64 (D+4)) ((a >>> 32).truncate 16)).getMem q := by
        show ((s2.setHalfword (s2.getReg .x21+signExtend12 4) ((s2.getReg .x4).truncate 16)).setPC (s2.pc+4)).getMem q=_
        rw [w64_se4, d2, d4, r2]; rfl
      have m2 : s2.getMem q=s1.getMem q := by
        show ((s1.setReg _ _).setPC _).getMem q=_; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
      have mAll : (walkRows st (fexitRows 0)).getMem q=s3.getMem q := by
        rw [whole]; show (((s3.setReg _ _).setPC _).setPC _).getMem q=_
        rw [MachineState.getMem_setPC, MachineState.getMem_setPC, MachineState.getMem_setReg]
      rw [mAll, m3, w64_half_mem_other _ _ _ q (keyD4 q hq), m2, m1, w64_word_mem_other _ _ _ q (keyD q hq)]
    · intro r h21 h11
      simp [walkRows, fexitRows, execInstrBr, Ne.symm h21, Ne.symm h11]
  · -- four bytes: sw, addi, jal
    have hpc : st.pc=address 4634 := pc
    let s1 := execInstrBr st (.SW .x21 .x4 0)
    have b1 (x : Word) : s1.getByte x=(st.setWord32 (BitVec.ofNat 64 D) (a.truncate 32)).getByte x := by
      show ((st.setWord32 (st.getReg .x21+signExtend12 0) ((st.getReg .x4).truncate 32)).setPC (st.pc+4)).getByte x=_
      rw [w64_se0, z, carry]; rfl
    have d1 : s1.getReg .x21=BitVec.ofNat 64 D := by
      show ((st.setWord32 _ _).setPC _).getReg .x21=_; simp [dest]
    have whole : walkRows st (fexitRows 1)=execInstrBr (execInstrBr s1 (.ADDI .x21 .x21 4)) (.JAL .x0 (jumpTo 4636 6960)) := rfl
    have bAll (x : Word) : (walkRows st (fexitRows 1)).getByte x=s1.getByte x := by
      rw [whole]; simp only [execInstrBr]; exact byteSet _ _ _ _ x
    refine ⟨w64_rows_block _ _ ?_ (w64_exit_present 1 (by decide)) 3 rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [fexitRows, legal]
      refine ⟨hpc, ?_, ?_, rfl, ?_, rfl, trivial⟩
      · simp [ordinaryStep, memoryArgumentsValid, memAccess, dest, vw]
      · show st.pc+4=_; rw [hpc, address_succ]
      · show st.pc+4+4=_; rw [hpc, address_succ, address_succ]
    · show st.pc+4+4+signExtend21 (jumpTo 4636 6960)=_
      rw [hpc, address_succ, address_succ]
      exact w64_jump_back 4636 (by simp)
    · rw [whole]; simp [execInstrBr, d1, flushLen]
      rw [show (4#64 : Word)=BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
    · intro b hb
      simp [flushLen] at hb
      rw [bAll, b1, word_stored st D b _ al (by omega) (by omega), w64_low_word_byte a b (by omega)]
    · intro x fx away
      simp [flushLen] at away
      rw [bAll, b1, outW st x fx (by omega)]
    · intro q hq
      have m1 : s1.getMem q=(st.setWord32 (BitVec.ofNat 64 D) (a.truncate 32)).getMem q := by
        show ((st.setWord32 (st.getReg .x21+signExtend12 0) ((st.getReg .x4).truncate 32)).setPC (st.pc+4)).getMem q=_
        rw [w64_se0, z, carry]; rfl
      have mAll : (walkRows st (fexitRows 1)).getMem q=s1.getMem q := by
        rw [whole]; show (((s1.setReg _ _).setPC _).setPC _).getMem q=_
        rw [MachineState.getMem_setPC, MachineState.getMem_setPC, MachineState.getMem_setReg]
      rw [mAll, m1, w64_word_mem_other _ _ _ q (keyD q hq)]
    · intro r h21 h11
      simp [walkRows, fexitRows, execInstrBr, Ne.symm h21, Ne.symm h11]
  · -- two bytes: sh, addi, jal
    have hpc : st.pc=address 4906 := pc
    let s1 := execInstrBr st (.SH .x21 .x4 0)
    have b1 (x : Word) : s1.getByte x=(st.setHalfword (BitVec.ofNat 64 D) (a.truncate 16)).getByte x := by
      show ((st.setHalfword (st.getReg .x21+signExtend12 0) ((st.getReg .x4).truncate 16)).setPC (st.pc+4)).getByte x=_
      rw [w64_se0, z, carry]; rfl
    have d1 : s1.getReg .x21=BitVec.ofNat 64 D := by
      show ((st.setHalfword _ _).setPC _).getReg .x21=_; simp [dest]
    have whole : walkRows st (fexitRows 2)=execInstrBr (execInstrBr s1 (.ADDI .x21 .x21 2)) (.JAL .x0 (jumpTo 4908 6960)) := rfl
    have bAll (x : Word) : (walkRows st (fexitRows 2)).getByte x=s1.getByte x := by
      rw [whole]; simp only [execInstrBr]; exact byteSet _ _ _ _ x
    refine ⟨w64_rows_block _ _ ?_ (w64_exit_present 2 (by decide)) 3 rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [fexitRows, legal]
      refine ⟨hpc, ?_, ?_, rfl, ?_, rfl, trivial⟩
      · simp [ordinaryStep, memoryArgumentsValid, memAccess, dest, vh]
      · show st.pc+4=_; rw [hpc, address_succ]
      · show st.pc+4+4=_; rw [hpc, address_succ, address_succ]
    · show st.pc+4+4+signExtend21 (jumpTo 4908 6960)=_
      rw [hpc, address_succ, address_succ]
      exact w64_jump_back 4908 (by simp)
    · rw [whole]; simp [execInstrBr, d1, flushLen]
      rw [show (2#64 : Word)=BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
    · intro b hb
      simp [flushLen] at hb
      rw [bAll, b1, half_stored st D b _ (by omega) (by omega) (by omega), w64_low_half_byte a b (by omega)]
    · intro x fx away
      simp [flushLen] at away
      rw [bAll, b1, outH st x D fx (by omega) (by omega) ⟨by omega, by omega⟩]
    · intro q hq
      have m1 : s1.getMem q=(st.setHalfword (BitVec.ofNat 64 D) (a.truncate 16)).getMem q := by
        show ((st.setHalfword (st.getReg .x21+signExtend12 0) ((st.getReg .x4).truncate 16)).setPC (st.pc+4)).getMem q=_
        rw [w64_se0, z, carry]; rfl
      have mAll : (walkRows st (fexitRows 2)).getMem q=s1.getMem q := by
        rw [whole]; show (((s1.setReg _ _).setPC _).setPC _).getMem q=_
        rw [MachineState.getMem_setPC, MachineState.getMem_setPC, MachineState.getMem_setReg]
      rw [mAll, m1, w64_half_mem_other _ _ _ q (keyD q hq)]
    · intro r h21 h11
      simp [walkRows, fexitRows, execInstrBr, Ne.symm h21, Ne.symm h11]
  · -- nothing to flush: jal
    have hpc : st.pc=address 5178 := pc
    have whole : walkRows st (fexitRows 3)=execInstrBr st (.JAL .x0 (jumpTo 5178 6960)) := rfl
    refine ⟨w64_rows_block _ _ ?_ (w64_exit_present 3 (by decide)) 1 rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [fexitRows, legal]; exact ⟨hpc, rfl, trivial⟩
    · rw [whole]; show st.pc+signExtend21 (jumpTo 5178 6960)=_; rw [hpc]; exact w64_jump_back 5178 (by simp)
    · rw [whole]; simp [execInstrBr, dest, flushLen]
    · intro b hb; simp [flushLen] at hb
    · intro x _ _; rw [whole]; simp only [execInstrBr]; exact byteSet _ _ _ _ _
    · intro q _; rw [whole]; simp only [execInstrBr]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    · intro r h21 _; rw [whole]; simp [execInstrBr]

end TwoPermutationPrototype.GroupedOpening.Layout2

set_option Elab.async false

namespace TwoPermutationPrototype.GroupedOpening.Layout2F

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64

open TwoPermutationPrototype.GroupedOpening TwoPermutationPrototype.GroupedOpening.Layout2

open CommitGolfCandidate.Layout2Phase (stride writerCarry recordSource)

open TwoPermutationPrototype.GroupedOpening.Layout2V2 (linkedSalts card_le)

open Opening (sortedIndex groupsBefore)

open TwoPermutationPrototype.Sampling (saltWords)

set_option maxRecDepth 20000

set_option maxHeartbeats 2000000

theorem w64_loop_run (td : BitVec (8*actual.sizes.trapdoor)) (p : Positions) (key : BitVec 192)
    (s : MachineState) (n j fuel : Nat) (r : Ready td p key s j) (bound : j+n≤p.card) :
    execute CommitGolfCandidate.W64.WriterImage.im (loopSteps p n j+fuel) s true=(do
      let t ← loopTrace p n j s;let z ← execute CommitGolfCandidate.W64.WriterImage.im fuel t true
      return z.charge (loopCycles p n j) (loopCalls p n j)) := by
  induction n generalizing j s with
  | zero => simp [loopSteps,loopTrace,loopCycles,loopCalls,Execution.charge]
  | succ n ih =>
    have card := card_le p
    rw [loopSteps,Nat.add_assoc,w64_per_run s (posAt p j) j _ _ (by omega) (by omega)
      (input_of_ready _ _ _ _ _ r (by omega))]
    simp only [loopTrace,bind_assoc]
    apply bind_congr_of_forall_mem_support;intro u hit
    rw [ih u (j+1) (next_ready _ _ _ _ _ _ r (by omega) hit) (by omega)]
    simp only [bind_assoc,pure_bind]
    apply bind_congr;intro t;apply bind_congr;intro z;apply congrArg (fun x : Execution => (pure x : OracleComp World Execution))
    cases z;simp [Execution.charge,loopCycles,loopCalls] <;> omega

theorem w64_exit_done (td : BitVec (8*actual.sizes.trapdoor)) (p : Positions) (key : BitVec 192) (s pass : MachineState)
    (r : Ready td p key s p.card) (positive : 0<p.card)
    (retained : ∀ j<p.card, ∀ b<stride (j%4), Layout2Phase2.written ((posAt p j).val%4) (b/8)=false →
      s.getByte (BitVec.ofNat 64 (destOf j+b))=pass.getByte (BitVec.ofNat 64 (destOf j+b))) :
    ∃ lower, w64_RunsOpeningBlock s lower (exitCost ((p.card+3)%4)) ∧ L2Done actual td p pass lower := by
  have card := card_bound p
  have hp : (p.card+3)%4<4 := Nat.mod_lt _ (by decide)
  have bound := dest_bound p.card
  have pb : proofBase=13824430176 := by decide
  have mem : MEMORY_BYTES=68719476736 := rfl
  have pcE : s.pc=address (fexitWord ((p.card+3)%4)) := by simpa [loopPC] using r.pc
  obtain ⟨r3, pc3, x21, flushed, bytes3, mem3, regs3⟩ := w64_exit_step ((p.card+3)%4) hp s (destOf p.card) (s.getReg .x4)
    pcE r.dest (dest_aligned p.card) (by omega) rfl
  let lower := walkRows s (fexitRows ((p.card+3)%4))
  have kr (q : Reg) (a : q ≠ .x21) (b : q ≠ .x4) : lower.getReg q=s.getReg q := regs3 q a b
  have far (x : Nat) (h : x<proofBase) : lower.getMem (BitVec.ofNat 64 x)=s.getMem (BitVec.ofNat 64 x) :=
    mem3 _ (ofNat_ne _ _ (by omega) (by omega))
  have rg := r.toRegs
  refine ⟨lower, r3, ⟨pc3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (kr .x9 (by decide) (by decide)).trans rg.heap
  · rw [kr .x8 (by decide) (by decide), rg.index, index_at]
  · rw [kr .x22 (by decide) (by decide), rg.salt]; rfl
  · rw [x21, dest_flush p.card positive]
  · rw [kr .x19 (by decide) (by decide), rg.leaves]; rfl
  · exact (kr .x24 (by decide) (by decide)).trans rg.slots
  · rw [kr .x17 (by decide) (by decide), rg.endReg, index_at]; congr 2; omega
  · rw [kr .x26 (by decide) (by decide), rg.base]; rfl
  · rw [kr .x23 (by decide) (by decide), rg.mark]; rfl
  · exact (kr .x25 (by decide) (by decide)).trans rg.capHeap
  · rw [kr .x27 (by decide) (by decide), rg.capLeaves]; rfl
  · exact (kr .x20 (by decide) (by decide)).trans rg.start
  · intro a lo hi al
    exact (far a hi).trans (r.input a lo hi al)
  · intro i hi
    have mk : Opening.markBase+256+i<proofBase := by unfold Opening.markBase; omega
    rw [bytes3 _ (by unfold Opening.markBase; omega) (Or.inl (by omega))]
    exact r.marked i hi
  · intro j hj b hb
    have mono := dest_mono j p.card hj
    rw [bytes3 _ (by omega) (Or.inl (by omega))]
    unfold v2Byte
    by_cases hw : Layout2Phase2.written ((posAt p j).val%4) (b/8)=true
    · rw [if_pos hw]; exact r.bytes j hj b hb hw
    · rw [if_neg hw]; exact retained j hj b hb (by simpa using hw)
  · intro b hb
    rw [flushed b hb]
    by_cases z : p.card%4=0
    · exfalso
      have : (p.card+3)%4=3 := by omega
      rw [this] at hb
      unfold flushLen at hb
      simp at hb
    · rw [r.carry z]

end TwoPermutationPrototype.GroupedOpening.Layout2F

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 600000
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype
open TwoPermutationPrototype.GroupedOpening TwoPermutationPrototype.GroupedOpening.Layout2
open CommitGolfCandidate.Layout2CapStage

namespace CommitGolfCandidate.Layout2CapStage

structure W64CapStage (capRaw : List (BitVec 256) → List Byte) : Prop where
  run : ∀ (s : Submission) (layout : OpeningLayout s) (td : BitVec (8*s.sizes.trapdoor)) (p : Positions)
      (st : MachineState), s.image .opening=openingImage →
      CapEntry (s.initialState .opening (td,p)) st p →
    ∃ pre final steps cycles, steps ≤ 2^30 ∧ (p.card=128 → cycles ≤ 4432) ∧
      (∀ surplus, execute W64.WriterImage.im (steps+surplus) st true=pure ⟨.success,final,cycles,0⟩) ∧
      (pre.getReg .x11).toNat=534*p.card+capOffset (Opening.openingNodes p).length-
        dropped p.card (Opening.openingNodes p).length ∧
      (∀ a, proofBase ≤ a → a<proofBase+534*p.card →
        pre.getByte (BitVec.ofNat 64 a)=st.getByte (BitVec.ofNat 64 a)) ∧
      bytesAt pre (proofBase+534*p.card) (capOffset (Opening.openingNodes p).length)=
        capRaw (frontierDigests td p) ∧
      (final.getReg .x11).toNat=(pre.getReg .x11).toNat-2*H21.holeCount (pre.getReg .x11).toNat+1 ∧
      bytesAt final proofBase (final.getReg .x11).toNat=
        H21.squeeze (bytesAt pre proofBase (pre.getReg .x11).toNat)

theorem w64_cap_stage : W64CapStage CapB.capRaw where
  run := by
    intro s layout td p st _ e
    obtain ⟨t, fin, steps, cycles, sb, cb, ran, sq, len, kept, bytes⟩ := CapB.w64_cap_stage (astra_entry s layout td p st e)
    have nodes : Opening.openingNodes p=Sampling.capFrontierNodes (Opening.groupsBefore p p.card) 1 8 := by
      unfold Opening.openingNodes; rw [if_neg (by have := e.nonempty; omega)]
    have lenP : (t.getReg .x11).toNat=534*p.card+capOffset (Opening.openingNodes p).length-
        dropped p.card (Opening.openingNodes p).length := by rw [nodes]; unfold dropped; exact len
    have card : p.card ≤ 16777216 := by
      have top : p.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ p
      exact top
    have nb := Opening.opening_nodes_bound p
    have Lsmall : (t.getReg .x11).toNat ≤ 534*16777216+3840 := by rw [lenP]; unfold capOffset; omega
    have fx : (fin.getReg .x11).toNat=(t.getReg .x11).toNat-2*H21.holeCount (t.getReg .x11).toNat+1 := by
      rw [sq.1]; simp only [Layout2.addr, BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
    refine ⟨t, fin, steps, cycles, by omega, cb, ran, lenP, ?_, ?_, fx, ?_⟩
    · intro a lo hi; exact kept a lo hi
    · unfold frontierDigests; rw [nodes]; exact bytes
    · unfold bytesAt; rw [fx]
      exact H21.squeezed_read t fin _ sq (by change 13824430176+_+8<_; omega)

end CommitGolfCandidate.Layout2CapStage

namespace TwoPermutationPrototype.GroupedOpening.Layout2

theorem w64_l2_cap (capRaw : List (BitVec 256) → List Byte)
    (cap : W64CapStage capRaw) (s : Submission) (abi : L2ABI s)
    (trapdoor : BitVec (8*s.sizes.trapdoor)) (positions : Positions) (pass lower : MachineState)
    (positive : 0<positions.card) (done : L2Done s trapdoor positions pass lower) :
    ∃ pre final steps cycles, steps ≤ 2^30 ∧ (positions.card=128 → cycles ≤ 4432) ∧
      (∀ surplus, execute W64.WriterImage.im (steps+surplus) lower true = pure ⟨.success,final,cycles,0⟩) ∧
      L2OpenPhysical s capRaw trapdoor positions pass ⟨.success,pre,cycles,0⟩ ∧
      (final.getReg .x11).toNat=(pre.getReg .x11).toNat-2*H21.holeCount (pre.getReg .x11).toNat+1 ∧
      bytesAt final proofBase (final.getReg .x11).toNat=
        H21.squeeze (bytesAt pre proofBase (pre.getReg .x11).toNat) := by
  obtain ⟨pre, final, steps, cycles, stepBound, cycleBound, ranCap, len, kept, footer, fx, fread⟩ :=
    cap.run s abi.toOpeningLayout trapdoor positions lower abi.image (done_entry s trapdoor positions pass lower positive done)
  have flushEnd := dest_flush positions.card positive
  refine ⟨pre, final, steps, cycles, stepBound, cycleBound, ranCap, ⟨rfl, ?_, rfl, ?_, ?_, footer⟩, fx, fread⟩
  · change (pre.getReg .x11).toNat=_
    rw [len, proof_length_split]
  · intro j hj b hb
    have mono := dest_mono j positions.card hj
    have lo := (dest_bound j).1
    change pre.getByte _=_
    rw [kept _ (by omega) (by omega)]
    exact done.bytes j hj b hb
  · intro b hb
    have lo := (dest_bound positions.card).1
    change pre.getByte _=_
    rw [kept _ (by omega) (by omega)]
    exact done.flush b hb

end TwoPermutationPrototype.GroupedOpening.Layout2

namespace TwoPermutationPrototype.GroupedOpening.Layout2V2
open TwoPermutationPrototype.GroupedOpening.Layout2F (Ready)
open CommitGolfCandidate.Layout2Phase (stride)

theorem w64_body_result (capRaw : List (BitVec 256) → List Byte)
    (cap : W64CapStage capRaw) (td : BitVec (8*actual.sizes.trapdoor))
    (p : Positions) (fuel : Nat) (room : 5+2^30≤fuel) (nz : 0<p.card) (s pass : MachineState) (r : Ready td p (keyOf td) s p.card)
    (retained : ∀ j<p.card, ∀ b<Layout2Phase.stride (j%4), Layout2Phase2.written ((posAt p j).val%4) (b/8)=false →
      s.getByte (BitVec.ofNat 64 (destOf j+b))=pass.getByte (BitVec.ofNat 64 (destOf j+b))) :
    ∃ pre final cycles, execute W64.WriterImage.im fuel s true=
        Pure.pure ⟨.success,final,exitCost ((p.card+3)%4)+cycles,0⟩ ∧
      (p.card=128 → cycles ≤ 4432) ∧
      L2OpenPhysical actual capRaw td p pass ⟨.success,pre,exitCost ((p.card+3)%4)+cycles,0⟩ ∧
      (final.getReg .x11).toNat=(pre.getReg .x11).toNat-2*H21.holeCount (pre.getReg .x11).toNat+1 ∧
      bytesAt final proofBase (final.getReg .x11).toNat=
        H21.squeeze (bytesAt pre proofBase (pre.getReg .x11).toNat) := by
  obtain ⟨lower,ranExit,done⟩ := Layout2F.w64_exit_done td p (keyOf td) s pass r nz retained
  obtain ⟨pre,final,steps,cycles,sb,cb,ran,phys,fx,fread⟩:=w64_l2_cap capRaw cap actual l2abi td p pass lower nz done
  have cost : exitCost ((p.card+3)%4)≤5 := by unfold exitCost;split_ifs <;> omega
  refine ⟨pre,final,cycles,?_,cb,?_,fx,fread⟩
  · rw [show fuel=exitCost ((p.card+3)%4)+(steps+(fuel-(exitCost ((p.card+3)%4)+steps))) by omega,
      ranExit _ true, ran _]
    simp [Execution.charge]
  · exact ⟨phys.success,phys.length,phys.noCalls,phys.lower,phys.flush,phys.footer⟩

end TwoPermutationPrototype.GroupedOpening.Layout2V2
