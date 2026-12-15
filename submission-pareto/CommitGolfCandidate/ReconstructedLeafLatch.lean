import CommitGolfCandidate.ReconstructedLeafRun

namespace CommitGolfCandidate.Reconstruction.LeafLatch
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64
open LeafModel LeafMacros CommitWindows LeafContent LeafPrelude Generator LeafLane CommitBlocks CommitSetup
set_option maxRecDepth 16384

def latchCode : List Instr := [.ADD .x19 .x19 .x14]
def left (i : Index) := 4095-(tileOf i).val
/-- x20 holds the anchor value reached after the last tile. -/
def finalAnchor : Word := BitVec.ofNat 64 5368716064
def nextModel (m : Model) (i : Index) := m.set .x19 (wordAddress (center i+512))

theorem next_mem (m : Model) (i : Index) : (nextModel m i).mem=m.mem := rfl
theorem next_reg (m : Model) (i : Index) (r : Reg) (a : r≠.x19) :
    (nextModel m i).reg r = m.reg r := by simp only [nextModel,Model.set,Ne.symm a,false_and,ite_false]

private theorem ops (o : Oracle) (m : Model) (i : Index) (anchor : m.reg .x19 = wordAddress (center i))
    (stride : m.reg .x14 = wordAddress 512) :
    Contract o latchCode m (nextModel m i) :=
  LeafModel.add _ _ _ _ _ _ (by rw [anchor,stride,← wordAddress_add])

/-- At the last slot of a tile the advanced anchor equals x20 exactly after the last tile. -/
theorem final_iff (i : Index) (last : slot i+1=4096) :
    wordAddress (center i+512) = finalAnchor ↔ left i=0 := by
  have t := (tileOf i).isLt
  have c : center i+512 = heapBase+4096*4*((tileOf i).val+1)+256 := by
    unfold center; rw [show slot i = 4095 by omega]; omega
  rw [c]
  unfold wordAddress finalAnchor left heapBase
  constructor
  · intro h
    have w := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at w
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at w
    omega
  · intro h
    have e : (tileOf i).val = 4095 := by omega
    rw [e]

private theorem branch (o : Oracle) (s : MachineState) (pc : s.pc = addr 52981) (v : Word)
    (anchor : s.getReg .x19 = v) (count : s.getReg .x20 = finalAnchor) :
    CommitExact.Segment o im 1 s (s.setPC (if v=finalAnchor then addr 53016 else addr 52982)) := by
  apply CommitExact.plain o im _ _ (.base (.BEQ .x19 .x20 140)) (fetch_at 52981 _ rfl s pc)
  change some (if s.getReg .x19 == s.getReg .x20 then s.setPC (s.pc+signExtend13 140) else s.setPC (s.pc+4)) = _
  rw [anchor,count,pc]
  by_cases z : v=finalAnchor
  · rw [z,beq_self_eq_true,if_pos rfl,if_pos rfl]; rfl
  · have nz : (v == finalAnchor) = false := beq_eq_false_iff_ne.mpr z
    rw [nz,if_neg z]
    rfl

private theorem jump (o : Oracle) (s : MachineState) (pc : s.pc = addr 52982) :
    CommitExact.Segment o im 1 s (s.setPC (addr 21)) := by
  apply CommitExact.plain o im _ _ (.base (.JAL .x0 1885308)) (fetch_at 52982 _ rfl s pc)
  change some (s.setPC (s.pc+signExtend21 1885308)) = _
  rw [pc]; rfl

/-- At the final leaf of each tile the loop latch advances the heap anchor and compares it
with x20. The branch on the last tile enters the parent program. -/
theorem run (o : Oracle) (m : Model) (i : Index) (s : MachineState) (pc : s.pc=addr 52980)
    (fits : Fits s m) (last : slot i+1=4096) (anchor : m.reg .x19=wordAddress (center i))
    (stride : m.reg .x14=wordAddress 512)
    (count : m.reg .x20=finalAnchor) :
    ∃ t, CommitExact.Segment o im (if left i=0 then 2 else 3) s t ∧ Fits t (nextModel m i) ∧
      t.pc= (if left i=0 then addr 53016 else addr 21) := by
  obtain ⟨t,trace,ht⟩ := ops o m i anchor stride s fits
  have seg := trace.segment 52980 pc (by decide +kernel)
  change CommitExact.Segment o im 1 s t at seg
  have loc : t.pc=addr 52981 := trace.next_pc _ pc
  let v := wordAddress (center i+512)
  have actual : t.getReg .x19=v := ht.registers _
  have cnt : t.getReg .x20=finalAnchor := (ht.registers _).trans ((next_reg m i .x20 (by decide)).trans count)
  have br := branch o t loc v actual cnt
  have zero := final_iff i last
  by_cases z : left i=0
  · rw [if_pos (zero.mpr z)] at br
    exact ⟨_,by simpa only [z,ite_true] using CommitExact.compose seg br,ht.pc _,by simp [z,MachineState.setPC]⟩
  · rw [if_neg (mt zero.mp z)] at br
    have j := jump o (t.setPC (addr 52982)) rfl
    exact ⟨_,by simpa only [z,ite_false] using CommitExact.compose (CommitExact.compose seg br) j,
      (ht.pc _).pc _,by simp [z,MachineState.setPC]⟩

end CommitGolfCandidate.Reconstruction.LeafLatch
