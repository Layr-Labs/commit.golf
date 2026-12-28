import CommitGolfCandidate.C20F.Memory
import CommitGolfCandidate.C20F.Length
import CommitGolfCandidate.C20F.Frontier

/-! The row-free checker prefix for C20C's RecordedPaths proof. -/
namespace C20F
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C C20E GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (proofBase)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- Assemble the machine facts at the first record. The two streams have not
consumed any fields. No decoding or honesty property of the payload is used. -/
theorem at_record {x : CheckInput} {s t : MachineState}
    (scan : ScanState x.positions.card x.proof.length (sortedGroups x.positions)
      (frontier x.positions) s)
    (frame : C19B.Op.high (checkStart x) s) (mem : t.mem = s.mem)
    (regs : Registers x.positions t) :
    PreRecord x (frontier x.positions).length t := by
  have high : C19B.Op.high (checkStart x) t :=
    fun b hb => (congrFun mem b).trans (frame b hb)
  have input := pending_init x high
  have marks : C19B.Op.Marks t (sortedGroups x.positions) := by
    intro d n hd b
    have eq : C19B.Op.flag t n = C19B.Op.flag (shadow s) n := by
      unfold C19B.Op.flag C19B.mb MachineState.getByte MachineState.getMem
      rw [mem]
      rfl
    exact eq.trans (scan.marks d n hd b)
  have queue : C20B.Queue t 8192 (frontier x.positions) := scan.core.values.congr mem
  have start : 8*(bitStart x.positions/64) =
      34359738368+384*x.positions.card+24*(frontier x.positions).length := by
    unfold bitStart C19B.Op.origin
    omega
  have off : bitStart x.positions%64 = 0 := by
    unfold bitStart C19B.Op.origin
    omega
  refine ⟨regs.pc,regs.common.x5,regs.common.x8,regs.common.x9,regs.x14,regs.common.x15,
    regs.x16,regs.x18,regs.x20,regs.x21,?_,?_,(front_limit x.positions).trans (by decide),
    records_present input,records_cover input,occupied marks,listed queue,?_,root_at high⟩
  · rw [regs.common.x22,start]
  · rw [regs.common.x23,off];rfl
  · intro n hn
    rw [slots_zero high n hn]
    exact ⟨by positivity, by decide⟩

/-- The exact C20C interface. Both alternatives run the actual check image
from the ABI initial state, emit no rows and keep the original oracle. -/
theorem pre_record : C20C.PreRecordSpec := by
  intro o x valid pos
  obtain ⟨s,r,pc,scan,frame⟩ := mark_scan o x pos
  by_cases eq : x.proof.length = expected x.positions
  · have sc := scan
    rw [eq] at sc
    obtain ⟨t,rt,mem,regs⟩ := length_pass o pc sc
    exact Or.inr ⟨t,_,r.trans rt,at_record scan frame mem regs⟩
  · obtain ⟨t,rt,a⟩ := length_fail o pc scan valid eq
    exact Or.inl ⟨t,r.trans rt,a⟩

end C20F
