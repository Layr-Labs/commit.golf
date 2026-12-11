import CommitGolfCandidate.F64LeafSegments

namespace CommitGolfCandidate.F64.BFirstPairs
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
attribute [local irreducible] DetRun

theorem alignSegment {o : Oracle} {im : Image} {steps cycles calls : Nat}
    (s t : MachineState) (start finish target next : Word)
    (r : DetRun o im (Relocate.shift (target - s.pc) s) steps
      (Relocate.shift (target - s.pc) t) cycles calls)
    (src : s.pc = start) (dst : t.pc = finish) (delta : finish + (target-start) = next) :
    DetRun o im (s.setPC target) steps (t.setPC next) cycles calls := by
  rw [shiftedStart, shiftedEnd s t src dst delta] at r
  exact r

theorem alignHead {o : Oracle} {im : Image} {steps cycles calls : Nat}
    (s t : MachineState) (start finish target next : Word)
    (r : DetRun o im s steps (Relocate.shift (target-start) t) cycles calls)
    (dst : t.pc=finish) (delta : finish+(target-start)=next) :
    DetRun o im s steps (t.setPC next) cycles calls := by
  unfold Relocate.shift at r
  rwa [dst, delta] at r

theorem resetSource {o : Oracle} {im : Image} {steps cycles calls : Nat} (s t : MachineState)
    (old target : Word) (r : DetRun o im ((s.setPC old).setPC target) steps t cycles calls) :
    DetRun o im (s.setPC target) steps t cycles calls := by
  exact r

theorem resetTarget {o : Oracle} {im : Image} {s t t' : MachineState} {steps cycles calls : Nat}
    (pc : Word) (r : DetRun o im s steps (t.setPC pc) cycles calls) (h : t=t') :
    DetRun o im s steps (t'.setPC pc) cycles calls := h ▸ r

end CommitGolfCandidate.F64.BFirstPairs
