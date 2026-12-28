import CommitGolfCandidate.S16UpperCode
namespace CommitGolfCandidate.S16.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open S16.Fusion (opsAt envRegs)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 2200000
theorem head0 : HeadFacts 0 := by decide +kernel
theorem ctrl0 : CtrlFacts 0 := by decide +kernel
theorem body0 : ∀ j : Fin 192,BodyFacts 0 j := by decide +kernel
theorem head1 : HeadFacts 1 := by decide +kernel
theorem ctrl1 : CtrlFacts 1 := by decide +kernel
theorem body1 : ∀ j : Fin 192,BodyFacts 1 j := by decide +kernel
theorem head2 : HeadFacts 2 := by decide +kernel
theorem ctrl2 : CtrlFacts 2 := by decide +kernel
theorem body2 : ∀ j : Fin 192,BodyFacts 2 j := by decide +kernel
end CommitGolfCandidate.S16.Upper
