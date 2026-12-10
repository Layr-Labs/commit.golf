import CommitGolfCandidate.S16UpperCode
namespace CommitGolfCandidate.S16.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open S16.Fusion (opsAt envRegs)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 2200000
theorem head3 : HeadFacts 3 := by decide +kernel
theorem ctrl3 : CtrlFacts 3 := by decide +kernel
theorem body3 : ∀ j : Fin 192,BodyFacts 3 j := by decide +kernel
theorem head4 : HeadFacts 4 := by decide +kernel
theorem ctrl4 : CtrlFacts 4 := by decide +kernel
theorem body4 : ∀ j : Fin 192,BodyFacts 4 j := by decide +kernel
theorem head5 : HeadFacts 5 := by decide +kernel
theorem ctrl5 : CtrlFacts 5 := by decide +kernel
theorem body5 : ∀ j : Fin 192,BodyFacts 5 j := by decide +kernel
end CommitGolfCandidate.S16.Upper
