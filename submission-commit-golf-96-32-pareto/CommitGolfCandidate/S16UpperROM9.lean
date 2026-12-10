import CommitGolfCandidate.S16UpperCode
namespace CommitGolfCandidate.S16.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open S16.Fusion (opsAt envRegs)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 2200000
theorem head9 : HeadFacts 9 := by decide +kernel
theorem ctrl9 : CtrlFacts 9 := by decide +kernel
theorem body9 : ∀ j : Fin 192,BodyFacts 9 j := by decide +kernel
theorem head10 : HeadFacts 10 := by decide +kernel
theorem ctrl10 : CtrlFacts 10 := by decide +kernel
theorem body10 : ∀ j : Fin 192,BodyFacts 10 j := by decide +kernel
theorem head11 : HeadFacts 11 := by decide +kernel
theorem ctrl11 : CtrlFacts 11 := by decide +kernel
theorem body11 : ∀ j : Fin 192,BodyFacts 11 j := by decide +kernel
end CommitGolfCandidate.S16.Upper
