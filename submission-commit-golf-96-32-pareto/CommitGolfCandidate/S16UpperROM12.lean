import CommitGolfCandidate.S16UpperCode
namespace CommitGolfCandidate.S16.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open S16.Fusion (opsAt envRegs)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 2200000
theorem head12 : HeadFacts 12 := by decide +kernel
theorem ctrl12 : CtrlFacts 12 := by decide +kernel
theorem body12 : ∀ j : Fin 192,BodyFacts 12 j := by decide +kernel
theorem head13 : HeadFacts 13 := by decide +kernel
theorem ctrl13 : CtrlFacts 13 := by decide +kernel
theorem body13 : ∀ j : Fin 192,BodyFacts 13 j := by decide +kernel
theorem head14 : HeadFacts 14 := by decide +kernel
theorem ctrl14 : CtrlFacts 14 := by decide +kernel
theorem body14 : ∀ j : Fin 192,BodyFacts 14 j := by decide +kernel
end CommitGolfCandidate.S16.Upper
