import CommitGolfCandidate.S16UpperCode
namespace CommitGolfCandidate.S16.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open S16.Fusion (opsAt envRegs)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 2200000
theorem head15 : HeadFacts 15 := by decide +kernel
theorem ctrl15 : CtrlFacts 15 := by decide +kernel
theorem body15 : ∀ j : Fin 192,BodyFacts 15 j := by decide +kernel
theorem head16 : HeadFacts 16 := by decide +kernel
theorem ctrl16 : CtrlFacts 16 := by decide +kernel
theorem body16 : ∀ j : Fin 192,BodyFacts 16 j := by decide +kernel
theorem head17 : HeadFacts 17 := by decide +kernel
theorem ctrl17 : CtrlFacts 17 := by decide +kernel
theorem body17 : ∀ j : Fin 192,BodyFacts 17 j := by decide +kernel
end CommitGolfCandidate.S16.Upper
