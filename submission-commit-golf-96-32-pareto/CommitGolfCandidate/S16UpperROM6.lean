import CommitGolfCandidate.S16UpperCode
namespace CommitGolfCandidate.S16.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open S16.Fusion (opsAt envRegs)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 2200000
theorem head6 : HeadFacts 6 := by decide +kernel
theorem ctrl6 : CtrlFacts 6 := by decide +kernel
theorem body6 : ∀ j : Fin 192,BodyFacts 6 j := by decide +kernel
theorem head7 : HeadFacts 7 := by decide +kernel
theorem ctrl7 : CtrlFacts 7 := by decide +kernel
theorem body7 : ∀ j : Fin 192,BodyFacts 7 j := by decide +kernel
theorem head8 : HeadFacts 8 := by decide +kernel
theorem ctrl8 : CtrlFacts 8 := by decide +kernel
theorem body8 : ∀ j : Fin 192,BodyFacts 8 j := by decide +kernel
end CommitGolfCandidate.S16.Upper
