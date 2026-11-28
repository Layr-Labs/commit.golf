import CommitGolfCandidate.S16UpperROM0
import CommitGolfCandidate.S16UpperROM3
import CommitGolfCandidate.S16UpperROM6
import CommitGolfCandidate.S16UpperROM9
import CommitGolfCandidate.S16UpperROM12
import CommitGolfCandidate.S16UpperROM15
namespace CommitGolfCandidate.S16.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open S16.Fusion (opsAt envRegs)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 2200000
theorem headFacts (d : Fin 18) : HeadFacts d := by
  fin_cases d
  · exact head0
  · exact head1
  · exact head2
  · exact head3
  · exact head4
  · exact head5
  · exact head6
  · exact head7
  · exact head8
  · exact head9
  · exact head10
  · exact head11
  · exact head12
  · exact head13
  · exact head14
  · exact head15
  · exact head16
  · exact head17
theorem ctrlFacts (d : Fin 18) : CtrlFacts d := by
  fin_cases d
  · exact ctrl0
  · exact ctrl1
  · exact ctrl2
  · exact ctrl3
  · exact ctrl4
  · exact ctrl5
  · exact ctrl6
  · exact ctrl7
  · exact ctrl8
  · exact ctrl9
  · exact ctrl10
  · exact ctrl11
  · exact ctrl12
  · exact ctrl13
  · exact ctrl14
  · exact ctrl15
  · exact ctrl16
  · exact ctrl17
theorem bodyFacts (d : Fin 18) : ∀ j : Fin 192,BodyFacts d j := by
  fin_cases d
  · exact body0
  · exact body1
  · exact body2
  · exact body3
  · exact body4
  · exact body5
  · exact body6
  · exact body7
  · exact body8
  · exact body9
  · exact body10
  · exact body11
  · exact body12
  · exact body13
  · exact body14
  · exact body15
  · exact body16
  · exact body17
end CommitGolfCandidate.S16.Upper
