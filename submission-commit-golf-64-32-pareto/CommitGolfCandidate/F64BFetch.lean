import CommitGolfCandidate.F64BSites0
import CommitGolfCandidate.F64BSites8
import CommitGolfCandidate.F64BSites16
import CommitGolfCandidate.F64BSites24
import CommitGolfCandidate.F64BSites32
import CommitGolfCandidate.F64BSites40
import CommitGolfCandidate.F64BSites48
import CommitGolfCandidate.F64BSites56
import CommitGolfCandidate.F64BSites64
import CommitGolfCandidate.F64BSites72
import CommitGolfCandidate.F64BSites80
import CommitGolfCandidate.F64BSites88
import CommitGolfCandidate.F64BSites96
import CommitGolfCandidate.F64BSites104
import CommitGolfCandidate.F64BSites112
import CommitGolfCandidate.F64BSites120
set_option Elab.async false
namespace CommitGolfCandidate.F64.BSites
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
theorem groups (g : Nat) (hg : g<128) : groupOK g := by
  interval_cases g
  · exact verified0
  · exact verified1
  · exact verified2
  · exact verified3
  · exact verified4
  · exact verified5
  · exact verified6
  · exact verified7
  · exact verified8
  · exact verified9
  · exact verified10
  · exact verified11
  · exact verified12
  · exact verified13
  · exact verified14
  · exact verified15
  · exact verified16
  · exact verified17
  · exact verified18
  · exact verified19
  · exact verified20
  · exact verified21
  · exact verified22
  · exact verified23
  · exact verified24
  · exact verified25
  · exact verified26
  · exact verified27
  · exact verified28
  · exact verified29
  · exact verified30
  · exact verified31
  · exact verified32
  · exact verified33
  · exact verified34
  · exact verified35
  · exact verified36
  · exact verified37
  · exact verified38
  · exact verified39
  · exact verified40
  · exact verified41
  · exact verified42
  · exact verified43
  · exact verified44
  · exact verified45
  · exact verified46
  · exact verified47
  · exact verified48
  · exact verified49
  · exact verified50
  · exact verified51
  · exact verified52
  · exact verified53
  · exact verified54
  · exact verified55
  · exact verified56
  · exact verified57
  · exact verified58
  · exact verified59
  · exact verified60
  · exact verified61
  · exact verified62
  · exact verified63
  · exact verified64
  · exact verified65
  · exact verified66
  · exact verified67
  · exact verified68
  · exact verified69
  · exact verified70
  · exact verified71
  · exact verified72
  · exact verified73
  · exact verified74
  · exact verified75
  · exact verified76
  · exact verified77
  · exact verified78
  · exact verified79
  · exact verified80
  · exact verified81
  · exact verified82
  · exact verified83
  · exact verified84
  · exact verified85
  · exact verified86
  · exact verified87
  · exact verified88
  · exact verified89
  · exact verified90
  · exact verified91
  · exact verified92
  · exact verified93
  · exact verified94
  · exact verified95
  · exact verified96
  · exact verified97
  · exact verified98
  · exact verified99
  · exact verified100
  · exact verified101
  · exact verified102
  · exact verified103
  · exact verified104
  · exact verified105
  · exact verified106
  · exact verified107
  · exact verified108
  · exact verified109
  · exact verified110
  · exact verified111
  · exact verified112
  · exact verified113
  · exact verified114
  · exact verified115
  · exact verified116
  · exact verified117
  · exact verified118
  · exact verified119
  · exact verified120
  · exact verified121
  · exact verified122
  · exact verified123
  · exact verified124
  · exact verified125
  · exact verified126
  · exact verified127
theorem groupFetch (g j : Nat) (hg : g<128) (hj : j<196)
    (st : MachineState) (ip : site (groupStart g+j) st) :
    fetch (F64BImage.submission.image .commit) st = decodeInstruction (opWord (g%32) j) := by
  rw [fetched (by unfold groupStart; omega) ip]
  exact congrArg decodeInstruction (groups g hg ⟨j,hj⟩)
end CommitGolfCandidate.F64.BSites
