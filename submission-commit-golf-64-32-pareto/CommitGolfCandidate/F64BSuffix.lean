import CommitGolfCandidate.F64BOpenSites0
import CommitGolfCandidate.F64BOpenSites10
import CommitGolfCandidate.F64BOpenSites20
import CommitGolfCandidate.F64BOpenSites30
import CommitGolfCandidate.F64BOpenSites40
import CommitGolfCandidate.F64BOpenSites50
import CommitGolfCandidate.F64BOpenSites60
import CommitGolfCandidate.F64BOpenSites70
import CommitGolfCandidate.F64BOpenSites80
import CommitGolfCandidate.F64BOpenSites90

namespace CommitGolfCandidate.F64.BOpen
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
theorem tileProof (t : Nat) (bound : t<100) : tileOK t := by
  interval_cases t
  · exact tile0
  · exact tile1
  · exact tile2
  · exact tile3
  · exact tile4
  · exact tile5
  · exact tile6
  · exact tile7
  · exact tile8
  · exact tile9
  · exact tile10
  · exact tile11
  · exact tile12
  · exact tile13
  · exact tile14
  · exact tile15
  · exact tile16
  · exact tile17
  · exact tile18
  · exact tile19
  · exact tile20
  · exact tile21
  · exact tile22
  · exact tile23
  · exact tile24
  · exact tile25
  · exact tile26
  · exact tile27
  · exact tile28
  · exact tile29
  · exact tile30
  · exact tile31
  · exact tile32
  · exact tile33
  · exact tile34
  · exact tile35
  · exact tile36
  · exact tile37
  · exact tile38
  · exact tile39
  · exact tile40
  · exact tile41
  · exact tile42
  · exact tile43
  · exact tile44
  · exact tile45
  · exact tile46
  · exact tile47
  · exact tile48
  · exact tile49
  · exact tile50
  · exact tile51
  · exact tile52
  · exact tile53
  · exact tile54
  · exact tile55
  · exact tile56
  · exact tile57
  · exact tile58
  · exact tile59
  · exact tile60
  · exact tile61
  · exact tile62
  · exact tile63
  · exact tile64
  · exact tile65
  · exact tile66
  · exact tile67
  · exact tile68
  · exact tile69
  · exact tile70
  · exact tile71
  · exact tile72
  · exact tile73
  · exact tile74
  · exact tile75
  · exact tile76
  · exact tile77
  · exact tile78
  · exact tile79
  · exact tile80
  · exact tile81
  · exact tile82
  · exact tile83
  · exact tile84
  · exact tile85
  · exact tile86
  · exact tile87
  · exact tile88
  · exact tile89
  · exact tile90
  · exact tile91
  · exact tile92
  · exact tile93
  · exact tile94
  · exact tile95
  · exact tile96
  · exact tile97
  · exact tile98
  · exact tile99
theorem suffix (n : Nat) (s : MachineState) (hs : inside s.pc=true) :
    execute (F64BImage.submission.image .opening) n s true =
    execute (F64BDonor.submission.image .opening) n s true := by
  apply Eq.symm
  apply (application ?_).executeEq true n s hs
  intro j lo hi
  have e : 13+128*((j-13)/128)+(j-13)%128=j := by omega
  have hv:=tileProof ((j-13)/128) (by omega) ⟨(j-13)%128,by omega⟩
  simpa only [e] using hv (by simpa only [e] using hi)
end CommitGolfCandidate.F64.BOpen
