import CommitGolfCandidate.D2Chunks
import CommitGolfCandidate.D2CoreFull
import CommitGolfCandidate.D2BumpSites
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
private theorem ex42 : listedFast (refPC ⟨42, by decide⟩) (instructions 42 fullCore) = true := by decide +kernel
private theorem ex43 : listedFast (refPC ⟨43, by decide⟩) (instructions 43 fullCore) = true := by decide +kernel
private theorem ex44 : listedFast (refPC ⟨44, by decide⟩) (instructions 44 fullCore) = true := by decide +kernel
private theorem ex45 : listedFast (refPC ⟨45, by decide⟩) (instructions 45 fullCore) = true := by decide +kernel
private theorem ex46 : listedFast (refPC ⟨46, by decide⟩) (instructions 46 fullCore) = true := by decide +kernel
private theorem ex47 : listedFast (refPC ⟨47, by decide⟩) (instructions 47 fullCore) = true := by decide +kernel
private theorem ex48 : listedFast (refPC ⟨48, by decide⟩) (instructions 48 fullCore) = true := by decide +kernel
private theorem ex49 : listedFast (refPC ⟨49, by decide⟩) (instructions 49 fullCore) = true := by decide +kernel
private theorem ex50 : listedFast (refPC ⟨50, by decide⟩) (instructions 50 fullCore) = true := by decide +kernel
private theorem ex51 : listedFast (refPC ⟨51, by decide⟩) (instructions 51 fullCore) = true := by decide +kernel
private theorem ex52 : listedFast (refPC ⟨52, by decide⟩) (instructions 52 fullCore) = true := by decide +kernel
private theorem ex53 : listedFast (refPC ⟨53, by decide⟩) (instructions 53 fullCore) = true := by decide +kernel
private theorem ex54 : listedFast (refPC ⟨54, by decide⟩) (instructions 54 fullCore) = true := by decide +kernel
private theorem ex55 : listedFast (refPC ⟨55, by decide⟩) (instructions 55 fullCore) = true := by decide +kernel
private theorem ex56 : listedFast (refPC ⟨56, by decide⟩) (instructions 56 fullCore) = true := by decide +kernel
private theorem ex57 : listedFast (refPC ⟨57, by decide⟩) (instructions 57 fullCore) = true := by decide +kernel
private theorem ex58 : listedFast (refPC ⟨58, by decide⟩) (instructions 58 fullCore) = true := by decide +kernel
private theorem ex59 : listedFast (refPC ⟨59, by decide⟩) (instructions 59 fullCore) = true := by decide +kernel
private theorem ex60 : listedFast (refPC ⟨60, by decide⟩) (instructions 60 fullCore) = true := by decide +kernel
private theorem ex61 : listedFast (refPC ⟨61, by decide⟩) (instructions 61 fullCore) = true := by decide +kernel
private theorem ex62 : listedFast (refPC ⟨62, by decide⟩) (instructions 62 fullCore) = true := by decide +kernel
private theorem ex63 : listedFast (refPC ⟨63, by decide⟩) (instructions 63 fullCore) = true := by decide +kernel
private theorem ex64 : listedFast (refPC ⟨64, by decide⟩) (instructions 64 fullCore) = true := by decide +kernel
private theorem ex65 : listedFast (refPC ⟨65, by decide⟩) (instructions 65 fullCore) = true := by decide +kernel
private theorem ex66 : listedFast (refPC ⟨66, by decide⟩) (instructions 66 fullCore) = true := by decide +kernel
private theorem ex67 : listedFast (refPC ⟨67, by decide⟩) (instructions 67 fullCore) = true := by decide +kernel
private theorem ex68 : listedFast (refPC ⟨68, by decide⟩) (instructions 68 fullCore) = true := by decide +kernel
private theorem ex69 : listedFast (refPC ⟨69, by decide⟩) (instructions 69 fullCore) = true := by decide +kernel
private theorem ex70 : listedFast (refPC ⟨70, by decide⟩) (instructions 70 fullCore) = true := by decide +kernel
private theorem ex71 : listedFast (refPC ⟨71, by decide⟩) (instructions 71 fullCore) = true := by decide +kernel
private theorem ex72 : listedFast (refPC ⟨72, by decide⟩) (instructions 72 fullCore) = true := by decide +kernel
private theorem ex73 : listedFast (refPC ⟨73, by decide⟩) (instructions 73 fullCore) = true := by decide +kernel
private theorem ex74 : listedFast (refPC ⟨74, by decide⟩) (instructions 74 fullCore) = true := by decide +kernel
private theorem ex75 : listedFast (refPC ⟨75, by decide⟩) (instructions 75 fullCore) = true := by decide +kernel
private theorem ex76 : listedFast (refPC ⟨76, by decide⟩) (instructions 76 fullCore) = true := by decide +kernel
private theorem ex77 : listedFast (refPC ⟨77, by decide⟩) (instructions 77 fullCore) = true := by decide +kernel
private theorem ex78 : listedFast (refPC ⟨78, by decide⟩) (instructions 78 fullCore) = true := by decide +kernel
private theorem ex79 : listedFast (refPC ⟨79, by decide⟩) (instructions 79 fullCore) = true := by decide +kernel
private theorem ex80 : listedFast (refPC ⟨80, by decide⟩) (instructions 80 fullCore) = true := by decide +kernel
private theorem ex81 : listedFast (refPC ⟨81, by decide⟩) (instructions 81 fullCore) = true := by decide +kernel
private theorem ex82 : listedFast (refPC ⟨82, by decide⟩) (instructions 82 fullCore) = true := by decide +kernel
private theorem ex83 : listedFast (refPC ⟨83, by decide⟩) (instructions 83 fullCore) = true := by decide +kernel
theorem bulkBlock1 : ∀ g : Fin 42, listedFast (refPC ⟨42 + g.val, by omega⟩) (instructions (42 + g.val) fullCore) = true := by
  intro g; fin_cases g
  · exact ex42
  · exact ex43
  · exact ex44
  · exact ex45
  · exact ex46
  · exact ex47
  · exact ex48
  · exact ex49
  · exact ex50
  · exact ex51
  · exact ex52
  · exact ex53
  · exact ex54
  · exact ex55
  · exact ex56
  · exact ex57
  · exact ex58
  · exact ex59
  · exact ex60
  · exact ex61
  · exact ex62
  · exact ex63
  · exact ex64
  · exact ex65
  · exact ex66
  · exact ex67
  · exact ex68
  · exact ex69
  · exact ex70
  · exact ex71
  · exact ex72
  · exact ex73
  · exact ex74
  · exact ex75
  · exact ex76
  · exact ex77
  · exact ex78
  · exact ex79
  · exact ex80
  · exact ex81
  · exact ex82
  · exact ex83
end CommitGolfCandidate.RungD.Tile
