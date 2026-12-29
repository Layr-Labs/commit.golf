import CommitGolfCandidate.D2Chunks
import CommitGolfCandidate.D2CoreFull
import CommitGolfCandidate.D2BumpSites
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
private theorem ex84 : listedFast (refPC ⟨84, by decide⟩) (instructions 84 (coreAt 84)) = true := by decide +kernel
private theorem ex85 : listedFast (refPC ⟨85, by decide⟩) (instructions 85 (coreAt 85)) = true := by decide +kernel
private theorem ex86 : listedFast (refPC ⟨86, by decide⟩) (instructions 86 (coreAt 86)) = true := by decide +kernel
private theorem ex87 : listedFast (refPC ⟨87, by decide⟩) (instructions 87 (coreAt 87)) = true := by decide +kernel
private theorem ex88 : listedFast (refPC ⟨88, by decide⟩) (instructions 88 (coreAt 88)) = true := by decide +kernel
private theorem ex89 : listedFast (refPC ⟨89, by decide⟩) (instructions 89 (coreAt 89)) = true := by decide +kernel
private theorem ex90 : listedFast (refPC ⟨90, by decide⟩) (instructions 90 (coreAt 90)) = true := by decide +kernel
private theorem ex91 : listedFast (refPC ⟨91, by decide⟩) (instructions 91 (coreAt 91)) = true := by decide +kernel
private theorem ex92 : listedFast (refPC ⟨92, by decide⟩) (instructions 92 (coreAt 92)) = true := by decide +kernel
private theorem ex93 : listedFast (refPC ⟨93, by decide⟩) (instructions 93 (coreAt 93)) = true := by decide +kernel
private theorem ex94 : listedFast (refPC ⟨94, by decide⟩) (instructions 94 (coreAt 94)) = true := by decide +kernel
private theorem ex95 : listedFast (refPC ⟨95, by decide⟩) (instructions 95 (coreAt 95)) = true := by decide +kernel
private theorem ex96 : listedFast (refPC ⟨96, by decide⟩) (instructions 96 (coreAt 96)) = true := by decide +kernel
private theorem ex97 : listedFast (refPC ⟨97, by decide⟩) (instructions 97 (coreAt 97)) = true := by decide +kernel
private theorem ex98 : listedFast (refPC ⟨98, by decide⟩) (instructions 98 (coreAt 98)) = true := by decide +kernel
private theorem ex99 : listedFast (refPC ⟨99, by decide⟩) (instructions 99 (coreAt 99)) = true := by decide +kernel
private theorem ex100 : listedFast (refPC ⟨100, by decide⟩) (instructions 100 (coreAt 100)) = true := by decide +kernel
private theorem ex101 : listedFast (refPC ⟨101, by decide⟩) (instructions 101 (coreAt 101)) = true := by decide +kernel
private theorem ex102 : listedFast (refPC ⟨102, by decide⟩) (instructions 102 (coreAt 102)) = true := by decide +kernel
private theorem ex103 : listedFast (refPC ⟨103, by decide⟩) (instructions 103 (coreAt 103)) = true := by decide +kernel
private theorem ex104 : listedFast (refPC ⟨104, by decide⟩) (instructions 104 (coreAt 104)) = true := by decide +kernel
private theorem ex105 : listedFast (refPC ⟨105, by decide⟩) (instructions 105 (coreAt 105)) = true := by decide +kernel
private theorem ex106 : listedFast (refPC ⟨106, by decide⟩) (instructions 106 (coreAt 106)) = true := by decide +kernel
private theorem ex107 : listedFast (refPC ⟨107, by decide⟩) (instructions 107 (coreAt 107)) = true := by decide +kernel
private theorem ex108 : listedFast (refPC ⟨108, by decide⟩) (instructions 108 (coreAt 108)) = true := by decide +kernel
private theorem ex109 : listedFast (refPC ⟨109, by decide⟩) (instructions 109 (coreAt 109)) = true := by decide +kernel
private theorem ex110 : listedFast (refPC ⟨110, by decide⟩) (instructions 110 (coreAt 110)) = true := by decide +kernel
private theorem ex111 : listedFast (refPC ⟨111, by decide⟩) (instructions 111 (coreAt 111)) = true := by decide +kernel
private theorem ex112 : listedFast (refPC ⟨112, by decide⟩) (instructions 112 (coreAt 112)) = true := by decide +kernel
private theorem ex113 : listedFast (refPC ⟨113, by decide⟩) (instructions 113 (coreAt 113)) = true := by decide +kernel
private theorem ex114 : listedFast (refPC ⟨114, by decide⟩) (instructions 114 (coreAt 114)) = true := by decide +kernel
private theorem ex115 : listedFast (refPC ⟨115, by decide⟩) (instructions 115 (coreAt 115)) = true := by decide +kernel
private theorem ex116 : listedFast (refPC ⟨116, by decide⟩) (instructions 116 (coreAt 116)) = true := by decide +kernel
private theorem ex117 : listedFast (refPC ⟨117, by decide⟩) (instructions 117 (coreAt 117)) = true := by decide +kernel
private theorem ex118 : listedFast (refPC ⟨118, by decide⟩) (instructions 118 (coreAt 118)) = true := by decide +kernel
private theorem ex119 : listedFast (refPC ⟨119, by decide⟩) (instructions 119 (coreAt 119)) = true := by decide +kernel
private theorem ex120 : listedFast (refPC ⟨120, by decide⟩) (instructions 120 (coreAt 120)) = true := by decide +kernel
private theorem ex121 : listedFast (refPC ⟨121, by decide⟩) (instructions 121 (coreAt 121)) = true := by decide +kernel
private theorem ex122 : listedFast (refPC ⟨122, by decide⟩) (instructions 122 (coreAt 122)) = true := by decide +kernel
private theorem ex123 : listedFast (refPC ⟨123, by decide⟩) (instructions 123 (coreAt 123)) = true := by decide +kernel
private theorem ex124 : listedFast (refPC ⟨124, by decide⟩) (instructions 124 (coreAt 124)) = true := by decide +kernel
private theorem ex125 : listedFast (refPC ⟨125, by decide⟩) (instructions 125 (coreAt 125)) = true := by decide +kernel
theorem bulkBlock2 : ∀ g : Fin 42, listedFast (refPC ⟨84 + g.val, by omega⟩) (instructions (84 + g.val) (coreAt (84 + g.val))) = true := by
  intro g; fin_cases g
  · exact ex84
  · exact ex85
  · exact ex86
  · exact ex87
  · exact ex88
  · exact ex89
  · exact ex90
  · exact ex91
  · exact ex92
  · exact ex93
  · exact ex94
  · exact ex95
  · exact ex96
  · exact ex97
  · exact ex98
  · exact ex99
  · exact ex100
  · exact ex101
  · exact ex102
  · exact ex103
  · exact ex104
  · exact ex105
  · exact ex106
  · exact ex107
  · exact ex108
  · exact ex109
  · exact ex110
  · exact ex111
  · exact ex112
  · exact ex113
  · exact ex114
  · exact ex115
  · exact ex116
  · exact ex117
  · exact ex118
  · exact ex119
  · exact ex120
  · exact ex121
  · exact ex122
  · exact ex123
  · exact ex124
  · exact ex125
end CommitGolfCandidate.RungD.Tile
