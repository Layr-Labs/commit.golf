import CommitGolfCandidate.D2Chunks
import CommitGolfCandidate.D2CoreFull
import CommitGolfCandidate.D2BumpSites
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
private theorem ex0 : listedFast (refPC ⟨0, by decide⟩) (instructions 0 fullCore) = true := by decide +kernel
private theorem ex1 : listedFast (refPC ⟨1, by decide⟩) (instructions 1 fullCore) = true := by decide +kernel
private theorem ex2 : listedFast (refPC ⟨2, by decide⟩) (instructions 2 fullCore) = true := by decide +kernel
private theorem ex3 : listedFast (refPC ⟨3, by decide⟩) (instructions 3 fullCore) = true := by decide +kernel
private theorem ex4 : listedFast (refPC ⟨4, by decide⟩) (instructions 4 fullCore) = true := by decide +kernel
private theorem ex5 : listedFast (refPC ⟨5, by decide⟩) (instructions 5 fullCore) = true := by decide +kernel
private theorem ex6 : listedFast (refPC ⟨6, by decide⟩) (instructions 6 fullCore) = true := by decide +kernel
private theorem ex7 : listedFast (refPC ⟨7, by decide⟩) (instructions 7 fullCore) = true := by decide +kernel
private theorem ex8 : listedFast (refPC ⟨8, by decide⟩) (instructions 8 fullCore) = true := by decide +kernel
private theorem ex9 : listedFast (refPC ⟨9, by decide⟩) (instructions 9 fullCore) = true := by decide +kernel
private theorem ex10 : listedFast (refPC ⟨10, by decide⟩) (instructions 10 fullCore) = true := by decide +kernel
private theorem ex11 : listedFast (refPC ⟨11, by decide⟩) (instructions 11 fullCore) = true := by decide +kernel
private theorem ex12 : listedFast (refPC ⟨12, by decide⟩) (instructions 12 fullCore) = true := by decide +kernel
private theorem ex13 : listedFast (refPC ⟨13, by decide⟩) (instructions 13 fullCore) = true := by decide +kernel
private theorem ex14 : listedFast (refPC ⟨14, by decide⟩) (instructions 14 fullCore) = true := by decide +kernel
private theorem ex15 : listedFast (refPC ⟨15, by decide⟩) (instructions 15 fullCore) = true := by decide +kernel
private theorem ex16 : listedFast (refPC ⟨16, by decide⟩) (instructions 16 fullCore) = true := by decide +kernel
private theorem ex17 : listedFast (refPC ⟨17, by decide⟩) (instructions 17 fullCore) = true := by decide +kernel
private theorem ex18 : listedFast (refPC ⟨18, by decide⟩) (instructions 18 fullCore) = true := by decide +kernel
private theorem ex19 : listedFast (refPC ⟨19, by decide⟩) (instructions 19 fullCore) = true := by decide +kernel
private theorem ex20 : listedFast (refPC ⟨20, by decide⟩) (instructions 20 fullCore) = true := by decide +kernel
private theorem ex21 : listedFast (refPC ⟨21, by decide⟩) (instructions 21 fullCore) = true := by decide +kernel
private theorem ex22 : listedFast (refPC ⟨22, by decide⟩) (instructions 22 fullCore) = true := by decide +kernel
private theorem ex23 : listedFast (refPC ⟨23, by decide⟩) (instructions 23 fullCore) = true := by decide +kernel
private theorem ex24 : listedFast (refPC ⟨24, by decide⟩) (instructions 24 fullCore) = true := by decide +kernel
private theorem ex25 : listedFast (refPC ⟨25, by decide⟩) (instructions 25 fullCore) = true := by decide +kernel
private theorem ex26 : listedFast (refPC ⟨26, by decide⟩) (instructions 26 fullCore) = true := by decide +kernel
private theorem ex27 : listedFast (refPC ⟨27, by decide⟩) (instructions 27 fullCore) = true := by decide +kernel
private theorem ex28 : listedFast (refPC ⟨28, by decide⟩) (instructions 28 fullCore) = true := by decide +kernel
private theorem ex29 : listedFast (refPC ⟨29, by decide⟩) (instructions 29 fullCore) = true := by decide +kernel
private theorem ex30 : listedFast (refPC ⟨30, by decide⟩) (instructions 30 fullCore) = true := by decide +kernel
private theorem ex31 : listedFast (refPC ⟨31, by decide⟩) (instructions 31 fullCore) = true := by decide +kernel
private theorem ex32 : listedFast (refPC ⟨32, by decide⟩) (instructions 32 fullCore) = true := by decide +kernel
private theorem ex33 : listedFast (refPC ⟨33, by decide⟩) (instructions 33 fullCore) = true := by decide +kernel
private theorem ex34 : listedFast (refPC ⟨34, by decide⟩) (instructions 34 fullCore) = true := by decide +kernel
private theorem ex35 : listedFast (refPC ⟨35, by decide⟩) (instructions 35 fullCore) = true := by decide +kernel
private theorem ex36 : listedFast (refPC ⟨36, by decide⟩) (instructions 36 fullCore) = true := by decide +kernel
private theorem ex37 : listedFast (refPC ⟨37, by decide⟩) (instructions 37 fullCore) = true := by decide +kernel
private theorem ex38 : listedFast (refPC ⟨38, by decide⟩) (instructions 38 fullCore) = true := by decide +kernel
private theorem ex39 : listedFast (refPC ⟨39, by decide⟩) (instructions 39 fullCore) = true := by decide +kernel
private theorem ex40 : listedFast (refPC ⟨40, by decide⟩) (instructions 40 fullCore) = true := by decide +kernel
private theorem ex41 : listedFast (refPC ⟨41, by decide⟩) (instructions 41 fullCore) = true := by decide +kernel
theorem bulkBlock0 : ∀ g : Fin 42, listedFast (refPC ⟨0 + g.val, by omega⟩) (instructions (0 + g.val) fullCore) = true := by
  intro g; fin_cases g
  · exact ex0
  · exact ex1
  · exact ex2
  · exact ex3
  · exact ex4
  · exact ex5
  · exact ex6
  · exact ex7
  · exact ex8
  · exact ex9
  · exact ex10
  · exact ex11
  · exact ex12
  · exact ex13
  · exact ex14
  · exact ex15
  · exact ex16
  · exact ex17
  · exact ex18
  · exact ex19
  · exact ex20
  · exact ex21
  · exact ex22
  · exact ex23
  · exact ex24
  · exact ex25
  · exact ex26
  · exact ex27
  · exact ex28
  · exact ex29
  · exact ex30
  · exact ex31
  · exact ex32
  · exact ex33
  · exact ex34
  · exact ex35
  · exact ex36
  · exact ex37
  · exact ex38
  · exact ex39
  · exact ex40
  · exact ex41
end CommitGolfCandidate.RungD.Tile
