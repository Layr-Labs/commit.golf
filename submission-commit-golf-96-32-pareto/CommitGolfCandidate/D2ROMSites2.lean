import CommitGolfCandidate.D2ROMSites0
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
/-- Bound kernel working space by checking fourteen varying tails at a time. -/
private def atTail (j : Fin 126) := listedFast (refPC j+1081) (instructions j.val tailActions)
private def atBlock (b : Fin 9) (k : Fin 14) : Fin 126 := ⟨14*b.val+k.val,by omega⟩
private theorem b0 : ∀ k : Fin 14, atTail (atBlock 0 k) = true := by decide +kernel
private theorem b1 : ∀ k : Fin 14, atTail (atBlock 1 k) = true := by decide +kernel
private theorem b2 : ∀ k : Fin 14, atTail (atBlock 2 k) = true := by decide +kernel
private theorem b3 : ∀ k : Fin 14, atTail (atBlock 3 k) = true := by decide +kernel
private theorem b4 : ∀ k : Fin 14, atTail (atBlock 4 k) = true := by decide +kernel
private theorem b5 : ∀ k : Fin 14, atTail (atBlock 5 k) = true := by decide +kernel
private theorem b6 : ∀ k : Fin 14, atTail (atBlock 6 k) = true := by decide +kernel
private theorem b7 : ∀ k : Fin 14, atTail (atBlock 7 k) = true := by decide +kernel
private theorem b8 : ∀ k : Fin 14, atTail (atBlock 8 k) = true := by decide +kernel

private theorem allBlocks (b : Fin 9) : ∀ k, atTail (atBlock b k) = true := by
  fin_cases b
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8

theorem tailSites (j : Fin 126) : listedFast (refPC j+1081) (instructions j.val tailActions) = true := by
  let b : Fin 9 := ⟨j.val/14,by omega⟩
  let k : Fin 14 := ⟨j.val%14,by omega⟩
  have split : atBlock b k = j := Fin.ext (Nat.div_add_mod j.val 14)
  change atTail j = true
  exact split ▸ allBlocks b k
end CommitGolfCandidate.RungD.Tile
