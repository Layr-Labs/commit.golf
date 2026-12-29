import CommitGolfCandidate.D2ROMSites0
import CommitGolfCandidate.D2ROMSites1
import CommitGolfCandidate.D2ROMSites2
import CommitGolfCandidate.D2CoreRagged
import CommitGolfCandidate.RDGroup
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
private theorem joinListed {p : Nat} {xs ys : List Instr} (left : listed p xs = true)
    (right : listed (p+xs.length) ys = true) : listed p (xs++ys) = true := by
  apply List.all_eq_true.mpr
  intro i _
  by_cases early:i.val<xs.length
  · rw [List.getElem_append_left early]
    exact List.all_eq_true.mp left ⟨i.val,early⟩ (List.mem_finRange ..)
  · have hi : i.val < xs.length+ys.length := lt_of_lt_of_eq i.isLt List.length_append
    rw [List.getElem_append_right (by omega)]
    have h:=List.all_eq_true.mp right ⟨i.val-xs.length,by omega⟩ (List.mem_finRange ..)
    simpa only [Fin.val_mk,show p+xs.length+(i.val-xs.length)=p+i.val by omega] using h

/-- Every physical word is checked: representative instructions by decoding,
    repeated runs by equality of the packed slices at their actual PCs. -/
theorem bulkListed (j : Fin 126) : listed (refPC j) (instructions j.val (coreAt j.val)) := by
  have split : instructions j.val (coreAt j.val) =
      instructions (j.val%7) frontActions ++ instructions (j.val%42) backActions := by
    rw [←frontEq, ←backEq]
    change instructions j.val unifiedCore = _
    rw [instructions,instructions,instructions,←List.flatMap_append]
    unfold frontActions backActions
    rw [List.take_append_drop]
  obtain ⟨len,front⟩ := fronts ⟨j.val%7,by omega⟩
  have tailLen : (instructions (j.val%42) backActions).length=141+turnCharge j.val := by
    have h : (instructions j.val (coreAt j.val)).length=1003+turnCharge j.val := coreLength (fullFacts _) _
    rw [split,List.length_append,len] at h
    omega
  rw [split]
  apply joinListed ((frontMatch j).transfer len (fastSound front))
  rw [len]
  exact (backMatch j).transfer tailLen (fastSound (backs ⟨j.val%42,by omega⟩))

theorem finishListed : ∀ j : Fin 126, listed (refPC j + (1003 + turnCharge j.val)) (instructions j.val (finishOps (j.val % 84))) := by decide +kernel
theorem raggedListed : listed 210060 (instructions 0 raggedCore) ∧ listed 210755 (instructions 0 (finishOps 0)) :=
  ⟨fastSound (by decide +kernel), by decide +kernel⟩
end CommitGolfCandidate.RungD.Tile
