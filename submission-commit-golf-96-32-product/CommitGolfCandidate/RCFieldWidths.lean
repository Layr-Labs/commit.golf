import CommitGolfCandidate.S5PackedWords
namespace CommitGolfCandidate.S5Machine.Writer
open CommitGolf
def recordWidths : List Nat := 192::(List.range 15).flatMap fun d=>
  (List.range (S4.radix d-1)).map fun _=>S5.bits d

theorem record_widths (t s ix) :
    (S5.record t s ix true).map Prod.fst=recordWidths := by
  simp [S5.record,recordWidths,List.map_flatMap,List.map_map,Function.comp_def]

end CommitGolfCandidate.S5Machine.Writer
