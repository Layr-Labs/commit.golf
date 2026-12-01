import CommitGolfCandidate.RungARotSites0
import CommitGolfCandidate.RungARotSites6
import CommitGolfCandidate.RungARotSites12
import CommitGolfCandidate.RungARotSites18
import CommitGolfCandidate.RungARotSites24
import CommitGolfCandidate.RungARotSites30
import CommitGolfCandidate.RungARotSites36
import CommitGolfCandidate.RungARotSites42
import CommitGolfCandidate.RungARotSites48
import CommitGolfCandidate.RungARotSites54
import CommitGolfCandidate.RungARotSites60
namespace CommitGolfCandidate.RungA.Rot
open R4 Kernel
set_option Elab.async false
set_option maxRecDepth 12000
theorem bulkSites (j : Nat) (fit : j<66) : Sites bulkAt j full := by
  interval_cases j
  · exact bulkPart0
  · exact bulkPart1
  · exact bulkPart2
  · exact bulkPart3
  · exact bulkPart4
  · exact bulkPart5
  · exact bulkPart6
  · exact bulkPart7
  · exact bulkPart8
  · exact bulkPart9
  · exact bulkPart10
  · exact bulkPart11
  · exact bulkPart12
  · exact bulkPart13
  · exact bulkPart14
  · exact bulkPart15
  · exact bulkPart16
  · exact bulkPart17
  · exact bulkPart18
  · exact bulkPart19
  · exact bulkPart20
  · exact bulkPart21
  · exact bulkPart22
  · exact bulkPart23
  · exact bulkPart24
  · exact bulkPart25
  · exact bulkPart26
  · exact bulkPart27
  · exact bulkPart28
  · exact bulkPart29
  · exact bulkPart30
  · exact bulkPart31
  · exact bulkPart32
  · exact bulkPart33
  · exact bulkPart34
  · exact bulkPart35
  · exact bulkPart36
  · exact bulkPart37
  · exact bulkPart38
  · exact bulkPart39
  · exact bulkPart40
  · exact bulkPart41
  · exact bulkPart42
  · exact bulkPart43
  · exact bulkPart44
  · exact bulkPart45
  · exact bulkPart46
  · exact bulkPart47
  · exact bulkPart48
  · exact bulkPart49
  · exact bulkPart50
  · exact bulkPart51
  · exact bulkPart52
  · exact bulkPart53
  · exact bulkPart54
  · exact bulkPart55
  · exact bulkPart56
  · exact bulkPart57
  · exact bulkPart58
  · exact bulkPart59
  · exact bulkPart60
  · exact bulkPart61
  · exact bulkPart62
  · exact bulkPart63
  · exact bulkPart64
  · exact bulkPart65
theorem lastSites (j : Nat) (fit : j<44) : Sites lastAt j full := by
  interval_cases j
  · exact lastPart0
  · exact lastPart1
  · exact lastPart2
  · exact lastPart3
  · exact lastPart4
  · exact lastPart5
  · exact lastPart6
  · exact lastPart7
  · exact lastPart8
  · exact lastPart9
  · exact lastPart10
  · exact lastPart11
  · exact lastPart12
  · exact lastPart13
  · exact lastPart14
  · exact lastPart15
  · exact lastPart16
  · exact lastPart17
  · exact lastPart18
  · exact lastPart19
  · exact lastPart20
  · exact lastPart21
  · exact lastPart22
  · exact lastPart23
  · exact lastPart24
  · exact lastPart25
  · exact lastPart26
  · exact lastPart27
  · exact lastPart28
  · exact lastPart29
  · exact lastPart30
  · exact lastPart31
  · exact lastPart32
  · exact lastPart33
  · exact lastPart34
  · exact lastPart35
  · exact lastPart36
  · exact lastPart37
  · exact lastPart38
  · exact lastPart39
  · exact lastPart40
  · exact lastPart41
  · exact lastPart42
  · exact lastPart43
theorem ragged : listed (lastAt 44) (codeAt 44 tailGroup)=true ∧
    lastAt 44+(codeAt 44 tailGroup).length=143738 ∧ ready 44 (start 44) tailGroup=true := by decide +kernel
end CommitGolfCandidate.RungA.Rot
