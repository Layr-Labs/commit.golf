import CommitGolfCandidate.S10Sites0
import CommitGolfCandidate.S10Sites1
import CommitGolfCandidate.S10Sites2
import CommitGolfCandidate.S10Sites3
import CommitGolfCandidate.S10Sites4
import CommitGolfCandidate.S10Sites5
import CommitGolfCandidate.S10Sites6
import CommitGolfCandidate.S10Sites7
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
private theorem allRows (i : Fin 64) : Group rowSite rowCode 15 i := by
  fin_cases i
  · exact rowSite0
  · exact rowSite1
  · exact rowSite2
  · exact rowSite3
  · exact rowSite4
  · exact rowSite5
  · exact rowSite6
  · exact rowSite7
  · exact rowSite8
  · exact rowSite9
  · exact rowSite10
  · exact rowSite11
  · exact rowSite12
  · exact rowSite13
  · exact rowSite14
  · exact rowSite15
  · exact rowSite16
  · exact rowSite17
  · exact rowSite18
  · exact rowSite19
  · exact rowSite20
  · exact rowSite21
  · exact rowSite22
  · exact rowSite23
  · exact rowSite24
  · exact rowSite25
  · exact rowSite26
  · exact rowSite27
  · exact rowSite28
  · exact rowSite29
  · exact rowSite30
  · exact rowSite31
  · exact rowSite32
  · exact rowSite33
  · exact rowSite34
  · exact rowSite35
  · exact rowSite36
  · exact rowSite37
  · exact rowSite38
  · exact rowSite39
  · exact rowSite40
  · exact rowSite41
  · exact rowSite42
  · exact rowSite43
  · exact rowSite44
  · exact rowSite45
  · exact rowSite46
  · exact rowSite47
  · exact rowSite48
  · exact rowSite49
  · exact rowSite50
  · exact rowSite51
  · exact rowSite52
  · exact rowSite53
  · exact rowSite54
  · exact rowSite55
  · exact rowSite56
  · exact rowSite57
  · exact rowSite58
  · exact rowSite59
  · exact rowSite60
  · exact rowSite61
  · exact rowSite62
  · exact rowSite63

private theorem allCaps (i : Nat) (h : i<171) : Group capSite capCode 0 i := by
  by_cases b0:i<43
  · simpa only [show 0+(i-0)=i by omega] using capGroup0 ⟨i-0,by omega⟩
  by_cases b1:i<86
  · simpa only [show 43+(i-43)=i by omega] using capGroup1 ⟨i-43,by omega⟩
  by_cases b2:i<129
  · simpa only [show 86+(i-86)=i by omega] using capGroup2 ⟨i-86,by omega⟩
  simpa only [show 129+(i-129)=i by omega] using capGroup3 ⟨i-129,by omega⟩
attribute [local irreducible] List.flatMap List.length scan clocks
theorem tileShape : tileCode.length=26151 ∧ clocks tileCode=27111 ∧ Machine.Matches .opening 20085 tileCode := by
  obtain ⟨e,c,s⟩:=groups 64 rowSite rowCode 15 (fun i h=>allRows ⟨i,h⟩)
  change 20085+tileCode.length=46236 at e
  change clocks tileCode=tileCode.length+15*64 at c
  exact ⟨by omega,by omega,scanSound _ _ s⟩
theorem capShape : capProg.length=4471 ∧ clocks capProg=4471 ∧ Machine.Matches .opening 46760 capProg := by
  obtain ⟨e,c,s⟩:=groups 171 capSite capCode 0 (allCaps)
  change 46760+capProg.length=51231 at e
  change clocks capProg=capProg.length+0*171 at c
  exact ⟨by omega,by omega,scanSound _ _ s⟩
end CommitGolfCandidate.S10
