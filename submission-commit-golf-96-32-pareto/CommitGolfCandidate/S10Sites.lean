import CommitGolfCandidate.S10Sites3
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
private theorem allRows (i : Fin 32) : Group rowSite rowCode 18 i := by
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

private theorem allCaps (i : Nat) (h : i<171) : Group capSite capCode 0 i := by
  by_cases b0:i<43
  · simpa only [show 0+(i-0)=i by omega] using capGroup0 ⟨i-0,by omega⟩
  by_cases b1:i<86
  · simpa only [show 43+(i-43)=i by omega] using capGroup1 ⟨i-43,by omega⟩
  by_cases b2:i<129
  · simpa only [show 86+(i-86)=i by omega] using capGroup2 ⟨i-86,by omega⟩
  simpa only [show 129+(i-129)=i by omega] using capGroup3 ⟨i-129,by omega⟩
attribute [local irreducible] List.flatMap List.length scan clocks
theorem tileShape : tileCode.length=13123 ∧ clocks tileCode=13699 ∧ Machine.Matches .opening 1036 tileCode := by
  obtain ⟨e,c,s⟩:=groups 32 rowSite rowCode 18 (fun i h=>allRows ⟨i,h⟩)
  change 1036+tileCode.length=14159 at e
  change clocks tileCode=tileCode.length+18*32 at c
  exact ⟨by omega,by omega,scanSound _ _ s⟩
theorem capShape : capProg.length=4984 ∧ clocks capProg=4984 ∧ Machine.Matches .opening 14170 capProg := by
  obtain ⟨e,c,s⟩:=groups 171 capSite capCode 0 (allCaps)
  change 14170+capProg.length=19154 at e
  change clocks capProg=capProg.length+0*171 at c
  exact ⟨by omega,by omega,scanSound _ _ s⟩
end CommitGolfCandidate.S10
