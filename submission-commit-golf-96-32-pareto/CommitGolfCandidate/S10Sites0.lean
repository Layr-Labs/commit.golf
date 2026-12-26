import CommitGolfCandidate.S10ROM
set_option Elab.async false
namespace CommitGolfCandidate.S10
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem rowSite0 : Group rowSite rowCode 9 0 := by decide +kernel
theorem rowSite1 : Group rowSite rowCode 9 1 := by decide +kernel
theorem rowSite2 : Group rowSite rowCode 9 2 := by decide +kernel
theorem rowSite3 : Group rowSite rowCode 9 3 := by decide +kernel
theorem rowSite4 : Group rowSite rowCode 9 4 := by decide +kernel
theorem rowSite5 : Group rowSite rowCode 9 5 := by decide +kernel
theorem rowSite6 : Group rowSite rowCode 9 6 := by decide +kernel
theorem rowSite7 : Group rowSite rowCode 9 7 := by decide +kernel
theorem capGroup0 : ∀ i : Fin 43, Group capSite capCode 0 (0+i.val) := by decide +kernel
end CommitGolfCandidate.S10
