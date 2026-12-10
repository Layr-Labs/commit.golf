import CommitGolfCandidate.S10Sites2
set_option Elab.async false
namespace CommitGolfCandidate.S10
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem rowSite24 : Group rowSite rowCode 18 24 := by decide +kernel
theorem rowSite25 : Group rowSite rowCode 18 25 := by decide +kernel
theorem rowSite26 : Group rowSite rowCode 18 26 := by decide +kernel
theorem rowSite27 : Group rowSite rowCode 18 27 := by decide +kernel
theorem rowSite28 : Group rowSite rowCode 18 28 := by decide +kernel
theorem rowSite29 : Group rowSite rowCode 18 29 := by decide +kernel
theorem rowSite30 : Group rowSite rowCode 18 30 := by decide +kernel
theorem rowSite31 : Group rowSite rowCode 18 31 := by decide +kernel
theorem capGroup3 : ∀ i : Fin 42, Group capSite capCode 0 (129+i.val) := by decide +kernel
end CommitGolfCandidate.S10
