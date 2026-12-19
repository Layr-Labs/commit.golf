import CommitGolfCandidate.S10ROM
set_option Elab.async false
namespace CommitGolfCandidate.S10
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem rowSite24 : Group rowSite rowCode 15 24 := by decide +kernel
theorem rowSite25 : Group rowSite rowCode 15 25 := by decide +kernel
theorem rowSite26 : Group rowSite rowCode 15 26 := by decide +kernel
theorem rowSite27 : Group rowSite rowCode 15 27 := by decide +kernel
theorem rowSite28 : Group rowSite rowCode 15 28 := by decide +kernel
theorem rowSite29 : Group rowSite rowCode 15 29 := by decide +kernel
theorem rowSite30 : Group rowSite rowCode 15 30 := by decide +kernel
theorem rowSite31 : Group rowSite rowCode 15 31 := by decide +kernel
theorem capGroup3 : ∀ i : Fin 42, Group capSite capCode 0 (129+i.val) := by decide +kernel
end CommitGolfCandidate.S10
