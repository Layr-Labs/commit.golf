import CommitGolfCandidate.S10ROM
set_option Elab.async false
namespace CommitGolfCandidate.S10
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem rowSite8 : Group rowSite rowCode 15 8 := by decide +kernel
theorem rowSite9 : Group rowSite rowCode 15 9 := by decide +kernel
theorem rowSite10 : Group rowSite rowCode 15 10 := by decide +kernel
theorem rowSite11 : Group rowSite rowCode 15 11 := by decide +kernel
theorem rowSite12 : Group rowSite rowCode 15 12 := by decide +kernel
theorem rowSite13 : Group rowSite rowCode 15 13 := by decide +kernel
theorem rowSite14 : Group rowSite rowCode 15 14 := by decide +kernel
theorem rowSite15 : Group rowSite rowCode 15 15 := by decide +kernel
theorem capGroup1 : ∀ i : Fin 43, Group capSite capCode 0 (43+i.val) := by decide +kernel
end CommitGolfCandidate.S10
