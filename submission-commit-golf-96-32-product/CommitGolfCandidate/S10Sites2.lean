import CommitGolfCandidate.S10ROM
set_option Elab.async false
namespace CommitGolfCandidate.S10
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem rowSite16 : Group rowSite rowCode 15 16 := by decide +kernel
theorem rowSite17 : Group rowSite rowCode 15 17 := by decide +kernel
theorem rowSite18 : Group rowSite rowCode 15 18 := by decide +kernel
theorem rowSite19 : Group rowSite rowCode 15 19 := by decide +kernel
theorem rowSite20 : Group rowSite rowCode 15 20 := by decide +kernel
theorem rowSite21 : Group rowSite rowCode 15 21 := by decide +kernel
theorem rowSite22 : Group rowSite rowCode 15 22 := by decide +kernel
theorem rowSite23 : Group rowSite rowCode 15 23 := by decide +kernel
theorem capGroup2 : ∀ i : Fin 43, Group capSite capCode 0 (86+i.val) := by decide +kernel
end CommitGolfCandidate.S10
