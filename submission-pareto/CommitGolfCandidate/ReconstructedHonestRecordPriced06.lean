import CommitGolfCandidate.ReconstructedHonestRecordPrices

namespace CommitGolfCandidate.Reconstruction.HonestRecordPrices
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

theorem priced_149 : ∀ i : Fin 128, priced i.val 149=true := by decide +kernel

theorem priced_240 : ∀ i : Fin 128, priced i.val 240=true := by decide +kernel

theorem priced_368 : ∀ i : Fin 128, priced i.val 368=true := by decide +kernel

theorem priced_496 : ∀ i : Fin 128, priced i.val 496=true := by decide +kernel

theorem priced_624 : ∀ i : Fin 128, priced i.val 624=true := by decide +kernel

theorem priced_752 : ∀ i : Fin 128, priced i.val 752=true := by decide +kernel

theorem priced_880 : ∀ i : Fin 128, priced i.val 880=true := by decide +kernel

theorem priced_1008 : ∀ i : Fin 128, priced i.val 1008=true := by decide +kernel

theorem priced_1136 : ∀ i : Fin 128, priced i.val 1136=true := by decide +kernel

theorem priced_1264 : ∀ i : Fin 128, priced i.val 1264=true := by decide +kernel

theorem priced_1392 : ∀ i : Fin 128, priced i.val 1392=true := by decide +kernel

theorem priced06 : ∀ i : Fin 128, ([149,240,368,496,624,752,880,1008,1136,1264,1392] : List Nat).all (priced i.val)=true := by
  intro i
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨priced_149 i,priced_240 i,priced_368 i,priced_496 i,priced_624 i,priced_752 i,priced_880 i,priced_1008 i,priced_1136 i,priced_1264 i,priced_1392 i⟩

end CommitGolfCandidate.Reconstruction.HonestRecordPrices
