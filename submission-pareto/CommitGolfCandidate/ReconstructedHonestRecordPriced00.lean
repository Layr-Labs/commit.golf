import CommitGolfCandidate.ReconstructedHonestRecordPrices

namespace CommitGolfCandidate.Reconstruction.HonestRecordPrices
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

theorem priced_111 : ∀ i : Fin 128, priced i.val 111=true := by decide +kernel

theorem priced_176 : ∀ i : Fin 128, priced i.val 176=true := by decide +kernel

theorem priced_272 : ∀ i : Fin 128, priced i.val 272=true := by decide +kernel

theorem priced_400 : ∀ i : Fin 128, priced i.val 400=true := by decide +kernel

theorem priced_528 : ∀ i : Fin 128, priced i.val 528=true := by decide +kernel

theorem priced_656 : ∀ i : Fin 128, priced i.val 656=true := by decide +kernel

theorem priced_784 : ∀ i : Fin 128, priced i.val 784=true := by decide +kernel

theorem priced_912 : ∀ i : Fin 128, priced i.val 912=true := by decide +kernel

theorem priced_1040 : ∀ i : Fin 128, priced i.val 1040=true := by decide +kernel

theorem priced_1168 : ∀ i : Fin 128, priced i.val 1168=true := by decide +kernel

theorem priced_1296 : ∀ i : Fin 128, priced i.val 1296=true := by decide +kernel

theorem priced_1424 : ∀ i : Fin 128, priced i.val 1424=true := by decide +kernel

theorem priced00 : ∀ i : Fin 128, ([111,176,272,400,528,656,784,912,1040,1168,1296,1424] : List Nat).all (priced i.val)=true := by
  intro i
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨priced_111 i,priced_176 i,priced_272 i,priced_400 i,priced_528 i,priced_656 i,priced_784 i,priced_912 i,priced_1040 i,priced_1168 i,priced_1296 i,priced_1424 i⟩

end CommitGolfCandidate.Reconstruction.HonestRecordPrices
