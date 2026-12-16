import CommitGolfCandidate.ReconstructedHonestRecordPrices

namespace CommitGolfCandidate.Reconstruction.HonestRecordPrices
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

theorem priced_143 : ∀ i : Fin 128, priced i.val 143=true := by decide +kernel

theorem priced_208 : ∀ i : Fin 128, priced i.val 208=true := by decide +kernel

theorem priced_336 : ∀ i : Fin 128, priced i.val 336=true := by decide +kernel

theorem priced_464 : ∀ i : Fin 128, priced i.val 464=true := by decide +kernel

theorem priced_592 : ∀ i : Fin 128, priced i.val 592=true := by decide +kernel

theorem priced_720 : ∀ i : Fin 128, priced i.val 720=true := by decide +kernel

theorem priced_848 : ∀ i : Fin 128, priced i.val 848=true := by decide +kernel

theorem priced_976 : ∀ i : Fin 128, priced i.val 976=true := by decide +kernel

theorem priced_1104 : ∀ i : Fin 128, priced i.val 1104=true := by decide +kernel

theorem priced_1232 : ∀ i : Fin 128, priced i.val 1232=true := by decide +kernel

theorem priced_1360 : ∀ i : Fin 128, priced i.val 1360=true := by decide +kernel

theorem priced04 : ∀ i : Fin 128, ([143,208,336,464,592,720,848,976,1104,1232,1360] : List Nat).all (priced i.val)=true := by
  intro i
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨priced_143 i,priced_208 i,priced_336 i,priced_464 i,priced_592 i,priced_720 i,priced_848 i,priced_976 i,priced_1104 i,priced_1232 i,priced_1360 i⟩

end CommitGolfCandidate.Reconstruction.HonestRecordPrices
