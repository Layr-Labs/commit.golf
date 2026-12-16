import CommitGolfCandidate.ReconstructedHonestRecordPrices

namespace CommitGolfCandidate.Reconstruction.HonestRecordPrices
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

theorem priced_160 : ∀ i : Fin 128, priced i.val 160=true := by decide +kernel

theorem priced_256 : ∀ i : Fin 128, priced i.val 256=true := by decide +kernel

theorem priced_384 : ∀ i : Fin 128, priced i.val 384=true := by decide +kernel

theorem priced_512 : ∀ i : Fin 128, priced i.val 512=true := by decide +kernel

theorem priced_640 : ∀ i : Fin 128, priced i.val 640=true := by decide +kernel

theorem priced_768 : ∀ i : Fin 128, priced i.val 768=true := by decide +kernel

theorem priced_896 : ∀ i : Fin 128, priced i.val 896=true := by decide +kernel

theorem priced_1024 : ∀ i : Fin 128, priced i.val 1024=true := by decide +kernel

theorem priced_1152 : ∀ i : Fin 128, priced i.val 1152=true := by decide +kernel

theorem priced_1280 : ∀ i : Fin 128, priced i.val 1280=true := by decide +kernel

theorem priced_1408 : ∀ i : Fin 128, priced i.val 1408=true := by decide +kernel

theorem priced07 : ∀ i : Fin 128, ([160,256,384,512,640,768,896,1024,1152,1280,1408] : List Nat).all (priced i.val)=true := by
  intro i
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨priced_160 i,priced_256 i,priced_384 i,priced_512 i,priced_640 i,priced_768 i,priced_896 i,priced_1024 i,priced_1152 i,priced_1280 i,priced_1408 i⟩

end CommitGolfCandidate.Reconstruction.HonestRecordPrices
