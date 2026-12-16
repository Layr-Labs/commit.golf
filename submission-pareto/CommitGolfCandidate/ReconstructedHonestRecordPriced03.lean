import CommitGolfCandidate.ReconstructedHonestRecordPrices

namespace CommitGolfCandidate.Reconstruction.HonestRecordPrices
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

theorem priced_130 : ∀ i : Fin 128, priced i.val 130=true := by decide +kernel

theorem priced_197 : ∀ i : Fin 128, priced i.val 197=true := by decide +kernel

theorem priced_320 : ∀ i : Fin 128, priced i.val 320=true := by decide +kernel

theorem priced_448 : ∀ i : Fin 128, priced i.val 448=true := by decide +kernel

theorem priced_576 : ∀ i : Fin 128, priced i.val 576=true := by decide +kernel

theorem priced_704 : ∀ i : Fin 128, priced i.val 704=true := by decide +kernel

theorem priced_832 : ∀ i : Fin 128, priced i.val 832=true := by decide +kernel

theorem priced_960 : ∀ i : Fin 128, priced i.val 960=true := by decide +kernel

theorem priced_1088 : ∀ i : Fin 128, priced i.val 1088=true := by decide +kernel

theorem priced_1216 : ∀ i : Fin 128, priced i.val 1216=true := by decide +kernel

theorem priced_1344 : ∀ i : Fin 128, priced i.val 1344=true := by decide +kernel

theorem priced03 : ∀ i : Fin 128, ([130,197,320,448,576,704,832,960,1088,1216,1344] : List Nat).all (priced i.val)=true := by
  intro i
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨priced_130 i,priced_197 i,priced_320 i,priced_448 i,priced_576 i,priced_704 i,priced_832 i,priced_960 i,priced_1088 i,priced_1216 i,priced_1344 i⟩

end CommitGolfCandidate.Reconstruction.HonestRecordPrices
