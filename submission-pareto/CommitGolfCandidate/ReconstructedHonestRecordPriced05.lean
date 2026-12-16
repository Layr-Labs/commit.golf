import CommitGolfCandidate.ReconstructedHonestRecordPrices

namespace CommitGolfCandidate.Reconstruction.HonestRecordPrices
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

theorem priced_144 : ∀ i : Fin 128, priced i.val 144=true := by decide +kernel

theorem priced_224 : ∀ i : Fin 128, priced i.val 224=true := by decide +kernel

theorem priced_352 : ∀ i : Fin 128, priced i.val 352=true := by decide +kernel

theorem priced_480 : ∀ i : Fin 128, priced i.val 480=true := by decide +kernel

theorem priced_608 : ∀ i : Fin 128, priced i.val 608=true := by decide +kernel

theorem priced_736 : ∀ i : Fin 128, priced i.val 736=true := by decide +kernel

theorem priced_864 : ∀ i : Fin 128, priced i.val 864=true := by decide +kernel

theorem priced_992 : ∀ i : Fin 128, priced i.val 992=true := by decide +kernel

theorem priced_1120 : ∀ i : Fin 128, priced i.val 1120=true := by decide +kernel

theorem priced_1248 : ∀ i : Fin 128, priced i.val 1248=true := by decide +kernel

theorem priced_1376 : ∀ i : Fin 128, priced i.val 1376=true := by decide +kernel

theorem priced05 : ∀ i : Fin 128, ([144,224,352,480,608,736,864,992,1120,1248,1376] : List Nat).all (priced i.val)=true := by
  intro i
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨priced_144 i,priced_224 i,priced_352 i,priced_480 i,priced_608 i,priced_736 i,priced_864 i,priced_992 i,priced_1120 i,priced_1248 i,priced_1376 i⟩

end CommitGolfCandidate.Reconstruction.HonestRecordPrices
