import CommitGolfCandidate.ReconstructedHonestRecordPrices

namespace CommitGolfCandidate.Reconstruction.HonestRecordPrices
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

theorem priced_112 : ∀ i : Fin 128, priced i.val 112=true := by decide +kernel

theorem priced_184 : ∀ i : Fin 128, priced i.val 184=true := by decide +kernel

theorem priced_288 : ∀ i : Fin 128, priced i.val 288=true := by decide +kernel

theorem priced_416 : ∀ i : Fin 128, priced i.val 416=true := by decide +kernel

theorem priced_544 : ∀ i : Fin 128, priced i.val 544=true := by decide +kernel

theorem priced_672 : ∀ i : Fin 128, priced i.val 672=true := by decide +kernel

theorem priced_800 : ∀ i : Fin 128, priced i.val 800=true := by decide +kernel

theorem priced_928 : ∀ i : Fin 128, priced i.val 928=true := by decide +kernel

theorem priced_1056 : ∀ i : Fin 128, priced i.val 1056=true := by decide +kernel

theorem priced_1184 : ∀ i : Fin 128, priced i.val 1184=true := by decide +kernel

theorem priced_1312 : ∀ i : Fin 128, priced i.val 1312=true := by decide +kernel

theorem priced_1429 : ∀ i : Fin 128, priced i.val 1429=true := by decide +kernel

theorem priced01 : ∀ i : Fin 128, ([112,184,288,416,544,672,800,928,1056,1184,1312,1429] : List Nat).all (priced i.val)=true := by
  intro i
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨priced_112 i,priced_184 i,priced_288 i,priced_416 i,priced_544 i,priced_672 i,priced_800 i,priced_928 i,priced_1056 i,priced_1184 i,priced_1312 i,priced_1429 i⟩

end CommitGolfCandidate.Reconstruction.HonestRecordPrices
