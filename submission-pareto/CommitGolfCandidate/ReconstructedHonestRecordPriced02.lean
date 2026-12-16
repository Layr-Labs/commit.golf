import CommitGolfCandidate.ReconstructedHonestRecordPrices

namespace CommitGolfCandidate.Reconstruction.HonestRecordPrices
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

theorem priced_128 : ∀ i : Fin 128, priced i.val 128=true := by decide +kernel

theorem priced_192 : ∀ i : Fin 128, priced i.val 192=true := by decide +kernel

theorem priced_304 : ∀ i : Fin 128, priced i.val 304=true := by decide +kernel

theorem priced_432 : ∀ i : Fin 128, priced i.val 432=true := by decide +kernel

theorem priced_560 : ∀ i : Fin 128, priced i.val 560=true := by decide +kernel

theorem priced_688 : ∀ i : Fin 128, priced i.val 688=true := by decide +kernel

theorem priced_816 : ∀ i : Fin 128, priced i.val 816=true := by decide +kernel

theorem priced_944 : ∀ i : Fin 128, priced i.val 944=true := by decide +kernel

theorem priced_1072 : ∀ i : Fin 128, priced i.val 1072=true := by decide +kernel

theorem priced_1200 : ∀ i : Fin 128, priced i.val 1200=true := by decide +kernel

theorem priced_1328 : ∀ i : Fin 128, priced i.val 1328=true := by decide +kernel

theorem priced02 : ∀ i : Fin 128, ([128,192,304,432,560,688,816,944,1072,1200,1328] : List Nat).all (priced i.val)=true := by
  intro i
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨priced_128 i,priced_192 i,priced_304 i,priced_432 i,priced_560 i,priced_688 i,priced_816 i,priced_944 i,priced_1072 i,priced_1200 i,priced_1328 i⟩

end CommitGolfCandidate.Reconstruction.HonestRecordPrices
