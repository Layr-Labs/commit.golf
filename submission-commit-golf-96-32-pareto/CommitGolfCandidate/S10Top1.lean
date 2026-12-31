import CommitGolfCandidate.S10TopDef
set_option Elab.async false
namespace CommitGolfCandidate.S10
open Machine (W)
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
theorem topBlock43 : ∀ i : Fin 512, packedTopWord (22016+i.val)=W (topWord (22016+i.val)) := by decide +kernel
theorem topBlock44 : ∀ i : Fin 512, packedTopWord (22528+i.val)=W (topWord (22528+i.val)) := by decide +kernel
theorem topBlock45 : ∀ i : Fin 512, packedTopWord (23040+i.val)=W (topWord (23040+i.val)) := by decide +kernel
theorem topBlock46 : ∀ i : Fin 512, packedTopWord (23552+i.val)=W (topWord (23552+i.val)) := by decide +kernel
theorem topBlock47 : ∀ i : Fin 512, packedTopWord (24064+i.val)=W (topWord (24064+i.val)) := by decide +kernel
theorem topBlock48 : ∀ i : Fin 512, packedTopWord (24576+i.val)=W (topWord (24576+i.val)) := by decide +kernel
theorem topBlock49 : ∀ i : Fin 512, packedTopWord (25088+i.val)=W (topWord (25088+i.val)) := by decide +kernel
theorem topBlock50 : ∀ i : Fin 512, packedTopWord (25600+i.val)=W (topWord (25600+i.val)) := by decide +kernel
theorem topBlock51 : ∀ i : Fin 512, packedTopWord (26112+i.val)=W (topWord (26112+i.val)) := by decide +kernel
theorem topBlock52 : ∀ i : Fin 512, packedTopWord (26624+i.val)=W (topWord (26624+i.val)) := by decide +kernel
theorem topBlock53 : ∀ i : Fin 512, packedTopWord (27136+i.val)=W (topWord (27136+i.val)) := by decide +kernel
theorem topBlock54 : ∀ i : Fin 512, packedTopWord (27648+i.val)=W (topWord (27648+i.val)) := by decide +kernel
theorem topBlock55 : ∀ i : Fin 512, packedTopWord (28160+i.val)=W (topWord (28160+i.val)) := by decide +kernel
theorem topBlock56 : ∀ i : Fin 512, packedTopWord (28672+i.val)=W (topWord (28672+i.val)) := by decide +kernel
theorem topBlock57 : ∀ i : Fin 512, packedTopWord (29184+i.val)=W (topWord (29184+i.val)) := by decide +kernel
theorem topBlock58 : ∀ i : Fin 512, packedTopWord (29696+i.val)=W (topWord (29696+i.val)) := by decide +kernel
theorem topBlock59 : ∀ i : Fin 512, packedTopWord (30208+i.val)=W (topWord (30208+i.val)) := by decide +kernel
theorem topBlock60 : ∀ i : Fin 512, packedTopWord (30720+i.val)=W (topWord (30720+i.val)) := by decide +kernel
theorem topBlock61 : ∀ i : Fin 512, packedTopWord (31232+i.val)=W (topWord (31232+i.val)) := by decide +kernel
theorem topBlock62 : ∀ i : Fin 512, packedTopWord (31744+i.val)=W (topWord (31744+i.val)) := by decide +kernel
theorem topBlock63 : ∀ i : Fin 512, packedTopWord (32256+i.val)=W (topWord (32256+i.val)) := by decide +kernel
theorem topBlock64 : ∀ i : Fin 512, packedTopWord (32768+i.val)=W (topWord (32768+i.val)) := by decide +kernel
theorem topBlock65 : ∀ i : Fin 512, packedTopWord (33280+i.val)=W (topWord (33280+i.val)) := by decide +kernel
theorem topBlock66 : ∀ i : Fin 512, packedTopWord (33792+i.val)=W (topWord (33792+i.val)) := by decide +kernel
theorem topBlock67 : ∀ i : Fin 512, packedTopWord (34304+i.val)=W (topWord (34304+i.val)) := by decide +kernel
theorem topBlock68 : ∀ i : Fin 512, packedTopWord (34816+i.val)=W (topWord (34816+i.val)) := by decide +kernel
theorem topBlock69 : ∀ i : Fin 512, packedTopWord (35328+i.val)=W (topWord (35328+i.val)) := by decide +kernel
theorem topBlock70 : ∀ i : Fin 512, packedTopWord (35840+i.val)=W (topWord (35840+i.val)) := by decide +kernel
theorem topBlock71 : ∀ i : Fin 512, packedTopWord (36352+i.val)=W (topWord (36352+i.val)) := by decide +kernel
theorem topBlock72 : ∀ i : Fin 512, packedTopWord (36864+i.val)=W (topWord (36864+i.val)) := by decide +kernel
theorem topBlock73 : ∀ i : Fin 512, packedTopWord (37376+i.val)=W (topWord (37376+i.val)) := by decide +kernel
theorem topBlock74 : ∀ i : Fin 512, packedTopWord (37888+i.val)=W (topWord (37888+i.val)) := by decide +kernel
theorem topBlock75 : ∀ i : Fin 512, packedTopWord (38400+i.val)=W (topWord (38400+i.val)) := by decide +kernel
theorem topBlock76 : ∀ i : Fin 512, packedTopWord (38912+i.val)=W (topWord (38912+i.val)) := by decide +kernel
theorem topBlock77 : ∀ i : Fin 512, packedTopWord (39424+i.val)=W (topWord (39424+i.val)) := by decide +kernel
theorem topBlock78 : ∀ i : Fin 512, packedTopWord (39936+i.val)=W (topWord (39936+i.val)) := by decide +kernel
theorem topBlock79 : ∀ i : Fin 512, packedTopWord (40448+i.val)=W (topWord (40448+i.val)) := by decide +kernel
theorem topBlock80 : ∀ i : Fin 512, packedTopWord (40960+i.val)=W (topWord (40960+i.val)) := by decide +kernel
theorem topBlock81 : ∀ i : Fin 512, packedTopWord (41472+i.val)=W (topWord (41472+i.val)) := by decide +kernel
theorem topBlock82 : ∀ i : Fin 512, packedTopWord (41984+i.val)=W (topWord (41984+i.val)) := by decide +kernel
theorem topBlock83 : ∀ i : Fin 512, packedTopWord (42496+i.val)=W (topWord (42496+i.val)) := by decide +kernel
theorem topBlock84 : ∀ i : Fin 512, packedTopWord (43008+i.val)=W (topWord (43008+i.val)) := by decide +kernel
theorem topBlock85 : ∀ i : Fin 512, packedTopWord (43520+i.val)=W (topWord (43520+i.val)) := by decide +kernel
theorem topPart1 (k : Nat) (hlo : 22016 ≤ k) (hhi : k < 44032) : packedTopWord k = W (topWord k) := by
  by_cases b43 : k < 22528
  · simpa only [show 22016+(k-22016)=k by omega] using topBlock43 ⟨k-22016, by omega⟩
  by_cases b44 : k < 23040
  · simpa only [show 22528+(k-22528)=k by omega] using topBlock44 ⟨k-22528, by omega⟩
  by_cases b45 : k < 23552
  · simpa only [show 23040+(k-23040)=k by omega] using topBlock45 ⟨k-23040, by omega⟩
  by_cases b46 : k < 24064
  · simpa only [show 23552+(k-23552)=k by omega] using topBlock46 ⟨k-23552, by omega⟩
  by_cases b47 : k < 24576
  · simpa only [show 24064+(k-24064)=k by omega] using topBlock47 ⟨k-24064, by omega⟩
  by_cases b48 : k < 25088
  · simpa only [show 24576+(k-24576)=k by omega] using topBlock48 ⟨k-24576, by omega⟩
  by_cases b49 : k < 25600
  · simpa only [show 25088+(k-25088)=k by omega] using topBlock49 ⟨k-25088, by omega⟩
  by_cases b50 : k < 26112
  · simpa only [show 25600+(k-25600)=k by omega] using topBlock50 ⟨k-25600, by omega⟩
  by_cases b51 : k < 26624
  · simpa only [show 26112+(k-26112)=k by omega] using topBlock51 ⟨k-26112, by omega⟩
  by_cases b52 : k < 27136
  · simpa only [show 26624+(k-26624)=k by omega] using topBlock52 ⟨k-26624, by omega⟩
  by_cases b53 : k < 27648
  · simpa only [show 27136+(k-27136)=k by omega] using topBlock53 ⟨k-27136, by omega⟩
  by_cases b54 : k < 28160
  · simpa only [show 27648+(k-27648)=k by omega] using topBlock54 ⟨k-27648, by omega⟩
  by_cases b55 : k < 28672
  · simpa only [show 28160+(k-28160)=k by omega] using topBlock55 ⟨k-28160, by omega⟩
  by_cases b56 : k < 29184
  · simpa only [show 28672+(k-28672)=k by omega] using topBlock56 ⟨k-28672, by omega⟩
  by_cases b57 : k < 29696
  · simpa only [show 29184+(k-29184)=k by omega] using topBlock57 ⟨k-29184, by omega⟩
  by_cases b58 : k < 30208
  · simpa only [show 29696+(k-29696)=k by omega] using topBlock58 ⟨k-29696, by omega⟩
  by_cases b59 : k < 30720
  · simpa only [show 30208+(k-30208)=k by omega] using topBlock59 ⟨k-30208, by omega⟩
  by_cases b60 : k < 31232
  · simpa only [show 30720+(k-30720)=k by omega] using topBlock60 ⟨k-30720, by omega⟩
  by_cases b61 : k < 31744
  · simpa only [show 31232+(k-31232)=k by omega] using topBlock61 ⟨k-31232, by omega⟩
  by_cases b62 : k < 32256
  · simpa only [show 31744+(k-31744)=k by omega] using topBlock62 ⟨k-31744, by omega⟩
  by_cases b63 : k < 32768
  · simpa only [show 32256+(k-32256)=k by omega] using topBlock63 ⟨k-32256, by omega⟩
  by_cases b64 : k < 33280
  · simpa only [show 32768+(k-32768)=k by omega] using topBlock64 ⟨k-32768, by omega⟩
  by_cases b65 : k < 33792
  · simpa only [show 33280+(k-33280)=k by omega] using topBlock65 ⟨k-33280, by omega⟩
  by_cases b66 : k < 34304
  · simpa only [show 33792+(k-33792)=k by omega] using topBlock66 ⟨k-33792, by omega⟩
  by_cases b67 : k < 34816
  · simpa only [show 34304+(k-34304)=k by omega] using topBlock67 ⟨k-34304, by omega⟩
  by_cases b68 : k < 35328
  · simpa only [show 34816+(k-34816)=k by omega] using topBlock68 ⟨k-34816, by omega⟩
  by_cases b69 : k < 35840
  · simpa only [show 35328+(k-35328)=k by omega] using topBlock69 ⟨k-35328, by omega⟩
  by_cases b70 : k < 36352
  · simpa only [show 35840+(k-35840)=k by omega] using topBlock70 ⟨k-35840, by omega⟩
  by_cases b71 : k < 36864
  · simpa only [show 36352+(k-36352)=k by omega] using topBlock71 ⟨k-36352, by omega⟩
  by_cases b72 : k < 37376
  · simpa only [show 36864+(k-36864)=k by omega] using topBlock72 ⟨k-36864, by omega⟩
  by_cases b73 : k < 37888
  · simpa only [show 37376+(k-37376)=k by omega] using topBlock73 ⟨k-37376, by omega⟩
  by_cases b74 : k < 38400
  · simpa only [show 37888+(k-37888)=k by omega] using topBlock74 ⟨k-37888, by omega⟩
  by_cases b75 : k < 38912
  · simpa only [show 38400+(k-38400)=k by omega] using topBlock75 ⟨k-38400, by omega⟩
  by_cases b76 : k < 39424
  · simpa only [show 38912+(k-38912)=k by omega] using topBlock76 ⟨k-38912, by omega⟩
  by_cases b77 : k < 39936
  · simpa only [show 39424+(k-39424)=k by omega] using topBlock77 ⟨k-39424, by omega⟩
  by_cases b78 : k < 40448
  · simpa only [show 39936+(k-39936)=k by omega] using topBlock78 ⟨k-39936, by omega⟩
  by_cases b79 : k < 40960
  · simpa only [show 40448+(k-40448)=k by omega] using topBlock79 ⟨k-40448, by omega⟩
  by_cases b80 : k < 41472
  · simpa only [show 40960+(k-40960)=k by omega] using topBlock80 ⟨k-40960, by omega⟩
  by_cases b81 : k < 41984
  · simpa only [show 41472+(k-41472)=k by omega] using topBlock81 ⟨k-41472, by omega⟩
  by_cases b82 : k < 42496
  · simpa only [show 41984+(k-41984)=k by omega] using topBlock82 ⟨k-41984, by omega⟩
  by_cases b83 : k < 43008
  · simpa only [show 42496+(k-42496)=k by omega] using topBlock83 ⟨k-42496, by omega⟩
  by_cases b84 : k < 43520
  · simpa only [show 43008+(k-43008)=k by omega] using topBlock84 ⟨k-43008, by omega⟩
  simpa only [show 43520+(k-43520)=k by omega] using topBlock85 ⟨k-43520, by omega⟩
end CommitGolfCandidate.S10
