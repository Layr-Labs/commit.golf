import CommitGolfCandidate.S10TopDef
set_option Elab.async false
namespace CommitGolfCandidate.S10
open Machine (W)
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
theorem topBlock86 : ∀ i : Fin 512, packedTopWord (44032+i.val)=W (topWord (44032+i.val)) := by decide +kernel
theorem topBlock87 : ∀ i : Fin 512, packedTopWord (44544+i.val)=W (topWord (44544+i.val)) := by decide +kernel
theorem topBlock88 : ∀ i : Fin 512, packedTopWord (45056+i.val)=W (topWord (45056+i.val)) := by decide +kernel
theorem topBlock89 : ∀ i : Fin 512, packedTopWord (45568+i.val)=W (topWord (45568+i.val)) := by decide +kernel
theorem topBlock90 : ∀ i : Fin 512, packedTopWord (46080+i.val)=W (topWord (46080+i.val)) := by decide +kernel
theorem topBlock91 : ∀ i : Fin 512, packedTopWord (46592+i.val)=W (topWord (46592+i.val)) := by decide +kernel
theorem topBlock92 : ∀ i : Fin 512, packedTopWord (47104+i.val)=W (topWord (47104+i.val)) := by decide +kernel
theorem topBlock93 : ∀ i : Fin 512, packedTopWord (47616+i.val)=W (topWord (47616+i.val)) := by decide +kernel
theorem topBlock94 : ∀ i : Fin 512, packedTopWord (48128+i.val)=W (topWord (48128+i.val)) := by decide +kernel
theorem topBlock95 : ∀ i : Fin 512, packedTopWord (48640+i.val)=W (topWord (48640+i.val)) := by decide +kernel
theorem topBlock96 : ∀ i : Fin 512, packedTopWord (49152+i.val)=W (topWord (49152+i.val)) := by decide +kernel
theorem topBlock97 : ∀ i : Fin 512, packedTopWord (49664+i.val)=W (topWord (49664+i.val)) := by decide +kernel
theorem topBlock98 : ∀ i : Fin 512, packedTopWord (50176+i.val)=W (topWord (50176+i.val)) := by decide +kernel
theorem topBlock99 : ∀ i : Fin 512, packedTopWord (50688+i.val)=W (topWord (50688+i.val)) := by decide +kernel
theorem topBlock100 : ∀ i : Fin 512, packedTopWord (51200+i.val)=W (topWord (51200+i.val)) := by decide +kernel
theorem topBlock101 : ∀ i : Fin 512, packedTopWord (51712+i.val)=W (topWord (51712+i.val)) := by decide +kernel
theorem topBlock102 : ∀ i : Fin 512, packedTopWord (52224+i.val)=W (topWord (52224+i.val)) := by decide +kernel
theorem topBlock103 : ∀ i : Fin 512, packedTopWord (52736+i.val)=W (topWord (52736+i.val)) := by decide +kernel
theorem topBlock104 : ∀ i : Fin 512, packedTopWord (53248+i.val)=W (topWord (53248+i.val)) := by decide +kernel
theorem topBlock105 : ∀ i : Fin 512, packedTopWord (53760+i.val)=W (topWord (53760+i.val)) := by decide +kernel
theorem topBlock106 : ∀ i : Fin 512, packedTopWord (54272+i.val)=W (topWord (54272+i.val)) := by decide +kernel
theorem topBlock107 : ∀ i : Fin 512, packedTopWord (54784+i.val)=W (topWord (54784+i.val)) := by decide +kernel
theorem topBlock108 : ∀ i : Fin 512, packedTopWord (55296+i.val)=W (topWord (55296+i.val)) := by decide +kernel
theorem topBlock109 : ∀ i : Fin 512, packedTopWord (55808+i.val)=W (topWord (55808+i.val)) := by decide +kernel
theorem topBlock110 : ∀ i : Fin 512, packedTopWord (56320+i.val)=W (topWord (56320+i.val)) := by decide +kernel
theorem topBlock111 : ∀ i : Fin 512, packedTopWord (56832+i.val)=W (topWord (56832+i.val)) := by decide +kernel
theorem topBlock112 : ∀ i : Fin 512, packedTopWord (57344+i.val)=W (topWord (57344+i.val)) := by decide +kernel
theorem topBlock113 : ∀ i : Fin 512, packedTopWord (57856+i.val)=W (topWord (57856+i.val)) := by decide +kernel
theorem topBlock114 : ∀ i : Fin 512, packedTopWord (58368+i.val)=W (topWord (58368+i.val)) := by decide +kernel
theorem topBlock115 : ∀ i : Fin 512, packedTopWord (58880+i.val)=W (topWord (58880+i.val)) := by decide +kernel
theorem topBlock116 : ∀ i : Fin 512, packedTopWord (59392+i.val)=W (topWord (59392+i.val)) := by decide +kernel
theorem topBlock117 : ∀ i : Fin 512, packedTopWord (59904+i.val)=W (topWord (59904+i.val)) := by decide +kernel
theorem topBlock118 : ∀ i : Fin 512, packedTopWord (60416+i.val)=W (topWord (60416+i.val)) := by decide +kernel
theorem topBlock119 : ∀ i : Fin 512, packedTopWord (60928+i.val)=W (topWord (60928+i.val)) := by decide +kernel
theorem topBlock120 : ∀ i : Fin 512, packedTopWord (61440+i.val)=W (topWord (61440+i.val)) := by decide +kernel
theorem topBlock121 : ∀ i : Fin 512, packedTopWord (61952+i.val)=W (topWord (61952+i.val)) := by decide +kernel
theorem topBlock122 : ∀ i : Fin 512, packedTopWord (62464+i.val)=W (topWord (62464+i.val)) := by decide +kernel
theorem topBlock123 : ∀ i : Fin 512, packedTopWord (62976+i.val)=W (topWord (62976+i.val)) := by decide +kernel
theorem topBlock124 : ∀ i : Fin 512, packedTopWord (63488+i.val)=W (topWord (63488+i.val)) := by decide +kernel
theorem topBlock125 : ∀ i : Fin 512, packedTopWord (64000+i.val)=W (topWord (64000+i.val)) := by decide +kernel
theorem topBlock126 : ∀ i : Fin 512, packedTopWord (64512+i.val)=W (topWord (64512+i.val)) := by decide +kernel
theorem topBlock127 : ∀ i : Fin 512, packedTopWord (65024+i.val)=W (topWord (65024+i.val)) := by decide +kernel
theorem topBlock128 : ∀ i : Fin 512, packedTopWord (65536+i.val)=W (topWord (65536+i.val)) := by decide +kernel
theorem topPart2 (k : Nat) (hlo : 44032 ≤ k) (hhi : k < 66048) : packedTopWord k = W (topWord k) := by
  by_cases b86 : k < 44544
  · simpa only [show 44032+(k-44032)=k by omega] using topBlock86 ⟨k-44032, by omega⟩
  by_cases b87 : k < 45056
  · simpa only [show 44544+(k-44544)=k by omega] using topBlock87 ⟨k-44544, by omega⟩
  by_cases b88 : k < 45568
  · simpa only [show 45056+(k-45056)=k by omega] using topBlock88 ⟨k-45056, by omega⟩
  by_cases b89 : k < 46080
  · simpa only [show 45568+(k-45568)=k by omega] using topBlock89 ⟨k-45568, by omega⟩
  by_cases b90 : k < 46592
  · simpa only [show 46080+(k-46080)=k by omega] using topBlock90 ⟨k-46080, by omega⟩
  by_cases b91 : k < 47104
  · simpa only [show 46592+(k-46592)=k by omega] using topBlock91 ⟨k-46592, by omega⟩
  by_cases b92 : k < 47616
  · simpa only [show 47104+(k-47104)=k by omega] using topBlock92 ⟨k-47104, by omega⟩
  by_cases b93 : k < 48128
  · simpa only [show 47616+(k-47616)=k by omega] using topBlock93 ⟨k-47616, by omega⟩
  by_cases b94 : k < 48640
  · simpa only [show 48128+(k-48128)=k by omega] using topBlock94 ⟨k-48128, by omega⟩
  by_cases b95 : k < 49152
  · simpa only [show 48640+(k-48640)=k by omega] using topBlock95 ⟨k-48640, by omega⟩
  by_cases b96 : k < 49664
  · simpa only [show 49152+(k-49152)=k by omega] using topBlock96 ⟨k-49152, by omega⟩
  by_cases b97 : k < 50176
  · simpa only [show 49664+(k-49664)=k by omega] using topBlock97 ⟨k-49664, by omega⟩
  by_cases b98 : k < 50688
  · simpa only [show 50176+(k-50176)=k by omega] using topBlock98 ⟨k-50176, by omega⟩
  by_cases b99 : k < 51200
  · simpa only [show 50688+(k-50688)=k by omega] using topBlock99 ⟨k-50688, by omega⟩
  by_cases b100 : k < 51712
  · simpa only [show 51200+(k-51200)=k by omega] using topBlock100 ⟨k-51200, by omega⟩
  by_cases b101 : k < 52224
  · simpa only [show 51712+(k-51712)=k by omega] using topBlock101 ⟨k-51712, by omega⟩
  by_cases b102 : k < 52736
  · simpa only [show 52224+(k-52224)=k by omega] using topBlock102 ⟨k-52224, by omega⟩
  by_cases b103 : k < 53248
  · simpa only [show 52736+(k-52736)=k by omega] using topBlock103 ⟨k-52736, by omega⟩
  by_cases b104 : k < 53760
  · simpa only [show 53248+(k-53248)=k by omega] using topBlock104 ⟨k-53248, by omega⟩
  by_cases b105 : k < 54272
  · simpa only [show 53760+(k-53760)=k by omega] using topBlock105 ⟨k-53760, by omega⟩
  by_cases b106 : k < 54784
  · simpa only [show 54272+(k-54272)=k by omega] using topBlock106 ⟨k-54272, by omega⟩
  by_cases b107 : k < 55296
  · simpa only [show 54784+(k-54784)=k by omega] using topBlock107 ⟨k-54784, by omega⟩
  by_cases b108 : k < 55808
  · simpa only [show 55296+(k-55296)=k by omega] using topBlock108 ⟨k-55296, by omega⟩
  by_cases b109 : k < 56320
  · simpa only [show 55808+(k-55808)=k by omega] using topBlock109 ⟨k-55808, by omega⟩
  by_cases b110 : k < 56832
  · simpa only [show 56320+(k-56320)=k by omega] using topBlock110 ⟨k-56320, by omega⟩
  by_cases b111 : k < 57344
  · simpa only [show 56832+(k-56832)=k by omega] using topBlock111 ⟨k-56832, by omega⟩
  by_cases b112 : k < 57856
  · simpa only [show 57344+(k-57344)=k by omega] using topBlock112 ⟨k-57344, by omega⟩
  by_cases b113 : k < 58368
  · simpa only [show 57856+(k-57856)=k by omega] using topBlock113 ⟨k-57856, by omega⟩
  by_cases b114 : k < 58880
  · simpa only [show 58368+(k-58368)=k by omega] using topBlock114 ⟨k-58368, by omega⟩
  by_cases b115 : k < 59392
  · simpa only [show 58880+(k-58880)=k by omega] using topBlock115 ⟨k-58880, by omega⟩
  by_cases b116 : k < 59904
  · simpa only [show 59392+(k-59392)=k by omega] using topBlock116 ⟨k-59392, by omega⟩
  by_cases b117 : k < 60416
  · simpa only [show 59904+(k-59904)=k by omega] using topBlock117 ⟨k-59904, by omega⟩
  by_cases b118 : k < 60928
  · simpa only [show 60416+(k-60416)=k by omega] using topBlock118 ⟨k-60416, by omega⟩
  by_cases b119 : k < 61440
  · simpa only [show 60928+(k-60928)=k by omega] using topBlock119 ⟨k-60928, by omega⟩
  by_cases b120 : k < 61952
  · simpa only [show 61440+(k-61440)=k by omega] using topBlock120 ⟨k-61440, by omega⟩
  by_cases b121 : k < 62464
  · simpa only [show 61952+(k-61952)=k by omega] using topBlock121 ⟨k-61952, by omega⟩
  by_cases b122 : k < 62976
  · simpa only [show 62464+(k-62464)=k by omega] using topBlock122 ⟨k-62464, by omega⟩
  by_cases b123 : k < 63488
  · simpa only [show 62976+(k-62976)=k by omega] using topBlock123 ⟨k-62976, by omega⟩
  by_cases b124 : k < 64000
  · simpa only [show 63488+(k-63488)=k by omega] using topBlock124 ⟨k-63488, by omega⟩
  by_cases b125 : k < 64512
  · simpa only [show 64000+(k-64000)=k by omega] using topBlock125 ⟨k-64000, by omega⟩
  by_cases b126 : k < 65024
  · simpa only [show 64512+(k-64512)=k by omega] using topBlock126 ⟨k-64512, by omega⟩
  by_cases b127 : k < 65536
  · simpa only [show 65024+(k-65024)=k by omega] using topBlock127 ⟨k-65024, by omega⟩
  simpa only [show 65536+(k-65536)=k by omega] using topBlock128 ⟨k-65536, by omega⟩
end CommitGolfCandidate.S10
