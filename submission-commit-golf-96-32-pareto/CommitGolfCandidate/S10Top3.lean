import CommitGolfCandidate.S10TopDef
set_option Elab.async false
namespace CommitGolfCandidate.S10
open Machine (W)
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
theorem topBlock129 : ∀ i : Fin 512, packedTopWord (66048+i.val)=W (topWord (66048+i.val)) := by decide +kernel
theorem topBlock130 : ∀ i : Fin 512, packedTopWord (66560+i.val)=W (topWord (66560+i.val)) := by decide +kernel
theorem topBlock131 : ∀ i : Fin 512, packedTopWord (67072+i.val)=W (topWord (67072+i.val)) := by decide +kernel
theorem topBlock132 : ∀ i : Fin 512, packedTopWord (67584+i.val)=W (topWord (67584+i.val)) := by decide +kernel
theorem topBlock133 : ∀ i : Fin 512, packedTopWord (68096+i.val)=W (topWord (68096+i.val)) := by decide +kernel
theorem topBlock134 : ∀ i : Fin 512, packedTopWord (68608+i.val)=W (topWord (68608+i.val)) := by decide +kernel
theorem topBlock135 : ∀ i : Fin 512, packedTopWord (69120+i.val)=W (topWord (69120+i.val)) := by decide +kernel
theorem topBlock136 : ∀ i : Fin 512, packedTopWord (69632+i.val)=W (topWord (69632+i.val)) := by decide +kernel
theorem topBlock137 : ∀ i : Fin 512, packedTopWord (70144+i.val)=W (topWord (70144+i.val)) := by decide +kernel
theorem topBlock138 : ∀ i : Fin 512, packedTopWord (70656+i.val)=W (topWord (70656+i.val)) := by decide +kernel
theorem topBlock139 : ∀ i : Fin 512, packedTopWord (71168+i.val)=W (topWord (71168+i.val)) := by decide +kernel
theorem topBlock140 : ∀ i : Fin 512, packedTopWord (71680+i.val)=W (topWord (71680+i.val)) := by decide +kernel
theorem topBlock141 : ∀ i : Fin 512, packedTopWord (72192+i.val)=W (topWord (72192+i.val)) := by decide +kernel
theorem topBlock142 : ∀ i : Fin 512, packedTopWord (72704+i.val)=W (topWord (72704+i.val)) := by decide +kernel
theorem topBlock143 : ∀ i : Fin 512, packedTopWord (73216+i.val)=W (topWord (73216+i.val)) := by decide +kernel
theorem topBlock144 : ∀ i : Fin 512, packedTopWord (73728+i.val)=W (topWord (73728+i.val)) := by decide +kernel
theorem topBlock145 : ∀ i : Fin 512, packedTopWord (74240+i.val)=W (topWord (74240+i.val)) := by decide +kernel
theorem topBlock146 : ∀ i : Fin 512, packedTopWord (74752+i.val)=W (topWord (74752+i.val)) := by decide +kernel
theorem topBlock147 : ∀ i : Fin 512, packedTopWord (75264+i.val)=W (topWord (75264+i.val)) := by decide +kernel
theorem topBlock148 : ∀ i : Fin 512, packedTopWord (75776+i.val)=W (topWord (75776+i.val)) := by decide +kernel
theorem topBlock149 : ∀ i : Fin 512, packedTopWord (76288+i.val)=W (topWord (76288+i.val)) := by decide +kernel
theorem topBlock150 : ∀ i : Fin 512, packedTopWord (76800+i.val)=W (topWord (76800+i.val)) := by decide +kernel
theorem topBlock151 : ∀ i : Fin 512, packedTopWord (77312+i.val)=W (topWord (77312+i.val)) := by decide +kernel
theorem topBlock152 : ∀ i : Fin 512, packedTopWord (77824+i.val)=W (topWord (77824+i.val)) := by decide +kernel
theorem topBlock153 : ∀ i : Fin 512, packedTopWord (78336+i.val)=W (topWord (78336+i.val)) := by decide +kernel
theorem topBlock154 : ∀ i : Fin 512, packedTopWord (78848+i.val)=W (topWord (78848+i.val)) := by decide +kernel
theorem topBlock155 : ∀ i : Fin 512, packedTopWord (79360+i.val)=W (topWord (79360+i.val)) := by decide +kernel
theorem topBlock156 : ∀ i : Fin 512, packedTopWord (79872+i.val)=W (topWord (79872+i.val)) := by decide +kernel
theorem topBlock157 : ∀ i : Fin 512, packedTopWord (80384+i.val)=W (topWord (80384+i.val)) := by decide +kernel
theorem topBlock158 : ∀ i : Fin 512, packedTopWord (80896+i.val)=W (topWord (80896+i.val)) := by decide +kernel
theorem topBlock159 : ∀ i : Fin 512, packedTopWord (81408+i.val)=W (topWord (81408+i.val)) := by decide +kernel
theorem topBlock160 : ∀ i : Fin 512, packedTopWord (81920+i.val)=W (topWord (81920+i.val)) := by decide +kernel
theorem topBlock161 : ∀ i : Fin 512, packedTopWord (82432+i.val)=W (topWord (82432+i.val)) := by decide +kernel
theorem topBlock162 : ∀ i : Fin 512, packedTopWord (82944+i.val)=W (topWord (82944+i.val)) := by decide +kernel
theorem topBlock163 : ∀ i : Fin 512, packedTopWord (83456+i.val)=W (topWord (83456+i.val)) := by decide +kernel
theorem topBlock164 : ∀ i : Fin 512, packedTopWord (83968+i.val)=W (topWord (83968+i.val)) := by decide +kernel
theorem topBlock165 : ∀ i : Fin 512, packedTopWord (84480+i.val)=W (topWord (84480+i.val)) := by decide +kernel
theorem topBlock166 : ∀ i : Fin 512, packedTopWord (84992+i.val)=W (topWord (84992+i.val)) := by decide +kernel
theorem topBlock167 : ∀ i : Fin 512, packedTopWord (85504+i.val)=W (topWord (85504+i.val)) := by decide +kernel
theorem topBlock168 : ∀ i : Fin 512, packedTopWord (86016+i.val)=W (topWord (86016+i.val)) := by decide +kernel
theorem topBlock169 : ∀ i : Fin 512, packedTopWord (86528+i.val)=W (topWord (86528+i.val)) := by decide +kernel
theorem topBlock170 : ∀ i : Fin 512, packedTopWord (87040+i.val)=W (topWord (87040+i.val)) := by decide +kernel
theorem topPart3 (k : Nat) (hlo : 66048 ≤ k) (hhi : k < 87552) : packedTopWord k = W (topWord k) := by
  by_cases b129 : k < 66560
  · simpa only [show 66048+(k-66048)=k by omega] using topBlock129 ⟨k-66048, by omega⟩
  by_cases b130 : k < 67072
  · simpa only [show 66560+(k-66560)=k by omega] using topBlock130 ⟨k-66560, by omega⟩
  by_cases b131 : k < 67584
  · simpa only [show 67072+(k-67072)=k by omega] using topBlock131 ⟨k-67072, by omega⟩
  by_cases b132 : k < 68096
  · simpa only [show 67584+(k-67584)=k by omega] using topBlock132 ⟨k-67584, by omega⟩
  by_cases b133 : k < 68608
  · simpa only [show 68096+(k-68096)=k by omega] using topBlock133 ⟨k-68096, by omega⟩
  by_cases b134 : k < 69120
  · simpa only [show 68608+(k-68608)=k by omega] using topBlock134 ⟨k-68608, by omega⟩
  by_cases b135 : k < 69632
  · simpa only [show 69120+(k-69120)=k by omega] using topBlock135 ⟨k-69120, by omega⟩
  by_cases b136 : k < 70144
  · simpa only [show 69632+(k-69632)=k by omega] using topBlock136 ⟨k-69632, by omega⟩
  by_cases b137 : k < 70656
  · simpa only [show 70144+(k-70144)=k by omega] using topBlock137 ⟨k-70144, by omega⟩
  by_cases b138 : k < 71168
  · simpa only [show 70656+(k-70656)=k by omega] using topBlock138 ⟨k-70656, by omega⟩
  by_cases b139 : k < 71680
  · simpa only [show 71168+(k-71168)=k by omega] using topBlock139 ⟨k-71168, by omega⟩
  by_cases b140 : k < 72192
  · simpa only [show 71680+(k-71680)=k by omega] using topBlock140 ⟨k-71680, by omega⟩
  by_cases b141 : k < 72704
  · simpa only [show 72192+(k-72192)=k by omega] using topBlock141 ⟨k-72192, by omega⟩
  by_cases b142 : k < 73216
  · simpa only [show 72704+(k-72704)=k by omega] using topBlock142 ⟨k-72704, by omega⟩
  by_cases b143 : k < 73728
  · simpa only [show 73216+(k-73216)=k by omega] using topBlock143 ⟨k-73216, by omega⟩
  by_cases b144 : k < 74240
  · simpa only [show 73728+(k-73728)=k by omega] using topBlock144 ⟨k-73728, by omega⟩
  by_cases b145 : k < 74752
  · simpa only [show 74240+(k-74240)=k by omega] using topBlock145 ⟨k-74240, by omega⟩
  by_cases b146 : k < 75264
  · simpa only [show 74752+(k-74752)=k by omega] using topBlock146 ⟨k-74752, by omega⟩
  by_cases b147 : k < 75776
  · simpa only [show 75264+(k-75264)=k by omega] using topBlock147 ⟨k-75264, by omega⟩
  by_cases b148 : k < 76288
  · simpa only [show 75776+(k-75776)=k by omega] using topBlock148 ⟨k-75776, by omega⟩
  by_cases b149 : k < 76800
  · simpa only [show 76288+(k-76288)=k by omega] using topBlock149 ⟨k-76288, by omega⟩
  by_cases b150 : k < 77312
  · simpa only [show 76800+(k-76800)=k by omega] using topBlock150 ⟨k-76800, by omega⟩
  by_cases b151 : k < 77824
  · simpa only [show 77312+(k-77312)=k by omega] using topBlock151 ⟨k-77312, by omega⟩
  by_cases b152 : k < 78336
  · simpa only [show 77824+(k-77824)=k by omega] using topBlock152 ⟨k-77824, by omega⟩
  by_cases b153 : k < 78848
  · simpa only [show 78336+(k-78336)=k by omega] using topBlock153 ⟨k-78336, by omega⟩
  by_cases b154 : k < 79360
  · simpa only [show 78848+(k-78848)=k by omega] using topBlock154 ⟨k-78848, by omega⟩
  by_cases b155 : k < 79872
  · simpa only [show 79360+(k-79360)=k by omega] using topBlock155 ⟨k-79360, by omega⟩
  by_cases b156 : k < 80384
  · simpa only [show 79872+(k-79872)=k by omega] using topBlock156 ⟨k-79872, by omega⟩
  by_cases b157 : k < 80896
  · simpa only [show 80384+(k-80384)=k by omega] using topBlock157 ⟨k-80384, by omega⟩
  by_cases b158 : k < 81408
  · simpa only [show 80896+(k-80896)=k by omega] using topBlock158 ⟨k-80896, by omega⟩
  by_cases b159 : k < 81920
  · simpa only [show 81408+(k-81408)=k by omega] using topBlock159 ⟨k-81408, by omega⟩
  by_cases b160 : k < 82432
  · simpa only [show 81920+(k-81920)=k by omega] using topBlock160 ⟨k-81920, by omega⟩
  by_cases b161 : k < 82944
  · simpa only [show 82432+(k-82432)=k by omega] using topBlock161 ⟨k-82432, by omega⟩
  by_cases b162 : k < 83456
  · simpa only [show 82944+(k-82944)=k by omega] using topBlock162 ⟨k-82944, by omega⟩
  by_cases b163 : k < 83968
  · simpa only [show 83456+(k-83456)=k by omega] using topBlock163 ⟨k-83456, by omega⟩
  by_cases b164 : k < 84480
  · simpa only [show 83968+(k-83968)=k by omega] using topBlock164 ⟨k-83968, by omega⟩
  by_cases b165 : k < 84992
  · simpa only [show 84480+(k-84480)=k by omega] using topBlock165 ⟨k-84480, by omega⟩
  by_cases b166 : k < 85504
  · simpa only [show 84992+(k-84992)=k by omega] using topBlock166 ⟨k-84992, by omega⟩
  by_cases b167 : k < 86016
  · simpa only [show 85504+(k-85504)=k by omega] using topBlock167 ⟨k-85504, by omega⟩
  by_cases b168 : k < 86528
  · simpa only [show 86016+(k-86016)=k by omega] using topBlock168 ⟨k-86016, by omega⟩
  by_cases b169 : k < 87040
  · simpa only [show 86528+(k-86528)=k by omega] using topBlock169 ⟨k-86528, by omega⟩
  simpa only [show 87040+(k-87040)=k by omega] using topBlock170 ⟨k-87040, by omega⟩
end CommitGolfCandidate.S10
