import CommitGolfCandidate.S10TopDef
set_option Elab.async false
namespace CommitGolfCandidate.S10
open Machine (W)
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
theorem topBlock0 : ∀ i : Fin 512, packedTopWord (0+i.val)=W (topWord (0+i.val)) := by decide +kernel
theorem topBlock1 : ∀ i : Fin 512, packedTopWord (512+i.val)=W (topWord (512+i.val)) := by decide +kernel
theorem topBlock2 : ∀ i : Fin 512, packedTopWord (1024+i.val)=W (topWord (1024+i.val)) := by decide +kernel
theorem topBlock3 : ∀ i : Fin 512, packedTopWord (1536+i.val)=W (topWord (1536+i.val)) := by decide +kernel
theorem topBlock4 : ∀ i : Fin 512, packedTopWord (2048+i.val)=W (topWord (2048+i.val)) := by decide +kernel
theorem topBlock5 : ∀ i : Fin 512, packedTopWord (2560+i.val)=W (topWord (2560+i.val)) := by decide +kernel
theorem topBlock6 : ∀ i : Fin 512, packedTopWord (3072+i.val)=W (topWord (3072+i.val)) := by decide +kernel
theorem topBlock7 : ∀ i : Fin 512, packedTopWord (3584+i.val)=W (topWord (3584+i.val)) := by decide +kernel
theorem topBlock8 : ∀ i : Fin 512, packedTopWord (4096+i.val)=W (topWord (4096+i.val)) := by decide +kernel
theorem topBlock9 : ∀ i : Fin 512, packedTopWord (4608+i.val)=W (topWord (4608+i.val)) := by decide +kernel
theorem topBlock10 : ∀ i : Fin 512, packedTopWord (5120+i.val)=W (topWord (5120+i.val)) := by decide +kernel
theorem topBlock11 : ∀ i : Fin 512, packedTopWord (5632+i.val)=W (topWord (5632+i.val)) := by decide +kernel
theorem topBlock12 : ∀ i : Fin 512, packedTopWord (6144+i.val)=W (topWord (6144+i.val)) := by decide +kernel
theorem topBlock13 : ∀ i : Fin 512, packedTopWord (6656+i.val)=W (topWord (6656+i.val)) := by decide +kernel
theorem topBlock14 : ∀ i : Fin 512, packedTopWord (7168+i.val)=W (topWord (7168+i.val)) := by decide +kernel
theorem topBlock15 : ∀ i : Fin 512, packedTopWord (7680+i.val)=W (topWord (7680+i.val)) := by decide +kernel
theorem topBlock16 : ∀ i : Fin 512, packedTopWord (8192+i.val)=W (topWord (8192+i.val)) := by decide +kernel
theorem topBlock17 : ∀ i : Fin 512, packedTopWord (8704+i.val)=W (topWord (8704+i.val)) := by decide +kernel
theorem topBlock18 : ∀ i : Fin 512, packedTopWord (9216+i.val)=W (topWord (9216+i.val)) := by decide +kernel
theorem topBlock19 : ∀ i : Fin 512, packedTopWord (9728+i.val)=W (topWord (9728+i.val)) := by decide +kernel
theorem topBlock20 : ∀ i : Fin 512, packedTopWord (10240+i.val)=W (topWord (10240+i.val)) := by decide +kernel
theorem topBlock21 : ∀ i : Fin 512, packedTopWord (10752+i.val)=W (topWord (10752+i.val)) := by decide +kernel
theorem topBlock22 : ∀ i : Fin 512, packedTopWord (11264+i.val)=W (topWord (11264+i.val)) := by decide +kernel
theorem topBlock23 : ∀ i : Fin 512, packedTopWord (11776+i.val)=W (topWord (11776+i.val)) := by decide +kernel
theorem topBlock24 : ∀ i : Fin 512, packedTopWord (12288+i.val)=W (topWord (12288+i.val)) := by decide +kernel
theorem topBlock25 : ∀ i : Fin 512, packedTopWord (12800+i.val)=W (topWord (12800+i.val)) := by decide +kernel
theorem topBlock26 : ∀ i : Fin 512, packedTopWord (13312+i.val)=W (topWord (13312+i.val)) := by decide +kernel
theorem topBlock27 : ∀ i : Fin 512, packedTopWord (13824+i.val)=W (topWord (13824+i.val)) := by decide +kernel
theorem topBlock28 : ∀ i : Fin 512, packedTopWord (14336+i.val)=W (topWord (14336+i.val)) := by decide +kernel
theorem topBlock29 : ∀ i : Fin 512, packedTopWord (14848+i.val)=W (topWord (14848+i.val)) := by decide +kernel
theorem topBlock30 : ∀ i : Fin 512, packedTopWord (15360+i.val)=W (topWord (15360+i.val)) := by decide +kernel
theorem topBlock31 : ∀ i : Fin 512, packedTopWord (15872+i.val)=W (topWord (15872+i.val)) := by decide +kernel
theorem topBlock32 : ∀ i : Fin 512, packedTopWord (16384+i.val)=W (topWord (16384+i.val)) := by decide +kernel
theorem topBlock33 : ∀ i : Fin 512, packedTopWord (16896+i.val)=W (topWord (16896+i.val)) := by decide +kernel
theorem topBlock34 : ∀ i : Fin 512, packedTopWord (17408+i.val)=W (topWord (17408+i.val)) := by decide +kernel
theorem topBlock35 : ∀ i : Fin 512, packedTopWord (17920+i.val)=W (topWord (17920+i.val)) := by decide +kernel
theorem topBlock36 : ∀ i : Fin 512, packedTopWord (18432+i.val)=W (topWord (18432+i.val)) := by decide +kernel
theorem topBlock37 : ∀ i : Fin 512, packedTopWord (18944+i.val)=W (topWord (18944+i.val)) := by decide +kernel
theorem topBlock38 : ∀ i : Fin 512, packedTopWord (19456+i.val)=W (topWord (19456+i.val)) := by decide +kernel
theorem topBlock39 : ∀ i : Fin 512, packedTopWord (19968+i.val)=W (topWord (19968+i.val)) := by decide +kernel
theorem topBlock40 : ∀ i : Fin 512, packedTopWord (20480+i.val)=W (topWord (20480+i.val)) := by decide +kernel
theorem topBlock41 : ∀ i : Fin 512, packedTopWord (20992+i.val)=W (topWord (20992+i.val)) := by decide +kernel
theorem topBlock42 : ∀ i : Fin 512, packedTopWord (21504+i.val)=W (topWord (21504+i.val)) := by decide +kernel
theorem topPart0 (k : Nat) (hlo : 0 ≤ k) (hhi : k < 22016) : packedTopWord k = W (topWord k) := by
  by_cases b0 : k < 512
  · simpa only [show 0+(k-0)=k by omega] using topBlock0 ⟨k-0, by omega⟩
  by_cases b1 : k < 1024
  · simpa only [show 512+(k-512)=k by omega] using topBlock1 ⟨k-512, by omega⟩
  by_cases b2 : k < 1536
  · simpa only [show 1024+(k-1024)=k by omega] using topBlock2 ⟨k-1024, by omega⟩
  by_cases b3 : k < 2048
  · simpa only [show 1536+(k-1536)=k by omega] using topBlock3 ⟨k-1536, by omega⟩
  by_cases b4 : k < 2560
  · simpa only [show 2048+(k-2048)=k by omega] using topBlock4 ⟨k-2048, by omega⟩
  by_cases b5 : k < 3072
  · simpa only [show 2560+(k-2560)=k by omega] using topBlock5 ⟨k-2560, by omega⟩
  by_cases b6 : k < 3584
  · simpa only [show 3072+(k-3072)=k by omega] using topBlock6 ⟨k-3072, by omega⟩
  by_cases b7 : k < 4096
  · simpa only [show 3584+(k-3584)=k by omega] using topBlock7 ⟨k-3584, by omega⟩
  by_cases b8 : k < 4608
  · simpa only [show 4096+(k-4096)=k by omega] using topBlock8 ⟨k-4096, by omega⟩
  by_cases b9 : k < 5120
  · simpa only [show 4608+(k-4608)=k by omega] using topBlock9 ⟨k-4608, by omega⟩
  by_cases b10 : k < 5632
  · simpa only [show 5120+(k-5120)=k by omega] using topBlock10 ⟨k-5120, by omega⟩
  by_cases b11 : k < 6144
  · simpa only [show 5632+(k-5632)=k by omega] using topBlock11 ⟨k-5632, by omega⟩
  by_cases b12 : k < 6656
  · simpa only [show 6144+(k-6144)=k by omega] using topBlock12 ⟨k-6144, by omega⟩
  by_cases b13 : k < 7168
  · simpa only [show 6656+(k-6656)=k by omega] using topBlock13 ⟨k-6656, by omega⟩
  by_cases b14 : k < 7680
  · simpa only [show 7168+(k-7168)=k by omega] using topBlock14 ⟨k-7168, by omega⟩
  by_cases b15 : k < 8192
  · simpa only [show 7680+(k-7680)=k by omega] using topBlock15 ⟨k-7680, by omega⟩
  by_cases b16 : k < 8704
  · simpa only [show 8192+(k-8192)=k by omega] using topBlock16 ⟨k-8192, by omega⟩
  by_cases b17 : k < 9216
  · simpa only [show 8704+(k-8704)=k by omega] using topBlock17 ⟨k-8704, by omega⟩
  by_cases b18 : k < 9728
  · simpa only [show 9216+(k-9216)=k by omega] using topBlock18 ⟨k-9216, by omega⟩
  by_cases b19 : k < 10240
  · simpa only [show 9728+(k-9728)=k by omega] using topBlock19 ⟨k-9728, by omega⟩
  by_cases b20 : k < 10752
  · simpa only [show 10240+(k-10240)=k by omega] using topBlock20 ⟨k-10240, by omega⟩
  by_cases b21 : k < 11264
  · simpa only [show 10752+(k-10752)=k by omega] using topBlock21 ⟨k-10752, by omega⟩
  by_cases b22 : k < 11776
  · simpa only [show 11264+(k-11264)=k by omega] using topBlock22 ⟨k-11264, by omega⟩
  by_cases b23 : k < 12288
  · simpa only [show 11776+(k-11776)=k by omega] using topBlock23 ⟨k-11776, by omega⟩
  by_cases b24 : k < 12800
  · simpa only [show 12288+(k-12288)=k by omega] using topBlock24 ⟨k-12288, by omega⟩
  by_cases b25 : k < 13312
  · simpa only [show 12800+(k-12800)=k by omega] using topBlock25 ⟨k-12800, by omega⟩
  by_cases b26 : k < 13824
  · simpa only [show 13312+(k-13312)=k by omega] using topBlock26 ⟨k-13312, by omega⟩
  by_cases b27 : k < 14336
  · simpa only [show 13824+(k-13824)=k by omega] using topBlock27 ⟨k-13824, by omega⟩
  by_cases b28 : k < 14848
  · simpa only [show 14336+(k-14336)=k by omega] using topBlock28 ⟨k-14336, by omega⟩
  by_cases b29 : k < 15360
  · simpa only [show 14848+(k-14848)=k by omega] using topBlock29 ⟨k-14848, by omega⟩
  by_cases b30 : k < 15872
  · simpa only [show 15360+(k-15360)=k by omega] using topBlock30 ⟨k-15360, by omega⟩
  by_cases b31 : k < 16384
  · simpa only [show 15872+(k-15872)=k by omega] using topBlock31 ⟨k-15872, by omega⟩
  by_cases b32 : k < 16896
  · simpa only [show 16384+(k-16384)=k by omega] using topBlock32 ⟨k-16384, by omega⟩
  by_cases b33 : k < 17408
  · simpa only [show 16896+(k-16896)=k by omega] using topBlock33 ⟨k-16896, by omega⟩
  by_cases b34 : k < 17920
  · simpa only [show 17408+(k-17408)=k by omega] using topBlock34 ⟨k-17408, by omega⟩
  by_cases b35 : k < 18432
  · simpa only [show 17920+(k-17920)=k by omega] using topBlock35 ⟨k-17920, by omega⟩
  by_cases b36 : k < 18944
  · simpa only [show 18432+(k-18432)=k by omega] using topBlock36 ⟨k-18432, by omega⟩
  by_cases b37 : k < 19456
  · simpa only [show 18944+(k-18944)=k by omega] using topBlock37 ⟨k-18944, by omega⟩
  by_cases b38 : k < 19968
  · simpa only [show 19456+(k-19456)=k by omega] using topBlock38 ⟨k-19456, by omega⟩
  by_cases b39 : k < 20480
  · simpa only [show 19968+(k-19968)=k by omega] using topBlock39 ⟨k-19968, by omega⟩
  by_cases b40 : k < 20992
  · simpa only [show 20480+(k-20480)=k by omega] using topBlock40 ⟨k-20480, by omega⟩
  by_cases b41 : k < 21504
  · simpa only [show 20992+(k-20992)=k by omega] using topBlock41 ⟨k-20992, by omega⟩
  simpa only [show 21504+(k-21504)=k by omega] using topBlock42 ⟨k-21504, by omega⟩
end CommitGolfCandidate.S10
