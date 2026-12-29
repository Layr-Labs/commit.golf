import CommitGolfCandidate.W64CommonCode
import CommitGolfCandidate.W64Slots

namespace CommitGolfCandidate.W64.GroupCode
open CommitGolf CommitGolfCandidate.W64.Slots
attribute [local irreducible] ArtifactEncoding.decode

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

/-- One advance after lanes 2, 6, …, 62; no separate tile-tail update. -/
def bump (lane : Nat) : Nat := if lane%4=2 then 1 else 0

theorem bump_one (l : Nat) (nz : bump l ≠ 0) : bump l=1 := by
  unfold bump at *;split <;> simp_all

def width (lane : Nat) := 196+bump lane
def startWord (lane : Nat) := 181079+196*lane+(lane+1)/4
def startWordCopy (c lane : Nat) := 181079+12560*c+196*lane+(lane+1)/4

def rawWord (n : Nat) : BitVec 32 :=
  if h : n<262072 then Artifact.commitCode.get 32 ⟨n,h⟩ else 0

def delivered (lane j : Nat) : BitVec 32 :=
  let n := startWord lane+j
  if h : n<262072 then Artifact.commitCode.get 32 ⟨n,h⟩ else 0

private def checkCopySlice (first len : Nat) : Bool :=
  (List.range len).all fun k =>
    let i := first + k
    (rawWord (181079 + 12560 + i) == rawWord (181079 + i)) &&
    (rawWord (181079 + 25120 + i) == rawWord (181079 + i)) &&
    (rawWord (181079 + 37680 + i) == rawWord (181079 + i))

private theorem cs_0 : checkCopySlice 0 256=true := by decide +kernel
private theorem cs_1 : checkCopySlice 256 256=true := by decide +kernel
private theorem cs_2 : checkCopySlice 512 256=true := by decide +kernel
private theorem cs_3 : checkCopySlice 768 256=true := by decide +kernel
private theorem cs_4 : checkCopySlice 1024 256=true := by decide +kernel
private theorem cs_5 : checkCopySlice 1280 256=true := by decide +kernel
private theorem cs_6 : checkCopySlice 1536 256=true := by decide +kernel
private theorem cs_7 : checkCopySlice 1792 256=true := by decide +kernel
private theorem cs_8 : checkCopySlice 2048 256=true := by decide +kernel
private theorem cs_9 : checkCopySlice 2304 256=true := by decide +kernel
private theorem cs_10 : checkCopySlice 2560 256=true := by decide +kernel
private theorem cs_11 : checkCopySlice 2816 256=true := by decide +kernel
private theorem cs_12 : checkCopySlice 3072 256=true := by decide +kernel
private theorem cs_13 : checkCopySlice 3328 256=true := by decide +kernel
private theorem cs_14 : checkCopySlice 3584 256=true := by decide +kernel
private theorem cs_15 : checkCopySlice 3840 256=true := by decide +kernel
private theorem cs_16 : checkCopySlice 4096 256=true := by decide +kernel
private theorem cs_17 : checkCopySlice 4352 256=true := by decide +kernel
private theorem cs_18 : checkCopySlice 4608 256=true := by decide +kernel
private theorem cs_19 : checkCopySlice 4864 256=true := by decide +kernel
private theorem cs_20 : checkCopySlice 5120 256=true := by decide +kernel
private theorem cs_21 : checkCopySlice 5376 256=true := by decide +kernel
private theorem cs_22 : checkCopySlice 5632 256=true := by decide +kernel
private theorem cs_23 : checkCopySlice 5888 256=true := by decide +kernel
private theorem cs_24 : checkCopySlice 6144 256=true := by decide +kernel
private theorem cs_25 : checkCopySlice 6400 256=true := by decide +kernel
private theorem cs_26 : checkCopySlice 6656 256=true := by decide +kernel
private theorem cs_27 : checkCopySlice 6912 256=true := by decide +kernel
private theorem cs_28 : checkCopySlice 7168 256=true := by decide +kernel
private theorem cs_29 : checkCopySlice 7424 256=true := by decide +kernel
private theorem cs_30 : checkCopySlice 7680 256=true := by decide +kernel
private theorem cs_31 : checkCopySlice 7936 256=true := by decide +kernel
private theorem cs_32 : checkCopySlice 8192 256=true := by decide +kernel
private theorem cs_33 : checkCopySlice 8448 256=true := by decide +kernel
private theorem cs_34 : checkCopySlice 8704 256=true := by decide +kernel
private theorem cs_35 : checkCopySlice 8960 256=true := by decide +kernel
private theorem cs_36 : checkCopySlice 9216 256=true := by decide +kernel
private theorem cs_37 : checkCopySlice 9472 256=true := by decide +kernel
private theorem cs_38 : checkCopySlice 9728 256=true := by decide +kernel
private theorem cs_39 : checkCopySlice 9984 256=true := by decide +kernel
private theorem cs_40 : checkCopySlice 10240 256=true := by decide +kernel
private theorem cs_41 : checkCopySlice 10496 256=true := by decide +kernel
private theorem cs_42 : checkCopySlice 10752 256=true := by decide +kernel
private theorem cs_43 : checkCopySlice 11008 256=true := by decide +kernel
private theorem cs_44 : checkCopySlice 11264 256=true := by decide +kernel
private theorem cs_45 : checkCopySlice 11520 256=true := by decide +kernel
private theorem cs_46 : checkCopySlice 11776 256=true := by decide +kernel
private theorem cs_47 : checkCopySlice 12032 256=true := by decide +kernel
private theorem cs_48 : checkCopySlice 12288 256=true := by decide +kernel
private theorem cs_49 : checkCopySlice 12544 16=true := by decide +kernel

private def copyOk (i : Nat) : Prop :=
  rawWord (181079 + 12560 + i) = rawWord (181079 + i) ∧
  rawWord (181079 + 25120 + i) = rawWord (181079 + i) ∧
  rawWord (181079 + 37680 + i) = rawWord (181079 + i)

private theorem sliceCopy (first len i : Nat) (ok : checkCopySlice first len=true)
    (lo : first ≤ i) (hi : i < first+len) : copyOk i := by
  simp only [checkCopySlice,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  have hit := ok (i-first) (List.mem_range.mpr (by omega))
  simpa only [copyOk,show first+(i-first)=i by omega,and_assoc] using hit

private theorem copy_all (i : Nat) (h : i<12560) : copyOk i := by
  by_cases h_6400 : i<6400
  · by_cases h_3072 : i<3072
    · by_cases h_1536 : i<1536
      · by_cases h_768 : i<768
        · by_cases h_256 : i<256
          · exact sliceCopy _ _ _ cs_0 (by omega) (by omega)
          · by_cases h_512 : i<512
            · exact sliceCopy _ _ _ cs_1 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_2 (by omega) (by omega)
        · by_cases h_1024 : i<1024
          · exact sliceCopy _ _ _ cs_3 (by omega) (by omega)
          · by_cases h_1280 : i<1280
            · exact sliceCopy _ _ _ cs_4 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_5 (by omega) (by omega)
      · by_cases h_2304 : i<2304
        · by_cases h_1792 : i<1792
          · exact sliceCopy _ _ _ cs_6 (by omega) (by omega)
          · by_cases h_2048 : i<2048
            · exact sliceCopy _ _ _ cs_7 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_8 (by omega) (by omega)
        · by_cases h_2560 : i<2560
          · exact sliceCopy _ _ _ cs_9 (by omega) (by omega)
          · by_cases h_2816 : i<2816
            · exact sliceCopy _ _ _ cs_10 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_11 (by omega) (by omega)
    · by_cases h_4608 : i<4608
      · by_cases h_3840 : i<3840
        · by_cases h_3328 : i<3328
          · exact sliceCopy _ _ _ cs_12 (by omega) (by omega)
          · by_cases h_3584 : i<3584
            · exact sliceCopy _ _ _ cs_13 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_14 (by omega) (by omega)
        · by_cases h_4096 : i<4096
          · exact sliceCopy _ _ _ cs_15 (by omega) (by omega)
          · by_cases h_4352 : i<4352
            · exact sliceCopy _ _ _ cs_16 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_17 (by omega) (by omega)
      · by_cases h_5376 : i<5376
        · by_cases h_4864 : i<4864
          · exact sliceCopy _ _ _ cs_18 (by omega) (by omega)
          · by_cases h_5120 : i<5120
            · exact sliceCopy _ _ _ cs_19 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_20 (by omega) (by omega)
        · by_cases h_5888 : i<5888
          · by_cases h_5632 : i<5632
            · exact sliceCopy _ _ _ cs_21 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_22 (by omega) (by omega)
          · by_cases h_6144 : i<6144
            · exact sliceCopy _ _ _ cs_23 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_24 (by omega) (by omega)
  · by_cases h_9472 : i<9472
    · by_cases h_7936 : i<7936
      · by_cases h_7168 : i<7168
        · by_cases h_6656 : i<6656
          · exact sliceCopy _ _ _ cs_25 (by omega) (by omega)
          · by_cases h_6912 : i<6912
            · exact sliceCopy _ _ _ cs_26 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_27 (by omega) (by omega)
        · by_cases h_7424 : i<7424
          · exact sliceCopy _ _ _ cs_28 (by omega) (by omega)
          · by_cases h_7680 : i<7680
            · exact sliceCopy _ _ _ cs_29 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_30 (by omega) (by omega)
      · by_cases h_8704 : i<8704
        · by_cases h_8192 : i<8192
          · exact sliceCopy _ _ _ cs_31 (by omega) (by omega)
          · by_cases h_8448 : i<8448
            · exact sliceCopy _ _ _ cs_32 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_33 (by omega) (by omega)
        · by_cases h_8960 : i<8960
          · exact sliceCopy _ _ _ cs_34 (by omega) (by omega)
          · by_cases h_9216 : i<9216
            · exact sliceCopy _ _ _ cs_35 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_36 (by omega) (by omega)
    · by_cases h_11008 : i<11008
      · by_cases h_10240 : i<10240
        · by_cases h_9728 : i<9728
          · exact sliceCopy _ _ _ cs_37 (by omega) (by omega)
          · by_cases h_9984 : i<9984
            · exact sliceCopy _ _ _ cs_38 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_39 (by omega) (by omega)
        · by_cases h_10496 : i<10496
          · exact sliceCopy _ _ _ cs_40 (by omega) (by omega)
          · by_cases h_10752 : i<10752
            · exact sliceCopy _ _ _ cs_41 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_42 (by omega) (by omega)
      · by_cases h_11776 : i<11776
        · by_cases h_11264 : i<11264
          · exact sliceCopy _ _ _ cs_43 (by omega) (by omega)
          · by_cases h_11520 : i<11520
            · exact sliceCopy _ _ _ cs_44 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_45 (by omega) (by omega)
        · by_cases h_12288 : i<12288
          · by_cases h_12032 : i<12032
            · exact sliceCopy _ _ _ cs_46 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_47 (by omega) (by omega)
          · by_cases h_12544 : i<12544
            · exact sliceCopy _ _ _ cs_48 (by omega) (by omega)
            · exact sliceCopy _ _ _ cs_49 (by omega) (by omega)

theorem copy_word_eq (c : Fin 4) (i : Nat) (hi : i<12560) :
    rawWord (181079 + 12560*c.val + i) = rawWord (181079 + i) := by
  have h := copy_all i hi
  have hc := c.isLt
  generalize c.val = k at *
  interval_cases k
  · simp
  · simpa using h.1
  · simpa using h.2.1
  · simpa using h.2.2

theorem copy_delivered (c : Fin 4) (lane j : Nat) (hl : lane<64) (hj : j<width lane) :
    rawWord (startWordCopy c.val lane + j) = delivered lane j := by
  let off := 196*lane + (lane+1)/4 + j
  have hoff : off < 12560 := by dsimp [off]; unfold width bump at hj; split at hj <;> omega
  have eq1 : startWordCopy c.val lane + j = 181079 + 12560*c.val + off := by
    dsimp [startWordCopy, off]; omega
  have eq0 : startWord lane + j = 181079 + off := by
    dsimp [startWord, off]; omega
  rw [eq1, copy_word_eq c off hoff]
  unfold delivered rawWord
  rw [eq0]

end CommitGolfCandidate.W64.GroupCode
