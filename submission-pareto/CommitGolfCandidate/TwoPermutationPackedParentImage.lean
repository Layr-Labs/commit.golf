import CommitGolf.Artifact
import CommitGolfCandidate.TwoPermutationHalfParents
import CommitGolfCandidate.TwoPermutationCommitRun

/-! The delivered commit image from word 45133: a five-word prelude loads the digest
mask into x30 and the level-one stop address into x28, then the unrolled four-word
240-bit parents with their latch, never-fetched filler, the
28679 unrolled six-word 238-bit parents from word 61039, their latch, and the root copy. -/
namespace TwoPermutationPrototype.RV64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def mixedParentWord (index : Nat) : BitVec 32 :=
  if index%6=0 then 0x00000073 else if index%6=1 then 0x01863f83 else if index%6=2 then 0x01efffb3
  else if index%6=3 then 0x01f63c23 else if index%6=4 then 0xfc050513 else 0xfe060613

def mixedHalfWord (index : Nat) : BitVec 32 :=
  if index%4=0 then 0x00000073 else if index%4=1 then 0x00061f23 else if index%4=2 then 0xfc050513
  else 0xfe060613

def mixedPreludeWords : List (BitVec 32) := [0x481b706f,0x012f5f13,0x04000e37,0x009e0e33,0xfe0e0e13]

def mixedLatchWords : List (BitVec 32) := [0x01c60463,0xffdf106f,0x1159406f]

def mixedRootWords : List (BitVec 32) :=
  [0x0204bf83,0x01f43023,0x0284bf83,0x01f43423,0x0304bf83,0x01f43823,0x0384bf83,0x01f43c23,0x00100293,0x00000513,0x00000073]

def mixedExpectedWord (index : Nat) : BitVec 32 :=
  if index<45138 then mixedPreludeWords.getD (index-45133) 0
  else if index<59474 then mixedHalfWord (index-45138)
  else if index<59477 then mixedLatchWords.getD (index-59474) 0
  else if index<61039 then 0x00000013
  else if index<233113 then mixedParentWord (index-45133)
  else if index=233113 then 0x00960463
  else if index=233114 then 0xf555706f
  else mixedRootWords.getD (index-(233113+2)) 0

def hwPreludeWords : List (BitVec 32) := [0xfff00f13,0x012f5f13,0x04000e37,0x009e0e33,0xfe0e0e13]

def hwTailWords : List (BitVec 32) := [0x01c60463,0xffde306f,0xc95ce06f]

/-- The appended block: prelude copy, 7168 unrolled four-word half parents, latch and exit jump. -/
def hwExpectedWord (index : Nat) : BitVec 32 :=
  if index<233330 then hwPreludeWords.getD (index-233325) 0
  else if index<262002 then mixedHalfWord (index-233330)
  else hwTailWords.getD (index-262002) 0

private def ParentRangeMatches {count : Nat} (packed : ArtifactEncoding.Packed count)
    (offset : Nat) : Prop :=
  ∀ i : Fin count, 45133≤offset+i.val → offset+i.val<233126 →
    packed.get 32 i=mixedExpectedWord (offset+i.val)

private theorem parent_range_join {leftCount rightCount : Nat}
    (left : ArtifactEncoding.Packed leftCount) (right : ArtifactEncoding.Packed rightCount)
    (offset : Nat) (first : ParentRangeMatches left offset)
    (last : ParentRangeMatches right (offset+leftCount)) :
    ParentRangeMatches (.join left right) offset := by
  intro index lower upper
  by_cases inside : index.val<leftCount
  · rw [ArtifactEncoding.get_join_left 32 left right index inside]
    exact first ⟨index.val,inside⟩ lower upper
  · rw [ArtifactEncoding.get_join_right 32 left right index inside]
    have position : offset+leftCount+(index.val-leftCount)=offset+index.val := by omega
    have equal := last ⟨index.val-leftCount,by omega⟩ (by simpa only [position] using lower)
      (by simpa only [position] using upper)
    simpa only [position] using equal

private theorem parent_periodic_window (packed : ArtifactEncoding.Packed 512)
    (offset phase : Nat) (alignment : (offset-45133)%6=phase%6)
    (inside : 61039≤offset) (ends : offset+512≤233113)
    (decode : ∀ i : Fin 512, packed.get 32 i=mixedParentWord (phase+i.val)) :
    ParentRangeMatches packed offset := by
  intro i _ _
  have before := i.isLt
  rw [mixedExpectedWord,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_pos (by omega),decode]
  simp only [mixedParentWord]
  have same : (phase+i.val)%6=(offset+i.val-45133)%6 := by omega
  rw [same]

private theorem half_periodic_window (packed : ArtifactEncoding.Packed 512)
    (offset : Nat) (alignment : (offset-45138)%4=2)
    (inside : 45138≤offset) (ends : offset+512≤59474)
    (decode : ∀ i : Fin 512, packed.get 32 i=mixedHalfWord (2+i.val)) :
    ParentRangeMatches packed offset := by
  intro i _ _
  have before := i.isLt
  rw [mixedExpectedWord,if_neg (by omega),if_pos (by omega),decode]
  simp only [mixedHalfWord]
  have same : (2+i.val)%4=(offset+i.val-45138)%4 := by omega
  rw [same]

private theorem nop_window (packed : ArtifactEncoding.Packed 512)
    (offset : Nat) (inside : 59477≤offset) (ends : offset+512≤61039)
    (decode : ∀ i : Fin 512, packed.get 32 i=0x00000013) :
    ParentRangeMatches packed offset := by
  intro i _ _
  have before := i.isLt
  rw [mixedExpectedWord,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),decode]

private theorem half_periodic (i : Fin 512) :
    Artifact.commitCode_0_89.get 32 i=mixedHalfWord (2+i.val) := by
  fin_cases i <;> rfl

private theorem nop_periodic (i : Fin 512) :
    Artifact.commitCode_0_117.get 32 i=0x00000013 := by
  fin_cases i <;> rfl

private theorem parent_periodic_1 (i : Fin 512) :
    Artifact.commitCode_0_121.get 32 i=mixedParentWord (1+i.val) := by
  fin_cases i <;> rfl

private theorem parent_periodic_3 (i : Fin 512) :
    Artifact.commitCode_0_122.get 32 i=mixedParentWord (3+i.val) := by
  fin_cases i <;> rfl

private theorem parent_periodic_5 (i : Fin 512) :
    Artifact.commitCode_0_120.get 32 i=mixedParentWord (5+i.val) := by
  fin_cases i <;> rfl

private theorem parent_window_0 : ParentRangeMatches Artifact.commitCode_0_0 0 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_1 : ParentRangeMatches Artifact.commitCode_0_1 512 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_2 : ParentRangeMatches Artifact.commitCode_0_2 1024 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_3 : ParentRangeMatches Artifact.commitCode_0_3 1536 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_4 : ParentRangeMatches Artifact.commitCode_0_4 2048 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_5 : ParentRangeMatches Artifact.commitCode_0_5 2560 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_6 : ParentRangeMatches Artifact.commitCode_0_6 3072 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_7 : ParentRangeMatches Artifact.commitCode_0_7 3584 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_8 : ParentRangeMatches Artifact.commitCode_0_8 4096 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_9 : ParentRangeMatches Artifact.commitCode_0_9 4608 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_10 : ParentRangeMatches Artifact.commitCode_0_10 5120 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_11 : ParentRangeMatches Artifact.commitCode_0_11 5632 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_12 : ParentRangeMatches Artifact.commitCode_0_12 6144 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_13 : ParentRangeMatches Artifact.commitCode_0_13 6656 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_14 : ParentRangeMatches Artifact.commitCode_0_14 7168 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_15 : ParentRangeMatches Artifact.commitCode_0_15 7680 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_16 : ParentRangeMatches Artifact.commitCode_0_16 8192 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_17 : ParentRangeMatches Artifact.commitCode_0_17 8704 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_18 : ParentRangeMatches Artifact.commitCode_0_18 9216 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_19 : ParentRangeMatches Artifact.commitCode_0_19 9728 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_20 : ParentRangeMatches Artifact.commitCode_0_20 10240 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_21 : ParentRangeMatches Artifact.commitCode_0_21 10752 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_22 : ParentRangeMatches Artifact.commitCode_0_22 11264 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_23 : ParentRangeMatches Artifact.commitCode_0_23 11776 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_24 : ParentRangeMatches Artifact.commitCode_0_24 12288 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_25 : ParentRangeMatches Artifact.commitCode_0_25 12800 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_26 : ParentRangeMatches Artifact.commitCode_0_26 13312 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_27 : ParentRangeMatches Artifact.commitCode_0_27 13824 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_28 : ParentRangeMatches Artifact.commitCode_0_28 14336 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_29 : ParentRangeMatches Artifact.commitCode_0_29 14848 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_30 : ParentRangeMatches Artifact.commitCode_0_30 15360 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_31 : ParentRangeMatches Artifact.commitCode_0_31 15872 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_32 : ParentRangeMatches Artifact.commitCode_0_32 16384 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_33 : ParentRangeMatches Artifact.commitCode_0_33 16896 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_34 : ParentRangeMatches Artifact.commitCode_0_34 17408 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_35 : ParentRangeMatches Artifact.commitCode_0_35 17920 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_36 : ParentRangeMatches Artifact.commitCode_0_36 18432 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_37 : ParentRangeMatches Artifact.commitCode_0_37 18944 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_38 : ParentRangeMatches Artifact.commitCode_0_38 19456 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_39 : ParentRangeMatches Artifact.commitCode_0_39 19968 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_40 : ParentRangeMatches Artifact.commitCode_0_40 20480 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_41 : ParentRangeMatches Artifact.commitCode_0_41 20992 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_42 : ParentRangeMatches Artifact.commitCode_0_42 21504 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_43 : ParentRangeMatches Artifact.commitCode_0_43 22016 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_44 : ParentRangeMatches Artifact.commitCode_0_44 22528 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_45 : ParentRangeMatches Artifact.commitCode_0_45 23040 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_46 : ParentRangeMatches Artifact.commitCode_0_46 23552 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_47 : ParentRangeMatches Artifact.commitCode_0_47 24064 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_48 : ParentRangeMatches Artifact.commitCode_0_48 24576 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_49 : ParentRangeMatches Artifact.commitCode_0_49 25088 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_50 : ParentRangeMatches Artifact.commitCode_0_50 25600 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_51 : ParentRangeMatches Artifact.commitCode_0_51 26112 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_52 : ParentRangeMatches Artifact.commitCode_0_52 26624 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_53 : ParentRangeMatches Artifact.commitCode_0_53 27136 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_54 : ParentRangeMatches Artifact.commitCode_0_54 27648 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_55 : ParentRangeMatches Artifact.commitCode_0_55 28160 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_56 : ParentRangeMatches Artifact.commitCode_0_56 28672 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_57 : ParentRangeMatches Artifact.commitCode_0_57 29184 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_58 : ParentRangeMatches Artifact.commitCode_0_58 29696 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_59 : ParentRangeMatches Artifact.commitCode_0_59 30208 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_60 : ParentRangeMatches Artifact.commitCode_0_60 30720 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_61 : ParentRangeMatches Artifact.commitCode_0_61 31232 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_62 : ParentRangeMatches Artifact.commitCode_0_62 31744 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_63 : ParentRangeMatches Artifact.commitCode_0_63 32256 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_64 : ParentRangeMatches Artifact.commitCode_0_64 32768 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_65 : ParentRangeMatches Artifact.commitCode_0_65 33280 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_66 : ParentRangeMatches Artifact.commitCode_0_66 33792 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_67 : ParentRangeMatches Artifact.commitCode_0_67 34304 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_68 : ParentRangeMatches Artifact.commitCode_0_68 34816 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_69 : ParentRangeMatches Artifact.commitCode_0_69 35328 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_70 : ParentRangeMatches Artifact.commitCode_0_70 35840 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_71 : ParentRangeMatches Artifact.commitCode_0_71 36352 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_72 : ParentRangeMatches Artifact.commitCode_0_72 36864 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_73 : ParentRangeMatches Artifact.commitCode_0_73 37376 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_74 : ParentRangeMatches Artifact.commitCode_0_74 37888 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_75 : ParentRangeMatches Artifact.commitCode_0_75 38400 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_76 : ParentRangeMatches Artifact.commitCode_0_76 38912 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_77 : ParentRangeMatches Artifact.commitCode_0_77 39424 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_78 : ParentRangeMatches Artifact.commitCode_0_78 39936 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_79 : ParentRangeMatches Artifact.commitCode_0_79 40448 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_80 : ParentRangeMatches Artifact.commitCode_0_80 40960 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_81 : ParentRangeMatches Artifact.commitCode_0_81 41472 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_82 : ParentRangeMatches Artifact.commitCode_0_82 41984 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_83 : ParentRangeMatches Artifact.commitCode_0_83 42496 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_84 : ParentRangeMatches Artifact.commitCode_0_84 43008 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_85 : ParentRangeMatches Artifact.commitCode_0_85 43520 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_86 : ParentRangeMatches Artifact.commitCode_0_86 44032 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_87 : ParentRangeMatches Artifact.commitCode_0_87 44544 := by
  intro i lower upper
  have inside := i.isLt
  omega

private theorem parent_window_88 : ParentRangeMatches Artifact.commitCode_0_88 45056 := by
  unfold ParentRangeMatches mixedExpectedWord mixedParentWord mixedHalfWord mixedPreludeWords mixedLatchWords mixedRootWords
  decide +kernel

private theorem parent_window_89 : ParentRangeMatches Artifact.commitCode_0_89 45568 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_90 : ParentRangeMatches Artifact.commitCode_0_90 46080 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_91 : ParentRangeMatches Artifact.commitCode_0_91 46592 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_92 : ParentRangeMatches Artifact.commitCode_0_92 47104 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_93 : ParentRangeMatches Artifact.commitCode_0_93 47616 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_94 : ParentRangeMatches Artifact.commitCode_0_94 48128 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_95 : ParentRangeMatches Artifact.commitCode_0_95 48640 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_96 : ParentRangeMatches Artifact.commitCode_0_96 49152 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_97 : ParentRangeMatches Artifact.commitCode_0_97 49664 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_98 : ParentRangeMatches Artifact.commitCode_0_98 50176 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_99 : ParentRangeMatches Artifact.commitCode_0_99 50688 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_100 : ParentRangeMatches Artifact.commitCode_0_100 51200 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_101 : ParentRangeMatches Artifact.commitCode_0_101 51712 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_102 : ParentRangeMatches Artifact.commitCode_0_102 52224 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_103 : ParentRangeMatches Artifact.commitCode_0_103 52736 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_104 : ParentRangeMatches Artifact.commitCode_0_104 53248 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_105 : ParentRangeMatches Artifact.commitCode_0_105 53760 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_106 : ParentRangeMatches Artifact.commitCode_0_106 54272 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_107 : ParentRangeMatches Artifact.commitCode_0_107 54784 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_108 : ParentRangeMatches Artifact.commitCode_0_108 55296 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_109 : ParentRangeMatches Artifact.commitCode_0_109 55808 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_110 : ParentRangeMatches Artifact.commitCode_0_110 56320 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_111 : ParentRangeMatches Artifact.commitCode_0_111 56832 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_112 : ParentRangeMatches Artifact.commitCode_0_112 57344 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_113 : ParentRangeMatches Artifact.commitCode_0_113 57856 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_114 : ParentRangeMatches Artifact.commitCode_0_114 58368 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_115 : ParentRangeMatches Artifact.commitCode_0_115 58880 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_116 : ParentRangeMatches Artifact.commitCode_0_116 59392 := by
  unfold ParentRangeMatches mixedExpectedWord mixedParentWord mixedHalfWord mixedPreludeWords mixedLatchWords mixedRootWords
  decide +kernel

private theorem parent_window_117 : ParentRangeMatches Artifact.commitCode_0_117 59904 := by
  exact nop_window _ _ (by decide) (by decide) nop_periodic

private theorem parent_window_118 : ParentRangeMatches Artifact.commitCode_0_118 60416 := by
  exact nop_window _ _ (by decide) (by decide) nop_periodic

private theorem parent_window_119 : ParentRangeMatches Artifact.commitCode_0_119 60928 := by
  unfold ParentRangeMatches mixedExpectedWord mixedParentWord mixedHalfWord mixedPreludeWords mixedLatchWords mixedRootWords
  decide +kernel

private theorem parent_window_120 : ParentRangeMatches Artifact.commitCode_0_120 61440 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_121 : ParentRangeMatches Artifact.commitCode_0_121 61952 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_122 : ParentRangeMatches Artifact.commitCode_0_122 62464 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_123 : ParentRangeMatches Artifact.commitCode_0_123 62976 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_124 : ParentRangeMatches Artifact.commitCode_0_124 63488 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_125 : ParentRangeMatches Artifact.commitCode_0_125 64000 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_126 : ParentRangeMatches Artifact.commitCode_0_126 64512 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_127 : ParentRangeMatches Artifact.commitCode_0_127 65024 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_128 : ParentRangeMatches Artifact.commitCode_0_128 65536 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_129 : ParentRangeMatches Artifact.commitCode_0_129 66048 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_130 : ParentRangeMatches Artifact.commitCode_0_130 66560 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_131 : ParentRangeMatches Artifact.commitCode_0_131 67072 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_132 : ParentRangeMatches Artifact.commitCode_0_132 67584 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_133 : ParentRangeMatches Artifact.commitCode_0_133 68096 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_134 : ParentRangeMatches Artifact.commitCode_0_134 68608 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_135 : ParentRangeMatches Artifact.commitCode_0_135 69120 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_136 : ParentRangeMatches Artifact.commitCode_0_136 69632 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_137 : ParentRangeMatches Artifact.commitCode_0_137 70144 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_138 : ParentRangeMatches Artifact.commitCode_0_138 70656 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_139 : ParentRangeMatches Artifact.commitCode_0_139 71168 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_140 : ParentRangeMatches Artifact.commitCode_0_140 71680 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_141 : ParentRangeMatches Artifact.commitCode_0_141 72192 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_142 : ParentRangeMatches Artifact.commitCode_0_142 72704 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_143 : ParentRangeMatches Artifact.commitCode_0_143 73216 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_144 : ParentRangeMatches Artifact.commitCode_0_144 73728 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_145 : ParentRangeMatches Artifact.commitCode_0_145 74240 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_146 : ParentRangeMatches Artifact.commitCode_0_146 74752 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_147 : ParentRangeMatches Artifact.commitCode_0_147 75264 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_148 : ParentRangeMatches Artifact.commitCode_0_148 75776 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_149 : ParentRangeMatches Artifact.commitCode_0_149 76288 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_150 : ParentRangeMatches Artifact.commitCode_0_150 76800 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_151 : ParentRangeMatches Artifact.commitCode_0_151 77312 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_152 : ParentRangeMatches Artifact.commitCode_0_152 77824 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_153 : ParentRangeMatches Artifact.commitCode_0_153 78336 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_154 : ParentRangeMatches Artifact.commitCode_0_154 78848 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_155 : ParentRangeMatches Artifact.commitCode_0_155 79360 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_156 : ParentRangeMatches Artifact.commitCode_0_156 79872 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_157 : ParentRangeMatches Artifact.commitCode_0_157 80384 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_158 : ParentRangeMatches Artifact.commitCode_0_158 80896 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_159 : ParentRangeMatches Artifact.commitCode_0_159 81408 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_160 : ParentRangeMatches Artifact.commitCode_0_160 81920 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_161 : ParentRangeMatches Artifact.commitCode_0_161 82432 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_162 : ParentRangeMatches Artifact.commitCode_0_162 82944 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_163 : ParentRangeMatches Artifact.commitCode_0_163 83456 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_164 : ParentRangeMatches Artifact.commitCode_0_164 83968 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_165 : ParentRangeMatches Artifact.commitCode_0_165 84480 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_166 : ParentRangeMatches Artifact.commitCode_0_166 84992 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_167 : ParentRangeMatches Artifact.commitCode_0_167 85504 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_168 : ParentRangeMatches Artifact.commitCode_0_168 86016 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_169 : ParentRangeMatches Artifact.commitCode_0_169 86528 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_170 : ParentRangeMatches Artifact.commitCode_0_170 87040 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_171 : ParentRangeMatches Artifact.commitCode_0_171 87552 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_172 : ParentRangeMatches Artifact.commitCode_0_172 88064 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_173 : ParentRangeMatches Artifact.commitCode_0_173 88576 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_174 : ParentRangeMatches Artifact.commitCode_0_174 89088 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_175 : ParentRangeMatches Artifact.commitCode_0_175 89600 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_176 : ParentRangeMatches Artifact.commitCode_0_176 90112 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_177 : ParentRangeMatches Artifact.commitCode_0_177 90624 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_178 : ParentRangeMatches Artifact.commitCode_0_178 91136 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_179 : ParentRangeMatches Artifact.commitCode_0_179 91648 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_180 : ParentRangeMatches Artifact.commitCode_0_180 92160 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_181 : ParentRangeMatches Artifact.commitCode_0_181 92672 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_182 : ParentRangeMatches Artifact.commitCode_0_182 93184 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_183 : ParentRangeMatches Artifact.commitCode_0_183 93696 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_184 : ParentRangeMatches Artifact.commitCode_0_184 94208 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_185 : ParentRangeMatches Artifact.commitCode_0_185 94720 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_186 : ParentRangeMatches Artifact.commitCode_0_186 95232 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_187 : ParentRangeMatches Artifact.commitCode_0_187 95744 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_188 : ParentRangeMatches Artifact.commitCode_0_188 96256 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_189 : ParentRangeMatches Artifact.commitCode_0_189 96768 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_190 : ParentRangeMatches Artifact.commitCode_0_190 97280 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_191 : ParentRangeMatches Artifact.commitCode_0_191 97792 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_192 : ParentRangeMatches Artifact.commitCode_0_192 98304 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_193 : ParentRangeMatches Artifact.commitCode_0_193 98816 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_194 : ParentRangeMatches Artifact.commitCode_0_194 99328 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_195 : ParentRangeMatches Artifact.commitCode_0_195 99840 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_196 : ParentRangeMatches Artifact.commitCode_0_196 100352 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_197 : ParentRangeMatches Artifact.commitCode_0_197 100864 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_198 : ParentRangeMatches Artifact.commitCode_0_198 101376 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_199 : ParentRangeMatches Artifact.commitCode_0_199 101888 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_200 : ParentRangeMatches Artifact.commitCode_0_200 102400 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_201 : ParentRangeMatches Artifact.commitCode_0_201 102912 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_202 : ParentRangeMatches Artifact.commitCode_0_202 103424 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_203 : ParentRangeMatches Artifact.commitCode_0_203 103936 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_204 : ParentRangeMatches Artifact.commitCode_0_204 104448 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_205 : ParentRangeMatches Artifact.commitCode_0_205 104960 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_206 : ParentRangeMatches Artifact.commitCode_0_206 105472 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_207 : ParentRangeMatches Artifact.commitCode_0_207 105984 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_208 : ParentRangeMatches Artifact.commitCode_0_208 106496 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_209 : ParentRangeMatches Artifact.commitCode_0_209 107008 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_210 : ParentRangeMatches Artifact.commitCode_0_210 107520 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_211 : ParentRangeMatches Artifact.commitCode_0_211 108032 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_212 : ParentRangeMatches Artifact.commitCode_0_212 108544 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_213 : ParentRangeMatches Artifact.commitCode_0_213 109056 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_214 : ParentRangeMatches Artifact.commitCode_0_214 109568 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_215 : ParentRangeMatches Artifact.commitCode_0_215 110080 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_216 : ParentRangeMatches Artifact.commitCode_0_216 110592 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_217 : ParentRangeMatches Artifact.commitCode_0_217 111104 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_218 : ParentRangeMatches Artifact.commitCode_0_218 111616 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_219 : ParentRangeMatches Artifact.commitCode_0_219 112128 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_220 : ParentRangeMatches Artifact.commitCode_0_220 112640 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_221 : ParentRangeMatches Artifact.commitCode_0_221 113152 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_222 : ParentRangeMatches Artifact.commitCode_0_222 113664 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_223 : ParentRangeMatches Artifact.commitCode_0_223 114176 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_224 : ParentRangeMatches Artifact.commitCode_0_224 114688 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_225 : ParentRangeMatches Artifact.commitCode_0_225 115200 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_226 : ParentRangeMatches Artifact.commitCode_0_226 115712 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_227 : ParentRangeMatches Artifact.commitCode_0_227 116224 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_228 : ParentRangeMatches Artifact.commitCode_0_228 116736 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_229 : ParentRangeMatches Artifact.commitCode_0_229 117248 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_230 : ParentRangeMatches Artifact.commitCode_0_230 117760 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_231 : ParentRangeMatches Artifact.commitCode_0_231 118272 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_232 : ParentRangeMatches Artifact.commitCode_0_232 118784 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_233 : ParentRangeMatches Artifact.commitCode_0_233 119296 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_234 : ParentRangeMatches Artifact.commitCode_0_234 119808 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_235 : ParentRangeMatches Artifact.commitCode_0_235 120320 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_236 : ParentRangeMatches Artifact.commitCode_0_236 120832 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_237 : ParentRangeMatches Artifact.commitCode_0_237 121344 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_238 : ParentRangeMatches Artifact.commitCode_0_238 121856 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_239 : ParentRangeMatches Artifact.commitCode_0_239 122368 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_240 : ParentRangeMatches Artifact.commitCode_0_240 122880 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_241 : ParentRangeMatches Artifact.commitCode_0_241 123392 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_242 : ParentRangeMatches Artifact.commitCode_0_242 123904 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_243 : ParentRangeMatches Artifact.commitCode_0_243 124416 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_244 : ParentRangeMatches Artifact.commitCode_0_244 124928 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_245 : ParentRangeMatches Artifact.commitCode_0_245 125440 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_246 : ParentRangeMatches Artifact.commitCode_0_246 125952 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_247 : ParentRangeMatches Artifact.commitCode_0_247 126464 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_248 : ParentRangeMatches Artifact.commitCode_0_248 126976 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_249 : ParentRangeMatches Artifact.commitCode_0_249 127488 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_250 : ParentRangeMatches Artifact.commitCode_0_250 128000 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_251 : ParentRangeMatches Artifact.commitCode_0_251 128512 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_252 : ParentRangeMatches Artifact.commitCode_0_252 129024 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_253 : ParentRangeMatches Artifact.commitCode_0_253 129536 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_254 : ParentRangeMatches Artifact.commitCode_0_254 130048 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_255 : ParentRangeMatches Artifact.commitCode_0_255 130560 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_256 : ParentRangeMatches Artifact.commitCode_0_256 131072 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_257 : ParentRangeMatches Artifact.commitCode_0_257 131584 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_258 : ParentRangeMatches Artifact.commitCode_0_258 132096 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_259 : ParentRangeMatches Artifact.commitCode_0_259 132608 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_260 : ParentRangeMatches Artifact.commitCode_0_260 133120 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_261 : ParentRangeMatches Artifact.commitCode_0_261 133632 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_262 : ParentRangeMatches Artifact.commitCode_0_262 134144 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_263 : ParentRangeMatches Artifact.commitCode_0_263 134656 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_264 : ParentRangeMatches Artifact.commitCode_0_264 135168 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_265 : ParentRangeMatches Artifact.commitCode_0_265 135680 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_266 : ParentRangeMatches Artifact.commitCode_0_266 136192 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_267 : ParentRangeMatches Artifact.commitCode_0_267 136704 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_268 : ParentRangeMatches Artifact.commitCode_0_268 137216 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_269 : ParentRangeMatches Artifact.commitCode_0_269 137728 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_270 : ParentRangeMatches Artifact.commitCode_0_270 138240 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_271 : ParentRangeMatches Artifact.commitCode_0_271 138752 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_272 : ParentRangeMatches Artifact.commitCode_0_272 139264 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_273 : ParentRangeMatches Artifact.commitCode_0_273 139776 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_274 : ParentRangeMatches Artifact.commitCode_0_274 140288 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_275 : ParentRangeMatches Artifact.commitCode_0_275 140800 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_276 : ParentRangeMatches Artifact.commitCode_0_276 141312 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_277 : ParentRangeMatches Artifact.commitCode_0_277 141824 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_278 : ParentRangeMatches Artifact.commitCode_0_278 142336 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_279 : ParentRangeMatches Artifact.commitCode_0_279 142848 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_280 : ParentRangeMatches Artifact.commitCode_0_280 143360 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_281 : ParentRangeMatches Artifact.commitCode_0_281 143872 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_282 : ParentRangeMatches Artifact.commitCode_0_282 144384 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_283 : ParentRangeMatches Artifact.commitCode_0_283 144896 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_284 : ParentRangeMatches Artifact.commitCode_0_284 145408 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_285 : ParentRangeMatches Artifact.commitCode_0_285 145920 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_286 : ParentRangeMatches Artifact.commitCode_0_286 146432 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_287 : ParentRangeMatches Artifact.commitCode_0_287 146944 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_288 : ParentRangeMatches Artifact.commitCode_0_288 147456 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_289 : ParentRangeMatches Artifact.commitCode_0_289 147968 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_290 : ParentRangeMatches Artifact.commitCode_0_290 148480 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_291 : ParentRangeMatches Artifact.commitCode_0_291 148992 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_292 : ParentRangeMatches Artifact.commitCode_0_292 149504 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_293 : ParentRangeMatches Artifact.commitCode_0_293 150016 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_294 : ParentRangeMatches Artifact.commitCode_0_294 150528 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_295 : ParentRangeMatches Artifact.commitCode_0_295 151040 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_296 : ParentRangeMatches Artifact.commitCode_0_296 151552 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_297 : ParentRangeMatches Artifact.commitCode_0_297 152064 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_298 : ParentRangeMatches Artifact.commitCode_0_298 152576 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_299 : ParentRangeMatches Artifact.commitCode_0_299 153088 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_300 : ParentRangeMatches Artifact.commitCode_0_300 153600 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_301 : ParentRangeMatches Artifact.commitCode_0_301 154112 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_302 : ParentRangeMatches Artifact.commitCode_0_302 154624 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_303 : ParentRangeMatches Artifact.commitCode_0_303 155136 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_304 : ParentRangeMatches Artifact.commitCode_0_304 155648 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_305 : ParentRangeMatches Artifact.commitCode_0_305 156160 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_306 : ParentRangeMatches Artifact.commitCode_0_306 156672 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_307 : ParentRangeMatches Artifact.commitCode_0_307 157184 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_308 : ParentRangeMatches Artifact.commitCode_0_308 157696 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_309 : ParentRangeMatches Artifact.commitCode_0_309 158208 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_310 : ParentRangeMatches Artifact.commitCode_0_310 158720 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_311 : ParentRangeMatches Artifact.commitCode_0_311 159232 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_312 : ParentRangeMatches Artifact.commitCode_0_312 159744 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_313 : ParentRangeMatches Artifact.commitCode_0_313 160256 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_314 : ParentRangeMatches Artifact.commitCode_0_314 160768 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_315 : ParentRangeMatches Artifact.commitCode_0_315 161280 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_316 : ParentRangeMatches Artifact.commitCode_0_316 161792 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_317 : ParentRangeMatches Artifact.commitCode_0_317 162304 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_318 : ParentRangeMatches Artifact.commitCode_0_318 162816 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_319 : ParentRangeMatches Artifact.commitCode_0_319 163328 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_320 : ParentRangeMatches Artifact.commitCode_0_320 163840 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_321 : ParentRangeMatches Artifact.commitCode_0_321 164352 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_322 : ParentRangeMatches Artifact.commitCode_0_322 164864 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_323 : ParentRangeMatches Artifact.commitCode_0_323 165376 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_324 : ParentRangeMatches Artifact.commitCode_0_324 165888 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_325 : ParentRangeMatches Artifact.commitCode_0_325 166400 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_326 : ParentRangeMatches Artifact.commitCode_0_326 166912 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_327 : ParentRangeMatches Artifact.commitCode_0_327 167424 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_328 : ParentRangeMatches Artifact.commitCode_0_328 167936 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_329 : ParentRangeMatches Artifact.commitCode_0_329 168448 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_330 : ParentRangeMatches Artifact.commitCode_0_330 168960 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_331 : ParentRangeMatches Artifact.commitCode_0_331 169472 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_332 : ParentRangeMatches Artifact.commitCode_0_332 169984 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_333 : ParentRangeMatches Artifact.commitCode_0_333 170496 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_334 : ParentRangeMatches Artifact.commitCode_0_334 171008 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_335 : ParentRangeMatches Artifact.commitCode_0_335 171520 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_336 : ParentRangeMatches Artifact.commitCode_0_336 172032 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_337 : ParentRangeMatches Artifact.commitCode_0_337 172544 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_338 : ParentRangeMatches Artifact.commitCode_0_338 173056 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_339 : ParentRangeMatches Artifact.commitCode_0_339 173568 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_340 : ParentRangeMatches Artifact.commitCode_0_340 174080 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_341 : ParentRangeMatches Artifact.commitCode_0_341 174592 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_342 : ParentRangeMatches Artifact.commitCode_0_342 175104 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_343 : ParentRangeMatches Artifact.commitCode_0_343 175616 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_344 : ParentRangeMatches Artifact.commitCode_0_344 176128 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_345 : ParentRangeMatches Artifact.commitCode_0_345 176640 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_346 : ParentRangeMatches Artifact.commitCode_0_346 177152 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_347 : ParentRangeMatches Artifact.commitCode_0_347 177664 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_348 : ParentRangeMatches Artifact.commitCode_0_348 178176 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_349 : ParentRangeMatches Artifact.commitCode_0_349 178688 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_350 : ParentRangeMatches Artifact.commitCode_0_350 179200 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_351 : ParentRangeMatches Artifact.commitCode_0_351 179712 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_352 : ParentRangeMatches Artifact.commitCode_0_352 180224 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_353 : ParentRangeMatches Artifact.commitCode_0_353 180736 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_354 : ParentRangeMatches Artifact.commitCode_0_354 181248 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_355 : ParentRangeMatches Artifact.commitCode_0_355 181760 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_356 : ParentRangeMatches Artifact.commitCode_0_356 182272 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_357 : ParentRangeMatches Artifact.commitCode_0_357 182784 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_358 : ParentRangeMatches Artifact.commitCode_0_358 183296 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_359 : ParentRangeMatches Artifact.commitCode_0_359 183808 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_360 : ParentRangeMatches Artifact.commitCode_0_360 184320 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_361 : ParentRangeMatches Artifact.commitCode_0_361 184832 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_362 : ParentRangeMatches Artifact.commitCode_0_362 185344 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_363 : ParentRangeMatches Artifact.commitCode_0_363 185856 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_364 : ParentRangeMatches Artifact.commitCode_0_364 186368 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_365 : ParentRangeMatches Artifact.commitCode_0_365 186880 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_366 : ParentRangeMatches Artifact.commitCode_0_366 187392 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_367 : ParentRangeMatches Artifact.commitCode_0_367 187904 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_368 : ParentRangeMatches Artifact.commitCode_0_368 188416 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_369 : ParentRangeMatches Artifact.commitCode_0_369 188928 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_370 : ParentRangeMatches Artifact.commitCode_0_370 189440 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_371 : ParentRangeMatches Artifact.commitCode_0_371 189952 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_372 : ParentRangeMatches Artifact.commitCode_0_372 190464 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_373 : ParentRangeMatches Artifact.commitCode_0_373 190976 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_374 : ParentRangeMatches Artifact.commitCode_0_374 191488 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_375 : ParentRangeMatches Artifact.commitCode_0_375 192000 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_376 : ParentRangeMatches Artifact.commitCode_0_376 192512 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_377 : ParentRangeMatches Artifact.commitCode_0_377 193024 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_378 : ParentRangeMatches Artifact.commitCode_0_378 193536 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_379 : ParentRangeMatches Artifact.commitCode_0_379 194048 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_380 : ParentRangeMatches Artifact.commitCode_0_380 194560 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_381 : ParentRangeMatches Artifact.commitCode_0_381 195072 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_382 : ParentRangeMatches Artifact.commitCode_0_382 195584 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_383 : ParentRangeMatches Artifact.commitCode_0_383 196096 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_384 : ParentRangeMatches Artifact.commitCode_0_384 196608 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_385 : ParentRangeMatches Artifact.commitCode_0_385 197120 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_386 : ParentRangeMatches Artifact.commitCode_0_386 197632 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_387 : ParentRangeMatches Artifact.commitCode_0_387 198144 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_388 : ParentRangeMatches Artifact.commitCode_0_388 198656 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_389 : ParentRangeMatches Artifact.commitCode_0_389 199168 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_390 : ParentRangeMatches Artifact.commitCode_0_390 199680 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_391 : ParentRangeMatches Artifact.commitCode_0_391 200192 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_392 : ParentRangeMatches Artifact.commitCode_0_392 200704 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_393 : ParentRangeMatches Artifact.commitCode_0_393 201216 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_394 : ParentRangeMatches Artifact.commitCode_0_394 201728 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_395 : ParentRangeMatches Artifact.commitCode_0_395 202240 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_396 : ParentRangeMatches Artifact.commitCode_0_396 202752 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_397 : ParentRangeMatches Artifact.commitCode_0_397 203264 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_398 : ParentRangeMatches Artifact.commitCode_0_398 203776 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_399 : ParentRangeMatches Artifact.commitCode_0_399 204288 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_400 : ParentRangeMatches Artifact.commitCode_0_400 204800 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_401 : ParentRangeMatches Artifact.commitCode_0_401 205312 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_402 : ParentRangeMatches Artifact.commitCode_0_402 205824 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_403 : ParentRangeMatches Artifact.commitCode_0_403 206336 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_404 : ParentRangeMatches Artifact.commitCode_0_404 206848 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_405 : ParentRangeMatches Artifact.commitCode_0_405 207360 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_406 : ParentRangeMatches Artifact.commitCode_0_406 207872 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_407 : ParentRangeMatches Artifact.commitCode_0_407 208384 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_408 : ParentRangeMatches Artifact.commitCode_0_408 208896 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_409 : ParentRangeMatches Artifact.commitCode_0_409 209408 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_410 : ParentRangeMatches Artifact.commitCode_0_410 209920 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_411 : ParentRangeMatches Artifact.commitCode_0_411 210432 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_412 : ParentRangeMatches Artifact.commitCode_0_412 210944 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_413 : ParentRangeMatches Artifact.commitCode_0_413 211456 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_414 : ParentRangeMatches Artifact.commitCode_0_414 211968 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_415 : ParentRangeMatches Artifact.commitCode_0_415 212480 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_416 : ParentRangeMatches Artifact.commitCode_0_416 212992 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_417 : ParentRangeMatches Artifact.commitCode_0_417 213504 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_418 : ParentRangeMatches Artifact.commitCode_0_418 214016 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_419 : ParentRangeMatches Artifact.commitCode_0_419 214528 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_420 : ParentRangeMatches Artifact.commitCode_0_420 215040 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_421 : ParentRangeMatches Artifact.commitCode_0_421 215552 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_422 : ParentRangeMatches Artifact.commitCode_0_422 216064 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_423 : ParentRangeMatches Artifact.commitCode_0_423 216576 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_424 : ParentRangeMatches Artifact.commitCode_0_424 217088 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_425 : ParentRangeMatches Artifact.commitCode_0_425 217600 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_426 : ParentRangeMatches Artifact.commitCode_0_426 218112 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_427 : ParentRangeMatches Artifact.commitCode_0_427 218624 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_428 : ParentRangeMatches Artifact.commitCode_0_428 219136 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_429 : ParentRangeMatches Artifact.commitCode_0_429 219648 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_430 : ParentRangeMatches Artifact.commitCode_0_430 220160 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_431 : ParentRangeMatches Artifact.commitCode_0_431 220672 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_432 : ParentRangeMatches Artifact.commitCode_0_432 221184 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_433 : ParentRangeMatches Artifact.commitCode_0_433 221696 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_434 : ParentRangeMatches Artifact.commitCode_0_434 222208 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_435 : ParentRangeMatches Artifact.commitCode_0_435 222720 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_436 : ParentRangeMatches Artifact.commitCode_0_436 223232 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_437 : ParentRangeMatches Artifact.commitCode_0_437 223744 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_438 : ParentRangeMatches Artifact.commitCode_0_438 224256 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_439 : ParentRangeMatches Artifact.commitCode_0_439 224768 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_440 : ParentRangeMatches Artifact.commitCode_0_440 225280 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_441 : ParentRangeMatches Artifact.commitCode_0_441 225792 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_442 : ParentRangeMatches Artifact.commitCode_0_442 226304 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_443 : ParentRangeMatches Artifact.commitCode_0_443 226816 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_444 : ParentRangeMatches Artifact.commitCode_0_444 227328 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_445 : ParentRangeMatches Artifact.commitCode_0_445 227840 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_446 : ParentRangeMatches Artifact.commitCode_0_446 228352 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_447 : ParentRangeMatches Artifact.commitCode_0_447 228864 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_448 : ParentRangeMatches Artifact.commitCode_0_448 229376 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_449 : ParentRangeMatches Artifact.commitCode_0_449 229888 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_450 : ParentRangeMatches Artifact.commitCode_0_450 230400 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_451 : ParentRangeMatches Artifact.commitCode_0_451 230912 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_452 : ParentRangeMatches Artifact.commitCode_0_452 231424 := by
  exact parent_periodic_window _ _ 3 (by decide) (by decide) (by decide) parent_periodic_3

private theorem parent_window_453 : ParentRangeMatches Artifact.commitCode_0_453 231936 := by
  exact parent_periodic_window _ _ 5 (by decide) (by decide) (by decide) parent_periodic_5

private theorem parent_window_454 : ParentRangeMatches Artifact.commitCode_0_454 232448 := by
  exact parent_periodic_window _ _ 1 (by decide) (by decide) (by decide) parent_periodic_1

private theorem parent_window_455 : ParentRangeMatches Artifact.commitCode_0_455 232960 := by
  unfold ParentRangeMatches mixedExpectedWord mixedParentWord mixedHalfWord mixedPreludeWords mixedLatchWords mixedRootWords
  decide +kernel

private theorem parent_window_456 : ParentRangeMatches Artifact.commitCode_0_456 233472 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_457 : ParentRangeMatches Artifact.commitCode_0_457 233984 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_458 : ParentRangeMatches Artifact.commitCode_0_458 234496 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_459 : ParentRangeMatches Artifact.commitCode_0_459 235008 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_460 : ParentRangeMatches Artifact.commitCode_0_460 235520 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_461 : ParentRangeMatches Artifact.commitCode_0_461 236032 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_462 : ParentRangeMatches Artifact.commitCode_0_462 236544 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_463 : ParentRangeMatches Artifact.commitCode_0_463 237056 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_464 : ParentRangeMatches Artifact.commitCode_0_464 237568 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_465 : ParentRangeMatches Artifact.commitCode_0_465 238080 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_466 : ParentRangeMatches Artifact.commitCode_0_466 238592 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_467 : ParentRangeMatches Artifact.commitCode_0_467 239104 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_468 : ParentRangeMatches Artifact.commitCode_0_468 239616 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_469 : ParentRangeMatches Artifact.commitCode_0_469 240128 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_470 : ParentRangeMatches Artifact.commitCode_0_470 240640 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_471 : ParentRangeMatches Artifact.commitCode_0_471 241152 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_472 : ParentRangeMatches Artifact.commitCode_0_472 241664 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_473 : ParentRangeMatches Artifact.commitCode_0_473 242176 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_474 : ParentRangeMatches Artifact.commitCode_0_474 242688 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_475 : ParentRangeMatches Artifact.commitCode_0_475 243200 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_476 : ParentRangeMatches Artifact.commitCode_0_476 243712 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_477 : ParentRangeMatches Artifact.commitCode_0_477 244224 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_478 : ParentRangeMatches Artifact.commitCode_0_478 244736 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_479 : ParentRangeMatches Artifact.commitCode_0_479 245248 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_480 : ParentRangeMatches Artifact.commitCode_0_480 245760 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_481 : ParentRangeMatches Artifact.commitCode_0_481 246272 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_482 : ParentRangeMatches Artifact.commitCode_0_482 246784 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_483 : ParentRangeMatches Artifact.commitCode_0_483 247296 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_484 : ParentRangeMatches Artifact.commitCode_0_484 247808 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_485 : ParentRangeMatches Artifact.commitCode_0_485 248320 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_486 : ParentRangeMatches Artifact.commitCode_0_486 248832 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_487 : ParentRangeMatches Artifact.commitCode_0_487 249344 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_488 : ParentRangeMatches Artifact.commitCode_0_488 249856 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_489 : ParentRangeMatches Artifact.commitCode_0_489 250368 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_490 : ParentRangeMatches Artifact.commitCode_0_490 250880 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_491 : ParentRangeMatches Artifact.commitCode_0_491 251392 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_492 : ParentRangeMatches Artifact.commitCode_0_492 251904 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_493 : ParentRangeMatches Artifact.commitCode_0_493 252416 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_494 : ParentRangeMatches Artifact.commitCode_0_494 252928 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_495 : ParentRangeMatches Artifact.commitCode_0_495 253440 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_496 : ParentRangeMatches Artifact.commitCode_0_496 253952 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_497 : ParentRangeMatches Artifact.commitCode_0_497 254464 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_498 : ParentRangeMatches Artifact.commitCode_0_498 254976 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_499 : ParentRangeMatches Artifact.commitCode_0_499 255488 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_500 : ParentRangeMatches Artifact.commitCode_0_500 256000 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_501 : ParentRangeMatches Artifact.commitCode_0_501 256512 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_502 : ParentRangeMatches Artifact.commitCode_0_502 257024 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_503 : ParentRangeMatches Artifact.commitCode_0_503 257536 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_504 : ParentRangeMatches Artifact.commitCode_0_504 258048 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_505 : ParentRangeMatches Artifact.commitCode_0_505 258560 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_506 : ParentRangeMatches Artifact.commitCode_0_506 259072 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_507 : ParentRangeMatches Artifact.commitCode_0_507 259584 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_508 : ParentRangeMatches Artifact.commitCode_0_508 260096 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_509 : ParentRangeMatches Artifact.commitCode_0_509 260608 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_510 : ParentRangeMatches Artifact.commitCode_0_510 261120 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem parent_window_511 : ParentRangeMatches Artifact.commitCode_0_511 261632 := by
  intro i lo hi
  have := i.isLt
  omega

private def HWRangeMatches {count : Nat} (packed : ArtifactEncoding.Packed count)
    (offset : Nat) : Prop :=
  ∀ i : Fin count, 233325≤offset+i.val → offset+i.val<262005 →
    packed.get 32 i=hwExpectedWord (offset+i.val)

private theorem hw_range_join {leftCount rightCount : Nat}
    (left : ArtifactEncoding.Packed leftCount) (right : ArtifactEncoding.Packed rightCount)
    (offset : Nat) (first : HWRangeMatches left offset)
    (last : HWRangeMatches right (offset+leftCount)) :
    HWRangeMatches (.join left right) offset := by
  intro index lower upper
  by_cases inside : index.val<leftCount
  · rw [ArtifactEncoding.get_join_left 32 left right index inside]
    exact first ⟨index.val,inside⟩ lower upper
  · rw [ArtifactEncoding.get_join_right 32 left right index inside]
    have position : offset+leftCount+(index.val-leftCount)=offset+index.val := by omega
    have equal := last ⟨index.val-leftCount,by omega⟩ (by simpa only [position] using lower)
      (by simpa only [position] using upper)
    simpa only [position] using equal

private theorem hw_window_0 : HWRangeMatches Artifact.commitCode_0_0 0 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_1 : HWRangeMatches Artifact.commitCode_0_1 512 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_2 : HWRangeMatches Artifact.commitCode_0_2 1024 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_3 : HWRangeMatches Artifact.commitCode_0_3 1536 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_4 : HWRangeMatches Artifact.commitCode_0_4 2048 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_5 : HWRangeMatches Artifact.commitCode_0_5 2560 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_6 : HWRangeMatches Artifact.commitCode_0_6 3072 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_7 : HWRangeMatches Artifact.commitCode_0_7 3584 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_8 : HWRangeMatches Artifact.commitCode_0_8 4096 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_9 : HWRangeMatches Artifact.commitCode_0_9 4608 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_10 : HWRangeMatches Artifact.commitCode_0_10 5120 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_11 : HWRangeMatches Artifact.commitCode_0_11 5632 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_12 : HWRangeMatches Artifact.commitCode_0_12 6144 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_13 : HWRangeMatches Artifact.commitCode_0_13 6656 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_14 : HWRangeMatches Artifact.commitCode_0_14 7168 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_15 : HWRangeMatches Artifact.commitCode_0_15 7680 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_16 : HWRangeMatches Artifact.commitCode_0_16 8192 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_17 : HWRangeMatches Artifact.commitCode_0_17 8704 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_18 : HWRangeMatches Artifact.commitCode_0_18 9216 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_19 : HWRangeMatches Artifact.commitCode_0_19 9728 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_20 : HWRangeMatches Artifact.commitCode_0_20 10240 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_21 : HWRangeMatches Artifact.commitCode_0_21 10752 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_22 : HWRangeMatches Artifact.commitCode_0_22 11264 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_23 : HWRangeMatches Artifact.commitCode_0_23 11776 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_24 : HWRangeMatches Artifact.commitCode_0_24 12288 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_25 : HWRangeMatches Artifact.commitCode_0_25 12800 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_26 : HWRangeMatches Artifact.commitCode_0_26 13312 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_27 : HWRangeMatches Artifact.commitCode_0_27 13824 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_28 : HWRangeMatches Artifact.commitCode_0_28 14336 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_29 : HWRangeMatches Artifact.commitCode_0_29 14848 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_30 : HWRangeMatches Artifact.commitCode_0_30 15360 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_31 : HWRangeMatches Artifact.commitCode_0_31 15872 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_32 : HWRangeMatches Artifact.commitCode_0_32 16384 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_33 : HWRangeMatches Artifact.commitCode_0_33 16896 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_34 : HWRangeMatches Artifact.commitCode_0_34 17408 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_35 : HWRangeMatches Artifact.commitCode_0_35 17920 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_36 : HWRangeMatches Artifact.commitCode_0_36 18432 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_37 : HWRangeMatches Artifact.commitCode_0_37 18944 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_38 : HWRangeMatches Artifact.commitCode_0_38 19456 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_39 : HWRangeMatches Artifact.commitCode_0_39 19968 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_40 : HWRangeMatches Artifact.commitCode_0_40 20480 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_41 : HWRangeMatches Artifact.commitCode_0_41 20992 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_42 : HWRangeMatches Artifact.commitCode_0_42 21504 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_43 : HWRangeMatches Artifact.commitCode_0_43 22016 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_44 : HWRangeMatches Artifact.commitCode_0_44 22528 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_45 : HWRangeMatches Artifact.commitCode_0_45 23040 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_46 : HWRangeMatches Artifact.commitCode_0_46 23552 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_47 : HWRangeMatches Artifact.commitCode_0_47 24064 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_48 : HWRangeMatches Artifact.commitCode_0_48 24576 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_49 : HWRangeMatches Artifact.commitCode_0_49 25088 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_50 : HWRangeMatches Artifact.commitCode_0_50 25600 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_51 : HWRangeMatches Artifact.commitCode_0_51 26112 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_52 : HWRangeMatches Artifact.commitCode_0_52 26624 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_53 : HWRangeMatches Artifact.commitCode_0_53 27136 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_54 : HWRangeMatches Artifact.commitCode_0_54 27648 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_55 : HWRangeMatches Artifact.commitCode_0_55 28160 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_56 : HWRangeMatches Artifact.commitCode_0_56 28672 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_57 : HWRangeMatches Artifact.commitCode_0_57 29184 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_58 : HWRangeMatches Artifact.commitCode_0_58 29696 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_59 : HWRangeMatches Artifact.commitCode_0_59 30208 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_60 : HWRangeMatches Artifact.commitCode_0_60 30720 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_61 : HWRangeMatches Artifact.commitCode_0_61 31232 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_62 : HWRangeMatches Artifact.commitCode_0_62 31744 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_63 : HWRangeMatches Artifact.commitCode_0_63 32256 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_64 : HWRangeMatches Artifact.commitCode_0_64 32768 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_65 : HWRangeMatches Artifact.commitCode_0_65 33280 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_66 : HWRangeMatches Artifact.commitCode_0_66 33792 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_67 : HWRangeMatches Artifact.commitCode_0_67 34304 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_68 : HWRangeMatches Artifact.commitCode_0_68 34816 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_69 : HWRangeMatches Artifact.commitCode_0_69 35328 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_70 : HWRangeMatches Artifact.commitCode_0_70 35840 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_71 : HWRangeMatches Artifact.commitCode_0_71 36352 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_72 : HWRangeMatches Artifact.commitCode_0_72 36864 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_73 : HWRangeMatches Artifact.commitCode_0_73 37376 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_74 : HWRangeMatches Artifact.commitCode_0_74 37888 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_75 : HWRangeMatches Artifact.commitCode_0_75 38400 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_76 : HWRangeMatches Artifact.commitCode_0_76 38912 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_77 : HWRangeMatches Artifact.commitCode_0_77 39424 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_78 : HWRangeMatches Artifact.commitCode_0_78 39936 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_79 : HWRangeMatches Artifact.commitCode_0_79 40448 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_80 : HWRangeMatches Artifact.commitCode_0_80 40960 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_81 : HWRangeMatches Artifact.commitCode_0_81 41472 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_82 : HWRangeMatches Artifact.commitCode_0_82 41984 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_83 : HWRangeMatches Artifact.commitCode_0_83 42496 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_84 : HWRangeMatches Artifact.commitCode_0_84 43008 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_85 : HWRangeMatches Artifact.commitCode_0_85 43520 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_86 : HWRangeMatches Artifact.commitCode_0_86 44032 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_87 : HWRangeMatches Artifact.commitCode_0_87 44544 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_88 : HWRangeMatches Artifact.commitCode_0_88 45056 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_89 : HWRangeMatches Artifact.commitCode_0_89 45568 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_90 : HWRangeMatches Artifact.commitCode_0_90 46080 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_91 : HWRangeMatches Artifact.commitCode_0_91 46592 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_92 : HWRangeMatches Artifact.commitCode_0_92 47104 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_93 : HWRangeMatches Artifact.commitCode_0_93 47616 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_94 : HWRangeMatches Artifact.commitCode_0_94 48128 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_95 : HWRangeMatches Artifact.commitCode_0_95 48640 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_96 : HWRangeMatches Artifact.commitCode_0_96 49152 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_97 : HWRangeMatches Artifact.commitCode_0_97 49664 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_98 : HWRangeMatches Artifact.commitCode_0_98 50176 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_99 : HWRangeMatches Artifact.commitCode_0_99 50688 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_100 : HWRangeMatches Artifact.commitCode_0_100 51200 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_101 : HWRangeMatches Artifact.commitCode_0_101 51712 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_102 : HWRangeMatches Artifact.commitCode_0_102 52224 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_103 : HWRangeMatches Artifact.commitCode_0_103 52736 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_104 : HWRangeMatches Artifact.commitCode_0_104 53248 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_105 : HWRangeMatches Artifact.commitCode_0_105 53760 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_106 : HWRangeMatches Artifact.commitCode_0_106 54272 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_107 : HWRangeMatches Artifact.commitCode_0_107 54784 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_108 : HWRangeMatches Artifact.commitCode_0_108 55296 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_109 : HWRangeMatches Artifact.commitCode_0_109 55808 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_110 : HWRangeMatches Artifact.commitCode_0_110 56320 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_111 : HWRangeMatches Artifact.commitCode_0_111 56832 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_112 : HWRangeMatches Artifact.commitCode_0_112 57344 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_113 : HWRangeMatches Artifact.commitCode_0_113 57856 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_114 : HWRangeMatches Artifact.commitCode_0_114 58368 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_115 : HWRangeMatches Artifact.commitCode_0_115 58880 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_116 : HWRangeMatches Artifact.commitCode_0_116 59392 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_117 : HWRangeMatches Artifact.commitCode_0_117 59904 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_118 : HWRangeMatches Artifact.commitCode_0_118 60416 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_119 : HWRangeMatches Artifact.commitCode_0_119 60928 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_120 : HWRangeMatches Artifact.commitCode_0_120 61440 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_121 : HWRangeMatches Artifact.commitCode_0_121 61952 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_122 : HWRangeMatches Artifact.commitCode_0_122 62464 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_123 : HWRangeMatches Artifact.commitCode_0_123 62976 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_124 : HWRangeMatches Artifact.commitCode_0_124 63488 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_125 : HWRangeMatches Artifact.commitCode_0_125 64000 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_126 : HWRangeMatches Artifact.commitCode_0_126 64512 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_127 : HWRangeMatches Artifact.commitCode_0_127 65024 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_128 : HWRangeMatches Artifact.commitCode_0_128 65536 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_129 : HWRangeMatches Artifact.commitCode_0_129 66048 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_130 : HWRangeMatches Artifact.commitCode_0_130 66560 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_131 : HWRangeMatches Artifact.commitCode_0_131 67072 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_132 : HWRangeMatches Artifact.commitCode_0_132 67584 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_133 : HWRangeMatches Artifact.commitCode_0_133 68096 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_134 : HWRangeMatches Artifact.commitCode_0_134 68608 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_135 : HWRangeMatches Artifact.commitCode_0_135 69120 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_136 : HWRangeMatches Artifact.commitCode_0_136 69632 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_137 : HWRangeMatches Artifact.commitCode_0_137 70144 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_138 : HWRangeMatches Artifact.commitCode_0_138 70656 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_139 : HWRangeMatches Artifact.commitCode_0_139 71168 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_140 : HWRangeMatches Artifact.commitCode_0_140 71680 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_141 : HWRangeMatches Artifact.commitCode_0_141 72192 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_142 : HWRangeMatches Artifact.commitCode_0_142 72704 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_143 : HWRangeMatches Artifact.commitCode_0_143 73216 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_144 : HWRangeMatches Artifact.commitCode_0_144 73728 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_145 : HWRangeMatches Artifact.commitCode_0_145 74240 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_146 : HWRangeMatches Artifact.commitCode_0_146 74752 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_147 : HWRangeMatches Artifact.commitCode_0_147 75264 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_148 : HWRangeMatches Artifact.commitCode_0_148 75776 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_149 : HWRangeMatches Artifact.commitCode_0_149 76288 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_150 : HWRangeMatches Artifact.commitCode_0_150 76800 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_151 : HWRangeMatches Artifact.commitCode_0_151 77312 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_152 : HWRangeMatches Artifact.commitCode_0_152 77824 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_153 : HWRangeMatches Artifact.commitCode_0_153 78336 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_154 : HWRangeMatches Artifact.commitCode_0_154 78848 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_155 : HWRangeMatches Artifact.commitCode_0_155 79360 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_156 : HWRangeMatches Artifact.commitCode_0_156 79872 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_157 : HWRangeMatches Artifact.commitCode_0_157 80384 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_158 : HWRangeMatches Artifact.commitCode_0_158 80896 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_159 : HWRangeMatches Artifact.commitCode_0_159 81408 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_160 : HWRangeMatches Artifact.commitCode_0_160 81920 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_161 : HWRangeMatches Artifact.commitCode_0_161 82432 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_162 : HWRangeMatches Artifact.commitCode_0_162 82944 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_163 : HWRangeMatches Artifact.commitCode_0_163 83456 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_164 : HWRangeMatches Artifact.commitCode_0_164 83968 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_165 : HWRangeMatches Artifact.commitCode_0_165 84480 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_166 : HWRangeMatches Artifact.commitCode_0_166 84992 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_167 : HWRangeMatches Artifact.commitCode_0_167 85504 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_168 : HWRangeMatches Artifact.commitCode_0_168 86016 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_169 : HWRangeMatches Artifact.commitCode_0_169 86528 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_170 : HWRangeMatches Artifact.commitCode_0_170 87040 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_171 : HWRangeMatches Artifact.commitCode_0_171 87552 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_172 : HWRangeMatches Artifact.commitCode_0_172 88064 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_173 : HWRangeMatches Artifact.commitCode_0_173 88576 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_174 : HWRangeMatches Artifact.commitCode_0_174 89088 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_175 : HWRangeMatches Artifact.commitCode_0_175 89600 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_176 : HWRangeMatches Artifact.commitCode_0_176 90112 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_177 : HWRangeMatches Artifact.commitCode_0_177 90624 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_178 : HWRangeMatches Artifact.commitCode_0_178 91136 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_179 : HWRangeMatches Artifact.commitCode_0_179 91648 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_180 : HWRangeMatches Artifact.commitCode_0_180 92160 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_181 : HWRangeMatches Artifact.commitCode_0_181 92672 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_182 : HWRangeMatches Artifact.commitCode_0_182 93184 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_183 : HWRangeMatches Artifact.commitCode_0_183 93696 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_184 : HWRangeMatches Artifact.commitCode_0_184 94208 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_185 : HWRangeMatches Artifact.commitCode_0_185 94720 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_186 : HWRangeMatches Artifact.commitCode_0_186 95232 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_187 : HWRangeMatches Artifact.commitCode_0_187 95744 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_188 : HWRangeMatches Artifact.commitCode_0_188 96256 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_189 : HWRangeMatches Artifact.commitCode_0_189 96768 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_190 : HWRangeMatches Artifact.commitCode_0_190 97280 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_191 : HWRangeMatches Artifact.commitCode_0_191 97792 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_192 : HWRangeMatches Artifact.commitCode_0_192 98304 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_193 : HWRangeMatches Artifact.commitCode_0_193 98816 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_194 : HWRangeMatches Artifact.commitCode_0_194 99328 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_195 : HWRangeMatches Artifact.commitCode_0_195 99840 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_196 : HWRangeMatches Artifact.commitCode_0_196 100352 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_197 : HWRangeMatches Artifact.commitCode_0_197 100864 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_198 : HWRangeMatches Artifact.commitCode_0_198 101376 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_199 : HWRangeMatches Artifact.commitCode_0_199 101888 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_200 : HWRangeMatches Artifact.commitCode_0_200 102400 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_201 : HWRangeMatches Artifact.commitCode_0_201 102912 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_202 : HWRangeMatches Artifact.commitCode_0_202 103424 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_203 : HWRangeMatches Artifact.commitCode_0_203 103936 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_204 : HWRangeMatches Artifact.commitCode_0_204 104448 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_205 : HWRangeMatches Artifact.commitCode_0_205 104960 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_206 : HWRangeMatches Artifact.commitCode_0_206 105472 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_207 : HWRangeMatches Artifact.commitCode_0_207 105984 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_208 : HWRangeMatches Artifact.commitCode_0_208 106496 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_209 : HWRangeMatches Artifact.commitCode_0_209 107008 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_210 : HWRangeMatches Artifact.commitCode_0_210 107520 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_211 : HWRangeMatches Artifact.commitCode_0_211 108032 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_212 : HWRangeMatches Artifact.commitCode_0_212 108544 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_213 : HWRangeMatches Artifact.commitCode_0_213 109056 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_214 : HWRangeMatches Artifact.commitCode_0_214 109568 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_215 : HWRangeMatches Artifact.commitCode_0_215 110080 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_216 : HWRangeMatches Artifact.commitCode_0_216 110592 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_217 : HWRangeMatches Artifact.commitCode_0_217 111104 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_218 : HWRangeMatches Artifact.commitCode_0_218 111616 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_219 : HWRangeMatches Artifact.commitCode_0_219 112128 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_220 : HWRangeMatches Artifact.commitCode_0_220 112640 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_221 : HWRangeMatches Artifact.commitCode_0_221 113152 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_222 : HWRangeMatches Artifact.commitCode_0_222 113664 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_223 : HWRangeMatches Artifact.commitCode_0_223 114176 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_224 : HWRangeMatches Artifact.commitCode_0_224 114688 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_225 : HWRangeMatches Artifact.commitCode_0_225 115200 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_226 : HWRangeMatches Artifact.commitCode_0_226 115712 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_227 : HWRangeMatches Artifact.commitCode_0_227 116224 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_228 : HWRangeMatches Artifact.commitCode_0_228 116736 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_229 : HWRangeMatches Artifact.commitCode_0_229 117248 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_230 : HWRangeMatches Artifact.commitCode_0_230 117760 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_231 : HWRangeMatches Artifact.commitCode_0_231 118272 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_232 : HWRangeMatches Artifact.commitCode_0_232 118784 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_233 : HWRangeMatches Artifact.commitCode_0_233 119296 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_234 : HWRangeMatches Artifact.commitCode_0_234 119808 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_235 : HWRangeMatches Artifact.commitCode_0_235 120320 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_236 : HWRangeMatches Artifact.commitCode_0_236 120832 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_237 : HWRangeMatches Artifact.commitCode_0_237 121344 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_238 : HWRangeMatches Artifact.commitCode_0_238 121856 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_239 : HWRangeMatches Artifact.commitCode_0_239 122368 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_240 : HWRangeMatches Artifact.commitCode_0_240 122880 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_241 : HWRangeMatches Artifact.commitCode_0_241 123392 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_242 : HWRangeMatches Artifact.commitCode_0_242 123904 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_243 : HWRangeMatches Artifact.commitCode_0_243 124416 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_244 : HWRangeMatches Artifact.commitCode_0_244 124928 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_245 : HWRangeMatches Artifact.commitCode_0_245 125440 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_246 : HWRangeMatches Artifact.commitCode_0_246 125952 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_247 : HWRangeMatches Artifact.commitCode_0_247 126464 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_248 : HWRangeMatches Artifact.commitCode_0_248 126976 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_249 : HWRangeMatches Artifact.commitCode_0_249 127488 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_250 : HWRangeMatches Artifact.commitCode_0_250 128000 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_251 : HWRangeMatches Artifact.commitCode_0_251 128512 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_252 : HWRangeMatches Artifact.commitCode_0_252 129024 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_253 : HWRangeMatches Artifact.commitCode_0_253 129536 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_254 : HWRangeMatches Artifact.commitCode_0_254 130048 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_255 : HWRangeMatches Artifact.commitCode_0_255 130560 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_256 : HWRangeMatches Artifact.commitCode_0_256 131072 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_257 : HWRangeMatches Artifact.commitCode_0_257 131584 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_258 : HWRangeMatches Artifact.commitCode_0_258 132096 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_259 : HWRangeMatches Artifact.commitCode_0_259 132608 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_260 : HWRangeMatches Artifact.commitCode_0_260 133120 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_261 : HWRangeMatches Artifact.commitCode_0_261 133632 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_262 : HWRangeMatches Artifact.commitCode_0_262 134144 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_263 : HWRangeMatches Artifact.commitCode_0_263 134656 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_264 : HWRangeMatches Artifact.commitCode_0_264 135168 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_265 : HWRangeMatches Artifact.commitCode_0_265 135680 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_266 : HWRangeMatches Artifact.commitCode_0_266 136192 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_267 : HWRangeMatches Artifact.commitCode_0_267 136704 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_268 : HWRangeMatches Artifact.commitCode_0_268 137216 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_269 : HWRangeMatches Artifact.commitCode_0_269 137728 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_270 : HWRangeMatches Artifact.commitCode_0_270 138240 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_271 : HWRangeMatches Artifact.commitCode_0_271 138752 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_272 : HWRangeMatches Artifact.commitCode_0_272 139264 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_273 : HWRangeMatches Artifact.commitCode_0_273 139776 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_274 : HWRangeMatches Artifact.commitCode_0_274 140288 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_275 : HWRangeMatches Artifact.commitCode_0_275 140800 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_276 : HWRangeMatches Artifact.commitCode_0_276 141312 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_277 : HWRangeMatches Artifact.commitCode_0_277 141824 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_278 : HWRangeMatches Artifact.commitCode_0_278 142336 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_279 : HWRangeMatches Artifact.commitCode_0_279 142848 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_280 : HWRangeMatches Artifact.commitCode_0_280 143360 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_281 : HWRangeMatches Artifact.commitCode_0_281 143872 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_282 : HWRangeMatches Artifact.commitCode_0_282 144384 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_283 : HWRangeMatches Artifact.commitCode_0_283 144896 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_284 : HWRangeMatches Artifact.commitCode_0_284 145408 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_285 : HWRangeMatches Artifact.commitCode_0_285 145920 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_286 : HWRangeMatches Artifact.commitCode_0_286 146432 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_287 : HWRangeMatches Artifact.commitCode_0_287 146944 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_288 : HWRangeMatches Artifact.commitCode_0_288 147456 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_289 : HWRangeMatches Artifact.commitCode_0_289 147968 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_290 : HWRangeMatches Artifact.commitCode_0_290 148480 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_291 : HWRangeMatches Artifact.commitCode_0_291 148992 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_292 : HWRangeMatches Artifact.commitCode_0_292 149504 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_293 : HWRangeMatches Artifact.commitCode_0_293 150016 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_294 : HWRangeMatches Artifact.commitCode_0_294 150528 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_295 : HWRangeMatches Artifact.commitCode_0_295 151040 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_296 : HWRangeMatches Artifact.commitCode_0_296 151552 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_297 : HWRangeMatches Artifact.commitCode_0_297 152064 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_298 : HWRangeMatches Artifact.commitCode_0_298 152576 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_299 : HWRangeMatches Artifact.commitCode_0_299 153088 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_300 : HWRangeMatches Artifact.commitCode_0_300 153600 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_301 : HWRangeMatches Artifact.commitCode_0_301 154112 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_302 : HWRangeMatches Artifact.commitCode_0_302 154624 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_303 : HWRangeMatches Artifact.commitCode_0_303 155136 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_304 : HWRangeMatches Artifact.commitCode_0_304 155648 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_305 : HWRangeMatches Artifact.commitCode_0_305 156160 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_306 : HWRangeMatches Artifact.commitCode_0_306 156672 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_307 : HWRangeMatches Artifact.commitCode_0_307 157184 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_308 : HWRangeMatches Artifact.commitCode_0_308 157696 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_309 : HWRangeMatches Artifact.commitCode_0_309 158208 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_310 : HWRangeMatches Artifact.commitCode_0_310 158720 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_311 : HWRangeMatches Artifact.commitCode_0_311 159232 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_312 : HWRangeMatches Artifact.commitCode_0_312 159744 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_313 : HWRangeMatches Artifact.commitCode_0_313 160256 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_314 : HWRangeMatches Artifact.commitCode_0_314 160768 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_315 : HWRangeMatches Artifact.commitCode_0_315 161280 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_316 : HWRangeMatches Artifact.commitCode_0_316 161792 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_317 : HWRangeMatches Artifact.commitCode_0_317 162304 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_318 : HWRangeMatches Artifact.commitCode_0_318 162816 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_319 : HWRangeMatches Artifact.commitCode_0_319 163328 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_320 : HWRangeMatches Artifact.commitCode_0_320 163840 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_321 : HWRangeMatches Artifact.commitCode_0_321 164352 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_322 : HWRangeMatches Artifact.commitCode_0_322 164864 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_323 : HWRangeMatches Artifact.commitCode_0_323 165376 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_324 : HWRangeMatches Artifact.commitCode_0_324 165888 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_325 : HWRangeMatches Artifact.commitCode_0_325 166400 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_326 : HWRangeMatches Artifact.commitCode_0_326 166912 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_327 : HWRangeMatches Artifact.commitCode_0_327 167424 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_328 : HWRangeMatches Artifact.commitCode_0_328 167936 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_329 : HWRangeMatches Artifact.commitCode_0_329 168448 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_330 : HWRangeMatches Artifact.commitCode_0_330 168960 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_331 : HWRangeMatches Artifact.commitCode_0_331 169472 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_332 : HWRangeMatches Artifact.commitCode_0_332 169984 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_333 : HWRangeMatches Artifact.commitCode_0_333 170496 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_334 : HWRangeMatches Artifact.commitCode_0_334 171008 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_335 : HWRangeMatches Artifact.commitCode_0_335 171520 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_336 : HWRangeMatches Artifact.commitCode_0_336 172032 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_337 : HWRangeMatches Artifact.commitCode_0_337 172544 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_338 : HWRangeMatches Artifact.commitCode_0_338 173056 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_339 : HWRangeMatches Artifact.commitCode_0_339 173568 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_340 : HWRangeMatches Artifact.commitCode_0_340 174080 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_341 : HWRangeMatches Artifact.commitCode_0_341 174592 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_342 : HWRangeMatches Artifact.commitCode_0_342 175104 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_343 : HWRangeMatches Artifact.commitCode_0_343 175616 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_344 : HWRangeMatches Artifact.commitCode_0_344 176128 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_345 : HWRangeMatches Artifact.commitCode_0_345 176640 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_346 : HWRangeMatches Artifact.commitCode_0_346 177152 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_347 : HWRangeMatches Artifact.commitCode_0_347 177664 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_348 : HWRangeMatches Artifact.commitCode_0_348 178176 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_349 : HWRangeMatches Artifact.commitCode_0_349 178688 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_350 : HWRangeMatches Artifact.commitCode_0_350 179200 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_351 : HWRangeMatches Artifact.commitCode_0_351 179712 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_352 : HWRangeMatches Artifact.commitCode_0_352 180224 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_353 : HWRangeMatches Artifact.commitCode_0_353 180736 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_354 : HWRangeMatches Artifact.commitCode_0_354 181248 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_355 : HWRangeMatches Artifact.commitCode_0_355 181760 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_356 : HWRangeMatches Artifact.commitCode_0_356 182272 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_357 : HWRangeMatches Artifact.commitCode_0_357 182784 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_358 : HWRangeMatches Artifact.commitCode_0_358 183296 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_359 : HWRangeMatches Artifact.commitCode_0_359 183808 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_360 : HWRangeMatches Artifact.commitCode_0_360 184320 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_361 : HWRangeMatches Artifact.commitCode_0_361 184832 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_362 : HWRangeMatches Artifact.commitCode_0_362 185344 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_363 : HWRangeMatches Artifact.commitCode_0_363 185856 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_364 : HWRangeMatches Artifact.commitCode_0_364 186368 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_365 : HWRangeMatches Artifact.commitCode_0_365 186880 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_366 : HWRangeMatches Artifact.commitCode_0_366 187392 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_367 : HWRangeMatches Artifact.commitCode_0_367 187904 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_368 : HWRangeMatches Artifact.commitCode_0_368 188416 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_369 : HWRangeMatches Artifact.commitCode_0_369 188928 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_370 : HWRangeMatches Artifact.commitCode_0_370 189440 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_371 : HWRangeMatches Artifact.commitCode_0_371 189952 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_372 : HWRangeMatches Artifact.commitCode_0_372 190464 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_373 : HWRangeMatches Artifact.commitCode_0_373 190976 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_374 : HWRangeMatches Artifact.commitCode_0_374 191488 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_375 : HWRangeMatches Artifact.commitCode_0_375 192000 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_376 : HWRangeMatches Artifact.commitCode_0_376 192512 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_377 : HWRangeMatches Artifact.commitCode_0_377 193024 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_378 : HWRangeMatches Artifact.commitCode_0_378 193536 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_379 : HWRangeMatches Artifact.commitCode_0_379 194048 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_380 : HWRangeMatches Artifact.commitCode_0_380 194560 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_381 : HWRangeMatches Artifact.commitCode_0_381 195072 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_382 : HWRangeMatches Artifact.commitCode_0_382 195584 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_383 : HWRangeMatches Artifact.commitCode_0_383 196096 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_384 : HWRangeMatches Artifact.commitCode_0_384 196608 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_385 : HWRangeMatches Artifact.commitCode_0_385 197120 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_386 : HWRangeMatches Artifact.commitCode_0_386 197632 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_387 : HWRangeMatches Artifact.commitCode_0_387 198144 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_388 : HWRangeMatches Artifact.commitCode_0_388 198656 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_389 : HWRangeMatches Artifact.commitCode_0_389 199168 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_390 : HWRangeMatches Artifact.commitCode_0_390 199680 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_391 : HWRangeMatches Artifact.commitCode_0_391 200192 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_392 : HWRangeMatches Artifact.commitCode_0_392 200704 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_393 : HWRangeMatches Artifact.commitCode_0_393 201216 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_394 : HWRangeMatches Artifact.commitCode_0_394 201728 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_395 : HWRangeMatches Artifact.commitCode_0_395 202240 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_396 : HWRangeMatches Artifact.commitCode_0_396 202752 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_397 : HWRangeMatches Artifact.commitCode_0_397 203264 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_398 : HWRangeMatches Artifact.commitCode_0_398 203776 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_399 : HWRangeMatches Artifact.commitCode_0_399 204288 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_400 : HWRangeMatches Artifact.commitCode_0_400 204800 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_401 : HWRangeMatches Artifact.commitCode_0_401 205312 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_402 : HWRangeMatches Artifact.commitCode_0_402 205824 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_403 : HWRangeMatches Artifact.commitCode_0_403 206336 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_404 : HWRangeMatches Artifact.commitCode_0_404 206848 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_405 : HWRangeMatches Artifact.commitCode_0_405 207360 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_406 : HWRangeMatches Artifact.commitCode_0_406 207872 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_407 : HWRangeMatches Artifact.commitCode_0_407 208384 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_408 : HWRangeMatches Artifact.commitCode_0_408 208896 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_409 : HWRangeMatches Artifact.commitCode_0_409 209408 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_410 : HWRangeMatches Artifact.commitCode_0_410 209920 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_411 : HWRangeMatches Artifact.commitCode_0_411 210432 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_412 : HWRangeMatches Artifact.commitCode_0_412 210944 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_413 : HWRangeMatches Artifact.commitCode_0_413 211456 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_414 : HWRangeMatches Artifact.commitCode_0_414 211968 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_415 : HWRangeMatches Artifact.commitCode_0_415 212480 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_416 : HWRangeMatches Artifact.commitCode_0_416 212992 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_417 : HWRangeMatches Artifact.commitCode_0_417 213504 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_418 : HWRangeMatches Artifact.commitCode_0_418 214016 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_419 : HWRangeMatches Artifact.commitCode_0_419 214528 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_420 : HWRangeMatches Artifact.commitCode_0_420 215040 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_421 : HWRangeMatches Artifact.commitCode_0_421 215552 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_422 : HWRangeMatches Artifact.commitCode_0_422 216064 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_423 : HWRangeMatches Artifact.commitCode_0_423 216576 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_424 : HWRangeMatches Artifact.commitCode_0_424 217088 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_425 : HWRangeMatches Artifact.commitCode_0_425 217600 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_426 : HWRangeMatches Artifact.commitCode_0_426 218112 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_427 : HWRangeMatches Artifact.commitCode_0_427 218624 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_428 : HWRangeMatches Artifact.commitCode_0_428 219136 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_429 : HWRangeMatches Artifact.commitCode_0_429 219648 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_430 : HWRangeMatches Artifact.commitCode_0_430 220160 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_431 : HWRangeMatches Artifact.commitCode_0_431 220672 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_432 : HWRangeMatches Artifact.commitCode_0_432 221184 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_433 : HWRangeMatches Artifact.commitCode_0_433 221696 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_434 : HWRangeMatches Artifact.commitCode_0_434 222208 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_435 : HWRangeMatches Artifact.commitCode_0_435 222720 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_436 : HWRangeMatches Artifact.commitCode_0_436 223232 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_437 : HWRangeMatches Artifact.commitCode_0_437 223744 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_438 : HWRangeMatches Artifact.commitCode_0_438 224256 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_439 : HWRangeMatches Artifact.commitCode_0_439 224768 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_440 : HWRangeMatches Artifact.commitCode_0_440 225280 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_441 : HWRangeMatches Artifact.commitCode_0_441 225792 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_442 : HWRangeMatches Artifact.commitCode_0_442 226304 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_443 : HWRangeMatches Artifact.commitCode_0_443 226816 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_444 : HWRangeMatches Artifact.commitCode_0_444 227328 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_445 : HWRangeMatches Artifact.commitCode_0_445 227840 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_446 : HWRangeMatches Artifact.commitCode_0_446 228352 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_447 : HWRangeMatches Artifact.commitCode_0_447 228864 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_448 : HWRangeMatches Artifact.commitCode_0_448 229376 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_449 : HWRangeMatches Artifact.commitCode_0_449 229888 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_450 : HWRangeMatches Artifact.commitCode_0_450 230400 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_451 : HWRangeMatches Artifact.commitCode_0_451 230912 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_452 : HWRangeMatches Artifact.commitCode_0_452 231424 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_453 : HWRangeMatches Artifact.commitCode_0_453 231936 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_454 : HWRangeMatches Artifact.commitCode_0_454 232448 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem hw_window_455 : HWRangeMatches Artifact.commitCode_0_455 232960 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_456 : HWRangeMatches Artifact.commitCode_0_456 233472 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_457 : HWRangeMatches Artifact.commitCode_0_457 233984 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_458 : HWRangeMatches Artifact.commitCode_0_458 234496 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_459 : HWRangeMatches Artifact.commitCode_0_459 235008 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_460 : HWRangeMatches Artifact.commitCode_0_460 235520 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_461 : HWRangeMatches Artifact.commitCode_0_461 236032 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_462 : HWRangeMatches Artifact.commitCode_0_462 236544 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_463 : HWRangeMatches Artifact.commitCode_0_463 237056 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_464 : HWRangeMatches Artifact.commitCode_0_464 237568 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_465 : HWRangeMatches Artifact.commitCode_0_465 238080 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_466 : HWRangeMatches Artifact.commitCode_0_466 238592 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_467 : HWRangeMatches Artifact.commitCode_0_467 239104 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_468 : HWRangeMatches Artifact.commitCode_0_468 239616 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_469 : HWRangeMatches Artifact.commitCode_0_469 240128 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_470 : HWRangeMatches Artifact.commitCode_0_470 240640 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_471 : HWRangeMatches Artifact.commitCode_0_471 241152 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_472 : HWRangeMatches Artifact.commitCode_0_472 241664 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_473 : HWRangeMatches Artifact.commitCode_0_473 242176 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_474 : HWRangeMatches Artifact.commitCode_0_474 242688 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_475 : HWRangeMatches Artifact.commitCode_0_475 243200 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_476 : HWRangeMatches Artifact.commitCode_0_476 243712 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_477 : HWRangeMatches Artifact.commitCode_0_477 244224 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_478 : HWRangeMatches Artifact.commitCode_0_478 244736 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_479 : HWRangeMatches Artifact.commitCode_0_479 245248 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_480 : HWRangeMatches Artifact.commitCode_0_480 245760 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_481 : HWRangeMatches Artifact.commitCode_0_481 246272 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_482 : HWRangeMatches Artifact.commitCode_0_482 246784 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_483 : HWRangeMatches Artifact.commitCode_0_483 247296 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_484 : HWRangeMatches Artifact.commitCode_0_484 247808 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_485 : HWRangeMatches Artifact.commitCode_0_485 248320 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_486 : HWRangeMatches Artifact.commitCode_0_486 248832 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_487 : HWRangeMatches Artifact.commitCode_0_487 249344 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_488 : HWRangeMatches Artifact.commitCode_0_488 249856 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_489 : HWRangeMatches Artifact.commitCode_0_489 250368 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_490 : HWRangeMatches Artifact.commitCode_0_490 250880 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_491 : HWRangeMatches Artifact.commitCode_0_491 251392 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_492 : HWRangeMatches Artifact.commitCode_0_492 251904 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_493 : HWRangeMatches Artifact.commitCode_0_493 252416 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_494 : HWRangeMatches Artifact.commitCode_0_494 252928 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_495 : HWRangeMatches Artifact.commitCode_0_495 253440 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_496 : HWRangeMatches Artifact.commitCode_0_496 253952 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_497 : HWRangeMatches Artifact.commitCode_0_497 254464 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_498 : HWRangeMatches Artifact.commitCode_0_498 254976 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_499 : HWRangeMatches Artifact.commitCode_0_499 255488 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_500 : HWRangeMatches Artifact.commitCode_0_500 256000 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_501 : HWRangeMatches Artifact.commitCode_0_501 256512 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_502 : HWRangeMatches Artifact.commitCode_0_502 257024 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_503 : HWRangeMatches Artifact.commitCode_0_503 257536 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_504 : HWRangeMatches Artifact.commitCode_0_504 258048 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_505 : HWRangeMatches Artifact.commitCode_0_505 258560 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_506 : HWRangeMatches Artifact.commitCode_0_506 259072 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_507 : HWRangeMatches Artifact.commitCode_0_507 259584 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_508 : HWRangeMatches Artifact.commitCode_0_508 260096 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_509 : HWRangeMatches Artifact.commitCode_0_509 260608 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_510 : HWRangeMatches Artifact.commitCode_0_510 261120 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem hw_window_511 : HWRangeMatches Artifact.commitCode_0_511 261632 := by
  unfold HWRangeMatches hwExpectedWord hwPreludeWords hwTailWords mixedHalfWord
  decide +kernel

private theorem parent_packed_matches : ParentRangeMatches Artifact.commitCode 0 := by
  exact (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_0 parent_window_1) (parent_range_join _ _ _ parent_window_2 parent_window_3)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_4 parent_window_5) (parent_range_join _ _ _ parent_window_6 parent_window_7))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_8 parent_window_9) (parent_range_join _ _ _ parent_window_10 parent_window_11)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_12 parent_window_13) (parent_range_join _ _ _ parent_window_14 parent_window_15)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_16 parent_window_17) (parent_range_join _ _ _ parent_window_18 parent_window_19)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_20 parent_window_21) (parent_range_join _ _ _ parent_window_22 parent_window_23))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_24 parent_window_25) (parent_range_join _ _ _ parent_window_26 parent_window_27)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_28 parent_window_29) (parent_range_join _ _ _ parent_window_30 parent_window_31))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_32 parent_window_33) (parent_range_join _ _ _ parent_window_34 parent_window_35)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_36 parent_window_37) (parent_range_join _ _ _ parent_window_38 parent_window_39))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_40 parent_window_41) (parent_range_join _ _ _ parent_window_42 parent_window_43)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_44 parent_window_45) (parent_range_join _ _ _ parent_window_46 parent_window_47)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_48 parent_window_49) (parent_range_join _ _ _ parent_window_50 parent_window_51)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_52 parent_window_53) (parent_range_join _ _ _ parent_window_54 parent_window_55))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_56 parent_window_57) (parent_range_join _ _ _ parent_window_58 parent_window_59)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_60 parent_window_61) (parent_range_join _ _ _ parent_window_62 parent_window_63)))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_64 parent_window_65) (parent_range_join _ _ _ parent_window_66 parent_window_67)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_68 parent_window_69) (parent_range_join _ _ _ parent_window_70 parent_window_71))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_72 parent_window_73) (parent_range_join _ _ _ parent_window_74 parent_window_75)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_76 parent_window_77) (parent_range_join _ _ _ parent_window_78 parent_window_79)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_80 parent_window_81) (parent_range_join _ _ _ parent_window_82 parent_window_83)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_84 parent_window_85) (parent_range_join _ _ _ parent_window_86 parent_window_87))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_88 parent_window_89) (parent_range_join _ _ _ parent_window_90 parent_window_91)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_92 parent_window_93) (parent_range_join _ _ _ parent_window_94 parent_window_95))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_96 parent_window_97) (parent_range_join _ _ _ parent_window_98 parent_window_99)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_100 parent_window_101) (parent_range_join _ _ _ parent_window_102 parent_window_103))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_104 parent_window_105) (parent_range_join _ _ _ parent_window_106 parent_window_107)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_108 parent_window_109) (parent_range_join _ _ _ parent_window_110 parent_window_111)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_112 parent_window_113) (parent_range_join _ _ _ parent_window_114 parent_window_115)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_116 parent_window_117) (parent_range_join _ _ _ parent_window_118 parent_window_119))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_120 parent_window_121) (parent_range_join _ _ _ parent_window_122 parent_window_123)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_124 parent_window_125) (parent_range_join _ _ _ parent_window_126 parent_window_127))))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_128 parent_window_129) (parent_range_join _ _ _ parent_window_130 parent_window_131)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_132 parent_window_133) (parent_range_join _ _ _ parent_window_134 parent_window_135))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_136 parent_window_137) (parent_range_join _ _ _ parent_window_138 parent_window_139)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_140 parent_window_141) (parent_range_join _ _ _ parent_window_142 parent_window_143)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_144 parent_window_145) (parent_range_join _ _ _ parent_window_146 parent_window_147)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_148 parent_window_149) (parent_range_join _ _ _ parent_window_150 parent_window_151))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_152 parent_window_153) (parent_range_join _ _ _ parent_window_154 parent_window_155)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_156 parent_window_157) (parent_range_join _ _ _ parent_window_158 parent_window_159))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_160 parent_window_161) (parent_range_join _ _ _ parent_window_162 parent_window_163)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_164 parent_window_165) (parent_range_join _ _ _ parent_window_166 parent_window_167))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_168 parent_window_169) (parent_range_join _ _ _ parent_window_170 parent_window_171)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_172 parent_window_173) (parent_range_join _ _ _ parent_window_174 parent_window_175)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_176 parent_window_177) (parent_range_join _ _ _ parent_window_178 parent_window_179)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_180 parent_window_181) (parent_range_join _ _ _ parent_window_182 parent_window_183))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_184 parent_window_185) (parent_range_join _ _ _ parent_window_186 parent_window_187)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_188 parent_window_189) (parent_range_join _ _ _ parent_window_190 parent_window_191)))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_192 parent_window_193) (parent_range_join _ _ _ parent_window_194 parent_window_195)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_196 parent_window_197) (parent_range_join _ _ _ parent_window_198 parent_window_199))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_200 parent_window_201) (parent_range_join _ _ _ parent_window_202 parent_window_203)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_204 parent_window_205) (parent_range_join _ _ _ parent_window_206 parent_window_207)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_208 parent_window_209) (parent_range_join _ _ _ parent_window_210 parent_window_211)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_212 parent_window_213) (parent_range_join _ _ _ parent_window_214 parent_window_215))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_216 parent_window_217) (parent_range_join _ _ _ parent_window_218 parent_window_219)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_220 parent_window_221) (parent_range_join _ _ _ parent_window_222 parent_window_223))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_224 parent_window_225) (parent_range_join _ _ _ parent_window_226 parent_window_227)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_228 parent_window_229) (parent_range_join _ _ _ parent_window_230 parent_window_231))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_232 parent_window_233) (parent_range_join _ _ _ parent_window_234 parent_window_235)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_236 parent_window_237) (parent_range_join _ _ _ parent_window_238 parent_window_239)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_240 parent_window_241) (parent_range_join _ _ _ parent_window_242 parent_window_243)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_244 parent_window_245) (parent_range_join _ _ _ parent_window_246 parent_window_247))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_248 parent_window_249) (parent_range_join _ _ _ parent_window_250 parent_window_251)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_252 parent_window_253) (parent_range_join _ _ _ parent_window_254 parent_window_255)))))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_256 parent_window_257) (parent_range_join _ _ _ parent_window_258 parent_window_259)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_260 parent_window_261) (parent_range_join _ _ _ parent_window_262 parent_window_263))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_264 parent_window_265) (parent_range_join _ _ _ parent_window_266 parent_window_267)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_268 parent_window_269) (parent_range_join _ _ _ parent_window_270 parent_window_271)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_272 parent_window_273) (parent_range_join _ _ _ parent_window_274 parent_window_275)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_276 parent_window_277) (parent_range_join _ _ _ parent_window_278 parent_window_279))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_280 parent_window_281) (parent_range_join _ _ _ parent_window_282 parent_window_283)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_284 parent_window_285) (parent_range_join _ _ _ parent_window_286 parent_window_287))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_288 parent_window_289) (parent_range_join _ _ _ parent_window_290 parent_window_291)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_292 parent_window_293) (parent_range_join _ _ _ parent_window_294 parent_window_295))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_296 parent_window_297) (parent_range_join _ _ _ parent_window_298 parent_window_299)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_300 parent_window_301) (parent_range_join _ _ _ parent_window_302 parent_window_303)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_304 parent_window_305) (parent_range_join _ _ _ parent_window_306 parent_window_307)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_308 parent_window_309) (parent_range_join _ _ _ parent_window_310 parent_window_311))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_312 parent_window_313) (parent_range_join _ _ _ parent_window_314 parent_window_315)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_316 parent_window_317) (parent_range_join _ _ _ parent_window_318 parent_window_319)))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_320 parent_window_321) (parent_range_join _ _ _ parent_window_322 parent_window_323)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_324 parent_window_325) (parent_range_join _ _ _ parent_window_326 parent_window_327))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_328 parent_window_329) (parent_range_join _ _ _ parent_window_330 parent_window_331)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_332 parent_window_333) (parent_range_join _ _ _ parent_window_334 parent_window_335)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_336 parent_window_337) (parent_range_join _ _ _ parent_window_338 parent_window_339)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_340 parent_window_341) (parent_range_join _ _ _ parent_window_342 parent_window_343))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_344 parent_window_345) (parent_range_join _ _ _ parent_window_346 parent_window_347)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_348 parent_window_349) (parent_range_join _ _ _ parent_window_350 parent_window_351))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_352 parent_window_353) (parent_range_join _ _ _ parent_window_354 parent_window_355)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_356 parent_window_357) (parent_range_join _ _ _ parent_window_358 parent_window_359))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_360 parent_window_361) (parent_range_join _ _ _ parent_window_362 parent_window_363)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_364 parent_window_365) (parent_range_join _ _ _ parent_window_366 parent_window_367)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_368 parent_window_369) (parent_range_join _ _ _ parent_window_370 parent_window_371)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_372 parent_window_373) (parent_range_join _ _ _ parent_window_374 parent_window_375))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_376 parent_window_377) (parent_range_join _ _ _ parent_window_378 parent_window_379)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_380 parent_window_381) (parent_range_join _ _ _ parent_window_382 parent_window_383))))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_384 parent_window_385) (parent_range_join _ _ _ parent_window_386 parent_window_387)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_388 parent_window_389) (parent_range_join _ _ _ parent_window_390 parent_window_391))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_392 parent_window_393) (parent_range_join _ _ _ parent_window_394 parent_window_395)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_396 parent_window_397) (parent_range_join _ _ _ parent_window_398 parent_window_399)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_400 parent_window_401) (parent_range_join _ _ _ parent_window_402 parent_window_403)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_404 parent_window_405) (parent_range_join _ _ _ parent_window_406 parent_window_407))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_408 parent_window_409) (parent_range_join _ _ _ parent_window_410 parent_window_411)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_412 parent_window_413) (parent_range_join _ _ _ parent_window_414 parent_window_415))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_416 parent_window_417) (parent_range_join _ _ _ parent_window_418 parent_window_419)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_420 parent_window_421) (parent_range_join _ _ _ parent_window_422 parent_window_423))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_424 parent_window_425) (parent_range_join _ _ _ parent_window_426 parent_window_427)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_428 parent_window_429) (parent_range_join _ _ _ parent_window_430 parent_window_431)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_432 parent_window_433) (parent_range_join _ _ _ parent_window_434 parent_window_435)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_436 parent_window_437) (parent_range_join _ _ _ parent_window_438 parent_window_439))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_440 parent_window_441) (parent_range_join _ _ _ parent_window_442 parent_window_443)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_444 parent_window_445) (parent_range_join _ _ _ parent_window_446 parent_window_447)))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_448 parent_window_449) (parent_range_join _ _ _ parent_window_450 parent_window_451)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_452 parent_window_453) (parent_range_join _ _ _ parent_window_454 parent_window_455))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_456 parent_window_457) (parent_range_join _ _ _ parent_window_458 parent_window_459)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_460 parent_window_461) (parent_range_join _ _ _ parent_window_462 parent_window_463)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_464 parent_window_465) (parent_range_join _ _ _ parent_window_466 parent_window_467)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_468 parent_window_469) (parent_range_join _ _ _ parent_window_470 parent_window_471))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_472 parent_window_473) (parent_range_join _ _ _ parent_window_474 parent_window_475)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_476 parent_window_477) (parent_range_join _ _ _ parent_window_478 parent_window_479))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_480 parent_window_481) (parent_range_join _ _ _ parent_window_482 parent_window_483)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_484 parent_window_485) (parent_range_join _ _ _ parent_window_486 parent_window_487))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_488 parent_window_489) (parent_range_join _ _ _ parent_window_490 parent_window_491)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_492 parent_window_493) (parent_range_join _ _ _ parent_window_494 parent_window_495)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_496 parent_window_497) (parent_range_join _ _ _ parent_window_498 parent_window_499)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_500 parent_window_501) (parent_range_join _ _ _ parent_window_502 parent_window_503))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_504 parent_window_505) (parent_range_join _ _ _ parent_window_506 parent_window_507)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_508 parent_window_509) (parent_range_join _ _ _ parent_window_510 parent_window_511)))))))))

private theorem hw_packed_matches : HWRangeMatches Artifact.commitCode 0 := by
  exact (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_0 hw_window_1) (hw_range_join _ _ _ hw_window_2 hw_window_3)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_4 hw_window_5) (hw_range_join _ _ _ hw_window_6 hw_window_7))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_8 hw_window_9) (hw_range_join _ _ _ hw_window_10 hw_window_11)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_12 hw_window_13) (hw_range_join _ _ _ hw_window_14 hw_window_15)))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_16 hw_window_17) (hw_range_join _ _ _ hw_window_18 hw_window_19)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_20 hw_window_21) (hw_range_join _ _ _ hw_window_22 hw_window_23))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_24 hw_window_25) (hw_range_join _ _ _ hw_window_26 hw_window_27)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_28 hw_window_29) (hw_range_join _ _ _ hw_window_30 hw_window_31))))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_32 hw_window_33) (hw_range_join _ _ _ hw_window_34 hw_window_35)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_36 hw_window_37) (hw_range_join _ _ _ hw_window_38 hw_window_39))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_40 hw_window_41) (hw_range_join _ _ _ hw_window_42 hw_window_43)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_44 hw_window_45) (hw_range_join _ _ _ hw_window_46 hw_window_47)))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_48 hw_window_49) (hw_range_join _ _ _ hw_window_50 hw_window_51)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_52 hw_window_53) (hw_range_join _ _ _ hw_window_54 hw_window_55))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_56 hw_window_57) (hw_range_join _ _ _ hw_window_58 hw_window_59)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_60 hw_window_61) (hw_range_join _ _ _ hw_window_62 hw_window_63)))))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_64 hw_window_65) (hw_range_join _ _ _ hw_window_66 hw_window_67)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_68 hw_window_69) (hw_range_join _ _ _ hw_window_70 hw_window_71))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_72 hw_window_73) (hw_range_join _ _ _ hw_window_74 hw_window_75)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_76 hw_window_77) (hw_range_join _ _ _ hw_window_78 hw_window_79)))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_80 hw_window_81) (hw_range_join _ _ _ hw_window_82 hw_window_83)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_84 hw_window_85) (hw_range_join _ _ _ hw_window_86 hw_window_87))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_88 hw_window_89) (hw_range_join _ _ _ hw_window_90 hw_window_91)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_92 hw_window_93) (hw_range_join _ _ _ hw_window_94 hw_window_95))))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_96 hw_window_97) (hw_range_join _ _ _ hw_window_98 hw_window_99)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_100 hw_window_101) (hw_range_join _ _ _ hw_window_102 hw_window_103))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_104 hw_window_105) (hw_range_join _ _ _ hw_window_106 hw_window_107)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_108 hw_window_109) (hw_range_join _ _ _ hw_window_110 hw_window_111)))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_112 hw_window_113) (hw_range_join _ _ _ hw_window_114 hw_window_115)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_116 hw_window_117) (hw_range_join _ _ _ hw_window_118 hw_window_119))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_120 hw_window_121) (hw_range_join _ _ _ hw_window_122 hw_window_123)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_124 hw_window_125) (hw_range_join _ _ _ hw_window_126 hw_window_127))))))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_128 hw_window_129) (hw_range_join _ _ _ hw_window_130 hw_window_131)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_132 hw_window_133) (hw_range_join _ _ _ hw_window_134 hw_window_135))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_136 hw_window_137) (hw_range_join _ _ _ hw_window_138 hw_window_139)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_140 hw_window_141) (hw_range_join _ _ _ hw_window_142 hw_window_143)))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_144 hw_window_145) (hw_range_join _ _ _ hw_window_146 hw_window_147)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_148 hw_window_149) (hw_range_join _ _ _ hw_window_150 hw_window_151))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_152 hw_window_153) (hw_range_join _ _ _ hw_window_154 hw_window_155)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_156 hw_window_157) (hw_range_join _ _ _ hw_window_158 hw_window_159))))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_160 hw_window_161) (hw_range_join _ _ _ hw_window_162 hw_window_163)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_164 hw_window_165) (hw_range_join _ _ _ hw_window_166 hw_window_167))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_168 hw_window_169) (hw_range_join _ _ _ hw_window_170 hw_window_171)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_172 hw_window_173) (hw_range_join _ _ _ hw_window_174 hw_window_175)))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_176 hw_window_177) (hw_range_join _ _ _ hw_window_178 hw_window_179)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_180 hw_window_181) (hw_range_join _ _ _ hw_window_182 hw_window_183))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_184 hw_window_185) (hw_range_join _ _ _ hw_window_186 hw_window_187)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_188 hw_window_189) (hw_range_join _ _ _ hw_window_190 hw_window_191)))))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_192 hw_window_193) (hw_range_join _ _ _ hw_window_194 hw_window_195)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_196 hw_window_197) (hw_range_join _ _ _ hw_window_198 hw_window_199))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_200 hw_window_201) (hw_range_join _ _ _ hw_window_202 hw_window_203)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_204 hw_window_205) (hw_range_join _ _ _ hw_window_206 hw_window_207)))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_208 hw_window_209) (hw_range_join _ _ _ hw_window_210 hw_window_211)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_212 hw_window_213) (hw_range_join _ _ _ hw_window_214 hw_window_215))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_216 hw_window_217) (hw_range_join _ _ _ hw_window_218 hw_window_219)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_220 hw_window_221) (hw_range_join _ _ _ hw_window_222 hw_window_223))))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_224 hw_window_225) (hw_range_join _ _ _ hw_window_226 hw_window_227)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_228 hw_window_229) (hw_range_join _ _ _ hw_window_230 hw_window_231))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_232 hw_window_233) (hw_range_join _ _ _ hw_window_234 hw_window_235)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_236 hw_window_237) (hw_range_join _ _ _ hw_window_238 hw_window_239)))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_240 hw_window_241) (hw_range_join _ _ _ hw_window_242 hw_window_243)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_244 hw_window_245) (hw_range_join _ _ _ hw_window_246 hw_window_247))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_248 hw_window_249) (hw_range_join _ _ _ hw_window_250 hw_window_251)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_252 hw_window_253) (hw_range_join _ _ _ hw_window_254 hw_window_255)))))))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_256 hw_window_257) (hw_range_join _ _ _ hw_window_258 hw_window_259)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_260 hw_window_261) (hw_range_join _ _ _ hw_window_262 hw_window_263))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_264 hw_window_265) (hw_range_join _ _ _ hw_window_266 hw_window_267)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_268 hw_window_269) (hw_range_join _ _ _ hw_window_270 hw_window_271)))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_272 hw_window_273) (hw_range_join _ _ _ hw_window_274 hw_window_275)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_276 hw_window_277) (hw_range_join _ _ _ hw_window_278 hw_window_279))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_280 hw_window_281) (hw_range_join _ _ _ hw_window_282 hw_window_283)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_284 hw_window_285) (hw_range_join _ _ _ hw_window_286 hw_window_287))))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_288 hw_window_289) (hw_range_join _ _ _ hw_window_290 hw_window_291)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_292 hw_window_293) (hw_range_join _ _ _ hw_window_294 hw_window_295))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_296 hw_window_297) (hw_range_join _ _ _ hw_window_298 hw_window_299)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_300 hw_window_301) (hw_range_join _ _ _ hw_window_302 hw_window_303)))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_304 hw_window_305) (hw_range_join _ _ _ hw_window_306 hw_window_307)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_308 hw_window_309) (hw_range_join _ _ _ hw_window_310 hw_window_311))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_312 hw_window_313) (hw_range_join _ _ _ hw_window_314 hw_window_315)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_316 hw_window_317) (hw_range_join _ _ _ hw_window_318 hw_window_319)))))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_320 hw_window_321) (hw_range_join _ _ _ hw_window_322 hw_window_323)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_324 hw_window_325) (hw_range_join _ _ _ hw_window_326 hw_window_327))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_328 hw_window_329) (hw_range_join _ _ _ hw_window_330 hw_window_331)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_332 hw_window_333) (hw_range_join _ _ _ hw_window_334 hw_window_335)))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_336 hw_window_337) (hw_range_join _ _ _ hw_window_338 hw_window_339)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_340 hw_window_341) (hw_range_join _ _ _ hw_window_342 hw_window_343))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_344 hw_window_345) (hw_range_join _ _ _ hw_window_346 hw_window_347)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_348 hw_window_349) (hw_range_join _ _ _ hw_window_350 hw_window_351))))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_352 hw_window_353) (hw_range_join _ _ _ hw_window_354 hw_window_355)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_356 hw_window_357) (hw_range_join _ _ _ hw_window_358 hw_window_359))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_360 hw_window_361) (hw_range_join _ _ _ hw_window_362 hw_window_363)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_364 hw_window_365) (hw_range_join _ _ _ hw_window_366 hw_window_367)))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_368 hw_window_369) (hw_range_join _ _ _ hw_window_370 hw_window_371)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_372 hw_window_373) (hw_range_join _ _ _ hw_window_374 hw_window_375))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_376 hw_window_377) (hw_range_join _ _ _ hw_window_378 hw_window_379)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_380 hw_window_381) (hw_range_join _ _ _ hw_window_382 hw_window_383))))))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_384 hw_window_385) (hw_range_join _ _ _ hw_window_386 hw_window_387)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_388 hw_window_389) (hw_range_join _ _ _ hw_window_390 hw_window_391))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_392 hw_window_393) (hw_range_join _ _ _ hw_window_394 hw_window_395)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_396 hw_window_397) (hw_range_join _ _ _ hw_window_398 hw_window_399)))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_400 hw_window_401) (hw_range_join _ _ _ hw_window_402 hw_window_403)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_404 hw_window_405) (hw_range_join _ _ _ hw_window_406 hw_window_407))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_408 hw_window_409) (hw_range_join _ _ _ hw_window_410 hw_window_411)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_412 hw_window_413) (hw_range_join _ _ _ hw_window_414 hw_window_415))))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_416 hw_window_417) (hw_range_join _ _ _ hw_window_418 hw_window_419)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_420 hw_window_421) (hw_range_join _ _ _ hw_window_422 hw_window_423))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_424 hw_window_425) (hw_range_join _ _ _ hw_window_426 hw_window_427)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_428 hw_window_429) (hw_range_join _ _ _ hw_window_430 hw_window_431)))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_432 hw_window_433) (hw_range_join _ _ _ hw_window_434 hw_window_435)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_436 hw_window_437) (hw_range_join _ _ _ hw_window_438 hw_window_439))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_440 hw_window_441) (hw_range_join _ _ _ hw_window_442 hw_window_443)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_444 hw_window_445) (hw_range_join _ _ _ hw_window_446 hw_window_447)))))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_448 hw_window_449) (hw_range_join _ _ _ hw_window_450 hw_window_451)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_452 hw_window_453) (hw_range_join _ _ _ hw_window_454 hw_window_455))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_456 hw_window_457) (hw_range_join _ _ _ hw_window_458 hw_window_459)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_460 hw_window_461) (hw_range_join _ _ _ hw_window_462 hw_window_463)))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_464 hw_window_465) (hw_range_join _ _ _ hw_window_466 hw_window_467)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_468 hw_window_469) (hw_range_join _ _ _ hw_window_470 hw_window_471))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_472 hw_window_473) (hw_range_join _ _ _ hw_window_474 hw_window_475)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_476 hw_window_477) (hw_range_join _ _ _ hw_window_478 hw_window_479))))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_480 hw_window_481) (hw_range_join _ _ _ hw_window_482 hw_window_483)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_484 hw_window_485) (hw_range_join _ _ _ hw_window_486 hw_window_487))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_488 hw_window_489) (hw_range_join _ _ _ hw_window_490 hw_window_491)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_492 hw_window_493) (hw_range_join _ _ _ hw_window_494 hw_window_495)))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_496 hw_window_497) (hw_range_join _ _ _ hw_window_498 hw_window_499)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_500 hw_window_501) (hw_range_join _ _ _ hw_window_502 hw_window_503))) (hw_range_join _ _ _ (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_504 hw_window_505) (hw_range_join _ _ _ hw_window_506 hw_window_507)) (hw_range_join _ _ _ (hw_range_join _ _ _ hw_window_508 hw_window_509) (hw_range_join _ _ _ hw_window_510 hw_window_511)))))))))


attribute [local irreducible] ArtifactEncoding.decode

def packedWideCommitImage : Image :=
  ⟨ArtifactEncoding.decode 32 Artifact.commitCode,ArtifactEncoding.decode 8 Artifact.commitData⟩

theorem packed_manifest_image : packedWideCommitImage = Artifact.submission.image .commit := by
  simp only [packedWideCommitImage,Artifact.submission]

private theorem wide_commit_code :
    packedWideCommitImage.code = ArtifactEncoding.decode 32 Artifact.commitCode := by
  simp only [packedWideCommitImage]

theorem packed_index_fetch (state : MachineState) (index : Nat)
    (point : state.pc=BitVec.ofNat 64 (4096+4*index))
    (lower : (45133 : Nat) ≤ index) (upper : index < 233126) :
    fetch packedWideCommitImage state=decodeInstruction (mixedExpectedWord index) := by
  have pc : state.pc.toNat=4096+4*index := by
    rw [point,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have inPacked : index<262005 := by omega
  have packed := parent_packed_matches ⟨index,inPacked⟩
    (by simpa only [Nat.zero_add,Fin.val_mk] using lower)
    (by simpa only [Nat.zero_add,Fin.val_mk] using upper)
  have word : packedWideCommitImage.code.getD index 0 = mixedExpectedWord index := by
    rw [wide_commit_code,ArtifactEncoding.getD_decode _ _ _ inPacked]
    simpa only [Nat.zero_add] using packed
  have inside : index<packedWideCommitImage.code.length := by
    rw [wide_commit_code,ArtifactEncoding.length_decode]
    exact inPacked
  have atIndex : packedWideCommitImage.code[index]? = some (mixedExpectedWord index) := by
    rw [List.getElem?_eq_getElem inside,←List.getD_eq_getElem _ _ inside,word]
  rw [fetch,pc,if_pos (by omega),
    show (4096+4*index-4096)/4=index by omega,atIndex]

theorem hw_index_fetch (state : MachineState) (index : Nat)
    (point : state.pc=BitVec.ofNat 64 (4096+4*index))
    (lower : (233325 : Nat) ≤ index) (upper : index < 262005) :
    fetch packedWideCommitImage state=decodeInstruction (hwExpectedWord index) := by
  have pc : state.pc.toNat=4096+4*index := by
    rw [point,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have packed := hw_packed_matches ⟨index,upper⟩
    (by simpa only [Nat.zero_add,Fin.val_mk] using lower)
    (by simpa only [Nat.zero_add,Fin.val_mk] using upper)
  have word : packedWideCommitImage.code.getD index 0 = hwExpectedWord index := by
    rw [wide_commit_code,ArtifactEncoding.getD_decode _ _ _ upper]
    simpa only [Nat.zero_add] using packed
  have inside : index<packedWideCommitImage.code.length := by
    rw [wide_commit_code,ArtifactEncoding.length_decode]
    exact upper
  have atIndex : packedWideCommitImage.code[index]? = some (hwExpectedWord index) := by
    rw [List.getElem?_eq_getElem inside,←List.getD_eq_getElem _ _ inside,word]
  rw [fetch,pc,if_pos (by omega),
    show (4096+4*index-4096)/4=index by omega,atIndex]

end TwoPermutationPrototype.RV64
