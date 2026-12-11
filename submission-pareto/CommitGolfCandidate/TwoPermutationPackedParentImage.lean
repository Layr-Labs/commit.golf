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

def mixedPreludeWords : List (BitVec 32) := [0x481b706f,0x012f5f13,0x00200e37,0x009e0e33,0xfe0e0e13]

def mixedLatchWords : List (BitVec 32) := [0x01c60463,0xffdf006f,0x27d7806f]

def mixedRootWords : List (BitVec 32) :=
  [0x0204bf83,0x01f43023,0x0284bf83,0x01f43423,0x0304bf83,0x01f43823,0x0384bf83,0x01f43c23,0x00100293,0x00000513,0x00000073]

def mixedExpectedWord (index : Nat) : BitVec 32 :=
  if index<45138 then mixedPreludeWords.getD (index-45133) 0
  else if index<60498 then mixedHalfWord (index-45138)
  else if index<60501 then mixedLatchWords.getD (index-60498) 0
  else if index<61039 then 0x00000013
  else if index<233113 then mixedParentWord (index-45133)
  else if index=233113 then 0x00960463
  else if index=233114 then 0xf555706f
  else mixedRootWords.getD (index-(233113+2)) 0

def fullSetupWords : List (BitVec 32) := [0x08000fb7,0x009f8fb3,0xfe0f8f93]

def fullTailWords : List (BitVec 32) := [0x01f60463,0xffde706f,0xfff00f13,0x012f5f13,0x00200e37,0x009e0e33,0xfe0e0e13,0xb6c3c06f]

def fullLoopWord (index : Nat) : BitVec 32 :=
  if index%3=0 then 0x00000073 else if index%3=1 then 0xfc050513 else 0xfe060613

def fullExpectedWord (index : Nat) : BitVec 32 :=
  if index<233328 then fullSetupWords.getD (index-233325) 0
  else if index<257904 then fullLoopWord (index-233328)
  else fullTailWords.getD (index-257904) 0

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
    (inside : 45138≤offset) (ends : offset+512≤60498)
    (decode : ∀ i : Fin 512, packed.get 32 i=mixedHalfWord (2+i.val)) :
    ParentRangeMatches packed offset := by
  intro i _ _
  have before := i.isLt
  rw [mixedExpectedWord,if_neg (by omega),if_pos (by omega),decode]
  simp only [mixedHalfWord]
  have same : (2+i.val)%4=(offset+i.val-45138)%4 := by omega
  rw [same]

private theorem nop_window (packed : ArtifactEncoding.Packed 512)
    (offset : Nat) (inside : 60501≤offset) (ends : offset+512≤61039)
    (decode : ∀ i : Fin 512, packed.get 32 i=0x00000013) :
    ParentRangeMatches packed offset := by
  intro i _ _
  have before := i.isLt
  rw [mixedExpectedWord,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),decode]

private theorem half_periodic (i : Fin 512) :
    Artifact.commitCode_0_89.get 32 i=mixedHalfWord (2+i.val) := by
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
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_117 : ParentRangeMatches Artifact.commitCode_0_117 59904 := by
  exact half_periodic_window _ _ (by decide) (by decide) (by decide) half_periodic

private theorem parent_window_118 : ParentRangeMatches Artifact.commitCode_0_118 60416 := by
  unfold ParentRangeMatches mixedExpectedWord mixedParentWord mixedHalfWord mixedPreludeWords mixedLatchWords mixedRootWords
  decide +kernel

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

private def FullRangeMatches {count : Nat} (packed : ArtifactEncoding.Packed count)
    (offset : Nat) : Prop :=
  ∀ i : Fin count, 233325≤offset+i.val → offset+i.val<257912 →
    packed.get 32 i=fullExpectedWord (offset+i.val)

private theorem full_range_join {leftCount rightCount : Nat}
    (left : ArtifactEncoding.Packed leftCount) (right : ArtifactEncoding.Packed rightCount)
    (offset : Nat) (first : FullRangeMatches left offset)
    (last : FullRangeMatches right (offset+leftCount)) :
    FullRangeMatches (.join left right) offset := by
  intro index lower upper
  by_cases inside : index.val<leftCount
  · rw [ArtifactEncoding.get_join_left 32 left right index inside]
    exact first ⟨index.val,inside⟩ lower upper
  · rw [ArtifactEncoding.get_join_right 32 left right index inside]
    have position : offset+leftCount+(index.val-leftCount)=offset+index.val := by omega
    have equal := last ⟨index.val-leftCount,by omega⟩ (by simpa only [position] using lower)
      (by simpa only [position] using upper)
    simpa only [position] using equal

private theorem full_window_0 : FullRangeMatches Artifact.commitCode_0_0 0 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_1 : FullRangeMatches Artifact.commitCode_0_1 512 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_2 : FullRangeMatches Artifact.commitCode_0_2 1024 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_3 : FullRangeMatches Artifact.commitCode_0_3 1536 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_4 : FullRangeMatches Artifact.commitCode_0_4 2048 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_5 : FullRangeMatches Artifact.commitCode_0_5 2560 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_6 : FullRangeMatches Artifact.commitCode_0_6 3072 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_7 : FullRangeMatches Artifact.commitCode_0_7 3584 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_8 : FullRangeMatches Artifact.commitCode_0_8 4096 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_9 : FullRangeMatches Artifact.commitCode_0_9 4608 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_10 : FullRangeMatches Artifact.commitCode_0_10 5120 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_11 : FullRangeMatches Artifact.commitCode_0_11 5632 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_12 : FullRangeMatches Artifact.commitCode_0_12 6144 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_13 : FullRangeMatches Artifact.commitCode_0_13 6656 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_14 : FullRangeMatches Artifact.commitCode_0_14 7168 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_15 : FullRangeMatches Artifact.commitCode_0_15 7680 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_16 : FullRangeMatches Artifact.commitCode_0_16 8192 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_17 : FullRangeMatches Artifact.commitCode_0_17 8704 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_18 : FullRangeMatches Artifact.commitCode_0_18 9216 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_19 : FullRangeMatches Artifact.commitCode_0_19 9728 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_20 : FullRangeMatches Artifact.commitCode_0_20 10240 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_21 : FullRangeMatches Artifact.commitCode_0_21 10752 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_22 : FullRangeMatches Artifact.commitCode_0_22 11264 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_23 : FullRangeMatches Artifact.commitCode_0_23 11776 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_24 : FullRangeMatches Artifact.commitCode_0_24 12288 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_25 : FullRangeMatches Artifact.commitCode_0_25 12800 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_26 : FullRangeMatches Artifact.commitCode_0_26 13312 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_27 : FullRangeMatches Artifact.commitCode_0_27 13824 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_28 : FullRangeMatches Artifact.commitCode_0_28 14336 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_29 : FullRangeMatches Artifact.commitCode_0_29 14848 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_30 : FullRangeMatches Artifact.commitCode_0_30 15360 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_31 : FullRangeMatches Artifact.commitCode_0_31 15872 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_32 : FullRangeMatches Artifact.commitCode_0_32 16384 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_33 : FullRangeMatches Artifact.commitCode_0_33 16896 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_34 : FullRangeMatches Artifact.commitCode_0_34 17408 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_35 : FullRangeMatches Artifact.commitCode_0_35 17920 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_36 : FullRangeMatches Artifact.commitCode_0_36 18432 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_37 : FullRangeMatches Artifact.commitCode_0_37 18944 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_38 : FullRangeMatches Artifact.commitCode_0_38 19456 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_39 : FullRangeMatches Artifact.commitCode_0_39 19968 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_40 : FullRangeMatches Artifact.commitCode_0_40 20480 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_41 : FullRangeMatches Artifact.commitCode_0_41 20992 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_42 : FullRangeMatches Artifact.commitCode_0_42 21504 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_43 : FullRangeMatches Artifact.commitCode_0_43 22016 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_44 : FullRangeMatches Artifact.commitCode_0_44 22528 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_45 : FullRangeMatches Artifact.commitCode_0_45 23040 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_46 : FullRangeMatches Artifact.commitCode_0_46 23552 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_47 : FullRangeMatches Artifact.commitCode_0_47 24064 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_48 : FullRangeMatches Artifact.commitCode_0_48 24576 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_49 : FullRangeMatches Artifact.commitCode_0_49 25088 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_50 : FullRangeMatches Artifact.commitCode_0_50 25600 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_51 : FullRangeMatches Artifact.commitCode_0_51 26112 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_52 : FullRangeMatches Artifact.commitCode_0_52 26624 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_53 : FullRangeMatches Artifact.commitCode_0_53 27136 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_54 : FullRangeMatches Artifact.commitCode_0_54 27648 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_55 : FullRangeMatches Artifact.commitCode_0_55 28160 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_56 : FullRangeMatches Artifact.commitCode_0_56 28672 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_57 : FullRangeMatches Artifact.commitCode_0_57 29184 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_58 : FullRangeMatches Artifact.commitCode_0_58 29696 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_59 : FullRangeMatches Artifact.commitCode_0_59 30208 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_60 : FullRangeMatches Artifact.commitCode_0_60 30720 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_61 : FullRangeMatches Artifact.commitCode_0_61 31232 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_62 : FullRangeMatches Artifact.commitCode_0_62 31744 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_63 : FullRangeMatches Artifact.commitCode_0_63 32256 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_64 : FullRangeMatches Artifact.commitCode_0_64 32768 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_65 : FullRangeMatches Artifact.commitCode_0_65 33280 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_66 : FullRangeMatches Artifact.commitCode_0_66 33792 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_67 : FullRangeMatches Artifact.commitCode_0_67 34304 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_68 : FullRangeMatches Artifact.commitCode_0_68 34816 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_69 : FullRangeMatches Artifact.commitCode_0_69 35328 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_70 : FullRangeMatches Artifact.commitCode_0_70 35840 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_71 : FullRangeMatches Artifact.commitCode_0_71 36352 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_72 : FullRangeMatches Artifact.commitCode_0_72 36864 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_73 : FullRangeMatches Artifact.commitCode_0_73 37376 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_74 : FullRangeMatches Artifact.commitCode_0_74 37888 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_75 : FullRangeMatches Artifact.commitCode_0_75 38400 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_76 : FullRangeMatches Artifact.commitCode_0_76 38912 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_77 : FullRangeMatches Artifact.commitCode_0_77 39424 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_78 : FullRangeMatches Artifact.commitCode_0_78 39936 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_79 : FullRangeMatches Artifact.commitCode_0_79 40448 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_80 : FullRangeMatches Artifact.commitCode_0_80 40960 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_81 : FullRangeMatches Artifact.commitCode_0_81 41472 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_82 : FullRangeMatches Artifact.commitCode_0_82 41984 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_83 : FullRangeMatches Artifact.commitCode_0_83 42496 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_84 : FullRangeMatches Artifact.commitCode_0_84 43008 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_85 : FullRangeMatches Artifact.commitCode_0_85 43520 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_86 : FullRangeMatches Artifact.commitCode_0_86 44032 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_87 : FullRangeMatches Artifact.commitCode_0_87 44544 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_88 : FullRangeMatches Artifact.commitCode_0_88 45056 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_89 : FullRangeMatches Artifact.commitCode_0_89 45568 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_90 : FullRangeMatches Artifact.commitCode_0_90 46080 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_91 : FullRangeMatches Artifact.commitCode_0_91 46592 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_92 : FullRangeMatches Artifact.commitCode_0_92 47104 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_93 : FullRangeMatches Artifact.commitCode_0_93 47616 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_94 : FullRangeMatches Artifact.commitCode_0_94 48128 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_95 : FullRangeMatches Artifact.commitCode_0_95 48640 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_96 : FullRangeMatches Artifact.commitCode_0_96 49152 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_97 : FullRangeMatches Artifact.commitCode_0_97 49664 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_98 : FullRangeMatches Artifact.commitCode_0_98 50176 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_99 : FullRangeMatches Artifact.commitCode_0_99 50688 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_100 : FullRangeMatches Artifact.commitCode_0_100 51200 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_101 : FullRangeMatches Artifact.commitCode_0_101 51712 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_102 : FullRangeMatches Artifact.commitCode_0_102 52224 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_103 : FullRangeMatches Artifact.commitCode_0_103 52736 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_104 : FullRangeMatches Artifact.commitCode_0_104 53248 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_105 : FullRangeMatches Artifact.commitCode_0_105 53760 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_106 : FullRangeMatches Artifact.commitCode_0_106 54272 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_107 : FullRangeMatches Artifact.commitCode_0_107 54784 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_108 : FullRangeMatches Artifact.commitCode_0_108 55296 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_109 : FullRangeMatches Artifact.commitCode_0_109 55808 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_110 : FullRangeMatches Artifact.commitCode_0_110 56320 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_111 : FullRangeMatches Artifact.commitCode_0_111 56832 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_112 : FullRangeMatches Artifact.commitCode_0_112 57344 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_113 : FullRangeMatches Artifact.commitCode_0_113 57856 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_114 : FullRangeMatches Artifact.commitCode_0_114 58368 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_115 : FullRangeMatches Artifact.commitCode_0_115 58880 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_116 : FullRangeMatches Artifact.commitCode_0_116 59392 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_117 : FullRangeMatches Artifact.commitCode_0_117 59904 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_118 : FullRangeMatches Artifact.commitCode_0_118 60416 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_119 : FullRangeMatches Artifact.commitCode_0_119 60928 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_120 : FullRangeMatches Artifact.commitCode_0_120 61440 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_121 : FullRangeMatches Artifact.commitCode_0_121 61952 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_122 : FullRangeMatches Artifact.commitCode_0_122 62464 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_123 : FullRangeMatches Artifact.commitCode_0_123 62976 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_124 : FullRangeMatches Artifact.commitCode_0_124 63488 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_125 : FullRangeMatches Artifact.commitCode_0_125 64000 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_126 : FullRangeMatches Artifact.commitCode_0_126 64512 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_127 : FullRangeMatches Artifact.commitCode_0_127 65024 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_128 : FullRangeMatches Artifact.commitCode_0_128 65536 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_129 : FullRangeMatches Artifact.commitCode_0_129 66048 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_130 : FullRangeMatches Artifact.commitCode_0_130 66560 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_131 : FullRangeMatches Artifact.commitCode_0_131 67072 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_132 : FullRangeMatches Artifact.commitCode_0_132 67584 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_133 : FullRangeMatches Artifact.commitCode_0_133 68096 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_134 : FullRangeMatches Artifact.commitCode_0_134 68608 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_135 : FullRangeMatches Artifact.commitCode_0_135 69120 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_136 : FullRangeMatches Artifact.commitCode_0_136 69632 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_137 : FullRangeMatches Artifact.commitCode_0_137 70144 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_138 : FullRangeMatches Artifact.commitCode_0_138 70656 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_139 : FullRangeMatches Artifact.commitCode_0_139 71168 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_140 : FullRangeMatches Artifact.commitCode_0_140 71680 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_141 : FullRangeMatches Artifact.commitCode_0_141 72192 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_142 : FullRangeMatches Artifact.commitCode_0_142 72704 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_143 : FullRangeMatches Artifact.commitCode_0_143 73216 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_144 : FullRangeMatches Artifact.commitCode_0_144 73728 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_145 : FullRangeMatches Artifact.commitCode_0_145 74240 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_146 : FullRangeMatches Artifact.commitCode_0_146 74752 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_147 : FullRangeMatches Artifact.commitCode_0_147 75264 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_148 : FullRangeMatches Artifact.commitCode_0_148 75776 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_149 : FullRangeMatches Artifact.commitCode_0_149 76288 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_150 : FullRangeMatches Artifact.commitCode_0_150 76800 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_151 : FullRangeMatches Artifact.commitCode_0_151 77312 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_152 : FullRangeMatches Artifact.commitCode_0_152 77824 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_153 : FullRangeMatches Artifact.commitCode_0_153 78336 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_154 : FullRangeMatches Artifact.commitCode_0_154 78848 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_155 : FullRangeMatches Artifact.commitCode_0_155 79360 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_156 : FullRangeMatches Artifact.commitCode_0_156 79872 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_157 : FullRangeMatches Artifact.commitCode_0_157 80384 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_158 : FullRangeMatches Artifact.commitCode_0_158 80896 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_159 : FullRangeMatches Artifact.commitCode_0_159 81408 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_160 : FullRangeMatches Artifact.commitCode_0_160 81920 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_161 : FullRangeMatches Artifact.commitCode_0_161 82432 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_162 : FullRangeMatches Artifact.commitCode_0_162 82944 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_163 : FullRangeMatches Artifact.commitCode_0_163 83456 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_164 : FullRangeMatches Artifact.commitCode_0_164 83968 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_165 : FullRangeMatches Artifact.commitCode_0_165 84480 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_166 : FullRangeMatches Artifact.commitCode_0_166 84992 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_167 : FullRangeMatches Artifact.commitCode_0_167 85504 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_168 : FullRangeMatches Artifact.commitCode_0_168 86016 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_169 : FullRangeMatches Artifact.commitCode_0_169 86528 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_170 : FullRangeMatches Artifact.commitCode_0_170 87040 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_171 : FullRangeMatches Artifact.commitCode_0_171 87552 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_172 : FullRangeMatches Artifact.commitCode_0_172 88064 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_173 : FullRangeMatches Artifact.commitCode_0_173 88576 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_174 : FullRangeMatches Artifact.commitCode_0_174 89088 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_175 : FullRangeMatches Artifact.commitCode_0_175 89600 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_176 : FullRangeMatches Artifact.commitCode_0_176 90112 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_177 : FullRangeMatches Artifact.commitCode_0_177 90624 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_178 : FullRangeMatches Artifact.commitCode_0_178 91136 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_179 : FullRangeMatches Artifact.commitCode_0_179 91648 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_180 : FullRangeMatches Artifact.commitCode_0_180 92160 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_181 : FullRangeMatches Artifact.commitCode_0_181 92672 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_182 : FullRangeMatches Artifact.commitCode_0_182 93184 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_183 : FullRangeMatches Artifact.commitCode_0_183 93696 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_184 : FullRangeMatches Artifact.commitCode_0_184 94208 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_185 : FullRangeMatches Artifact.commitCode_0_185 94720 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_186 : FullRangeMatches Artifact.commitCode_0_186 95232 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_187 : FullRangeMatches Artifact.commitCode_0_187 95744 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_188 : FullRangeMatches Artifact.commitCode_0_188 96256 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_189 : FullRangeMatches Artifact.commitCode_0_189 96768 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_190 : FullRangeMatches Artifact.commitCode_0_190 97280 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_191 : FullRangeMatches Artifact.commitCode_0_191 97792 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_192 : FullRangeMatches Artifact.commitCode_0_192 98304 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_193 : FullRangeMatches Artifact.commitCode_0_193 98816 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_194 : FullRangeMatches Artifact.commitCode_0_194 99328 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_195 : FullRangeMatches Artifact.commitCode_0_195 99840 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_196 : FullRangeMatches Artifact.commitCode_0_196 100352 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_197 : FullRangeMatches Artifact.commitCode_0_197 100864 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_198 : FullRangeMatches Artifact.commitCode_0_198 101376 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_199 : FullRangeMatches Artifact.commitCode_0_199 101888 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_200 : FullRangeMatches Artifact.commitCode_0_200 102400 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_201 : FullRangeMatches Artifact.commitCode_0_201 102912 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_202 : FullRangeMatches Artifact.commitCode_0_202 103424 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_203 : FullRangeMatches Artifact.commitCode_0_203 103936 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_204 : FullRangeMatches Artifact.commitCode_0_204 104448 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_205 : FullRangeMatches Artifact.commitCode_0_205 104960 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_206 : FullRangeMatches Artifact.commitCode_0_206 105472 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_207 : FullRangeMatches Artifact.commitCode_0_207 105984 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_208 : FullRangeMatches Artifact.commitCode_0_208 106496 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_209 : FullRangeMatches Artifact.commitCode_0_209 107008 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_210 : FullRangeMatches Artifact.commitCode_0_210 107520 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_211 : FullRangeMatches Artifact.commitCode_0_211 108032 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_212 : FullRangeMatches Artifact.commitCode_0_212 108544 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_213 : FullRangeMatches Artifact.commitCode_0_213 109056 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_214 : FullRangeMatches Artifact.commitCode_0_214 109568 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_215 : FullRangeMatches Artifact.commitCode_0_215 110080 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_216 : FullRangeMatches Artifact.commitCode_0_216 110592 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_217 : FullRangeMatches Artifact.commitCode_0_217 111104 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_218 : FullRangeMatches Artifact.commitCode_0_218 111616 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_219 : FullRangeMatches Artifact.commitCode_0_219 112128 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_220 : FullRangeMatches Artifact.commitCode_0_220 112640 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_221 : FullRangeMatches Artifact.commitCode_0_221 113152 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_222 : FullRangeMatches Artifact.commitCode_0_222 113664 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_223 : FullRangeMatches Artifact.commitCode_0_223 114176 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_224 : FullRangeMatches Artifact.commitCode_0_224 114688 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_225 : FullRangeMatches Artifact.commitCode_0_225 115200 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_226 : FullRangeMatches Artifact.commitCode_0_226 115712 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_227 : FullRangeMatches Artifact.commitCode_0_227 116224 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_228 : FullRangeMatches Artifact.commitCode_0_228 116736 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_229 : FullRangeMatches Artifact.commitCode_0_229 117248 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_230 : FullRangeMatches Artifact.commitCode_0_230 117760 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_231 : FullRangeMatches Artifact.commitCode_0_231 118272 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_232 : FullRangeMatches Artifact.commitCode_0_232 118784 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_233 : FullRangeMatches Artifact.commitCode_0_233 119296 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_234 : FullRangeMatches Artifact.commitCode_0_234 119808 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_235 : FullRangeMatches Artifact.commitCode_0_235 120320 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_236 : FullRangeMatches Artifact.commitCode_0_236 120832 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_237 : FullRangeMatches Artifact.commitCode_0_237 121344 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_238 : FullRangeMatches Artifact.commitCode_0_238 121856 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_239 : FullRangeMatches Artifact.commitCode_0_239 122368 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_240 : FullRangeMatches Artifact.commitCode_0_240 122880 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_241 : FullRangeMatches Artifact.commitCode_0_241 123392 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_242 : FullRangeMatches Artifact.commitCode_0_242 123904 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_243 : FullRangeMatches Artifact.commitCode_0_243 124416 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_244 : FullRangeMatches Artifact.commitCode_0_244 124928 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_245 : FullRangeMatches Artifact.commitCode_0_245 125440 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_246 : FullRangeMatches Artifact.commitCode_0_246 125952 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_247 : FullRangeMatches Artifact.commitCode_0_247 126464 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_248 : FullRangeMatches Artifact.commitCode_0_248 126976 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_249 : FullRangeMatches Artifact.commitCode_0_249 127488 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_250 : FullRangeMatches Artifact.commitCode_0_250 128000 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_251 : FullRangeMatches Artifact.commitCode_0_251 128512 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_252 : FullRangeMatches Artifact.commitCode_0_252 129024 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_253 : FullRangeMatches Artifact.commitCode_0_253 129536 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_254 : FullRangeMatches Artifact.commitCode_0_254 130048 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_255 : FullRangeMatches Artifact.commitCode_0_255 130560 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_256 : FullRangeMatches Artifact.commitCode_0_256 131072 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_257 : FullRangeMatches Artifact.commitCode_0_257 131584 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_258 : FullRangeMatches Artifact.commitCode_0_258 132096 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_259 : FullRangeMatches Artifact.commitCode_0_259 132608 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_260 : FullRangeMatches Artifact.commitCode_0_260 133120 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_261 : FullRangeMatches Artifact.commitCode_0_261 133632 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_262 : FullRangeMatches Artifact.commitCode_0_262 134144 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_263 : FullRangeMatches Artifact.commitCode_0_263 134656 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_264 : FullRangeMatches Artifact.commitCode_0_264 135168 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_265 : FullRangeMatches Artifact.commitCode_0_265 135680 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_266 : FullRangeMatches Artifact.commitCode_0_266 136192 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_267 : FullRangeMatches Artifact.commitCode_0_267 136704 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_268 : FullRangeMatches Artifact.commitCode_0_268 137216 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_269 : FullRangeMatches Artifact.commitCode_0_269 137728 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_270 : FullRangeMatches Artifact.commitCode_0_270 138240 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_271 : FullRangeMatches Artifact.commitCode_0_271 138752 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_272 : FullRangeMatches Artifact.commitCode_0_272 139264 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_273 : FullRangeMatches Artifact.commitCode_0_273 139776 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_274 : FullRangeMatches Artifact.commitCode_0_274 140288 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_275 : FullRangeMatches Artifact.commitCode_0_275 140800 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_276 : FullRangeMatches Artifact.commitCode_0_276 141312 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_277 : FullRangeMatches Artifact.commitCode_0_277 141824 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_278 : FullRangeMatches Artifact.commitCode_0_278 142336 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_279 : FullRangeMatches Artifact.commitCode_0_279 142848 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_280 : FullRangeMatches Artifact.commitCode_0_280 143360 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_281 : FullRangeMatches Artifact.commitCode_0_281 143872 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_282 : FullRangeMatches Artifact.commitCode_0_282 144384 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_283 : FullRangeMatches Artifact.commitCode_0_283 144896 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_284 : FullRangeMatches Artifact.commitCode_0_284 145408 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_285 : FullRangeMatches Artifact.commitCode_0_285 145920 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_286 : FullRangeMatches Artifact.commitCode_0_286 146432 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_287 : FullRangeMatches Artifact.commitCode_0_287 146944 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_288 : FullRangeMatches Artifact.commitCode_0_288 147456 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_289 : FullRangeMatches Artifact.commitCode_0_289 147968 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_290 : FullRangeMatches Artifact.commitCode_0_290 148480 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_291 : FullRangeMatches Artifact.commitCode_0_291 148992 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_292 : FullRangeMatches Artifact.commitCode_0_292 149504 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_293 : FullRangeMatches Artifact.commitCode_0_293 150016 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_294 : FullRangeMatches Artifact.commitCode_0_294 150528 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_295 : FullRangeMatches Artifact.commitCode_0_295 151040 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_296 : FullRangeMatches Artifact.commitCode_0_296 151552 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_297 : FullRangeMatches Artifact.commitCode_0_297 152064 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_298 : FullRangeMatches Artifact.commitCode_0_298 152576 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_299 : FullRangeMatches Artifact.commitCode_0_299 153088 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_300 : FullRangeMatches Artifact.commitCode_0_300 153600 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_301 : FullRangeMatches Artifact.commitCode_0_301 154112 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_302 : FullRangeMatches Artifact.commitCode_0_302 154624 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_303 : FullRangeMatches Artifact.commitCode_0_303 155136 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_304 : FullRangeMatches Artifact.commitCode_0_304 155648 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_305 : FullRangeMatches Artifact.commitCode_0_305 156160 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_306 : FullRangeMatches Artifact.commitCode_0_306 156672 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_307 : FullRangeMatches Artifact.commitCode_0_307 157184 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_308 : FullRangeMatches Artifact.commitCode_0_308 157696 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_309 : FullRangeMatches Artifact.commitCode_0_309 158208 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_310 : FullRangeMatches Artifact.commitCode_0_310 158720 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_311 : FullRangeMatches Artifact.commitCode_0_311 159232 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_312 : FullRangeMatches Artifact.commitCode_0_312 159744 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_313 : FullRangeMatches Artifact.commitCode_0_313 160256 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_314 : FullRangeMatches Artifact.commitCode_0_314 160768 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_315 : FullRangeMatches Artifact.commitCode_0_315 161280 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_316 : FullRangeMatches Artifact.commitCode_0_316 161792 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_317 : FullRangeMatches Artifact.commitCode_0_317 162304 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_318 : FullRangeMatches Artifact.commitCode_0_318 162816 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_319 : FullRangeMatches Artifact.commitCode_0_319 163328 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_320 : FullRangeMatches Artifact.commitCode_0_320 163840 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_321 : FullRangeMatches Artifact.commitCode_0_321 164352 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_322 : FullRangeMatches Artifact.commitCode_0_322 164864 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_323 : FullRangeMatches Artifact.commitCode_0_323 165376 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_324 : FullRangeMatches Artifact.commitCode_0_324 165888 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_325 : FullRangeMatches Artifact.commitCode_0_325 166400 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_326 : FullRangeMatches Artifact.commitCode_0_326 166912 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_327 : FullRangeMatches Artifact.commitCode_0_327 167424 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_328 : FullRangeMatches Artifact.commitCode_0_328 167936 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_329 : FullRangeMatches Artifact.commitCode_0_329 168448 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_330 : FullRangeMatches Artifact.commitCode_0_330 168960 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_331 : FullRangeMatches Artifact.commitCode_0_331 169472 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_332 : FullRangeMatches Artifact.commitCode_0_332 169984 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_333 : FullRangeMatches Artifact.commitCode_0_333 170496 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_334 : FullRangeMatches Artifact.commitCode_0_334 171008 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_335 : FullRangeMatches Artifact.commitCode_0_335 171520 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_336 : FullRangeMatches Artifact.commitCode_0_336 172032 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_337 : FullRangeMatches Artifact.commitCode_0_337 172544 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_338 : FullRangeMatches Artifact.commitCode_0_338 173056 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_339 : FullRangeMatches Artifact.commitCode_0_339 173568 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_340 : FullRangeMatches Artifact.commitCode_0_340 174080 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_341 : FullRangeMatches Artifact.commitCode_0_341 174592 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_342 : FullRangeMatches Artifact.commitCode_0_342 175104 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_343 : FullRangeMatches Artifact.commitCode_0_343 175616 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_344 : FullRangeMatches Artifact.commitCode_0_344 176128 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_345 : FullRangeMatches Artifact.commitCode_0_345 176640 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_346 : FullRangeMatches Artifact.commitCode_0_346 177152 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_347 : FullRangeMatches Artifact.commitCode_0_347 177664 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_348 : FullRangeMatches Artifact.commitCode_0_348 178176 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_349 : FullRangeMatches Artifact.commitCode_0_349 178688 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_350 : FullRangeMatches Artifact.commitCode_0_350 179200 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_351 : FullRangeMatches Artifact.commitCode_0_351 179712 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_352 : FullRangeMatches Artifact.commitCode_0_352 180224 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_353 : FullRangeMatches Artifact.commitCode_0_353 180736 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_354 : FullRangeMatches Artifact.commitCode_0_354 181248 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_355 : FullRangeMatches Artifact.commitCode_0_355 181760 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_356 : FullRangeMatches Artifact.commitCode_0_356 182272 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_357 : FullRangeMatches Artifact.commitCode_0_357 182784 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_358 : FullRangeMatches Artifact.commitCode_0_358 183296 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_359 : FullRangeMatches Artifact.commitCode_0_359 183808 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_360 : FullRangeMatches Artifact.commitCode_0_360 184320 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_361 : FullRangeMatches Artifact.commitCode_0_361 184832 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_362 : FullRangeMatches Artifact.commitCode_0_362 185344 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_363 : FullRangeMatches Artifact.commitCode_0_363 185856 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_364 : FullRangeMatches Artifact.commitCode_0_364 186368 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_365 : FullRangeMatches Artifact.commitCode_0_365 186880 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_366 : FullRangeMatches Artifact.commitCode_0_366 187392 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_367 : FullRangeMatches Artifact.commitCode_0_367 187904 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_368 : FullRangeMatches Artifact.commitCode_0_368 188416 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_369 : FullRangeMatches Artifact.commitCode_0_369 188928 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_370 : FullRangeMatches Artifact.commitCode_0_370 189440 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_371 : FullRangeMatches Artifact.commitCode_0_371 189952 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_372 : FullRangeMatches Artifact.commitCode_0_372 190464 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_373 : FullRangeMatches Artifact.commitCode_0_373 190976 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_374 : FullRangeMatches Artifact.commitCode_0_374 191488 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_375 : FullRangeMatches Artifact.commitCode_0_375 192000 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_376 : FullRangeMatches Artifact.commitCode_0_376 192512 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_377 : FullRangeMatches Artifact.commitCode_0_377 193024 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_378 : FullRangeMatches Artifact.commitCode_0_378 193536 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_379 : FullRangeMatches Artifact.commitCode_0_379 194048 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_380 : FullRangeMatches Artifact.commitCode_0_380 194560 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_381 : FullRangeMatches Artifact.commitCode_0_381 195072 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_382 : FullRangeMatches Artifact.commitCode_0_382 195584 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_383 : FullRangeMatches Artifact.commitCode_0_383 196096 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_384 : FullRangeMatches Artifact.commitCode_0_384 196608 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_385 : FullRangeMatches Artifact.commitCode_0_385 197120 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_386 : FullRangeMatches Artifact.commitCode_0_386 197632 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_387 : FullRangeMatches Artifact.commitCode_0_387 198144 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_388 : FullRangeMatches Artifact.commitCode_0_388 198656 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_389 : FullRangeMatches Artifact.commitCode_0_389 199168 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_390 : FullRangeMatches Artifact.commitCode_0_390 199680 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_391 : FullRangeMatches Artifact.commitCode_0_391 200192 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_392 : FullRangeMatches Artifact.commitCode_0_392 200704 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_393 : FullRangeMatches Artifact.commitCode_0_393 201216 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_394 : FullRangeMatches Artifact.commitCode_0_394 201728 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_395 : FullRangeMatches Artifact.commitCode_0_395 202240 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_396 : FullRangeMatches Artifact.commitCode_0_396 202752 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_397 : FullRangeMatches Artifact.commitCode_0_397 203264 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_398 : FullRangeMatches Artifact.commitCode_0_398 203776 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_399 : FullRangeMatches Artifact.commitCode_0_399 204288 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_400 : FullRangeMatches Artifact.commitCode_0_400 204800 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_401 : FullRangeMatches Artifact.commitCode_0_401 205312 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_402 : FullRangeMatches Artifact.commitCode_0_402 205824 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_403 : FullRangeMatches Artifact.commitCode_0_403 206336 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_404 : FullRangeMatches Artifact.commitCode_0_404 206848 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_405 : FullRangeMatches Artifact.commitCode_0_405 207360 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_406 : FullRangeMatches Artifact.commitCode_0_406 207872 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_407 : FullRangeMatches Artifact.commitCode_0_407 208384 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_408 : FullRangeMatches Artifact.commitCode_0_408 208896 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_409 : FullRangeMatches Artifact.commitCode_0_409 209408 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_410 : FullRangeMatches Artifact.commitCode_0_410 209920 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_411 : FullRangeMatches Artifact.commitCode_0_411 210432 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_412 : FullRangeMatches Artifact.commitCode_0_412 210944 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_413 : FullRangeMatches Artifact.commitCode_0_413 211456 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_414 : FullRangeMatches Artifact.commitCode_0_414 211968 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_415 : FullRangeMatches Artifact.commitCode_0_415 212480 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_416 : FullRangeMatches Artifact.commitCode_0_416 212992 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_417 : FullRangeMatches Artifact.commitCode_0_417 213504 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_418 : FullRangeMatches Artifact.commitCode_0_418 214016 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_419 : FullRangeMatches Artifact.commitCode_0_419 214528 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_420 : FullRangeMatches Artifact.commitCode_0_420 215040 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_421 : FullRangeMatches Artifact.commitCode_0_421 215552 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_422 : FullRangeMatches Artifact.commitCode_0_422 216064 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_423 : FullRangeMatches Artifact.commitCode_0_423 216576 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_424 : FullRangeMatches Artifact.commitCode_0_424 217088 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_425 : FullRangeMatches Artifact.commitCode_0_425 217600 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_426 : FullRangeMatches Artifact.commitCode_0_426 218112 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_427 : FullRangeMatches Artifact.commitCode_0_427 218624 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_428 : FullRangeMatches Artifact.commitCode_0_428 219136 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_429 : FullRangeMatches Artifact.commitCode_0_429 219648 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_430 : FullRangeMatches Artifact.commitCode_0_430 220160 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_431 : FullRangeMatches Artifact.commitCode_0_431 220672 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_432 : FullRangeMatches Artifact.commitCode_0_432 221184 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_433 : FullRangeMatches Artifact.commitCode_0_433 221696 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_434 : FullRangeMatches Artifact.commitCode_0_434 222208 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_435 : FullRangeMatches Artifact.commitCode_0_435 222720 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_436 : FullRangeMatches Artifact.commitCode_0_436 223232 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_437 : FullRangeMatches Artifact.commitCode_0_437 223744 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_438 : FullRangeMatches Artifact.commitCode_0_438 224256 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_439 : FullRangeMatches Artifact.commitCode_0_439 224768 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_440 : FullRangeMatches Artifact.commitCode_0_440 225280 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_441 : FullRangeMatches Artifact.commitCode_0_441 225792 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_442 : FullRangeMatches Artifact.commitCode_0_442 226304 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_443 : FullRangeMatches Artifact.commitCode_0_443 226816 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_444 : FullRangeMatches Artifact.commitCode_0_444 227328 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_445 : FullRangeMatches Artifact.commitCode_0_445 227840 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_446 : FullRangeMatches Artifact.commitCode_0_446 228352 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_447 : FullRangeMatches Artifact.commitCode_0_447 228864 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_448 : FullRangeMatches Artifact.commitCode_0_448 229376 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_449 : FullRangeMatches Artifact.commitCode_0_449 229888 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_450 : FullRangeMatches Artifact.commitCode_0_450 230400 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_451 : FullRangeMatches Artifact.commitCode_0_451 230912 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_452 : FullRangeMatches Artifact.commitCode_0_452 231424 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_453 : FullRangeMatches Artifact.commitCode_0_453 231936 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_454 : FullRangeMatches Artifact.commitCode_0_454 232448 := by
  intro i lo hi
  have := i.isLt
  omega

private theorem full_window_455 : FullRangeMatches Artifact.commitCode_0_455 232960 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_456 : FullRangeMatches Artifact.commitCode_0_456 233472 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_457 : FullRangeMatches Artifact.commitCode_0_457 233984 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_458 : FullRangeMatches Artifact.commitCode_0_458 234496 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_459 : FullRangeMatches Artifact.commitCode_0_459 235008 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_460 : FullRangeMatches Artifact.commitCode_0_460 235520 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_461 : FullRangeMatches Artifact.commitCode_0_461 236032 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_462 : FullRangeMatches Artifact.commitCode_0_462 236544 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_463 : FullRangeMatches Artifact.commitCode_0_463 237056 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_464 : FullRangeMatches Artifact.commitCode_0_464 237568 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_465 : FullRangeMatches Artifact.commitCode_0_465 238080 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_466 : FullRangeMatches Artifact.commitCode_0_466 238592 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_467 : FullRangeMatches Artifact.commitCode_0_467 239104 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_468 : FullRangeMatches Artifact.commitCode_0_468 239616 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_469 : FullRangeMatches Artifact.commitCode_0_469 240128 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_470 : FullRangeMatches Artifact.commitCode_0_470 240640 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_471 : FullRangeMatches Artifact.commitCode_0_471 241152 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_472 : FullRangeMatches Artifact.commitCode_0_472 241664 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_473 : FullRangeMatches Artifact.commitCode_0_473 242176 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_474 : FullRangeMatches Artifact.commitCode_0_474 242688 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_475 : FullRangeMatches Artifact.commitCode_0_475 243200 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_476 : FullRangeMatches Artifact.commitCode_0_476 243712 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_477 : FullRangeMatches Artifact.commitCode_0_477 244224 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_478 : FullRangeMatches Artifact.commitCode_0_478 244736 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_479 : FullRangeMatches Artifact.commitCode_0_479 245248 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_480 : FullRangeMatches Artifact.commitCode_0_480 245760 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_481 : FullRangeMatches Artifact.commitCode_0_481 246272 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_482 : FullRangeMatches Artifact.commitCode_0_482 246784 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_483 : FullRangeMatches Artifact.commitCode_0_483 247296 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_484 : FullRangeMatches Artifact.commitCode_0_484 247808 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_485 : FullRangeMatches Artifact.commitCode_0_485 248320 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_486 : FullRangeMatches Artifact.commitCode_0_486 248832 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_487 : FullRangeMatches Artifact.commitCode_0_487 249344 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_488 : FullRangeMatches Artifact.commitCode_0_488 249856 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_489 : FullRangeMatches Artifact.commitCode_0_489 250368 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_490 : FullRangeMatches Artifact.commitCode_0_490 250880 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_491 : FullRangeMatches Artifact.commitCode_0_491 251392 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_492 : FullRangeMatches Artifact.commitCode_0_492 251904 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_493 : FullRangeMatches Artifact.commitCode_0_493 252416 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_494 : FullRangeMatches Artifact.commitCode_0_494 252928 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_495 : FullRangeMatches Artifact.commitCode_0_495 253440 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_496 : FullRangeMatches Artifact.commitCode_0_496 253952 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_497 : FullRangeMatches Artifact.commitCode_0_497 254464 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_498 : FullRangeMatches Artifact.commitCode_0_498 254976 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_499 : FullRangeMatches Artifact.commitCode_0_499 255488 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_500 : FullRangeMatches Artifact.commitCode_0_500 256000 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_501 : FullRangeMatches Artifact.commitCode_0_501 256512 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_502 : FullRangeMatches Artifact.commitCode_0_502 257024 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem full_window_503 : FullRangeMatches Artifact.commitCode_0_503 257536 := by
  unfold FullRangeMatches fullExpectedWord fullSetupWords fullTailWords fullLoopWord
  decide +kernel

private theorem parent_packed_matches : ParentRangeMatches Artifact.commitCode 0 := by
  exact (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_0 parent_window_1) (parent_range_join _ _ _ parent_window_2 parent_window_3)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_4 parent_window_5) (parent_range_join _ _ _ parent_window_6 parent_window_7))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_8 parent_window_9) (parent_range_join _ _ _ parent_window_10 parent_window_11)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_12 parent_window_13) (parent_range_join _ _ _ parent_window_14 parent_window_15)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_16 parent_window_17) (parent_range_join _ _ _ parent_window_18 parent_window_19)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_20 parent_window_21) (parent_range_join _ _ _ parent_window_22 parent_window_23))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_24 parent_window_25) (parent_range_join _ _ _ parent_window_26 parent_window_27)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_28 parent_window_29) (parent_range_join _ _ _ parent_window_30 parent_window_31))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_32 parent_window_33) (parent_range_join _ _ _ parent_window_34 parent_window_35)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_36 parent_window_37) (parent_range_join _ _ _ parent_window_38 parent_window_39))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_40 parent_window_41) (parent_range_join _ _ _ parent_window_42 parent_window_43)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_44 parent_window_45) (parent_range_join _ _ _ parent_window_46 parent_window_47)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_48 parent_window_49) (parent_range_join _ _ _ parent_window_50 parent_window_51)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_52 parent_window_53) (parent_range_join _ _ _ parent_window_54 parent_window_55))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_56 parent_window_57) (parent_range_join _ _ _ parent_window_58 parent_window_59)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_60 parent_window_61) (parent_range_join _ _ _ parent_window_62 parent_window_63)))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_64 parent_window_65) (parent_range_join _ _ _ parent_window_66 parent_window_67)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_68 parent_window_69) (parent_range_join _ _ _ parent_window_70 parent_window_71))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_72 parent_window_73) (parent_range_join _ _ _ parent_window_74 parent_window_75)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_76 parent_window_77) (parent_range_join _ _ _ parent_window_78 parent_window_79)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_80 parent_window_81) (parent_range_join _ _ _ parent_window_82 parent_window_83)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_84 parent_window_85) (parent_range_join _ _ _ parent_window_86 parent_window_87))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_88 parent_window_89) (parent_range_join _ _ _ parent_window_90 parent_window_91)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_92 parent_window_93) (parent_range_join _ _ _ parent_window_94 parent_window_95))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_96 parent_window_97) (parent_range_join _ _ _ parent_window_98 parent_window_99)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_100 parent_window_101) (parent_range_join _ _ _ parent_window_102 parent_window_103))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_104 parent_window_105) (parent_range_join _ _ _ parent_window_106 parent_window_107)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_108 parent_window_109) (parent_range_join _ _ _ parent_window_110 parent_window_111)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_112 parent_window_113) (parent_range_join _ _ _ parent_window_114 parent_window_115)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_116 parent_window_117) (parent_range_join _ _ _ parent_window_118 parent_window_119))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_120 parent_window_121) (parent_range_join _ _ _ parent_window_122 parent_window_123)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_124 parent_window_125) (parent_range_join _ _ _ parent_window_126 parent_window_127))))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_128 parent_window_129) (parent_range_join _ _ _ parent_window_130 parent_window_131)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_132 parent_window_133) (parent_range_join _ _ _ parent_window_134 parent_window_135))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_136 parent_window_137) (parent_range_join _ _ _ parent_window_138 parent_window_139)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_140 parent_window_141) (parent_range_join _ _ _ parent_window_142 parent_window_143)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_144 parent_window_145) (parent_range_join _ _ _ parent_window_146 parent_window_147)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_148 parent_window_149) (parent_range_join _ _ _ parent_window_150 parent_window_151))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_152 parent_window_153) (parent_range_join _ _ _ parent_window_154 parent_window_155)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_156 parent_window_157) (parent_range_join _ _ _ parent_window_158 parent_window_159))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_160 parent_window_161) (parent_range_join _ _ _ parent_window_162 parent_window_163)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_164 parent_window_165) (parent_range_join _ _ _ parent_window_166 parent_window_167))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_168 parent_window_169) (parent_range_join _ _ _ parent_window_170 parent_window_171)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_172 parent_window_173) (parent_range_join _ _ _ parent_window_174 parent_window_175)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_176 parent_window_177) (parent_range_join _ _ _ parent_window_178 parent_window_179)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_180 parent_window_181) (parent_range_join _ _ _ parent_window_182 parent_window_183))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_184 parent_window_185) (parent_range_join _ _ _ parent_window_186 parent_window_187)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_188 parent_window_189) (parent_range_join _ _ _ parent_window_190 parent_window_191)))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_192 parent_window_193) (parent_range_join _ _ _ parent_window_194 parent_window_195)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_196 parent_window_197) (parent_range_join _ _ _ parent_window_198 parent_window_199))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_200 parent_window_201) (parent_range_join _ _ _ parent_window_202 parent_window_203)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_204 parent_window_205) (parent_range_join _ _ _ parent_window_206 parent_window_207)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_208 parent_window_209) (parent_range_join _ _ _ parent_window_210 parent_window_211)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_212 parent_window_213) (parent_range_join _ _ _ parent_window_214 parent_window_215))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_216 parent_window_217) (parent_range_join _ _ _ parent_window_218 parent_window_219)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_220 parent_window_221) (parent_range_join _ _ _ parent_window_222 parent_window_223))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_224 parent_window_225) (parent_range_join _ _ _ parent_window_226 parent_window_227)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_228 parent_window_229) (parent_range_join _ _ _ parent_window_230 parent_window_231))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_232 parent_window_233) (parent_range_join _ _ _ parent_window_234 parent_window_235)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_236 parent_window_237) (parent_range_join _ _ _ parent_window_238 parent_window_239)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_240 parent_window_241) (parent_range_join _ _ _ parent_window_242 parent_window_243)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_244 parent_window_245) (parent_range_join _ _ _ parent_window_246 parent_window_247))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_248 parent_window_249) (parent_range_join _ _ _ parent_window_250 parent_window_251)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_252 parent_window_253) (parent_range_join _ _ _ parent_window_254 parent_window_255)))))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_256 parent_window_257) (parent_range_join _ _ _ parent_window_258 parent_window_259)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_260 parent_window_261) (parent_range_join _ _ _ parent_window_262 parent_window_263))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_264 parent_window_265) (parent_range_join _ _ _ parent_window_266 parent_window_267)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_268 parent_window_269) (parent_range_join _ _ _ parent_window_270 parent_window_271)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_272 parent_window_273) (parent_range_join _ _ _ parent_window_274 parent_window_275)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_276 parent_window_277) (parent_range_join _ _ _ parent_window_278 parent_window_279))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_280 parent_window_281) (parent_range_join _ _ _ parent_window_282 parent_window_283)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_284 parent_window_285) (parent_range_join _ _ _ parent_window_286 parent_window_287))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_288 parent_window_289) (parent_range_join _ _ _ parent_window_290 parent_window_291)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_292 parent_window_293) (parent_range_join _ _ _ parent_window_294 parent_window_295))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_296 parent_window_297) (parent_range_join _ _ _ parent_window_298 parent_window_299)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_300 parent_window_301) (parent_range_join _ _ _ parent_window_302 parent_window_303)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_304 parent_window_305) (parent_range_join _ _ _ parent_window_306 parent_window_307)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_308 parent_window_309) (parent_range_join _ _ _ parent_window_310 parent_window_311))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_312 parent_window_313) (parent_range_join _ _ _ parent_window_314 parent_window_315)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_316 parent_window_317) (parent_range_join _ _ _ parent_window_318 parent_window_319)))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_320 parent_window_321) (parent_range_join _ _ _ parent_window_322 parent_window_323)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_324 parent_window_325) (parent_range_join _ _ _ parent_window_326 parent_window_327))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_328 parent_window_329) (parent_range_join _ _ _ parent_window_330 parent_window_331)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_332 parent_window_333) (parent_range_join _ _ _ parent_window_334 parent_window_335)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_336 parent_window_337) (parent_range_join _ _ _ parent_window_338 parent_window_339)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_340 parent_window_341) (parent_range_join _ _ _ parent_window_342 parent_window_343))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_344 parent_window_345) (parent_range_join _ _ _ parent_window_346 parent_window_347)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_348 parent_window_349) (parent_range_join _ _ _ parent_window_350 parent_window_351))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_352 parent_window_353) (parent_range_join _ _ _ parent_window_354 parent_window_355)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_356 parent_window_357) (parent_range_join _ _ _ parent_window_358 parent_window_359))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_360 parent_window_361) (parent_range_join _ _ _ parent_window_362 parent_window_363)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_364 parent_window_365) (parent_range_join _ _ _ parent_window_366 parent_window_367)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_368 parent_window_369) (parent_range_join _ _ _ parent_window_370 parent_window_371)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_372 parent_window_373) (parent_range_join _ _ _ parent_window_374 parent_window_375))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_376 parent_window_377) (parent_range_join _ _ _ parent_window_378 parent_window_379)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_380 parent_window_381) (parent_range_join _ _ _ parent_window_382 parent_window_383))))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_384 parent_window_385) (parent_range_join _ _ _ parent_window_386 parent_window_387)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_388 parent_window_389) (parent_range_join _ _ _ parent_window_390 parent_window_391))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_392 parent_window_393) (parent_range_join _ _ _ parent_window_394 parent_window_395)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_396 parent_window_397) (parent_range_join _ _ _ parent_window_398 parent_window_399)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_400 parent_window_401) (parent_range_join _ _ _ parent_window_402 parent_window_403)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_404 parent_window_405) (parent_range_join _ _ _ parent_window_406 parent_window_407))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_408 parent_window_409) (parent_range_join _ _ _ parent_window_410 parent_window_411)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_412 parent_window_413) (parent_range_join _ _ _ parent_window_414 parent_window_415))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_416 parent_window_417) (parent_range_join _ _ _ parent_window_418 parent_window_419)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_420 parent_window_421) (parent_range_join _ _ _ parent_window_422 parent_window_423))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_424 parent_window_425) (parent_range_join _ _ _ parent_window_426 parent_window_427)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_428 parent_window_429) (parent_range_join _ _ _ parent_window_430 parent_window_431)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_432 parent_window_433) (parent_range_join _ _ _ parent_window_434 parent_window_435)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_436 parent_window_437) (parent_range_join _ _ _ parent_window_438 parent_window_439))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_440 parent_window_441) (parent_range_join _ _ _ parent_window_442 parent_window_443)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_444 parent_window_445) (parent_range_join _ _ _ parent_window_446 parent_window_447)))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_448 parent_window_449) (parent_range_join _ _ _ parent_window_450 parent_window_451)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_452 parent_window_453) (parent_range_join _ _ _ parent_window_454 parent_window_455))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_456 parent_window_457) (parent_range_join _ _ _ parent_window_458 parent_window_459)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_460 parent_window_461) (parent_range_join _ _ _ parent_window_462 parent_window_463))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_464 parent_window_465) (parent_range_join _ _ _ parent_window_466 parent_window_467)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_468 parent_window_469) (parent_range_join _ _ _ parent_window_470 parent_window_471))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_472 parent_window_473) (parent_range_join _ _ _ parent_window_474 parent_window_475)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_476 parent_window_477) (parent_range_join _ _ _ parent_window_478 parent_window_479))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_480 parent_window_481) (parent_range_join _ _ _ parent_window_482 parent_window_483)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_484 parent_window_485) (parent_range_join _ _ _ parent_window_486 parent_window_487)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_488 parent_window_489) (parent_range_join _ _ _ parent_window_490 parent_window_491)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_492 parent_window_493) (parent_range_join _ _ _ parent_window_494 parent_window_495))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_496 parent_window_497) (parent_range_join _ _ _ parent_window_498 parent_window_499)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_500 parent_window_501) (parent_range_join _ _ _ parent_window_502 parent_window_503)))))))))

private theorem full_packed_matches : FullRangeMatches Artifact.commitCode 0 := by
  exact (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_0 full_window_1) (full_range_join _ _ _ full_window_2 full_window_3)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_4 full_window_5) (full_range_join _ _ _ full_window_6 full_window_7))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_8 full_window_9) (full_range_join _ _ _ full_window_10 full_window_11)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_12 full_window_13) (full_range_join _ _ _ full_window_14 full_window_15)))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_16 full_window_17) (full_range_join _ _ _ full_window_18 full_window_19)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_20 full_window_21) (full_range_join _ _ _ full_window_22 full_window_23))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_24 full_window_25) (full_range_join _ _ _ full_window_26 full_window_27)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_28 full_window_29) (full_range_join _ _ _ full_window_30 full_window_31))))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_32 full_window_33) (full_range_join _ _ _ full_window_34 full_window_35)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_36 full_window_37) (full_range_join _ _ _ full_window_38 full_window_39))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_40 full_window_41) (full_range_join _ _ _ full_window_42 full_window_43)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_44 full_window_45) (full_range_join _ _ _ full_window_46 full_window_47)))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_48 full_window_49) (full_range_join _ _ _ full_window_50 full_window_51)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_52 full_window_53) (full_range_join _ _ _ full_window_54 full_window_55))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_56 full_window_57) (full_range_join _ _ _ full_window_58 full_window_59)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_60 full_window_61) (full_range_join _ _ _ full_window_62 full_window_63)))))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_64 full_window_65) (full_range_join _ _ _ full_window_66 full_window_67)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_68 full_window_69) (full_range_join _ _ _ full_window_70 full_window_71))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_72 full_window_73) (full_range_join _ _ _ full_window_74 full_window_75)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_76 full_window_77) (full_range_join _ _ _ full_window_78 full_window_79)))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_80 full_window_81) (full_range_join _ _ _ full_window_82 full_window_83)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_84 full_window_85) (full_range_join _ _ _ full_window_86 full_window_87))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_88 full_window_89) (full_range_join _ _ _ full_window_90 full_window_91)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_92 full_window_93) (full_range_join _ _ _ full_window_94 full_window_95))))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_96 full_window_97) (full_range_join _ _ _ full_window_98 full_window_99)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_100 full_window_101) (full_range_join _ _ _ full_window_102 full_window_103))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_104 full_window_105) (full_range_join _ _ _ full_window_106 full_window_107)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_108 full_window_109) (full_range_join _ _ _ full_window_110 full_window_111)))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_112 full_window_113) (full_range_join _ _ _ full_window_114 full_window_115)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_116 full_window_117) (full_range_join _ _ _ full_window_118 full_window_119))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_120 full_window_121) (full_range_join _ _ _ full_window_122 full_window_123)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_124 full_window_125) (full_range_join _ _ _ full_window_126 full_window_127))))))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_128 full_window_129) (full_range_join _ _ _ full_window_130 full_window_131)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_132 full_window_133) (full_range_join _ _ _ full_window_134 full_window_135))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_136 full_window_137) (full_range_join _ _ _ full_window_138 full_window_139)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_140 full_window_141) (full_range_join _ _ _ full_window_142 full_window_143)))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_144 full_window_145) (full_range_join _ _ _ full_window_146 full_window_147)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_148 full_window_149) (full_range_join _ _ _ full_window_150 full_window_151))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_152 full_window_153) (full_range_join _ _ _ full_window_154 full_window_155)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_156 full_window_157) (full_range_join _ _ _ full_window_158 full_window_159))))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_160 full_window_161) (full_range_join _ _ _ full_window_162 full_window_163)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_164 full_window_165) (full_range_join _ _ _ full_window_166 full_window_167))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_168 full_window_169) (full_range_join _ _ _ full_window_170 full_window_171)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_172 full_window_173) (full_range_join _ _ _ full_window_174 full_window_175)))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_176 full_window_177) (full_range_join _ _ _ full_window_178 full_window_179)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_180 full_window_181) (full_range_join _ _ _ full_window_182 full_window_183))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_184 full_window_185) (full_range_join _ _ _ full_window_186 full_window_187)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_188 full_window_189) (full_range_join _ _ _ full_window_190 full_window_191)))))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_192 full_window_193) (full_range_join _ _ _ full_window_194 full_window_195)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_196 full_window_197) (full_range_join _ _ _ full_window_198 full_window_199))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_200 full_window_201) (full_range_join _ _ _ full_window_202 full_window_203)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_204 full_window_205) (full_range_join _ _ _ full_window_206 full_window_207)))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_208 full_window_209) (full_range_join _ _ _ full_window_210 full_window_211)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_212 full_window_213) (full_range_join _ _ _ full_window_214 full_window_215))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_216 full_window_217) (full_range_join _ _ _ full_window_218 full_window_219)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_220 full_window_221) (full_range_join _ _ _ full_window_222 full_window_223))))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_224 full_window_225) (full_range_join _ _ _ full_window_226 full_window_227)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_228 full_window_229) (full_range_join _ _ _ full_window_230 full_window_231))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_232 full_window_233) (full_range_join _ _ _ full_window_234 full_window_235)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_236 full_window_237) (full_range_join _ _ _ full_window_238 full_window_239)))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_240 full_window_241) (full_range_join _ _ _ full_window_242 full_window_243)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_244 full_window_245) (full_range_join _ _ _ full_window_246 full_window_247))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_248 full_window_249) (full_range_join _ _ _ full_window_250 full_window_251)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_252 full_window_253) (full_range_join _ _ _ full_window_254 full_window_255)))))))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_256 full_window_257) (full_range_join _ _ _ full_window_258 full_window_259)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_260 full_window_261) (full_range_join _ _ _ full_window_262 full_window_263))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_264 full_window_265) (full_range_join _ _ _ full_window_266 full_window_267)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_268 full_window_269) (full_range_join _ _ _ full_window_270 full_window_271)))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_272 full_window_273) (full_range_join _ _ _ full_window_274 full_window_275)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_276 full_window_277) (full_range_join _ _ _ full_window_278 full_window_279))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_280 full_window_281) (full_range_join _ _ _ full_window_282 full_window_283)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_284 full_window_285) (full_range_join _ _ _ full_window_286 full_window_287))))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_288 full_window_289) (full_range_join _ _ _ full_window_290 full_window_291)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_292 full_window_293) (full_range_join _ _ _ full_window_294 full_window_295))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_296 full_window_297) (full_range_join _ _ _ full_window_298 full_window_299)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_300 full_window_301) (full_range_join _ _ _ full_window_302 full_window_303)))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_304 full_window_305) (full_range_join _ _ _ full_window_306 full_window_307)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_308 full_window_309) (full_range_join _ _ _ full_window_310 full_window_311))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_312 full_window_313) (full_range_join _ _ _ full_window_314 full_window_315)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_316 full_window_317) (full_range_join _ _ _ full_window_318 full_window_319)))))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_320 full_window_321) (full_range_join _ _ _ full_window_322 full_window_323)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_324 full_window_325) (full_range_join _ _ _ full_window_326 full_window_327))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_328 full_window_329) (full_range_join _ _ _ full_window_330 full_window_331)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_332 full_window_333) (full_range_join _ _ _ full_window_334 full_window_335)))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_336 full_window_337) (full_range_join _ _ _ full_window_338 full_window_339)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_340 full_window_341) (full_range_join _ _ _ full_window_342 full_window_343))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_344 full_window_345) (full_range_join _ _ _ full_window_346 full_window_347)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_348 full_window_349) (full_range_join _ _ _ full_window_350 full_window_351))))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_352 full_window_353) (full_range_join _ _ _ full_window_354 full_window_355)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_356 full_window_357) (full_range_join _ _ _ full_window_358 full_window_359))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_360 full_window_361) (full_range_join _ _ _ full_window_362 full_window_363)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_364 full_window_365) (full_range_join _ _ _ full_window_366 full_window_367)))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_368 full_window_369) (full_range_join _ _ _ full_window_370 full_window_371)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_372 full_window_373) (full_range_join _ _ _ full_window_374 full_window_375))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_376 full_window_377) (full_range_join _ _ _ full_window_378 full_window_379)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_380 full_window_381) (full_range_join _ _ _ full_window_382 full_window_383))))))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_384 full_window_385) (full_range_join _ _ _ full_window_386 full_window_387)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_388 full_window_389) (full_range_join _ _ _ full_window_390 full_window_391))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_392 full_window_393) (full_range_join _ _ _ full_window_394 full_window_395)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_396 full_window_397) (full_range_join _ _ _ full_window_398 full_window_399)))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_400 full_window_401) (full_range_join _ _ _ full_window_402 full_window_403)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_404 full_window_405) (full_range_join _ _ _ full_window_406 full_window_407))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_408 full_window_409) (full_range_join _ _ _ full_window_410 full_window_411)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_412 full_window_413) (full_range_join _ _ _ full_window_414 full_window_415))))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_416 full_window_417) (full_range_join _ _ _ full_window_418 full_window_419)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_420 full_window_421) (full_range_join _ _ _ full_window_422 full_window_423))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_424 full_window_425) (full_range_join _ _ _ full_window_426 full_window_427)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_428 full_window_429) (full_range_join _ _ _ full_window_430 full_window_431)))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_432 full_window_433) (full_range_join _ _ _ full_window_434 full_window_435)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_436 full_window_437) (full_range_join _ _ _ full_window_438 full_window_439))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_440 full_window_441) (full_range_join _ _ _ full_window_442 full_window_443)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_444 full_window_445) (full_range_join _ _ _ full_window_446 full_window_447)))))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_448 full_window_449) (full_range_join _ _ _ full_window_450 full_window_451)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_452 full_window_453) (full_range_join _ _ _ full_window_454 full_window_455))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_456 full_window_457) (full_range_join _ _ _ full_window_458 full_window_459)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_460 full_window_461) (full_range_join _ _ _ full_window_462 full_window_463))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_464 full_window_465) (full_range_join _ _ _ full_window_466 full_window_467)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_468 full_window_469) (full_range_join _ _ _ full_window_470 full_window_471))))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_472 full_window_473) (full_range_join _ _ _ full_window_474 full_window_475)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_476 full_window_477) (full_range_join _ _ _ full_window_478 full_window_479))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_480 full_window_481) (full_range_join _ _ _ full_window_482 full_window_483)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_484 full_window_485) (full_range_join _ _ _ full_window_486 full_window_487)))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_488 full_window_489) (full_range_join _ _ _ full_window_490 full_window_491)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_492 full_window_493) (full_range_join _ _ _ full_window_494 full_window_495))) (full_range_join _ _ _ (full_range_join _ _ _ (full_range_join _ _ _ full_window_496 full_window_497) (full_range_join _ _ _ full_window_498 full_window_499)) (full_range_join _ _ _ (full_range_join _ _ _ full_window_500 full_window_501) (full_range_join _ _ _ full_window_502 full_window_503)))))))))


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
  have inPacked : index<257912 := by omega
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

theorem full_index_fetch (state : MachineState) (index : Nat)
    (point : state.pc=BitVec.ofNat 64 (4096+4*index))
    (lower : (233325 : Nat) ≤ index) (upper : index < 257912) :
    fetch packedWideCommitImage state=decodeInstruction (fullExpectedWord index) := by
  have pc : state.pc.toNat=4096+4*index := by
    rw [point,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have packed := full_packed_matches ⟨index,upper⟩
    (by simpa only [Nat.zero_add,Fin.val_mk] using lower)
    (by simpa only [Nat.zero_add,Fin.val_mk] using upper)
  have word : packedWideCommitImage.code.getD index 0 = fullExpectedWord index := by
    rw [wide_commit_code,ArtifactEncoding.getD_decode _ _ _ upper]
    simpa only [Nat.zero_add] using packed
  have inside : index<packedWideCommitImage.code.length := by
    rw [wide_commit_code,ArtifactEncoding.length_decode]
    exact upper
  have atIndex : packedWideCommitImage.code[index]? = some (fullExpectedWord index) := by
    rw [List.getElem?_eq_getElem inside,←List.getD_eq_getElem _ _ inside,word]
  rw [fetch,pc,if_pos (by omega),
    show (4096+4*index-4096)/4=index by omega,atIndex]

end TwoPermutationPrototype.RV64
