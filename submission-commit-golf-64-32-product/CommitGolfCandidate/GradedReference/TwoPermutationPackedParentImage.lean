import CommitGolfCandidate.GradedReference.TwoPermutationWideParents
import CommitGolfCandidate.GradedReference.Image
import CommitGolfCandidate.GradedReference.TwoPermutationPackedParentControl
import CommitGolfCandidate.GradedReference.TwoPermutationCommitRun
import CommitGolfCandidate.GradedReference.C3PParents

namespace GradedTwoPermutation.RV64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private def fullWord (index : Nat) : BitVec 32 :=
  if index%3=0 then 0x73 else if index%3=1 then 0xe7050513 else 0xfe060613

private def packedWord (index : Nat) : BitVec 32 :=
  if index%4=0 then 0x73 else if index%4=1 then 0x00061f23 else if index%4=2 then 0xfc050513 else 0xfe060613

private def rootWords : List (BitVec 32) :=
  [0x0204bf83,0x01f43023,0x0284bf83,0x01f43423,0x0304bf83,0x01f43823,0x0384bf83,0x01f43c23,0x00100293,0x00000513,0x00000073]

private def expectedWord (i : Nat) : BitVec 32 :=
  if 53371 ≤ i ∧ i < 151675 then fullWord (i-53371)
  else if 151678 ≤ i ∧ i < 262058 then packedWord (i-151678)
  else if i = 53369 then 0x10000937
  else if i = 53370 then 0x00890933
  else if i = 151675 then 0x01260463
  else if i = 151676 then 0xffd9f06f
  else if i = 151677 then 0xe616b06f
  else if i = 262058 then 0x00960463
  else if i = 262059 then 0xb4c9406f
  else rootWords.getD (i-262060) 0

private def ParentRangeMatches {count : Nat} (packed : ArtifactEncoding.Packed count)
    (offset : Nat) : Prop :=
  ∀ i : Fin count, (53369≤offset+i.val ∧ offset+i.val<151678 ∨ 262060≤offset+i.val) → offset+i.val<262071 →
    packed.get 32 i=expectedWord (offset+i.val)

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

private theorem parent_range_before {count : Nat} (packed : ArtifactEncoding.Packed count)
    (offset : Nat) (last : offset+count ≤ 53369) : ParentRangeMatches packed offset := by
  intro i lower _
  have := i.isLt
  omega

private theorem full_window (packed : ArtifactEncoding.Packed 512) (offset phase : Nat)
    (alignment : (offset-53371)%3=phase%3)
    (inside : 53371≤offset) (ends : offset+512≤151675)
    (decode : ∀ i : Fin 512, packed.get 32 i=fullWord (phase+i.val)) :
    ParentRangeMatches packed offset := by
  intro i _ _
  have before := i.isLt
  rw [expectedWord,ite_eq_left (by omega),decode]
  simp only [fullWord]
  have same : (phase+i.val)%3=(offset+i.val-53371)%3 := by omega
  rw [same]

private theorem full_periodic_2 (i : Fin 512) :
    GradedReferenceImage.commitCode_0_105.get 32 i=fullWord (2+i.val) := by
  fin_cases i <;> rfl

private theorem full_periodic_1 (i : Fin 512) :
    GradedReferenceImage.commitCode_0_106.get 32 i=fullWord (1+i.val) := by
  fin_cases i <;> rfl

private theorem full_periodic_0 (i : Fin 512) :
    GradedReferenceImage.commitCode_0_107.get 32 i=fullWord (0+i.val) := by
  fin_cases i <;> rfl

/-- This portion of the image is available for the 4,096-pair leaf block. -/
private theorem parent_range_leaf_block {count : Nat} (packed : ArtifactEncoding.Packed count)
    (offset : Nat) (lower : 151678 ≤ offset) (upper : offset + count ≤ 262060) :
    ParentRangeMatches packed offset := by
  intro i live _
  have := i.isLt
  omega

private theorem parent_window_104 : ParentRangeMatches GradedReferenceImage.commitCode_0_104 53248 := by
  unfold ParentRangeMatches expectedWord fullWord packedWord rootWords
  decide +kernel

private theorem parent_window_105 : ParentRangeMatches GradedReferenceImage.commitCode_0_105 53760 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_106 : ParentRangeMatches GradedReferenceImage.commitCode_0_106 54272 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_107 : ParentRangeMatches GradedReferenceImage.commitCode_0_107 54784 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_108 : ParentRangeMatches GradedReferenceImage.commitCode_0_108 55296 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_109 : ParentRangeMatches GradedReferenceImage.commitCode_0_109 55808 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_110 : ParentRangeMatches GradedReferenceImage.commitCode_0_110 56320 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_111 : ParentRangeMatches GradedReferenceImage.commitCode_0_111 56832 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_112 : ParentRangeMatches GradedReferenceImage.commitCode_0_112 57344 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_113 : ParentRangeMatches GradedReferenceImage.commitCode_0_113 57856 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_114 : ParentRangeMatches GradedReferenceImage.commitCode_0_114 58368 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_115 : ParentRangeMatches GradedReferenceImage.commitCode_0_115 58880 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_116 : ParentRangeMatches GradedReferenceImage.commitCode_0_116 59392 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_117 : ParentRangeMatches GradedReferenceImage.commitCode_0_117 59904 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_118 : ParentRangeMatches GradedReferenceImage.commitCode_0_118 60416 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_119 : ParentRangeMatches GradedReferenceImage.commitCode_0_119 60928 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_120 : ParentRangeMatches GradedReferenceImage.commitCode_0_120 61440 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_121 : ParentRangeMatches GradedReferenceImage.commitCode_0_121 61952 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_122 : ParentRangeMatches GradedReferenceImage.commitCode_0_122 62464 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_123 : ParentRangeMatches GradedReferenceImage.commitCode_0_123 62976 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_124 : ParentRangeMatches GradedReferenceImage.commitCode_0_124 63488 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_125 : ParentRangeMatches GradedReferenceImage.commitCode_0_125 64000 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_126 : ParentRangeMatches GradedReferenceImage.commitCode_0_126 64512 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_127 : ParentRangeMatches GradedReferenceImage.commitCode_0_127 65024 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_128 : ParentRangeMatches GradedReferenceImage.commitCode_0_128 65536 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_129 : ParentRangeMatches GradedReferenceImage.commitCode_0_129 66048 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_130 : ParentRangeMatches GradedReferenceImage.commitCode_0_130 66560 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_131 : ParentRangeMatches GradedReferenceImage.commitCode_0_131 67072 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_132 : ParentRangeMatches GradedReferenceImage.commitCode_0_132 67584 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_133 : ParentRangeMatches GradedReferenceImage.commitCode_0_133 68096 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_134 : ParentRangeMatches GradedReferenceImage.commitCode_0_134 68608 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_135 : ParentRangeMatches GradedReferenceImage.commitCode_0_135 69120 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_136 : ParentRangeMatches GradedReferenceImage.commitCode_0_136 69632 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_137 : ParentRangeMatches GradedReferenceImage.commitCode_0_137 70144 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_138 : ParentRangeMatches GradedReferenceImage.commitCode_0_138 70656 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_139 : ParentRangeMatches GradedReferenceImage.commitCode_0_139 71168 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_140 : ParentRangeMatches GradedReferenceImage.commitCode_0_140 71680 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_141 : ParentRangeMatches GradedReferenceImage.commitCode_0_141 72192 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_142 : ParentRangeMatches GradedReferenceImage.commitCode_0_142 72704 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_143 : ParentRangeMatches GradedReferenceImage.commitCode_0_143 73216 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_144 : ParentRangeMatches GradedReferenceImage.commitCode_0_144 73728 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_145 : ParentRangeMatches GradedReferenceImage.commitCode_0_145 74240 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_146 : ParentRangeMatches GradedReferenceImage.commitCode_0_146 74752 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_147 : ParentRangeMatches GradedReferenceImage.commitCode_0_147 75264 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_148 : ParentRangeMatches GradedReferenceImage.commitCode_0_148 75776 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_149 : ParentRangeMatches GradedReferenceImage.commitCode_0_149 76288 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_150 : ParentRangeMatches GradedReferenceImage.commitCode_0_150 76800 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_151 : ParentRangeMatches GradedReferenceImage.commitCode_0_151 77312 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_152 : ParentRangeMatches GradedReferenceImage.commitCode_0_152 77824 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_153 : ParentRangeMatches GradedReferenceImage.commitCode_0_153 78336 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_154 : ParentRangeMatches GradedReferenceImage.commitCode_0_154 78848 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_155 : ParentRangeMatches GradedReferenceImage.commitCode_0_155 79360 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_156 : ParentRangeMatches GradedReferenceImage.commitCode_0_156 79872 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_157 : ParentRangeMatches GradedReferenceImage.commitCode_0_157 80384 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_158 : ParentRangeMatches GradedReferenceImage.commitCode_0_158 80896 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_159 : ParentRangeMatches GradedReferenceImage.commitCode_0_159 81408 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_160 : ParentRangeMatches GradedReferenceImage.commitCode_0_160 81920 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_161 : ParentRangeMatches GradedReferenceImage.commitCode_0_161 82432 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_162 : ParentRangeMatches GradedReferenceImage.commitCode_0_162 82944 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_163 : ParentRangeMatches GradedReferenceImage.commitCode_0_163 83456 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_164 : ParentRangeMatches GradedReferenceImage.commitCode_0_164 83968 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_165 : ParentRangeMatches GradedReferenceImage.commitCode_0_165 84480 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_166 : ParentRangeMatches GradedReferenceImage.commitCode_0_166 84992 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_167 : ParentRangeMatches GradedReferenceImage.commitCode_0_167 85504 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_168 : ParentRangeMatches GradedReferenceImage.commitCode_0_168 86016 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_169 : ParentRangeMatches GradedReferenceImage.commitCode_0_169 86528 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_170 : ParentRangeMatches GradedReferenceImage.commitCode_0_170 87040 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_171 : ParentRangeMatches GradedReferenceImage.commitCode_0_171 87552 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_172 : ParentRangeMatches GradedReferenceImage.commitCode_0_172 88064 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_173 : ParentRangeMatches GradedReferenceImage.commitCode_0_173 88576 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_174 : ParentRangeMatches GradedReferenceImage.commitCode_0_174 89088 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_175 : ParentRangeMatches GradedReferenceImage.commitCode_0_175 89600 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_176 : ParentRangeMatches GradedReferenceImage.commitCode_0_176 90112 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_177 : ParentRangeMatches GradedReferenceImage.commitCode_0_177 90624 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_178 : ParentRangeMatches GradedReferenceImage.commitCode_0_178 91136 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_179 : ParentRangeMatches GradedReferenceImage.commitCode_0_179 91648 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_180 : ParentRangeMatches GradedReferenceImage.commitCode_0_180 92160 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_181 : ParentRangeMatches GradedReferenceImage.commitCode_0_181 92672 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_182 : ParentRangeMatches GradedReferenceImage.commitCode_0_182 93184 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_183 : ParentRangeMatches GradedReferenceImage.commitCode_0_183 93696 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_184 : ParentRangeMatches GradedReferenceImage.commitCode_0_184 94208 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_185 : ParentRangeMatches GradedReferenceImage.commitCode_0_185 94720 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_186 : ParentRangeMatches GradedReferenceImage.commitCode_0_186 95232 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_187 : ParentRangeMatches GradedReferenceImage.commitCode_0_187 95744 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_188 : ParentRangeMatches GradedReferenceImage.commitCode_0_188 96256 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_189 : ParentRangeMatches GradedReferenceImage.commitCode_0_189 96768 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_190 : ParentRangeMatches GradedReferenceImage.commitCode_0_190 97280 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_191 : ParentRangeMatches GradedReferenceImage.commitCode_0_191 97792 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_192 : ParentRangeMatches GradedReferenceImage.commitCode_0_192 98304 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_193 : ParentRangeMatches GradedReferenceImage.commitCode_0_193 98816 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_194 : ParentRangeMatches GradedReferenceImage.commitCode_0_194 99328 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_195 : ParentRangeMatches GradedReferenceImage.commitCode_0_195 99840 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_196 : ParentRangeMatches GradedReferenceImage.commitCode_0_196 100352 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_197 : ParentRangeMatches GradedReferenceImage.commitCode_0_197 100864 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_198 : ParentRangeMatches GradedReferenceImage.commitCode_0_198 101376 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_199 : ParentRangeMatches GradedReferenceImage.commitCode_0_199 101888 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_200 : ParentRangeMatches GradedReferenceImage.commitCode_0_200 102400 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_201 : ParentRangeMatches GradedReferenceImage.commitCode_0_201 102912 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_202 : ParentRangeMatches GradedReferenceImage.commitCode_0_202 103424 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_203 : ParentRangeMatches GradedReferenceImage.commitCode_0_203 103936 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_204 : ParentRangeMatches GradedReferenceImage.commitCode_0_204 104448 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_205 : ParentRangeMatches GradedReferenceImage.commitCode_0_205 104960 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_206 : ParentRangeMatches GradedReferenceImage.commitCode_0_206 105472 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_207 : ParentRangeMatches GradedReferenceImage.commitCode_0_207 105984 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_208 : ParentRangeMatches GradedReferenceImage.commitCode_0_208 106496 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_209 : ParentRangeMatches GradedReferenceImage.commitCode_0_209 107008 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_210 : ParentRangeMatches GradedReferenceImage.commitCode_0_210 107520 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_211 : ParentRangeMatches GradedReferenceImage.commitCode_0_211 108032 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_212 : ParentRangeMatches GradedReferenceImage.commitCode_0_212 108544 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_213 : ParentRangeMatches GradedReferenceImage.commitCode_0_213 109056 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_214 : ParentRangeMatches GradedReferenceImage.commitCode_0_214 109568 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_215 : ParentRangeMatches GradedReferenceImage.commitCode_0_215 110080 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_216 : ParentRangeMatches GradedReferenceImage.commitCode_0_216 110592 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_217 : ParentRangeMatches GradedReferenceImage.commitCode_0_217 111104 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_218 : ParentRangeMatches GradedReferenceImage.commitCode_0_218 111616 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_219 : ParentRangeMatches GradedReferenceImage.commitCode_0_219 112128 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_220 : ParentRangeMatches GradedReferenceImage.commitCode_0_220 112640 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_221 : ParentRangeMatches GradedReferenceImage.commitCode_0_221 113152 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_222 : ParentRangeMatches GradedReferenceImage.commitCode_0_222 113664 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_223 : ParentRangeMatches GradedReferenceImage.commitCode_0_223 114176 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_224 : ParentRangeMatches GradedReferenceImage.commitCode_0_224 114688 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_225 : ParentRangeMatches GradedReferenceImage.commitCode_0_225 115200 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_226 : ParentRangeMatches GradedReferenceImage.commitCode_0_226 115712 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_227 : ParentRangeMatches GradedReferenceImage.commitCode_0_227 116224 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_228 : ParentRangeMatches GradedReferenceImage.commitCode_0_228 116736 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_229 : ParentRangeMatches GradedReferenceImage.commitCode_0_229 117248 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_230 : ParentRangeMatches GradedReferenceImage.commitCode_0_230 117760 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_231 : ParentRangeMatches GradedReferenceImage.commitCode_0_231 118272 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_232 : ParentRangeMatches GradedReferenceImage.commitCode_0_232 118784 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_233 : ParentRangeMatches GradedReferenceImage.commitCode_0_233 119296 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_234 : ParentRangeMatches GradedReferenceImage.commitCode_0_234 119808 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_235 : ParentRangeMatches GradedReferenceImage.commitCode_0_235 120320 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_236 : ParentRangeMatches GradedReferenceImage.commitCode_0_236 120832 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_237 : ParentRangeMatches GradedReferenceImage.commitCode_0_237 121344 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_238 : ParentRangeMatches GradedReferenceImage.commitCode_0_238 121856 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_239 : ParentRangeMatches GradedReferenceImage.commitCode_0_239 122368 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_240 : ParentRangeMatches GradedReferenceImage.commitCode_0_240 122880 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_241 : ParentRangeMatches GradedReferenceImage.commitCode_0_241 123392 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_242 : ParentRangeMatches GradedReferenceImage.commitCode_0_242 123904 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_243 : ParentRangeMatches GradedReferenceImage.commitCode_0_243 124416 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_244 : ParentRangeMatches GradedReferenceImage.commitCode_0_244 124928 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_245 : ParentRangeMatches GradedReferenceImage.commitCode_0_245 125440 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_246 : ParentRangeMatches GradedReferenceImage.commitCode_0_246 125952 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_247 : ParentRangeMatches GradedReferenceImage.commitCode_0_247 126464 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_248 : ParentRangeMatches GradedReferenceImage.commitCode_0_248 126976 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_249 : ParentRangeMatches GradedReferenceImage.commitCode_0_249 127488 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_250 : ParentRangeMatches GradedReferenceImage.commitCode_0_250 128000 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_251 : ParentRangeMatches GradedReferenceImage.commitCode_0_251 128512 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_252 : ParentRangeMatches GradedReferenceImage.commitCode_0_252 129024 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_253 : ParentRangeMatches GradedReferenceImage.commitCode_0_253 129536 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_254 : ParentRangeMatches GradedReferenceImage.commitCode_0_254 130048 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_255 : ParentRangeMatches GradedReferenceImage.commitCode_0_255 130560 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_256 : ParentRangeMatches GradedReferenceImage.commitCode_0_256 131072 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_257 : ParentRangeMatches GradedReferenceImage.commitCode_0_257 131584 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_258 : ParentRangeMatches GradedReferenceImage.commitCode_0_258 132096 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_259 : ParentRangeMatches GradedReferenceImage.commitCode_0_259 132608 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_260 : ParentRangeMatches GradedReferenceImage.commitCode_0_260 133120 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_261 : ParentRangeMatches GradedReferenceImage.commitCode_0_261 133632 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_262 : ParentRangeMatches GradedReferenceImage.commitCode_0_262 134144 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_263 : ParentRangeMatches GradedReferenceImage.commitCode_0_263 134656 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_264 : ParentRangeMatches GradedReferenceImage.commitCode_0_264 135168 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_265 : ParentRangeMatches GradedReferenceImage.commitCode_0_265 135680 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_266 : ParentRangeMatches GradedReferenceImage.commitCode_0_266 136192 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_267 : ParentRangeMatches GradedReferenceImage.commitCode_0_267 136704 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_268 : ParentRangeMatches GradedReferenceImage.commitCode_0_268 137216 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_269 : ParentRangeMatches GradedReferenceImage.commitCode_0_269 137728 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_270 : ParentRangeMatches GradedReferenceImage.commitCode_0_270 138240 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_271 : ParentRangeMatches GradedReferenceImage.commitCode_0_271 138752 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_272 : ParentRangeMatches GradedReferenceImage.commitCode_0_272 139264 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_273 : ParentRangeMatches GradedReferenceImage.commitCode_0_273 139776 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_274 : ParentRangeMatches GradedReferenceImage.commitCode_0_274 140288 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_275 : ParentRangeMatches GradedReferenceImage.commitCode_0_275 140800 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_276 : ParentRangeMatches GradedReferenceImage.commitCode_0_276 141312 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_277 : ParentRangeMatches GradedReferenceImage.commitCode_0_277 141824 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_278 : ParentRangeMatches GradedReferenceImage.commitCode_0_278 142336 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_279 : ParentRangeMatches GradedReferenceImage.commitCode_0_279 142848 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_280 : ParentRangeMatches GradedReferenceImage.commitCode_0_280 143360 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_281 : ParentRangeMatches GradedReferenceImage.commitCode_0_281 143872 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_282 : ParentRangeMatches GradedReferenceImage.commitCode_0_282 144384 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_283 : ParentRangeMatches GradedReferenceImage.commitCode_0_283 144896 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_284 : ParentRangeMatches GradedReferenceImage.commitCode_0_284 145408 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_285 : ParentRangeMatches GradedReferenceImage.commitCode_0_285 145920 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_286 : ParentRangeMatches GradedReferenceImage.commitCode_0_286 146432 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_287 : ParentRangeMatches GradedReferenceImage.commitCode_0_287 146944 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_288 : ParentRangeMatches GradedReferenceImage.commitCode_0_288 147456 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_289 : ParentRangeMatches GradedReferenceImage.commitCode_0_289 147968 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_290 : ParentRangeMatches GradedReferenceImage.commitCode_0_290 148480 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_291 : ParentRangeMatches GradedReferenceImage.commitCode_0_291 148992 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_292 : ParentRangeMatches GradedReferenceImage.commitCode_0_292 149504 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_293 : ParentRangeMatches GradedReferenceImage.commitCode_0_293 150016 := by
  exact full_window _ _ 0 (by decide) (by decide) (by decide) full_periodic_0

private theorem parent_window_294 : ParentRangeMatches GradedReferenceImage.commitCode_0_294 150528 := by
  exact full_window _ _ 2 (by decide) (by decide) (by decide) full_periodic_2

private theorem parent_window_295 : ParentRangeMatches GradedReferenceImage.commitCode_0_295 151040 := by
  exact full_window _ _ 1 (by decide) (by decide) (by decide) full_periodic_1

private theorem parent_window_296 : ParentRangeMatches GradedReferenceImage.commitCode_0_296 151552 := by
  unfold ParentRangeMatches expectedWord fullWord packedWord rootWords
  decide +kernel

private theorem parent_window_511 : ParentRangeMatches GradedReferenceImage.commitCode_0_511 261632 := by
  unfold ParentRangeMatches expectedWord fullWord packedWord rootWords
  decide +kernel

private theorem parent_packed_matches : ParentRangeMatches GradedReferenceImage.commitCode 0 := by
  exact (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_before _ _ (by decide)) (parent_range_join _ _ _ (parent_range_before _ _ (by decide)) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_before _ _ (by decide)) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_104 parent_window_105) (parent_range_join _ _ _ parent_window_106 parent_window_107)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_108 parent_window_109) (parent_range_join _ _ _ parent_window_110 parent_window_111)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_112 parent_window_113) (parent_range_join _ _ _ parent_window_114 parent_window_115)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_116 parent_window_117) (parent_range_join _ _ _ parent_window_118 parent_window_119))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_120 parent_window_121) (parent_range_join _ _ _ parent_window_122 parent_window_123)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_124 parent_window_125) (parent_range_join _ _ _ parent_window_126 parent_window_127))))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_128 parent_window_129) (parent_range_join _ _ _ parent_window_130 parent_window_131)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_132 parent_window_133) (parent_range_join _ _ _ parent_window_134 parent_window_135))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_136 parent_window_137) (parent_range_join _ _ _ parent_window_138 parent_window_139)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_140 parent_window_141) (parent_range_join _ _ _ parent_window_142 parent_window_143)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_144 parent_window_145) (parent_range_join _ _ _ parent_window_146 parent_window_147)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_148 parent_window_149) (parent_range_join _ _ _ parent_window_150 parent_window_151))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_152 parent_window_153) (parent_range_join _ _ _ parent_window_154 parent_window_155)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_156 parent_window_157) (parent_range_join _ _ _ parent_window_158 parent_window_159))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_160 parent_window_161) (parent_range_join _ _ _ parent_window_162 parent_window_163)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_164 parent_window_165) (parent_range_join _ _ _ parent_window_166 parent_window_167))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_168 parent_window_169) (parent_range_join _ _ _ parent_window_170 parent_window_171)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_172 parent_window_173) (parent_range_join _ _ _ parent_window_174 parent_window_175)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_176 parent_window_177) (parent_range_join _ _ _ parent_window_178 parent_window_179)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_180 parent_window_181) (parent_range_join _ _ _ parent_window_182 parent_window_183))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_184 parent_window_185) (parent_range_join _ _ _ parent_window_186 parent_window_187)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_188 parent_window_189) (parent_range_join _ _ _ parent_window_190 parent_window_191)))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_192 parent_window_193) (parent_range_join _ _ _ parent_window_194 parent_window_195)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_196 parent_window_197) (parent_range_join _ _ _ parent_window_198 parent_window_199))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_200 parent_window_201) (parent_range_join _ _ _ parent_window_202 parent_window_203)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_204 parent_window_205) (parent_range_join _ _ _ parent_window_206 parent_window_207)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_208 parent_window_209) (parent_range_join _ _ _ parent_window_210 parent_window_211)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_212 parent_window_213) (parent_range_join _ _ _ parent_window_214 parent_window_215))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_216 parent_window_217) (parent_range_join _ _ _ parent_window_218 parent_window_219)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_220 parent_window_221) (parent_range_join _ _ _ parent_window_222 parent_window_223))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_224 parent_window_225) (parent_range_join _ _ _ parent_window_226 parent_window_227)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_228 parent_window_229) (parent_range_join _ _ _ parent_window_230 parent_window_231))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_232 parent_window_233) (parent_range_join _ _ _ parent_window_234 parent_window_235)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_236 parent_window_237) (parent_range_join _ _ _ parent_window_238 parent_window_239)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_240 parent_window_241) (parent_range_join _ _ _ parent_window_242 parent_window_243)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_244 parent_window_245) (parent_range_join _ _ _ parent_window_246 parent_window_247))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_248 parent_window_249) (parent_range_join _ _ _ parent_window_250 parent_window_251)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_252 parent_window_253) (parent_range_join _ _ _ parent_window_254 parent_window_255)))))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_256 parent_window_257) (parent_range_join _ _ _ parent_window_258 parent_window_259)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_260 parent_window_261) (parent_range_join _ _ _ parent_window_262 parent_window_263))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_264 parent_window_265) (parent_range_join _ _ _ parent_window_266 parent_window_267)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_268 parent_window_269) (parent_range_join _ _ _ parent_window_270 parent_window_271)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_272 parent_window_273) (parent_range_join _ _ _ parent_window_274 parent_window_275)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_276 parent_window_277) (parent_range_join _ _ _ parent_window_278 parent_window_279))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_280 parent_window_281) (parent_range_join _ _ _ parent_window_282 parent_window_283)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_284 parent_window_285) (parent_range_join _ _ _ parent_window_286 parent_window_287))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_288 parent_window_289) (parent_range_join _ _ _ parent_window_290 parent_window_291)) (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_292 parent_window_293) (parent_range_join _ _ _ parent_window_294 parent_window_295))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ parent_window_296 (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide)))) (parent_range_join _ _ _ (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) (parent_range_leaf_block _ _ (by decide) (by decide))) (parent_range_join _ _ _ (parent_range_leaf_block _ _ (by decide) (by decide)) parent_window_511)))))))))

def packedWideCommitImage : Image :=
  ⟨ArtifactEncoding.decode 32 GradedReferenceImage.commitCode,ArtifactEncoding.decode 8 GradedReferenceImage.commitData⟩

theorem packed_manifest_image : packedWideCommitImage = GradedReferenceImage.submission.image .commit := by
  simp only [packedWideCommitImage,GradedReferenceImage.submission]

private theorem wide_commit_code :
    packedWideCommitImage.code = ArtifactEncoding.decode 32 GradedReferenceImage.commitCode := by
  simp only [packedWideCommitImage]

theorem packed_index_fetch (state : MachineState) (index : Nat)
    (point : state.pc=BitVec.ofNat 64 (4096+4*index))
    (lower : 53369 ≤ index ∧ index < 151678 ∨ 262060 ≤ index) (upper : index < 262071) :
    fetch packedWideCommitImage state=decodeInstruction (expectedWord index) := by
  have pc : state.pc.toNat=4096+4*index := by
    rw [point,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have inPacked : index<262071 := by omega
  have packed := parent_packed_matches ⟨index,inPacked⟩
    (by simpa only [Nat.zero_add,Fin.val_mk] using lower)
    (by simpa only [Nat.zero_add,Fin.val_mk] using upper)
  have word : packedWideCommitImage.code.getD index 0 = expectedWord index := by
    rw [wide_commit_code,ArtifactEncoding.getD_decode _ _ _ inPacked]
    simpa only [Nat.zero_add] using packed
  have inside : index<packedWideCommitImage.code.length := by
    rw [wide_commit_code,ArtifactEncoding.length_decode]
    exact inPacked
  have atIndex : packedWideCommitImage.code[index]? = some (expectedWord index) := by
    rw [List.getElem?_eq_getElem inside,←List.getD_eq_getElem _ _ inside,word]
  rw [fetch,pc,if_pos (by omega),
    show (4096+4*index-4096)/4=index by omega,atIndex]




private theorem full_parent_opcode (state : MachineState) (slot : Nat)
    (bounded : slot<32768) (part : Fin 3)
    (pc : state.pc=wideParentPC 217580 slot+BitVec.ofNat 64 (4*part.val)) :
    fetch packedWideCommitImage state=decodeInstruction (fullWord part.val) := by
  have inside := part.isLt
  have address : state.pc=BitVec.ofNat 64 (4096+4*(53371+3*slot+part.val)) := by
    rw [pc,wideParentPC]
    change BitVec.ofNat 64 217580+BitVec.ofNat 64 (12*slot)+BitVec.ofNat 64 (4*part.val)=_
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
    congr 1
    omega
  rw [packed_index_fetch state (53371+3*slot+part.val) address (by omega) (by omega)]
  rw [expectedWord,ite_eq_left (by omega)]
  simp only [fullWord]
  have phase : ((53371+3*slot+part.val)-53371)%3=part.val%3 := by omega
  rw [phase]

theorem hybrid_full_words (slot : Nat) (bounded : slot<32768) :
    ParentWordsAtP packedWideCommitImage (wideParentPC 217580 slot) := by
  refine ⟨fun state pc => ?_,fun state pc => ?_,fun state pc => ?_⟩
  · exact full_parent_opcode state slot bounded 0  (by simpa using pc)
  · exact full_parent_opcode state slot bounded 1 pc
  · exact full_parent_opcode state slot bounded 2 pc

theorem hybrid_threshold_lui (state : MachineState) (pc : state.pc=217572) :
    fetch packedWideCommitImage state=some (.base (.LUI .x18 65536)) :=
  packed_index_fetch state 53369 pc (by decide) (by decide)

theorem hybrid_threshold_add (state : MachineState) (pc : state.pc=217576) :
    fetch packedWideCommitImage state=some (.base (.ADD .x18 .x18 .x8)) :=
  packed_index_fetch state 53370 pc (by decide) (by decide)

theorem hybrid_lower_branch (state : MachineState) (pc : state.pc=610796) :
    fetch packedWideCommitImage state=some (.base (.BEQ .x12 .x18 8)) :=
  packed_index_fetch state 151675 pc (by decide) (by decide)

theorem hybrid_lower_back (state : MachineState) (pc : state.pc=610800) :
    fetch packedWideCommitImage state=some (.base (.JAL .x0 1703932)) :=
  packed_index_fetch state 151676 pc (by decide) (by decide)

theorem hybrid_skip (state : MachineState) (pc : state.pc=610804) :
    fetch packedWideCommitImage state=some (.base (.JAL .x0 1490528)) :=
  packed_index_fetch state 151677 pc (by decide) (by decide)

private theorem wide_root_fetch (state : MachineState) (i : Nat) (inside : i < 11)
    (pc : state.pc=BitVec.ofNat 64 (1052336+4*i)) :
    fetch packedWideCommitImage state=some (.base ((rootOps[i]?).getD .ECALL)) := by
  have address : state.pc=BitVec.ofNat 64 (4096+4*(262060+i)) := by
    rw [pc]
    congr 1
    omega
  rw [packed_index_fetch state (262060+i) address (by omega) (by omega)]
  interval_cases i <;> rfl

attribute [local irreducible] execute

private theorem wide_root_access (state : MachineState) (heap : state.getReg .x9=4294971424)
    (out : state.getReg .x8=4294971392) (i : Nat) (inside : i<10) :
    memoryArgumentsValid (rootPrefix state i) ((rootOps[i]?).getD .EBREAK)=true := by
  interval_cases i
  · change accessValid (state.getReg .x9+32) 8=true; rw [heap]; decide
  · change accessValid (state.getReg .x8+0) 8=true; rw [out]; decide
  · change accessValid (state.getReg .x9+40) 8=true; rw [heap]; decide
  · change accessValid (state.getReg .x8+8) 8=true; rw [out]; decide
  · change accessValid (state.getReg .x9+48) 8=true; rw [heap]; decide
  · change accessValid (state.getReg .x8+16) 8=true; rw [out]; decide
  · change accessValid (state.getReg .x9+56) 8=true; rw [heap]; decide
  · change accessValid (state.getReg .x8+24) 8=true; rw [out]; decide
  · rfl
  · rfl

theorem execute_packed_root (state : MachineState) (pc : state.pc=1052336)
    (heap : state.getReg .x9=4294971424) (out : state.getReg .x8=4294971392) (fuel : Nat) :
    execute packedWideCommitImage (11+fuel) state true = pure ⟨.success,rootPrefix state 10,11,0⟩ := by
  have prefixPC (i : Nat) (inside : i<11) :
      (rootPrefix state i).pc=BitVec.ofNat 64 (1052336+4*i) := by
    interval_cases i <;>
      simp only [rootPrefix,rootOps,List.take,List.foldl,execInstrBr,MachineState.setPC,pc] <;> rfl
  have run (left : Nat) :
      execute packedWideCommitImage (10+left) state true =
        (do let result ← execute packedWideCommitImage left (rootPrefix state 10) true
            return result.charge 10 0) := by
    apply GradedParent.execute_unit_steps (states := rootPrefix state)
    intro i inside
    refine ⟨.base ((rootOps[i]?).getD .EBREAK),?_,?_,?_⟩
    · have fetched := wide_root_fetch (rootPrefix state i) i (by omega) (prefixPC i (by omega))
      interval_cases i <;> exact fetched
    · have access := wide_root_access state heap out i inside
      interval_cases i <;>
        simp only [rootOps,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at access ⊢ <;>
        simp only [ordinaryStep,access,↓reduceIte] <;> rfl
    · interval_cases i <;> rfl
  have fetched : fetch packedWideCommitImage (rootPrefix state 10)=some (.base .ECALL) :=
    wide_root_fetch (rootPrefix state 10) 10 (by decide) (prefixPC 10 (by decide))
  have halt : (rootPrefix state 10).getReg .x5=1 := rfl
  have success : (rootPrefix state 10).getReg .x10=0 := rfl
  rw [show 11+fuel=10+(fuel+1) by omega,run,execute,fetched]
  simp only [halt,success]
  rfl

end GradedTwoPermutation.RV64

