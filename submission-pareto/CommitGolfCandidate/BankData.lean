import CommitGolf.Artifact
import CommitGolfCandidate.BankLayout

namespace TwoPermutationPrototype.Banks
open CommitGolf CommitGolf.ArtifactEncoding
set_option maxHeartbeats 0
set_option maxRecDepth 90000

def Good {n : Nat} (p : Packed n) (start : Nat) : Prop :=
  ∀ j : Fin n, p.get 8 j = octet (start + j.val)

theorem glue {m n i : Nat} {left : Packed m} {right : Packed n}
    (a : Good left i) (b : Good right (i + m)) : Good (.join left right) i := by
  intro j
  by_cases h : j.val < m
  · rw [get_join_left _ _ _ _ h]
    exact a ⟨j.val, h⟩
  · rw [get_join_right _ _ _ _ h, b]
    congr 1
    simp only [Fin.val_mk]; omega

theorem block_0 : Good Artifact.openingData_0_0 0 := by unfold Good; decide +kernel
theorem block_1 : Good Artifact.openingData_0_1 2048 := by unfold Good; decide +kernel
theorem block_2 : Good Artifact.openingData_0_2 4096 := by unfold Good; decide +kernel
theorem block_3 : Good Artifact.openingData_0_3 6144 := by unfold Good; decide +kernel
theorem block_4 : Good Artifact.openingData_0_4 8192 := by unfold Good; decide +kernel
theorem block_5 : Good Artifact.openingData_0_5 10240 := by unfold Good; decide +kernel
theorem block_6 : Good Artifact.openingData_0_6 12288 := by unfold Good; decide +kernel
theorem block_7 : Good Artifact.openingData_0_7 14336 := by unfold Good; decide +kernel
theorem block_8 : Good Artifact.openingData_0_8 16384 := by unfold Good; decide +kernel
theorem block_9 : Good Artifact.openingData_0_9 18432 := by unfold Good; decide +kernel
theorem block_10 : Good Artifact.openingData_0_10 20480 := by unfold Good; decide +kernel
theorem block_11 : Good Artifact.openingData_0_11 22528 := by unfold Good; decide +kernel
theorem block_12 : Good Artifact.openingData_0_12 24576 := by unfold Good; decide +kernel
theorem block_13 : Good Artifact.openingData_0_13 26624 := by unfold Good; decide +kernel
theorem block_14 : Good Artifact.openingData_0_14 28672 := by unfold Good; decide +kernel
theorem block_15 : Good Artifact.openingData_0_15 30720 := by unfold Good; decide +kernel
theorem block_16 : Good Artifact.openingData_0_16 32768 := by unfold Good; decide +kernel
theorem block_17 : Good Artifact.openingData_0_17 34816 := by unfold Good; decide +kernel
theorem block_18 : Good Artifact.openingData_0_18 36864 := by unfold Good; decide +kernel
theorem block_19 : Good Artifact.openingData_0_19 38912 := by unfold Good; decide +kernel
theorem block_20 : Good Artifact.openingData_0_20 40960 := by unfold Good; decide +kernel
theorem block_21 : Good Artifact.openingData_0_21 43008 := by unfold Good; decide +kernel
theorem block_22 : Good Artifact.openingData_0_22 45056 := by unfold Good; decide +kernel
theorem block_23 : Good Artifact.openingData_0_23 47104 := by unfold Good; decide +kernel
theorem block_24 : Good Artifact.openingData_0_24 49152 := by unfold Good; decide +kernel
theorem block_25 : Good Artifact.openingData_0_25 51200 := by unfold Good; decide +kernel
theorem block_26 : Good Artifact.openingData_0_26 53248 := by unfold Good; decide +kernel
theorem block_27 : Good Artifact.openingData_0_27 55296 := by unfold Good; decide +kernel
theorem block_28 : Good Artifact.openingData_0_28 57344 := by unfold Good; decide +kernel
theorem block_29 : Good Artifact.openingData_0_29 59392 := by unfold Good; decide +kernel
theorem block_30 : Good Artifact.openingData_0_30 61440 := by unfold Good; decide +kernel
theorem block_31 : Good Artifact.openingData_0_31 63488 := by unfold Good; decide +kernel
theorem block_32 : Good Artifact.openingData_0_32 65536 := by unfold Good; decide +kernel
theorem block_33 : Good Artifact.openingData_0_33 67584 := by unfold Good; decide +kernel
theorem block_34 : Good Artifact.openingData_0_34 69632 := by unfold Good; decide +kernel
theorem block_35 : Good Artifact.openingData_0_35 71680 := by unfold Good; decide +kernel
theorem block_36 : Good Artifact.openingData_0_36 73728 := by unfold Good; decide +kernel
theorem block_37 : Good Artifact.openingData_0_37 75776 := by unfold Good; decide +kernel
theorem block_38 : Good Artifact.openingData_0_38 77824 := by unfold Good; decide +kernel
theorem block_39 : Good Artifact.openingData_0_39 79872 := by unfold Good; decide +kernel
theorem block_40 : Good Artifact.openingData_0_40 81920 := by unfold Good; decide +kernel
theorem block_41 : Good Artifact.openingData_0_41 83968 := by unfold Good; decide +kernel
theorem block_42 : Good Artifact.openingData_0_42 86016 := by unfold Good; decide +kernel
theorem block_43 : Good Artifact.openingData_0_43 88064 := by unfold Good; decide +kernel
theorem block_44 : Good Artifact.openingData_0_44 90112 := by unfold Good; decide +kernel
theorem block_45 : Good Artifact.openingData_0_45 92160 := by unfold Good; decide +kernel
theorem block_46 : Good Artifact.openingData_0_46 94208 := by unfold Good; decide +kernel
theorem block_47 : Good Artifact.openingData_0_47 96256 := by unfold Good; decide +kernel
theorem block_48 : Good Artifact.openingData_0_48 98304 := by unfold Good; decide +kernel
theorem block_49 : Good Artifact.openingData_0_49 100352 := by unfold Good; decide +kernel
theorem block_50 : Good Artifact.openingData_0_50 102400 := by unfold Good; decide +kernel
theorem block_51 : Good Artifact.openingData_0_51 104448 := by unfold Good; decide +kernel
theorem block_52 : Good Artifact.openingData_0_52 106496 := by unfold Good; decide +kernel
theorem block_53 : Good Artifact.openingData_0_53 108544 := by unfold Good; decide +kernel
theorem block_54 : Good Artifact.openingData_0_54 110592 := by unfold Good; decide +kernel
theorem block_55 : Good Artifact.openingData_0_55 112640 := by unfold Good; decide +kernel
theorem block_56 : Good Artifact.openingData_0_56 114688 := by unfold Good; decide +kernel
theorem block_57 : Good Artifact.openingData_0_57 116736 := by unfold Good; decide +kernel
theorem block_58 : Good Artifact.openingData_0_58 118784 := by unfold Good; decide +kernel
theorem block_59 : Good Artifact.openingData_0_59 120832 := by unfold Good; decide +kernel
theorem block_60 : Good Artifact.openingData_0_60 122880 := by unfold Good; decide +kernel
theorem block_61 : Good Artifact.openingData_0_61 124928 := by unfold Good; decide +kernel
theorem block_62 : Good Artifact.openingData_0_62 126976 := by unfold Good; decide +kernel
theorem block_63 : Good Artifact.openingData_0_63 129024 := by unfold Good; decide +kernel
theorem block_64 : Good Artifact.openingData_0_64 131072 := by unfold Good; decide +kernel
theorem block_65 : Good Artifact.openingData_0_65 133120 := by unfold Good; decide +kernel
theorem block_66 : Good Artifact.openingData_0_66 135168 := by unfold Good; decide +kernel
theorem block_67 : Good Artifact.openingData_0_67 137216 := by unfold Good; decide +kernel
theorem block_68 : Good Artifact.openingData_0_68 139264 := by unfold Good; decide +kernel
theorem block_69 : Good Artifact.openingData_0_69 141312 := by unfold Good; decide +kernel
theorem block_70 : Good Artifact.openingData_0_70 143360 := by unfold Good; decide +kernel
theorem block_71 : Good Artifact.openingData_0_71 145408 := by unfold Good; decide +kernel
theorem block_72 : Good Artifact.openingData_0_72 147456 := by unfold Good; decide +kernel
theorem block_73 : Good Artifact.openingData_0_73 149504 := by unfold Good; decide +kernel
theorem block_74 : Good Artifact.openingData_0_74 151552 := by unfold Good; decide +kernel
theorem block_75 : Good Artifact.openingData_0_75 153600 := by unfold Good; decide +kernel
theorem block_76 : Good Artifact.openingData_0_76 155648 := by unfold Good; decide +kernel
theorem block_77 : Good Artifact.openingData_0_77 157696 := by unfold Good; decide +kernel
theorem block_78 : Good Artifact.openingData_0_78 159744 := by unfold Good; decide +kernel
theorem block_79 : Good Artifact.openingData_0_79 161792 := by unfold Good; decide +kernel
theorem block_80 : Good Artifact.openingData_0_80 163840 := by unfold Good; decide +kernel
theorem block_81 : Good Artifact.openingData_0_81 165888 := by unfold Good; decide +kernel
theorem block_82 : Good Artifact.openingData_0_82 167936 := by unfold Good; decide +kernel
theorem block_83 : Good Artifact.openingData_0_83 169984 := by unfold Good; decide +kernel
theorem block_84 : Good Artifact.openingData_0_84 172032 := by unfold Good; decide +kernel
theorem block_85 : Good Artifact.openingData_0_85 174080 := by unfold Good; decide +kernel
theorem block_86 : Good Artifact.openingData_0_86 176128 := by unfold Good; decide +kernel
theorem block_87 : Good Artifact.openingData_0_87 178176 := by unfold Good; decide +kernel
theorem block_88 : Good Artifact.openingData_0_88 180224 := by unfold Good; decide +kernel
theorem block_89 : Good Artifact.openingData_0_89 182272 := by unfold Good; decide +kernel
theorem block_90 : Good Artifact.openingData_0_90 184320 := by unfold Good; decide +kernel
theorem block_91 : Good Artifact.openingData_0_91 186368 := by unfold Good; decide +kernel
theorem block_92 : Good Artifact.openingData_0_92 188416 := by unfold Good; decide +kernel
theorem block_93 : Good Artifact.openingData_0_93 190464 := by unfold Good; decide +kernel
theorem block_94 : Good Artifact.openingData_0_94 192512 := by unfold Good; decide +kernel
theorem block_95 : Good Artifact.openingData_0_95 194560 := by unfold Good; decide +kernel
theorem block_96 : Good Artifact.openingData_0_96 196608 := by unfold Good; decide +kernel
theorem block_97 : Good Artifact.openingData_0_97 198656 := by unfold Good; decide +kernel
theorem block_98 : Good Artifact.openingData_0_98 200704 := by unfold Good; decide +kernel
theorem block_99 : Good Artifact.openingData_0_99 202752 := by unfold Good; decide +kernel
theorem block_100 : Good Artifact.openingData_0_100 204800 := by unfold Good; decide +kernel
theorem block_101 : Good Artifact.openingData_0_101 206848 := by unfold Good; decide +kernel
theorem block_102 : Good Artifact.openingData_0_102 208896 := by unfold Good; decide +kernel
theorem block_103 : Good Artifact.openingData_0_103 210944 := by unfold Good; decide +kernel
theorem block_104 : Good Artifact.openingData_0_104 212992 := by unfold Good; decide +kernel
theorem block_105 : Good Artifact.openingData_0_105 215040 := by unfold Good; decide +kernel
theorem block_106 : Good Artifact.openingData_0_106 217088 := by unfold Good; decide +kernel
theorem block_107 : Good Artifact.openingData_0_107 219136 := by unfold Good; decide +kernel
theorem block_108 : Good Artifact.openingData_0_108 221184 := by unfold Good; decide +kernel
theorem block_109 : Good Artifact.openingData_0_109 223232 := by unfold Good; decide +kernel
theorem block_110 : Good Artifact.openingData_0_110 225280 := by unfold Good; decide +kernel
theorem block_111 : Good Artifact.openingData_0_111 227328 := by unfold Good; decide +kernel
theorem block_112 : Good Artifact.openingData_0_112 229376 := by unfold Good; decide +kernel
theorem block_113 : Good Artifact.openingData_0_113 231424 := by unfold Good; decide +kernel
theorem block_114 : Good Artifact.openingData_0_114 233472 := by unfold Good; decide +kernel
theorem block_115 : Good Artifact.openingData_0_115 235520 := by unfold Good; decide +kernel
theorem block_116 : Good Artifact.openingData_0_116 237568 := by unfold Good; decide +kernel
theorem block_117 : Good Artifact.openingData_0_117 239616 := by unfold Good; decide +kernel
theorem block_118 : Good Artifact.openingData_0_118 241664 := by unfold Good; decide +kernel
theorem block_119 : Good Artifact.openingData_0_119 243712 := by unfold Good; decide +kernel
theorem block_120 : Good Artifact.openingData_0_120 245760 := by unfold Good; decide +kernel
theorem block_121 : Good Artifact.openingData_0_121 247808 := by unfold Good; decide +kernel
theorem block_122 : Good Artifact.openingData_0_122 249856 := by unfold Good; decide +kernel
theorem block_123 : Good Artifact.openingData_0_123 251904 := by unfold Good; decide +kernel
theorem block_124 : Good Artifact.openingData_0_124 253952 := by unfold Good; decide +kernel
theorem block_125 : Good Artifact.openingData_0_125 256000 := by unfold Good; decide +kernel
theorem block_126 : Good Artifact.openingData_0_126 258048 := by unfold Good; decide +kernel
theorem block_127 : Good Artifact.openingData_0_127 260096 := by unfold Good; decide +kernel
theorem block_128 : Good Artifact.openingData_0_128 262144 := by unfold Good; decide +kernel
theorem block_129 : Good Artifact.openingData_0_129 264192 := by unfold Good; decide +kernel
theorem block_130 : Good Artifact.openingData_0_130 266240 := by unfold Good; decide +kernel
theorem block_131 : Good Artifact.openingData_0_131 268288 := by unfold Good; decide +kernel
theorem block_132 : Good Artifact.openingData_0_132 270336 := by unfold Good; decide +kernel
theorem block_133 : Good Artifact.openingData_0_133 272384 := by unfold Good; decide +kernel
theorem block_134 : Good Artifact.openingData_0_134 274432 := by unfold Good; decide +kernel
theorem block_135 : Good Artifact.openingData_0_135 276480 := by unfold Good; decide +kernel
theorem block_136 : Good Artifact.openingData_0_136 278528 := by unfold Good; decide +kernel
theorem block_137 : Good Artifact.openingData_0_137 280576 := by unfold Good; decide +kernel
theorem block_138 : Good Artifact.openingData_0_138 282624 := by unfold Good; decide +kernel
theorem block_139 : Good Artifact.openingData_0_139 284672 := by unfold Good; decide +kernel
theorem block_140 : Good Artifact.openingData_0_140 286720 := by unfold Good; decide +kernel
theorem block_141 : Good Artifact.openingData_0_141 288768 := by unfold Good; decide +kernel
theorem block_142 : Good Artifact.openingData_0_142 290816 := by unfold Good; decide +kernel
theorem block_143 : Good Artifact.openingData_0_143 292864 := by unfold Good; decide +kernel
theorem block_144 : Good Artifact.openingData_0_144 294912 := by unfold Good; decide +kernel
theorem block_145 : Good Artifact.openingData_0_145 296960 := by unfold Good; decide +kernel
theorem block_146 : Good Artifact.openingData_0_146 299008 := by unfold Good; decide +kernel
theorem block_147 : Good Artifact.openingData_0_147 301056 := by unfold Good; decide +kernel
theorem block_148 : Good Artifact.openingData_0_148 303104 := by unfold Good; decide +kernel
theorem block_149 : Good Artifact.openingData_0_149 305152 := by unfold Good; decide +kernel
theorem block_150 : Good Artifact.openingData_0_150 307200 := by unfold Good; decide +kernel
theorem block_151 : Good Artifact.openingData_0_151 309248 := by unfold Good; decide +kernel
theorem block_152 : Good Artifact.openingData_0_152 311296 := by unfold Good; decide +kernel
theorem block_153 : Good Artifact.openingData_0_153 313344 := by unfold Good; decide +kernel
theorem block_154 : Good Artifact.openingData_0_154 315392 := by unfold Good; decide +kernel
theorem block_155 : Good Artifact.openingData_0_155 317440 := by unfold Good; decide +kernel
theorem block_156 : Good Artifact.openingData_0_156 319488 := by unfold Good; decide +kernel
theorem block_157 : Good Artifact.openingData_0_157 321536 := by unfold Good; decide +kernel
theorem block_158 : Good Artifact.openingData_0_158 323584 := by unfold Good; decide +kernel
theorem block_159 : Good Artifact.openingData_0_159 325632 := by unfold Good; decide +kernel
theorem block_160 : Good Artifact.openingData_0_160 327680 := by unfold Good; decide +kernel
theorem block_161 : Good Artifact.openingData_0_161 329728 := by unfold Good; decide +kernel
theorem block_162 : Good Artifact.openingData_0_162 331776 := by unfold Good; decide +kernel
theorem block_163 : Good Artifact.openingData_0_163 333824 := by unfold Good; decide +kernel
theorem block_164 : Good Artifact.openingData_0_164 335872 := by unfold Good; decide +kernel
theorem block_165 : Good Artifact.openingData_0_165 337920 := by unfold Good; decide +kernel
theorem block_166 : Good Artifact.openingData_0_166 339968 := by unfold Good; decide +kernel
theorem block_167 : Good Artifact.openingData_0_167 342016 := by unfold Good; decide +kernel
theorem block_168 : Good Artifact.openingData_0_168 344064 := by unfold Good; decide +kernel
theorem block_169 : Good Artifact.openingData_0_169 346112 := by unfold Good; decide +kernel
theorem block_170 : Good Artifact.openingData_0_170 348160 := by unfold Good; decide +kernel
theorem block_171 : Good Artifact.openingData_0_171 350208 := by unfold Good; decide +kernel
theorem block_172 : Good Artifact.openingData_0_172 352256 := by unfold Good; decide +kernel
theorem block_173 : Good Artifact.openingData_0_173 354304 := by unfold Good; decide +kernel
theorem block_174 : Good Artifact.openingData_0_174 356352 := by unfold Good; decide +kernel
theorem block_175 : Good Artifact.openingData_0_175 358400 := by unfold Good; decide +kernel
theorem block_176 : Good Artifact.openingData_0_176 360448 := by unfold Good; decide +kernel
theorem block_177 : Good Artifact.openingData_0_177 362496 := by unfold Good; decide +kernel
theorem block_178 : Good Artifact.openingData_0_178 364544 := by unfold Good; decide +kernel
theorem block_179 : Good Artifact.openingData_0_179 366592 := by unfold Good; decide +kernel
theorem block_180 : Good Artifact.openingData_0_180 368640 := by unfold Good; decide +kernel
theorem block_181 : Good Artifact.openingData_0_181 370688 := by unfold Good; decide +kernel
theorem block_182 : Good Artifact.openingData_0_182 372736 := by unfold Good; decide +kernel
theorem block_183 : Good Artifact.openingData_0_183 374784 := by unfold Good; decide +kernel
theorem block_184 : Good Artifact.openingData_0_184 376832 := by unfold Good; decide +kernel
theorem block_185 : Good Artifact.openingData_0_185 378880 := by unfold Good; decide +kernel
theorem block_186 : Good Artifact.openingData_0_186 380928 := by unfold Good; decide +kernel
theorem block_187 : Good Artifact.openingData_0_187 382976 := by unfold Good; decide +kernel
theorem block_188 : Good Artifact.openingData_0_188 385024 := by unfold Good; decide +kernel
theorem block_189 : Good Artifact.openingData_0_189 387072 := by unfold Good; decide +kernel
theorem block_190 : Good Artifact.openingData_0_190 389120 := by unfold Good; decide +kernel
theorem block_191 : Good Artifact.openingData_0_191 391168 := by unfold Good; decide +kernel
theorem block_192 : Good Artifact.openingData_0_192 393216 := by unfold Good; decide +kernel
theorem block_193 : Good Artifact.openingData_0_193 395264 := by unfold Good; decide +kernel
theorem block_194 : Good Artifact.openingData_0_194 397312 := by unfold Good; decide +kernel
theorem block_195 : Good Artifact.openingData_0_195 399360 := by unfold Good; decide +kernel
theorem block_196 : Good Artifact.openingData_0_196 401408 := by unfold Good; decide +kernel
theorem block_197 : Good Artifact.openingData_0_197 403456 := by unfold Good; decide +kernel
theorem block_198 : Good Artifact.openingData_0_198 405504 := by unfold Good; decide +kernel
theorem block_199 : Good Artifact.openingData_0_199 407552 := by unfold Good; decide +kernel
theorem block_200 : Good Artifact.openingData_0_200 409600 := by unfold Good; decide +kernel
theorem block_201 : Good Artifact.openingData_0_201 411648 := by unfold Good; decide +kernel
theorem block_202 : Good Artifact.openingData_0_202 413696 := by unfold Good; decide +kernel
theorem block_203 : Good Artifact.openingData_0_203 415744 := by unfold Good; decide +kernel
theorem block_204 : Good Artifact.openingData_0_204 417792 := by unfold Good; decide +kernel
theorem block_205 : Good Artifact.openingData_0_205 419840 := by unfold Good; decide +kernel
theorem block_206 : Good Artifact.openingData_0_206 421888 := by unfold Good; decide +kernel
theorem block_207 : Good Artifact.openingData_0_207 423936 := by unfold Good; decide +kernel
theorem block_208 : Good Artifact.openingData_0_208 425984 := by unfold Good; decide +kernel
theorem block_209 : Good Artifact.openingData_0_209 428032 := by unfold Good; decide +kernel
theorem block_210 : Good Artifact.openingData_0_210 430080 := by unfold Good; decide +kernel
theorem block_211 : Good Artifact.openingData_0_211 432128 := by unfold Good; decide +kernel
theorem block_212 : Good Artifact.openingData_0_212 434176 := by unfold Good; decide +kernel
theorem block_213 : Good Artifact.openingData_0_213 436224 := by unfold Good; decide +kernel
theorem block_214 : Good Artifact.openingData_0_214 438272 := by unfold Good; decide +kernel
theorem block_215 : Good Artifact.openingData_0_215 440320 := by unfold Good; decide +kernel
theorem block_216 : Good Artifact.openingData_0_216 442368 := by unfold Good; decide +kernel
theorem layer1_0 : Good Artifact.openingData_1_0 0 :=
  (glue (glue (glue block_0 block_1) (glue block_2 block_3)) (glue (glue block_4 block_5) (glue block_6 block_7)))
theorem layer1_1 : Good Artifact.openingData_1_1 16384 :=
  (glue (glue (glue block_8 block_9) (glue block_10 block_11)) (glue (glue block_12 block_13) (glue block_14 block_15)))
theorem layer1_2 : Good Artifact.openingData_1_2 32768 :=
  (glue (glue (glue block_16 block_17) (glue block_18 block_19)) (glue (glue block_20 block_21) (glue block_22 block_23)))
theorem layer1_3 : Good Artifact.openingData_1_3 49152 :=
  (glue (glue (glue block_24 block_25) (glue block_26 block_27)) (glue (glue block_28 block_29) (glue block_30 block_31)))
theorem layer1_4 : Good Artifact.openingData_1_4 65536 :=
  (glue (glue (glue block_32 block_33) (glue block_34 block_35)) (glue (glue block_36 block_37) (glue block_38 block_39)))
theorem layer1_5 : Good Artifact.openingData_1_5 81920 :=
  (glue (glue (glue block_40 block_41) (glue block_42 block_43)) (glue (glue block_44 block_45) (glue block_46 block_47)))
theorem layer1_6 : Good Artifact.openingData_1_6 98304 :=
  (glue (glue (glue block_48 block_49) (glue block_50 block_51)) (glue (glue block_52 block_53) (glue block_54 block_55)))
theorem layer1_7 : Good Artifact.openingData_1_7 114688 :=
  (glue (glue (glue block_56 block_57) (glue block_58 block_59)) (glue (glue block_60 block_61) (glue block_62 block_63)))
theorem layer1_8 : Good Artifact.openingData_1_8 131072 :=
  (glue (glue (glue block_64 block_65) (glue block_66 block_67)) (glue (glue block_68 block_69) (glue block_70 block_71)))
theorem layer1_9 : Good Artifact.openingData_1_9 147456 :=
  (glue (glue (glue block_72 block_73) (glue block_74 block_75)) (glue (glue block_76 block_77) (glue block_78 block_79)))
theorem layer1_10 : Good Artifact.openingData_1_10 163840 :=
  (glue (glue (glue block_80 block_81) (glue block_82 block_83)) (glue (glue block_84 block_85) (glue block_86 block_87)))
theorem layer1_11 : Good Artifact.openingData_1_11 180224 :=
  (glue (glue (glue block_88 block_89) (glue block_90 block_91)) (glue (glue block_92 block_93) (glue block_94 block_95)))
theorem layer1_12 : Good Artifact.openingData_1_12 196608 :=
  (glue (glue (glue block_96 block_97) (glue block_98 block_99)) (glue (glue block_100 block_101) (glue block_102 block_103)))
theorem layer1_13 : Good Artifact.openingData_1_13 212992 :=
  (glue (glue (glue block_104 block_105) (glue block_106 block_107)) (glue (glue block_108 block_109) (glue block_110 block_111)))
theorem layer1_14 : Good Artifact.openingData_1_14 229376 :=
  (glue (glue (glue block_112 block_113) (glue block_114 block_115)) (glue (glue block_116 block_117) (glue block_118 block_119)))
theorem layer1_15 : Good Artifact.openingData_1_15 245760 :=
  (glue (glue (glue block_120 block_121) (glue block_122 block_123)) (glue (glue block_124 block_125) (glue block_126 block_127)))
theorem layer1_16 : Good Artifact.openingData_1_16 262144 :=
  (glue (glue (glue block_128 block_129) (glue block_130 block_131)) (glue (glue block_132 block_133) (glue block_134 block_135)))
theorem layer1_17 : Good Artifact.openingData_1_17 278528 :=
  (glue (glue (glue block_136 block_137) (glue block_138 block_139)) (glue (glue block_140 block_141) (glue block_142 block_143)))
theorem layer1_18 : Good Artifact.openingData_1_18 294912 :=
  (glue (glue (glue block_144 block_145) (glue block_146 block_147)) (glue (glue block_148 block_149) (glue block_150 block_151)))
theorem layer1_19 : Good Artifact.openingData_1_19 311296 :=
  (glue (glue (glue block_152 block_153) (glue block_154 block_155)) (glue (glue block_156 block_157) (glue block_158 block_159)))
theorem layer1_20 : Good Artifact.openingData_1_20 327680 :=
  (glue (glue (glue block_160 block_161) (glue block_162 block_163)) (glue (glue block_164 block_165) (glue block_166 block_167)))
theorem layer1_21 : Good Artifact.openingData_1_21 344064 :=
  (glue (glue (glue block_168 block_169) (glue block_170 block_171)) (glue (glue block_172 block_173) (glue block_174 block_175)))
theorem layer1_22 : Good Artifact.openingData_1_22 360448 :=
  (glue (glue (glue block_176 block_177) (glue block_178 block_179)) (glue (glue block_180 block_181) (glue block_182 block_183)))
theorem layer1_23 : Good Artifact.openingData_1_23 376832 :=
  (glue (glue (glue block_184 block_185) (glue block_186 block_187)) (glue (glue block_188 block_189) (glue block_190 block_191)))
theorem layer1_24 : Good Artifact.openingData_1_24 393216 :=
  (glue (glue (glue block_192 block_193) (glue block_194 block_195)) (glue (glue block_196 block_197) (glue block_198 block_199)))
theorem layer1_25 : Good Artifact.openingData_1_25 409600 :=
  (glue (glue (glue block_200 block_201) (glue block_202 block_203)) (glue (glue block_204 block_205) (glue block_206 block_207)))
theorem layer1_26 : Good Artifact.openingData_1_26 425984 :=
  (glue (glue (glue block_208 block_209) (glue block_210 block_211)) (glue (glue block_212 block_213) (glue block_214 block_215)))
theorem layer1_27 : Good Artifact.openingData_1_27 442368 :=
  block_216
theorem layer2_0 : Good Artifact.openingData_2_0 0 :=
  (glue (glue (glue layer1_0 layer1_1) (glue layer1_2 layer1_3)) (glue (glue layer1_4 layer1_5) (glue layer1_6 layer1_7)))
theorem layer2_1 : Good Artifact.openingData_2_1 131072 :=
  (glue (glue (glue layer1_8 layer1_9) (glue layer1_10 layer1_11)) (glue (glue layer1_12 layer1_13) (glue layer1_14 layer1_15)))
theorem layer2_2 : Good Artifact.openingData_2_2 262144 :=
  (glue (glue (glue layer1_16 layer1_17) (glue layer1_18 layer1_19)) (glue (glue layer1_20 layer1_21) (glue layer1_22 layer1_23)))
theorem layer2_3 : Good Artifact.openingData_2_3 393216 :=
  (glue (glue layer1_24 layer1_25) (glue layer1_26 layer1_27))

theorem table_approved : Good Artifact.openingData 0 :=
  (glue (glue layer2_0 layer2_1) (glue layer2_2 layer2_3))

theorem data_matches : decode 8 Artifact.openingData = data := by
  unfold decode data
  apply congrArg List.ofFn
  funext i
  exact (table_approved i).trans (congrArg octet (Nat.zero_add i.val))


end TwoPermutationPrototype.Banks
