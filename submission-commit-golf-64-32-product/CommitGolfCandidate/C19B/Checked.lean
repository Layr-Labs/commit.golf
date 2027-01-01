import CommitGolfCandidate.C19B.Blocks
import CommitGolfCandidate.C19B.WCount

/-! Kernel reduction of the local conditions on all P93 straight-line and forward-branch regions. -/
namespace C19B
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem blockNoUnsafeSB_join {b : Block} {p m n : Nat}
    (h1 : blockNoUnsafeSB b p m = true) (h2 : blockNoUnsafeSB b (p + m) n = true) :
    blockNoUnsafeSB b p (m + n) = true := by
  induction m generalizing p with
  | zero => simpa only [Nat.zero_add, Nat.add_zero] using h2
  | succ k ih =>
    simp only [Nat.succ_add, blockNoUnsafeSB, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2 (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h2)⟩


private theorem scanDfsB_7122 : rows scanDfsB 7122 128 = true := by decide +kernel
private theorem scanDfsB_7250 : rows scanDfsB 7250 128 = true := by decide +kernel
private theorem scanDfsB_7378 : rows scanDfsB 7378 128 = true := by decide +kernel
private theorem scanDfsB_7506 : rows scanDfsB 7506 128 = true := by decide +kernel
private theorem scanDfsB_7634 : rows scanDfsB 7634 128 = true := by decide +kernel
private theorem scanDfsB_7762 : rows scanDfsB 7762 128 = true := by decide +kernel
private theorem scanDfsB_7890 : rows scanDfsB 7890 128 = true := by decide +kernel
private theorem scanDfsB_8018 : rows scanDfsB 8018 128 = true := by decide +kernel
private theorem scanDfsB_8146 : rows scanDfsB 8146 128 = true := by decide +kernel
private theorem scanDfsB_8274 : rows scanDfsB 8274 128 = true := by decide +kernel
private theorem scanDfsB_8402 : rows scanDfsB 8402 128 = true := by decide +kernel
private theorem scanDfsB_8530 : rows scanDfsB 8530 128 = true := by decide +kernel
private theorem scanDfsB_8658 : rows scanDfsB 8658 128 = true := by decide +kernel
private theorem scanDfsB_8786 : rows scanDfsB 8786 128 = true := by decide +kernel
private theorem scanDfsB_8914 : rows scanDfsB 8914 128 = true := by decide +kernel
private theorem scanDfsB_9042 : rows scanDfsB 9042 128 = true := by decide +kernel
private theorem scanDfsB_9170 : rows scanDfsB 9170 128 = true := by decide +kernel
private theorem scanDfsB_9298 : rows scanDfsB 9298 128 = true := by decide +kernel
private theorem scanDfsB_9426 : rows scanDfsB 9426 128 = true := by decide +kernel
private theorem scanDfsB_9554 : rows scanDfsB 9554 128 = true := by decide +kernel
private theorem scanDfsB_9682 : rows scanDfsB 9682 128 = true := by decide +kernel
private theorem scanDfsB_9810 : rows scanDfsB 9810 128 = true := by decide +kernel
private theorem scanDfsB_9938 : rows scanDfsB 9938 128 = true := by decide +kernel
private theorem scanDfsB_10066 : rows scanDfsB 10066 128 = true := by decide +kernel
private theorem scanDfsB_10194 : rows scanDfsB 10194 128 = true := by decide +kernel
private theorem scanDfsB_10322 : rows scanDfsB 10322 128 = true := by decide +kernel
private theorem scanDfsB_10450 : rows scanDfsB 10450 128 = true := by decide +kernel
private theorem scanDfsB_10578 : rows scanDfsB 10578 128 = true := by decide +kernel
private theorem scanDfsB_10706 : rows scanDfsB 10706 128 = true := by decide +kernel
private theorem scanDfsB_10834 : rows scanDfsB 10834 128 = true := by decide +kernel
private theorem scanDfsB_10962 : rows scanDfsB 10962 128 = true := by decide +kernel
private theorem scanDfsB_11090 : rows scanDfsB 11090 128 = true := by decide +kernel
private theorem scanDfsB_11218 : rows scanDfsB 11218 128 = true := by decide +kernel
private theorem scanDfsB_11346 : rows scanDfsB 11346 128 = true := by decide +kernel
private theorem scanDfsB_11474 : rows scanDfsB 11474 128 = true := by decide +kernel
private theorem scanDfsB_11602 : rows scanDfsB 11602 128 = true := by decide +kernel
private theorem scanDfsB_11730 : rows scanDfsB 11730 128 = true := by decide +kernel
private theorem scanDfsB_11858 : rows scanDfsB 11858 128 = true := by decide +kernel
private theorem scanDfsB_11986 : rows scanDfsB 11986 128 = true := by decide +kernel
private theorem scanDfsB_12114 : rows scanDfsB 12114 128 = true := by decide +kernel
private theorem scanDfsB_12242 : rows scanDfsB 12242 128 = true := by decide +kernel
private theorem scanDfsB_12370 : rows scanDfsB 12370 128 = true := by decide +kernel
private theorem scanDfsB_12498 : rows scanDfsB 12498 128 = true := by decide +kernel
private theorem scanDfsB_12626 : rows scanDfsB 12626 128 = true := by decide +kernel
private theorem scanDfsB_12754 : rows scanDfsB 12754 128 = true := by decide +kernel
private theorem scanDfsB_12882 : rows scanDfsB 12882 128 = true := by decide +kernel
private theorem scanDfsB_13010 : rows scanDfsB 13010 128 = true := by decide +kernel
private theorem scanDfsB_13138 : rows scanDfsB 13138 128 = true := by decide +kernel
private theorem scanDfsB_13266 : rows scanDfsB 13266 128 = true := by decide +kernel
private theorem scanDfsB_13394 : rows scanDfsB 13394 128 = true := by decide +kernel
private theorem scanDfsB_13522 : rows scanDfsB 13522 128 = true := by decide +kernel
private theorem scanDfsB_13650 : rows scanDfsB 13650 128 = true := by decide +kernel
private theorem scanDfsB_13778 : rows scanDfsB 13778 128 = true := by decide +kernel
private theorem scanDfsB_13906 : rows scanDfsB 13906 128 = true := by decide +kernel
private theorem scanDfsB_14034 : rows scanDfsB 14034 128 = true := by decide +kernel
private theorem scanDfsB_14162 : rows scanDfsB 14162 128 = true := by decide +kernel
private theorem scanDfsB_14290 : rows scanDfsB 14290 128 = true := by decide +kernel
private theorem scanDfsB_14418 : rows scanDfsB 14418 128 = true := by decide +kernel
private theorem scanDfsB_14546 : rows scanDfsB 14546 128 = true := by decide +kernel
private theorem scanDfsB_14674 : rows scanDfsB 14674 128 = true := by decide +kernel
private theorem scanDfsB_14802 : rows scanDfsB 14802 128 = true := by decide +kernel
private theorem scanDfsB_14930 : rows scanDfsB 14930 128 = true := by decide +kernel
private theorem scanDfsB_15058 : rows scanDfsB 15058 128 = true := by decide +kernel
private theorem scanDfsB_15186 : rows scanDfsB 15186 115 = true := by decide +kernel
theorem scanDfsB_valid : Valid scanDfsB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec scanDfsB 7122 8179 (rows_join (p := 7122) (m := 8064) (n := 115) (rows_join (p := 7122) (m := 7936) (n := 128) (rows_join (p := 7122) (m := 7808) (n := 128) (rows_join (p := 7122) (m := 7680) (n := 128) (rows_join (p := 7122) (m := 7552) (n := 128) (rows_join (p := 7122) (m := 7424) (n := 128) (rows_join (p := 7122) (m := 7296) (n := 128) (rows_join (p := 7122) (m := 7168) (n := 128) (rows_join (p := 7122) (m := 7040) (n := 128) (rows_join (p := 7122) (m := 6912) (n := 128) (rows_join (p := 7122) (m := 6784) (n := 128) (rows_join (p := 7122) (m := 6656) (n := 128) (rows_join (p := 7122) (m := 6528) (n := 128) (rows_join (p := 7122) (m := 6400) (n := 128) (rows_join (p := 7122) (m := 6272) (n := 128) (rows_join (p := 7122) (m := 6144) (n := 128) (rows_join (p := 7122) (m := 6016) (n := 128) (rows_join (p := 7122) (m := 5888) (n := 128) (rows_join (p := 7122) (m := 5760) (n := 128) (rows_join (p := 7122) (m := 5632) (n := 128) (rows_join (p := 7122) (m := 5504) (n := 128) (rows_join (p := 7122) (m := 5376) (n := 128) (rows_join (p := 7122) (m := 5248) (n := 128) (rows_join (p := 7122) (m := 5120) (n := 128) (rows_join (p := 7122) (m := 4992) (n := 128) (rows_join (p := 7122) (m := 4864) (n := 128) (rows_join (p := 7122) (m := 4736) (n := 128) (rows_join (p := 7122) (m := 4608) (n := 128) (rows_join (p := 7122) (m := 4480) (n := 128) (rows_join (p := 7122) (m := 4352) (n := 128) (rows_join (p := 7122) (m := 4224) (n := 128) (rows_join (p := 7122) (m := 4096) (n := 128) (rows_join (p := 7122) (m := 3968) (n := 128) (rows_join (p := 7122) (m := 3840) (n := 128) (rows_join (p := 7122) (m := 3712) (n := 128) (rows_join (p := 7122) (m := 3584) (n := 128) (rows_join (p := 7122) (m := 3456) (n := 128) (rows_join (p := 7122) (m := 3328) (n := 128) (rows_join (p := 7122) (m := 3200) (n := 128) (rows_join (p := 7122) (m := 3072) (n := 128) (rows_join (p := 7122) (m := 2944) (n := 128) (rows_join (p := 7122) (m := 2816) (n := 128) (rows_join (p := 7122) (m := 2688) (n := 128) (rows_join (p := 7122) (m := 2560) (n := 128) (rows_join (p := 7122) (m := 2432) (n := 128) (rows_join (p := 7122) (m := 2304) (n := 128) (rows_join (p := 7122) (m := 2176) (n := 128) (rows_join (p := 7122) (m := 2048) (n := 128) (rows_join (p := 7122) (m := 1920) (n := 128) (rows_join (p := 7122) (m := 1792) (n := 128) (rows_join (p := 7122) (m := 1664) (n := 128) (rows_join (p := 7122) (m := 1536) (n := 128) (rows_join (p := 7122) (m := 1408) (n := 128) (rows_join (p := 7122) (m := 1280) (n := 128) (rows_join (p := 7122) (m := 1152) (n := 128) (rows_join (p := 7122) (m := 1024) (n := 128) (rows_join (p := 7122) (m := 896) (n := 128) (rows_join (p := 7122) (m := 768) (n := 128) (rows_join (p := 7122) (m := 640) (n := 128) (rows_join (p := 7122) (m := 512) (n := 128) (rows_join (p := 7122) (m := 384) (n := 128) (rows_join (p := 7122) (m := 256) (n := 128) (rows_join (p := 7122) (m := 128) (n := 128) scanDfsB_7122 scanDfsB_7250) scanDfsB_7378) scanDfsB_7506) scanDfsB_7634) scanDfsB_7762) scanDfsB_7890) scanDfsB_8018) scanDfsB_8146) scanDfsB_8274) scanDfsB_8402) scanDfsB_8530) scanDfsB_8658) scanDfsB_8786) scanDfsB_8914) scanDfsB_9042) scanDfsB_9170) scanDfsB_9298) scanDfsB_9426) scanDfsB_9554) scanDfsB_9682) scanDfsB_9810) scanDfsB_9938) scanDfsB_10066) scanDfsB_10194) scanDfsB_10322) scanDfsB_10450) scanDfsB_10578) scanDfsB_10706) scanDfsB_10834) scanDfsB_10962) scanDfsB_11090) scanDfsB_11218) scanDfsB_11346) scanDfsB_11474) scanDfsB_11602) scanDfsB_11730) scanDfsB_11858) scanDfsB_11986) scanDfsB_12114) scanDfsB_12242) scanDfsB_12370) scanDfsB_12498) scanDfsB_12626) scanDfsB_12754) scanDfsB_12882) scanDfsB_13010) scanDfsB_13138) scanDfsB_13266) scanDfsB_13394) scanDfsB_13522) scanDfsB_13650) scanDfsB_13778) scanDfsB_13906) scanDfsB_14034) scanDfsB_14162) scanDfsB_14290) scanDfsB_14418) scanDfsB_14546) scanDfsB_14674) scanDfsB_14802) scanDfsB_14930) scanDfsB_15058) scanDfsB_15186)⟩
private theorem emptyB_1 : rows emptyB 1 5 = true := by decide +kernel
theorem emptyB_valid : Valid emptyB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec emptyB 1 5 emptyB_1⟩
private theorem startB_7 : rows startB 7 4 = true := by decide +kernel
theorem startB_valid : Valid startB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec startB 7 4 startB_7⟩
private theorem startB_nosb_7 : blockNoUnsafeSB startB 7 4 = true := by decide +kernel
theorem startB_nosb : blockNoUnsafeSB startB 7 4 = true :=
  startB_nosb_7

private theorem setup_12 : rows setup 12 1 = true := by decide +kernel
theorem setup_valid : Valid setup :=
  ⟨by decide +kernel, by decide +kernel, rows_spec setup 12 1 setup_12⟩
private theorem setup_nosb_12 : blockNoUnsafeSB setup 12 1 = true := by decide +kernel
theorem setup_nosb : blockNoUnsafeSB setup 12 1 = true :=
  setup_nosb_12

private theorem scanStartB_32 : rows scanStartB 32 5 = true := by decide +kernel
theorem scanStartB_valid : Valid scanStartB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec scanStartB 32 5 scanStartB_32⟩
private theorem scanTailB_4371 : rows scanTailB 4371 25 = true := by decide +kernel
theorem scanTailB_valid : Valid scanTailB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec scanTailB 4371 25 scanTailB_4371⟩
private theorem recordB1_4396 : rows recordB1 4396 1 = true := by decide +kernel
theorem recordB1_valid : Valid recordB1 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec recordB1 4396 1 recordB1_4396⟩
private theorem recordB1_nosb_4396 : blockNoUnsafeSB recordB1 4396 1 = true := by decide +kernel
theorem recordB1_nosb : blockNoUnsafeSB recordB1 4396 1 = true :=
  recordB1_nosb_4396

private theorem trampEvenB_297 : rows trampEvenB 297 31 = true := by decide +kernel
theorem trampEvenB_valid : Valid trampEvenB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec trampEvenB 297 31 trampEvenB_297⟩
private theorem trampEvenB_nosb_297 : blockNoUnsafeSB trampEvenB 297 31 = true := by decide +kernel
theorem trampEvenB_nosb : blockNoUnsafeSB trampEvenB 297 31 = true :=
  trampEvenB_nosb_297

private theorem trampOddB_335 : rows trampOddB 335 65 = true := by decide +kernel
theorem trampOddB_valid : Valid trampOddB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec trampOddB 335 65 trampOddB_335⟩
private theorem trampOddB_nosb_335 : blockNoUnsafeSB trampOddB 335 65 = true := by decide +kernel
theorem trampOddB_nosb : blockNoUnsafeSB trampOddB 335 65 = true :=
  trampOddB_nosb_335

private theorem recordB2_4436 : rows recordB2 4436 128 = true := by decide +kernel
private theorem recordB2_4564 : rows recordB2 4564 128 = true := by decide +kernel
private theorem recordB2_4692 : rows recordB2 4692 128 = true := by decide +kernel
private theorem recordB2_4820 : rows recordB2 4820 128 = true := by decide +kernel
private theorem recordB2_4948 : rows recordB2 4948 128 = true := by decide +kernel
private theorem recordB2_5076 : rows recordB2 5076 45 = true := by decide +kernel
theorem recordB2_valid : Valid recordB2 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec recordB2 4436 685 (rows_join (p := 4436) (m := 640) (n := 45) (rows_join (p := 4436) (m := 512) (n := 128) (rows_join (p := 4436) (m := 384) (n := 128) (rows_join (p := 4436) (m := 256) (n := 128) (rows_join (p := 4436) (m := 128) (n := 128) recordB2_4436 recordB2_4564) recordB2_4692) recordB2_4820) recordB2_4948) recordB2_5076)⟩
private theorem recordB2_nosb_4436 : blockNoUnsafeSB recordB2 4436 128 = true := by decide +kernel
private theorem recordB2_nosb_4564 : blockNoUnsafeSB recordB2 4564 128 = true := by decide +kernel
private theorem recordB2_nosb_4692 : blockNoUnsafeSB recordB2 4692 128 = true := by decide +kernel
private theorem recordB2_nosb_4820 : blockNoUnsafeSB recordB2 4820 128 = true := by decide +kernel
private theorem recordB2_nosb_4948 : blockNoUnsafeSB recordB2 4948 128 = true := by decide +kernel
private theorem recordB2_nosb_5076 : blockNoUnsafeSB recordB2 5076 45 = true := by decide +kernel
theorem recordB2_nosb : blockNoUnsafeSB recordB2 4436 685 = true :=
  (blockNoUnsafeSB_join (p := 4436) (m := 640) (n := 45) (blockNoUnsafeSB_join (p := 4436) (m := 512) (n := 128) (blockNoUnsafeSB_join (p := 4436) (m := 384) (n := 128) (blockNoUnsafeSB_join (p := 4436) (m := 256) (n := 128) (blockNoUnsafeSB_join (p := 4436) (m := 128) (n := 128) recordB2_nosb_4436 recordB2_nosb_4564) recordB2_nosb_4692) recordB2_nosb_4820) recordB2_nosb_4948) recordB2_nosb_5076)

private theorem recordB3_5183 : rows recordB3 5183 35 = true := by decide +kernel
theorem recordB3_valid : Valid recordB3 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec recordB3 5183 35 recordB3_5183⟩
private theorem recordB3_nosb_5183 : blockNoUnsafeSB recordB3 5183 35 = true := by decide +kernel
theorem recordB3_nosb : blockNoUnsafeSB recordB3 5183 35 = true :=
  recordB3_nosb_5183

private theorem advanceB_5219 : rows advanceB 5219 1 = true := by decide +kernel
theorem advanceB_valid : Valid advanceB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec advanceB 5219 1 advanceB_5219⟩
private theorem advanceB_nosb_5219 : blockNoUnsafeSB advanceB 5219 1 = true := by decide +kernel
theorem advanceB_nosb : blockNoUnsafeSB advanceB 5219 1 = true :=
  advanceB_nosb_5219

private theorem frontA_5225 : rows frontA 5225 3 = true := by decide +kernel
theorem frontA_valid : Valid frontA :=
  ⟨by decide +kernel, by decide +kernel, rows_spec frontA 5225 3 frontA_5225⟩
private theorem frontA_nosb_5225 : blockNoUnsafeSB frontA 5225 3 = true := by decide +kernel
theorem frontA_nosb : blockNoUnsafeSB frontA 5225 3 = true :=
  frontA_nosb_5225

private theorem frontW_5229 : rows frontW 5229 22 = true := by decide +kernel
theorem frontW_valid : Valid frontW :=
  ⟨by decide +kernel, by decide +kernel, rows_spec frontW 5229 22 frontW_5229⟩
private theorem frontW_nosb_5229 : blockNoUnsafeSB frontW 5229 22 = true := by decide +kernel
theorem frontW_nosb : blockNoUnsafeSB frontW 5229 22 = true :=
  frontW_nosb_5229

private theorem frontS_5254 : rows frontS 5254 22 = true := by decide +kernel
theorem frontS_valid : Valid frontS :=
  ⟨by decide +kernel, by decide +kernel, rows_spec frontS 5254 22 frontS_5254⟩
private theorem frontS_nosb_5254 : blockNoUnsafeSB frontS 5254 22 = true := by decide +kernel
theorem frontS_nosb : blockNoUnsafeSB frontS 5254 22 = true :=
  frontS_nosb_5254

private theorem frontP_5278 : rows frontP 5278 9 = true := by decide +kernel
theorem frontP_valid : Valid frontP :=
  ⟨by decide +kernel, by decide +kernel, rows_spec frontP 5278 9 frontP_5278⟩
private theorem frontP_nosb_5278 : blockNoUnsafeSB frontP 5278 9 = true := by decide +kernel
theorem frontP_nosb : blockNoUnsafeSB frontP 5278 9 = true :=
  frontP_nosb_5278

private theorem padB_5289 : rows padB 5289 4 = true := by decide +kernel
theorem padB_valid : Valid padB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec padB 5289 4 padB_5289⟩
private theorem padB_nosb_5289 : blockNoUnsafeSB padB 5289 4 = true := by decide +kernel
theorem padB_nosb : blockNoUnsafeSB padB 5289 4 = true :=
  padB_nosb_5289

private theorem padTailB_15302 : rows padTailB 15302 3 = true := by decide +kernel
theorem padTailB_valid : Valid padTailB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec padTailB 15302 3 padTailB_15302⟩
private theorem padTailB_nosb_15302 : blockNoUnsafeSB padTailB 15302 3 = true := by decide +kernel
theorem padTailB_nosb : blockNoUnsafeSB padTailB 15302 3 = true :=
  padTailB_nosb_15302

private theorem loopAB_15305 : rows loopAB 15305 58 = true := by decide +kernel
theorem loopAB_valid : Valid loopAB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec loopAB 15305 58 loopAB_15305⟩
private theorem loopAB_nosb_15305 : blockNoUnsafeSB loopAB 15305 58 = true := by decide +kernel
theorem loopAB_nosb : blockNoUnsafeSB loopAB 15305 58 = true :=
  loopAB_nosb_15305

private theorem capB_5298 : rows capB 5298 8 = true := by decide +kernel
theorem capB_valid : Valid capB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capB 5298 8 capB_5298⟩
private theorem capB_nosb_5298 : blockNoUnsafeSB capB 5298 8 = true := by decide +kernel
theorem capB_nosb : blockNoUnsafeSB capB 5298 8 = true :=
  capB_nosb_5298

private theorem capSetup_5309 : rows capSetup 5309 7 = true := by decide +kernel
theorem capSetup_valid : Valid capSetup :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capSetup 5309 7 capSetup_5309⟩
private theorem capSetup_nosb_5309 : blockNoUnsafeSB capSetup 5309 7 = true := by decide +kernel
theorem capSetup_nosb : blockNoUnsafeSB capSetup 5309 7 = true :=
  capSetup_nosb_5309

private theorem capT0_5318 : rows capT0 5318 62 = true := by decide +kernel
theorem capT0_valid : Valid capT0 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT0 5318 62 capT0_5318⟩
private theorem capT0_nosb_5318 : blockNoUnsafeSB capT0 5318 62 = true := by decide +kernel
theorem capT0_nosb : blockNoUnsafeSB capT0 5318 62 = true :=
  capT0_nosb_5318

private theorem capT1_5383 : rows capT1 5383 62 = true := by decide +kernel
theorem capT1_valid : Valid capT1 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT1 5383 62 capT1_5383⟩
private theorem capT1_nosb_5383 : blockNoUnsafeSB capT1 5383 62 = true := by decide +kernel
theorem capT1_nosb : blockNoUnsafeSB capT1 5383 62 = true :=
  capT1_nosb_5383

private theorem capT2_5448 : rows capT2 5448 62 = true := by decide +kernel
theorem capT2_valid : Valid capT2 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT2 5448 62 capT2_5448⟩
private theorem capT2_nosb_5448 : blockNoUnsafeSB capT2 5448 62 = true := by decide +kernel
theorem capT2_nosb : blockNoUnsafeSB capT2 5448 62 = true :=
  capT2_nosb_5448

private theorem capT3_5513 : rows capT3 5513 62 = true := by decide +kernel
theorem capT3_valid : Valid capT3 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT3 5513 62 capT3_5513⟩
private theorem capT3_nosb_5513 : blockNoUnsafeSB capT3 5513 62 = true := by decide +kernel
theorem capT3_nosb : blockNoUnsafeSB capT3 5513 62 = true :=
  capT3_nosb_5513

private theorem capT4_5578 : rows capT4 5578 62 = true := by decide +kernel
theorem capT4_valid : Valid capT4 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT4 5578 62 capT4_5578⟩
private theorem capT4_nosb_5578 : blockNoUnsafeSB capT4 5578 62 = true := by decide +kernel
theorem capT4_nosb : blockNoUnsafeSB capT4 5578 62 = true :=
  capT4_nosb_5578

private theorem capT5_5643 : rows capT5 5643 62 = true := by decide +kernel
theorem capT5_valid : Valid capT5 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT5 5643 62 capT5_5643⟩
private theorem capT5_nosb_5643 : blockNoUnsafeSB capT5 5643 62 = true := by decide +kernel
theorem capT5_nosb : blockNoUnsafeSB capT5 5643 62 = true :=
  capT5_nosb_5643

private theorem capT6_5708 : rows capT6 5708 62 = true := by decide +kernel
theorem capT6_valid : Valid capT6 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT6 5708 62 capT6_5708⟩
private theorem capT6_nosb_5708 : blockNoUnsafeSB capT6 5708 62 = true := by decide +kernel
theorem capT6_nosb : blockNoUnsafeSB capT6 5708 62 = true :=
  capT6_nosb_5708

private theorem capT7_5773 : rows capT7 5773 62 = true := by decide +kernel
theorem capT7_valid : Valid capT7 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT7 5773 62 capT7_5773⟩
private theorem capT7_nosb_5773 : blockNoUnsafeSB capT7 5773 62 = true := by decide +kernel
theorem capT7_nosb : blockNoUnsafeSB capT7 5773 62 = true :=
  capT7_nosb_5773

private theorem capT8_5838 : rows capT8 5838 62 = true := by decide +kernel
theorem capT8_valid : Valid capT8 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT8 5838 62 capT8_5838⟩
private theorem capT8_nosb_5838 : blockNoUnsafeSB capT8 5838 62 = true := by decide +kernel
theorem capT8_nosb : blockNoUnsafeSB capT8 5838 62 = true :=
  capT8_nosb_5838

private theorem capT9_5903 : rows capT9 5903 62 = true := by decide +kernel
theorem capT9_valid : Valid capT9 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT9 5903 62 capT9_5903⟩
private theorem capT9_nosb_5903 : blockNoUnsafeSB capT9 5903 62 = true := by decide +kernel
theorem capT9_nosb : blockNoUnsafeSB capT9 5903 62 = true :=
  capT9_nosb_5903

private theorem capT10_5968 : rows capT10 5968 62 = true := by decide +kernel
theorem capT10_valid : Valid capT10 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT10 5968 62 capT10_5968⟩
private theorem capT10_nosb_5968 : blockNoUnsafeSB capT10 5968 62 = true := by decide +kernel
theorem capT10_nosb : blockNoUnsafeSB capT10 5968 62 = true :=
  capT10_nosb_5968

private theorem capT11_6033 : rows capT11 6033 62 = true := by decide +kernel
theorem capT11_valid : Valid capT11 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT11 6033 62 capT11_6033⟩
private theorem capT11_nosb_6033 : blockNoUnsafeSB capT11 6033 62 = true := by decide +kernel
theorem capT11_nosb : blockNoUnsafeSB capT11 6033 62 = true :=
  capT11_nosb_6033

private theorem capT12_6098 : rows capT12 6098 62 = true := by decide +kernel
theorem capT12_valid : Valid capT12 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT12 6098 62 capT12_6098⟩
private theorem capT12_nosb_6098 : blockNoUnsafeSB capT12 6098 62 = true := by decide +kernel
theorem capT12_nosb : blockNoUnsafeSB capT12 6098 62 = true :=
  capT12_nosb_6098

private theorem capT13_6163 : rows capT13 6163 62 = true := by decide +kernel
theorem capT13_valid : Valid capT13 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT13 6163 62 capT13_6163⟩
private theorem capT13_nosb_6163 : blockNoUnsafeSB capT13 6163 62 = true := by decide +kernel
theorem capT13_nosb : blockNoUnsafeSB capT13 6163 62 = true :=
  capT13_nosb_6163

private theorem capT14_6228 : rows capT14 6228 62 = true := by decide +kernel
theorem capT14_valid : Valid capT14 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT14 6228 62 capT14_6228⟩
private theorem capT14_nosb_6228 : blockNoUnsafeSB capT14 6228 62 = true := by decide +kernel
theorem capT14_nosb : blockNoUnsafeSB capT14 6228 62 = true :=
  capT14_nosb_6228

private theorem capT15_6293 : rows capT15 6293 62 = true := by decide +kernel
theorem capT15_valid : Valid capT15 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT15 6293 62 capT15_6293⟩
private theorem capT15_nosb_6293 : blockNoUnsafeSB capT15 6293 62 = true := by decide +kernel
theorem capT15_nosb : blockNoUnsafeSB capT15 6293 62 = true :=
  capT15_nosb_6293

private theorem capT16_6358 : rows capT16 6358 62 = true := by decide +kernel
theorem capT16_valid : Valid capT16 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT16 6358 62 capT16_6358⟩
private theorem capT16_nosb_6358 : blockNoUnsafeSB capT16 6358 62 = true := by decide +kernel
theorem capT16_nosb : blockNoUnsafeSB capT16 6358 62 = true :=
  capT16_nosb_6358

private theorem capT17_6423 : rows capT17 6423 62 = true := by decide +kernel
theorem capT17_valid : Valid capT17 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT17 6423 62 capT17_6423⟩
private theorem capT17_nosb_6423 : blockNoUnsafeSB capT17 6423 62 = true := by decide +kernel
theorem capT17_nosb : blockNoUnsafeSB capT17 6423 62 = true :=
  capT17_nosb_6423

private theorem capT18_6488 : rows capT18 6488 62 = true := by decide +kernel
theorem capT18_valid : Valid capT18 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT18 6488 62 capT18_6488⟩
private theorem capT18_nosb_6488 : blockNoUnsafeSB capT18 6488 62 = true := by decide +kernel
theorem capT18_nosb : blockNoUnsafeSB capT18 6488 62 = true :=
  capT18_nosb_6488

private theorem capT19_6553 : rows capT19 6553 62 = true := by decide +kernel
theorem capT19_valid : Valid capT19 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT19 6553 62 capT19_6553⟩
private theorem capT19_nosb_6553 : blockNoUnsafeSB capT19 6553 62 = true := by decide +kernel
theorem capT19_nosb : blockNoUnsafeSB capT19 6553 62 = true :=
  capT19_nosb_6553

private theorem capT20_6618 : rows capT20 6618 62 = true := by decide +kernel
theorem capT20_valid : Valid capT20 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT20 6618 62 capT20_6618⟩
private theorem capT20_nosb_6618 : blockNoUnsafeSB capT20 6618 62 = true := by decide +kernel
theorem capT20_nosb : blockNoUnsafeSB capT20 6618 62 = true :=
  capT20_nosb_6618

private theorem capT21_6683 : rows capT21 6683 46 = true := by decide +kernel
theorem capT21_valid : Valid capT21 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capT21 6683 46 capT21_6683⟩
private theorem capT21_nosb_6683 : blockNoUnsafeSB capT21 6683 46 = true := by decide +kernel
theorem capT21_nosb : blockNoUnsafeSB capT21 6683 46 = true :=
  capT21_nosb_6683

private theorem capU0_6732 : rows capU0 6732 58 = true := by decide +kernel
theorem capU0_valid : Valid capU0 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capU0 6732 58 capU0_6732⟩
private theorem capU0_nosb_6732 : blockNoUnsafeSB capU0 6732 58 = true := by decide +kernel
theorem capU0_nosb : blockNoUnsafeSB capU0 6732 58 = true :=
  capU0_nosb_6732

private theorem capU1_6792 : rows capU1 6792 58 = true := by decide +kernel
theorem capU1_valid : Valid capU1 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capU1 6792 58 capU1_6792⟩
private theorem capU1_nosb_6792 : blockNoUnsafeSB capU1 6792 58 = true := by decide +kernel
theorem capU1_nosb : blockNoUnsafeSB capU1 6792 58 = true :=
  capU1_nosb_6792

private theorem capU2_6852 : rows capU2 6852 58 = true := by decide +kernel
theorem capU2_valid : Valid capU2 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capU2 6852 58 capU2_6852⟩
private theorem capU2_nosb_6852 : blockNoUnsafeSB capU2 6852 58 = true := by decide +kernel
theorem capU2_nosb : blockNoUnsafeSB capU2 6852 58 = true :=
  capU2_nosb_6852

private theorem capU3_6912 : rows capU3 6912 58 = true := by decide +kernel
theorem capU3_valid : Valid capU3 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capU3 6912 58 capU3_6912⟩
private theorem capU3_nosb_6912 : blockNoUnsafeSB capU3 6912 58 = true := by decide +kernel
theorem capU3_nosb : blockNoUnsafeSB capU3 6912 58 = true :=
  capU3_nosb_6912

private theorem capU4_6972 : rows capU4 6972 46 = true := by decide +kernel
theorem capU4_valid : Valid capU4 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capU4 6972 46 capU4_6972⟩
private theorem capU4_nosb_6972 : blockNoUnsafeSB capU4 6972 46 = true := by decide +kernel
theorem capU4_nosb : blockNoUnsafeSB capU4 6972 46 = true :=
  capU4_nosb_6972

private theorem capR_7018 : rows capR 7018 58 = true := by decide +kernel
theorem capR_valid : Valid capR :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capR 7018 58 capR_7018⟩
private theorem capR_nosb_7018 : blockNoUnsafeSB capR 7018 58 = true := by decide +kernel
theorem capR_nosb : blockNoUnsafeSB capR 7018 58 = true :=
  capR_nosb_7018

private theorem rootB_7076 : rows rootB 7076 19 = true := by decide +kernel
theorem rootB_valid : Valid rootB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec rootB 7076 19 rootB_7076⟩
end C19B
