import CommitGolfCandidate.C19B.Blocks

/-! Kernel reduction of the local conditions on all straight-line and forward-branch regions. -/
namespace C19B
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem scanStartB_38 : rows scanStartB 38 4 = true := by decide +kernel
theorem scanStartB_valid : Valid scanStartB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec scanStartB 38 4 scanStartB_38⟩

private theorem scanDfsB_5339 : rows scanDfsB 5339 128 = true := by decide +kernel
private theorem scanDfsB_5467 : rows scanDfsB 5467 128 = true := by decide +kernel
private theorem scanDfsB_5595 : rows scanDfsB 5595 128 = true := by decide +kernel
private theorem scanDfsB_5723 : rows scanDfsB 5723 128 = true := by decide +kernel
private theorem scanDfsB_5851 : rows scanDfsB 5851 128 = true := by decide +kernel
private theorem scanDfsB_5979 : rows scanDfsB 5979 128 = true := by decide +kernel
private theorem scanDfsB_6107 : rows scanDfsB 6107 128 = true := by decide +kernel
private theorem scanDfsB_6235 : rows scanDfsB 6235 128 = true := by decide +kernel
private theorem scanDfsB_6363 : rows scanDfsB 6363 128 = true := by decide +kernel
private theorem scanDfsB_6491 : rows scanDfsB 6491 128 = true := by decide +kernel
private theorem scanDfsB_6619 : rows scanDfsB 6619 128 = true := by decide +kernel
private theorem scanDfsB_6747 : rows scanDfsB 6747 128 = true := by decide +kernel
private theorem scanDfsB_6875 : rows scanDfsB 6875 128 = true := by decide +kernel
private theorem scanDfsB_7003 : rows scanDfsB 7003 128 = true := by decide +kernel
private theorem scanDfsB_7131 : rows scanDfsB 7131 128 = true := by decide +kernel
private theorem scanDfsB_7259 : rows scanDfsB 7259 128 = true := by decide +kernel
private theorem scanDfsB_7387 : rows scanDfsB 7387 128 = true := by decide +kernel
private theorem scanDfsB_7515 : rows scanDfsB 7515 128 = true := by decide +kernel
private theorem scanDfsB_7643 : rows scanDfsB 7643 128 = true := by decide +kernel
private theorem scanDfsB_7771 : rows scanDfsB 7771 128 = true := by decide +kernel
private theorem scanDfsB_7899 : rows scanDfsB 7899 128 = true := by decide +kernel
private theorem scanDfsB_8027 : rows scanDfsB 8027 128 = true := by decide +kernel
private theorem scanDfsB_8155 : rows scanDfsB 8155 128 = true := by decide +kernel
private theorem scanDfsB_8283 : rows scanDfsB 8283 128 = true := by decide +kernel
private theorem scanDfsB_8411 : rows scanDfsB 8411 128 = true := by decide +kernel
private theorem scanDfsB_8539 : rows scanDfsB 8539 128 = true := by decide +kernel
private theorem scanDfsB_8667 : rows scanDfsB 8667 128 = true := by decide +kernel
private theorem scanDfsB_8795 : rows scanDfsB 8795 128 = true := by decide +kernel
private theorem scanDfsB_8923 : rows scanDfsB 8923 128 = true := by decide +kernel
private theorem scanDfsB_9051 : rows scanDfsB 9051 128 = true := by decide +kernel
private theorem scanDfsB_9179 : rows scanDfsB 9179 128 = true := by decide +kernel
private theorem scanDfsB_9307 : rows scanDfsB 9307 128 = true := by decide +kernel
private theorem scanDfsB_9435 : rows scanDfsB 9435 128 = true := by decide +kernel
private theorem scanDfsB_9563 : rows scanDfsB 9563 128 = true := by decide +kernel
private theorem scanDfsB_9691 : rows scanDfsB 9691 128 = true := by decide +kernel
private theorem scanDfsB_9819 : rows scanDfsB 9819 128 = true := by decide +kernel
private theorem scanDfsB_9947 : rows scanDfsB 9947 128 = true := by decide +kernel
private theorem scanDfsB_10075 : rows scanDfsB 10075 128 = true := by decide +kernel
private theorem scanDfsB_10203 : rows scanDfsB 10203 128 = true := by decide +kernel
private theorem scanDfsB_10331 : rows scanDfsB 10331 128 = true := by decide +kernel
private theorem scanDfsB_10459 : rows scanDfsB 10459 128 = true := by decide +kernel
private theorem scanDfsB_10587 : rows scanDfsB 10587 128 = true := by decide +kernel
private theorem scanDfsB_10715 : rows scanDfsB 10715 128 = true := by decide +kernel
private theorem scanDfsB_10843 : rows scanDfsB 10843 128 = true := by decide +kernel
private theorem scanDfsB_10971 : rows scanDfsB 10971 128 = true := by decide +kernel
private theorem scanDfsB_11099 : rows scanDfsB 11099 128 = true := by decide +kernel
private theorem scanDfsB_11227 : rows scanDfsB 11227 128 = true := by decide +kernel
private theorem scanDfsB_11355 : rows scanDfsB 11355 128 = true := by decide +kernel
private theorem scanDfsB_11483 : rows scanDfsB 11483 128 = true := by decide +kernel
private theorem scanDfsB_11611 : rows scanDfsB 11611 128 = true := by decide +kernel
private theorem scanDfsB_11739 : rows scanDfsB 11739 128 = true := by decide +kernel
private theorem scanDfsB_11867 : rows scanDfsB 11867 128 = true := by decide +kernel
private theorem scanDfsB_11995 : rows scanDfsB 11995 128 = true := by decide +kernel
private theorem scanDfsB_12123 : rows scanDfsB 12123 128 = true := by decide +kernel
private theorem scanDfsB_12251 : rows scanDfsB 12251 128 = true := by decide +kernel
private theorem scanDfsB_12379 : rows scanDfsB 12379 128 = true := by decide +kernel
private theorem scanDfsB_12507 : rows scanDfsB 12507 128 = true := by decide +kernel
private theorem scanDfsB_12635 : rows scanDfsB 12635 128 = true := by decide +kernel
private theorem scanDfsB_12763 : rows scanDfsB 12763 128 = true := by decide +kernel
private theorem scanDfsB_12891 : rows scanDfsB 12891 128 = true := by decide +kernel
private theorem scanDfsB_13019 : rows scanDfsB 13019 128 = true := by decide +kernel
private theorem scanDfsB_13147 : rows scanDfsB 13147 128 = true := by decide +kernel
private theorem scanDfsB_13275 : rows scanDfsB 13275 128 = true := by decide +kernel
private theorem scanDfsB_13403 : rows scanDfsB 13403 128 = true := by decide +kernel
private theorem scanDfsB_13531 : rows scanDfsB 13531 128 = true := by decide +kernel
private theorem scanDfsB_13659 : rows scanDfsB 13659 128 = true := by decide +kernel
private theorem scanDfsB_13787 : rows scanDfsB 13787 128 = true := by decide +kernel
private theorem scanDfsB_13915 : rows scanDfsB 13915 128 = true := by decide +kernel
private theorem scanDfsB_14043 : rows scanDfsB 14043 128 = true := by decide +kernel
private theorem scanDfsB_14171 : rows scanDfsB 14171 112 = true := by decide +kernel
theorem scanDfsB_valid : Valid scanDfsB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec scanDfsB 5339 8944 (rows_join (p := 5339) (m := 8832) (n := 112) (rows_join (p := 5339) (m := 8704) (n := 128) (rows_join (p := 5339) (m := 8576) (n := 128) (rows_join (p := 5339) (m := 8448) (n := 128) (rows_join (p := 5339) (m := 8320) (n := 128) (rows_join (p := 5339) (m := 8192) (n := 128) (rows_join (p := 5339) (m := 8064) (n := 128) (rows_join (p := 5339) (m := 7936) (n := 128) (rows_join (p := 5339) (m := 7808) (n := 128) (rows_join (p := 5339) (m := 7680) (n := 128) (rows_join (p := 5339) (m := 7552) (n := 128) (rows_join (p := 5339) (m := 7424) (n := 128) (rows_join (p := 5339) (m := 7296) (n := 128) (rows_join (p := 5339) (m := 7168) (n := 128) (rows_join (p := 5339) (m := 7040) (n := 128) (rows_join (p := 5339) (m := 6912) (n := 128) (rows_join (p := 5339) (m := 6784) (n := 128) (rows_join (p := 5339) (m := 6656) (n := 128) (rows_join (p := 5339) (m := 6528) (n := 128) (rows_join (p := 5339) (m := 6400) (n := 128) (rows_join (p := 5339) (m := 6272) (n := 128) (rows_join (p := 5339) (m := 6144) (n := 128) (rows_join (p := 5339) (m := 6016) (n := 128) (rows_join (p := 5339) (m := 5888) (n := 128) (rows_join (p := 5339) (m := 5760) (n := 128) (rows_join (p := 5339) (m := 5632) (n := 128) (rows_join (p := 5339) (m := 5504) (n := 128) (rows_join (p := 5339) (m := 5376) (n := 128) (rows_join (p := 5339) (m := 5248) (n := 128) (rows_join (p := 5339) (m := 5120) (n := 128) (rows_join (p := 5339) (m := 4992) (n := 128) (rows_join (p := 5339) (m := 4864) (n := 128) (rows_join (p := 5339) (m := 4736) (n := 128) (rows_join (p := 5339) (m := 4608) (n := 128) (rows_join (p := 5339) (m := 4480) (n := 128) (rows_join (p := 5339) (m := 4352) (n := 128) (rows_join (p := 5339) (m := 4224) (n := 128) (rows_join (p := 5339) (m := 4096) (n := 128) (rows_join (p := 5339) (m := 3968) (n := 128) (rows_join (p := 5339) (m := 3840) (n := 128) (rows_join (p := 5339) (m := 3712) (n := 128) (rows_join (p := 5339) (m := 3584) (n := 128) (rows_join (p := 5339) (m := 3456) (n := 128) (rows_join (p := 5339) (m := 3328) (n := 128) (rows_join (p := 5339) (m := 3200) (n := 128) (rows_join (p := 5339) (m := 3072) (n := 128) (rows_join (p := 5339) (m := 2944) (n := 128) (rows_join (p := 5339) (m := 2816) (n := 128) (rows_join (p := 5339) (m := 2688) (n := 128) (rows_join (p := 5339) (m := 2560) (n := 128) (rows_join (p := 5339) (m := 2432) (n := 128) (rows_join (p := 5339) (m := 2304) (n := 128) (rows_join (p := 5339) (m := 2176) (n := 128) (rows_join (p := 5339) (m := 2048) (n := 128) (rows_join (p := 5339) (m := 1920) (n := 128) (rows_join (p := 5339) (m := 1792) (n := 128) (rows_join (p := 5339) (m := 1664) (n := 128) (rows_join (p := 5339) (m := 1536) (n := 128) (rows_join (p := 5339) (m := 1408) (n := 128) (rows_join (p := 5339) (m := 1280) (n := 128) (rows_join (p := 5339) (m := 1152) (n := 128) (rows_join (p := 5339) (m := 1024) (n := 128) (rows_join (p := 5339) (m := 896) (n := 128) (rows_join (p := 5339) (m := 768) (n := 128) (rows_join (p := 5339) (m := 640) (n := 128) (rows_join (p := 5339) (m := 512) (n := 128) (rows_join (p := 5339) (m := 384) (n := 128) (rows_join (p := 5339) (m := 256) (n := 128) (rows_join (p := 5339) (m := 128) (n := 128) scanDfsB_5339 scanDfsB_5467) scanDfsB_5595) scanDfsB_5723) scanDfsB_5851) scanDfsB_5979) scanDfsB_6107) scanDfsB_6235) scanDfsB_6363) scanDfsB_6491) scanDfsB_6619) scanDfsB_6747) scanDfsB_6875) scanDfsB_7003) scanDfsB_7131) scanDfsB_7259) scanDfsB_7387) scanDfsB_7515) scanDfsB_7643) scanDfsB_7771) scanDfsB_7899) scanDfsB_8027) scanDfsB_8155) scanDfsB_8283) scanDfsB_8411) scanDfsB_8539) scanDfsB_8667) scanDfsB_8795) scanDfsB_8923) scanDfsB_9051) scanDfsB_9179) scanDfsB_9307) scanDfsB_9435) scanDfsB_9563) scanDfsB_9691) scanDfsB_9819) scanDfsB_9947) scanDfsB_10075) scanDfsB_10203) scanDfsB_10331) scanDfsB_10459) scanDfsB_10587) scanDfsB_10715) scanDfsB_10843) scanDfsB_10971) scanDfsB_11099) scanDfsB_11227) scanDfsB_11355) scanDfsB_11483) scanDfsB_11611) scanDfsB_11739) scanDfsB_11867) scanDfsB_11995) scanDfsB_12123) scanDfsB_12251) scanDfsB_12379) scanDfsB_12507) scanDfsB_12635) scanDfsB_12763) scanDfsB_12891) scanDfsB_13019) scanDfsB_13147) scanDfsB_13275) scanDfsB_13403) scanDfsB_13531) scanDfsB_13659) scanDfsB_13787) scanDfsB_13915) scanDfsB_14043) scanDfsB_14171)⟩

private theorem scanTailB_4376 : rows scanTailB 4376 22 = true := by decide +kernel
theorem scanTailB_valid : Valid scanTailB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec scanTailB 4376 22 scanTailB_4376⟩

private theorem emptyB_1 : rows emptyB 1 5 = true := by decide +kernel
theorem emptyB_valid : Valid emptyB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec emptyB 1 5 emptyB_1⟩

private theorem startB_7 : rows startB 7 4 = true := by decide +kernel
theorem startB_valid : Valid startB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec startB 7 4 startB_7⟩

private theorem setup_12 : rows setup 12 1 = true := by decide +kernel
theorem setup_valid : Valid setup :=
  ⟨by decide +kernel, by decide +kernel, rows_spec setup 12 1 setup_12⟩

private theorem marks_13 : rows marks 13 23 = true := by decide +kernel
theorem marks_valid : Valid marks :=
  ⟨by decide +kernel, by decide +kernel, rows_spec marks 13 23 marks_13⟩

private theorem recordB1_4398 : rows recordB1 4398 1 = true := by decide +kernel
theorem recordB1_valid : Valid recordB1 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec recordB1 4398 1 recordB1_4398⟩

private theorem trampEvenB_302 : rows trampEvenB 302 31 = true := by decide +kernel
theorem trampEvenB_valid : Valid trampEvenB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec trampEvenB 302 31 trampEvenB_302⟩

private theorem trampOddB_340 : rows trampOddB 340 65 = true := by decide +kernel
theorem trampOddB_valid : Valid trampOddB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec trampOddB 340 65 trampOddB_340⟩

private theorem recordB2_4438 : rows recordB2 4438 128 = true := by decide +kernel
private theorem recordB2_4566 : rows recordB2 4566 128 = true := by decide +kernel
private theorem recordB2_4694 : rows recordB2 4694 128 = true := by decide +kernel
private theorem recordB2_4822 : rows recordB2 4822 128 = true := by decide +kernel
private theorem recordB2_4950 : rows recordB2 4950 128 = true := by decide +kernel
private theorem recordB2_5078 : rows recordB2 5078 44 = true := by decide +kernel
theorem recordB2_valid : Valid recordB2 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec recordB2 4438 684
    (rows_join (p := 4438) (m := 640) (n := 44) (rows_join (p := 4438) (m := 512) (n := 128) (rows_join (p := 4438) (m := 384) (n := 128) (rows_join (p := 4438) (m := 256) (n := 128) (rows_join (p := 4438) (m := 128) (n := 128) recordB2_4438
    recordB2_4566)
    recordB2_4694)
    recordB2_4822)
    recordB2_4950)
    recordB2_5078)⟩

private theorem recordB3_5181 : rows recordB3 5181 35 = true := by decide +kernel
theorem recordB3_valid : Valid recordB3 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec recordB3 5181 35 recordB3_5181⟩

private theorem advanceB_5217 : rows advanceB 5217 1 = true := by decide +kernel
theorem advanceB_valid : Valid advanceB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec advanceB 5217 1 advanceB_5217⟩

private theorem frontB_5223 : rows frontB 5223 49 = true := by decide +kernel
theorem frontB_valid : Valid frontB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec frontB 5223 49 frontB_5223⟩

private theorem padB_5274 : rows padB 5274 4 = true := by decide +kernel
theorem padB_valid : Valid padB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec padB 5274 4 padB_5274⟩

private theorem padTailB_14284 : rows padTailB 14284 3 = true := by decide +kernel
theorem padTailB_valid : Valid padTailB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec padTailB 14284 3 padTailB_14284⟩

private theorem loopAB_14287 : rows loopAB 14287 55 = true := by decide +kernel
theorem loopAB_valid : Valid loopAB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec loopAB 14287 55 loopAB_14287⟩

private theorem capB_5283 : rows capB 5283 8 = true := by decide +kernel
theorem capB_valid : Valid capB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capB 5283 8 capB_5283⟩

private theorem rootB_5293 : rows rootB 5293 19 = true := by decide +kernel
theorem rootB_valid : Valid rootB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec rootB 5293 19 rootB_5293⟩

private theorem rejectB_5313 : rows rejectB 5313 2 = true := by decide +kernel
theorem rejectB_valid : Valid rejectB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec rejectB 5313 2 rejectB_5313⟩

end C19B
