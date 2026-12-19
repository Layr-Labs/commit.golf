import CommitGolfCandidate.C19B.Blocks

/-! Kernel reduction of the local conditions on all straight-line and forward-branch regions. -/
namespace C19B
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem scan_36 : rows scan 36 128 = true := by decide +kernel
private theorem scan_164 : rows scan 164 128 = true := by decide +kernel
private theorem scan_292 : rows scan 292 128 = true := by decide +kernel
private theorem scan_420 : rows scan 420 128 = true := by decide +kernel
private theorem scan_548 : rows scan 548 128 = true := by decide +kernel
private theorem scan_676 : rows scan 676 128 = true := by decide +kernel
private theorem scan_804 : rows scan 804 128 = true := by decide +kernel
private theorem scan_932 : rows scan 932 128 = true := by decide +kernel
private theorem scan_1060 : rows scan 1060 128 = true := by decide +kernel
private theorem scan_1188 : rows scan 1188 128 = true := by decide +kernel
private theorem scan_1316 : rows scan 1316 128 = true := by decide +kernel
private theorem scan_1444 : rows scan 1444 128 = true := by decide +kernel
private theorem scan_1572 : rows scan 1572 128 = true := by decide +kernel
private theorem scan_1700 : rows scan 1700 128 = true := by decide +kernel
private theorem scan_1828 : rows scan 1828 128 = true := by decide +kernel
private theorem scan_1956 : rows scan 1956 128 = true := by decide +kernel
private theorem scan_2084 : rows scan 2084 128 = true := by decide +kernel
private theorem scan_2212 : rows scan 2212 128 = true := by decide +kernel
private theorem scan_2340 : rows scan 2340 128 = true := by decide +kernel
private theorem scan_2468 : rows scan 2468 128 = true := by decide +kernel
private theorem scan_2596 : rows scan 2596 128 = true := by decide +kernel
private theorem scan_2724 : rows scan 2724 128 = true := by decide +kernel
private theorem scan_2852 : rows scan 2852 128 = true := by decide +kernel
private theorem scan_2980 : rows scan 2980 128 = true := by decide +kernel
private theorem scan_3108 : rows scan 3108 128 = true := by decide +kernel
private theorem scan_3236 : rows scan 3236 128 = true := by decide +kernel
private theorem scan_3364 : rows scan 3364 128 = true := by decide +kernel
private theorem scan_3492 : rows scan 3492 128 = true := by decide +kernel
private theorem scan_3620 : rows scan 3620 128 = true := by decide +kernel
private theorem scan_3748 : rows scan 3748 128 = true := by decide +kernel
private theorem scan_3876 : rows scan 3876 128 = true := by decide +kernel
private theorem scan_4004 : rows scan 4004 128 = true := by decide +kernel
private theorem scan_4132 : rows scan 4132 128 = true := by decide +kernel
private theorem scan_4260 : rows scan 4260 128 = true := by decide +kernel
private theorem scan_4388 : rows scan 4388 10 = true := by decide +kernel
theorem scan_valid : Valid scan :=
  ⟨by decide +kernel, by decide +kernel, rows_spec scan 36 4362
    (rows_join (p := 36) (m := 4352) (n := 10) (rows_join (p := 36) (m := 4224) (n := 128) (rows_join (p := 36) (m := 4096) (n := 128) (rows_join (p := 36) (m := 3968) (n := 128) (rows_join (p := 36) (m := 3840) (n := 128) (rows_join (p := 36) (m := 3712) (n := 128) (rows_join (p := 36) (m := 3584) (n := 128) (rows_join (p := 36) (m := 3456) (n := 128) (rows_join (p := 36) (m := 3328) (n := 128) (rows_join (p := 36) (m := 3200) (n := 128) (rows_join (p := 36) (m := 3072) (n := 128) (rows_join (p := 36) (m := 2944) (n := 128) (rows_join (p := 36) (m := 2816) (n := 128) (rows_join (p := 36) (m := 2688) (n := 128) (rows_join (p := 36) (m := 2560) (n := 128) (rows_join (p := 36) (m := 2432) (n := 128) (rows_join (p := 36) (m := 2304) (n := 128) (rows_join (p := 36) (m := 2176) (n := 128) (rows_join (p := 36) (m := 2048) (n := 128) (rows_join (p := 36) (m := 1920) (n := 128) (rows_join (p := 36) (m := 1792) (n := 128) (rows_join (p := 36) (m := 1664) (n := 128) (rows_join (p := 36) (m := 1536) (n := 128) (rows_join (p := 36) (m := 1408) (n := 128) (rows_join (p := 36) (m := 1280) (n := 128) (rows_join (p := 36) (m := 1152) (n := 128) (rows_join (p := 36) (m := 1024) (n := 128) (rows_join (p := 36) (m := 896) (n := 128) (rows_join (p := 36) (m := 768) (n := 128) (rows_join (p := 36) (m := 640) (n := 128) (rows_join (p := 36) (m := 512) (n := 128) (rows_join (p := 36) (m := 384) (n := 128) (rows_join (p := 36) (m := 256) (n := 128) (rows_join (p := 36) (m := 128) (n := 128) scan_36
    scan_164)
    scan_292)
    scan_420)
    scan_548)
    scan_676)
    scan_804)
    scan_932)
    scan_1060)
    scan_1188)
    scan_1316)
    scan_1444)
    scan_1572)
    scan_1700)
    scan_1828)
    scan_1956)
    scan_2084)
    scan_2212)
    scan_2340)
    scan_2468)
    scan_2596)
    scan_2724)
    scan_2852)
    scan_2980)
    scan_3108)
    scan_3236)
    scan_3364)
    scan_3492)
    scan_3620)
    scan_3748)
    scan_3876)
    scan_4004)
    scan_4132)
    scan_4260)
    scan_4388)⟩

private theorem emptyB_1 : rows emptyB 1 5 = true := by decide +kernel
theorem emptyB_valid : Valid emptyB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec emptyB 1 5
    emptyB_1⟩

private theorem startB_7 : rows startB 7 4 = true := by decide +kernel
theorem startB_valid : Valid startB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec startB 7 4
    startB_7⟩

private theorem setup_12 : rows setup 12 1 = true := by decide +kernel
theorem setup_valid : Valid setup :=
  ⟨by decide +kernel, by decide +kernel, rows_spec setup 12 1
    setup_12⟩

private theorem marks_13 : rows marks 13 21 = true := by decide +kernel
theorem marks_valid : Valid marks :=
  ⟨by decide +kernel, by decide +kernel, rows_spec marks 13 21
    marks_13⟩

private theorem recordB1_4398 : rows recordB1 4398 9 = true := by decide +kernel
theorem recordB1_valid : Valid recordB1 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec recordB1 4398 9 recordB1_4398⟩

private theorem trampB_5316 : rows trampB 5316 22 = true := by decide +kernel
theorem trampB_valid : Valid trampB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec trampB 5316 22 trampB_5316⟩

private theorem recordB2_4412 : rows recordB2 4412 114 = true := by decide +kernel
private theorem recordB2_4526 : rows recordB2 4526 128 = true := by decide +kernel
private theorem recordB2_4654 : rows recordB2 4654 128 = true := by decide +kernel
private theorem recordB2_4782 : rows recordB2 4782 128 = true := by decide +kernel
private theorem recordB2_4910 : rows recordB2 4910 128 = true := by decide +kernel
private theorem recordB2_5038 : rows recordB2 5038 128 = true := by decide +kernel
private theorem recordB2_5166 : rows recordB2 5166 50 = true := by decide +kernel
theorem recordB2_valid : Valid recordB2 :=
  ⟨by decide +kernel, by decide +kernel, rows_spec recordB2 4412 804
    (rows_join (p := 4412) (m := 754) (n := 50) (rows_join (p := 4412) (m := 626) (n := 128) (rows_join (p := 4412) (m := 498) (n := 128) (rows_join (p := 4412) (m := 370) (n := 128) (rows_join (p := 4412) (m := 242) (n := 128) (rows_join (p := 4412) (m := 114) (n := 128) recordB2_4412
    recordB2_4526)
    recordB2_4654)
    recordB2_4782)
    recordB2_4910)
    recordB2_5038)
    recordB2_5166)⟩

private theorem advanceB_5217 : rows advanceB 5217 1 = true := by decide +kernel
theorem advanceB_valid : Valid advanceB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec advanceB 5217 1
    advanceB_5217⟩

private theorem frontB_5223 : rows frontB 5223 49 = true := by decide +kernel
theorem frontB_valid : Valid frontB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec frontB 5223 49
    frontB_5223⟩

private theorem padB_5274 : rows padB 5274 7 = true := by decide +kernel
theorem padB_valid : Valid padB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec padB 5274 7
    padB_5274⟩

private theorem capB_5283 : rows capB 5283 8 = true := by decide +kernel
theorem capB_valid : Valid capB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec capB 5283 8
    capB_5283⟩

private theorem rootB_5293 : rows rootB 5293 19 = true := by decide +kernel
theorem rootB_valid : Valid rootB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec rootB 5293 19
    rootB_5293⟩

private theorem rejectB_5313 : rows rejectB 5313 2 = true := by decide +kernel
theorem rejectB_valid : Valid rejectB :=
  ⟨by decide +kernel, by decide +kernel, rows_spec rejectB 5313 2
    rejectB_5313⟩

end C19B
