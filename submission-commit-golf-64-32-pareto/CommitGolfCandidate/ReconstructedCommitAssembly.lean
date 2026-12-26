import CommitGolfCandidate.ReconstructedCommitReceipts
import CommitGolfCandidate.ReconstructedCommitSchedule

namespace CommitGolfCandidate.Reconstruction.CommitAssembly
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 CommitControl CommitBlocks
open CommitSetup CommitSchedule CommitReceipts
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
attribute [local irreducible] ArtifactEncoding.decode

-- The statement for each body is universal in the incoming loop counter.
private theorem body8420 (c : Word) : Fragment im 8 8 0
    (At (addr 8420) c) (At (addr 8428) c) := by
  have h8420 := lineWord 8420 8428 8 0 c (by decide) (by decide) pc8420
  exact h8420

private theorem reset8428 : Fragment im 1 1 0 (StateAt 8428 0)
    (StateAt 8429 8192) := by
  apply set_counter 8428 0 8192 (.LUI .x20 2) (reads_at 8428 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body8429 (c : Word) : Fragment im 45096 133160 6144
    (At (addr 8429) c) (At (addr 53525) c) := by
  have h8429 := lineWord 8429 8431 2 0 c (by decide) (by decide) pc8429
  have h8431 := kind_reset im (addr 8431) c (reads_at 8431 _ rfl)
  have h8432 := lineWordC 8432 9200 2553 255 c (by decide) (by decide) pc8432
  have h9200 := lineWordC 9200 9968 2560 256 c (by decide) (by decide) pc9200
  have h9968 := lineWordC 9968 10736 2560 256 c (by decide) (by decide) pc9968
  have h10736 := lineWordC 10736 11504 2560 256 c (by decide) (by decide) pc10736
  have h11504 := lineWordC 11504 12272 2560 256 c (by decide) (by decide) pc11504
  have h12272 := lineWordC 12272 13040 2560 256 c (by decide) (by decide) pc12272
  have h13040 := lineWordC 13040 13808 2560 256 c (by decide) (by decide) pc13040
  have h13808 := lineWordC 13808 14576 2560 256 c (by decide) (by decide) pc13808
  have h14576 := lineWordC 14576 15344 2560 256 c (by decide) (by decide) pc14576
  have h15344 := lineWordC 15344 16112 2560 256 c (by decide) (by decide) pc15344
  have h16112 := lineWordC 16112 16880 2560 256 c (by decide) (by decide) pc16112
  have h16880 := lineWordC 16880 17648 2560 256 c (by decide) (by decide) pc16880
  have h17648 := lineWordC 17648 18416 2560 256 c (by decide) (by decide) pc17648
  have h18416 := lineWordC 18416 19184 2560 256 c (by decide) (by decide) pc18416
  have h19184 := lineWordC 19184 19952 2560 256 c (by decide) (by decide) pc19184
  have h19952 := lineWordC 19952 20720 2560 256 c (by decide) (by decide) pc19952
  have h20720 := lineWordC 20720 20722 9 1 c (by decide) (by decide) pc20720
  have h20720w := weaken h20720 (fun _ h => h.1)
  have h20722 := lineWord 20722 21490 2160 48 c (by decide) (by decide) pc20722
  have h21490 := lineWord 21490 22258 2160 48 c (by decide) (by decide) pc21490
  have h22258 := lineWord 22258 23026 2160 48 c (by decide) (by decide) pc22258
  have h23026 := lineWord 23026 23794 2160 48 c (by decide) (by decide) pc23026
  have h23794 := lineWord 23794 24562 2160 48 c (by decide) (by decide) pc23794
  have h24562 := lineWord 24562 25330 2131 47 c (by decide) (by decide) pc24562
  have h25330 := lineWord 25330 26098 2160 48 c (by decide) (by decide) pc25330
  have h26098 := lineWord 26098 26866 2160 48 c (by decide) (by decide) pc26098
  have h26866 := lineWord 26866 27634 2160 48 c (by decide) (by decide) pc26866
  have h27634 := lineWord 27634 28402 2160 48 c (by decide) (by decide) pc27634
  have h28402 := lineWord 28402 29170 2160 48 c (by decide) (by decide) pc28402
  have h29170 := lineWord 29170 29938 2160 48 c (by decide) (by decide) pc29170
  have h29938 := lineWord 29938 30706 2160 48 c (by decide) (by decide) pc29938
  have h30706 := lineWord 30706 31474 2160 48 c (by decide) (by decide) pc30706
  have h31474 := lineWord 31474 32242 2160 48 c (by decide) (by decide) pc31474
  have h32242 := lineWord 32242 33010 2160 48 c (by decide) (by decide) pc32242
  have h33010 := lineWord 33010 33778 2160 48 c (by decide) (by decide) pc33010
  have h33778 := lineWord 33778 34546 2160 48 c (by decide) (by decide) pc33778
  have h34546 := lineWord 34546 35314 2160 48 c (by decide) (by decide) pc34546
  have h35314 := lineWord 35314 36082 2160 48 c (by decide) (by decide) pc35314
  have h36082 := lineWord 36082 36850 2160 48 c (by decide) (by decide) pc36082
  have h36850 := lineWord 36850 37618 2160 48 c (by decide) (by decide) pc36850
  have h37618 := lineWord 37618 38386 2160 48 c (by decide) (by decide) pc37618
  have h38386 := lineWord 38386 39154 2160 48 c (by decide) (by decide) pc38386
  have h39154 := lineWord 39154 39922 2160 48 c (by decide) (by decide) pc39154
  have h39922 := lineWord 39922 40690 2160 48 c (by decide) (by decide) pc39922
  have h40690 := lineWord 40690 41458 2131 47 c (by decide) (by decide) pc40690
  have h41458 := lineWord 41458 42226 2160 48 c (by decide) (by decide) pc41458
  have h42226 := lineWord 42226 42994 2160 48 c (by decide) (by decide) pc42226
  have h42994 := lineWord 42994 43762 2160 48 c (by decide) (by decide) pc42994
  have h43762 := lineWord 43762 44530 2160 48 c (by decide) (by decide) pc43762
  have h44530 := lineWord 44530 45298 2160 48 c (by decide) (by decide) pc44530
  have h45298 := lineWord 45298 46066 2160 48 c (by decide) (by decide) pc45298
  have h46066 := lineWord 46066 46834 2160 48 c (by decide) (by decide) pc46066
  have h46834 := lineWord 46834 47602 2160 48 c (by decide) (by decide) pc46834
  have h47602 := lineWord 47602 48370 2160 48 c (by decide) (by decide) pc47602
  have h48370 := lineWord 48370 49138 2160 48 c (by decide) (by decide) pc48370
  have h49138 := lineWord 49138 49906 2160 48 c (by decide) (by decide) pc49138
  have h49906 := lineWord 49906 50674 2160 48 c (by decide) (by decide) pc49906
  have h50674 := lineWord 50674 51442 2160 48 c (by decide) (by decide) pc50674
  have h51442 := lineWord 51442 52210 2160 48 c (by decide) (by decide) pc51442
  have h52210 := lineWord 52210 52978 2160 48 c (by decide) (by decide) pc52210
  have h52978 := lineWord 52978 53525 1533 34 c (by decide) (by decide) pc52978
  exact (compose (compose (compose (compose (compose h8429 (compose h8431 h8432)) (compose (compose h9200 h9968) (compose h10736 h11504))) (compose (compose (compose h12272 h13040) (compose h13808 h14576)) (compose (compose h15344 h16112) (compose h16880 h17648)))) (compose (compose (compose (compose h18416 h19184) (compose h19952 h20720w)) (compose (compose h20722 h21490) (compose h22258 h23026))) (compose (compose (compose h23794 h24562) (compose h25330 h26098)) (compose (compose h26866 h27634) (compose h28402 h29170))))) (compose (compose (compose (compose h29938 (compose h30706 h31474)) (compose (compose h32242 h33010) (compose h33778 h34546))) (compose (compose (compose h35314 h36082) (compose h36850 h37618)) (compose (compose h38386 h39154) (compose h39922 h40690)))) (compose (compose (compose (compose h41458 h42226) (compose h42994 h43762)) (compose (compose h44530 h45298) (compose h46066 h46834))) (compose (compose (compose h47602 h48370) (compose h49138 h49906)) (compose (compose h50674 h51442) (compose h52210 h52978))))))

private theorem repeat8429 : Fragment im 369451007
    1090871295 50331648 (StateAt 8429 8192) (StateAt 53528 0) :=
  loop 8429 53525 8191 133160 6144 (by decide) 1916760
    body8429 (reads_at 53525 _ rfl) (reads_at 53526 _ rfl) (reads_at 53527 _ rfl) rfl

private theorem body53528 (c : Word) : Fragment im 8 8 0
    (At (addr 53528) c) (AtC (addr 53536) c) := by
  have h53528 := lineWord 53528 53529 1 0 c (by decide) (by decide) pc53528
  have h53529 := kind_reset im (addr 53529) c (reads_at 53529 _ rfl)
  have h53530 := lineWordC 53530 53536 6 0 c (by decide) (by decide) pc53530
  exact (compose h53528 (compose h53529 h53530))

private theorem reset53536 : Fragment im 1 1 0 (StateAtC 53536 0)
    (StateAtC 53537 16384) := by
  apply set_counterC 53536 0 16384 (.LUI .x20 4) (reads_at 53536 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body53537 (c : Word) : Fragment im 2 2 0
    (AtC (addr 53537) c) (AtC (addr 53539) c) := by
  have h53537 := lineWordC 53537 53539 2 0 c (by decide) (by decide) pc53537
  exact h53537

private theorem body53539 (c : Word) : Fragment im 3084 6668 512
    (AtC (addr 53539) c) (AtC (addr 56623) c) := by
  have h53539 := lineWordC 53539 54307 1664 128 c (by decide) (by decide) pc53539
  have h54307 := lineWordC 54307 55075 1657 127 c (by decide) (by decide) pc54307
  have h55075 := lineWordC 55075 55843 1664 128 c (by decide) (by decide) pc55075
  have h55843 := lineWordC 55843 56611 1657 127 c (by decide) (by decide) pc55843
  have h56611 := lineWordC 56611 56623 26 2 c (by decide) (by decide) pc56611
  exact (compose (compose h53539 h54307) (compose h55075 (compose h55843 h56611)))

private theorem repeat53539 : Fragment im 50577407
    109297663 8388608 (StateAtC 53539 16384) (StateAtC 56626 0) :=
  loopC 53539 56623 16383 6668 512 (by decide) 2084808
    body53539 (reads_at 56623 _ rfl) (reads_at 56624 _ rfl) (reads_at 56625 _ rfl) rfl

private theorem body56626 (c : Word) : Fragment im 6 6 0
    (AtC (addr 56626) c) (AtC (addr 56632) c) := by
  have h56626 := lineWordC 56626 56632 6 0 c (by decide) (by decide) pc56626
  exact h56626

private theorem reset56632 : Fragment im 1 1 0 (StateAtC 56632 0)
    (StateAtC 56633 8192) := by
  apply set_counterC 56632 0 8192 (.LUI .x20 2) (reads_at 56632 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body56633 (c : Word) : Fragment im 2 2 0
    (AtC (addr 56633) c) (AtC (addr 56635) c) := by
  have h56633 := lineWordC 56633 56635 2 0 c (by decide) (by decide) pc56633
  exact h56633

private theorem body56635 (c : Word) : Fragment im 3084 6668 512
    (AtC (addr 56635) c) (AtC (addr 59719) c) := by
  have h56635 := lineWordC 56635 57403 1664 128 c (by decide) (by decide) pc56635
  have h57403 := lineWordC 57403 58171 1657 127 c (by decide) (by decide) pc57403
  have h58171 := lineWordC 58171 58939 1664 128 c (by decide) (by decide) pc58171
  have h58939 := lineWordC 58939 59707 1657 127 c (by decide) (by decide) pc58939
  have h59707 := lineWordC 59707 59719 26 2 c (by decide) (by decide) pc59707
  exact (compose (compose h56635 h57403) (compose h58171 (compose h58939 h59707)))

private theorem repeat56635 : Fragment im 25288703
    54648831 4194304 (StateAtC 56635 8192) (StateAtC 59722 0) :=
  loopC 56635 59719 8191 6668 512 (by decide) 2084808
    body56635 (reads_at 59719 _ rfl) (reads_at 59720 _ rfl) (reads_at 59721 _ rfl) rfl

private theorem body59722 (c : Word) : Fragment im 6 6 0
    (AtC (addr 59722) c) (AtC (addr 59728) c) := by
  have h59722 := lineWordC 59722 59728 6 0 c (by decide) (by decide) pc59722
  exact h59722

private theorem reset59728 : Fragment im 1 1 0 (StateAtC 59728 0)
    (StateAtC 59729 4096) := by
  apply set_counterC 59728 0 4096 (.LUI .x20 1) (reads_at 59728 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body59729 (c : Word) : Fragment im 2 2 0
    (AtC (addr 59729) c) (AtC (addr 59731) c) := by
  have h59729 := lineWordC 59729 59731 2 0 c (by decide) (by decide) pc59729
  exact h59729

private theorem body59731 (c : Word) : Fragment im 3084 6668 512
    (AtC (addr 59731) c) (AtC (addr 62815) c) := by
  have h59731 := lineWordC 59731 60499 1664 128 c (by decide) (by decide) pc59731
  have h60499 := lineWordC 60499 61267 1657 127 c (by decide) (by decide) pc60499
  have h61267 := lineWordC 61267 62035 1664 128 c (by decide) (by decide) pc61267
  have h62035 := lineWordC 62035 62803 1657 127 c (by decide) (by decide) pc62035
  have h62803 := lineWordC 62803 62815 26 2 c (by decide) (by decide) pc62803
  exact (compose (compose h59731 h60499) (compose h61267 (compose h62035 h62803)))

private theorem repeat59731 : Fragment im 12644351
    27324415 2097152 (StateAtC 59731 4096) (StateAtC 62818 0) :=
  loopC 59731 62815 4095 6668 512 (by decide) 2084808
    body59731 (reads_at 62815 _ rfl) (reads_at 62816 _ rfl) (reads_at 62817 _ rfl) rfl

private theorem body62818 (c : Word) : Fragment im 6 6 0
    (AtC (addr 62818) c) (AtC (addr 62824) c) := by
  have h62818 := lineWordC 62818 62824 6 0 c (by decide) (by decide) pc62818
  exact h62818

private theorem reset62824 : Fragment im 1 1 0 (StateAtC 62824 0)
    (StateAtC 62825 1) := by
  apply set_counterC 62824 0 1 (.ADDI .x20 .x0 1) (reads_at 62824 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem reset62825 : Fragment im 1 1 0 (StateAtC 62825 1)
    (StateAtC 62826 2048) := by
  apply set_counterC 62825 1 2048 (.SLLI .x20 .x20 11) (reads_at 62825 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  change s.getReg .x20 <<< 11 = _
  rw [hs.2.2]; rfl

private theorem body62826 (c : Word) : Fragment im 2 2 0
    (AtC (addr 62826) c) (AtC (addr 62828) c) := by
  have h62826 := lineWordC 62826 62828 2 0 c (by decide) (by decide) pc62826
  exact h62826

private theorem body62828 (c : Word) : Fragment im 4108 11276 1024
    (AtC (addr 62828) c) (AtC (addr 66936) c) := by
  have h62828 := lineWordC 62828 63596 2112 192 c (by decide) (by decide) pc62828
  have h63596 := lineWordC 63596 64364 2112 192 c (by decide) (by decide) pc63596
  have h64364 := lineWordC 64364 65132 2098 190 c (by decide) (by decide) pc64364
  have h65132 := lineWordC 65132 65900 2112 192 c (by decide) (by decide) pc65132
  have h65900 := lineWordC 65900 66668 2112 192 c (by decide) (by decide) pc65900
  have h66668 := lineWordC 66668 66936 730 66 c (by decide) (by decide) pc66668
  exact (compose (compose h62828 (compose h63596 h64364)) (compose h65132 (compose h65900 h66668)))

private theorem repeat62828 : Fragment im 8419327
    23099391 2097152 (StateAtC 62828 2048) (StateAtC 66939 0) :=
  loopC 62828 66936 2047 11276 1024 (by decide) 2080712
    body62828 (reads_at 66936 _ rfl) (reads_at 66937 _ rfl) (reads_at 66938 _ rfl) rfl

private theorem body66939 (c : Word) : Fragment im 6 6 0
    (AtC (addr 66939) c) (AtC (addr 66945) c) := by
  have h66939 := lineWordC 66939 66945 6 0 c (by decide) (by decide) pc66939
  exact h66939

private theorem reset66945 : Fragment im 1 1 0 (StateAtC 66945 0)
    (StateAtC 66946 1024) := by
  apply set_counterC 66945 0 1024 (.ADDI .x20 .x0 1024) (reads_at 66945 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body66946 (c : Word) : Fragment im 3 3 0
    (AtC (addr 66946) c) (AtC (addr 66949) c) := by
  have h66946 := lineWordC 66946 66949 3 0 c (by decide) (by decide) pc66946
  exact h66946

private theorem body66949 (c : Word) : Fragment im 5132 21004 2048
    (AtC (addr 66949) c) (AtC (addr 72081) c) := by
  have h66949 := lineWordC 66949 67717 3152 308 c (by decide) (by decide) pc66949
  have h67717 := lineWordC 67717 68485 3134 305 c (by decide) (by decide) pc67717
  have h68485 := lineWordC 68485 69253 3148 307 c (by decide) (by decide) pc68485
  have h69253 := lineWordC 69253 70021 3145 307 c (by decide) (by decide) pc69253
  have h70021 := lineWordC 70021 70789 3141 306 c (by decide) (by decide) pc70021
  have h70789 := lineWordC 70789 71557 3145 307 c (by decide) (by decide) pc70789
  have h71557 := lineWordC 71557 72081 2139 208 c (by decide) (by decide) pc71557
  exact (compose (compose h66949 (compose h67717 h68485)) (compose (compose h69253 h70021) (compose h70789 h71557)))

private theorem repeat66949 : Fragment im 5258239
    21511167 2097152 (StateAtC 66949 1024) (StateAtC 72084 0) :=
  loopC 66949 72081 1023 21004 2048 (by decide) 2076616
    body66949 (reads_at 72081 _ rfl) (reads_at 72082 _ rfl) (reads_at 72083 _ rfl) rfl

private theorem body72084 (c : Word) : Fragment im 6 6 0
    (AtC (addr 72084) c) (AtC (addr 72090) c) := by
  have h72084 := lineWordC 72084 72090 6 0 c (by decide) (by decide) pc72084
  exact h72084

private theorem reset72090 : Fragment im 1 1 0 (StateAtC 72090 0)
    (StateAtC 72091 512) := by
  apply set_counterC 72090 0 512 (.ADDI .x20 .x0 512) (reads_at 72090 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body72091 (c : Word) : Fragment im 4 4 0
    (AtC (addr 72091) c) (AtC (addr 72095) c) := by
  have h72091 := lineWordC 72091 72095 4 0 c (by decide) (by decide) pc72091
  exact h72091

private theorem body72095 (c : Word) : Fragment im 5644 21516 2048
    (AtC (addr 72095) c) (AtC (addr 77739) c) := by
  have h72095 := lineWordC 72095 72863 2935 280 c (by decide) (by decide) pc72095
  have h72863 := lineWordC 72863 73631 2917 277 c (by decide) (by decide) pc72863
  have h73631 := lineWordC 73631 74399 2931 279 c (by decide) (by decide) pc73631
  have h74399 := lineWordC 74399 75167 2935 280 c (by decide) (by decide) pc74399
  have h75167 := lineWordC 75167 75935 2917 277 c (by decide) (by decide) pc75167
  have h75935 := lineWordC 75935 76703 2931 279 c (by decide) (by decide) pc75935
  have h76703 := lineWordC 76703 77471 2935 280 c (by decide) (by decide) pc76703
  have h77471 := lineWordC 77471 77739 1015 96 c (by decide) (by decide) pc77471
  exact (compose (compose (compose h72095 h72863) (compose h73631 h74399)) (compose (compose h75167 h75935) (compose h76703 h77471)))

private theorem repeat72095 : Fragment im 2891263
    11017727 1048576 (StateAtC 72095 512) (StateAtC 77742 0) :=
  loopC 72095 77739 511 21516 2048 (by decide) 2074568
    body72095 (reads_at 77739 _ rfl) (reads_at 77740 _ rfl) (reads_at 77741 _ rfl) rfl

private theorem body77742 (c : Word) : Fragment im 6 6 0
    (AtC (addr 77742) c) (AtC (addr 77748) c) := by
  have h77742 := lineWordC 77742 77748 6 0 c (by decide) (by decide) pc77742
  exact h77742

private theorem reset77748 : Fragment im 1 1 0 (StateAtC 77748 0)
    (StateAtC 77749 256) := by
  apply set_counterC 77748 0 256 (.ADDI .x20 .x0 256) (reads_at 77748 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body77749 (c : Word) : Fragment im 4 4 0
    (AtC (addr 77749) c) (AtC (addr 77753) c) := by
  have h77749 := lineWordC 77749 77753 4 0 c (by decide) (by decide) pc77749
  exact h77749

private theorem body77753 (c : Word) : Fragment im 6668 29708 3072
    (AtC (addr 77753) c) (AtC (addr 84421) c) := by
  have h77753 := lineWordC 77753 78521 3423 354 c (by decide) (by decide) pc77753
  have h78521 := lineWordC 78521 79289 3423 354 c (by decide) (by decide) pc78521
  have h79289 := lineWordC 79289 80057 3423 354 c (by decide) (by decide) pc79289
  have h80057 := lineWordC 80057 80825 3423 354 c (by decide) (by decide) pc80057
  have h80825 := lineWordC 80825 81593 3423 354 c (by decide) (by decide) pc80825
  have h81593 := lineWordC 81593 82361 3423 354 c (by decide) (by decide) pc81593
  have h82361 := lineWordC 82361 83129 3420 354 c (by decide) (by decide) pc82361
  have h83129 := lineWordC 83129 83897 3423 354 c (by decide) (by decide) pc83129
  have h83897 := lineWordC 83897 84421 2327 240 c (by decide) (by decide) pc83897
  exact (compose (compose (compose h77753 h78521) (compose h79289 h80057)) (compose (compose h80825 h81593) (compose h82361 (compose h83129 h83897))))

private theorem repeat77753 : Fragment im 1707775
    7606015 786432 (StateAtC 77753 256) (StateAtC 84424 0) :=
  loopC 77753 84421 255 29708 3072 (by decide) 2070472
    body77753 (reads_at 84421 _ rfl) (reads_at 84422 _ rfl) (reads_at 84423 _ rfl) rfl

private theorem body84424 (c : Word) : Fragment im 6 6 0
    (AtC (addr 84424) c) (AtC (addr 84430) c) := by
  have h84424 := lineWordC 84424 84430 6 0 c (by decide) (by decide) pc84424
  exact h84424

private theorem reset84430 : Fragment im 1 1 0 (StateAtC 84430 0)
    (StateAtC 84431 128) := by
  apply set_counterC 84430 0 128 (.ADDI .x20 .x0 128) (reads_at 84430 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body84431 (c : Word) : Fragment im 4 4 0
    (AtC (addr 84431) c) (AtC (addr 84435) c) := by
  have h84431 := lineWordC 84431 84435 4 0 c (by decide) (by decide) pc84431
  exact h84431

private theorem body84435 (c : Word) : Fragment im 6668 29708 3072
    (AtC (addr 84435) c) (AtC (addr 91103) c) := by
  have h84435 := lineWordC 84435 85203 3423 354 c (by decide) (by decide) pc84435
  have h85203 := lineWordC 85203 85971 3423 354 c (by decide) (by decide) pc85203
  have h85971 := lineWordC 85971 86739 3423 354 c (by decide) (by decide) pc85971
  have h86739 := lineWordC 86739 87507 3423 354 c (by decide) (by decide) pc86739
  have h87507 := lineWordC 87507 88275 3423 354 c (by decide) (by decide) pc87507
  have h88275 := lineWordC 88275 89043 3423 354 c (by decide) (by decide) pc88275
  have h89043 := lineWordC 89043 89811 3420 354 c (by decide) (by decide) pc89043
  have h89811 := lineWordC 89811 90579 3423 354 c (by decide) (by decide) pc89811
  have h90579 := lineWordC 90579 91103 2327 240 c (by decide) (by decide) pc90579
  exact (compose (compose (compose h84435 h85203) (compose h85971 h86739)) (compose (compose h87507 h88275) (compose h89043 (compose h89811 h90579))))

private theorem repeat84435 : Fragment im 853887
    3803007 393216 (StateAtC 84435 128) (StateAtC 91106 0) :=
  loopC 84435 91103 127 29708 3072 (by decide) 2070472
    body84435 (reads_at 91103 _ rfl) (reads_at 91104 _ rfl) (reads_at 91105 _ rfl) rfl

private theorem body91106 (c : Word) : Fragment im 6 6 0
    (AtC (addr 91106) c) (AtC (addr 91112) c) := by
  have h91106 := lineWordC 91106 91112 6 0 c (by decide) (by decide) pc91106
  exact h91106

private theorem reset91112 : Fragment im 1 1 0 (StateAtC 91112 0)
    (StateAtC 91113 64) := by
  apply set_counterC 91112 0 64 (.ADDI .x20 .x0 64) (reads_at 91112 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body91113 (c : Word) : Fragment im 4 4 0
    (AtC (addr 91113) c) (AtC (addr 91117) c) := by
  have h91113 := lineWordC 91113 91117 4 0 c (by decide) (by decide) pc91113
  exact h91113

private theorem body91117 (c : Word) : Fragment im 7180 33804 3584
    (AtC (addr 91117) c) (AtC (addr 98297) c) := by
  have h91117 := lineWordC 91117 91885 3625 385 c (by decide) (by decide) pc91117
  have h91885 := lineWordC 91885 92653 3614 383 c (by decide) (by decide) pc91885
  have h92653 := lineWordC 92653 93421 3600 381 c (by decide) (by decide) pc92653
  have h93421 := lineWordC 93421 94189 3621 384 c (by decide) (by decide) pc93421
  have h94189 := lineWordC 94189 94957 3625 385 c (by decide) (by decide) pc94189
  have h94957 := lineWordC 94957 95725 3614 383 c (by decide) (by decide) pc94957
  have h95725 := lineWordC 95725 96493 3614 383 c (by decide) (by decide) pc95725
  have h96493 := lineWordC 96493 97261 3607 382 c (by decide) (by decide) pc96493
  have h97261 := lineWordC 97261 98029 3628 385 c (by decide) (by decide) pc97261
  have h98029 := lineWordC 98029 98297 1256 133 c (by decide) (by decide) pc98029
  exact (compose (compose (compose h91117 h91885) (compose h92653 (compose h93421 h94189))) (compose (compose h94957 h95725) (compose h96493 (compose h97261 h98029))))

private theorem repeat91117 : Fragment im 459711
    2163647 229376 (StateAtC 91117 64) (StateAtC 98300 0) :=
  loopC 91117 98297 63 33804 3584 (by decide) 2068424
    body91117 (reads_at 98297 _ rfl) (reads_at 98298 _ rfl) (reads_at 98299 _ rfl) rfl

private theorem body98300 (c : Word) : Fragment im 6 6 0
    (AtC (addr 98300) c) (AtC (addr 98306) c) := by
  have h98300 := lineWordC 98300 98306 6 0 c (by decide) (by decide) pc98300
  exact h98300

private theorem reset98306 : Fragment im 1 1 0 (StateAtC 98306 0)
    (StateAtC 98307 32) := by
  apply set_counterC 98306 0 32 (.ADDI .x20 .x0 32) (reads_at 98306 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body98307 (c : Word) : Fragment im 4 4 0
    (AtC (addr 98307) c) (AtC (addr 98311) c) := by
  have h98307 := lineWordC 98307 98311 4 0 c (by decide) (by decide) pc98307
  exact h98307

private theorem body98311 (c : Word) : Fragment im 6668 29708 3072
    (AtC (addr 98311) c) (AtC (addr 104979) c) := by
  have h98311 := lineWordC 98311 99079 3423 354 c (by decide) (by decide) pc98311
  have h99079 := lineWordC 99079 99847 3423 354 c (by decide) (by decide) pc99079
  have h99847 := lineWordC 99847 100615 3423 354 c (by decide) (by decide) pc99847
  have h100615 := lineWordC 100615 101383 3423 354 c (by decide) (by decide) pc100615
  have h101383 := lineWordC 101383 102151 3423 354 c (by decide) (by decide) pc101383
  have h102151 := lineWordC 102151 102919 3423 354 c (by decide) (by decide) pc102151
  have h102919 := lineWordC 102919 103687 3420 354 c (by decide) (by decide) pc102919
  have h103687 := lineWordC 103687 104455 3423 354 c (by decide) (by decide) pc103687
  have h104455 := lineWordC 104455 104979 2327 240 c (by decide) (by decide) pc104455
  exact (compose (compose (compose h98311 h99079) (compose h99847 h100615)) (compose (compose h101383 h102151) (compose h102919 (compose h103687 h104455))))

private theorem repeat98311 : Fragment im 213471
    950751 98304 (StateAtC 98311 32) (StateAtC 104982 0) :=
  loopC 98311 104979 31 29708 3072 (by decide) 2070472
    body98311 (reads_at 104979 _ rfl) (reads_at 104980 _ rfl) (reads_at 104981 _ rfl) rfl

private theorem body104982 (c : Word) : Fragment im 6 6 0
    (AtC (addr 104982) c) (AtC (addr 104988) c) := by
  have h104982 := lineWordC 104982 104988 6 0 c (by decide) (by decide) pc104982
  exact h104982

private theorem reset104988 : Fragment im 1 1 0 (StateAtC 104988 0)
    (StateAtC 104989 16) := by
  apply set_counterC 104988 0 16 (.ADDI .x20 .x0 16) (reads_at 104988 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body104989 (c : Word) : Fragment im 4 4 0
    (AtC (addr 104989) c) (AtC (addr 104993) c) := by
  have h104989 := lineWordC 104989 104993 4 0 c (by decide) (by decide) pc104989
  exact h104989

private theorem body104993 (c : Word) : Fragment im 7692 37900 4096
    (AtC (addr 104993) c) (AtC (addr 112685) c) := by
  have h104993 := lineWordC 104993 105761 3777 408 c (by decide) (by decide) pc104993
  have h105761 := lineWordC 105761 106529 3784 409 c (by decide) (by decide) pc105761
  have h106529 := lineWordC 106529 107297 3784 409 c (by decide) (by decide) pc106529
  have h107297 := lineWordC 107297 108065 3791 410 c (by decide) (by decide) pc107297
  have h108065 := lineWordC 108065 108833 3798 411 c (by decide) (by decide) pc108065
  have h108833 := lineWordC 108833 109601 3784 409 c (by decide) (by decide) pc108833
  have h109601 := lineWordC 109601 110369 3780 408 c (by decide) (by decide) pc109601
  have h110369 := lineWordC 110369 111137 3777 408 c (by decide) (by decide) pc110369
  have h111137 := lineWordC 111137 111905 3777 408 c (by decide) (by decide) pc111137
  have h111905 := lineWordC 111905 112673 3784 409 c (by decide) (by decide) pc111905
  have h112673 := lineWordC 112673 112685 64 7 c (by decide) (by decide) pc112673
  exact (compose (compose (compose h104993 h105761) (compose h106529 (compose h107297 h108065))) (compose (compose h108833 (compose h109601 h110369)) (compose h111137 (compose h111905 h112673))))

private theorem repeat104993 : Fragment im 123119
    606447 65536 (StateAtC 104993 16) (StateAtC 112688 0) :=
  loopC 104993 112685 15 37900 4096 (by decide) 2066376
    body104993 (reads_at 112685 _ rfl) (reads_at 112686 _ rfl) (reads_at 112687 _ rfl) rfl

private theorem body112688 (c : Word) : Fragment im 6 6 0
    (AtC (addr 112688) c) (AtC (addr 112694) c) := by
  have h112688 := lineWordC 112688 112694 6 0 c (by decide) (by decide) pc112688
  exact h112688

private theorem reset112694 : Fragment im 1 1 0 (StateAtC 112694 0)
    (StateAtC 112695 8) := by
  apply set_counterC 112694 0 8 (.ADDI .x20 .x0 8) (reads_at 112694 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body112695 (c : Word) : Fragment im 4 4 0
    (AtC (addr 112695) c) (AtC (addr 112699) c) := by
  have h112695 := lineWordC 112695 112699 4 0 c (by decide) (by decide) pc112695
  exact h112695

private theorem body112699 (c : Word) : Fragment im 8204 41996 4608
    (AtC (addr 112699) c) (AtC (addr 120903) c) := by
  have h112699 := lineWordC 112699 113467 3936 432 c (by decide) (by decide) pc112699
  have h113467 := lineWordC 113467 114235 3936 432 c (by decide) (by decide) pc113467
  have h114235 := lineWordC 114235 115003 3933 432 c (by decide) (by decide) pc114235
  have h115003 := lineWordC 115003 115771 3936 432 c (by decide) (by decide) pc115003
  have h115771 := lineWordC 115771 116539 3929 431 c (by decide) (by decide) pc115771
  have h116539 := lineWordC 116539 117307 3922 430 c (by decide) (by decide) pc116539
  have h117307 := lineWordC 117307 118075 3929 431 c (by decide) (by decide) pc117307
  have h118075 := lineWordC 118075 118843 3936 432 c (by decide) (by decide) pc118075
  have h118843 := lineWordC 118843 119611 3922 430 c (by decide) (by decide) pc118843
  have h119611 := lineWordC 119611 120379 3929 431 c (by decide) (by decide) pc119611
  have h120379 := lineWordC 120379 120903 2688 295 c (by decide) (by decide) pc120379
  exact (compose (compose (compose h112699 h113467) (compose h114235 (compose h115003 h115771))) (compose (compose h116539 (compose h117307 h118075)) (compose h118843 (compose h119611 h120379))))

private theorem repeat112699 : Fragment im 65655
    335991 36864 (StateAtC 112699 8) (StateAtC 120906 0) :=
  loopC 112699 120903 7 41996 4608 (by decide) 2064328
    body112699 (reads_at 120903 _ rfl) (reads_at 120904 _ rfl) (reads_at 120905 _ rfl) rfl

private theorem body120906 (c : Word) : Fragment im 6 6 0
    (AtC (addr 120906) c) (AtC (addr 120912) c) := by
  have h120906 := lineWordC 120906 120912 6 0 c (by decide) (by decide) pc120906
  exact h120906

private theorem reset120912 : Fragment im 1 1 0 (StateAtC 120912 0)
    (StateAtC 120913 4) := by
  apply set_counterC 120912 0 4 (.ADDI .x20 .x0 4) (reads_at 120912 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body120913 (c : Word) : Fragment im 4 4 0
    (AtC (addr 120913) c) (AtC (addr 120917) c) := by
  have h120913 := lineWordC 120913 120917 4 0 c (by decide) (by decide) pc120913
  exact h120913

private theorem body120917 (c : Word) : Fragment im 8204 41996 4608
    (AtC (addr 120917) c) (AtC (addr 129121) c) := by
  have h120917 := lineWordC 120917 121685 3936 432 c (by decide) (by decide) pc120917
  have h121685 := lineWordC 121685 122453 3936 432 c (by decide) (by decide) pc121685
  have h122453 := lineWordC 122453 123221 3933 432 c (by decide) (by decide) pc122453
  have h123221 := lineWordC 123221 123989 3936 432 c (by decide) (by decide) pc123221
  have h123989 := lineWordC 123989 124757 3929 431 c (by decide) (by decide) pc123989
  have h124757 := lineWordC 124757 125525 3922 430 c (by decide) (by decide) pc124757
  have h125525 := lineWordC 125525 126293 3929 431 c (by decide) (by decide) pc125525
  have h126293 := lineWordC 126293 127061 3936 432 c (by decide) (by decide) pc126293
  have h127061 := lineWordC 127061 127829 3922 430 c (by decide) (by decide) pc127061
  have h127829 := lineWordC 127829 128597 3929 431 c (by decide) (by decide) pc127829
  have h128597 := lineWordC 128597 129121 2688 295 c (by decide) (by decide) pc128597
  exact (compose (compose (compose h120917 h121685) (compose h122453 (compose h123221 h123989))) (compose (compose h124757 (compose h125525 h126293)) (compose h127061 (compose h127829 h128597))))

private theorem repeat120917 : Fragment im 32827
    167995 18432 (StateAtC 120917 4) (StateAtC 129124 0) :=
  loopC 120917 129121 3 41996 4608 (by decide) 2064328
    body120917 (reads_at 129121 _ rfl) (reads_at 129122 _ rfl) (reads_at 129123 _ rfl) rfl

private theorem body129124 (c : Word) : Fragment im 6 6 0
    (AtC (addr 129124) c) (AtC (addr 129130) c) := by
  have h129124 := lineWordC 129124 129130 6 0 c (by decide) (by decide) pc129124
  exact h129124

private theorem reset129130 : Fragment im 1 1 0 (StateAtC 129130 0)
    (StateAtC 129131 2) := by
  apply set_counterC 129130 0 2 (.ADDI .x20 .x0 2) (reads_at 129130 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body129131 (c : Word) : Fragment im 4 4 0
    (AtC (addr 129131) c) (AtC (addr 129135) c) := by
  have h129131 := lineWordC 129131 129135 4 0 c (by decide) (by decide) pc129131
  exact h129131

private theorem body129135 (c : Word) : Fragment im 8204 41996 4608
    (AtC (addr 129135) c) (AtC (addr 137339) c) := by
  have h129135 := lineWordC 129135 129903 3936 432 c (by decide) (by decide) pc129135
  have h129903 := lineWordC 129903 130671 3936 432 c (by decide) (by decide) pc129903
  have h130671 := lineWordC 130671 131439 3933 432 c (by decide) (by decide) pc130671
  have h131439 := lineWordC 131439 132207 3936 432 c (by decide) (by decide) pc131439
  have h132207 := lineWordC 132207 132975 3929 431 c (by decide) (by decide) pc132207
  have h132975 := lineWordC 132975 133743 3922 430 c (by decide) (by decide) pc132975
  have h133743 := lineWordC 133743 134511 3929 431 c (by decide) (by decide) pc133743
  have h134511 := lineWordC 134511 135279 3936 432 c (by decide) (by decide) pc134511
  have h135279 := lineWordC 135279 136047 3922 430 c (by decide) (by decide) pc135279
  have h136047 := lineWordC 136047 136815 3929 431 c (by decide) (by decide) pc136047
  have h136815 := lineWordC 136815 137339 2688 295 c (by decide) (by decide) pc136815
  exact (compose (compose (compose h129135 h129903) (compose h130671 (compose h131439 h132207))) (compose (compose h132975 (compose h133743 h134511)) (compose h135279 (compose h136047 h136815))))

private theorem repeat129135 : Fragment im 16413
    83997 9216 (StateAtC 129135 2) (StateAtC 137342 0) :=
  loopC 129135 137339 1 41996 4608 (by decide) 2064328
    body129135 (reads_at 137339 _ rfl) (reads_at 137340 _ rfl) (reads_at 137341 _ rfl) rfl

private theorem body137342 (c : Word) : Fragment im 6 6 0
    (AtC (addr 137342) c) (AtC (addr 137348) c) := by
  have h137342 := lineWordC 137342 137348 6 0 c (by decide) (by decide) pc137342
  exact h137342

private theorem reset137348 : Fragment im 1 1 0 (StateAtC 137348 0)
    (StateAtC 137349 1) := by
  apply set_counterC 137348 0 1 (.ADDI .x20 .x0 1) (reads_at 137348 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body137349 (c : Word) : Fragment im 7700 37908 4096
    (AtC (addr 137349) c) (AtC (addr 145049) c) := by
  have h137349 := lineWordC 137349 138117 3777 408 c (by decide) (by decide) pc137349
  have h138117 := lineWordC 138117 138885 3777 408 c (by decide) (by decide) pc138117
  have h138885 := lineWordC 138885 139653 3777 408 c (by decide) (by decide) pc138885
  have h139653 := lineWordC 139653 140421 3784 409 c (by decide) (by decide) pc139653
  have h140421 := lineWordC 140421 141189 3791 410 c (by decide) (by decide) pc140421
  have h141189 := lineWordC 141189 141957 3784 409 c (by decide) (by decide) pc141189
  have h141957 := lineWordC 141957 142725 3791 410 c (by decide) (by decide) pc141957
  have h142725 := lineWordC 142725 143493 3784 409 c (by decide) (by decide) pc142725
  have h143493 := lineWordC 143493 144261 3784 409 c (by decide) (by decide) pc143493
  have h144261 := lineWordC 144261 145029 3780 408 c (by decide) (by decide) pc144261
  have h145029 := lineWordC 145029 145049 79 8 c (by decide) (by decide) pc145029
  exact (compose (compose (compose h137349 h138117) (compose h138885 (compose h139653 h140421))) (compose (compose h141189 (compose h141957 h142725)) (compose h143493 (compose h144261 h145029))))

private theorem reset145049 : Fragment im 1 1 0 (StateAtC 145049 1)
    (StateAtC 145050 1) := by
  apply set_counterC 145049 1 1 (.ADDI .x20 .x0 1) (reads_at 145049 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body145050 (c : Word) : Fragment im 3854 18958 2048
    (AtC (addr 145050) c) (AtC (addr 148904) c) := by
  have h145050 := lineWordC 145050 145818 3777 408 c (by decide) (by decide) pc145050
  have h145818 := lineWordC 145818 146586 3777 408 c (by decide) (by decide) pc145818
  have h146586 := lineWordC 146586 147354 3777 408 c (by decide) (by decide) pc146586
  have h147354 := lineWordC 147354 148122 3784 409 c (by decide) (by decide) pc147354
  have h148122 := lineWordC 148122 148890 3791 410 c (by decide) (by decide) pc148122
  have h148890 := lineWordC 148890 148904 52 5 c (by decide) (by decide) pc148890
  exact (compose (compose h145050 (compose h145818 h146586)) (compose h147354 (compose h148122 h148890)))

private theorem reset148904 : Fragment im 1 1 0 (StateAtC 148904 1)
    (StateAtC 148905 1) := by
  apply set_counterC 148904 1 1 (.ADDI .x20 .x0 1) (reads_at 148904 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body148905 (c : Word) : Fragment im 650 1546 128
    (AtC (addr 148905) c) (AtC (addr 149555) c) := by
  have h148905 := lineWordC 148905 149555 1546 128 c (by decide) (by decide) pc148905
  exact h148905

private theorem reset149555 : Fragment im 1 1 0 (StateAtC 149555 1)
    (StateAtC 149556 1) := by
  apply set_counterC 149555 1 1 (.ADDI .x20 .x0 1) (reads_at 149555 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body149556 (c : Word) : Fragment im 264 712 64
    (AtC (addr 149556) c) (AtC (addr 149820) c) := by
  have h149556 := lineWordC 149556 149820 712 64 c (by decide) (by decide) pc149556
  exact h149556

private theorem reset149820 : Fragment im 1 1 0 (StateAtC 149820 1)
    (StateAtC 149821 1) := by
  apply set_counterC 149820 1 1 (.ADDI .x20 .x0 1) (reads_at 149820 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body149821 (c : Word) : Fragment im 136 360 32
    (AtC (addr 149821) c) (AtC (addr 149957) c) := by
  have h149821 := lineWordC 149821 149957 360 32 c (by decide) (by decide) pc149821
  exact h149821

private theorem reset149957 : Fragment im 1 1 0 (StateAtC 149957 1)
    (StateAtC 149958 1) := by
  apply set_counterC 149957 1 1 (.ADDI .x20 .x0 1) (reads_at 149957 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body149958 (c : Word) : Fragment im 72 184 16
    (AtC (addr 149958) c) (AtC (addr 150030) c) := by
  have h149958 := lineWordC 149958 150030 184 16 c (by decide) (by decide) pc149958
  exact h149958

private theorem reset150030 : Fragment im 1 1 0 (StateAtC 150030 1)
    (StateAtC 150031 1) := by
  apply set_counterC 150030 1 1 (.ADDI .x20 .x0 1) (reads_at 150030 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body150031 (c : Word) : Fragment im 40 96 8
    (AtC (addr 150031) c) (AtC (addr 150071) c) := by
  have h150031 := lineWordC 150031 150071 96 8 c (by decide) (by decide) pc150031
  exact h150031

private theorem reset150071 : Fragment im 1 1 0 (StateAtC 150071 1)
    (StateAtC 150072 1) := by
  apply set_counterC 150071 1 1 (.ADDI .x20 .x0 1) (reads_at 150071 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body150072 (c : Word) : Fragment im 24 52 4
    (AtC (addr 150072) c) (AtC (addr 150096) c) := by
  have h150072 := lineWordC 150072 150096 52 4 c (by decide) (by decide) pc150072
  exact h150072

private theorem reset150096 : Fragment im 1 1 0 (StateAtC 150096 1)
    (StateAtC 150097 1) := by
  apply set_counterC 150096 1 1 (.ADDI .x20 .x0 1) (reads_at 150096 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body150097 (c : Word) : Fragment im 16 30 2
    (AtC (addr 150097) c) (AtC (addr 150113) c) := by
  have h150097 := lineWordC 150097 150113 30 2 c (by decide) (by decide) pc150097
  exact h150097

private theorem reset150113 : Fragment im 1 1 0 (StateAtC 150113 1)
    (StateAtC 150114 1) := by
  apply set_counterC 150113 1 1 (.ADDI .x20 .x0 1) (reads_at 150113 _ rfl) _ rfl (fun _ => rfl)
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body150114 (c : Word) : Fragment im 15 22 1
    (AtC (addr 150114) c) (AtC (addr 150129) c) := by
  have h150114 := lineWordC 150114 150129 22 1 c (by decide) (by decide) pc150114
  exact h150114

/-- Every supported execution from the public-call entry to the halt setup,
including executions stopped early by an invalid access. -/
theorem main_body : Fragment im 478016099 1353548380 71898367
    (StateAt 8420 0) (StateAt 150129 1) := by
  exact weaken ((compose (compose (compose (compose (compose (compose (body8420 0) reset8428) (compose repeat8429 (compose (body53528 0) reset53536))) (compose (compose (body53537 16384) repeat53539) (compose (body56626 0) (compose reset56632 (body56633 8192))))) (compose (compose (compose repeat56635 (body59722 0)) (compose reset59728 (compose (body59729 4096) repeat59731))) (compose (compose (body62818 0) reset62824) (compose reset62825 (compose (body62826 2048) repeat62828))))) (compose (compose (compose (compose (body66939 0) reset66945) (compose (body66946 1024) (compose repeat66949 (body72084 0)))) (compose (compose reset72090 (body72091 512)) (compose repeat72095 (compose (body77742 0) reset77748)))) (compose (compose (compose (body77749 256) repeat77753) (compose (body84424 0) (compose reset84430 (body84431 128)))) (compose (compose repeat84435 (body91106 0)) (compose reset91112 (compose (body91113 64) repeat91117)))))) (compose (compose (compose (compose (compose (body98300 0) reset98306) (compose (body98307 32) (compose repeat98311 (body104982 0)))) (compose (compose reset104988 (body104989 16)) (compose repeat104993 (compose (body112688 0) reset112694)))) (compose (compose (compose (body112695 8) repeat112699) (compose (body120906 0) (compose reset120912 (body120913 4)))) (compose (compose repeat120917 (body129124 0)) (compose reset129130 (compose (body129131 2) repeat129135))))) (compose (compose (compose (compose (body137342 0) reset137348) (compose (body137349 1) (compose reset145049 (body145050 1)))) (compose (compose reset148904 (body148905 1)) (compose reset149555 (compose (body149556 1) reset149820)))) (compose (compose (compose (body149821 1) reset149957) (compose (body149958 1) (compose reset150030 (body150031 1)))) (compose (compose reset150071 (compose (body150072 1) reset150096)) (compose (body150097 1) (compose reset150113 (body150114 1))))))))) (fun _ h => h.1)

end CommitGolfCandidate.Reconstruction.CommitAssembly
