import CommitGolfCandidate.ReconstructedCommitReceipts
import CommitGolfCandidate.ReconstructedCommitSchedule

namespace CommitGolfCandidate.Reconstruction.CommitAssembly
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 CommitControl CommitBlocks
open CommitSetup CommitSchedule CommitReceipts
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
attribute [local irreducible] ArtifactEncoding.decode

-- The statement for each body is universal in the incoming loop counter.
private theorem body8 (c : Word) : Fragment im 10 10 0
    (At (addr 8) c) (At (addr 18) c) := by
  have h8 := lineWord 8 18 10 0 c (by decide) (by decide) pc8
  exact h8

private theorem reset18 : Fragment im 1 1 0 (StateAt 18 0)
    (StateAt 19 4096) := by
  apply set_counter 18 0 4096 (.LUI .x20 1) (reads_at 18 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body19 (c : Word) : Fragment im 52994 112732 8534
    (At (addr 19) c) (At (addr 53013) c) := by
  have h19 := lineWord 19 787 1636 124 c (by decide) (by decide) pc19
  have h787 := lineWord 787 1555 1629 123 c (by decide) (by decide) pc787
  have h1555 := lineWord 1555 2323 1629 123 c (by decide) (by decide) pc1555
  have h2323 := lineWord 2323 3091 1636 124 c (by decide) (by decide) pc2323
  have h3091 := lineWord 3091 3859 1636 124 c (by decide) (by decide) pc3091
  have h3859 := lineWord 3859 4627 1629 123 c (by decide) (by decide) pc3859
  have h4627 := lineWord 4627 5395 1636 124 c (by decide) (by decide) pc4627
  have h5395 := lineWord 5395 6163 1636 124 c (by decide) (by decide) pc5395
  have h6163 := lineWord 6163 6931 1629 123 c (by decide) (by decide) pc6163
  have h6931 := lineWord 6931 7699 1636 124 c (by decide) (by decide) pc6931
  have h7699 := lineWord 7699 8467 1636 124 c (by decide) (by decide) pc7699
  have h8467 := lineWord 8467 9235 1629 123 c (by decide) (by decide) pc8467
  have h9235 := lineWord 9235 10003 1636 124 c (by decide) (by decide) pc9235
  have h10003 := lineWord 10003 10771 1636 124 c (by decide) (by decide) pc10003
  have h10771 := lineWord 10771 11539 1629 123 c (by decide) (by decide) pc10771
  have h11539 := lineWord 11539 12307 1643 125 c (by decide) (by decide) pc11539
  have h12307 := lineWord 12307 13075 1629 123 c (by decide) (by decide) pc12307
  have h13075 := lineWord 13075 13843 1643 125 c (by decide) (by decide) pc13075
  have h13843 := lineWord 13843 14611 1629 123 c (by decide) (by decide) pc13843
  have h14611 := lineWord 14611 15379 1629 123 c (by decide) (by decide) pc14611
  have h15379 := lineWord 15379 16147 1636 124 c (by decide) (by decide) pc15379
  have h16147 := lineWord 16147 16915 1629 123 c (by decide) (by decide) pc16147
  have h16915 := lineWord 16915 17683 1629 123 c (by decide) (by decide) pc16915
  have h17683 := lineWord 17683 18451 1636 124 c (by decide) (by decide) pc17683
  have h18451 := lineWord 18451 19219 1636 124 c (by decide) (by decide) pc18451
  have h19219 := lineWord 19219 19987 1629 123 c (by decide) (by decide) pc19219
  have h19987 := lineWord 19987 20755 1636 124 c (by decide) (by decide) pc19987
  have h20755 := lineWord 20755 21523 1636 124 c (by decide) (by decide) pc20755
  have h21523 := lineWord 21523 22291 1636 124 c (by decide) (by decide) pc21523
  have h22291 := lineWord 22291 23059 1636 124 c (by decide) (by decide) pc22291
  have h23059 := lineWord 23059 23827 1629 123 c (by decide) (by decide) pc23059
  have h23827 := lineWord 23827 24595 1636 124 c (by decide) (by decide) pc23827
  have h24595 := lineWord 24595 25363 1636 124 c (by decide) (by decide) pc24595
  have h25363 := lineWord 25363 26131 1629 123 c (by decide) (by decide) pc25363
  have h26131 := lineWord 26131 26899 1636 124 c (by decide) (by decide) pc26131
  have h26899 := lineWord 26899 27667 1636 124 c (by decide) (by decide) pc26899
  have h27667 := lineWord 27667 28435 1636 124 c (by decide) (by decide) pc27667
  have h28435 := lineWord 28435 29203 1629 123 c (by decide) (by decide) pc28435
  have h29203 := lineWord 29203 29971 1636 124 c (by decide) (by decide) pc29203
  have h29971 := lineWord 29971 30739 1629 123 c (by decide) (by decide) pc29971
  have h30739 := lineWord 30739 31507 1636 124 c (by decide) (by decide) pc30739
  have h31507 := lineWord 31507 32275 1629 123 c (by decide) (by decide) pc31507
  have h32275 := lineWord 32275 33043 1636 124 c (by decide) (by decide) pc32275
  have h33043 := lineWord 33043 33811 1636 124 c (by decide) (by decide) pc33043
  have h33811 := lineWord 33811 34579 1629 123 c (by decide) (by decide) pc33811
  have h34579 := lineWord 34579 35347 1636 124 c (by decide) (by decide) pc34579
  have h35347 := lineWord 35347 36115 1636 124 c (by decide) (by decide) pc35347
  have h36115 := lineWord 36115 36883 1629 123 c (by decide) (by decide) pc36115
  have h36883 := lineWord 36883 37651 1636 124 c (by decide) (by decide) pc36883
  have h37651 := lineWord 37651 38419 1636 124 c (by decide) (by decide) pc37651
  have h38419 := lineWord 38419 39187 1629 123 c (by decide) (by decide) pc38419
  have h39187 := lineWord 39187 39955 1643 125 c (by decide) (by decide) pc39187
  have h39955 := lineWord 39955 40723 1629 123 c (by decide) (by decide) pc39955
  have h40723 := lineWord 40723 41491 1636 124 c (by decide) (by decide) pc40723
  have h41491 := lineWord 41491 42259 1636 124 c (by decide) (by decide) pc41491
  have h42259 := lineWord 42259 43027 1636 124 c (by decide) (by decide) pc42259
  have h43027 := lineWord 43027 43795 1629 123 c (by decide) (by decide) pc43027
  have h43795 := lineWord 43795 44563 1629 123 c (by decide) (by decide) pc43795
  have h44563 := lineWord 44563 45331 1636 124 c (by decide) (by decide) pc44563
  have h45331 := lineWord 45331 46099 1636 124 c (by decide) (by decide) pc45331
  have h46099 := lineWord 46099 46867 1629 123 c (by decide) (by decide) pc46099
  have h46867 := lineWord 46867 47635 1629 123 c (by decide) (by decide) pc46867
  have h47635 := lineWord 47635 48403 1636 124 c (by decide) (by decide) pc47635
  have h48403 := lineWord 48403 49171 1636 124 c (by decide) (by decide) pc48403
  have h49171 := lineWord 49171 49939 1629 123 c (by decide) (by decide) pc49171
  have h49939 := lineWord 49939 50707 1643 125 c (by decide) (by decide) pc49939
  have h50707 := lineWord 50707 51475 1629 123 c (by decide) (by decide) pc50707
  have h51475 := lineWord 51475 52243 1636 124 c (by decide) (by decide) pc51475
  have h52243 := lineWord 52243 53011 1643 125 c (by decide) (by decide) pc52243
  have h53011 := lineWord 53011 53013 2 0 c (by decide) (by decide) pc53011
  exact (compose (compose (compose (compose (compose (compose h19 h787) (compose h1555 h2323)) (compose (compose h3091 h3859) (compose h4627 h5395))) (compose (compose (compose h6163 h6931) (compose h7699 h8467)) (compose (compose h9235 h10003) (compose h10771 (compose h11539 h12307))))) (compose (compose (compose (compose h13075 h13843) (compose h14611 h15379)) (compose (compose h16147 h16915) (compose h17683 (compose h18451 h19219)))) (compose (compose (compose h19987 h20755) (compose h21523 h22291)) (compose (compose h23059 h23827) (compose h24595 (compose h25363 h26131)))))) (compose (compose (compose (compose (compose h26899 h27667) (compose h28435 h29203)) (compose (compose h29971 h30739) (compose h31507 h32275))) (compose (compose (compose h33043 h33811) (compose h34579 h35347)) (compose (compose h36115 h36883) (compose h37651 (compose h38419 h39187))))) (compose (compose (compose (compose h39955 h40723) (compose h41491 h42259)) (compose (compose h43027 h43795) (compose h44563 (compose h45331 h46099)))) (compose (compose (compose h46867 h47635) (compose h48403 h49171)) (compose (compose h49939 h50707) (compose h51475 (compose h52243 h53011)))))))

private theorem repeat19 : Fragment im 217075711
    461762559 34955264 (StateAt 19 4096) (StateAt 53016 0) :=
  loop 19 53013 4095 112732 8534 (by decide) 1885168
    body19 (reads_at 53013 _ rfl) (reads_at 53014 _ rfl) (reads_at 53015 _ rfl) rfl

private theorem body53016 (c : Word) : Fragment im 8 8 0
    (At (addr 53016) c) (At (addr 53024) c) := by
  have h53016 := lineWord 53016 53024 8 0 c (by decide) (by decide) pc53016
  exact h53016

private theorem reset53024 : Fragment im 1 1 0 (StateAt 53024 0)
    (StateAt 53025 1024) := by
  apply set_counter 53024 0 1024 (.ADDI .x20 .x0 1024) (reads_at 53024 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body53025 (c : Word) : Fragment im 2 2 0
    (At (addr 53025) c) (At (addr 53027) c) := by
  have h53025 := lineWord 53025 53027 2 0 c (by decide) (by decide) pc53025
  exact h53025

private theorem body53027 (c : Word) : Fragment im 49344 106688 8192
    (At (addr 53027) c) (At (addr 102371) c) := by
  have h53027 := lineWord 53027 53795 1664 128 c (by decide) (by decide) pc53027
  have h53795 := lineWord 53795 54563 1657 127 c (by decide) (by decide) pc53795
  have h54563 := lineWord 54563 55331 1664 128 c (by decide) (by decide) pc54563
  have h55331 := lineWord 55331 56099 1657 127 c (by decide) (by decide) pc55331
  have h56099 := lineWord 56099 56867 1664 128 c (by decide) (by decide) pc56099
  have h56867 := lineWord 56867 57635 1657 127 c (by decide) (by decide) pc56867
  have h57635 := lineWord 57635 58403 1664 128 c (by decide) (by decide) pc57635
  have h58403 := lineWord 58403 59171 1657 127 c (by decide) (by decide) pc58403
  have h59171 := lineWord 59171 59939 1664 128 c (by decide) (by decide) pc59171
  have h59939 := lineWord 59939 60707 1657 127 c (by decide) (by decide) pc59939
  have h60707 := lineWord 60707 61475 1664 128 c (by decide) (by decide) pc60707
  have h61475 := lineWord 61475 62243 1657 127 c (by decide) (by decide) pc61475
  have h62243 := lineWord 62243 63011 1664 128 c (by decide) (by decide) pc62243
  have h63011 := lineWord 63011 63779 1657 127 c (by decide) (by decide) pc63011
  have h63779 := lineWord 63779 64547 1664 128 c (by decide) (by decide) pc63779
  have h64547 := lineWord 64547 65315 1657 127 c (by decide) (by decide) pc64547
  have h65315 := lineWord 65315 66083 1664 128 c (by decide) (by decide) pc65315
  have h66083 := lineWord 66083 66851 1657 127 c (by decide) (by decide) pc66083
  have h66851 := lineWord 66851 67619 1664 128 c (by decide) (by decide) pc66851
  have h67619 := lineWord 67619 68387 1657 127 c (by decide) (by decide) pc67619
  have h68387 := lineWord 68387 69155 1664 128 c (by decide) (by decide) pc68387
  have h69155 := lineWord 69155 69923 1657 127 c (by decide) (by decide) pc69155
  have h69923 := lineWord 69923 70691 1664 128 c (by decide) (by decide) pc69923
  have h70691 := lineWord 70691 71459 1657 127 c (by decide) (by decide) pc70691
  have h71459 := lineWord 71459 72227 1664 128 c (by decide) (by decide) pc71459
  have h72227 := lineWord 72227 72995 1657 127 c (by decide) (by decide) pc72227
  have h72995 := lineWord 72995 73763 1664 128 c (by decide) (by decide) pc72995
  have h73763 := lineWord 73763 74531 1657 127 c (by decide) (by decide) pc73763
  have h74531 := lineWord 74531 75299 1664 128 c (by decide) (by decide) pc74531
  have h75299 := lineWord 75299 76067 1657 127 c (by decide) (by decide) pc75299
  have h76067 := lineWord 76067 76835 1664 128 c (by decide) (by decide) pc76067
  have h76835 := lineWord 76835 77603 1657 127 c (by decide) (by decide) pc76835
  have h77603 := lineWord 77603 78371 1664 128 c (by decide) (by decide) pc77603
  have h78371 := lineWord 78371 79139 1657 127 c (by decide) (by decide) pc78371
  have h79139 := lineWord 79139 79907 1664 128 c (by decide) (by decide) pc79139
  have h79907 := lineWord 79907 80675 1657 127 c (by decide) (by decide) pc79907
  have h80675 := lineWord 80675 81443 1664 128 c (by decide) (by decide) pc80675
  have h81443 := lineWord 81443 82211 1657 127 c (by decide) (by decide) pc81443
  have h82211 := lineWord 82211 82979 1664 128 c (by decide) (by decide) pc82211
  have h82979 := lineWord 82979 83747 1657 127 c (by decide) (by decide) pc82979
  have h83747 := lineWord 83747 84515 1664 128 c (by decide) (by decide) pc83747
  have h84515 := lineWord 84515 85283 1657 127 c (by decide) (by decide) pc84515
  have h85283 := lineWord 85283 86051 1664 128 c (by decide) (by decide) pc85283
  have h86051 := lineWord 86051 86819 1657 127 c (by decide) (by decide) pc86051
  have h86819 := lineWord 86819 87587 1664 128 c (by decide) (by decide) pc86819
  have h87587 := lineWord 87587 88355 1657 127 c (by decide) (by decide) pc87587
  have h88355 := lineWord 88355 89123 1664 128 c (by decide) (by decide) pc88355
  have h89123 := lineWord 89123 89891 1657 127 c (by decide) (by decide) pc89123
  have h89891 := lineWord 89891 90659 1664 128 c (by decide) (by decide) pc89891
  have h90659 := lineWord 90659 91427 1657 127 c (by decide) (by decide) pc90659
  have h91427 := lineWord 91427 92195 1664 128 c (by decide) (by decide) pc91427
  have h92195 := lineWord 92195 92963 1657 127 c (by decide) (by decide) pc92195
  have h92963 := lineWord 92963 93731 1664 128 c (by decide) (by decide) pc92963
  have h93731 := lineWord 93731 94499 1657 127 c (by decide) (by decide) pc93731
  have h94499 := lineWord 94499 95267 1664 128 c (by decide) (by decide) pc94499
  have h95267 := lineWord 95267 96035 1657 127 c (by decide) (by decide) pc95267
  have h96035 := lineWord 96035 96803 1664 128 c (by decide) (by decide) pc96035
  have h96803 := lineWord 96803 97571 1657 127 c (by decide) (by decide) pc96803
  have h97571 := lineWord 97571 98339 1664 128 c (by decide) (by decide) pc97571
  have h98339 := lineWord 98339 99107 1657 127 c (by decide) (by decide) pc98339
  have h99107 := lineWord 99107 99875 1664 128 c (by decide) (by decide) pc99107
  have h99875 := lineWord 99875 100643 1657 127 c (by decide) (by decide) pc99875
  have h100643 := lineWord 100643 101411 1664 128 c (by decide) (by decide) pc100643
  have h101411 := lineWord 101411 102179 1657 127 c (by decide) (by decide) pc101411
  have h102179 := lineWord 102179 102371 416 32 c (by decide) (by decide) pc102179
  exact (compose (compose (compose (compose (compose (compose h53027 h53795) (compose h54563 h55331)) (compose (compose h56099 h56867) (compose h57635 h58403))) (compose (compose (compose h59171 h59939) (compose h60707 h61475)) (compose (compose h62243 h63011) (compose h63779 h64547)))) (compose (compose (compose (compose h65315 h66083) (compose h66851 h67619)) (compose (compose h68387 h69155) (compose h69923 h70691))) (compose (compose (compose h71459 h72227) (compose h72995 h73763)) (compose (compose h74531 h75299) (compose h76067 h76835))))) (compose (compose (compose (compose (compose h77603 h78371) (compose h79139 h79907)) (compose (compose h80675 h81443) (compose h82211 h82979))) (compose (compose (compose h83747 h84515) (compose h85283 h86051)) (compose (compose h86819 h87587) (compose h88355 h89123)))) (compose (compose (compose (compose h89891 h90659) (compose h91427 h92195)) (compose (compose h92963 h93731) (compose h94499 h95267))) (compose (compose (compose h96035 h96803) (compose h97571 h98339)) (compose (compose h99107 h99875) (compose h100643 (compose h101411 h102179)))))))

private theorem repeat53027 : Fragment im 50531327
    109251583 8388608 (StateAt 53027 1024) (StateAt 102374 0) :=
  loop 53027 102371 1023 106688 8192 (by decide) 1899768
    body53027 (reads_at 102371 _ rfl) (reads_at 102372 _ rfl) (reads_at 102373 _ rfl) rfl

private theorem body102374 (c : Word) : Fragment im 6 6 0
    (At (addr 102374) c) (At (addr 102380) c) := by
  have h102374 := lineWord 102374 102380 6 0 c (by decide) (by decide) pc102374
  exact h102374

private theorem reset102380 : Fragment im 1 1 0 (StateAt 102380 0)
    (StateAt 102381 1024) := by
  apply set_counter 102380 0 1024 (.ADDI .x20 .x0 1024) (reads_at 102380 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body102381 (c : Word) : Fragment im 2 2 0
    (At (addr 102381) c) (At (addr 102383) c) := by
  have h102381 := lineWord 102381 102383 2 0 c (by decide) (by decide) pc102381
  exact h102381

private theorem body102383 (c : Word) : Fragment im 24672 53344 4096
    (At (addr 102383) c) (At (addr 127055) c) := by
  have h102383 := lineWord 102383 103151 1664 128 c (by decide) (by decide) pc102383
  have h103151 := lineWord 103151 103919 1657 127 c (by decide) (by decide) pc103151
  have h103919 := lineWord 103919 104687 1664 128 c (by decide) (by decide) pc103919
  have h104687 := lineWord 104687 105455 1657 127 c (by decide) (by decide) pc104687
  have h105455 := lineWord 105455 106223 1664 128 c (by decide) (by decide) pc105455
  have h106223 := lineWord 106223 106991 1657 127 c (by decide) (by decide) pc106223
  have h106991 := lineWord 106991 107759 1664 128 c (by decide) (by decide) pc106991
  have h107759 := lineWord 107759 108527 1657 127 c (by decide) (by decide) pc107759
  have h108527 := lineWord 108527 109295 1664 128 c (by decide) (by decide) pc108527
  have h109295 := lineWord 109295 110063 1657 127 c (by decide) (by decide) pc109295
  have h110063 := lineWord 110063 110831 1664 128 c (by decide) (by decide) pc110063
  have h110831 := lineWord 110831 111599 1657 127 c (by decide) (by decide) pc110831
  have h111599 := lineWord 111599 112367 1664 128 c (by decide) (by decide) pc111599
  have h112367 := lineWord 112367 113135 1657 127 c (by decide) (by decide) pc112367
  have h113135 := lineWord 113135 113903 1664 128 c (by decide) (by decide) pc113135
  have h113903 := lineWord 113903 114671 1657 127 c (by decide) (by decide) pc113903
  have h114671 := lineWord 114671 115439 1664 128 c (by decide) (by decide) pc114671
  have h115439 := lineWord 115439 116207 1657 127 c (by decide) (by decide) pc115439
  have h116207 := lineWord 116207 116975 1664 128 c (by decide) (by decide) pc116207
  have h116975 := lineWord 116975 117743 1657 127 c (by decide) (by decide) pc116975
  have h117743 := lineWord 117743 118511 1664 128 c (by decide) (by decide) pc117743
  have h118511 := lineWord 118511 119279 1657 127 c (by decide) (by decide) pc118511
  have h119279 := lineWord 119279 120047 1664 128 c (by decide) (by decide) pc119279
  have h120047 := lineWord 120047 120815 1657 127 c (by decide) (by decide) pc120047
  have h120815 := lineWord 120815 121583 1664 128 c (by decide) (by decide) pc120815
  have h121583 := lineWord 121583 122351 1657 127 c (by decide) (by decide) pc121583
  have h122351 := lineWord 122351 123119 1664 128 c (by decide) (by decide) pc122351
  have h123119 := lineWord 123119 123887 1657 127 c (by decide) (by decide) pc123119
  have h123887 := lineWord 123887 124655 1664 128 c (by decide) (by decide) pc123887
  have h124655 := lineWord 124655 125423 1657 127 c (by decide) (by decide) pc124655
  have h125423 := lineWord 125423 126191 1664 128 c (by decide) (by decide) pc125423
  have h126191 := lineWord 126191 126959 1657 127 c (by decide) (by decide) pc126191
  have h126959 := lineWord 126959 127055 208 16 c (by decide) (by decide) pc126959
  exact (compose (compose (compose (compose (compose h102383 h103151) (compose h103919 h104687)) (compose (compose h105455 h106223) (compose h106991 h107759))) (compose (compose (compose h108527 h109295) (compose h110063 h110831)) (compose (compose h111599 h112367) (compose h113135 h113903)))) (compose (compose (compose (compose h114671 h115439) (compose h116207 h116975)) (compose (compose h117743 h118511) (compose h119279 h120047))) (compose (compose (compose h120815 h121583) (compose h122351 h123119)) (compose (compose h123887 h124655) (compose h125423 (compose h126191 h126959))))))

private theorem repeat102383 : Fragment im 25267199
    54627327 4194304 (StateAt 102383 1024) (StateAt 127058 0) :=
  loop 102383 127055 1023 53344 4096 (by decide) 1998456
    body102383 (reads_at 127055 _ rfl) (reads_at 127056 _ rfl) (reads_at 127057 _ rfl) rfl

private theorem body127058 (c : Word) : Fragment im 6 6 0
    (At (addr 127058) c) (At (addr 127064) c) := by
  have h127058 := lineWord 127058 127064 6 0 c (by decide) (by decide) pc127058
  exact h127058

private theorem reset127064 : Fragment im 1 1 0 (StateAt 127064 0)
    (StateAt 127065 512) := by
  apply set_counter 127064 0 512 (.ADDI .x20 .x0 512) (reads_at 127064 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body127065 (c : Word) : Fragment im 2 2 0
    (At (addr 127065) c) (At (addr 127067) c) := by
  have h127065 := lineWord 127065 127067 2 0 c (by decide) (by decide) pc127065
  exact h127065

private theorem body127067 (c : Word) : Fragment im 24672 53344 4096
    (At (addr 127067) c) (At (addr 151739) c) := by
  have h127067 := lineWord 127067 127835 1664 128 c (by decide) (by decide) pc127067
  have h127835 := lineWord 127835 128603 1657 127 c (by decide) (by decide) pc127835
  have h128603 := lineWord 128603 129371 1664 128 c (by decide) (by decide) pc128603
  have h129371 := lineWord 129371 130139 1657 127 c (by decide) (by decide) pc129371
  have h130139 := lineWord 130139 130907 1664 128 c (by decide) (by decide) pc130139
  have h130907 := lineWord 130907 131675 1657 127 c (by decide) (by decide) pc130907
  have h131675 := lineWord 131675 132443 1664 128 c (by decide) (by decide) pc131675
  have h132443 := lineWord 132443 133211 1657 127 c (by decide) (by decide) pc132443
  have h133211 := lineWord 133211 133979 1664 128 c (by decide) (by decide) pc133211
  have h133979 := lineWord 133979 134747 1657 127 c (by decide) (by decide) pc133979
  have h134747 := lineWord 134747 135515 1664 128 c (by decide) (by decide) pc134747
  have h135515 := lineWord 135515 136283 1657 127 c (by decide) (by decide) pc135515
  have h136283 := lineWord 136283 137051 1664 128 c (by decide) (by decide) pc136283
  have h137051 := lineWord 137051 137819 1657 127 c (by decide) (by decide) pc137051
  have h137819 := lineWord 137819 138587 1664 128 c (by decide) (by decide) pc137819
  have h138587 := lineWord 138587 139355 1657 127 c (by decide) (by decide) pc138587
  have h139355 := lineWord 139355 140123 1664 128 c (by decide) (by decide) pc139355
  have h140123 := lineWord 140123 140891 1657 127 c (by decide) (by decide) pc140123
  have h140891 := lineWord 140891 141659 1664 128 c (by decide) (by decide) pc140891
  have h141659 := lineWord 141659 142427 1657 127 c (by decide) (by decide) pc141659
  have h142427 := lineWord 142427 143195 1664 128 c (by decide) (by decide) pc142427
  have h143195 := lineWord 143195 143963 1657 127 c (by decide) (by decide) pc143195
  have h143963 := lineWord 143963 144731 1664 128 c (by decide) (by decide) pc143963
  have h144731 := lineWord 144731 145499 1657 127 c (by decide) (by decide) pc144731
  have h145499 := lineWord 145499 146267 1664 128 c (by decide) (by decide) pc145499
  have h146267 := lineWord 146267 147035 1657 127 c (by decide) (by decide) pc146267
  have h147035 := lineWord 147035 147803 1664 128 c (by decide) (by decide) pc147035
  have h147803 := lineWord 147803 148571 1657 127 c (by decide) (by decide) pc147803
  have h148571 := lineWord 148571 149339 1664 128 c (by decide) (by decide) pc148571
  have h149339 := lineWord 149339 150107 1657 127 c (by decide) (by decide) pc149339
  have h150107 := lineWord 150107 150875 1664 128 c (by decide) (by decide) pc150107
  have h150875 := lineWord 150875 151643 1657 127 c (by decide) (by decide) pc150875
  have h151643 := lineWord 151643 151739 208 16 c (by decide) (by decide) pc151643
  exact (compose (compose (compose (compose (compose h127067 h127835) (compose h128603 h129371)) (compose (compose h130139 h130907) (compose h131675 h132443))) (compose (compose (compose h133211 h133979) (compose h134747 h135515)) (compose (compose h136283 h137051) (compose h137819 h138587)))) (compose (compose (compose (compose h139355 h140123) (compose h140891 h141659)) (compose (compose h142427 h143195) (compose h143963 h144731))) (compose (compose (compose h145499 h146267) (compose h147035 h147803)) (compose (compose h148571 h149339) (compose h150107 (compose h150875 h151643))))))

private theorem repeat127067 : Fragment im 12633599
    27313663 2097152 (StateAt 127067 512) (StateAt 151742 0) :=
  loop 127067 151739 511 53344 4096 (by decide) 1998456
    body127067 (reads_at 151739 _ rfl) (reads_at 151740 _ rfl) (reads_at 151741 _ rfl) rfl

private theorem body151742 (c : Word) : Fragment im 6 6 0
    (At (addr 151742) c) (At (addr 151748) c) := by
  have h151742 := lineWord 151742 151748 6 0 c (by decide) (by decide) pc151742
  exact h151742

private theorem reset151748 : Fragment im 1 1 0 (StateAt 151748 0)
    (StateAt 151749 512) := by
  apply set_counter 151748 0 512 (.ADDI .x20 .x0 512) (reads_at 151748 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body151749 (c : Word) : Fragment im 2 2 0
    (At (addr 151749) c) (At (addr 151751) c) := by
  have h151749 := lineWord 151749 151751 2 0 c (by decide) (by decide) pc151749
  exact h151749

private theorem body151751 (c : Word) : Fragment im 16432 45104 4096
    (At (addr 151751) c) (At (addr 168183) c) := by
  have h151751 := lineWord 151751 152519 2112 192 c (by decide) (by decide) pc151751
  have h152519 := lineWord 152519 153287 2112 192 c (by decide) (by decide) pc152519
  have h153287 := lineWord 153287 154055 2098 190 c (by decide) (by decide) pc153287
  have h154055 := lineWord 154055 154823 2112 192 c (by decide) (by decide) pc154055
  have h154823 := lineWord 154823 155591 2112 192 c (by decide) (by decide) pc154823
  have h155591 := lineWord 155591 156359 2105 191 c (by decide) (by decide) pc155591
  have h156359 := lineWord 156359 157127 2105 191 c (by decide) (by decide) pc156359
  have h157127 := lineWord 157127 157895 2112 192 c (by decide) (by decide) pc157127
  have h157895 := lineWord 157895 158663 2112 192 c (by decide) (by decide) pc157895
  have h158663 := lineWord 158663 159431 2105 191 c (by decide) (by decide) pc158663
  have h159431 := lineWord 159431 160199 2105 191 c (by decide) (by decide) pc159431
  have h160199 := lineWord 160199 160967 2112 192 c (by decide) (by decide) pc160199
  have h160967 := lineWord 160967 161735 2105 191 c (by decide) (by decide) pc160967
  have h161735 := lineWord 161735 162503 2105 191 c (by decide) (by decide) pc161735
  have h162503 := lineWord 162503 163271 2112 192 c (by decide) (by decide) pc162503
  have h163271 := lineWord 163271 164039 2112 192 c (by decide) (by decide) pc163271
  have h164039 := lineWord 164039 164807 2105 191 c (by decide) (by decide) pc164039
  have h164807 := lineWord 164807 165575 2105 191 c (by decide) (by decide) pc164807
  have h165575 := lineWord 165575 166343 2112 192 c (by decide) (by decide) pc165575
  have h166343 := lineWord 166343 167111 2112 192 c (by decide) (by decide) pc166343
  have h167111 := lineWord 167111 167879 2098 190 c (by decide) (by decide) pc167111
  have h167879 := lineWord 167879 168183 836 76 c (by decide) (by decide) pc167879
  exact (compose (compose (compose (compose h151751 h152519) (compose h153287 (compose h154055 h154823))) (compose (compose h155591 (compose h156359 h157127)) (compose h157895 (compose h158663 h159431)))) (compose (compose (compose h160199 h160967) (compose h161735 (compose h162503 h163271))) (compose (compose h164039 (compose h164807 h165575)) (compose h166343 (compose h167111 h167879)))))

private theorem repeat151751 : Fragment im 8414719
    23094783 2097152 (StateAt 151751 512) (StateAt 168186 0) :=
  loop 151751 168183 511 45104 4096 (by decide) 2031416
    body151751 (reads_at 168183 _ rfl) (reads_at 168184 _ rfl) (reads_at 168185 _ rfl) rfl

private theorem body168186 (c : Word) : Fragment im 6 6 0
    (At (addr 168186) c) (At (addr 168192) c) := by
  have h168186 := lineWord 168186 168192 6 0 c (by decide) (by decide) pc168186
  exact h168186

private theorem reset168192 : Fragment im 1 1 0 (StateAt 168192 0)
    (StateAt 168193 512) := by
  apply set_counter 168192 0 512 (.ADDI .x20 .x0 512) (reads_at 168192 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body168193 (c : Word) : Fragment im 3 3 0
    (At (addr 168193) c) (At (addr 168196) c) := by
  have h168193 := lineWord 168193 168196 3 0 c (by decide) (by decide) pc168193
  exact h168193

private theorem body168196 (c : Word) : Fragment im 9240 33816 3072
    (At (addr 168196) c) (At (addr 177436) c) := by
  have h168196 := lineWord 168196 168964 2808 255 c (by decide) (by decide) pc168196
  have h168964 := lineWord 168964 169732 2815 256 c (by decide) (by decide) pc168964
  have h169732 := lineWord 169732 170500 2815 256 c (by decide) (by decide) pc169732
  have h170500 := lineWord 170500 171268 2808 255 c (by decide) (by decide) pc170500
  have h171268 := lineWord 171268 172036 2815 256 c (by decide) (by decide) pc171268
  have h172036 := lineWord 172036 172804 2811 255 c (by decide) (by decide) pc172036
  have h172804 := lineWord 172804 173572 2808 255 c (by decide) (by decide) pc172804
  have h173572 := lineWord 173572 174340 2808 255 c (by decide) (by decide) pc173572
  have h174340 := lineWord 174340 175108 2808 255 c (by decide) (by decide) pc174340
  have h175108 := lineWord 175108 175876 2808 255 c (by decide) (by decide) pc175108
  have h175876 := lineWord 175876 176644 2815 256 c (by decide) (by decide) pc175876
  have h176644 := lineWord 176644 177412 2815 256 c (by decide) (by decide) pc176644
  have h177412 := lineWord 177412 177436 82 7 c (by decide) (by decide) pc177412
  exact (compose (compose (compose h168196 (compose h168964 h169732)) (compose h170500 (compose h171268 h172036))) (compose (compose h172804 (compose h173572 h174340)) (compose (compose h175108 h175876) (compose h176644 h177412))))

private theorem repeat168196 : Fragment im 4732415
    17315327 1572864 (StateAt 168196 512) (StateAt 177439 0) :=
  loop 168196 177436 511 33816 3072 (by decide) 2060184
    body168196 (reads_at 177436 _ rfl) (reads_at 177437 _ rfl) (reads_at 177438 _ rfl) rfl

private theorem body177439 (c : Word) : Fragment im 6 6 0
    (At (addr 177439) c) (At (addr 177445) c) := by
  have h177439 := lineWord 177439 177445 6 0 c (by decide) (by decide) pc177439
  exact h177439

private theorem reset177445 : Fragment im 1 1 0 (StateAt 177445 0)
    (StateAt 177446 512) := by
  apply set_counter 177445 0 512 (.ADDI .x20 .x0 512) (reads_at 177445 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body177446 (c : Word) : Fragment im 4 4 0
    (At (addr 177446) c) (At (addr 177450) c) := by
  have h177446 := lineWord 177446 177450 4 0 c (by decide) (by decide) pc177446
  exact h177446

private theorem body177450 (c : Word) : Fragment im 5644 21516 2048
    (At (addr 177450) c) (At (addr 183094) c) := by
  have h177450 := lineWord 177450 178218 2935 280 c (by decide) (by decide) pc177450
  have h178218 := lineWord 178218 178986 2917 277 c (by decide) (by decide) pc178218
  have h178986 := lineWord 178986 179754 2931 279 c (by decide) (by decide) pc178986
  have h179754 := lineWord 179754 180522 2935 280 c (by decide) (by decide) pc179754
  have h180522 := lineWord 180522 181290 2917 277 c (by decide) (by decide) pc180522
  have h181290 := lineWord 181290 182058 2931 279 c (by decide) (by decide) pc181290
  have h182058 := lineWord 182058 182826 2935 280 c (by decide) (by decide) pc182058
  have h182826 := lineWord 182826 183094 1015 96 c (by decide) (by decide) pc182826
  exact (compose (compose (compose h177450 h178218) (compose h178986 h179754)) (compose (compose h180522 h181290) (compose h182058 h182826)))

private theorem repeat177450 : Fragment im 2891263
    11017727 1048576 (StateAt 177450 512) (StateAt 183097 0) :=
  loop 177450 183094 511 21516 2048 (by decide) 2074568
    body177450 (reads_at 183094 _ rfl) (reads_at 183095 _ rfl) (reads_at 183096 _ rfl) rfl

private theorem body183097 (c : Word) : Fragment im 6 6 0
    (At (addr 183097) c) (At (addr 183103) c) := by
  have h183097 := lineWord 183097 183103 6 0 c (by decide) (by decide) pc183097
  exact h183097

private theorem reset183103 : Fragment im 1 1 0 (StateAt 183103 0)
    (StateAt 183104 256) := by
  apply set_counter 183103 0 256 (.ADDI .x20 .x0 256) (reads_at 183103 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body183104 (c : Word) : Fragment im 4 4 0
    (At (addr 183104) c) (At (addr 183108) c) := by
  have h183104 := lineWord 183104 183108 4 0 c (by decide) (by decide) pc183104
  exact h183104

private theorem body183108 (c : Word) : Fragment im 6668 29708 3072
    (At (addr 183108) c) (At (addr 189776) c) := by
  have h183108 := lineWord 183108 183876 3423 354 c (by decide) (by decide) pc183108
  have h183876 := lineWord 183876 184644 3423 354 c (by decide) (by decide) pc183876
  have h184644 := lineWord 184644 185412 3423 354 c (by decide) (by decide) pc184644
  have h185412 := lineWord 185412 186180 3423 354 c (by decide) (by decide) pc185412
  have h186180 := lineWord 186180 186948 3423 354 c (by decide) (by decide) pc186180
  have h186948 := lineWord 186948 187716 3423 354 c (by decide) (by decide) pc186948
  have h187716 := lineWord 187716 188484 3420 354 c (by decide) (by decide) pc187716
  have h188484 := lineWord 188484 189252 3423 354 c (by decide) (by decide) pc188484
  have h189252 := lineWord 189252 189776 2327 240 c (by decide) (by decide) pc189252
  exact (compose (compose (compose h183108 h183876) (compose h184644 h185412)) (compose (compose h186180 h186948) (compose h187716 (compose h188484 h189252))))

private theorem repeat183108 : Fragment im 1707775
    7606015 786432 (StateAt 183108 256) (StateAt 189779 0) :=
  loop 183108 189776 255 29708 3072 (by decide) 2070472
    body183108 (reads_at 189776 _ rfl) (reads_at 189777 _ rfl) (reads_at 189778 _ rfl) rfl

private theorem body189779 (c : Word) : Fragment im 6 6 0
    (At (addr 189779) c) (At (addr 189785) c) := by
  have h189779 := lineWord 189779 189785 6 0 c (by decide) (by decide) pc189779
  exact h189779

private theorem reset189785 : Fragment im 1 1 0 (StateAt 189785 0)
    (StateAt 189786 128) := by
  apply set_counter 189785 0 128 (.ADDI .x20 .x0 128) (reads_at 189785 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body189786 (c : Word) : Fragment im 4 4 0
    (At (addr 189786) c) (At (addr 189790) c) := by
  have h189786 := lineWord 189786 189790 4 0 c (by decide) (by decide) pc189786
  exact h189786

private theorem body189790 (c : Word) : Fragment im 6668 29708 3072
    (At (addr 189790) c) (At (addr 196458) c) := by
  have h189790 := lineWord 189790 190558 3423 354 c (by decide) (by decide) pc189790
  have h190558 := lineWord 190558 191326 3423 354 c (by decide) (by decide) pc190558
  have h191326 := lineWord 191326 192094 3423 354 c (by decide) (by decide) pc191326
  have h192094 := lineWord 192094 192862 3423 354 c (by decide) (by decide) pc192094
  have h192862 := lineWord 192862 193630 3423 354 c (by decide) (by decide) pc192862
  have h193630 := lineWord 193630 194398 3423 354 c (by decide) (by decide) pc193630
  have h194398 := lineWord 194398 195166 3420 354 c (by decide) (by decide) pc194398
  have h195166 := lineWord 195166 195934 3423 354 c (by decide) (by decide) pc195166
  have h195934 := lineWord 195934 196458 2327 240 c (by decide) (by decide) pc195934
  exact (compose (compose (compose h189790 h190558) (compose h191326 h192094)) (compose (compose h192862 h193630) (compose h194398 (compose h195166 h195934))))

private theorem repeat189790 : Fragment im 853887
    3803007 393216 (StateAt 189790 128) (StateAt 196461 0) :=
  loop 189790 196458 127 29708 3072 (by decide) 2070472
    body189790 (reads_at 196458 _ rfl) (reads_at 196459 _ rfl) (reads_at 196460 _ rfl) rfl

private theorem body196461 (c : Word) : Fragment im 6 6 0
    (At (addr 196461) c) (At (addr 196467) c) := by
  have h196461 := lineWord 196461 196467 6 0 c (by decide) (by decide) pc196461
  exact h196461

private theorem reset196467 : Fragment im 1 1 0 (StateAt 196467 0)
    (StateAt 196468 64) := by
  apply set_counter 196467 0 64 (.ADDI .x20 .x0 64) (reads_at 196467 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body196468 (c : Word) : Fragment im 4 4 0
    (At (addr 196468) c) (At (addr 196472) c) := by
  have h196468 := lineWord 196468 196472 4 0 c (by decide) (by decide) pc196468
  exact h196468

private theorem body196472 (c : Word) : Fragment im 7180 33804 3584
    (At (addr 196472) c) (At (addr 203652) c) := by
  have h196472 := lineWord 196472 197240 3625 385 c (by decide) (by decide) pc196472
  have h197240 := lineWord 197240 198008 3614 383 c (by decide) (by decide) pc197240
  have h198008 := lineWord 198008 198776 3600 381 c (by decide) (by decide) pc198008
  have h198776 := lineWord 198776 199544 3621 384 c (by decide) (by decide) pc198776
  have h199544 := lineWord 199544 200312 3625 385 c (by decide) (by decide) pc199544
  have h200312 := lineWord 200312 201080 3614 383 c (by decide) (by decide) pc200312
  have h201080 := lineWord 201080 201848 3614 383 c (by decide) (by decide) pc201080
  have h201848 := lineWord 201848 202616 3607 382 c (by decide) (by decide) pc201848
  have h202616 := lineWord 202616 203384 3628 385 c (by decide) (by decide) pc202616
  have h203384 := lineWord 203384 203652 1256 133 c (by decide) (by decide) pc203384
  exact (compose (compose (compose h196472 h197240) (compose h198008 (compose h198776 h199544))) (compose (compose h200312 h201080) (compose h201848 (compose h202616 h203384))))

private theorem repeat196472 : Fragment im 459711
    2163647 229376 (StateAt 196472 64) (StateAt 203655 0) :=
  loop 196472 203652 63 33804 3584 (by decide) 2068424
    body196472 (reads_at 203652 _ rfl) (reads_at 203653 _ rfl) (reads_at 203654 _ rfl) rfl

private theorem body203655 (c : Word) : Fragment im 6 6 0
    (At (addr 203655) c) (At (addr 203661) c) := by
  have h203655 := lineWord 203655 203661 6 0 c (by decide) (by decide) pc203655
  exact h203655

private theorem reset203661 : Fragment im 1 1 0 (StateAt 203661 0)
    (StateAt 203662 32) := by
  apply set_counter 203661 0 32 (.ADDI .x20 .x0 32) (reads_at 203661 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body203662 (c : Word) : Fragment im 4 4 0
    (At (addr 203662) c) (At (addr 203666) c) := by
  have h203662 := lineWord 203662 203666 4 0 c (by decide) (by decide) pc203662
  exact h203662

private theorem body203666 (c : Word) : Fragment im 7692 37900 4096
    (At (addr 203666) c) (At (addr 211358) c) := by
  have h203666 := lineWord 203666 204434 3777 408 c (by decide) (by decide) pc203666
  have h204434 := lineWord 204434 205202 3784 409 c (by decide) (by decide) pc204434
  have h205202 := lineWord 205202 205970 3784 409 c (by decide) (by decide) pc205202
  have h205970 := lineWord 205970 206738 3791 410 c (by decide) (by decide) pc205970
  have h206738 := lineWord 206738 207506 3798 411 c (by decide) (by decide) pc206738
  have h207506 := lineWord 207506 208274 3784 409 c (by decide) (by decide) pc207506
  have h208274 := lineWord 208274 209042 3780 408 c (by decide) (by decide) pc208274
  have h209042 := lineWord 209042 209810 3777 408 c (by decide) (by decide) pc209042
  have h209810 := lineWord 209810 210578 3777 408 c (by decide) (by decide) pc209810
  have h210578 := lineWord 210578 211346 3784 409 c (by decide) (by decide) pc210578
  have h211346 := lineWord 211346 211358 64 7 c (by decide) (by decide) pc211346
  exact (compose (compose (compose h203666 h204434) (compose h205202 (compose h205970 h206738))) (compose (compose h207506 (compose h208274 h209042)) (compose h209810 (compose h210578 h211346))))

private theorem repeat203666 : Fragment im 246239
    1212895 131072 (StateAt 203666 32) (StateAt 211361 0) :=
  loop 203666 211358 31 37900 4096 (by decide) 2066376
    body203666 (reads_at 211358 _ rfl) (reads_at 211359 _ rfl) (reads_at 211360 _ rfl) rfl

private theorem body211361 (c : Word) : Fragment im 6 6 0
    (At (addr 211361) c) (At (addr 211367) c) := by
  have h211361 := lineWord 211361 211367 6 0 c (by decide) (by decide) pc211361
  exact h211361

private theorem reset211367 : Fragment im 1 1 0 (StateAt 211367 0)
    (StateAt 211368 16) := by
  apply set_counter 211367 0 16 (.ADDI .x20 .x0 16) (reads_at 211367 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body211368 (c : Word) : Fragment im 4 4 0
    (At (addr 211368) c) (At (addr 211372) c) := by
  have h211368 := lineWord 211368 211372 4 0 c (by decide) (by decide) pc211368
  exact h211368

private theorem body211372 (c : Word) : Fragment im 7692 37900 4096
    (At (addr 211372) c) (At (addr 219064) c) := by
  have h211372 := lineWord 211372 212140 3777 408 c (by decide) (by decide) pc211372
  have h212140 := lineWord 212140 212908 3784 409 c (by decide) (by decide) pc212140
  have h212908 := lineWord 212908 213676 3784 409 c (by decide) (by decide) pc212908
  have h213676 := lineWord 213676 214444 3791 410 c (by decide) (by decide) pc213676
  have h214444 := lineWord 214444 215212 3798 411 c (by decide) (by decide) pc214444
  have h215212 := lineWord 215212 215980 3784 409 c (by decide) (by decide) pc215212
  have h215980 := lineWord 215980 216748 3780 408 c (by decide) (by decide) pc215980
  have h216748 := lineWord 216748 217516 3777 408 c (by decide) (by decide) pc216748
  have h217516 := lineWord 217516 218284 3777 408 c (by decide) (by decide) pc217516
  have h218284 := lineWord 218284 219052 3784 409 c (by decide) (by decide) pc218284
  have h219052 := lineWord 219052 219064 64 7 c (by decide) (by decide) pc219052
  exact (compose (compose (compose h211372 h212140) (compose h212908 (compose h213676 h214444))) (compose (compose h215212 (compose h215980 h216748)) (compose h217516 (compose h218284 h219052))))

private theorem repeat211372 : Fragment im 123119
    606447 65536 (StateAt 211372 16) (StateAt 219067 0) :=
  loop 211372 219064 15 37900 4096 (by decide) 2066376
    body211372 (reads_at 219064 _ rfl) (reads_at 219065 _ rfl) (reads_at 219066 _ rfl) rfl

private theorem body219067 (c : Word) : Fragment im 6 6 0
    (At (addr 219067) c) (At (addr 219073) c) := by
  have h219067 := lineWord 219067 219073 6 0 c (by decide) (by decide) pc219067
  exact h219067

private theorem reset219073 : Fragment im 1 1 0 (StateAt 219073 0)
    (StateAt 219074 8) := by
  apply set_counter 219073 0 8 (.ADDI .x20 .x0 8) (reads_at 219073 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body219074 (c : Word) : Fragment im 4 4 0
    (At (addr 219074) c) (At (addr 219078) c) := by
  have h219074 := lineWord 219074 219078 4 0 c (by decide) (by decide) pc219074
  exact h219074

private theorem body219078 (c : Word) : Fragment im 8204 41996 4608
    (At (addr 219078) c) (At (addr 227282) c) := by
  have h219078 := lineWord 219078 219846 3936 432 c (by decide) (by decide) pc219078
  have h219846 := lineWord 219846 220614 3936 432 c (by decide) (by decide) pc219846
  have h220614 := lineWord 220614 221382 3933 432 c (by decide) (by decide) pc220614
  have h221382 := lineWord 221382 222150 3936 432 c (by decide) (by decide) pc221382
  have h222150 := lineWord 222150 222918 3929 431 c (by decide) (by decide) pc222150
  have h222918 := lineWord 222918 223686 3922 430 c (by decide) (by decide) pc222918
  have h223686 := lineWord 223686 224454 3929 431 c (by decide) (by decide) pc223686
  have h224454 := lineWord 224454 225222 3936 432 c (by decide) (by decide) pc224454
  have h225222 := lineWord 225222 225990 3922 430 c (by decide) (by decide) pc225222
  have h225990 := lineWord 225990 226758 3929 431 c (by decide) (by decide) pc225990
  have h226758 := lineWord 226758 227282 2688 295 c (by decide) (by decide) pc226758
  exact (compose (compose (compose h219078 h219846) (compose h220614 (compose h221382 h222150))) (compose (compose h222918 (compose h223686 h224454)) (compose h225222 (compose h225990 h226758))))

private theorem repeat219078 : Fragment im 65655
    335991 36864 (StateAt 219078 8) (StateAt 227285 0) :=
  loop 219078 227282 7 41996 4608 (by decide) 2064328
    body219078 (reads_at 227282 _ rfl) (reads_at 227283 _ rfl) (reads_at 227284 _ rfl) rfl

private theorem body227285 (c : Word) : Fragment im 6 6 0
    (At (addr 227285) c) (At (addr 227291) c) := by
  have h227285 := lineWord 227285 227291 6 0 c (by decide) (by decide) pc227285
  exact h227285

private theorem reset227291 : Fragment im 1 1 0 (StateAt 227291 0)
    (StateAt 227292 4) := by
  apply set_counter 227291 0 4 (.ADDI .x20 .x0 4) (reads_at 227291 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body227292 (c : Word) : Fragment im 4 4 0
    (At (addr 227292) c) (At (addr 227296) c) := by
  have h227292 := lineWord 227292 227296 4 0 c (by decide) (by decide) pc227292
  exact h227292

private theorem body227296 (c : Word) : Fragment im 8204 41996 4608
    (At (addr 227296) c) (At (addr 235500) c) := by
  have h227296 := lineWord 227296 228064 3936 432 c (by decide) (by decide) pc227296
  have h228064 := lineWord 228064 228832 3936 432 c (by decide) (by decide) pc228064
  have h228832 := lineWord 228832 229600 3933 432 c (by decide) (by decide) pc228832
  have h229600 := lineWord 229600 230368 3936 432 c (by decide) (by decide) pc229600
  have h230368 := lineWord 230368 231136 3929 431 c (by decide) (by decide) pc230368
  have h231136 := lineWord 231136 231904 3922 430 c (by decide) (by decide) pc231136
  have h231904 := lineWord 231904 232672 3929 431 c (by decide) (by decide) pc231904
  have h232672 := lineWord 232672 233440 3936 432 c (by decide) (by decide) pc232672
  have h233440 := lineWord 233440 234208 3922 430 c (by decide) (by decide) pc233440
  have h234208 := lineWord 234208 234976 3929 431 c (by decide) (by decide) pc234208
  have h234976 := lineWord 234976 235500 2688 295 c (by decide) (by decide) pc234976
  exact (compose (compose (compose h227296 h228064) (compose h228832 (compose h229600 h230368))) (compose (compose h231136 (compose h231904 h232672)) (compose h233440 (compose h234208 h234976))))

private theorem repeat227296 : Fragment im 32827
    167995 18432 (StateAt 227296 4) (StateAt 235503 0) :=
  loop 227296 235500 3 41996 4608 (by decide) 2064328
    body227296 (reads_at 235500 _ rfl) (reads_at 235501 _ rfl) (reads_at 235502 _ rfl) rfl

private theorem body235503 (c : Word) : Fragment im 6 6 0
    (At (addr 235503) c) (At (addr 235509) c) := by
  have h235503 := lineWord 235503 235509 6 0 c (by decide) (by decide) pc235503
  exact h235503

private theorem reset235509 : Fragment im 1 1 0 (StateAt 235509 0)
    (StateAt 235510 2) := by
  apply set_counter 235509 0 2 (.ADDI .x20 .x0 2) (reads_at 235509 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body235510 (c : Word) : Fragment im 4 4 0
    (At (addr 235510) c) (At (addr 235514) c) := by
  have h235510 := lineWord 235510 235514 4 0 c (by decide) (by decide) pc235510
  exact h235510

private theorem body235514 (c : Word) : Fragment im 8204 41996 4608
    (At (addr 235514) c) (At (addr 243718) c) := by
  have h235514 := lineWord 235514 236282 3936 432 c (by decide) (by decide) pc235514
  have h236282 := lineWord 236282 237050 3936 432 c (by decide) (by decide) pc236282
  have h237050 := lineWord 237050 237818 3933 432 c (by decide) (by decide) pc237050
  have h237818 := lineWord 237818 238586 3936 432 c (by decide) (by decide) pc237818
  have h238586 := lineWord 238586 239354 3929 431 c (by decide) (by decide) pc238586
  have h239354 := lineWord 239354 240122 3922 430 c (by decide) (by decide) pc239354
  have h240122 := lineWord 240122 240890 3929 431 c (by decide) (by decide) pc240122
  have h240890 := lineWord 240890 241658 3936 432 c (by decide) (by decide) pc240890
  have h241658 := lineWord 241658 242426 3922 430 c (by decide) (by decide) pc241658
  have h242426 := lineWord 242426 243194 3929 431 c (by decide) (by decide) pc242426
  have h243194 := lineWord 243194 243718 2688 295 c (by decide) (by decide) pc243194
  exact (compose (compose (compose h235514 h236282) (compose h237050 (compose h237818 h238586))) (compose (compose h239354 (compose h240122 h240890)) (compose h241658 (compose h242426 h243194))))

private theorem repeat235514 : Fragment im 16413
    83997 9216 (StateAt 235514 2) (StateAt 243721 0) :=
  loop 235514 243718 1 41996 4608 (by decide) 2064328
    body235514 (reads_at 243718 _ rfl) (reads_at 243719 _ rfl) (reads_at 243720 _ rfl) rfl

private theorem body243721 (c : Word) : Fragment im 6 6 0
    (At (addr 243721) c) (At (addr 243727) c) := by
  have h243721 := lineWord 243721 243727 6 0 c (by decide) (by decide) pc243721
  exact h243721

private theorem reset243727 : Fragment im 1 1 0 (StateAt 243727 0)
    (StateAt 243728 1) := by
  apply set_counter 243727 0 1 (.ADDI .x20 .x0 1) (reads_at 243727 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body243728 (c : Word) : Fragment im 7700 37908 4096
    (At (addr 243728) c) (At (addr 251428) c) := by
  have h243728 := lineWord 243728 244496 3777 408 c (by decide) (by decide) pc243728
  have h244496 := lineWord 244496 245264 3777 408 c (by decide) (by decide) pc244496
  have h245264 := lineWord 245264 246032 3777 408 c (by decide) (by decide) pc245264
  have h246032 := lineWord 246032 246800 3784 409 c (by decide) (by decide) pc246032
  have h246800 := lineWord 246800 247568 3791 410 c (by decide) (by decide) pc246800
  have h247568 := lineWord 247568 248336 3784 409 c (by decide) (by decide) pc247568
  have h248336 := lineWord 248336 249104 3791 410 c (by decide) (by decide) pc248336
  have h249104 := lineWord 249104 249872 3784 409 c (by decide) (by decide) pc249104
  have h249872 := lineWord 249872 250640 3784 409 c (by decide) (by decide) pc249872
  have h250640 := lineWord 250640 251408 3780 408 c (by decide) (by decide) pc250640
  have h251408 := lineWord 251408 251428 79 8 c (by decide) (by decide) pc251408
  exact (compose (compose (compose h243728 h244496) (compose h245264 (compose h246032 h246800))) (compose (compose h247568 (compose h248336 h249104)) (compose h249872 (compose h250640 h251408))))

private theorem reset251428 : Fragment im 1 1 0 (StateAt 251428 1)
    (StateAt 251429 1) := by
  apply set_counter 251428 1 1 (.ADDI .x20 .x0 1) (reads_at 251428 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body251429 (c : Word) : Fragment im 3854 18958 2048
    (At (addr 251429) c) (At (addr 255283) c) := by
  have h251429 := lineWord 251429 252197 3777 408 c (by decide) (by decide) pc251429
  have h252197 := lineWord 252197 252965 3777 408 c (by decide) (by decide) pc252197
  have h252965 := lineWord 252965 253733 3777 408 c (by decide) (by decide) pc252965
  have h253733 := lineWord 253733 254501 3784 409 c (by decide) (by decide) pc253733
  have h254501 := lineWord 254501 255269 3791 410 c (by decide) (by decide) pc254501
  have h255269 := lineWord 255269 255283 52 5 c (by decide) (by decide) pc255269
  exact (compose (compose h251429 (compose h252197 h252965)) (compose h253733 (compose h254501 h255269)))

private theorem reset255283 : Fragment im 1 1 0 (StateAt 255283 1)
    (StateAt 255284 1) := by
  apply set_counter 255283 1 1 (.ADDI .x20 .x0 1) (reads_at 255283 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body255284 (c : Word) : Fragment im 650 1546 128
    (At (addr 255284) c) (At (addr 255934) c) := by
  have h255284 := lineWord 255284 255934 1546 128 c (by decide) (by decide) pc255284
  exact h255284

private theorem reset255934 : Fragment im 1 1 0 (StateAt 255934 1)
    (StateAt 255935 1) := by
  apply set_counter 255934 1 1 (.ADDI .x20 .x0 1) (reads_at 255934 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body255935 (c : Word) : Fragment im 264 712 64
    (At (addr 255935) c) (At (addr 256199) c) := by
  have h255935 := lineWord 255935 256199 712 64 c (by decide) (by decide) pc255935
  exact h255935

private theorem reset256199 : Fragment im 1 1 0 (StateAt 256199 1)
    (StateAt 256200 1) := by
  apply set_counter 256199 1 1 (.ADDI .x20 .x0 1) (reads_at 256199 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body256200 (c : Word) : Fragment im 136 360 32
    (At (addr 256200) c) (At (addr 256336) c) := by
  have h256200 := lineWord 256200 256336 360 32 c (by decide) (by decide) pc256200
  exact h256200

private theorem reset256336 : Fragment im 1 1 0 (StateAt 256336 1)
    (StateAt 256337 1) := by
  apply set_counter 256336 1 1 (.ADDI .x20 .x0 1) (reads_at 256336 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body256337 (c : Word) : Fragment im 72 184 16
    (At (addr 256337) c) (At (addr 256409) c) := by
  have h256337 := lineWord 256337 256409 184 16 c (by decide) (by decide) pc256337
  exact h256337

private theorem reset256409 : Fragment im 1 1 0 (StateAt 256409 1)
    (StateAt 256410 1) := by
  apply set_counter 256409 1 1 (.ADDI .x20 .x0 1) (reads_at 256409 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body256410 (c : Word) : Fragment im 40 96 8
    (At (addr 256410) c) (At (addr 256450) c) := by
  have h256410 := lineWord 256410 256450 96 8 c (by decide) (by decide) pc256410
  exact h256410

private theorem reset256450 : Fragment im 1 1 0 (StateAt 256450 1)
    (StateAt 256451 1) := by
  apply set_counter 256450 1 1 (.ADDI .x20 .x0 1) (reads_at 256450 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body256451 (c : Word) : Fragment im 24 52 4
    (At (addr 256451) c) (At (addr 256475) c) := by
  have h256451 := lineWord 256451 256475 52 4 c (by decide) (by decide) pc256451
  exact h256451

private theorem reset256475 : Fragment im 1 1 0 (StateAt 256475 1)
    (StateAt 256476 1) := by
  apply set_counter 256475 1 1 (.ADDI .x20 .x0 1) (reads_at 256475 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body256476 (c : Word) : Fragment im 16 30 2
    (At (addr 256476) c) (At (addr 256492) c) := by
  have h256476 := lineWord 256476 256492 30 2 c (by decide) (by decide) pc256476
  exact h256476

private theorem reset256492 : Fragment im 1 1 0 (StateAt 256492 1)
    (StateAt 256493 1) := by
  apply set_counter 256492 1 1 (.ADDI .x20 .x0 1) (reads_at 256492 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body256493 (c : Word) : Fragment im 15 22 1
    (At (addr 256493) c) (At (addr 256508) c) := by
  have h256493 := lineWord 256493 256508 22 1 c (by decide) (by decide) pc256493
  exact h256493

/-- Every supported execution from the public-call entry to the halt setup,
including executions stopped early by an invalid access. -/
theorem main_body : Fragment im 325064804 720423005 56030463
    (StateAt 8 0) (StateAt 256508 1) := by
  exact (compose (compose (compose (compose (compose (compose (body8 0) reset18) (compose repeat19 (compose (body53016 0) reset53024))) (compose (compose (body53025 1024) repeat53027) (compose (body102374 0) (compose reset102380 (body102381 1024))))) (compose (compose (compose repeat102383 (body127058 0)) (compose reset127064 (compose (body127065 512) repeat127067))) (compose (compose (body151742 0) reset151748) (compose (body151749 512) (compose repeat151751 (body168186 0)))))) (compose (compose (compose (compose reset168192 (body168193 512)) (compose repeat168196 (compose (body177439 0) reset177445))) (compose (compose (body177446 512) repeat177450) (compose (body183097 0) (compose reset183103 (body183104 256))))) (compose (compose (compose repeat183108 (body189779 0)) (compose reset189785 (compose (body189786 128) repeat189790))) (compose (compose (body196461 0) reset196467) (compose (body196468 64) (compose repeat196472 (body203655 0))))))) (compose (compose (compose (compose (compose reset203661 (body203662 32)) (compose repeat203666 (compose (body211361 0) reset211367))) (compose (compose (body211368 16) repeat211372) (compose (body219067 0) (compose reset219073 (body219074 8))))) (compose (compose (compose repeat219078 (body227285 0)) (compose reset227291 (compose (body227292 4) repeat227296))) (compose (compose (body235503 0) reset235509) (compose (body235510 2) (compose repeat235514 (body243721 0)))))) (compose (compose (compose (compose reset243727 (body243728 1)) (compose reset251428 (compose (body251429 1) reset255283))) (compose (compose (body255284 1) reset255934) (compose (body255935 1) (compose reset256199 (body256200 1))))) (compose (compose (compose reset256336 (body256337 1)) (compose reset256409 (compose (body256410 1) reset256450))) (compose (compose (body256451 1) reset256475) (compose (body256476 1) (compose reset256492 (body256493 1))))))))

end CommitGolfCandidate.Reconstruction.CommitAssembly
