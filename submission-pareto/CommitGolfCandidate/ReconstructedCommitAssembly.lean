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
    (StateAt 102381 512) := by
  apply set_counter 102380 0 512 (.ADDI .x20 .x0 512) (reads_at 102380 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body102381 (c : Word) : Fragment im 2 2 0
    (At (addr 102381) c) (At (addr 102383) c) := by
  have h102381 := lineWord 102381 102383 2 0 c (by decide) (by decide) pc102381
  exact h102381

private theorem body102383 (c : Word) : Fragment im 49344 106688 8192
    (At (addr 102383) c) (At (addr 151727) c) := by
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
  have h126959 := lineWord 126959 127727 1664 128 c (by decide) (by decide) pc126959
  have h127727 := lineWord 127727 128495 1657 127 c (by decide) (by decide) pc127727
  have h128495 := lineWord 128495 129263 1664 128 c (by decide) (by decide) pc128495
  have h129263 := lineWord 129263 130031 1657 127 c (by decide) (by decide) pc129263
  have h130031 := lineWord 130031 130799 1664 128 c (by decide) (by decide) pc130031
  have h130799 := lineWord 130799 131567 1657 127 c (by decide) (by decide) pc130799
  have h131567 := lineWord 131567 132335 1664 128 c (by decide) (by decide) pc131567
  have h132335 := lineWord 132335 133103 1657 127 c (by decide) (by decide) pc132335
  have h133103 := lineWord 133103 133871 1664 128 c (by decide) (by decide) pc133103
  have h133871 := lineWord 133871 134639 1657 127 c (by decide) (by decide) pc133871
  have h134639 := lineWord 134639 135407 1664 128 c (by decide) (by decide) pc134639
  have h135407 := lineWord 135407 136175 1657 127 c (by decide) (by decide) pc135407
  have h136175 := lineWord 136175 136943 1664 128 c (by decide) (by decide) pc136175
  have h136943 := lineWord 136943 137711 1657 127 c (by decide) (by decide) pc136943
  have h137711 := lineWord 137711 138479 1664 128 c (by decide) (by decide) pc137711
  have h138479 := lineWord 138479 139247 1657 127 c (by decide) (by decide) pc138479
  have h139247 := lineWord 139247 140015 1664 128 c (by decide) (by decide) pc139247
  have h140015 := lineWord 140015 140783 1657 127 c (by decide) (by decide) pc140015
  have h140783 := lineWord 140783 141551 1664 128 c (by decide) (by decide) pc140783
  have h141551 := lineWord 141551 142319 1657 127 c (by decide) (by decide) pc141551
  have h142319 := lineWord 142319 143087 1664 128 c (by decide) (by decide) pc142319
  have h143087 := lineWord 143087 143855 1657 127 c (by decide) (by decide) pc143087
  have h143855 := lineWord 143855 144623 1664 128 c (by decide) (by decide) pc143855
  have h144623 := lineWord 144623 145391 1657 127 c (by decide) (by decide) pc144623
  have h145391 := lineWord 145391 146159 1664 128 c (by decide) (by decide) pc145391
  have h146159 := lineWord 146159 146927 1657 127 c (by decide) (by decide) pc146159
  have h146927 := lineWord 146927 147695 1664 128 c (by decide) (by decide) pc146927
  have h147695 := lineWord 147695 148463 1657 127 c (by decide) (by decide) pc147695
  have h148463 := lineWord 148463 149231 1664 128 c (by decide) (by decide) pc148463
  have h149231 := lineWord 149231 149999 1657 127 c (by decide) (by decide) pc149231
  have h149999 := lineWord 149999 150767 1664 128 c (by decide) (by decide) pc149999
  have h150767 := lineWord 150767 151535 1657 127 c (by decide) (by decide) pc150767
  have h151535 := lineWord 151535 151727 416 32 c (by decide) (by decide) pc151535
  exact (compose (compose (compose (compose (compose (compose h102383 h103151) (compose h103919 h104687)) (compose (compose h105455 h106223) (compose h106991 h107759))) (compose (compose (compose h108527 h109295) (compose h110063 h110831)) (compose (compose h111599 h112367) (compose h113135 h113903)))) (compose (compose (compose (compose h114671 h115439) (compose h116207 h116975)) (compose (compose h117743 h118511) (compose h119279 h120047))) (compose (compose (compose h120815 h121583) (compose h122351 h123119)) (compose (compose h123887 h124655) (compose h125423 h126191))))) (compose (compose (compose (compose (compose h126959 h127727) (compose h128495 h129263)) (compose (compose h130031 h130799) (compose h131567 h132335))) (compose (compose (compose h133103 h133871) (compose h134639 h135407)) (compose (compose h136175 h136943) (compose h137711 h138479)))) (compose (compose (compose (compose h139247 h140015) (compose h140783 h141551)) (compose (compose h142319 h143087) (compose h143855 h144623))) (compose (compose (compose h145391 h146159) (compose h146927 h147695)) (compose (compose h148463 h149231) (compose h149999 (compose h150767 h151535)))))))

private theorem repeat102383 : Fragment im 25265663
    54625791 4194304 (StateAt 102383 512) (StateAt 151730 0) :=
  loop 102383 151727 511 106688 8192 (by decide) 1899768
    body102383 (reads_at 151727 _ rfl) (reads_at 151728 _ rfl) (reads_at 151729 _ rfl) rfl

private theorem body151730 (c : Word) : Fragment im 6 6 0
    (At (addr 151730) c) (At (addr 151736) c) := by
  have h151730 := lineWord 151730 151736 6 0 c (by decide) (by decide) pc151730
  exact h151730

private theorem reset151736 : Fragment im 1 1 0 (StateAt 151736 0)
    (StateAt 151737 512) := by
  apply set_counter 151736 0 512 (.ADDI .x20 .x0 512) (reads_at 151736 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body151737 (c : Word) : Fragment im 2 2 0
    (At (addr 151737) c) (At (addr 151739) c) := by
  have h151737 := lineWord 151737 151739 2 0 c (by decide) (by decide) pc151737
  exact h151737

private theorem body151739 (c : Word) : Fragment im 24672 53344 4096
    (At (addr 151739) c) (At (addr 176411) c) := by
  have h151739 := lineWord 151739 152507 1664 128 c (by decide) (by decide) pc151739
  have h152507 := lineWord 152507 153275 1657 127 c (by decide) (by decide) pc152507
  have h153275 := lineWord 153275 154043 1664 128 c (by decide) (by decide) pc153275
  have h154043 := lineWord 154043 154811 1657 127 c (by decide) (by decide) pc154043
  have h154811 := lineWord 154811 155579 1664 128 c (by decide) (by decide) pc154811
  have h155579 := lineWord 155579 156347 1657 127 c (by decide) (by decide) pc155579
  have h156347 := lineWord 156347 157115 1664 128 c (by decide) (by decide) pc156347
  have h157115 := lineWord 157115 157883 1657 127 c (by decide) (by decide) pc157115
  have h157883 := lineWord 157883 158651 1664 128 c (by decide) (by decide) pc157883
  have h158651 := lineWord 158651 159419 1657 127 c (by decide) (by decide) pc158651
  have h159419 := lineWord 159419 160187 1664 128 c (by decide) (by decide) pc159419
  have h160187 := lineWord 160187 160955 1657 127 c (by decide) (by decide) pc160187
  have h160955 := lineWord 160955 161723 1664 128 c (by decide) (by decide) pc160955
  have h161723 := lineWord 161723 162491 1657 127 c (by decide) (by decide) pc161723
  have h162491 := lineWord 162491 163259 1664 128 c (by decide) (by decide) pc162491
  have h163259 := lineWord 163259 164027 1657 127 c (by decide) (by decide) pc163259
  have h164027 := lineWord 164027 164795 1664 128 c (by decide) (by decide) pc164027
  have h164795 := lineWord 164795 165563 1657 127 c (by decide) (by decide) pc164795
  have h165563 := lineWord 165563 166331 1664 128 c (by decide) (by decide) pc165563
  have h166331 := lineWord 166331 167099 1657 127 c (by decide) (by decide) pc166331
  have h167099 := lineWord 167099 167867 1664 128 c (by decide) (by decide) pc167099
  have h167867 := lineWord 167867 168635 1657 127 c (by decide) (by decide) pc167867
  have h168635 := lineWord 168635 169403 1664 128 c (by decide) (by decide) pc168635
  have h169403 := lineWord 169403 170171 1657 127 c (by decide) (by decide) pc169403
  have h170171 := lineWord 170171 170939 1664 128 c (by decide) (by decide) pc170171
  have h170939 := lineWord 170939 171707 1657 127 c (by decide) (by decide) pc170939
  have h171707 := lineWord 171707 172475 1664 128 c (by decide) (by decide) pc171707
  have h172475 := lineWord 172475 173243 1657 127 c (by decide) (by decide) pc172475
  have h173243 := lineWord 173243 174011 1664 128 c (by decide) (by decide) pc173243
  have h174011 := lineWord 174011 174779 1657 127 c (by decide) (by decide) pc174011
  have h174779 := lineWord 174779 175547 1664 128 c (by decide) (by decide) pc174779
  have h175547 := lineWord 175547 176315 1657 127 c (by decide) (by decide) pc175547
  have h176315 := lineWord 176315 176411 208 16 c (by decide) (by decide) pc176315
  exact (compose (compose (compose (compose (compose h151739 h152507) (compose h153275 h154043)) (compose (compose h154811 h155579) (compose h156347 h157115))) (compose (compose (compose h157883 h158651) (compose h159419 h160187)) (compose (compose h160955 h161723) (compose h162491 h163259)))) (compose (compose (compose (compose h164027 h164795) (compose h165563 h166331)) (compose (compose h167099 h167867) (compose h168635 h169403))) (compose (compose (compose h170171 h170939) (compose h171707 h172475)) (compose (compose h173243 h174011) (compose h174779 (compose h175547 h176315))))))

private theorem repeat151739 : Fragment im 12633599
    27313663 2097152 (StateAt 151739 512) (StateAt 176414 0) :=
  loop 151739 176411 511 53344 4096 (by decide) 1998456
    body151739 (reads_at 176411 _ rfl) (reads_at 176412 _ rfl) (reads_at 176413 _ rfl) rfl

private theorem body176414 (c : Word) : Fragment im 6 6 0
    (At (addr 176414) c) (At (addr 176420) c) := by
  have h176414 := lineWord 176414 176420 6 0 c (by decide) (by decide) pc176414
  exact h176414

private theorem reset176420 : Fragment im 1 1 0 (StateAt 176420 0)
    (StateAt 176421 512) := by
  apply set_counter 176420 0 512 (.ADDI .x20 .x0 512) (reads_at 176420 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body176421 (c : Word) : Fragment im 2 2 0
    (At (addr 176421) c) (At (addr 176423) c) := by
  have h176421 := lineWord 176421 176423 2 0 c (by decide) (by decide) pc176421
  exact h176421

private theorem body176423 (c : Word) : Fragment im 16432 45104 4096
    (At (addr 176423) c) (At (addr 192855) c) := by
  have h176423 := lineWord 176423 177191 2112 192 c (by decide) (by decide) pc176423
  have h177191 := lineWord 177191 177959 2112 192 c (by decide) (by decide) pc177191
  have h177959 := lineWord 177959 178727 2098 190 c (by decide) (by decide) pc177959
  have h178727 := lineWord 178727 179495 2112 192 c (by decide) (by decide) pc178727
  have h179495 := lineWord 179495 180263 2112 192 c (by decide) (by decide) pc179495
  have h180263 := lineWord 180263 181031 2105 191 c (by decide) (by decide) pc180263
  have h181031 := lineWord 181031 181799 2105 191 c (by decide) (by decide) pc181031
  have h181799 := lineWord 181799 182567 2112 192 c (by decide) (by decide) pc181799
  have h182567 := lineWord 182567 183335 2112 192 c (by decide) (by decide) pc182567
  have h183335 := lineWord 183335 184103 2105 191 c (by decide) (by decide) pc183335
  have h184103 := lineWord 184103 184871 2105 191 c (by decide) (by decide) pc184103
  have h184871 := lineWord 184871 185639 2112 192 c (by decide) (by decide) pc184871
  have h185639 := lineWord 185639 186407 2105 191 c (by decide) (by decide) pc185639
  have h186407 := lineWord 186407 187175 2105 191 c (by decide) (by decide) pc186407
  have h187175 := lineWord 187175 187943 2112 192 c (by decide) (by decide) pc187175
  have h187943 := lineWord 187943 188711 2112 192 c (by decide) (by decide) pc187943
  have h188711 := lineWord 188711 189479 2105 191 c (by decide) (by decide) pc188711
  have h189479 := lineWord 189479 190247 2105 191 c (by decide) (by decide) pc189479
  have h190247 := lineWord 190247 191015 2112 192 c (by decide) (by decide) pc190247
  have h191015 := lineWord 191015 191783 2112 192 c (by decide) (by decide) pc191015
  have h191783 := lineWord 191783 192551 2098 190 c (by decide) (by decide) pc191783
  have h192551 := lineWord 192551 192855 836 76 c (by decide) (by decide) pc192551
  exact (compose (compose (compose (compose h176423 h177191) (compose h177959 (compose h178727 h179495))) (compose (compose h180263 (compose h181031 h181799)) (compose h182567 (compose h183335 h184103)))) (compose (compose (compose h184871 h185639) (compose h186407 (compose h187175 h187943))) (compose (compose h188711 (compose h189479 h190247)) (compose h191015 (compose h191783 h192551)))))

private theorem repeat176423 : Fragment im 8414719
    23094783 2097152 (StateAt 176423 512) (StateAt 192858 0) :=
  loop 176423 192855 511 45104 4096 (by decide) 2031416
    body176423 (reads_at 192855 _ rfl) (reads_at 192856 _ rfl) (reads_at 192857 _ rfl) rfl

private theorem body192858 (c : Word) : Fragment im 6 6 0
    (At (addr 192858) c) (At (addr 192864) c) := by
  have h192858 := lineWord 192858 192864 6 0 c (by decide) (by decide) pc192858
  exact h192858

private theorem reset192864 : Fragment im 1 1 0 (StateAt 192864 0)
    (StateAt 192865 256) := by
  apply set_counter 192864 0 256 (.ADDI .x20 .x0 256) (reads_at 192864 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body192865 (c : Word) : Fragment im 3 3 0
    (At (addr 192865) c) (At (addr 192868) c) := by
  have h192865 := lineWord 192865 192868 3 0 c (by decide) (by decide) pc192865
  exact h192865

private theorem body192868 (c : Word) : Fragment im 18480 67632 6144
    (At (addr 192868) c) (At (addr 211348) c) := by
  have h192868 := lineWord 192868 193636 2808 255 c (by decide) (by decide) pc192868
  have h193636 := lineWord 193636 194404 2815 256 c (by decide) (by decide) pc193636
  have h194404 := lineWord 194404 195172 2815 256 c (by decide) (by decide) pc194404
  have h195172 := lineWord 195172 195940 2808 255 c (by decide) (by decide) pc195172
  have h195940 := lineWord 195940 196708 2815 256 c (by decide) (by decide) pc195940
  have h196708 := lineWord 196708 197476 2811 255 c (by decide) (by decide) pc196708
  have h197476 := lineWord 197476 198244 2808 255 c (by decide) (by decide) pc197476
  have h198244 := lineWord 198244 199012 2808 255 c (by decide) (by decide) pc198244
  have h199012 := lineWord 199012 199780 2808 255 c (by decide) (by decide) pc199012
  have h199780 := lineWord 199780 200548 2808 255 c (by decide) (by decide) pc199780
  have h200548 := lineWord 200548 201316 2815 256 c (by decide) (by decide) pc200548
  have h201316 := lineWord 201316 202084 2815 256 c (by decide) (by decide) pc201316
  have h202084 := lineWord 202084 202852 2808 255 c (by decide) (by decide) pc202084
  have h202852 := lineWord 202852 203620 2815 256 c (by decide) (by decide) pc202852
  have h203620 := lineWord 203620 204388 2811 255 c (by decide) (by decide) pc203620
  have h204388 := lineWord 204388 205156 2808 255 c (by decide) (by decide) pc204388
  have h205156 := lineWord 205156 205924 2808 255 c (by decide) (by decide) pc205156
  have h205924 := lineWord 205924 206692 2808 255 c (by decide) (by decide) pc205924
  have h206692 := lineWord 206692 207460 2808 255 c (by decide) (by decide) pc206692
  have h207460 := lineWord 207460 208228 2815 256 c (by decide) (by decide) pc207460
  have h208228 := lineWord 208228 208996 2815 256 c (by decide) (by decide) pc208228
  have h208996 := lineWord 208996 209764 2808 255 c (by decide) (by decide) pc208996
  have h209764 := lineWord 209764 210532 2815 256 c (by decide) (by decide) pc209764
  have h210532 := lineWord 210532 211300 2811 255 c (by decide) (by decide) pc210532
  have h211300 := lineWord 211300 211348 168 15 c (by decide) (by decide) pc211300
  exact (compose (compose (compose (compose h192868 (compose h193636 h194404)) (compose h195172 (compose h195940 h196708))) (compose (compose h197476 (compose h198244 h199012)) (compose h199780 (compose h200548 h201316)))) (compose (compose (compose h202084 (compose h202852 h203620)) (compose h204388 (compose h205156 h205924))) (compose (compose h206692 (compose h207460 h208228)) (compose (compose h208996 h209764) (compose h210532 h211300)))))

private theorem repeat192868 : Fragment im 4731647
    17314559 1572864 (StateAt 192868 256) (StateAt 211351 0) :=
  loop 192868 211348 255 67632 6144 (by decide) 2023224
    body192868 (reads_at 211348 _ rfl) (reads_at 211349 _ rfl) (reads_at 211350 _ rfl) rfl

private theorem body211351 (c : Word) : Fragment im 6 6 0
    (At (addr 211351) c) (At (addr 211357) c) := by
  have h211351 := lineWord 211351 211357 6 0 c (by decide) (by decide) pc211351
  exact h211351

private theorem reset211357 : Fragment im 1 1 0 (StateAt 211357 0)
    (StateAt 211358 256) := by
  apply set_counter 211357 0 256 (.ADDI .x20 .x0 256) (reads_at 211357 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body211358 (c : Word) : Fragment im 4 4 0
    (At (addr 211358) c) (At (addr 211362) c) := by
  have h211358 := lineWord 211358 211362 4 0 c (by decide) (by decide) pc211358
  exact h211358

private theorem body211362 (c : Word) : Fragment im 11288 43032 4096
    (At (addr 211362) c) (At (addr 222650) c) := by
  have h211362 := lineWord 211362 212130 2935 280 c (by decide) (by decide) pc211362
  have h212130 := lineWord 212130 212898 2917 277 c (by decide) (by decide) pc212130
  have h212898 := lineWord 212898 213666 2931 279 c (by decide) (by decide) pc212898
  have h213666 := lineWord 213666 214434 2935 280 c (by decide) (by decide) pc213666
  have h214434 := lineWord 214434 215202 2917 277 c (by decide) (by decide) pc214434
  have h215202 := lineWord 215202 215970 2931 279 c (by decide) (by decide) pc215202
  have h215970 := lineWord 215970 216738 2935 280 c (by decide) (by decide) pc215970
  have h216738 := lineWord 216738 217506 2917 277 c (by decide) (by decide) pc216738
  have h217506 := lineWord 217506 218274 2931 279 c (by decide) (by decide) pc217506
  have h218274 := lineWord 218274 219042 2935 280 c (by decide) (by decide) pc218274
  have h219042 := lineWord 219042 219810 2924 278 c (by decide) (by decide) pc219042
  have h219810 := lineWord 219810 220578 2924 278 c (by decide) (by decide) pc219810
  have h220578 := lineWord 220578 221346 2935 280 c (by decide) (by decide) pc220578
  have h221346 := lineWord 221346 222114 2917 277 c (by decide) (by decide) pc221346
  have h222114 := lineWord 222114 222650 2048 195 c (by decide) (by decide) pc222114
  exact (compose (compose (compose h211362 (compose h212130 h212898)) (compose (compose h213666 h214434) (compose h215202 h215970))) (compose (compose (compose h216738 h217506) (compose h218274 h219042)) (compose (compose h219810 h220578) (compose h221346 h222114))))

private theorem repeat211362 : Fragment im 2890495
    11016959 1048576 (StateAt 211362 256) (StateAt 222653 0) :=
  loop 211362 222650 255 43032 4096 (by decide) 2051992
    body211362 (reads_at 222650 _ rfl) (reads_at 222651 _ rfl) (reads_at 222652 _ rfl) rfl

private theorem body222653 (c : Word) : Fragment im 6 6 0
    (At (addr 222653) c) (At (addr 222659) c) := by
  have h222653 := lineWord 222653 222659 6 0 c (by decide) (by decide) pc222653
  exact h222653

private theorem reset222659 : Fragment im 1 1 0 (StateAt 222659 0)
    (StateAt 222660 256) := by
  apply set_counter 222659 0 256 (.ADDI .x20 .x0 256) (reads_at 222659 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body222660 (c : Word) : Fragment im 4 4 0
    (At (addr 222660) c) (At (addr 222664) c) := by
  have h222660 := lineWord 222660 222664 4 0 c (by decide) (by decide) pc222660
  exact h222660

private theorem body222664 (c : Word) : Fragment im 6668 29708 3072
    (At (addr 222664) c) (At (addr 229332) c) := by
  have h222664 := lineWord 222664 223432 3423 354 c (by decide) (by decide) pc222664
  have h223432 := lineWord 223432 224200 3423 354 c (by decide) (by decide) pc223432
  have h224200 := lineWord 224200 224968 3423 354 c (by decide) (by decide) pc224200
  have h224968 := lineWord 224968 225736 3423 354 c (by decide) (by decide) pc224968
  have h225736 := lineWord 225736 226504 3423 354 c (by decide) (by decide) pc225736
  have h226504 := lineWord 226504 227272 3423 354 c (by decide) (by decide) pc226504
  have h227272 := lineWord 227272 228040 3420 354 c (by decide) (by decide) pc227272
  have h228040 := lineWord 228040 228808 3423 354 c (by decide) (by decide) pc228040
  have h228808 := lineWord 228808 229332 2327 240 c (by decide) (by decide) pc228808
  exact (compose (compose (compose h222664 h223432) (compose h224200 h224968)) (compose (compose h225736 h226504) (compose h227272 (compose h228040 h228808))))

private theorem repeat222664 : Fragment im 1707775
    7606015 786432 (StateAt 222664 256) (StateAt 229335 0) :=
  loop 222664 229332 255 29708 3072 (by decide) 2070472
    body222664 (reads_at 229332 _ rfl) (reads_at 229333 _ rfl) (reads_at 229334 _ rfl) rfl

private theorem body229335 (c : Word) : Fragment im 6 6 0
    (At (addr 229335) c) (At (addr 229341) c) := by
  have h229335 := lineWord 229335 229341 6 0 c (by decide) (by decide) pc229335
  exact h229335

private theorem reset229341 : Fragment im 1 1 0 (StateAt 229341 0)
    (StateAt 229342 128) := by
  apply set_counter 229341 0 128 (.ADDI .x20 .x0 128) (reads_at 229341 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body229342 (c : Word) : Fragment im 4 4 0
    (At (addr 229342) c) (At (addr 229346) c) := by
  have h229342 := lineWord 229342 229346 4 0 c (by decide) (by decide) pc229342
  exact h229342

private theorem body229346 (c : Word) : Fragment im 6668 29708 3072
    (At (addr 229346) c) (At (addr 236014) c) := by
  have h229346 := lineWord 229346 230114 3423 354 c (by decide) (by decide) pc229346
  have h230114 := lineWord 230114 230882 3423 354 c (by decide) (by decide) pc230114
  have h230882 := lineWord 230882 231650 3423 354 c (by decide) (by decide) pc230882
  have h231650 := lineWord 231650 232418 3423 354 c (by decide) (by decide) pc231650
  have h232418 := lineWord 232418 233186 3423 354 c (by decide) (by decide) pc232418
  have h233186 := lineWord 233186 233954 3423 354 c (by decide) (by decide) pc233186
  have h233954 := lineWord 233954 234722 3420 354 c (by decide) (by decide) pc233954
  have h234722 := lineWord 234722 235490 3423 354 c (by decide) (by decide) pc234722
  have h235490 := lineWord 235490 236014 2327 240 c (by decide) (by decide) pc235490
  exact (compose (compose (compose h229346 h230114) (compose h230882 h231650)) (compose (compose h232418 h233186) (compose h233954 (compose h234722 h235490))))

private theorem repeat229346 : Fragment im 853887
    3803007 393216 (StateAt 229346 128) (StateAt 236017 0) :=
  loop 229346 236014 127 29708 3072 (by decide) 2070472
    body229346 (reads_at 236014 _ rfl) (reads_at 236015 _ rfl) (reads_at 236016 _ rfl) rfl

private theorem body236017 (c : Word) : Fragment im 6 6 0
    (At (addr 236017) c) (At (addr 236023) c) := by
  have h236017 := lineWord 236017 236023 6 0 c (by decide) (by decide) pc236017
  exact h236017

private theorem reset236023 : Fragment im 1 1 0 (StateAt 236023 0)
    (StateAt 236024 64) := by
  apply set_counter 236023 0 64 (.ADDI .x20 .x0 64) (reads_at 236023 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body236024 (c : Word) : Fragment im 4 4 0
    (At (addr 236024) c) (At (addr 236028) c) := by
  have h236024 := lineWord 236024 236028 4 0 c (by decide) (by decide) pc236024
  exact h236024

private theorem body236028 (c : Word) : Fragment im 7180 33804 3584
    (At (addr 236028) c) (At (addr 243208) c) := by
  have h236028 := lineWord 236028 236796 3625 385 c (by decide) (by decide) pc236028
  have h236796 := lineWord 236796 237564 3614 383 c (by decide) (by decide) pc236796
  have h237564 := lineWord 237564 238332 3600 381 c (by decide) (by decide) pc237564
  have h238332 := lineWord 238332 239100 3621 384 c (by decide) (by decide) pc238332
  have h239100 := lineWord 239100 239868 3625 385 c (by decide) (by decide) pc239100
  have h239868 := lineWord 239868 240636 3614 383 c (by decide) (by decide) pc239868
  have h240636 := lineWord 240636 241404 3614 383 c (by decide) (by decide) pc240636
  have h241404 := lineWord 241404 242172 3607 382 c (by decide) (by decide) pc241404
  have h242172 := lineWord 242172 242940 3628 385 c (by decide) (by decide) pc242172
  have h242940 := lineWord 242940 243208 1256 133 c (by decide) (by decide) pc242940
  exact (compose (compose (compose h236028 h236796) (compose h237564 (compose h238332 h239100))) (compose (compose h239868 h240636) (compose h241404 (compose h242172 h242940))))

private theorem repeat236028 : Fragment im 459711
    2163647 229376 (StateAt 236028 64) (StateAt 243211 0) :=
  loop 236028 243208 63 33804 3584 (by decide) 2068424
    body236028 (reads_at 243208 _ rfl) (reads_at 243209 _ rfl) (reads_at 243210 _ rfl) rfl

private theorem body243211 (c : Word) : Fragment im 6 6 0
    (At (addr 243211) c) (At (addr 243217) c) := by
  have h243211 := lineWord 243211 243217 6 0 c (by decide) (by decide) pc243211
  exact h243211

private theorem reset243217 : Fragment im 1 1 0 (StateAt 243217 0)
    (StateAt 243218 64) := by
  apply set_counter 243217 0 64 (.ADDI .x20 .x0 64) (reads_at 243217 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body243218 (c : Word) : Fragment im 4 4 0
    (At (addr 243218) c) (At (addr 243222) c) := by
  have h243218 := lineWord 243218 243222 4 0 c (by decide) (by decide) pc243218
  exact h243218

private theorem body243222 (c : Word) : Fragment im 3846 18950 2048
    (At (addr 243222) c) (At (addr 247068) c) := by
  have h243222 := lineWord 243222 243990 3777 408 c (by decide) (by decide) pc243222
  have h243990 := lineWord 243990 244758 3784 409 c (by decide) (by decide) pc243990
  have h244758 := lineWord 244758 245526 3784 409 c (by decide) (by decide) pc244758
  have h245526 := lineWord 245526 246294 3791 410 c (by decide) (by decide) pc245526
  have h246294 := lineWord 246294 247062 3798 411 c (by decide) (by decide) pc246294
  have h247062 := lineWord 247062 247068 16 1 c (by decide) (by decide) pc247062
  exact (compose (compose h243222 (compose h243990 h244758)) (compose h245526 (compose h246294 h247062)))

private theorem repeat243222 : Fragment im 246335
    1212991 131072 (StateAt 243222 64) (StateAt 247071 0) :=
  loop 243222 247068 63 18950 2048 (by decide) 2081760
    body243222 (reads_at 247068 _ rfl) (reads_at 247069 _ rfl) (reads_at 247070 _ rfl) rfl

private theorem body247071 (c : Word) : Fragment im 6 6 0
    (At (addr 247071) c) (At (addr 247077) c) := by
  have h247071 := lineWord 247071 247077 6 0 c (by decide) (by decide) pc247071
  exact h247071

private theorem reset247077 : Fragment im 1 1 0 (StateAt 247077 0)
    (StateAt 247078 64) := by
  apply set_counter 247077 0 64 (.ADDI .x20 .x0 64) (reads_at 247077 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body247078 (c : Word) : Fragment im 4 4 0
    (At (addr 247078) c) (At (addr 247082) c) := by
  have h247078 := lineWord 247078 247082 4 0 c (by decide) (by decide) pc247078
  exact h247078

private theorem body247082 (c : Word) : Fragment im 1923 9475 1024
    (At (addr 247082) c) (At (addr 249005) c) := by
  have h247082 := lineWord 247082 247850 3777 408 c (by decide) (by decide) pc247082
  have h247850 := lineWord 247850 248618 3784 409 c (by decide) (by decide) pc247850
  have h248618 := lineWord 248618 249005 1914 207 c (by decide) (by decide) pc248618
  exact (compose h247082 (compose h247850 h248618))

private theorem repeat247082 : Fragment im 123263
    606591 65536 (StateAt 247082 64) (StateAt 249008 0) :=
  loop 247082 249005 63 9475 1024 (by decide) 2089452
    body247082 (reads_at 249005 _ rfl) (reads_at 249006 _ rfl) (reads_at 249007 _ rfl) rfl

private theorem body249008 (c : Word) : Fragment im 6 6 0
    (At (addr 249008) c) (At (addr 249014) c) := by
  have h249008 := lineWord 249008 249014 6 0 c (by decide) (by decide) pc249008
  exact h249008

private theorem reset249014 : Fragment im 1 1 0 (StateAt 249014 0)
    (StateAt 249015 32) := by
  apply set_counter 249014 0 32 (.ADDI .x20 .x0 32) (reads_at 249014 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body249015 (c : Word) : Fragment im 4 4 0
    (At (addr 249015) c) (At (addr 249019) c) := by
  have h249015 := lineWord 249015 249019 4 0 c (by decide) (by decide) pc249015
  exact h249015

private theorem body249019 (c : Word) : Fragment im 2051 10499 1152
    (At (addr 249019) c) (At (addr 251070) c) := by
  have h249019 := lineWord 249019 249787 3936 432 c (by decide) (by decide) pc249019
  have h249787 := lineWord 249787 250555 3936 432 c (by decide) (by decide) pc249787
  have h250555 := lineWord 250555 251070 2627 288 c (by decide) (by decide) pc250555
  exact (compose h249019 (compose h249787 h250555))

private theorem repeat249019 : Fragment im 65727
    336063 36864 (StateAt 249019 32) (StateAt 251073 0) :=
  loop 249019 251070 31 10499 1152 (by decide) 2088940
    body249019 (reads_at 251070 _ rfl) (reads_at 251071 _ rfl) (reads_at 251072 _ rfl) rfl

private theorem body251073 (c : Word) : Fragment im 6 6 0
    (At (addr 251073) c) (At (addr 251079) c) := by
  have h251073 := lineWord 251073 251079 6 0 c (by decide) (by decide) pc251073
  exact h251073

private theorem reset251079 : Fragment im 1 1 0 (StateAt 251079 0)
    (StateAt 251080 16) := by
  apply set_counter 251079 0 16 (.ADDI .x20 .x0 16) (reads_at 251079 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body251080 (c : Word) : Fragment im 4 4 0
    (At (addr 251080) c) (At (addr 251084) c) := by
  have h251080 := lineWord 251080 251084 4 0 c (by decide) (by decide) pc251080
  exact h251080

private theorem body251084 (c : Word) : Fragment im 2051 10499 1152
    (At (addr 251084) c) (At (addr 253135) c) := by
  have h251084 := lineWord 251084 251852 3936 432 c (by decide) (by decide) pc251084
  have h251852 := lineWord 251852 252620 3936 432 c (by decide) (by decide) pc251852
  have h252620 := lineWord 252620 253135 2627 288 c (by decide) (by decide) pc252620
  exact (compose h251084 (compose h251852 h252620))

private theorem repeat251084 : Fragment im 32863
    168031 18432 (StateAt 251084 16) (StateAt 253138 0) :=
  loop 251084 253135 15 10499 1152 (by decide) 2088940
    body251084 (reads_at 253135 _ rfl) (reads_at 253136 _ rfl) (reads_at 253137 _ rfl) rfl

private theorem body253138 (c : Word) : Fragment im 6 6 0
    (At (addr 253138) c) (At (addr 253144) c) := by
  have h253138 := lineWord 253138 253144 6 0 c (by decide) (by decide) pc253138
  exact h253138

private theorem reset253144 : Fragment im 1 1 0 (StateAt 253144 0)
    (StateAt 253145 8) := by
  apply set_counter 253144 0 8 (.ADDI .x20 .x0 8) (reads_at 253144 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body253145 (c : Word) : Fragment im 4 4 0
    (At (addr 253145) c) (At (addr 253149) c) := by
  have h253145 := lineWord 253145 253149 4 0 c (by decide) (by decide) pc253145
  exact h253145

private theorem body253149 (c : Word) : Fragment im 2051 10499 1152
    (At (addr 253149) c) (At (addr 255200) c) := by
  have h253149 := lineWord 253149 253917 3936 432 c (by decide) (by decide) pc253149
  have h253917 := lineWord 253917 254685 3936 432 c (by decide) (by decide) pc253917
  have h254685 := lineWord 254685 255200 2627 288 c (by decide) (by decide) pc254685
  exact (compose h253149 (compose h253917 h254685))

private theorem repeat253149 : Fragment im 16431
    84015 9216 (StateAt 253149 8) (StateAt 255203 0) :=
  loop 253149 255200 7 10499 1152 (by decide) 2088940
    body253149 (reads_at 255200 _ rfl) (reads_at 255201 _ rfl) (reads_at 255202 _ rfl) rfl

private theorem body255203 (c : Word) : Fragment im 6 6 0
    (At (addr 255203) c) (At (addr 255209) c) := by
  have h255203 := lineWord 255203 255209 6 0 c (by decide) (by decide) pc255203
  exact h255203

private theorem reset255209 : Fragment im 1 1 0 (StateAt 255209 0)
    (StateAt 255210 4) := by
  apply set_counter 255209 0 4 (.ADDI .x20 .x0 4) (reads_at 255209 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body255210 (c : Word) : Fragment im 4 4 0
    (At (addr 255210) c) (At (addr 255214) c) := by
  have h255210 := lineWord 255210 255214 4 0 c (by decide) (by decide) pc255210
  exact h255210

private theorem body255214 (c : Word) : Fragment im 1923 9475 1024
    (At (addr 255214) c) (At (addr 257137) c) := by
  have h255214 := lineWord 255214 255982 3777 408 c (by decide) (by decide) pc255214
  have h255982 := lineWord 255982 256750 3784 409 c (by decide) (by decide) pc255982
  have h256750 := lineWord 256750 257137 1914 207 c (by decide) (by decide) pc256750
  exact (compose h255214 (compose h255982 h256750))

private theorem repeat255214 : Fragment im 7703
    37911 4096 (StateAt 255214 4) (StateAt 257140 0) :=
  loop 255214 257137 3 9475 1024 (by decide) 2089452
    body255214 (reads_at 257137 _ rfl) (reads_at 257138 _ rfl) (reads_at 257139 _ rfl) rfl

private theorem body257140 (c : Word) : Fragment im 6 6 0
    (At (addr 257140) c) (At (addr 257146) c) := by
  have h257140 := lineWord 257140 257146 6 0 c (by decide) (by decide) pc257140
  exact h257140

private theorem reset257146 : Fragment im 1 1 0 (StateAt 257146 0)
    (StateAt 257147 2) := by
  apply set_counter 257146 0 2 (.ADDI .x20 .x0 2) (reads_at 257146 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body257147 (c : Word) : Fragment im 4 4 0
    (At (addr 257147) c) (At (addr 257151) c) := by
  have h257147 := lineWord 257147 257151 4 0 c (by decide) (by decide) pc257147
  exact h257147

private theorem body257151 (c : Word) : Fragment im 1923 9475 1024
    (At (addr 257151) c) (At (addr 259074) c) := by
  have h257151 := lineWord 257151 257919 3777 408 c (by decide) (by decide) pc257151
  have h257919 := lineWord 257919 258687 3784 409 c (by decide) (by decide) pc257919
  have h258687 := lineWord 258687 259074 1914 207 c (by decide) (by decide) pc258687
  exact (compose h257151 (compose h257919 h258687))

private theorem repeat257151 : Fragment im 3851
    18955 2048 (StateAt 257151 2) (StateAt 259077 0) :=
  loop 257151 259074 1 9475 1024 (by decide) 2089452
    body257151 (reads_at 259074 _ rfl) (reads_at 259075 _ rfl) (reads_at 259076 _ rfl) rfl

private theorem body259077 (c : Word) : Fragment im 6 6 0
    (At (addr 259077) c) (At (addr 259083) c) := by
  have h259077 := lineWord 259077 259083 6 0 c (by decide) (by decide) pc259077
  exact h259077

private theorem reset259083 : Fragment im 1 1 0 (StateAt 259083 0)
    (StateAt 259084 1) := by
  apply set_counter 259083 0 1 (.ADDI .x20 .x0 1) (reads_at 259083 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body259084 (c : Word) : Fragment im 650 1546 128
    (At (addr 259084) c) (At (addr 259734) c) := by
  have h259084 := lineWord 259084 259734 1546 128 c (by decide) (by decide) pc259084
  exact h259084

private theorem reset259734 : Fragment im 1 1 0 (StateAt 259734 1)
    (StateAt 259735 1) := by
  apply set_counter 259734 1 1 (.ADDI .x20 .x0 1) (reads_at 259734 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body259735 (c : Word) : Fragment im 264 712 64
    (At (addr 259735) c) (At (addr 259999) c) := by
  have h259735 := lineWord 259735 259999 712 64 c (by decide) (by decide) pc259735
  exact h259735

private theorem reset259999 : Fragment im 1 1 0 (StateAt 259999 1)
    (StateAt 260000 1) := by
  apply set_counter 259999 1 1 (.ADDI .x20 .x0 1) (reads_at 259999 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body260000 (c : Word) : Fragment im 136 360 32
    (At (addr 260000) c) (At (addr 260136) c) := by
  have h260000 := lineWord 260000 260136 360 32 c (by decide) (by decide) pc260000
  exact h260000

private theorem reset260136 : Fragment im 1 1 0 (StateAt 260136 1)
    (StateAt 260137 1) := by
  apply set_counter 260136 1 1 (.ADDI .x20 .x0 1) (reads_at 260136 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body260137 (c : Word) : Fragment im 72 184 16
    (At (addr 260137) c) (At (addr 260209) c) := by
  have h260137 := lineWord 260137 260209 184 16 c (by decide) (by decide) pc260137
  exact h260137

private theorem reset260209 : Fragment im 1 1 0 (StateAt 260209 1)
    (StateAt 260210 1) := by
  apply set_counter 260209 1 1 (.ADDI .x20 .x0 1) (reads_at 260209 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body260210 (c : Word) : Fragment im 40 96 8
    (At (addr 260210) c) (At (addr 260250) c) := by
  have h260210 := lineWord 260210 260250 96 8 c (by decide) (by decide) pc260210
  exact h260210

private theorem reset260250 : Fragment im 1 1 0 (StateAt 260250 1)
    (StateAt 260251 1) := by
  apply set_counter 260250 1 1 (.ADDI .x20 .x0 1) (reads_at 260250 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body260251 (c : Word) : Fragment im 24 52 4
    (At (addr 260251) c) (At (addr 260275) c) := by
  have h260251 := lineWord 260251 260275 52 4 c (by decide) (by decide) pc260251
  exact h260251

private theorem reset260275 : Fragment im 1 1 0 (StateAt 260275 1)
    (StateAt 260276 1) := by
  apply set_counter 260275 1 1 (.ADDI .x20 .x0 1) (reads_at 260275 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body260276 (c : Word) : Fragment im 16 30 2
    (At (addr 260276) c) (At (addr 260292) c) := by
  have h260276 := lineWord 260276 260292 30 2 c (by decide) (by decide) pc260276
  exact h260276

private theorem reset260292 : Fragment im 1 1 0 (StateAt 260292 1)
    (StateAt 260293 1) := by
  apply set_counter 260292 1 1 (.ADDI .x20 .x0 1) (reads_at 260292 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body260293 (c : Word) : Fragment im 15 22 1
    (At (addr 260293) c) (At (addr 260308) c) := by
  have h260293 := lineWord 260293 260308 22 1 c (by decide) (by decide) pc260293
  exact h260293

/-- Every supported execution from the public-call entry to the halt setup,
including executions stopped early by an invalid access. -/
theorem main_body : Fragment im 325062118 720420319 56030463
    (StateAt 8 0) (StateAt 260308 1) := by
  exact (compose (compose (compose (compose (compose (compose (body8 0) reset18) (compose repeat19 (compose (body53016 0) reset53024))) (compose (compose (body53025 1024) repeat53027) (compose (body102374 0) (compose reset102380 (body102381 512))))) (compose (compose (compose repeat102383 (body151730 0)) (compose reset151736 (compose (body151737 512) repeat151739))) (compose (compose (body176414 0) (compose reset176420 (body176421 512))) (compose repeat176423 (compose (body192858 0) reset192864))))) (compose (compose (compose (compose (body192865 256) repeat192868) (compose (body211351 0) (compose reset211357 (body211358 256)))) (compose (compose repeat211362 (body222653 0)) (compose reset222659 (compose (body222660 256) repeat222664)))) (compose (compose (compose (body229335 0) reset229341) (compose (body229342 128) (compose repeat229346 (body236017 0)))) (compose (compose reset236023 (compose (body236024 64) repeat236028)) (compose (body243211 0) (compose reset243217 (body243218 64))))))) (compose (compose (compose (compose (compose repeat243222 (body247071 0)) (compose reset247077 (compose (body247078 64) repeat247082))) (compose (compose (body249008 0) reset249014) (compose (body249015 32) (compose repeat249019 (body251073 0))))) (compose (compose (compose reset251079 (body251080 16)) (compose repeat251084 (compose (body253138 0) reset253144))) (compose (compose (body253145 8) (compose repeat253149 (body255203 0))) (compose reset255209 (compose (body255210 4) repeat255214))))) (compose (compose (compose (compose (body257140 0) reset257146) (compose (body257147 2) (compose repeat257151 (body259077 0)))) (compose (compose reset259083 (body259084 1)) (compose reset259734 (compose (body259735 1) reset259999)))) (compose (compose (compose (body260000 1) reset260136) (compose (body260137 1) (compose reset260209 (body260210 1)))) (compose (compose reset260250 (compose (body260251 1) reset260275)) (compose (body260276 1) (compose reset260292 (body260293 1))))))))

end CommitGolfCandidate.Reconstruction.CommitAssembly
