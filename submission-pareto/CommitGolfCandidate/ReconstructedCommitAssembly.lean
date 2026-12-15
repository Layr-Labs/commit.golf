import CommitGolfCandidate.ReconstructedCommitReceipts
import CommitGolfCandidate.ReconstructedCommitSchedule
import CommitGolfCandidate.ReconstructedCommitLeafReceipts

namespace CommitGolfCandidate.Reconstruction.CommitAssembly
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 CommitControl CommitBlocks
open CommitSetup CommitSchedule CommitReceipts CommitTrack CommitLeafReceipts
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
attribute [local irreducible] ArtifactEncoding.decode

-- The statement for each body is universal in the incoming loop counter.
private theorem body8 (c : Word) : Fragment im 5 5 0
    (At (addr 8) c) (At (addr 13) c) := by
  have h8 := lineWord 8 13 5 0 c (by decide) (by decide) pc8
  exact h8

private theorem stride13 : Fragment im 1 1 0 (StateAt 13 0) (fun s => At (addr 14) 0 s ∧ s.getReg .x14 = 4096#64) := by
  apply pure19 13 (.LUI .x14 1) (fun s h => h.1) (reads_at 13 _ rfl) _ rfl
  intro s hs
  exact ⟨rfl,⟨congrArg (·+4) hs.1,hs.2.1,hs.2.2⟩,rfl⟩

private theorem anchor14 : Fragment im 1 1 0 (fun s => At (addr 14) 0 s ∧ s.getReg .x14 = 4096#64) (At19 (addr 15) 0 150994944#64) := by
  apply pure19 14 (.LUI .x19 36864) (fun s h => h.1.1) (reads_at 14 _ rfl) _ rfl
  intro s hs
  exact ⟨rfl,⟨⟨congrArg (·+4) hs.1.1,hs.1.2.1,hs.1.2.2⟩,rfl,hs.2⟩⟩

private theorem anchor15 : Fragment im 1 1 0 (At19 (addr 15) 0 150994944#64) (At19 (addr 16) 0 150995161#64) := by
  apply pure19 15 (.ADDIW .x19 .x19 217) (fun s h => h.1.1) (reads_at 15 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,⟨⟨congrArg (·+4) hs.1.1,hs.1.2.1,hs.1.2.2⟩,?_,hs.2.2⟩⟩
  have h' : s.regs .x19 = 150994944#64 := hs.2.1
  simp [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h']
  try decide

private theorem anchor16 : Fragment im 1 1 0 (At19 (addr 16) 0 150995161#64) (At19 (addr 17) 0 4831845152#64) := by
  apply pure19 16 (.SLLI .x19 .x19 5) (fun s h => h.1.1) (reads_at 16 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,⟨⟨congrArg (·+4) hs.1.1,hs.1.2.1,hs.1.2.2⟩,?_,hs.2.2⟩⟩
  have h' : s.regs .x19 = 150995161#64 := hs.2.1
  simp [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h']
  try decide

private theorem pre17 : Fragment im 2 2 0 (At19 (addr 17) 0 4831845152#64) (At19 (addr 19) 0 4831845152#64) :=
  line19 17 19 2 0 0 4831845152#64 (by decide) (by decide) lr17

private theorem count19 : Fragment im 1 1 0 (At19 (addr 19) 0 4831845152#64) (At19 (addr 20) 536870912#64 4831845152#64) := by
  apply pure19 19 (.LUI .x20 131072) (fun s h => h.1.1) (reads_at 19 _ rfl) _ rfl
  intro s hs
  exact ⟨rfl,⟨⟨congrArg (·+4) hs.1.1,hs.1.2.1,rfl⟩,hs.2⟩⟩

private theorem count20 : Fragment im 1 1 0 (At19 (addr 20) 536870912#64 4831845152#64) (At19 (addr 21) 5368716064#64 4831845152#64) := by
  apply pure19 20 (.ADD .x20 .x20 .x19) (fun s h => h.1.1) (reads_at 20 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,⟨⟨congrArg (·+4) hs.1.1,hs.1.2.1,?_⟩,hs.2⟩⟩
  have h' : s.regs .x19 = 4831845152#64 := hs.2.1
  have h2 : s.regs .x20 = 536870912#64 := hs.1.2.2
  simp [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h', h2]
  try decide

private theorem leafBody (p : Word) : Fragment im 52959 112697 8534
    (At19 (addr 21) 5368716064#64 p) (At19 (addr 52980) 5368716064#64 (p + BitVec.ofNat 64 126976)) := by
  have h21 := line19 21 789 1636 124 5368716064#64 (p + BitVec.ofNat 64 0) (by decide) (by decide) lr21
  have h789 := line19 789 1557 1629 123 5368716064#64 (p + BitVec.ofNat 64 0) (by decide) (by decide) lr789
  have h1557 := line19 1557 1683 266 20 5368716064#64 (p + BitVec.ofNat 64 0) (by decide) (by decide) lr1557
  have h1683 := strideK 1683 0 5368716064#64 p (reads_at 1683 _ rfl)
  have h1684 := line19 1684 2452 1636 124 5368716064#64 (p + BitVec.ofNat 64 4096) (by decide) (by decide) lr1684
  have h2452 := line19 2452 3220 1629 123 5368716064#64 (p + BitVec.ofNat 64 4096) (by decide) (by decide) lr2452
  have h3220 := line19 3220 3338 258 20 5368716064#64 (p + BitVec.ofNat 64 4096) (by decide) (by decide) lr3220
  have h3338 := strideK 3338 4096 5368716064#64 p (reads_at 3338 _ rfl)
  have h3339 := line19 3339 4107 1636 124 5368716064#64 (p + BitVec.ofNat 64 8192) (by decide) (by decide) lr3339
  have h4107 := line19 4107 4875 1636 124 5368716064#64 (p + BitVec.ofNat 64 8192) (by decide) (by decide) lr4107
  have h4875 := line19 4875 5000 265 20 5368716064#64 (p + BitVec.ofNat 64 8192) (by decide) (by decide) lr4875
  have h5000 := strideK 5000 8192 5368716064#64 p (reads_at 5000 _ rfl)
  have h5001 := line19 5001 5769 1643 125 5368716064#64 (p + BitVec.ofNat 64 12288) (by decide) (by decide) lr5001
  have h5769 := line19 5769 6537 1629 123 5368716064#64 (p + BitVec.ofNat 64 12288) (by decide) (by decide) lr5769
  have h6537 := line19 6537 6648 230 17 5368716064#64 (p + BitVec.ofNat 64 12288) (by decide) (by decide) lr6537
  have h6648 := strideK 6648 12288 5368716064#64 p (reads_at 6648 _ rfl)
  have h6649 := line19 6649 7417 1636 124 5368716064#64 (p + BitVec.ofNat 64 16384) (by decide) (by decide) lr6649
  have h7417 := line19 7417 8185 1629 123 5368716064#64 (p + BitVec.ofNat 64 16384) (by decide) (by decide) lr7417
  have h8185 := line19 8185 8303 258 20 5368716064#64 (p + BitVec.ofNat 64 16384) (by decide) (by decide) lr8185
  have h8303 := strideK 8303 16384 5368716064#64 p (reads_at 8303 _ rfl)
  have h8304 := line19 8304 9072 1636 124 5368716064#64 (p + BitVec.ofNat 64 20480) (by decide) (by decide) lr8304
  have h9072 := line19 9072 9840 1636 124 5368716064#64 (p + BitVec.ofNat 64 20480) (by decide) (by decide) lr9072
  have h9840 := line19 9840 9965 265 20 5368716064#64 (p + BitVec.ofNat 64 20480) (by decide) (by decide) lr9840
  have h9965 := strideK 9965 20480 5368716064#64 p (reads_at 9965 _ rfl)
  have h9966 := line19 9966 10734 1643 125 5368716064#64 (p + BitVec.ofNat 64 24576) (by decide) (by decide) lr9966
  have h10734 := line19 10734 11502 1629 123 5368716064#64 (p + BitVec.ofNat 64 24576) (by decide) (by decide) lr10734
  have h11502 := line19 11502 11613 230 17 5368716064#64 (p + BitVec.ofNat 64 24576) (by decide) (by decide) lr11502
  have h11613 := strideK 11613 24576 5368716064#64 p (reads_at 11613 _ rfl)
  have h11614 := line19 11614 12382 1636 124 5368716064#64 (p + BitVec.ofNat 64 28672) (by decide) (by decide) lr11614
  have h12382 := line19 12382 13150 1629 123 5368716064#64 (p + BitVec.ofNat 64 28672) (by decide) (by decide) lr12382
  have h13150 := line19 13150 13268 258 20 5368716064#64 (p + BitVec.ofNat 64 28672) (by decide) (by decide) lr13150
  have h13268 := strideK 13268 28672 5368716064#64 p (reads_at 13268 _ rfl)
  have h13269 := line19 13269 14037 1636 124 5368716064#64 (p + BitVec.ofNat 64 32768) (by decide) (by decide) lr13269
  have h14037 := line19 14037 14805 1636 124 5368716064#64 (p + BitVec.ofNat 64 32768) (by decide) (by decide) lr14037
  have h14805 := line19 14805 14930 265 20 5368716064#64 (p + BitVec.ofNat 64 32768) (by decide) (by decide) lr14805
  have h14930 := strideK 14930 32768 5368716064#64 p (reads_at 14930 _ rfl)
  have h14931 := line19 14931 15699 1643 125 5368716064#64 (p + BitVec.ofNat 64 36864) (by decide) (by decide) lr14931
  have h15699 := line19 15699 16467 1629 123 5368716064#64 (p + BitVec.ofNat 64 36864) (by decide) (by decide) lr15699
  have h16467 := line19 16467 16578 230 17 5368716064#64 (p + BitVec.ofNat 64 36864) (by decide) (by decide) lr16467
  have h16578 := strideK 16578 36864 5368716064#64 p (reads_at 16578 _ rfl)
  have h16579 := line19 16579 17347 1636 124 5368716064#64 (p + BitVec.ofNat 64 40960) (by decide) (by decide) lr16579
  have h17347 := line19 17347 18115 1629 123 5368716064#64 (p + BitVec.ofNat 64 40960) (by decide) (by decide) lr17347
  have h18115 := line19 18115 18233 258 20 5368716064#64 (p + BitVec.ofNat 64 40960) (by decide) (by decide) lr18115
  have h18233 := strideK 18233 40960 5368716064#64 p (reads_at 18233 _ rfl)
  have h18234 := line19 18234 19002 1636 124 5368716064#64 (p + BitVec.ofNat 64 45056) (by decide) (by decide) lr18234
  have h19002 := line19 19002 19770 1636 124 5368716064#64 (p + BitVec.ofNat 64 45056) (by decide) (by decide) lr19002
  have h19770 := line19 19770 19895 265 20 5368716064#64 (p + BitVec.ofNat 64 45056) (by decide) (by decide) lr19770
  have h19895 := strideK 19895 45056 5368716064#64 p (reads_at 19895 _ rfl)
  have h19896 := line19 19896 20664 1643 125 5368716064#64 (p + BitVec.ofNat 64 49152) (by decide) (by decide) lr19896
  have h20664 := line19 20664 21432 1629 123 5368716064#64 (p + BitVec.ofNat 64 49152) (by decide) (by decide) lr20664
  have h21432 := line19 21432 21543 230 17 5368716064#64 (p + BitVec.ofNat 64 49152) (by decide) (by decide) lr21432
  have h21543 := strideK 21543 49152 5368716064#64 p (reads_at 21543 _ rfl)
  have h21544 := line19 21544 22312 1636 124 5368716064#64 (p + BitVec.ofNat 64 53248) (by decide) (by decide) lr21544
  have h22312 := line19 22312 23080 1629 123 5368716064#64 (p + BitVec.ofNat 64 53248) (by decide) (by decide) lr22312
  have h23080 := line19 23080 23198 258 20 5368716064#64 (p + BitVec.ofNat 64 53248) (by decide) (by decide) lr23080
  have h23198 := strideK 23198 53248 5368716064#64 p (reads_at 23198 _ rfl)
  have h23199 := line19 23199 23967 1636 124 5368716064#64 (p + BitVec.ofNat 64 57344) (by decide) (by decide) lr23199
  have h23967 := line19 23967 24735 1636 124 5368716064#64 (p + BitVec.ofNat 64 57344) (by decide) (by decide) lr23967
  have h24735 := line19 24735 24860 265 20 5368716064#64 (p + BitVec.ofNat 64 57344) (by decide) (by decide) lr24735
  have h24860 := strideK 24860 57344 5368716064#64 p (reads_at 24860 _ rfl)
  have h24861 := line19 24861 25629 1643 125 5368716064#64 (p + BitVec.ofNat 64 61440) (by decide) (by decide) lr24861
  have h25629 := line19 25629 26397 1629 123 5368716064#64 (p + BitVec.ofNat 64 61440) (by decide) (by decide) lr25629
  have h26397 := line19 26397 26508 230 17 5368716064#64 (p + BitVec.ofNat 64 61440) (by decide) (by decide) lr26397
  have h26508 := strideK 26508 61440 5368716064#64 p (reads_at 26508 _ rfl)
  have h26509 := line19 26509 27277 1636 124 5368716064#64 (p + BitVec.ofNat 64 65536) (by decide) (by decide) lr26509
  have h27277 := line19 27277 28045 1629 123 5368716064#64 (p + BitVec.ofNat 64 65536) (by decide) (by decide) lr27277
  have h28045 := line19 28045 28163 258 20 5368716064#64 (p + BitVec.ofNat 64 65536) (by decide) (by decide) lr28045
  have h28163 := strideK 28163 65536 5368716064#64 p (reads_at 28163 _ rfl)
  have h28164 := line19 28164 28932 1636 124 5368716064#64 (p + BitVec.ofNat 64 69632) (by decide) (by decide) lr28164
  have h28932 := line19 28932 29700 1636 124 5368716064#64 (p + BitVec.ofNat 64 69632) (by decide) (by decide) lr28932
  have h29700 := line19 29700 29825 265 20 5368716064#64 (p + BitVec.ofNat 64 69632) (by decide) (by decide) lr29700
  have h29825 := strideK 29825 69632 5368716064#64 p (reads_at 29825 _ rfl)
  have h29826 := line19 29826 30594 1643 125 5368716064#64 (p + BitVec.ofNat 64 73728) (by decide) (by decide) lr29826
  have h30594 := line19 30594 31362 1629 123 5368716064#64 (p + BitVec.ofNat 64 73728) (by decide) (by decide) lr30594
  have h31362 := line19 31362 31473 230 17 5368716064#64 (p + BitVec.ofNat 64 73728) (by decide) (by decide) lr31362
  have h31473 := strideK 31473 73728 5368716064#64 p (reads_at 31473 _ rfl)
  have h31474 := line19 31474 32242 1636 124 5368716064#64 (p + BitVec.ofNat 64 77824) (by decide) (by decide) lr31474
  have h32242 := line19 32242 33010 1629 123 5368716064#64 (p + BitVec.ofNat 64 77824) (by decide) (by decide) lr32242
  have h33010 := line19 33010 33128 258 20 5368716064#64 (p + BitVec.ofNat 64 77824) (by decide) (by decide) lr33010
  have h33128 := strideK 33128 77824 5368716064#64 p (reads_at 33128 _ rfl)
  have h33129 := line19 33129 33897 1636 124 5368716064#64 (p + BitVec.ofNat 64 81920) (by decide) (by decide) lr33129
  have h33897 := line19 33897 34665 1636 124 5368716064#64 (p + BitVec.ofNat 64 81920) (by decide) (by decide) lr33897
  have h34665 := line19 34665 34790 265 20 5368716064#64 (p + BitVec.ofNat 64 81920) (by decide) (by decide) lr34665
  have h34790 := strideK 34790 81920 5368716064#64 p (reads_at 34790 _ rfl)
  have h34791 := line19 34791 35559 1643 125 5368716064#64 (p + BitVec.ofNat 64 86016) (by decide) (by decide) lr34791
  have h35559 := line19 35559 36327 1629 123 5368716064#64 (p + BitVec.ofNat 64 86016) (by decide) (by decide) lr35559
  have h36327 := line19 36327 36438 230 17 5368716064#64 (p + BitVec.ofNat 64 86016) (by decide) (by decide) lr36327
  have h36438 := strideK 36438 86016 5368716064#64 p (reads_at 36438 _ rfl)
  have h36439 := line19 36439 37207 1636 124 5368716064#64 (p + BitVec.ofNat 64 90112) (by decide) (by decide) lr36439
  have h37207 := line19 37207 37975 1629 123 5368716064#64 (p + BitVec.ofNat 64 90112) (by decide) (by decide) lr37207
  have h37975 := line19 37975 38093 258 20 5368716064#64 (p + BitVec.ofNat 64 90112) (by decide) (by decide) lr37975
  have h38093 := strideK 38093 90112 5368716064#64 p (reads_at 38093 _ rfl)
  have h38094 := line19 38094 38862 1636 124 5368716064#64 (p + BitVec.ofNat 64 94208) (by decide) (by decide) lr38094
  have h38862 := line19 38862 39630 1636 124 5368716064#64 (p + BitVec.ofNat 64 94208) (by decide) (by decide) lr38862
  have h39630 := line19 39630 39755 265 20 5368716064#64 (p + BitVec.ofNat 64 94208) (by decide) (by decide) lr39630
  have h39755 := strideK 39755 94208 5368716064#64 p (reads_at 39755 _ rfl)
  have h39756 := line19 39756 40524 1643 125 5368716064#64 (p + BitVec.ofNat 64 98304) (by decide) (by decide) lr39756
  have h40524 := line19 40524 41292 1629 123 5368716064#64 (p + BitVec.ofNat 64 98304) (by decide) (by decide) lr40524
  have h41292 := line19 41292 41403 230 17 5368716064#64 (p + BitVec.ofNat 64 98304) (by decide) (by decide) lr41292
  have h41403 := strideK 41403 98304 5368716064#64 p (reads_at 41403 _ rfl)
  have h41404 := line19 41404 42172 1636 124 5368716064#64 (p + BitVec.ofNat 64 102400) (by decide) (by decide) lr41404
  have h42172 := line19 42172 42940 1629 123 5368716064#64 (p + BitVec.ofNat 64 102400) (by decide) (by decide) lr42172
  have h42940 := line19 42940 43058 258 20 5368716064#64 (p + BitVec.ofNat 64 102400) (by decide) (by decide) lr42940
  have h43058 := strideK 43058 102400 5368716064#64 p (reads_at 43058 _ rfl)
  have h43059 := line19 43059 43827 1636 124 5368716064#64 (p + BitVec.ofNat 64 106496) (by decide) (by decide) lr43059
  have h43827 := line19 43827 44595 1636 124 5368716064#64 (p + BitVec.ofNat 64 106496) (by decide) (by decide) lr43827
  have h44595 := line19 44595 44720 265 20 5368716064#64 (p + BitVec.ofNat 64 106496) (by decide) (by decide) lr44595
  have h44720 := strideK 44720 106496 5368716064#64 p (reads_at 44720 _ rfl)
  have h44721 := line19 44721 45489 1643 125 5368716064#64 (p + BitVec.ofNat 64 110592) (by decide) (by decide) lr44721
  have h45489 := line19 45489 46257 1629 123 5368716064#64 (p + BitVec.ofNat 64 110592) (by decide) (by decide) lr45489
  have h46257 := line19 46257 46368 230 17 5368716064#64 (p + BitVec.ofNat 64 110592) (by decide) (by decide) lr46257
  have h46368 := strideK 46368 110592 5368716064#64 p (reads_at 46368 _ rfl)
  have h46369 := line19 46369 47137 1636 124 5368716064#64 (p + BitVec.ofNat 64 114688) (by decide) (by decide) lr46369
  have h47137 := line19 47137 47905 1629 123 5368716064#64 (p + BitVec.ofNat 64 114688) (by decide) (by decide) lr47137
  have h47905 := line19 47905 48023 258 20 5368716064#64 (p + BitVec.ofNat 64 114688) (by decide) (by decide) lr47905
  have h48023 := strideK 48023 114688 5368716064#64 p (reads_at 48023 _ rfl)
  have h48024 := line19 48024 48792 1636 124 5368716064#64 (p + BitVec.ofNat 64 118784) (by decide) (by decide) lr48024
  have h48792 := line19 48792 49560 1636 124 5368716064#64 (p + BitVec.ofNat 64 118784) (by decide) (by decide) lr48792
  have h49560 := line19 49560 49685 265 20 5368716064#64 (p + BitVec.ofNat 64 118784) (by decide) (by decide) lr49560
  have h49685 := strideK 49685 118784 5368716064#64 p (reads_at 49685 _ rfl)
  have h49686 := line19 49686 50454 1643 125 5368716064#64 (p + BitVec.ofNat 64 122880) (by decide) (by decide) lr49686
  have h50454 := line19 50454 51222 1629 123 5368716064#64 (p + BitVec.ofNat 64 122880) (by decide) (by decide) lr50454
  have h51222 := line19 51222 51333 230 17 5368716064#64 (p + BitVec.ofNat 64 122880) (by decide) (by decide) lr51222
  have h51333 := strideK 51333 122880 5368716064#64 p (reads_at 51333 _ rfl)
  have h51334 := line19 51334 52102 1636 124 5368716064#64 (p + BitVec.ofNat 64 126976) (by decide) (by decide) lr51334
  have h52102 := line19 52102 52870 1629 123 5368716064#64 (p + BitVec.ofNat 64 126976) (by decide) (by decide) lr52102
  have h52870 := line19 52870 52980 250 20 5368716064#64 (p + BitVec.ofNat 64 126976) (by decide) (by decide) lr52870
  have h := (compose (compose (compose (compose (compose (compose h21 (compose h789 h1557)) (compose (compose h1683 h1684) (compose h2452 h3220))) (compose (compose (compose h3338 h3339) (compose h4107 h4875)) (compose (compose h5000 h5001) (compose h5769 h6537)))) (compose (compose (compose (compose h6648 h6649) (compose h7417 h8185)) (compose (compose h8303 h8304) (compose h9072 h9840))) (compose (compose (compose h9965 h9966) (compose h10734 h11502)) (compose (compose h11613 h11614) (compose h12382 h13150))))) (compose (compose (compose (compose (compose h13268 h13269) (compose h14037 h14805)) (compose (compose h14930 h14931) (compose h15699 h16467))) (compose (compose (compose h16578 h16579) (compose h17347 h18115)) (compose (compose h18233 h18234) (compose h19002 h19770)))) (compose (compose (compose (compose h19895 h19896) (compose h20664 h21432)) (compose (compose h21543 h21544) (compose h22312 h23080))) (compose (compose (compose h23198 h23199) (compose h23967 h24735)) (compose (compose h24860 h24861) (compose h25629 h26397)))))) (compose (compose (compose (compose (compose (compose h26508 h26509) (compose h27277 h28045)) (compose (compose h28163 h28164) (compose h28932 h29700))) (compose (compose (compose h29825 h29826) (compose h30594 h31362)) (compose (compose h31473 h31474) (compose h32242 h33010)))) (compose (compose (compose (compose h33128 h33129) (compose h33897 h34665)) (compose (compose h34790 h34791) (compose h35559 h36327))) (compose (compose (compose h36438 h36439) (compose h37207 h37975)) (compose (compose h38093 h38094) (compose h38862 h39630))))) (compose (compose (compose (compose (compose h39755 h39756) (compose h40524 h41292)) (compose (compose h41403 h41404) (compose h42172 h42940))) (compose (compose (compose h43058 h43059) (compose h43827 h44595)) (compose (compose h44720 h44721) (compose h45489 h46257)))) (compose (compose (compose (compose h46368 h46369) (compose h47137 h47905)) (compose (compose h48023 h48024) (compose h48792 h49560))) (compose (compose (compose h49685 h49686) (compose h50454 h51222)) (compose (compose h51333 h51334) (compose h52102 h52870)))))))
  rw [BitVec.add_zero] at h
  exact h

private theorem leafLoop : Fragment im 216932351 461619199 34955264
    (At19 (addr 21) 5368716064#64 4831845152#64) (StateAt 53016 5368716064) := by
  have h := loop19 21 52980 112697 8534 126976 53016 1885308 140 5368716064#64 leafBody
    (reads_at 52980 _ rfl) (reads_at 52981 _ rfl) (by decide) (reads_at 52982 _ rfl) (by decide) 4095 4831845152 (by norm_num) (by decide)
  exact compose h (forget19 _ _ _)

private theorem body53016 (c : Word) : Fragment im 8 8 0
    (At (addr 53016) c) (At (addr 53024) c) := by
  have h53016 := lineWord 53016 53024 8 0 c (by decide) (by decide) pc53016
  exact h53016

private theorem reset53024 : Fragment im 1 1 0 (StateAt 53024 5368716064)
    (StateAt 53025 2044) := by
  apply set_counter 53024 5368716064 2044 (.ADDI .x20 .x0 2044) (reads_at 53024 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body53025 (c : Word) : Fragment im 2 2 0
    (At (addr 53025) c) (At (addr 53027) c) := by
  have h53025 := lineWord 53025 53027 2 0 c (by decide) (by decide) pc53025
  exact h53025

private theorem body53027 (c : Word) : Fragment im 98688 213376 16384
    (At (addr 53027) c) (At (addr 151715) c) := by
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
  have h102179 := lineWord 102179 102947 1664 128 c (by decide) (by decide) pc102179
  have h102947 := lineWord 102947 103715 1657 127 c (by decide) (by decide) pc102947
  have h103715 := lineWord 103715 104483 1664 128 c (by decide) (by decide) pc103715
  have h104483 := lineWord 104483 105251 1657 127 c (by decide) (by decide) pc104483
  have h105251 := lineWord 105251 106019 1664 128 c (by decide) (by decide) pc105251
  have h106019 := lineWord 106019 106787 1657 127 c (by decide) (by decide) pc106019
  have h106787 := lineWord 106787 107555 1664 128 c (by decide) (by decide) pc106787
  have h107555 := lineWord 107555 108323 1657 127 c (by decide) (by decide) pc107555
  have h108323 := lineWord 108323 109091 1664 128 c (by decide) (by decide) pc108323
  have h109091 := lineWord 109091 109859 1657 127 c (by decide) (by decide) pc109091
  have h109859 := lineWord 109859 110627 1664 128 c (by decide) (by decide) pc109859
  have h110627 := lineWord 110627 111395 1657 127 c (by decide) (by decide) pc110627
  have h111395 := lineWord 111395 112163 1664 128 c (by decide) (by decide) pc111395
  have h112163 := lineWord 112163 112931 1657 127 c (by decide) (by decide) pc112163
  have h112931 := lineWord 112931 113699 1664 128 c (by decide) (by decide) pc112931
  have h113699 := lineWord 113699 114467 1657 127 c (by decide) (by decide) pc113699
  have h114467 := lineWord 114467 115235 1664 128 c (by decide) (by decide) pc114467
  have h115235 := lineWord 115235 116003 1657 127 c (by decide) (by decide) pc115235
  have h116003 := lineWord 116003 116771 1664 128 c (by decide) (by decide) pc116003
  have h116771 := lineWord 116771 117539 1657 127 c (by decide) (by decide) pc116771
  have h117539 := lineWord 117539 118307 1664 128 c (by decide) (by decide) pc117539
  have h118307 := lineWord 118307 119075 1657 127 c (by decide) (by decide) pc118307
  have h119075 := lineWord 119075 119843 1664 128 c (by decide) (by decide) pc119075
  have h119843 := lineWord 119843 120611 1657 127 c (by decide) (by decide) pc119843
  have h120611 := lineWord 120611 121379 1664 128 c (by decide) (by decide) pc120611
  have h121379 := lineWord 121379 122147 1657 127 c (by decide) (by decide) pc121379
  have h122147 := lineWord 122147 122915 1664 128 c (by decide) (by decide) pc122147
  have h122915 := lineWord 122915 123683 1657 127 c (by decide) (by decide) pc122915
  have h123683 := lineWord 123683 124451 1664 128 c (by decide) (by decide) pc123683
  have h124451 := lineWord 124451 125219 1657 127 c (by decide) (by decide) pc124451
  have h125219 := lineWord 125219 125987 1664 128 c (by decide) (by decide) pc125219
  have h125987 := lineWord 125987 126755 1657 127 c (by decide) (by decide) pc125987
  have h126755 := lineWord 126755 127523 1664 128 c (by decide) (by decide) pc126755
  have h127523 := lineWord 127523 128291 1657 127 c (by decide) (by decide) pc127523
  have h128291 := lineWord 128291 129059 1664 128 c (by decide) (by decide) pc128291
  have h129059 := lineWord 129059 129827 1657 127 c (by decide) (by decide) pc129059
  have h129827 := lineWord 129827 130595 1664 128 c (by decide) (by decide) pc129827
  have h130595 := lineWord 130595 131363 1657 127 c (by decide) (by decide) pc130595
  have h131363 := lineWord 131363 132131 1664 128 c (by decide) (by decide) pc131363
  have h132131 := lineWord 132131 132899 1657 127 c (by decide) (by decide) pc132131
  have h132899 := lineWord 132899 133667 1664 128 c (by decide) (by decide) pc132899
  have h133667 := lineWord 133667 134435 1657 127 c (by decide) (by decide) pc133667
  have h134435 := lineWord 134435 135203 1664 128 c (by decide) (by decide) pc134435
  have h135203 := lineWord 135203 135971 1657 127 c (by decide) (by decide) pc135203
  have h135971 := lineWord 135971 136739 1664 128 c (by decide) (by decide) pc135971
  have h136739 := lineWord 136739 137507 1657 127 c (by decide) (by decide) pc136739
  have h137507 := lineWord 137507 138275 1664 128 c (by decide) (by decide) pc137507
  have h138275 := lineWord 138275 139043 1657 127 c (by decide) (by decide) pc138275
  have h139043 := lineWord 139043 139811 1664 128 c (by decide) (by decide) pc139043
  have h139811 := lineWord 139811 140579 1657 127 c (by decide) (by decide) pc139811
  have h140579 := lineWord 140579 141347 1664 128 c (by decide) (by decide) pc140579
  have h141347 := lineWord 141347 142115 1657 127 c (by decide) (by decide) pc141347
  have h142115 := lineWord 142115 142883 1664 128 c (by decide) (by decide) pc142115
  have h142883 := lineWord 142883 143651 1657 127 c (by decide) (by decide) pc142883
  have h143651 := lineWord 143651 144419 1664 128 c (by decide) (by decide) pc143651
  have h144419 := lineWord 144419 145187 1657 127 c (by decide) (by decide) pc144419
  have h145187 := lineWord 145187 145955 1664 128 c (by decide) (by decide) pc145187
  have h145955 := lineWord 145955 146723 1657 127 c (by decide) (by decide) pc145955
  have h146723 := lineWord 146723 147491 1664 128 c (by decide) (by decide) pc146723
  have h147491 := lineWord 147491 148259 1657 127 c (by decide) (by decide) pc147491
  have h148259 := lineWord 148259 149027 1664 128 c (by decide) (by decide) pc148259
  have h149027 := lineWord 149027 149795 1657 127 c (by decide) (by decide) pc149027
  have h149795 := lineWord 149795 150563 1664 128 c (by decide) (by decide) pc149795
  have h150563 := lineWord 150563 151331 1657 127 c (by decide) (by decide) pc150563
  have h151331 := lineWord 151331 151715 832 64 c (by decide) (by decide) pc151331
  exact (compose (compose (compose (compose (compose (compose (compose h53027 h53795) (compose h54563 h55331)) (compose (compose h56099 h56867) (compose h57635 h58403))) (compose (compose (compose h59171 h59939) (compose h60707 h61475)) (compose (compose h62243 h63011) (compose h63779 h64547)))) (compose (compose (compose (compose h65315 h66083) (compose h66851 h67619)) (compose (compose h68387 h69155) (compose h69923 h70691))) (compose (compose (compose h71459 h72227) (compose h72995 h73763)) (compose (compose h74531 h75299) (compose h76067 h76835))))) (compose (compose (compose (compose (compose h77603 h78371) (compose h79139 h79907)) (compose (compose h80675 h81443) (compose h82211 h82979))) (compose (compose (compose h83747 h84515) (compose h85283 h86051)) (compose (compose h86819 h87587) (compose h88355 h89123)))) (compose (compose (compose (compose h89891 h90659) (compose h91427 h92195)) (compose (compose h92963 h93731) (compose h94499 h95267))) (compose (compose (compose h96035 h96803) (compose h97571 h98339)) (compose (compose h99107 h99875) (compose h100643 h101411)))))) (compose (compose (compose (compose (compose (compose h102179 h102947) (compose h103715 h104483)) (compose (compose h105251 h106019) (compose h106787 h107555))) (compose (compose (compose h108323 h109091) (compose h109859 h110627)) (compose (compose h111395 h112163) (compose h112931 h113699)))) (compose (compose (compose (compose h114467 h115235) (compose h116003 h116771)) (compose (compose h117539 h118307) (compose h119075 h119843))) (compose (compose (compose h120611 h121379) (compose h122147 h122915)) (compose (compose h123683 h124451) (compose h125219 h125987))))) (compose (compose (compose (compose (compose h126755 h127523) (compose h128291 h129059)) (compose (compose h129827 h130595) (compose h131363 h132131))) (compose (compose (compose h132899 h133667) (compose h134435 h135203)) (compose (compose h135971 h136739) (compose h137507 h138275)))) (compose (compose (compose (compose h139043 h139811) (compose h140579 h141347)) (compose (compose h142115 h142883) (compose h143651 h144419))) (compose (compose (compose h145187 h145955) (compose h146723 h147491)) (compose (compose h148259 h149027) (compose h149795 (compose h150563 h151331))))))))

private theorem repeat53027_23 : Fragment im 50529791
    109250047 8388608 (StateAt 53027 2044) (StateAt 151718 18446744073709551612) :=
  loop4 53027 151715 511 0 213376 16384 (by decide) (by decide) 1702392
    body53027 (reads_at 151715 _ rfl) (reads_at 151716 _ rfl) (reads_at 151717 _ rfl) rfl

private theorem add151718_L23 : Fragment im 1 1 0 (StateAt 151718 18446744073709551612) (StateAt 151719 0) :=
  add_counter 151718 18446744073709551612 0 (reads_at 151718 _ rfl) (by decide)

private theorem beq151719_L23 : Fragment im 1 1 0 (StateAt 151719 0) (StateAt 151721 0) :=
  beq_taken 151719 (reads_at 151719 _ rfl)

private theorem body151721 (c : Word) : Fragment im 6 6 0
    (At (addr 151721) c) (At (addr 151727) c) := by
  have h151721 := lineWord 151721 151727 6 0 c (by decide) (by decide) pc151721
  exact h151721

private theorem reset151727 : Fragment im 1 1 0 (StateAt 151727 0)
    (StateAt 151728 1021) := by
  apply set_counter 151727 0 1021 (.ADDI .x20 .x0 1021) (reads_at 151727 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body151728 (c : Word) : Fragment im 2 2 0
    (At (addr 151728) c) (At (addr 151730) c) := by
  have h151728 := lineWord 151728 151730 2 0 c (by decide) (by decide) pc151728
  exact h151728

private theorem jump151730_L22 : Fragment im 1 1 0 (StateAt 151730 1021) (StateAt 53027 1021) :=
  jump_to 151730 53027 _ 1702340#21 (reads_at 151730 _ rfl) (by decide)

private theorem repeat53027_22 : Fragment im 25264895
    54625023 4194304 (StateAt 53027 1021) (StateAt 151718 18446744073709551613) :=
  loop4 53027 151715 255 1 213376 16384 (by decide) (by decide) 1702392
    body53027 (reads_at 151715 _ rfl) (reads_at 151716 _ rfl) (reads_at 151717 _ rfl) rfl

private theorem add151718_L22 : Fragment im 1 1 0 (StateAt 151718 18446744073709551613) (StateAt 151719 1) :=
  add_counter 151718 18446744073709551613 1 (reads_at 151718 _ rfl) (by decide)

private theorem beq151719_L22 : Fragment im 1 1 0 (StateAt 151719 1) (StateAt 151720 1) :=
  beq_fall 151719 1 (by decide) (reads_at 151719 _ rfl)

private theorem jump151720_L22 : Fragment im 1 1 0 (StateAt 151720 1) (StateAt 151731 1) :=
  jump_to 151720 151731 _ 44#21 (reads_at 151720 _ rfl) (by decide)

private theorem sub151731_L22 : Fragment im 1 1 0 (StateAt 151731 1) (StateAt 151732 0) :=
  sub_counter 151731 1 0 (reads_at 151731 _ rfl) (by decide)

private theorem beq151732_L22 : Fragment im 1 1 0 (StateAt 151732 0) (StateAt 151734 0) :=
  beq_taken 151732 (reads_at 151732 _ rfl)

private theorem body151734 (c : Word) : Fragment im 6 6 0
    (At (addr 151734) c) (At (addr 151740) c) := by
  have h151734 := lineWord 151734 151740 6 0 c (by decide) (by decide) pc151734
  exact h151734

private theorem reset151740 : Fragment im 1 1 0 (StateAt 151740 0)
    (StateAt 151741 510) := by
  apply set_counter 151740 0 510 (.ADDI .x20 .x0 510) (reads_at 151740 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body151741 (c : Word) : Fragment im 2 2 0
    (At (addr 151741) c) (At (addr 151743) c) := by
  have h151741 := lineWord 151741 151743 2 0 c (by decide) (by decide) pc151741
  exact h151741

private theorem jump151743_L21 : Fragment im 1 1 0 (StateAt 151743 510) (StateAt 53027 510) :=
  jump_to 151743 53027 _ 1702288#21 (reads_at 151743 _ rfl) (by decide)

private theorem repeat53027_21 : Fragment im 12632447
    27312511 2097152 (StateAt 53027 510) (StateAt 151718 18446744073709551614) :=
  loop4 53027 151715 127 2 213376 16384 (by decide) (by decide) 1702392
    body53027 (reads_at 151715 _ rfl) (reads_at 151716 _ rfl) (reads_at 151717 _ rfl) rfl

private theorem add151718_L21 : Fragment im 1 1 0 (StateAt 151718 18446744073709551614) (StateAt 151719 2) :=
  add_counter 151718 18446744073709551614 2 (reads_at 151718 _ rfl) (by decide)

private theorem beq151719_L21 : Fragment im 1 1 0 (StateAt 151719 2) (StateAt 151720 2) :=
  beq_fall 151719 2 (by decide) (reads_at 151719 _ rfl)

private theorem jump151720_L21 : Fragment im 1 1 0 (StateAt 151720 2) (StateAt 151731 2) :=
  jump_to 151720 151731 _ 44#21 (reads_at 151720 _ rfl) (by decide)

private theorem sub151731_L21 : Fragment im 1 1 0 (StateAt 151731 2) (StateAt 151732 1) :=
  sub_counter 151731 2 1 (reads_at 151731 _ rfl) (by decide)

private theorem beq151732_L21 : Fragment im 1 1 0 (StateAt 151732 1) (StateAt 151733 1) :=
  beq_fall 151732 1 (by decide) (reads_at 151732 _ rfl)

private theorem jump151733_L21 : Fragment im 1 1 0 (StateAt 151733 1) (StateAt 151744 1) :=
  jump_to 151733 151744 _ 44#21 (reads_at 151733 _ rfl) (by decide)

private theorem body151744 (c : Word) : Fragment im 6 6 0
    (At (addr 151744) c) (At (addr 151750) c) := by
  have h151744 := lineWord 151744 151750 6 0 c (by decide) (by decide) pc151744
  exact h151744

private theorem reset151750 : Fragment im 1 1 0 (StateAt 151750 1)
    (StateAt 151751 1020) := by
  apply set_counter 151750 1 1020 (.ADDI .x20 .x0 1020) (reads_at 151750 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body151751 (c : Word) : Fragment im 2 2 0
    (At (addr 151751) c) (At (addr 151753) c) := by
  have h151751 := lineWord 151751 151753 2 0 c (by decide) (by decide) pc151751
  exact h151751

private theorem body151753 (c : Word) : Fragment im 32864 90208 8192
    (At (addr 151753) c) (At (addr 184617) c) := by
  have h151753 := lineWord 151753 152521 2112 192 c (by decide) (by decide) pc151753
  have h152521 := lineWord 152521 153289 2112 192 c (by decide) (by decide) pc152521
  have h153289 := lineWord 153289 154057 2098 190 c (by decide) (by decide) pc153289
  have h154057 := lineWord 154057 154825 2112 192 c (by decide) (by decide) pc154057
  have h154825 := lineWord 154825 155593 2112 192 c (by decide) (by decide) pc154825
  have h155593 := lineWord 155593 156361 2105 191 c (by decide) (by decide) pc155593
  have h156361 := lineWord 156361 157129 2105 191 c (by decide) (by decide) pc156361
  have h157129 := lineWord 157129 157897 2112 192 c (by decide) (by decide) pc157129
  have h157897 := lineWord 157897 158665 2112 192 c (by decide) (by decide) pc157897
  have h158665 := lineWord 158665 159433 2105 191 c (by decide) (by decide) pc158665
  have h159433 := lineWord 159433 160201 2105 191 c (by decide) (by decide) pc159433
  have h160201 := lineWord 160201 160969 2112 192 c (by decide) (by decide) pc160201
  have h160969 := lineWord 160969 161737 2105 191 c (by decide) (by decide) pc160969
  have h161737 := lineWord 161737 162505 2105 191 c (by decide) (by decide) pc161737
  have h162505 := lineWord 162505 163273 2112 192 c (by decide) (by decide) pc162505
  have h163273 := lineWord 163273 164041 2112 192 c (by decide) (by decide) pc163273
  have h164041 := lineWord 164041 164809 2105 191 c (by decide) (by decide) pc164041
  have h164809 := lineWord 164809 165577 2105 191 c (by decide) (by decide) pc164809
  have h165577 := lineWord 165577 166345 2112 192 c (by decide) (by decide) pc165577
  have h166345 := lineWord 166345 167113 2112 192 c (by decide) (by decide) pc166345
  have h167113 := lineWord 167113 167881 2098 190 c (by decide) (by decide) pc167113
  have h167881 := lineWord 167881 168649 2112 192 c (by decide) (by decide) pc167881
  have h168649 := lineWord 168649 169417 2112 192 c (by decide) (by decide) pc168649
  have h169417 := lineWord 169417 170185 2105 191 c (by decide) (by decide) pc169417
  have h170185 := lineWord 170185 170953 2105 191 c (by decide) (by decide) pc170185
  have h170953 := lineWord 170953 171721 2112 192 c (by decide) (by decide) pc170953
  have h171721 := lineWord 171721 172489 2105 191 c (by decide) (by decide) pc171721
  have h172489 := lineWord 172489 173257 2112 192 c (by decide) (by decide) pc172489
  have h173257 := lineWord 173257 174025 2105 191 c (by decide) (by decide) pc173257
  have h174025 := lineWord 174025 174793 2112 192 c (by decide) (by decide) pc174025
  have h174793 := lineWord 174793 175561 2105 191 c (by decide) (by decide) pc174793
  have h175561 := lineWord 175561 176329 2105 191 c (by decide) (by decide) pc175561
  have h176329 := lineWord 176329 177097 2112 192 c (by decide) (by decide) pc176329
  have h177097 := lineWord 177097 177865 2112 192 c (by decide) (by decide) pc177097
  have h177865 := lineWord 177865 178633 2098 190 c (by decide) (by decide) pc177865
  have h178633 := lineWord 178633 179401 2112 192 c (by decide) (by decide) pc178633
  have h179401 := lineWord 179401 180169 2112 192 c (by decide) (by decide) pc179401
  have h180169 := lineWord 180169 180937 2105 191 c (by decide) (by decide) pc180169
  have h180937 := lineWord 180937 181705 2105 191 c (by decide) (by decide) pc180937
  have h181705 := lineWord 181705 182473 2112 192 c (by decide) (by decide) pc181705
  have h182473 := lineWord 182473 183241 2112 192 c (by decide) (by decide) pc182473
  have h183241 := lineWord 183241 184009 2105 191 c (by decide) (by decide) pc183241
  have h184009 := lineWord 184009 184617 1665 151 c (by decide) (by decide) pc184009
  exact (compose (compose (compose (compose (compose h151753 h152521) (compose h153289 (compose h154057 h154825))) (compose (compose h155593 h156361) (compose h157129 (compose h157897 h158665)))) (compose (compose (compose h159433 h160201) (compose h160969 (compose h161737 h162505))) (compose (compose h163273 (compose h164041 h164809)) (compose h165577 (compose h166345 h167113))))) (compose (compose (compose (compose h167881 h168649) (compose h169417 (compose h170185 h170953))) (compose (compose h171721 (compose h172489 h173257)) (compose h174025 (compose h174793 h175561)))) (compose (compose (compose h176329 h177097) (compose h177865 (compose h178633 h179401))) (compose (compose h180169 (compose h180937 h181705)) (compose h182473 (compose h183241 h184009))))))

private theorem repeat151753_20 : Fragment im 8413951
    23094015 2097152 (StateAt 151753 1020) (StateAt 184620 18446744073709551612) :=
  loop4 151753 184617 255 0 90208 8192 (by decide) (by decide) 1965688
    body151753 (reads_at 184617 _ rfl) (reads_at 184618 _ rfl) (reads_at 184619 _ rfl) rfl

private theorem body184620 (c : Word) : Fragment im 6 6 0
    (At (addr 184620) c) (At (addr 184626) c) := by
  have h184620 := lineWord 184620 184626 6 0 c (by decide) (by decide) pc184620
  exact h184620

private theorem reset184626 : Fragment im 1 1 0 (StateAt 184626 18446744073709551612)
    (StateAt 184627 1020) := by
  apply set_counter 184626 18446744073709551612 1020 (.ADDI .x20 .x0 1020) (reads_at 184626 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body184627 (c : Word) : Fragment im 3 3 0
    (At (addr 184627) c) (At (addr 184630) c) := by
  have h184627 := lineWord 184627 184630 3 0 c (by decide) (by decide) pc184627
  exact h184627

private theorem body184630 (c : Word) : Fragment im 18480 67632 6144
    (At (addr 184630) c) (At (addr 203110) c) := by
  have h184630 := lineWord 184630 185398 2808 255 c (by decide) (by decide) pc184630
  have h185398 := lineWord 185398 186166 2815 256 c (by decide) (by decide) pc185398
  have h186166 := lineWord 186166 186934 2815 256 c (by decide) (by decide) pc186166
  have h186934 := lineWord 186934 187702 2808 255 c (by decide) (by decide) pc186934
  have h187702 := lineWord 187702 188470 2815 256 c (by decide) (by decide) pc187702
  have h188470 := lineWord 188470 189238 2811 255 c (by decide) (by decide) pc188470
  have h189238 := lineWord 189238 190006 2808 255 c (by decide) (by decide) pc189238
  have h190006 := lineWord 190006 190774 2808 255 c (by decide) (by decide) pc190006
  have h190774 := lineWord 190774 191542 2808 255 c (by decide) (by decide) pc190774
  have h191542 := lineWord 191542 192310 2808 255 c (by decide) (by decide) pc191542
  have h192310 := lineWord 192310 193078 2815 256 c (by decide) (by decide) pc192310
  have h193078 := lineWord 193078 193846 2815 256 c (by decide) (by decide) pc193078
  have h193846 := lineWord 193846 194614 2808 255 c (by decide) (by decide) pc193846
  have h194614 := lineWord 194614 195382 2815 256 c (by decide) (by decide) pc194614
  have h195382 := lineWord 195382 196150 2811 255 c (by decide) (by decide) pc195382
  have h196150 := lineWord 196150 196918 2808 255 c (by decide) (by decide) pc196150
  have h196918 := lineWord 196918 197686 2808 255 c (by decide) (by decide) pc196918
  have h197686 := lineWord 197686 198454 2808 255 c (by decide) (by decide) pc197686
  have h198454 := lineWord 198454 199222 2808 255 c (by decide) (by decide) pc198454
  have h199222 := lineWord 199222 199990 2815 256 c (by decide) (by decide) pc199222
  have h199990 := lineWord 199990 200758 2815 256 c (by decide) (by decide) pc199990
  have h200758 := lineWord 200758 201526 2808 255 c (by decide) (by decide) pc200758
  have h201526 := lineWord 201526 202294 2815 256 c (by decide) (by decide) pc201526
  have h202294 := lineWord 202294 203062 2811 255 c (by decide) (by decide) pc202294
  have h203062 := lineWord 203062 203110 168 15 c (by decide) (by decide) pc203062
  exact (compose (compose (compose (compose h184630 (compose h185398 h186166)) (compose h186934 (compose h187702 h188470))) (compose (compose h189238 (compose h190006 h190774)) (compose h191542 (compose h192310 h193078)))) (compose (compose (compose h193846 (compose h194614 h195382)) (compose h196150 (compose h196918 h197686))) (compose (compose h198454 (compose h199222 h199990)) (compose (compose h200758 h201526) (compose h202294 h203062)))))

private theorem repeat184630_19 : Fragment im 4731647
    17314559 1572864 (StateAt 184630 1020) (StateAt 203113 18446744073709551612) :=
  loop4 184630 203110 255 0 67632 6144 (by decide) (by decide) 2023224
    body184630 (reads_at 203110 _ rfl) (reads_at 203111 _ rfl) (reads_at 203112 _ rfl) rfl

private theorem body203113 (c : Word) : Fragment im 6 6 0
    (At (addr 203113) c) (At (addr 203119) c) := by
  have h203113 := lineWord 203113 203119 6 0 c (by decide) (by decide) pc203113
  exact h203113

private theorem reset203119 : Fragment im 1 1 0 (StateAt 203119 18446744073709551612)
    (StateAt 203120 508) := by
  apply set_counter 203119 18446744073709551612 508 (.ADDI .x20 .x0 508) (reads_at 203119 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body203120 (c : Word) : Fragment im 4 4 0
    (At (addr 203120) c) (At (addr 203124) c) := by
  have h203120 := lineWord 203120 203124 4 0 c (by decide) (by decide) pc203120
  exact h203120

private theorem body203124 (c : Word) : Fragment im 22576 86064 8192
    (At (addr 203124) c) (At (addr 225700) c) := by
  have h203124 := lineWord 203124 203892 2935 280 c (by decide) (by decide) pc203124
  have h203892 := lineWord 203892 204660 2917 277 c (by decide) (by decide) pc203892
  have h204660 := lineWord 204660 205428 2931 279 c (by decide) (by decide) pc204660
  have h205428 := lineWord 205428 206196 2935 280 c (by decide) (by decide) pc205428
  have h206196 := lineWord 206196 206964 2917 277 c (by decide) (by decide) pc206196
  have h206964 := lineWord 206964 207732 2931 279 c (by decide) (by decide) pc206964
  have h207732 := lineWord 207732 208500 2935 280 c (by decide) (by decide) pc207732
  have h208500 := lineWord 208500 209268 2917 277 c (by decide) (by decide) pc208500
  have h209268 := lineWord 209268 210036 2931 279 c (by decide) (by decide) pc209268
  have h210036 := lineWord 210036 210804 2935 280 c (by decide) (by decide) pc210036
  have h210804 := lineWord 210804 211572 2924 278 c (by decide) (by decide) pc210804
  have h211572 := lineWord 211572 212340 2924 278 c (by decide) (by decide) pc211572
  have h212340 := lineWord 212340 213108 2935 280 c (by decide) (by decide) pc212340
  have h213108 := lineWord 213108 213876 2917 277 c (by decide) (by decide) pc213108
  have h213876 := lineWord 213876 214644 2931 279 c (by decide) (by decide) pc213876
  have h214644 := lineWord 214644 215412 2935 280 c (by decide) (by decide) pc214644
  have h215412 := lineWord 215412 216180 2917 277 c (by decide) (by decide) pc215412
  have h216180 := lineWord 216180 216948 2931 279 c (by decide) (by decide) pc216180
  have h216948 := lineWord 216948 217716 2935 280 c (by decide) (by decide) pc216948
  have h217716 := lineWord 217716 218484 2924 278 c (by decide) (by decide) pc217716
  have h218484 := lineWord 218484 219252 2924 278 c (by decide) (by decide) pc218484
  have h219252 := lineWord 219252 220020 2938 280 c (by decide) (by decide) pc219252
  have h220020 := lineWord 220020 220788 2914 277 c (by decide) (by decide) pc220020
  have h220788 := lineWord 220788 221556 2931 279 c (by decide) (by decide) pc220788
  have h221556 := lineWord 221556 222324 2935 280 c (by decide) (by decide) pc221556
  have h222324 := lineWord 222324 223092 2917 277 c (by decide) (by decide) pc222324
  have h223092 := lineWord 223092 223860 2931 279 c (by decide) (by decide) pc223092
  have h223860 := lineWord 223860 224628 2935 280 c (by decide) (by decide) pc223860
  have h224628 := lineWord 224628 225396 2924 278 c (by decide) (by decide) pc224628
  have h225396 := lineWord 225396 225700 1158 110 c (by decide) (by decide) pc225396
  exact (compose (compose (compose (compose h203124 (compose h203892 h204660)) (compose (compose h205428 h206196) (compose h206964 h207732))) (compose (compose (compose h208500 h209268) (compose h210036 h210804)) (compose (compose h211572 h212340) (compose h213108 h213876)))) (compose (compose (compose h214644 (compose h215412 h216180)) (compose (compose h216948 h217716) (compose h218484 h219252))) (compose (compose (compose h220020 h220788) (compose h221556 h222324)) (compose (compose h223092 h223860) (compose h224628 h225396)))))

private theorem repeat203124_18 : Fragment im 2890111
    11016575 1048576 (StateAt 203124 508) (StateAt 225703 18446744073709551612) :=
  loop4 203124 225700 127 0 86064 8192 (by decide) (by decide) 2006840
    body203124 (reads_at 225700 _ rfl) (reads_at 225701 _ rfl) (reads_at 225702 _ rfl) rfl

private theorem body225703 (c : Word) : Fragment im 6 6 0
    (At (addr 225703) c) (At (addr 225709) c) := by
  have h225703 := lineWord 225703 225709 6 0 c (by decide) (by decide) pc225703
  exact h225703

private theorem reset225709 : Fragment im 1 1 0 (StateAt 225709 18446744073709551612)
    (StateAt 225710 508) := by
  apply set_counter 225709 18446744073709551612 508 (.ADDI .x20 .x0 508) (reads_at 225709 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body225710 (c : Word) : Fragment im 4 4 0
    (At (addr 225710) c) (At (addr 225714) c) := by
  have h225710 := lineWord 225710 225714 4 0 c (by decide) (by decide) pc225710
  exact h225710

private theorem body225714 (c : Word) : Fragment im 13336 59416 6144
    (At (addr 225714) c) (At (addr 239050) c) := by
  have h225714 := lineWord 225714 226482 3423 354 c (by decide) (by decide) pc225714
  have h226482 := lineWord 226482 227250 3423 354 c (by decide) (by decide) pc226482
  have h227250 := lineWord 227250 228018 3423 354 c (by decide) (by decide) pc227250
  have h228018 := lineWord 228018 228786 3423 354 c (by decide) (by decide) pc228018
  have h228786 := lineWord 228786 229554 3423 354 c (by decide) (by decide) pc228786
  have h229554 := lineWord 229554 230322 3423 354 c (by decide) (by decide) pc229554
  have h230322 := lineWord 230322 231090 3420 354 c (by decide) (by decide) pc230322
  have h231090 := lineWord 231090 231858 3423 354 c (by decide) (by decide) pc231090
  have h231858 := lineWord 231858 232626 3423 354 c (by decide) (by decide) pc231858
  have h232626 := lineWord 232626 233394 3423 354 c (by decide) (by decide) pc232626
  have h233394 := lineWord 233394 234162 3416 353 c (by decide) (by decide) pc233394
  have h234162 := lineWord 234162 234930 3423 354 c (by decide) (by decide) pc234162
  have h234930 := lineWord 234930 235698 3430 355 c (by decide) (by decide) pc234930
  have h235698 := lineWord 235698 236466 3416 353 c (by decide) (by decide) pc235698
  have h236466 := lineWord 236466 237234 3423 354 c (by decide) (by decide) pc236466
  have h237234 := lineWord 237234 238002 3416 353 c (by decide) (by decide) pc237234
  have h238002 := lineWord 238002 238770 3423 354 c (by decide) (by decide) pc238002
  have h238770 := lineWord 238770 239050 1242 128 c (by decide) (by decide) pc238770
  exact (compose (compose (compose (compose h225714 h226482) (compose h227250 h228018)) (compose (compose h228786 h229554) (compose h230322 (compose h231090 h231858)))) (compose (compose (compose h232626 h233394) (compose h234162 h234930)) (compose (compose h235698 h236466) (compose h237234 (compose h238002 h238770)))))

private theorem repeat225714_17 : Fragment im 1707391
    7605631 786432 (StateAt 225714 508) (StateAt 239053 18446744073709551612) :=
  loop4 225714 239050 127 0 59416 6144 (by decide) (by decide) 2043800
    body225714 (reads_at 239050 _ rfl) (reads_at 239051 _ rfl) (reads_at 239052 _ rfl) rfl

private theorem add239053_L17 : Fragment im 1 1 0 (StateAt 239053 18446744073709551612) (StateAt 239054 0) :=
  add_counter 239053 18446744073709551612 0 (reads_at 239053 _ rfl) (by decide)

private theorem beq239054_L17 : Fragment im 1 1 0 (StateAt 239054 0) (StateAt 239056 0) :=
  beq_taken 239054 (reads_at 239054 _ rfl)

private theorem body239056 (c : Word) : Fragment im 6 6 0
    (At (addr 239056) c) (At (addr 239062) c) := by
  have h239056 := lineWord 239056 239062 6 0 c (by decide) (by decide) pc239056
  exact h239056

private theorem reset239062 : Fragment im 1 1 0 (StateAt 239062 0)
    (StateAt 239063 253) := by
  apply set_counter 239062 0 253 (.ADDI .x20 .x0 253) (reads_at 239062 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body239063 (c : Word) : Fragment im 4 4 0
    (At (addr 239063) c) (At (addr 239067) c) := by
  have h239063 := lineWord 239063 239067 4 0 c (by decide) (by decide) pc239063
  exact h239063

private theorem jump239067_L16 : Fragment im 1 1 0 (StateAt 239067 253) (StateAt 225714 253) :=
  jump_to 239067 225714 _ 2043740#21 (reads_at 239067 _ rfl) (by decide)

private theorem repeat225714_16 : Fragment im 853695
    3802815 393216 (StateAt 225714 253) (StateAt 239053 18446744073709551613) :=
  loop4 225714 239050 63 1 59416 6144 (by decide) (by decide) 2043800
    body225714 (reads_at 239050 _ rfl) (reads_at 239051 _ rfl) (reads_at 239052 _ rfl) rfl

private theorem add239053_L16 : Fragment im 1 1 0 (StateAt 239053 18446744073709551613) (StateAt 239054 1) :=
  add_counter 239053 18446744073709551613 1 (reads_at 239053 _ rfl) (by decide)

private theorem beq239054_L16 : Fragment im 1 1 0 (StateAt 239054 1) (StateAt 239055 1) :=
  beq_fall 239054 1 (by decide) (reads_at 239054 _ rfl)

private theorem jump239055_L16 : Fragment im 1 1 0 (StateAt 239055 1) (StateAt 239068 1) :=
  jump_to 239055 239068 _ 52#21 (reads_at 239055 _ rfl) (by decide)

private theorem body239068 (c : Word) : Fragment im 6 6 0
    (At (addr 239068) c) (At (addr 239074) c) := by
  have h239068 := lineWord 239068 239074 6 0 c (by decide) (by decide) pc239068
  exact h239068

private theorem reset239074 : Fragment im 1 1 0 (StateAt 239074 1)
    (StateAt 239075 252) := by
  apply set_counter 239074 1 252 (.ADDI .x20 .x0 252) (reads_at 239074 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body239075 (c : Word) : Fragment im 4 4 0
    (At (addr 239075) c) (At (addr 239079) c) := by
  have h239075 := lineWord 239075 239079 4 0 c (by decide) (by decide) pc239075
  exact h239075

private theorem body239079 (c : Word) : Fragment im 7180 33804 3584
    (At (addr 239079) c) (At (addr 246259) c) := by
  have h239079 := lineWord 239079 239847 3625 385 c (by decide) (by decide) pc239079
  have h239847 := lineWord 239847 240615 3614 383 c (by decide) (by decide) pc239847
  have h240615 := lineWord 240615 241383 3600 381 c (by decide) (by decide) pc240615
  have h241383 := lineWord 241383 242151 3621 384 c (by decide) (by decide) pc241383
  have h242151 := lineWord 242151 242919 3625 385 c (by decide) (by decide) pc242151
  have h242919 := lineWord 242919 243687 3614 383 c (by decide) (by decide) pc242919
  have h243687 := lineWord 243687 244455 3614 383 c (by decide) (by decide) pc243687
  have h244455 := lineWord 244455 245223 3607 382 c (by decide) (by decide) pc244455
  have h245223 := lineWord 245223 245991 3628 385 c (by decide) (by decide) pc245223
  have h245991 := lineWord 245991 246259 1256 133 c (by decide) (by decide) pc245991
  exact (compose (compose (compose h239079 h239847) (compose h240615 (compose h241383 h242151))) (compose (compose h242919 h243687) (compose h244455 (compose h245223 h245991))))

private theorem repeat239079_15 : Fragment im 459711
    2163647 229376 (StateAt 239079 252) (StateAt 246262 18446744073709551612) :=
  loop4 239079 246259 63 0 33804 3584 (by decide) (by decide) 2068424
    body239079 (reads_at 246259 _ rfl) (reads_at 246260 _ rfl) (reads_at 246261 _ rfl) rfl

private theorem body246262 (c : Word) : Fragment im 6 6 0
    (At (addr 246262) c) (At (addr 246268) c) := by
  have h246262 := lineWord 246262 246268 6 0 c (by decide) (by decide) pc246262
  exact h246262

private theorem reset246268 : Fragment im 1 1 0 (StateAt 246268 18446744073709551612)
    (StateAt 246269 252) := by
  apply set_counter 246268 18446744073709551612 252 (.ADDI .x20 .x0 252) (reads_at 246268 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body246269 (c : Word) : Fragment im 4 4 0
    (At (addr 246269) c) (At (addr 246273) c) := by
  have h246269 := lineWord 246269 246273 4 0 c (by decide) (by decide) pc246269
  exact h246269

private theorem body246273 (c : Word) : Fragment im 3846 18950 2048
    (At (addr 246273) c) (At (addr 250119) c) := by
  have h246273 := lineWord 246273 247041 3777 408 c (by decide) (by decide) pc246273
  have h247041 := lineWord 247041 247809 3784 409 c (by decide) (by decide) pc247041
  have h247809 := lineWord 247809 248577 3784 409 c (by decide) (by decide) pc247809
  have h248577 := lineWord 248577 249345 3791 410 c (by decide) (by decide) pc248577
  have h249345 := lineWord 249345 250113 3798 411 c (by decide) (by decide) pc249345
  have h250113 := lineWord 250113 250119 16 1 c (by decide) (by decide) pc250113
  exact (compose (compose h246273 (compose h247041 h247809)) (compose h248577 (compose h249345 h250113)))

private theorem repeat246273_14 : Fragment im 246335
    1212991 131072 (StateAt 246273 252) (StateAt 250122 18446744073709551612) :=
  loop4 246273 250119 63 0 18950 2048 (by decide) (by decide) 2081760
    body246273 (reads_at 250119 _ rfl) (reads_at 250120 _ rfl) (reads_at 250121 _ rfl) rfl

private theorem add250122_L14 : Fragment im 1 1 0 (StateAt 250122 18446744073709551612) (StateAt 250123 0) :=
  add_counter 250122 18446744073709551612 0 (reads_at 250122 _ rfl) (by decide)

private theorem beq250123_L14 : Fragment im 1 1 0 (StateAt 250123 0) (StateAt 250125 0) :=
  beq_taken 250123 (reads_at 250123 _ rfl)

private theorem body250125 (c : Word) : Fragment im 6 6 0
    (At (addr 250125) c) (At (addr 250131) c) := by
  have h250125 := lineWord 250125 250131 6 0 c (by decide) (by decide) pc250125
  exact h250125

private theorem reset250131 : Fragment im 1 1 0 (StateAt 250131 0)
    (StateAt 250132 125) := by
  apply set_counter 250131 0 125 (.ADDI .x20 .x0 125) (reads_at 250131 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body250132 (c : Word) : Fragment im 4 4 0
    (At (addr 250132) c) (At (addr 250136) c) := by
  have h250132 := lineWord 250132 250136 4 0 c (by decide) (by decide) pc250132
  exact h250132

private theorem jump250136_L13 : Fragment im 1 1 0 (StateAt 250136 125) (StateAt 246273 125) :=
  jump_to 250136 246273 _ 2081700#21 (reads_at 250136 _ rfl) (by decide)

private theorem repeat246273_13 : Fragment im 123167
    606495 65536 (StateAt 246273 125) (StateAt 250122 18446744073709551613) :=
  loop4 246273 250119 31 1 18950 2048 (by decide) (by decide) 2081760
    body246273 (reads_at 250119 _ rfl) (reads_at 250120 _ rfl) (reads_at 250121 _ rfl) rfl

private theorem add250122_L13 : Fragment im 1 1 0 (StateAt 250122 18446744073709551613) (StateAt 250123 1) :=
  add_counter 250122 18446744073709551613 1 (reads_at 250122 _ rfl) (by decide)

private theorem beq250123_L13 : Fragment im 1 1 0 (StateAt 250123 1) (StateAt 250124 1) :=
  beq_fall 250123 1 (by decide) (reads_at 250123 _ rfl)

private theorem jump250124_L13 : Fragment im 1 1 0 (StateAt 250124 1) (StateAt 250137 1) :=
  jump_to 250124 250137 _ 52#21 (reads_at 250124 _ rfl) (by decide)

private theorem sub250137_L13 : Fragment im 1 1 0 (StateAt 250137 1) (StateAt 250138 0) :=
  sub_counter 250137 1 0 (reads_at 250137 _ rfl) (by decide)

private theorem beq250138_L13 : Fragment im 1 1 0 (StateAt 250138 0) (StateAt 250140 0) :=
  beq_taken 250138 (reads_at 250138 _ rfl)

private theorem body250140 (c : Word) : Fragment im 6 6 0
    (At (addr 250140) c) (At (addr 250146) c) := by
  have h250140 := lineWord 250140 250146 6 0 c (by decide) (by decide) pc250140
  exact h250140

private theorem reset250146 : Fragment im 1 1 0 (StateAt 250146 0)
    (StateAt 250147 28) := by
  apply set_counter 250146 0 28 (.ADDI .x20 .x0 28) (reads_at 250146 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body250147 (c : Word) : Fragment im 4 4 0
    (At (addr 250147) c) (At (addr 250151) c) := by
  have h250147 := lineWord 250147 250151 4 0 c (by decide) (by decide) pc250147
  exact h250147

private theorem jump250151_L12 : Fragment im 1 1 0 (StateAt 250151 28) (StateAt 250167 28) :=
  jump_to 250151 250167 _ 64#21 (reads_at 250151 _ rfl) (by decide)

private theorem body250167 (c : Word) : Fragment im 8204 41996 4608
    (At (addr 250167) c) (At (addr 258371) c) := by
  have h250167 := lineWord 250167 250935 3936 432 c (by decide) (by decide) pc250167
  have h250935 := lineWord 250935 251703 3936 432 c (by decide) (by decide) pc250935
  have h251703 := lineWord 251703 252471 3933 432 c (by decide) (by decide) pc251703
  have h252471 := lineWord 252471 253239 3936 432 c (by decide) (by decide) pc252471
  have h253239 := lineWord 253239 254007 3929 431 c (by decide) (by decide) pc253239
  have h254007 := lineWord 254007 254775 3922 430 c (by decide) (by decide) pc254007
  have h254775 := lineWord 254775 255543 3929 431 c (by decide) (by decide) pc254775
  have h255543 := lineWord 255543 256311 3936 432 c (by decide) (by decide) pc255543
  have h256311 := lineWord 256311 257079 3922 430 c (by decide) (by decide) pc256311
  have h257079 := lineWord 257079 257847 3929 431 c (by decide) (by decide) pc257079
  have h257847 := lineWord 257847 258371 2688 295 c (by decide) (by decide) pc257847
  exact (compose (compose (compose h250167 h250935) (compose h251703 (compose h252471 h253239))) (compose (compose h254007 (compose h254775 h255543)) (compose h256311 (compose h257079 h257847))))

private theorem repeat250167_12 : Fragment im 65655
    335991 36864 (StateAt 250167 28) (StateAt 258374 18446744073709551612) :=
  loop4 250167 258371 7 0 41996 4608 (by decide) (by decide) 2064328
    body250167 (reads_at 258371 _ rfl) (reads_at 258372 _ rfl) (reads_at 258373 _ rfl) rfl

private theorem add258374_L12 : Fragment im 1 1 0 (StateAt 258374 18446744073709551612) (StateAt 258375 0) :=
  add_counter 258374 18446744073709551612 0 (reads_at 258374 _ rfl) (by decide)

private theorem beq258375_L12 : Fragment im 1 1 0 (StateAt 258375 0) (StateAt 258377 0) :=
  beq_taken 258375 (reads_at 258375 _ rfl)

private theorem body258377 (c : Word) : Fragment im 6 6 0
    (At (addr 258377) c) (At (addr 258383) c) := by
  have h258377 := lineWord 258377 258383 6 0 c (by decide) (by decide) pc258377
  exact h258377

private theorem reset258383 : Fragment im 1 1 0 (StateAt 258383 0)
    (StateAt 258384 13) := by
  apply set_counter 258383 0 13 (.ADDI .x20 .x0 13) (reads_at 258383 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body258384 (c : Word) : Fragment im 4 4 0
    (At (addr 258384) c) (At (addr 258388) c) := by
  have h258384 := lineWord 258384 258388 4 0 c (by decide) (by decide) pc258384
  exact h258384

private theorem jump258388_L11 : Fragment im 1 1 0 (StateAt 258388 13) (StateAt 250167 13) :=
  jump_to 258388 250167 _ 2064268#21 (reads_at 258388 _ rfl) (by decide)

private theorem repeat250167_11 : Fragment im 32827
    167995 18432 (StateAt 250167 13) (StateAt 258374 18446744073709551613) :=
  loop4 250167 258371 3 1 41996 4608 (by decide) (by decide) 2064328
    body250167 (reads_at 258371 _ rfl) (reads_at 258372 _ rfl) (reads_at 258373 _ rfl) rfl

private theorem add258374_L11 : Fragment im 1 1 0 (StateAt 258374 18446744073709551613) (StateAt 258375 1) :=
  add_counter 258374 18446744073709551613 1 (reads_at 258374 _ rfl) (by decide)

private theorem beq258375_L11 : Fragment im 1 1 0 (StateAt 258375 1) (StateAt 258376 1) :=
  beq_fall 258375 1 (by decide) (reads_at 258375 _ rfl)

private theorem jump258376_L11 : Fragment im 1 1 0 (StateAt 258376 1) (StateAt 258389 1) :=
  jump_to 258376 258389 _ 52#21 (reads_at 258376 _ rfl) (by decide)

private theorem sub258389_L11 : Fragment im 1 1 0 (StateAt 258389 1) (StateAt 258390 0) :=
  sub_counter 258389 1 0 (reads_at 258389 _ rfl) (by decide)

private theorem beq258390_L11 : Fragment im 1 1 0 (StateAt 258390 0) (StateAt 258392 0) :=
  beq_taken 258390 (reads_at 258390 _ rfl)

private theorem body258392 (c : Word) : Fragment im 6 6 0
    (At (addr 258392) c) (At (addr 258398) c) := by
  have h258392 := lineWord 258392 258398 6 0 c (by decide) (by decide) pc258392
  exact h258392

private theorem reset258398 : Fragment im 1 1 0 (StateAt 258398 0)
    (StateAt 258399 6) := by
  apply set_counter 258398 0 6 (.ADDI .x20 .x0 6) (reads_at 258398 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body258399 (c : Word) : Fragment im 4 4 0
    (At (addr 258399) c) (At (addr 258403) c) := by
  have h258399 := lineWord 258399 258403 4 0 c (by decide) (by decide) pc258399
  exact h258399

private theorem jump258403_L10 : Fragment im 1 1 0 (StateAt 258403 6) (StateAt 250167 6) :=
  jump_to 258403 250167 _ 2064208#21 (reads_at 258403 _ rfl) (by decide)

private theorem repeat250167_10 : Fragment im 16413
    83997 9216 (StateAt 250167 6) (StateAt 258374 18446744073709551614) :=
  loop4 250167 258371 1 2 41996 4608 (by decide) (by decide) 2064328
    body250167 (reads_at 258371 _ rfl) (reads_at 258372 _ rfl) (reads_at 258373 _ rfl) rfl

private theorem add258374_L10 : Fragment im 1 1 0 (StateAt 258374 18446744073709551614) (StateAt 258375 2) :=
  add_counter 258374 18446744073709551614 2 (reads_at 258374 _ rfl) (by decide)

private theorem beq258375_L10 : Fragment im 1 1 0 (StateAt 258375 2) (StateAt 258376 2) :=
  beq_fall 258375 2 (by decide) (reads_at 258375 _ rfl)

private theorem jump258376_L10 : Fragment im 1 1 0 (StateAt 258376 2) (StateAt 258389 2) :=
  jump_to 258376 258389 _ 52#21 (reads_at 258376 _ rfl) (by decide)

private theorem sub258389_L10 : Fragment im 1 1 0 (StateAt 258389 2) (StateAt 258390 1) :=
  sub_counter 258389 2 1 (reads_at 258389 _ rfl) (by decide)

private theorem beq258390_L10 : Fragment im 1 1 0 (StateAt 258390 1) (StateAt 258391 1) :=
  beq_fall 258390 1 (by decide) (reads_at 258390 _ rfl)

private theorem jump258391_L10 : Fragment im 1 1 0 (StateAt 258391 1) (StateAt 258404 1) :=
  jump_to 258391 258404 _ 52#21 (reads_at 258391 _ rfl) (by decide)

private theorem body258404 (c : Word) : Fragment im 6 6 0
    (At (addr 258404) c) (At (addr 258410) c) := by
  have h258404 := lineWord 258404 258410 6 0 c (by decide) (by decide) pc258404
  exact h258404

private theorem reset258410 : Fragment im 1 1 0 (StateAt 258410 1)
    (StateAt 258411 6) := by
  apply set_counter 258410 1 6 (.ADDI .x20 .x0 6) (reads_at 258410 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body258411 (c : Word) : Fragment im 4 4 0
    (At (addr 258411) c) (At (addr 258415) c) := by
  have h258411 := lineWord 258411 258415 4 0 c (by decide) (by decide) pc258411
  exact h258411

private theorem jump258415_L9 : Fragment im 1 1 0 (StateAt 258415 6) (StateAt 246273 6) :=
  jump_to 258415 246273 _ 2048584#21 (reads_at 258415 _ rfl) (by decide)

private theorem repeat246273_9 : Fragment im 7697
    37905 4096 (StateAt 246273 6) (StateAt 250122 18446744073709551614) :=
  loop4 246273 250119 1 2 18950 2048 (by decide) (by decide) 2081760
    body246273 (reads_at 250119 _ rfl) (reads_at 250120 _ rfl) (reads_at 250121 _ rfl) rfl

private theorem add250122_L9 : Fragment im 1 1 0 (StateAt 250122 18446744073709551614) (StateAt 250123 2) :=
  add_counter 250122 18446744073709551614 2 (reads_at 250122 _ rfl) (by decide)

private theorem beq250123_L9 : Fragment im 1 1 0 (StateAt 250123 2) (StateAt 250124 2) :=
  beq_fall 250123 2 (by decide) (reads_at 250123 _ rfl)

private theorem jump250124_L9 : Fragment im 1 1 0 (StateAt 250124 2) (StateAt 250137 2) :=
  jump_to 250124 250137 _ 52#21 (reads_at 250124 _ rfl) (by decide)

private theorem sub250137_L9 : Fragment im 1 1 0 (StateAt 250137 2) (StateAt 250138 1) :=
  sub_counter 250137 2 1 (reads_at 250137 _ rfl) (by decide)

private theorem beq250138_L9 : Fragment im 1 1 0 (StateAt 250138 1) (StateAt 250139 1) :=
  beq_fall 250138 1 (by decide) (reads_at 250138 _ rfl)

private theorem jump250139_L9 : Fragment im 1 1 0 (StateAt 250139 1) (StateAt 250152 1) :=
  jump_to 250139 250152 _ 52#21 (reads_at 250139 _ rfl) (by decide)

private theorem sub250152_L9 : Fragment im 1 1 0 (StateAt 250152 1) (StateAt 250153 0) :=
  sub_counter 250152 1 0 (reads_at 250152 _ rfl) (by decide)

private theorem beq250153_L9 : Fragment im 1 1 0 (StateAt 250153 0) (StateAt 250155 0) :=
  beq_taken 250153 (reads_at 250153 _ rfl)

private theorem body250155 (c : Word) : Fragment im 6 6 0
    (At (addr 250155) c) (At (addr 250161) c) := by
  have h250155 := lineWord 250155 250161 6 0 c (by decide) (by decide) pc250155
  exact h250155

private theorem reset250161 : Fragment im 1 1 0 (StateAt 250161 0)
    (StateAt 250162 3) := by
  apply set_counter 250161 0 3 (.ADDI .x20 .x0 3) (reads_at 250161 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body250162 (c : Word) : Fragment im 4 4 0
    (At (addr 250162) c) (At (addr 250166) c) := by
  have h250162 := lineWord 250162 250166 4 0 c (by decide) (by decide) pc250162
  exact h250162

private theorem jump250166_L8 : Fragment im 1 1 0 (StateAt 250166 3) (StateAt 246273 3) :=
  jump_to 250166 246273 _ 2081580#21 (reads_at 250166 _ rfl) (by decide)

private theorem repeat246273_8 : Fragment im 3848
    18952 2048 (StateAt 246273 3) (StateAt 250122 18446744073709551615) :=
  loop4 246273 250119 0 3 18950 2048 (by decide) (by decide) 2081760
    body246273 (reads_at 250119 _ rfl) (reads_at 250120 _ rfl) (reads_at 250121 _ rfl) rfl

private theorem add250122_L8 : Fragment im 1 1 0 (StateAt 250122 18446744073709551615) (StateAt 250123 3) :=
  add_counter 250122 18446744073709551615 3 (reads_at 250122 _ rfl) (by decide)

private theorem beq250123_L8 : Fragment im 1 1 0 (StateAt 250123 3) (StateAt 250124 3) :=
  beq_fall 250123 3 (by decide) (reads_at 250123 _ rfl)

private theorem jump250124_L8 : Fragment im 1 1 0 (StateAt 250124 3) (StateAt 250137 3) :=
  jump_to 250124 250137 _ 52#21 (reads_at 250124 _ rfl) (by decide)

private theorem sub250137_L8 : Fragment im 1 1 0 (StateAt 250137 3) (StateAt 250138 2) :=
  sub_counter 250137 3 2 (reads_at 250137 _ rfl) (by decide)

private theorem beq250138_L8 : Fragment im 1 1 0 (StateAt 250138 2) (StateAt 250139 2) :=
  beq_fall 250138 2 (by decide) (reads_at 250138 _ rfl)

private theorem jump250139_L8 : Fragment im 1 1 0 (StateAt 250139 2) (StateAt 250152 2) :=
  jump_to 250139 250152 _ 52#21 (reads_at 250139 _ rfl) (by decide)

private theorem sub250152_L8 : Fragment im 1 1 0 (StateAt 250152 2) (StateAt 250153 1) :=
  sub_counter 250152 2 1 (reads_at 250152 _ rfl) (by decide)

private theorem beq250153_L8 : Fragment im 1 1 0 (StateAt 250153 1) (StateAt 250154 1) :=
  beq_fall 250153 1 (by decide) (reads_at 250153 _ rfl)

private theorem jump250154_L8 : Fragment im 1 1 0 (StateAt 250154 1) (StateAt 258416 1) :=
  jump_to 250154 258416 _ 33048#21 (reads_at 250154 _ rfl) (by decide)

private theorem body258416 (c : Word) : Fragment im 6 6 0
    (At (addr 258416) c) (At (addr 258422) c) := by
  have h258416 := lineWord 258416 258422 6 0 c (by decide) (by decide) pc258416
  exact h258416

private theorem reset258422 : Fragment im 1 1 0 (StateAt 258422 1)
    (StateAt 258423 1) := by
  apply set_counter 258422 1 1 (.ADDI .x20 .x0 1) (reads_at 258422 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body258423 (c : Word) : Fragment im 650 1546 128
    (At (addr 258423) c) (At (addr 259073) c) := by
  have h258423 := lineWord 258423 259073 1546 128 c (by decide) (by decide) pc258423
  exact h258423

private theorem reset259073 : Fragment im 1 1 0 (StateAt 259073 1)
    (StateAt 259074 1) := by
  apply set_counter 259073 1 1 (.ADDI .x20 .x0 1) (reads_at 259073 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body259074 (c : Word) : Fragment im 264 712 64
    (At (addr 259074) c) (At (addr 259338) c) := by
  have h259074 := lineWord 259074 259338 712 64 c (by decide) (by decide) pc259074
  exact h259074

private theorem reset259338 : Fragment im 1 1 0 (StateAt 259338 1)
    (StateAt 259339 1) := by
  apply set_counter 259338 1 1 (.ADDI .x20 .x0 1) (reads_at 259338 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body259339 (c : Word) : Fragment im 136 360 32
    (At (addr 259339) c) (At (addr 259475) c) := by
  have h259339 := lineWord 259339 259475 360 32 c (by decide) (by decide) pc259339
  exact h259339

private theorem reset259475 : Fragment im 1 1 0 (StateAt 259475 1)
    (StateAt 259476 1) := by
  apply set_counter 259475 1 1 (.ADDI .x20 .x0 1) (reads_at 259475 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body259476 (c : Word) : Fragment im 72 184 16
    (At (addr 259476) c) (At (addr 259548) c) := by
  have h259476 := lineWord 259476 259548 184 16 c (by decide) (by decide) pc259476
  exact h259476

private theorem reset259548 : Fragment im 1 1 0 (StateAt 259548 1)
    (StateAt 259549 1) := by
  apply set_counter 259548 1 1 (.ADDI .x20 .x0 1) (reads_at 259548 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body259549 (c : Word) : Fragment im 40 96 8
    (At (addr 259549) c) (At (addr 259589) c) := by
  have h259549 := lineWord 259549 259589 96 8 c (by decide) (by decide) pc259549
  exact h259549

private theorem reset259589 : Fragment im 1 1 0 (StateAt 259589 1)
    (StateAt 259590 1) := by
  apply set_counter 259589 1 1 (.ADDI .x20 .x0 1) (reads_at 259589 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body259590 (c : Word) : Fragment im 24 52 4
    (At (addr 259590) c) (At (addr 259614) c) := by
  have h259590 := lineWord 259590 259614 52 4 c (by decide) (by decide) pc259590
  exact h259590

private theorem reset259614 : Fragment im 1 1 0 (StateAt 259614 1)
    (StateAt 259615 1) := by
  apply set_counter 259614 1 1 (.ADDI .x20 .x0 1) (reads_at 259614 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body259615 (c : Word) : Fragment im 16 30 2
    (At (addr 259615) c) (At (addr 259631) c) := by
  have h259615 := lineWord 259615 259631 30 2 c (by decide) (by decide) pc259615
  exact h259615

private theorem reset259631 : Fragment im 1 1 0 (StateAt 259631 1)
    (StateAt 259632 1) := by
  apply set_counter 259631 1 1 (.ADDI .x20 .x0 1) (reads_at 259631 _ rfl) _ rfl
  intro s hs
  refine ⟨rfl,congrArg (·+4) hs.1,hs.2.1,?_⟩
  rfl

private theorem body259632 (c : Word) : Fragment im 15 22 1
    (At (addr 259632) c) (At (addr 259647) c) := by
  have h259632 := lineWord 259632 259647 22 1 c (by decide) (by decide) pc259632
  exact h259632

/-- Every supported execution from the public-call entry to the halt setup,
including executions stopped early by an invalid access. -/
theorem main_body : Fragment im 324913409 720271610 56030463
    (StateAt 8 0) (StateAt 259647 1) := by
  exact (compose (compose (compose (compose (compose (compose (compose (body8 0) stride13) (compose anchor14 anchor15)) (compose (compose anchor16 pre17) (compose count19 (compose count20 leafLoop)))) (compose (compose (compose (body53016 5368716064) reset53024) (compose (body53025 2044) (compose repeat53027_23 add151718_L23))) (compose (compose beq151719_L23 (body151721 0)) (compose reset151727 (compose (body151728 1021) jump151730_L22))))) (compose (compose (compose (compose repeat53027_22 add151718_L22) (compose beq151719_L22 jump151720_L22)) (compose (compose sub151731_L22 beq151732_L22) (compose (body151734 0) (compose reset151740 (body151741 510))))) (compose (compose (compose jump151743_L21 repeat53027_21) (compose add151718_L21 (compose beq151719_L21 jump151720_L21))) (compose (compose sub151731_L21 beq151732_L21) (compose jump151733_L21 (compose (body151744 1) reset151750)))))) (compose (compose (compose (compose (compose (body151751 1020) repeat151753_20) (compose (body184620 18446744073709551612) reset184626)) (compose (compose (body184627 1020) repeat184630_19) (compose (body203113 18446744073709551612) (compose reset203119 (body203120 508))))) (compose (compose (compose repeat203124_18 (body225703 18446744073709551612)) (compose reset225709 (compose (body225710 508) repeat225714_17))) (compose (compose add239053_L17 beq239054_L17) (compose (body239056 0) (compose reset239062 (body239063 253)))))) (compose (compose (compose (compose jump239067_L16 repeat225714_16) (compose add239053_L16 (compose beq239054_L16 jump239055_L16))) (compose (compose (body239068 1) reset239074) (compose (body239075 252) (compose repeat239079_15 (body246262 18446744073709551612))))) (compose (compose (compose reset246268 (body246269 252)) (compose repeat246273_14 (compose add250122_L14 beq250123_L14))) (compose (compose (body250125 0) reset250131) (compose (body250132 125) (compose jump250136_L13 repeat246273_13))))))) (compose (compose (compose (compose (compose (compose add250122_L13 beq250123_L13) (compose jump250124_L13 sub250137_L13)) (compose (compose beq250138_L13 (body250140 0)) (compose reset250146 (compose (body250147 28) jump250151_L12)))) (compose (compose (compose repeat250167_12 add258374_L12) (compose beq258375_L12 (compose (body258377 0) reset258383))) (compose (compose (body258384 13) jump258388_L11) (compose repeat250167_11 (compose add258374_L11 beq258375_L11))))) (compose (compose (compose (compose jump258376_L11 sub258389_L11) (compose beq258390_L11 (body258392 0))) (compose (compose reset258398 (body258399 6)) (compose jump258403_L10 (compose repeat250167_10 add258374_L10)))) (compose (compose (compose beq258375_L10 jump258376_L10) (compose sub258389_L10 (compose beq258390_L10 jump258391_L10))) (compose (compose (body258404 1) reset258410) (compose (body258411 6) (compose jump258415_L9 repeat246273_9)))))) (compose (compose (compose (compose (compose add250122_L9 beq250123_L9) (compose jump250124_L9 sub250137_L9)) (compose (compose beq250138_L9 jump250139_L9) (compose sub250152_L9 (compose beq250153_L9 (body250155 0))))) (compose (compose (compose reset250161 (body250162 3)) (compose jump250166_L8 (compose repeat246273_8 add250122_L8))) (compose (compose beq250123_L8 jump250124_L8) (compose sub250137_L8 (compose beq250138_L8 jump250139_L8))))) (compose (compose (compose (compose sub250152_L8 beq250153_L8) (compose jump250154_L8 (compose (body258416 1) reset258422))) (compose (compose (body258423 1) reset259073) (compose (body259074 1) (compose reset259338 (body259339 1))))) (compose (compose (compose reset259475 (body259476 1)) (compose reset259548 (compose (body259549 1) reset259589))) (compose (compose (body259590 1) reset259614) (compose (body259615 1) (compose reset259631 (body259632 1)))))))))

end CommitGolfCandidate.Reconstruction.CommitAssembly
