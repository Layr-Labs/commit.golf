import CommitGolfCandidate.F64LeafCursors
import CommitGolfCandidate.F64BLeafTiles
import CommitGolfCandidate.F64TileRun

namespace CommitGolfCandidate.F64.BFirstPairs
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.RV64.C3Leaves (address_up address_down addi_mem addi_pc word_access memoryView_congr)
open Relocate (Plain Listed move)
open PairedLeaf
open BLeaf (pat1 stream1 listedOld1 pass1 pat2 stream2 listedOld2 pass2 pat3 stream3 listedOld3 pass3)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 180000
set_option pp.maxSteps 900
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

private theorem single1 (f : Compression) (E : Nat) (s : MachineState) :
    pass1Det f E 1 0 s = p1Det f s E := rfl

attribute [local irreducible] pass1Det p1Det

theorem runPass1Full (o : Oracle) (m : Nat) (hm : m < 2048) (s : MachineState)
    (hpc : s.pc = cpc 10295) (hx10 : s.getReg .x10 = wordAddress (E0 (4 * m)))
    (hx5 : s.getReg .x5 = 0) (hx11 : s.getReg .x11 = 64) (hx13 : s.getReg .x13 = 0) :
    DetRun o commitImg s 65536 (pass1Det4 o.compression m s) 237568 24576 := by
  have eb0 := e0_4m m 0 hm (by decide)
  have eb1 := e0_4m m 1 hm (by decide)
  have eb2 := e0_4m m 2 hm (by decide)
  have eb3 := e0_4m m 3 hm (by decide)
  let s0 := (s.setReg .x10 (wordAddress (E0 (4 * m) - 32))).setPC (cpc (p1Index 0))
  have inv0 : Loop1 s0 (E0 (4 * m)) 0 := ⟨rfl, rfl, by unfold E0; omega, eb0.2.1, hx5, hx11, hx13⟩
  let t0 := pass1Det o.compression (E0 (4 * m)) 1024 0 s0
  have m0 := pass1_memory o.compression (E0 (4 * m)) s0 inv0
  let s1 := t0.setPC (cpc (p1Index 0))
  have inv1 : Loop1 s1 (E0 (4 * m + 1)) 0 :=
      resetLoop1 (n := 4*m) m0.1 eb1.2.1
  let t1 := pass1Det o.compression (E0 (4 * m + 1)) 1024 0 s1
  have m1 := pass1_memory o.compression (E0 (4 * m + 1)) s1 inv1
  let s2 := t1.setPC (cpc (p1Index 0))
  have inv2 : Loop1 s2 (E0 (4 * m + 2)) 0 :=
      resetLoop1 (n := 4*m+1) m1.1 eb2.2.1
  let t2 := pass1Det o.compression (E0 (4 * m + 2)) 1024 0 s2
  have m2 := pass1_memory o.compression (E0 (4 * m + 2)) s2 inv2
  let s3 := t2.setPC (cpc (p1Index 0))
  have inv3 : Loop1 s3 (E0 (4 * m + 3)) 0 :=
      resetLoop1 (n := 4*m+2) m2.1 eb3.2.1
  have m3 := pass1_memory o.compression (E0 (4 * m + 3)) s3 inv3
  let u := pass1Det o.compression (E0 (4*m)) 1 0 s0
  have hit : Loop1 u (E0 (4*m)) 1 := by
    dsimp only [u]; rw [single1]
    unfold p1Det
    exact (loop1_next s0 (E0 (4*m)) 0 inv0 (by decide) _ _ _ _ _ _).1
  have head := pass1FirstCounted o (E0 (4*m)) s hpc hx10 inv0.low eb0.2.1 hx5 hx11 hx13
  have first := alignHead s u (cpc (p1Index 0)) (cpc (p1Index 1)) (cpc 10295) (cpc 10311)
    head hit.pc (by decide)
  have tailRaw := pass1Counted o (E0 (4*m)) 1023 1 1 u (by decide) (by decide) (by decide) hit
  have split0 : pass1Det o.compression (E0 (4*m)) 1023 1 u = t0 := pass1Det_split ..
  have tailEnd : (pass1Det o.compression (E0 (4*m)) 1023 1 u).pc = cpc (p1Index 1024) := (congrArg MachineState.pc split0).trans m0.1.pc
  have seg0 := alignSegment u (pass1Det o.compression (E0 (4*m)) 1023 1 u)
    (cpc (p1Index 1)) (cpc (p1Index 1024)) (cpc 10311) (cpc 26679) tailRaw hit.pc tailEnd (by decide)
  have tail := resetTarget _ seg0 split0
  have raw1 := pass1Counted o (E0 (4*m+1)) 1024 0 1024 s1 (by decide) (by decide) (by decide) inv1
  have seg1 := alignSegment s1 t1 (cpc (p1Index 0)) (cpc (p1Index 1024))
    (cpc 26679) (cpc 43063) raw1 inv1.pc m1.1.pc (by decide)
  have tile1 := resetSource t0 _ (cpc (p1Index 0)) (cpc 26679) seg1
  have raw2 := pass1Counted o (E0 (4*m+2)) 1024 0 2048 s2 (by decide) (by decide) (by decide) inv2
  have seg2 := alignSegment s2 t2 (cpc (p1Index 0)) (cpc (p1Index 1024))
    (cpc 43063) (cpc 59447) raw2 inv2.pc m2.1.pc (by decide)
  have tile2 := resetSource t1 _ (cpc (p1Index 0)) (cpc 43063) seg2
  have raw3 := pass1Counted o (E0 (4*m+3)) 1024 0 3072 s3 (by decide) (by decide) (by decide) inv3
  have seg3 := alignSegment s3 (pass1Det o.compression (E0 (4*m+3)) 1024 0 s3) (cpc (p1Index 0)) (cpc (p1Index 1024))
    (cpc 59447) (cpc 75831) raw3 inv3.pc m3.1.pc (by decide)
  have tile3 := resetSource t2 _ (cpc (p1Index 0)) (cpc 59447) seg3
  rw [pass1Det4, endTiles_four]
  exact ((((first.trans tail).trans tile1).trans tile2).trans tile3)

end CommitGolfCandidate.F64.BFirstPairs
