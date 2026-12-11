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

private theorem single3 (P : Block → Block) (E D : Nat) (s : MachineState) :
    pass3Det P E D 1 0 s = p3Det P s E D := rfl

attribute [local irreducible] pass3Det p3Det

theorem runPass3Full (o : Oracle) (m : Nat) (hm : m < 2048) (s : MachineState)
    (hpc : s.pc = cpc 84028) (hx18 : s.getReg .x18 = wordAddress (E0 (4 * m)))
    (hx20 : s.getReg .x20 = wordAddress (D0 (4 * m) - 25))
    (hx5 : s.getReg .x5 = 0) (hx11 : s.getReg .x11 = 200) (hx13 : s.getReg .x13 = 1) :
    DetRun o commitImg s 32768 (pass3Det4 (fun x => o.permutation x) m s) 270336 8192 := by
  have eb0 := e0_4m m 0 hm (by decide); have db0 := d0_4m m 0 hm (by decide)
  have eb1 := e0_4m m 1 hm (by decide); have db1 := d0_4m m 1 hm (by decide)
  have eb2 := e0_4m m 2 hm (by decide); have db2 := d0_4m m 2 hm (by decide)
  have eb3 := e0_4m m 3 hm (by decide); have db3 := d0_4m m 3 hm (by decide)
  let P := fun x => o.permutation x
  let s0 := ((s.setReg .x10 (wordAddress (E0 (4 * m) - 32))).setReg .x12 (wordAddress (D0 (4 * m) - 25))).setPC (cpc (p3Index 0))
  have inv0 : Loop3 s0 (E0 (4 * m)) (D0 (4 * m)) 0 := ⟨rfl, rfl, rfl, by unfold E0; omega, db0.1, eb0.2.1, db0.2.1, hx5, hx11, hx13⟩
  let t0 := pass3Det P (E0 (4 * m)) (D0 (4 * m)) 1024 0 s0
  have m0 := pass3_memory P (E0 (4 * m)) (D0 (4 * m)) s0 inv0 (block_sep (4 * m) (by omega))
  let s1 := t0.setPC (cpc (p3Index 0))
  have inv1 : Loop3 s1 (E0 (4 * m + 1)) (D0 (4 * m + 1)) 0 :=
      resetLoop3 (n := 4*m) m0.1 eb1.2.1 db1.2.1
  let t1 := pass3Det P (E0 (4 * m + 1)) (D0 (4 * m + 1)) 1024 0 s1
  have m1 := pass3_memory P (E0 (4 * m + 1)) (D0 (4 * m + 1)) s1 inv1 (block_sep (4 * m + 1) (by omega))
  let s2 := t1.setPC (cpc (p3Index 0))
  have inv2 : Loop3 s2 (E0 (4 * m + 2)) (D0 (4 * m + 2)) 0 :=
      resetLoop3 (n := 4*m+1) m1.1 eb2.2.1 db2.2.1
  let t2 := pass3Det P (E0 (4 * m + 2)) (D0 (4 * m + 2)) 1024 0 s2
  have m2 := pass3_memory P (E0 (4 * m + 2)) (D0 (4 * m + 2)) s2 inv2 (block_sep (4 * m + 2) (by omega))
  let s3 := t2.setPC (cpc (p3Index 0))
  have inv3 : Loop3 s3 (E0 (4 * m + 3)) (D0 (4 * m + 3)) 0 :=
      resetLoop3 (n := 4*m+2) m2.1 eb3.2.1 db3.2.1
  have m3 := pass3_memory P (E0 (4 * m + 3)) (D0 (4 * m + 3)) s3 inv3 (block_sep (4 * m + 3) (by omega))
  let u := pass3Det P (E0 (4*m)) (D0 (4*m)) 1 0 s0
  have hit : Loop3 u (E0 (4*m)) (D0 (4*m)) 1 := by
    dsimp only [u]; rw [single3]
    unfold p3Det
    exact (loop3_next s0 (E0 (4*m)) (D0 (4*m)) 0 inv0 (by decide) _ _).1
  have head := pass3FirstCounted o (E0 (4*m)) (D0 (4*m)) s hpc hx18 hx20 inv0.low db0.1 eb0.2.1 db0.2.1 hx5 hx11 hx13
  have first := alignHead s u (cpc (p3Index 0)) (cpc (p3Index 1)) (cpc 84028) (cpc 84036)
    head hit.pc (by decide)
  have tailRaw := pass3Counted o (E0 (4*m)) (D0 (4*m)) 1023 1 1 u (by decide) (by decide) (by decide) hit
  have split0 : pass3Det P (E0 (4*m)) (D0 (4*m)) 1023 1 u = t0 := pass3Det_split ..
  have tailEnd : (pass3Det P (E0 (4*m)) (D0 (4*m)) 1023 1 u).pc = cpc (p3Index 1024) := (congrArg MachineState.pc split0).trans m0.1.pc
  have seg0 := alignSegment u (pass3Det P (E0 (4*m)) (D0 (4*m)) 1023 1 u)
    (cpc (p3Index 1)) (cpc (p3Index 1024)) (cpc 84036) (cpc 92220) tailRaw hit.pc tailEnd (by decide)
  have tail := resetTarget _ seg0 split0
  have raw1 := pass3Counted o (E0 (4*m+1)) (D0 (4*m+1)) 1024 0 1024 s1 (by decide) (by decide) (by decide) inv1
  have seg1 := alignSegment s1 t1 (cpc (p3Index 0)) (cpc (p3Index 1024))
    (cpc 92220) (cpc 100412) raw1 inv1.pc m1.1.pc (by decide)
  have tile1 := resetSource t0 _ (cpc (p3Index 0)) (cpc 92220) seg1
  have raw2 := pass3Counted o (E0 (4*m+2)) (D0 (4*m+2)) 1024 0 2048 s2 (by decide) (by decide) (by decide) inv2
  have seg2 := alignSegment s2 t2 (cpc (p3Index 0)) (cpc (p3Index 1024))
    (cpc 100412) (cpc 108604) raw2 inv2.pc m2.1.pc (by decide)
  have tile2 := resetSource t1 _ (cpc (p3Index 0)) (cpc 100412) seg2
  have raw3 := pass3Counted o (E0 (4*m+3)) (D0 (4*m+3)) 1024 0 3072 s3 (by decide) (by decide) (by decide) inv3
  have seg3 := alignSegment s3 (pass3Det P (E0 (4*m+3)) (D0 (4*m+3)) 1024 0 s3) (cpc (p3Index 0)) (cpc (p3Index 1024))
    (cpc 108604) (cpc 116796) raw3 inv3.pc m3.1.pc (by decide)
  have tile3 := resetSource t2 _ (cpc (p3Index 0)) (cpc 108604) seg3
  rw [pass3Det4, endTiles_four]
  exact ((((first.trans tail).trans tile1).trans tile2).trans tile3)

end CommitGolfCandidate.F64.BFirstPairs
