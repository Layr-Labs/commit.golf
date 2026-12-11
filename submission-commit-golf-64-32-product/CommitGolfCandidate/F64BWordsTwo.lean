import CommitGolfCandidate.F64TileMemory
import CommitGolfCandidate.F64LeafCursors
import CommitGolfCandidate.F64BLeafTiles

namespace CommitGolfCandidate.F64.BFirstPairs
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.RV64.C3Leaves (address_up address_down addi_mem addi_pc word_access memoryView_congr)
open TwoPermutationPrototype (writeWindow)
open Relocate (Plain Listed move)
open PairedLeaf
open BLeaf (pat1 stream1 listedOld1 pass1 pat2 stream2 listedOld2 pass2 pat3 stream3 listedOld3 pass3)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 230000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode pass1Det pass2Det pass3Det
set_option pp.maxSteps 950

private def saltUpdate (m : Nat) (draw : Nat → Nat → PairWord) : Updates :=
  fun k p mem => writeWindow mem (E0 (4*m+k) + 64*p+30) (digestWords (draw k p))

private theorem saltChunk (m k : Nat) (draw : Nat → Nat → PairWord) (chunk : List PairWord)
    (len : chunk.length=1024) (s : MachineState) (inv : Loop2 s (E0 (4*m+k)) 0)
    (atDraw : ∀ p (hp : p<1024), chunk[p]'(by omega) = draw k p) :
    TileWords (msgRegion m) (saltUpdate m draw) k (memoryView s)
      (memoryView (pass2Det (E0 (4*m+k)) chunk 0 s)) := by
  have h := pass2_memory (E0 (4*m+k)) chunk len s inv
  refine ⟨?_, h.2.2.2⟩
  intro p hp w hw
  rw [h.2.2.1 p hp w hw, atDraw p hp]
  rfl

theorem meaningTwo (m : Nat) (hm : m < 2048) (t1 : MachineState) (ws : List PairWord) (hlen : ws.length = 4096) :
  let s2 := Entry.runOpsC t1 p12OpsB
  let t2 := pass2Det4 m ws s2
  (∀ r : Reg, r ≠ .x5 → r ≠ .x11 → s2.getReg r = t1.getReg r) ∧
  (∀ r : Reg, r ≠ .x10 → t2.getReg r = s2.getReg r) ∧
  (∀ k (hk : k < 4), ∀ p (hp : p < 1024), ∀ w, msgR (E0 (4 * m + k) + 64 * p) w →
      memoryView t2 w = writeWindow (memoryView t1) (E0 (4 * m + k) + 64 * p + 30)
        (digestWords (ws[1024 * k + p]'(by omega))) w) ∧
  (∀ w < 2 ^ 33, (∀ k < 4, ∀ p < 1024, ¬ msgR (E0 (4 * m + k) + 64 * p) w) →
      memoryView t2 w = memoryView t1 w) := by
  have eb0 := e0_4m m 0 hm (by decide)
  have eb1 := e0_4m m 1 hm (by decide)
  have eb2 := e0_4m m 2 hm (by decide)
  have eb3 := e0_4m m 3 hm (by decide)
  let s2 := Entry.runOpsC t1 p12OpsB
  have mS2 : memoryView s2 = memoryView t1 := memoryView_congr rfl
  have s2K : ∀ r : Reg, r ≠ .x5 → r ≠ .x11 → s2.getReg r = t1.getReg r := by
    intro r h5 h11
    cases r <;> simp_all [s2, Entry.runOpsC, p12OpsB, execInstrBr, TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC]
  let p2a0 := (s2.setReg .x10 (wordAddress (E0 (4 * m) - 34))).setPC (cpc (p2Index 0))
  have p2i0 : Loop2 p2a0 (E0 (4 * m)) 0 := ⟨rfl, rfl, eb0.1, eb0.2.1, rfl, rfl⟩
  have p2m0 := pass2_memory (E0 (4 * m)) (ws.take 1024) (by simp [hlen]) p2a0 p2i0
  let p2t0 := pass2Det (E0 (4 * m)) (ws.take 1024) 0 p2a0
  let p2a1 := p2t0.setPC (cpc (p2Index 0))
  have p2i1 : Loop2 p2a1 (E0 (4 * m + 1)) 0 :=
      resetLoop2 (n := 4*m) p2m0.1 eb1.2.1
  have p2m1 := pass2_memory (E0 (4 * m + 1)) ((ws.drop 1024).take 1024) (by simp [hlen]) p2a1 p2i1
  let p2t1 := pass2Det (E0 (4 * m + 1)) ((ws.drop 1024).take 1024) 0 p2a1
  let p2a2 := p2t1.setPC (cpc (p2Index 0))
  have p2i2 : Loop2 p2a2 (E0 (4 * m + 2)) 0 :=
      resetLoop2 (n := 4*m+1) p2m1.1 eb2.2.1
  have p2m2 := pass2_memory (E0 (4 * m + 2)) ((ws.drop 2048).take 1024) (by simp [hlen]) p2a2 p2i2
  let p2t2 := pass2Det (E0 (4 * m + 2)) ((ws.drop 2048).take 1024) 0 p2a2
  let p2a3 := p2t2.setPC (cpc (p2Index 0))
  have p2i3 : Loop2 p2a3 (E0 (4 * m + 3)) 0 :=
      resetLoop2 (n := 4*m+2) p2m2.1 eb3.2.1
  have p2m3 := pass2_memory (E0 (4 * m + 3)) (ws.drop 3072) (by simp [hlen]) p2a3 p2i3
  let t2 := pass2Det4 m ws s2
  let draw (k p : Nat) := ws[1024*k+p]?.getD 0
  let last := pass2Det (E0 (4*m+3)) (ws.drop 3072) 0 p2a3
  have cell0 := saltChunk m 0 draw (ws.take 1024) (by simp [hlen]) p2a0 p2i0 (fun p hp => by
    have bound : p < ws.length := by omega
    simp only [draw, Nat.mul_zero, Nat.zero_add, List.getElem?_eq_getElem bound, Option.getD_some, List.getElem_take])
  have cell1 := saltChunk m 1 draw ((ws.drop 1024).take 1024) (by simp [hlen]) p2a1 p2i1 (fun p hp => by
    have bound : 1024*1+p < ws.length := by omega
    simp only [draw, List.getElem?_eq_getElem bound, Option.getD_some, List.getElem_take, List.getElem_drop,
      Nat.reduceMul, Nat.zero_add])
  have cell2 := saltChunk m 2 draw ((ws.drop 2048).take 1024) (by simp [hlen]) p2a2 p2i2 (fun p hp => by
    have bound : 1024*2+p < ws.length := by omega
    simp only [draw, List.getElem?_eq_getElem bound, Option.getD_some, List.getElem_take, List.getElem_drop,
      Nat.reduceMul, Nat.zero_add])
  have cell3 := saltChunk m 3 draw (ws.drop 3072) (by simp [hlen]) p2a3 p2i3 (fun p hp => by
    have bound : 1024*3+p < ws.length := by omega
    simp only [draw, List.getElem?_eq_getElem bound, Option.getD_some, List.getElem_take, List.getElem_drop,
      Nat.reduceMul, Nat.zero_add])
  have initial : memoryView p2a0 = memoryView t1 :=
    (viewPC _ _).trans ((viewReg s2 .x10 _).trans mS2)
  have h := fourTileWords (msgRegion m) (saltUpdate m draw) (memoryView t1) (memoryView p2t0)
    (memoryView p2t1) (memoryView p2t2) (memoryView last) (messageDomain m hm)
    (fun _ _ _ _ agree w hw => write_window_pt _ _ (agree w hw)) (tileSource cell0 initial)
    (tileSource cell1 (viewPC p2t0 _)) (tileSource cell2 (viewPC p2t1 _)) (tileSource cell3 (viewPC p2t2 _))
  have words : PrefixWords (msgRegion m) (saltUpdate m draw) 4 (memoryView t1) (memoryView t2) :=
    changeEnds h rfl (viewPC last (cpc 84025)).symm
  have keep (r : Reg) (h10 : r ≠ .x10) : t2.getReg r = s2.getReg r := by
    have first : p2a0.getReg r = s2.getReg r := by
      simp only [p2a0, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h10.symm]
    exact (regPC last (cpc 84025) r).trans ((p2m3.2.1 r h10).trans
      ((regPC p2t2 _ r).trans ((p2m2.2.1 r h10).trans
      ((regPC p2t1 _ r).trans ((p2m1.2.1 r h10).trans
      ((regPC p2t0 _ r).trans ((p2m0.2.1 r h10).trans first)))))))
  refine ⟨s2K, keep, ?_, words.outside⟩
  intro k hk p hp w hw
  simpa only [saltUpdate, draw, List.getElem?_eq_getElem (by omega : 1024*k+p<ws.length), Option.getD_some]
    using words.inside k hk p hp w hw

end CommitGolfCandidate.F64.BFirstPairs
