import CommitGolfCandidate.F64Unroll
import CommitGolfCandidate.F64TileInduction
import CommitGolfCandidate.F64LeafCursors
import CommitGolfCandidate.F64BLeafTiles

namespace CommitGolfCandidate.F64.BFirstPairs
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.RV64.C3Leaves (address_up address_down addi_mem addi_pc word_access memoryView_congr)
open Relocate (Plain Listed move)
open PairedLeaf
open BLeaf (pat1 stream1 listedOld1 pass1 pat2 stream2 listedOld2 pass2 pat3 stream3 listedOld3 pass3)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 230000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode pass1Det pass2Det pass3Det
set_option pp.maxSteps 950

theorem meaningOne (o : Oracle) (m : Nat) (hm : m < 2048) (s : MachineState) (hx10 : s.getReg .x10 = wordAddress (E0 (4*m))) :
  let s1 := Entry.runOpsC s prologueOpsB
  let t1 := pass1Det4 o.compression m s1
  (∀ r : Reg, r ≠ .x5 → r ≠ .x11 → r ≠ .x13 → r ≠ .x18 → s1.getReg r = s.getReg r) ∧
  (s1.getReg .x18 = wordAddress (E0 (4 * m))) ∧
  (∀ r : Reg, r ≠ .x10 → r ≠ .x12 → t1.getReg r = s1.getReg r) ∧
  (∀ k < 4, ∀ p < 1024, ∀ w, msgR (E0 (4 * m + k) + 64 * p) w →
      memoryView t1 w = p1Mem o.compression (memoryView s) (E0 (4 * m + k) + 64 * p) w) ∧
  (∀ w < 2 ^ 33, (∀ k < 4, ∀ p < 1024, ¬ msgR (E0 (4 * m + k) + 64 * p) w) →
      memoryView t1 w = memoryView s w) := by
  let s1 := Entry.runOpsC s prologueOpsB
  have setupK (r : Reg) (h5 : r ≠ .x5) (h11 : r ≠ .x11) (h13 : r ≠ .x13) (h18 : r ≠ .x18) : s1.getReg r = s.getReg r := by
    cases r <;> simp_all [s1, Entry.runOpsC, prologueOpsB, execInstrBr, TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC]
  have x18 : s1.getReg .x18 = wordAddress (E0 (4*m)) := by
    change s.getReg .x10 + signExtend12 0 = _
    rw [show signExtend12 0 = 0#64 by rfl, BitVec.add_zero, hx10]
  let t1 := pass1Det4 o.compression m s1
  let initial := (s1.setReg .x10 (wordAddress (E0 (4*m)-32))).setPC (cpc (p1Index 0))
  let step (k : Nat) (st : MachineState) :=
    (pass1Det o.compression (E0 (4*m+k)) 1024 0 st).setPC (cpc (p1Index 0))
  let ready (k : Nat) (st : MachineState) := Loop1 st (E0 (4*m+k)) 0 ∧
    ∀ r : Reg, r ≠ .x10 → r ≠ .x12 → st.getReg r = s1.getReg r
  let upd : Updates := fun k p M => p1Mem o.compression M (E0 (4*m+k)+64*p)
  have start : ready 0 initial := by
    constructor
    · refine ⟨rfl, rfl, by unfold E0; omega, by unfold E0; omega, rfl, rfl, rfl⟩
    · intro r h10 h12
      simp only [initial, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h10.symm]
  have advance (k : Nat) (hk : k<4) (st : MachineState) (inv : ready k st) :
      ready (k+1) (step k st) ∧ TileWords (msgRegion m) upd k (memoryView st) (memoryView (step k st)) := by
    let t := pass1Det o.compression (E0 (4*m+k)) 1024 0 st
    have h := pass1_memory o.compression (E0 (4*m+k)) st inv.1
    have tile : TileWords (msgRegion m) upd k (memoryView st) (memoryView t) := ⟨h.2.2.1, h.2.2.2⟩
    have mv : memoryView t = memoryView (step k st) := (viewPC t (cpc (p1Index 0))).symm
    refine ⟨⟨resetLoop1 (n:=4*m+k) h.1 (by unfold E0; omega), ?_⟩, mv ▸ tile⟩
    intro r h10 h12
    exact (regPC t _ r).trans ((h.2.1 r h10 h12).trans (inv.2 r h10 h12))
  let last := chunkState step initial 4
  have finish : t1 = last.setPC (cpc 75831) := by
    rfl
  obtain ⟨inv4, cells⟩ := chunkSummary (f:=upd) step initial ready start (messageDomain m hm)
    (fun k p M N h => p1_mem_local o.compression M N _ h) advance 4 le_rfl
  have firstView : memoryView initial = memoryView s := by
    apply TwoPermutationPrototype.RV64.C3Leaves.memoryView_congr
    rfl
  have finalView : memoryView last = memoryView t1 :=
    (viewPC last (cpc 75831)).symm.trans (congrArg memoryView finish).symm
  have words := changeEnds cells firstView finalView
  have get (r : Reg) : t1.getReg r = last.getReg r :=
    (congrArg (fun st : MachineState => st.getReg r) finish).trans (regPC last _ r)
  have keep (r : Reg) (h10 : r ≠ .x10) (h12 : r ≠ .x12) :=
    (get r).trans (inv4.2 r h10 h12)
  exact ⟨setupK, x18, keep, words.inside, words.outside⟩

end CommitGolfCandidate.F64.BFirstPairs
