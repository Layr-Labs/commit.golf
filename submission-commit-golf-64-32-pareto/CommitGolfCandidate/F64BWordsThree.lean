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

theorem meaningThree (o : Oracle) (m : Nat) (hm : m < 2048) (t2 : MachineState) :
  let s3 := Entry.runOpsC t2 p23OpsB
  let P := fun x => o.permutation x
  let u := pass3Det4 P m s3
  (∀ r : Reg, r ≠ .x5 → r ≠ .x11 → r ≠ .x13 → s3.getReg r = t2.getReg r) ∧
  (∀ r : Reg, r ≠ .x10 → r ≠ .x12 → u.getReg r = s3.getReg r) ∧
  (∀ k < 4, ∀ p < 1024, ∀ w, pairR (E0 (4 * m + k) + 64 * p) (D0 (4 * m + k) + 50 * p) w →
      memoryView u w = p3Mem P (memoryView t2) (E0 (4 * m + k) + 64 * p) (D0 (4 * m + k) + 50 * p) w) ∧
  (∀ w < 2 ^ 33, (∀ k < 4, ∀ p < 1024, ¬ pairR (E0 (4 * m + k) + 64 * p) (D0 (4 * m + k) + 50 * p) w) →
      memoryView u w = memoryView t2 w) ∧
  u.getReg .x5 = 0 ∧ u.getReg .x12 = wordAddress (D0 (4*(m+1))-25) := by
  let s3 := Entry.runOpsC t2 p23OpsB
  have setupK (r : Reg) (h5 : r ≠ .x5) (h11 : r ≠ .x11) (h13 : r ≠ .x13) : s3.getReg r = t2.getReg r := by
    cases r <;> simp_all [s3, Entry.runOpsC, p23OpsB, execInstrBr, TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC]
  let P := fun x => o.permutation x
  let u := pass3Det4 P m s3
  let initial := ((s3.setReg .x10 (wordAddress (E0 (4*m)-32))).setReg .x12 (wordAddress (D0 (4*m)-25))).setPC (cpc (p3Index 0))
  let step (k : Nat) (st : MachineState) :=
    (pass3Det P (E0 (4*m+k)) (D0 (4*m+k)) 1024 0 st).setPC (cpc (p3Index 0))
  let ready (k : Nat) (st : MachineState) := Loop3 st (E0 (4*m+k)) (D0 (4*m+k)) 0 ∧
    ∀ r : Reg, r ≠ .x10 → r ≠ .x12 → st.getReg r = s3.getReg r
  let upd : Updates := fun k p M => p3Mem P M (E0 (4*m+k)+64*p) (D0 (4*m+k)+50*p)
  have start : ready 0 initial := by
    constructor
    · refine ⟨rfl, rfl, rfl, by unfold E0; omega, by unfold D0 replyW; omega, by unfold E0; omega, by unfold D0 replyW; omega, rfl, rfl, rfl⟩
    · intro r h10 h12
      simp only [initial, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h10.symm, MachineState.getReg_setReg_ne _ _ _ _ h12.symm]
  have advance (k : Nat) (hk : k<4) (st : MachineState) (inv : ready k st) :
      ready (k+1) (step k st) ∧ TileWords (replyRegion m) upd k (memoryView st) (memoryView (step k st)) := by
    let t := pass3Det P (E0 (4*m+k)) (D0 (4*m+k)) 1024 0 st
    have h := pass3_memory P (E0 (4*m+k)) (D0 (4*m+k)) st inv.1 (block_sep (4*m+k) (by omega))
    have tile : TileWords (replyRegion m) upd k (memoryView st) (memoryView t) := ⟨h.2.2.1, h.2.2.2⟩
    have mv : memoryView t = memoryView (step k st) := (viewPC t (cpc (p3Index 0))).symm
    refine ⟨⟨resetLoop3 (n:=4*m+k) h.1 (by unfold E0; omega) (by unfold D0 replyW; omega), ?_⟩, mv ▸ tile⟩
    intro r h10 h12
    exact (regPC t _ r).trans ((h.2.1 r h10 h12).trans (inv.2 r h10 h12))
  let last := chunkState step initial 4
  have finish : u = last.setPC (cpc 116796) := by
    rfl
  obtain ⟨inv4, cells⟩ := chunkSummary (f:=upd) step initial ready start (replyDomain m hm)
    (fun k p M N h => p3_mem_local P M N _ _ h) advance 4 le_rfl
  have firstView : memoryView initial = memoryView t2 := by
    apply TwoPermutationPrototype.RV64.C3Leaves.memoryView_congr
    rfl
  have finalView : memoryView last = memoryView u :=
    (viewPC last (cpc 116796)).symm.trans (congrArg memoryView finish).symm
  have words := changeEnds cells firstView finalView
  have get (r : Reg) : u.getReg r = last.getReg r :=
    (congrArg (fun st : MachineState => st.getReg r) finish).trans (regPC last _ r)
  have keep (r : Reg) (h10 : r ≠ .x10) (h12 : r ≠ .x12) :=
    (get r).trans (inv4.2 r h10 h12)
  have target : u.getReg .x12 = wordAddress (D0 (4*(m+1))-25) :=
    (get .x12).trans (inv4.1.target.trans (congrArg wordAddress (by unfold D0; omega)))
  exact ⟨setupK, keep, words.inside, words.outside, (get .x5).trans inv4.1.selector, target⟩

end CommitGolfCandidate.F64.BFirstPairs
