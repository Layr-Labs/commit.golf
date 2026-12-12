import CommitGolfCandidate.F64BMemStep
import CommitGolfCandidate.F64BFirstPairs

namespace CommitGolfCandidate.F64.BBottom
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.RV64.C3Leaves (memoryView_congr)
open CommitGolfCandidate (read_buffer_memory_congr read_buffer_slice initial_input_byte inputByte aligned_byte)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

theorem macroStep_regs (o : Oracle) (m : Nat) (hm : m < 2048) (s : MachineState) (inv : LoopRegsB s m)
    (ws : List PairWord) (hlen : ws.length = 4096) :
    LoopRegsB (macroStep o m s ws) (m + 1) ∧
    (macroStep o m s ws).getReg .x5 = 0 ∧ (macroStep o m s ws).getReg .x11 = 64 ∧
    (macroStep o m s ws).getReg .x13 = 0 := by
  let u := BFirstPairs.leafBlockDet o m s ws
  have lf := BFirstPairs.leafBlockDet_facts o m hm s ws hlen inv.x10 inv.x20
  have ps := postStep_spec o m hm (trivialLeaves u m) u lf.1 lf.2.1
    ((lf.2.2.2.2.2.1 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x8)
    ((lf.2.2.2.2.2.1 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x9)
    lf.2.2.2.2.1
    ((lf.2.2.2.2.2.1 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x17)
    lf.2.2.1 lf.2.2.2.1
    ((lf.2.2.2.2.2.1 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x21)
    ((lf.2.2.2.2.2.1 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x22)
    ((lf.2.2.2.2.2.1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x27)
    (trivialLeaves_ok u m)
  exact ⟨ps.2.1, ps.2.2.1, ps.2.2.2.1, ps.2.2.2.2.1⟩

private theorem memInv_step (o : Oracle) (msg : Message) (w : List (List PairWord)) (gw : GoodDraws w)
    (m : Nat) (hm : m < 2048) (s : MachineState) (inv : MemInv o msg w m s) :
    let ws := w[m]'(by have := gw.1; omega)
    MemInv o msg w (m + 1) (macroStep o m s ws) := by
  intro ws
  have bound : m < w.length := by rw [gw.1]; exact hm
  have len : ws.length=4096 := gw.2 _ (List.getElem_mem bound)
  exact memInv_step_from o msg w gw m hm s inv (BFirstPairs.leafBlockDet o m s ws) len
    (BFirstPairs.leafBlockDet_facts o m hm s ws len inv.regs.x10 inv.regs.x20)

theorem memInv_all (o : Oracle) (msg : Message) (w : List (List PairWord)) (gw : GoodDraws w) :
    ∀ m ≤ 2048, MemInv o msg w m (macroStates o 0 (setupState msg) (w.take m)) := by
  intro m
  induction m with
  | zero => intro _; simpa [macroStates] using memInv_zero o msg w
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have htake : w.take (m + 1) = w.take m ++ [w[m]'(by have := gw.1; omega)] := by
      rw [List.take_succ, List.getElem?_eq_getElem (by have := gw.1; omega), Option.toList_some]
    rw [htake, macroStates_append, show 0 + (w.take m).length = m by rw [List.length_take, gw.1]; omega]
    simpa [macroStates] using memInv_step o msg w gw m (by omega) _ hprev

end CommitGolfCandidate.F64.BBottom
