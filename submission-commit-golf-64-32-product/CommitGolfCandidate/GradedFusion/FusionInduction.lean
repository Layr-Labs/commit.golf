import CommitGolfCandidate.GradedFusion.WarmReturn
import CommitGolfCandidate.GradedFusion.FusionDonor
import CommitGolfCandidate.GradedFusion.FusionPass
import CommitGolfCandidate.F64BBottomState
import CommitGolfCandidate.C3PTranscript

namespace GradedFusion.Loop
open CommitGolfCandidate.F64 CommitGolfCandidate.F64.BBottom
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.RV64.C3Leaves (memoryView_congr)
open CommitGolfCandidate (read_buffer_memory_congr read_buffer_slice initial_input_byte inputByte aligned_byte)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 230000
set_option pp.maxSteps 900
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

attribute [local irreducible] List.range List.mapM

def remSteps (rem : Nat) : Nat := 131730 * rem - 1 + (if rem=2048 then 28 else 0)
def remCycles (rem : Nat) : Nat := 614162 * rem - 1 + (if rem=2048 then 28 else 0)

private theorem drawSucc {α : Type} (f : ProbComp α) (n : Nat) :
    (List.range (n+1)).mapM (fun _ => f) =
      (do let x ← f; let xs ← (List.range n).mapM (fun _ => f); pure (x :: xs)) := by
  rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map] <;> rfl

theorem macro_loop_run (o : Oracle)
    (one : ∀ (m : Nat) (hm : m < 2048) (s : MachineState) (inv : LoopRegsB s m) (ready : Carry.Ready m s) (saved : Restored m s) (fuel : Nat),
    let latchSteps := if m + 1 = 2048 then 2 else 3
    o.run (execute trialCommit (((106503+startExtra m) + (Carry.cost m + (25220 + latchSteps))) + fuel) (atBlock m s) true) =
      ((List.range 4096).mapM (fun _ => ($ᵗ PairWord : ProbComp PairWord)) >>= fun ws =>
        (fun p : Execution × Nat => (p.1.charge ((532487+startExtra m) + (Carry.cost m + (81668 + latchSteps))) 40832, 40832 + p.2)) <$>
          o.run (execute trialCommit fuel (atBlock (m+1) (macroStep o m s ws)) true)))
    (next : ∀ m (hm : m<2048) s, LoopRegsB s m → ∀ ws : List PairWord, ws.length=4096 →
      LoopRegsB (macroStep o m s ws) (m+1)) :
    ∀ rem m (hm : m + rem = 2048) (hpos : 0 < rem) (s : MachineState) (inv : LoopRegsB s m) (ready : Carry.Ready m s) (saved : Restored m s) (fuel : Nat),
      o.run (execute trialCommit (remSteps rem + fuel) (atBlock m s) true) =
        ((List.range rem).mapM (fun _ => (List.range 4096).mapM fun _ => ($ᵗ PairWord : ProbComp PairWord)) >>= fun wss =>
          (fun p : Execution × Nat => (p.1.charge (remCycles rem) (40832 * rem), 40832 * rem + p.2)) <$>
            o.run (execute trialCommit fuel (macroStates o m s wss) true)) := by
  intro rem
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem ih =>
    intro m hm _ s inv ready saved fuel
    by_cases hrem : rem = 0
    · subst hrem
      have hmEq : m + 1 = 2048 := by omega
      have step := one m (by omega) s inv ready saved fuel
      simp only [hmEq, ite_true] at step
      rw [show remSteps 1 + fuel = ((106503+startExtra m) + (Carry.cost m + (25220 + 2))) + fuel by unfold remSteps Carry.cost startExtra; split_ifs <;> omega, step]
      rw [drawSucc ((List.range 4096).mapM (fun _ => ($ᵗ PairWord : ProbComp PairWord))) 0, List.range_zero, List.mapM_nil]
      simp only [bind_assoc, pure_bind]
      apply bind_congr; intro ws
      have hne : m≠0 := by omega
      simp [macroStates, remCycles, Carry.cost, startExtra, atBlock, hne, hmEq]
    · have hmNe : m + 1 ≠ 2048 := by omega
      have hst : remSteps (rem + 1) + fuel = ((106503+startExtra m) + (Carry.cost m + (25220 + 3))) + (remSteps rem + fuel) := by
        unfold remSteps Carry.cost startExtra; split_ifs <;> omega
      have step := one m (by omega) s inv ready saved (remSteps rem + fuel)
      simp only [hmNe, ite_false] at step
      rw [hst, step, drawSucc ((List.range 4096).mapM (fun _ => ($ᵗ PairWord : ProbComp PairWord))) rem]
      simp only [bind_assoc, pure_bind]
      apply bind_congr_of_forall_mem_support; intro ws hws
      have hlen : ws.length = 4096 := by
        have := TwoPermutationPrototype.PackedOpening.mapM_support _ _ ws hws; simpa using this.1
      have invNext := next m (by omega) s inv ws hlen
      rw [ih (m + 1) (by omega) (by omega) (macroStep o m s ws) invNext
        (postFacts o m (by omega) s inv ws hlen).1 (fun _ => (macroStep_regs o m (by omega) s inv ws hlen).2) fuel, map_bind]
      apply bind_congr; intro rest
      simp only [pure_bind, Functor.map_map, macroStates]
      congr 1
      funext ⟨⟨ex, st, cycles, calls⟩, n⟩
      simp only [Function.comp_def, Execution.charge, Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]
      unfold remCycles Carry.cost startExtra
      split_ifs <;> omega

end GradedFusion.Loop
