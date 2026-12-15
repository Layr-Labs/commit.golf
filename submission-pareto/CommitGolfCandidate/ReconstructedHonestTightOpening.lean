import CommitGolfCandidate.ReconstructedHonestRecordFlags
import CommitGolfCandidate.ReconstructedHonestRecordExecution
import CommitGolfCandidate.ReconstructedHonestCapTight

/-!
# Opening budget with tracked heap flags

The 128-record loop is charged exactly as in `HonestRecordIteration`, but the
induction additionally carries the heap-flag function, exactly as the proof-size
argument does.  At the cap entry at most 128 leaves are flagged, so the
occupancy-aware cap budget of `HonestCapTight` applies.
-/

namespace CommitGolfCandidate.Reconstruction.HonestTightOpening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp HonestRecordShapes HonestProtected
open HonestRecordMemory (context start)
open HonestRecordIteration (ExitPC ExitShape)
open HonestCapPrices (Budget)
open CommitBlocks (addr)

set_option maxRecDepth 32768
attribute [local irreducible] ArtifactEncoding.decode execute

theorem records (i : Fin 128) (s : MachineState) (pc0 : s.pc=addr 143) (ready : Holds context (start i.val) s)
    (f : Nat→Bool) (flags : HonestFlagState.Initial f s) (few : HonestSizeSchedule.population f 9 ≤ i.val) :
    Budget s true ((128-i.val)*1190+31714) := by
  suffices all : ∀ n (i : Fin 128), 128-i.val=n → ∀ s : MachineState, s.pc=addr 143 →
      Holds context (start i.val) s → ∀ f, HonestFlagState.Initial f s → HonestSizeSchedule.population f 9 ≤ i.val →
      Budget s true (n*1190+31714) from all _ i rfl s pc0 ready f flags few
  intro n
  induction n with
  | zero => intro i h; have := i.isLt; omega
  | succ n ih =>
    intro i h s pc ready f flags few
    have one := HonestRecordCost.record_path (n*1190+31714) s pc true (by
      intro t path
      obtain ⟨whereAt,state⟩ := HonestRecordIteration.record_step HonestRecordExecution.all_checked i s t true pc ready path
      obtain ⟨event,allowed,effect⟩ := HonestFlagCheck.record_marks HonestFlagCheck.all_checked i s t true pc ready path
      obtain ⟨g,next,bound⟩ := HonestFlagState.transfer f flags event allowed effect
      by_cases more : i.val+1<128
      · simp only [ExitPC,ExitShape,ite_eq_left more] at whereAt state
        exact ih ⟨i.val+1,more⟩ (show 128-(i.val+1)=n by omega) t whereAt state g next
          (show HonestSizeSchedule.population g 9 ≤ i.val+1 by omega)
      · simp only [ExitPC,ExitShape,ite_eq_right more] at whereAt state
        exact HonestCapPrices.mono (by omega)
          (HonestCapTight.run t whereAt state g next (by have := i.isLt; omega)))
    have total : 1190+(n*1190+31714)=(n+1)*1190+31714 := by omega
    rw [total] at one
    exact one

/-- Every supported ABI opening of a 128-position set costs at most 184,432 cycles. -/
theorem abi_budget (trap : HonestInputs.Trapdoor) (ps : Positions) (batch : ps.card=128) :
    Budget (HonestInputs.initial trap ps) true 184432 := by
  intro fuel r run
  obtain ⟨out,extended,less⟩ := HonestBudget.extend _ _ _ fuel 398 r run
  have front := HonestInputs.first_record trap ps (by omega) fuel
  rw [Nat.add_comm fuel 398,front.1,mem_support_bind_iff] at extended
  obtain ⟨next,inside,charge⟩ := extended
  rw [support_pure,Set.mem_singleton_iff] at charge
  obtain ⟨initial,none⟩ := HonestFlagState.init trap ps batch
  have rest := records ⟨0,by decide⟩ _ front.2.1 (HonestRecordMemory.first_shape trap ps batch) _ initial
    (Nat.le_of_eq none) fuel next inside
  rw [charge] at less
  change r.cycles≤398+next.cycles at less
  change next.cycles≤128*1190+31714 at rest
  omega

end CommitGolfCandidate.Reconstruction.HonestTightOpening
