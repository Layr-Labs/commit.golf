import CommitGolfCandidate.Stage3cLeafEntry
import CommitGolfCandidate.Stage3cInitial
import CommitGolfCandidate.Stage3cLeafLoop
import CommitGolfCandidate.Stage3cLiftDraws

namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolfCandidate.Late (PairCoins lift_draws)
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

/-- The pair draws as the machine makes them. -/
def rawTape : ProbComp (List PairCoins) :=
  (List.range (LENGTH/2)).mapM fun _ => ($ᵗ PairCoins : ProbComp PairCoins)

/-- The coin tape the rest of the commit sees: the offset draw, then the pair draws with
their tags written over their middle doublewords. -/
def coinTape : ProbComp (List PairCoins) := do
  let g ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
  let raw ← rawTape
  return taggedFrom g 0 raw

attribute [local irreducible] List.range

theorem raw_length (ws : List PairCoins) (member : ws ∈ support rawTape) : ws.length = pairCount := by
  have lengthMap {α β : Type} (xs : List α) (f : α → ProbComp β) (ys : List β)
      (reach : ys ∈ support (xs.mapM f)) : ys.length = xs.length := by
    induction xs generalizing ys with
    | nil => simpa using reach
    | cons x xs ih =>
      simp only [List.mapM_cons, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reach
      obtain ⟨b,_,tail,mem,rfl⟩ := reach
      simp only [List.length_cons, ih _ mem]
  unfold rawTape at member
  exact (lengthMap (List.range (LENGTH/2)) (fun _ => ($ᵗ PairCoins : ProbComp PairCoins)) ws member).trans List.length_range

theorem words_length (ws : List PairCoins) (member : ws ∈ support coinTape) : ws.length = pairCount := by
  unfold coinTape at member
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at member
  obtain ⟨g,_,raw,mem,rfl⟩ := member
  rw [tagged_length]
  exact raw_length raw mem

def leavesDone (o : Oracle) (m : Message) (ws : List PairCoins) :=
  leafFold o.compression LENGTH 0 (prepareLeaves (sampled m ws))

theorem ready_contents (m : Message) (H : Compression) (ws : List PairCoins) (len : ws.length=pairCount) :
    LeafContents H m (wordTape ws) 0 (prepareLeaves (sampled m ws)) := by
  have mem (q : MachineState) : (prepareLeaves q).mem=q.mem := rfl
  exact contents_congr (mem _) (sampled_contents m H ws len)

theorem leaves_done_contents (o : Oracle) (m : Message) (ws : List PairCoins) (len : ws.length=pairCount) :
    LeafContents o.compression m (wordTape ws) LENGTH (leavesDone o m ws) := by
  simpa only [Nat.zero_add,leavesDone] using leaf_fold_contents o.compression m (wordTape ws) LENGTH 0 _
    (initial_leaf _ (leaf_initial m ws len)) (ready_contents m o.compression ws len) (le_of_eq (Nat.zero_add LENGTH))

theorem leaves_done_regs (o : Oracle) (m : Message) (ws : List PairCoins) (len : ws.length=pairCount) :
    AtLeaf (leavesDone o m ws) LENGTH := by
  simpa only [Nat.zero_add,leavesDone] using leaf_fold_registers o.compression LENGTH 0 _
    (initial_leaf _ (leaf_initial m ws len)) (le_of_eq (Nat.zero_add LENGTH))

attribute [local irreducible] execute leafFold
private theorem leaves_body (o : Oracle) (m : Message) (ws : List PairCoins) (len : ws.length=pairCount) (fuel : Nat) :
    o.run (do let r ← execute commitImage ((fuel+leafSteps 0 LENGTH)+15) (sampled m ws) true
              return r.charge 75522066 0) =
      (do let (out,n)←o.run (execute commitImage fuel (leavesDone o m ws) true)
          return (out.charge 748707872 67108864,67108864+n)) := by
  have price : leafCycles 0 LENGTH=673185791 := by decide
  rw [leaf_entry_run _ (sampled_pc m ws len),bind_assoc]
  simp only [pure_bind,oracle_run_bind,oracle_run_pure]
  rw [leaf_fold_run o LENGTH 0 _ (initial_leaf _ (leaf_initial m ws len)) (by omega),price]
  simp only [bind_assoc,pure_bind,Nat.add_zero,Execution.charge,←Nat.add_assoc]
  rfl

theorem run_through_leaves (o : Oracle) (m : Message) (fuel : Nat) :
    o.run (execute commitImage (fuel+237002783) (start m) true)=
      (do let ws←coinTape;let (out,n)←o.run (execute commitImage fuel (leavesDone o m ws) true)
          return (out.charge 748707872 67108864,67108864+n)) := by
  have steps : leafSteps 0 LENGTH=203423743 := by decide
  rw [show fuel+237002783=((fuel+leafSteps 0 LENGTH)+15)+33579025 by omega,commit_sampling,
    show Late.drawOffset = liftM ($ᵗ BitVec 64 : ProbComp (BitVec 64)) from rfl,oracle_run_coins_bind]
  unfold coinTape
  simp only [bind_assoc,pure_bind]
  apply bind_congr; intro g
  rw [draws,show draw40=Late.drawPair by rfl,lift_draws,oracle_run_coins_bind]
  apply bind_congr_of_forall_mem_support
  intro raw mem
  have len := raw_length raw mem
  obtain ⟨w,rest,rfl⟩ : ∃ w rest, raw = w :: rest := by
    cases raw with
    | nil => simp at len; exact absurd len (by decide)
    | cons w rest => exact ⟨w,rest,rfl⟩
  rw [sampled_eq]
  exact leaves_body o m _ ((tagged_length g 0 _).trans len) fuel
end CommitGolfCandidate.Chained.BinaryMachine
