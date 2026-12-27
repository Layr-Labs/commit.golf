import CommitGolfCandidate.Stage3cRngInvariant

namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

def applyPairs : Nat → MachineState → List Draw40 → MachineState
  | _, s, [] => s
  | p, s, w::ws => applyPairs (p+1) (nextPair p s w) ws

/-- The tagged words: pair `p`'s middle doubleword replaced by its tag. -/
def taggedFrom (g : BitVec 64) : Nat → List Draw40 → List Draw40
  | _, [] => []
  | p, w::ws => tagged40 g p w :: taggedFrom g (p+1) ws

theorem tagged_length (g : BitVec 64) (p : Nat) (ws : List Draw40) : (taggedFrom g p ws).length = ws.length := by
  induction ws generalizing p with
  | nil => rfl
  | cons w ws ih => simp [taggedFrom, ih]

theorem tagged_get (g : BitVec 64) (p : Nat) (ws : List Draw40) (k : Nat) (hk : k < ws.length) :
    (taggedFrom g p ws)[k]?.getD 0 = tagged40 g (p+k) (ws[k]?.getD 0) := by
  induction ws generalizing p k with
  | nil => simp at hk
  | cons w ws ih =>
    cases k with
    | zero => simp [taggedFrom]
    | succ k =>
      simp only [taggedFrom, List.getElem?_cons_succ]
      rw [ih (p+1) k (by simp at hk; omega), show p+1+k = p+(k+1) by omega]

def samplingSteps (p count : Nat) := 4*count + 3*((p+count)/1024-p/1024)-(if p<pairCount ∧ p+count=pairCount then 1 else 0)
def samplingCycles (p count : Nat) := 9*count + 3*((p+count)/1024-p/1024)-(if p<pairCount ∧ p+count=pairCount then 1 else 0)

/-- Execute the tiled loop with one independent 320-bit draw at each pair.
Fuel and cycle charges include both control instructions at each tile boundary. -/
theorem execute_pairs (ordinals : List Nat) (p : Nat) (s : MachineState) {g : BitVec 64}
    (a : AtPair s p g) (enough : p + ordinals.length ≤ pairCount) (fuel : Nat) :
    execute commitImage (fuel+samplingSteps p ordinals.length) s true =
      (do let words ← ordinals.mapM fun _ => draw40
          let r ← execute commitImage fuel (applyPairs p s (taggedFrom g p words)) true
          return r.charge (samplingCycles p ordinals.length) 0) := by
  induction ordinals generalizing p s with
  | nil => simp [samplingSteps, samplingCycles, applyPairs, taggedFrom, Execution.charge]
  | cons _ os ih =>
    have hi : p < pairCount := by simp only [List.length_cons] at enough; omega
    have enough' : p+1+os.length ≤ pairCount := by simp only [List.length_cons] at enough; omega
    have steps : fuel + samplingSteps p (os.length+1) =
        fuel + samplingSteps (p+1) os.length + pairSteps p := by
      unfold samplingSteps pairSteps extra pairCount at *
      split_ifs <;> omega
    have price : samplingCycles p (os.length+1) = pairCycles p + samplingCycles (p+1) os.length := by
      unfold samplingCycles pairCycles extra pairCount at *
      split_ifs <;> omega
    simp only [List.mapM_cons, List.length_cons, steps, execute_one_pair a hi,
      bind_assoc, pure_bind, applyPairs, taggedFrom]
    apply bind_congr
    intro w
    rw [ih (p+1) (nextPair p s (tagged40 g p w)) (next_pair_invariant a hi _) enough']
    simp only [bind_assoc, pure_bind, price, Execution.charge, Nat.add_assoc, Nat.zero_add]

theorem apply_pairs_invariant (ws : List Draw40) (p : Nat) (s : MachineState) {g : BitVec 64}
    (a : AtPair s p g) (enough : p+ws.length ≤ pairCount) :
    AtPair (applyPairs p s ws) (p+ws.length) g := by
  induction ws generalizing p s with
  | nil => simpa [applyPairs] using a
  | cons w ws ih =>
    simp only [List.length_cons] at enough ⊢
    simpa only [applyPairs, show p+1+ws.length = p+(ws.length+1) by omega] using
      ih (p+1) _ (next_pair_invariant a (by omega) w) (by omega)

end CommitGolfCandidate.Chained.BinaryMachine
