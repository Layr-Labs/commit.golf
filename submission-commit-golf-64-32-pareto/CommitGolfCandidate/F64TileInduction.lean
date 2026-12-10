import CommitGolfCandidate.F64TileMemory
import CommitGolfCandidate.F64Unroll

namespace CommitGolfCandidate.F64.BFirstPairs
open CommitGolf RiscvZkvm.Rv64 TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
set_option Elab.async false
set_option autoImplicit false

private theorem extendWords {r : Regions} {f : Updates} (dom : TileDomain r)
    (loc : ∀ k p M N, AgreeOn (r k p) M N → AgreeOn (r k p) (f k p M) (f k p N))
    {n : Nat} (hn : n < 4) {a u v : Memory} (prefixWords : PrefixWords r f n a u)
    (tile : TileWords r f n u v) : PrefixWords r f (n+1) a v := by
  constructor
  · intro k hk p hp w hw
    by_cases current : k = n
    · subst k
      refine (tile.inside p hp w hw).trans (loc n p u a ?_ w hw)
      intro z hz
      refine prefixWords.outside z (dom.bound n hn p hp z hz) ?_
      intro j hj q hq h
      have eq := dom.unique j (by omega) n hn q hq p hp z h hz
      omega
    · refine (tile.outside w (dom.bound k (by omega) p hp w hw) ?_).trans (prefixWords.inside k (by omega) p hp w hw)
      intro q hq h
      exact current (dom.unique k (by omega) n hn p hp q hq w hw h)
  · intro w hw out
    exact (tile.outside w hw (out n (Nat.lt_succ_self _))).trans
      (prefixWords.outside w hw (fun j hj => out j (by omega)))

theorem chunkSummary {r : Regions} {f : Updates}
    (step : Nat → MachineState → MachineState) (initial : MachineState)
    (inv : Nat → MachineState → Prop) (start : inv 0 initial) (dom : TileDomain r)
    (loc : ∀ k p M N, AgreeOn (r k p) M N → AgreeOn (r k p) (f k p M) (f k p N))
    (advance : ∀ k < 4, ∀ s, inv k s →
      inv (k+1) (step k s) ∧ TileWords r f k (memoryView s) (memoryView (step k s))) :
    ∀ n, n ≤ 4 → inv n (chunkState step initial n) ∧
      PrefixWords r f n (memoryView initial) (memoryView (chunkState step initial n)) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨start, fun j hj => (Nat.not_lt_zero j hj).elim, fun _ _ _ => rfl⟩
  | succ n ih =>
    intro le
    obtain ⟨ready, words⟩ := ih (by omega)
    obtain ⟨endReady, one⟩ := advance n (by omega) _ ready
    exact ⟨endReady, extendWords dom loc (by omega) words one⟩

theorem overwritePC (s : MachineState) (a b : Word) : (s.setPC a).setPC b = s.setPC b := rfl

end CommitGolfCandidate.F64.BFirstPairs
