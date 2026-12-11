import CommitGolfCandidate.F64BLeafTiles

namespace CommitGolfCandidate.F64.BFirstPairs
open CommitGolf RiscvZkvm.Rv64 TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
set_option Elab.async false

def LeafPost (o : Oracle) (m : Nat) (s : MachineState) (ws : List PairWord) (hlen : ws.length=4096)
    (u : MachineState) : Prop :=
    u.pc = cpc 116796 ∧
    u.getReg .x5 = 0 ∧
    u.getReg .x18 = wordAddress (E0 (4 * m)) ∧
    u.getReg .x20 = wordAddress (D0 (4 * m) - 25) ∧
    u.getReg .x12 = wordAddress (D0 (4 * (m + 1)) - 25) ∧
    (∀ r : Reg, r ≠ .x5 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x18 → u.getReg r = s.getReg r) ∧
    (∀ k (hk : k < 4), ∀ p (hp : p < 1024), ∀ w,
      pairR (E0 (4 * m + k) + 64 * p) (D0 (4 * m + k) + 50 * p) w →
      memoryView u w = pairMem o.compression (fun x => o.permutation x)
        (E0 (4 * m + k) + 64 * p) (D0 (4 * m + k) + 50 * p) (ws[1024 * k + p]'(by omega)) (memoryView s) w) ∧
    (∀ w < 2 ^ 33, (∀ k < 4, ∀ p < 1024, ¬ pairR (E0 (4 * m + k) + 64 * p) (D0 (4 * m + k) + 50 * p) w) →
      memoryView u w = memoryView s w)

end CommitGolfCandidate.F64.BFirstPairs
