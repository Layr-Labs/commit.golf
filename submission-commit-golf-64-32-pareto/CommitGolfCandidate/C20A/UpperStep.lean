import CommitGolfCandidate.C20A.Layer

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

attribute [local irreducible] rd put

theorem childAddr {n i : Nat} (hn : n ≤ 131072) (hi : i < n) (j : Nat) (hj : j ≤ 64) :
    (childF n j).val 0 i = nodeAt (2*(n+i)) + j := by
  simp only [childF,F.val,F.raw,nodeAt,modulus];omega
theorem highAddr {n i : Nat} (hn : n ≤ 131072) (hi : i < n) (j : Nat) (hj : j ≤ 32) :
    (highF n j).val 0 i = nodeAt (n+i)+j := by
  simp only [highF,F.val,F.raw,nodeAt,modulus];omega

theorem softMap {n i : Nat} (b : Ctx) (msg : MessageAt) (tree : Tree)
    (bound : n ≤ 131072) (hi : i < n)
    (value : tree (n+i) = pairHash b tree (n+i)) :
    Maps b 0 i (softOps n) (Layer b msg tree n i) (Layer b msg tree n (i+1)) := by
  intro d p
  obtain ⟨l,r⟩ := p.kids bound hi
  have v := softHash b tree d.m (n+i) _ l r
  have e : (play b 0 i d (softOps n)).m = hashAt b d.m (nodeAt (2*(n+i))) (nodeAt (n+i)) := by
    simp only [softOps,play,List.foldl_cons,List.foldl_nil,tick,
      childAddr bound hi 0 (by decide),highAddr bound hi 0 (by decide),add_zero]
    rfl
  rw [e]
  exact p.update bound hi ⟨(hashRead b d.m _ _).trans (v.trans value.symm),
    hashFrame b d.m (nodeAt (2*(n+i))) (nodeAt (n+i))⟩

theorem flatSoftMap {n r : Nat} (b : Ctx) (msg : MessageAt) (tree : Tree)
    (bound : n ≤ 131072) (hr : r < n)
    (value : tree (n + r) = pairHash b tree (n + r)) :
    Maps b 0 0 [.hash (con (8589934592 + 64 * (n + r))) (con (8589934592 + 32 * (n + r)))]
      (Layer b msg tree n r) (Layer b msg tree n (r + 1)) := by
  intro d p
  obtain ⟨l, r'⟩ := p.kids bound hr
  have v := softHash b tree d.m (n + r) _ l r'
  have e : (play b 0 0 d [.hash (con (8589934592 + 64 * (n + r))) (con (8589934592 + 32 * (n + r)))]).m =
      hashAt b d.m (nodeAt (2 * (n + r))) (nodeAt (n + r)) := by
    simp only [play, List.foldl_cons, List.foldl_nil, tick,
      val_con (n := 8589934592 + 64 * (n + r)) (by unfold modulus; omega),
      val_con (n := 8589934592 + 32 * (n + r)) (by unfold modulus; omega)]
    rw [show (8589934592 + 64 * (n + r)) = nodeAt (2 * (n + r)) by unfold nodeAt; omega,
        show (8589934592 + 32 * (n + r)) = nodeAt (n + r) by unfold nodeAt; omega]
    rfl
  rw [e]
  exact p.update bound hr ⟨(hashRead b d.m _ _).trans (v.trans value.symm),
    hashFrame b d.m (nodeAt (2 * (n + r))) (nodeAt (n + r))⟩

theorem flatBatchMap {n : Nat} (b : Ctx) (msg : MessageAt) (tree : Tree)
    (bound : n ≤ 131072) (h : ∀ r, r < n → tree (n + r) = pairHash b tree (n + r)) :
    ∀ k, k ≤ n → Maps b 0 0 (flatOps n k) (Layer b msg tree n 0) (Layer b msg tree n k)
  | 0, _ => skip b 0 0 _
  | k + 1, hk => by
    intro d hd
    rw [flatOps, play_add]
    exact flatSoftMap b msg tree bound (by omega) (h k (by omega)) _
      (flatBatchMap b msg tree bound h k (by omega) d hd)

end C20A
