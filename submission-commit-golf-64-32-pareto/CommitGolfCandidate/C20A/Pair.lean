import CommitGolfCandidate.C20A.Leaf

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
attribute [local irreducible] rd put
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

theorem lastStep (b : Ctx) (t j : Nat) (d : Data) (u v w z n : Nat)
    (a1 : (pairF (u+62)).val t j = msgAt n+62)
    (a2 : (pairF (u+222)).val t j = msgAt n+222)
    (a3 : (pairF (u+32)).val t j = msgAt n+32)
    (a4 : (pairF (u+40)).val t j = msgAt n+40)
    (a5 : (outF v).val t j = outAt n)
    (a6 : (outF w).val t j = savedAt n)
    (a7 : (outF z).val t j = outAt n+win n)
    (a8 : F.val ⟨0,1,0⟩ t j = n/4096) (even : n%2 = 0) :
    (play b t j d (lastOps u v w z)).m = finishLeaf b d.m n := by
  simp only [play,lastOps,List.foldl_cons,List.foldl_nil,tick,a1,a2,a3,a4,a5,a6,a7,a8,
    finishLeaf,even,↓reduceIte,tagMem]

theorem lastStepOdd (b : Ctx) (t j : Nat) (d : Data) (n : Nat)
    (a1 : (pairF 414).val t j = msgAt n+158)
    (a2 : (pairF 422).val t j = msgAt n+166)
    (a3 : (pairF 440).val t j = msgAt n+184)
    (a4 : (pairF 240).val t j = msgAt n - 16)
    (a5 : (outF 216).val t j = outAt n)
    (a6 : (outF 208).val t j = savedAt n)
    (a7 : (outF 240).val t j = outAt n+win n)
    (a8 : F.val ⟨0,1,0⟩ t j = n/4096)
    (odd : n%2 = 1) :
    (play b t j d lastOpsOdd).m = finishLeaf b d.m n := by
  simp only [play,lastOpsOdd,List.foldl_cons,List.foldl_nil,tick,a1,a2,a3,a4,a5,a6,a7,a8,
    finishLeaf,odd,show ¬(1=0) by decide,↓reduceIte,tagMem]

theorem pairStep (b : Ctx) (t j : Nat) (ht : t ≤ 4095) (hj : j ≤ 2047) (d : Data) :
    let n := 4096*t+2*j
    let e := play b t j d pairOps
    e.m = finishLeaf b (finishLeaf b d.m n) (n+1) ∧ e.q = d.q := by
  dsimp only
  refine ⟨?_,rfl⟩
  rw [pairOps,play_add]
  have a := lastStep b t j d 0 0 200 168 (4096*t+2*j)
  have e : (play b t j d (lastOps 0 0 200 168)).m = finishLeaf b d.m (4096*t+2*j) := by
    apply a <;> (try simp only [outF,pairF,F.val,F.raw,modulus,outAt,savedAt,msgAt,win]) <;>
      (try split) <;> omega
  rw [←e]
  apply lastStepOdd b t j _ (4096*t+2*j+1) <;>
    (try simp only [outF,pairF,F.val,F.raw,modulus,outAt,savedAt,msgAt,win]) <;>
    (try split) <;> omega

end C20A
