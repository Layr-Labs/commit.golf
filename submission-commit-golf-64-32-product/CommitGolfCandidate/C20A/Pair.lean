import CommitGolfCandidate.C20A.Leaf

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
attribute [local irreducible] rd put
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

theorem lastStep (b : Ctx) (t j : Nat) (d : Data) (r u v w z n : Nat)
    (a1 : (pairFB r (u+54)).val t j = msgAt n+54)
    (a2 : (pairFB r (u+214)).val t j = msgAt n+214)
    (a3 : (pairFB r (u+32)).val t j = msgAt n+32)
    (a4 : (pairFB r (u+40)).val t j = msgAt n+40)
    (a5 : (outFB r v).val t j = outAt n)
    (a6 : (outFB r w).val t j = savedAt n)
    (a7 : (outFB r z).val t j = outAt n+win n)
    (a8 : F.val ⟨0,1,0⟩ t j = n/4096) (even : n%2 = 0) :
    (play b t j d (lastOps r u v w z)).m = finishLeaf b d.m n := by
  simp only [play,lastOps,List.foldl_cons,List.foldl_nil,tick,a1,a2,a3,a4,a5,a6,a7,a8,
    finishLeaf,even,↓reduceIte,tagMem]

theorem lastStepOdd (b : Ctx) (t j : Nat) (d : Data) (r n : Nat)
    (a1 : (pairFB r 406).val t j = msgAt n+150)
    (a2 : (pairFB r 438).val t j = msgAt n+182)
    (a3 : (pairFB r 440).val t j = msgAt n+184)
    (a4 : (pairFB r 240).val t j = msgAt n - 16)
    (a5 : (outFB r 216).val t j = outAt n)
    (a6 : (outFB r 208).val t j = savedAt n)
    (a7 : (outFB r 240).val t j = outAt n+win n)
    (a8 : F.val ⟨0,1,0⟩ t j = n/4096)
    (odd : n%2 = 1) :
    (play b t j d (lastOpsOdd r)).m = finishLeaf b d.m n := by
  simp only [play,lastOpsOdd,List.foldl_cons,List.foldl_nil,tick,a1,a2,a3,a4,a5,a6,a7,a8,
    finishLeaf,odd,show ¬(1=0) by decide,↓reduceIte,tagMem]

/-- Pair `r` of block `j` in tile `t`: leaves `4096*t+128*j+2*r` and the next one. -/
theorem pairStep (b : Ctx) (t j r : Nat) (ht : t ≤ 4095) (hj : j ≤ 31) (hr : r < 64) (d : Data) :
    let n := 4096*t+128*j+2*r
    let e := play b t j d (pairOps r)
    e.m = finishLeaf b (finishLeaf b d.m n) (n+1) ∧ e.q = d.q := by
  dsimp only
  refine ⟨?_,rfl⟩
  rw [pairOps,play_add]
  have q1 : (4096*t+128*j+2*r+64)/128 = 32*t+j+r/32 := by
    rcases Nat.lt_or_ge r 32 with h|h <;> omega
  have q2 : (4096*t+128*j+2*r+1+64)/128 = 32*t+j+r/32 := by
    rcases Nat.lt_or_ge r 32 with h|h <;> omega
  have q3 : (4096*t+128*j+2*r)/2 = 2048*t+64*j+r := by omega
  have q4 : (4096*t+128*j+2*r+1)/2 = 2048*t+64*j+r := by omega
  have q5 : r/32 ≤ 1 := by omega
  have a := lastStep b t j d r 0 0 200 168 (4096*t+128*j+2*r)
  have e : (play b t j d (lastOps r 0 0 200 168)).m = finishLeaf b d.m (4096*t+128*j+2*r) := by
    apply a <;> (try simp only [outFB,pairFB,F.val,F.raw,modulus,outAt,savedAt,msgAt,win]) <;>
      (try split) <;> omega
  rw [←e]
  apply lastStepOdd b t j _ r (4096*t+128*j+2*r+1) <;>
    (try simp only [outFB,pairFB,F.val,F.raw,modulus,outAt,savedAt,msgAt,win]) <;>
    (try split) <;> omega

end C20A
