import CommitGolfCandidate.W64ReplayCore

set_option pp.maxSteps 180

-- W64ReplayRollMemory
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open ReplayRow
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

private def compression (o : Oracle) (x : BitVec 512) : BitVec 256 := o.compression x

def fromOracle {w : Nat} (o : Oracle) (td : BitVec w) (r : Fin 5) (heap : Heap) (n : Nat) : BitVec 256 :=
  if r.val=0 then compression o (serializedPair td (n-2097152))
  else Replay.parent o n (heap (2*n)) (heap (2*n+1))

def partialRow (b j : Nat) (writes heap : Heap) : Heap := fun n => if b≤ n ∧ n< b+j then writes n else heap n

private theorem installed (b j : Nat) (writes heap : Heap) :
    (fun n => if n=b+j then writes (b+j) else partialRow b j writes heap n)=partialRow b (j+1) writes heap := by
  funext n;unfold partialRow;split_ifs <;> first | rfl | omega | (subst_vars;rfl)

private theorem here_eq (r : Fin 5) (g j : Nat) : node r g j=node r g 0+j := by simp [node]

private theorem value {w : Nat} (o : Oracle) (td : BitVec w) (origin s : MachineState) (heap : Heap)
    (r : Fin 5) (g j : Nat) (small : g<65536) (hi : j< width r)
    (m : MemoryAt origin s (partialRow (node r g 0) j (fromOracle o td r heap) heap))
    (pairs : PairsAt origin td) :
    saved r (o.compression (query r g j s))=fromOracle o td r heap (node r g j) := by
  change saved r (compression o (query r g j s))=_
  rw [query_eq td origin s _ r g j small hi m pairs]
  have n:=node_bounds r g j small hi
  have edge:=here_eq r g j
  by_cases bottom : r.val=0
  · simp [saved,first,bottom,fromOracle] <;> rfl
  · have cap : node r g j<2097152 := by fin_cases r <;> simp [width,node] at hi bottom ⊢ <;> omega
    have untouched (i : Nat) (late : node r g 0+j ≤ i) :
        partialRow (node r g 0) j (fromOracle o td r heap) heap i=heap i := by
      unfold partialRow;rw [if_neg (by omega)]
    unfold saved
    rw [show first r=false by simp [first,bottom]]
    simp only [Bool.false_eq_true,ite_false,if_neg bottom]
    rw [untouched _ (by omega),untouched _ (by omega)]
    have inner : fromOracle o td r heap (node r g j)=Replay.parent o (node r g j)
        (heap (2*node r g j)) (heap (2*node r g j+1)) := by
      unfold fromOracle
      split
      · rename_i zero;exact False.elim (bottom zero)
      · rfl
    apply Eq.trans _ inner.symm
    exact (TwoPermutationPrototype.Sampling.node_keep_240 n.1 cap (o.compression (heap (2*node r g j+1) ++ heap (2*node r g j)))).symm

theorem roll_memory {w : Nat} (o : Oracle) (td : BitVec w) (origin s : MachineState) (heap : Heap)
    (c : Fin OpeningCode.K) (r : Fin 5) (g k j : Nat) (small : g<65536) (room : j+k≤ width r) (cur : Cursor c r g j s)
    (m : MemoryAt origin s (partialRow (node r g 0) j (fromOracle o td r heap) heap)) (pairs : PairsAt origin td) :
    MemoryAt origin (evaluated o r g k j s) (partialRow (node r g 0) (j+k) (fromOracle o td r heap) heap) := by
  induction k generalizing s j with
  | zero => exact m
  | succ k ih =>
    let y : BitVec 256:=o.compression (query r g j s)
    have e:=cur.live (by omega)
    have st:=store origin s _ c r g j y small (by omega) e m
    rw [show saved r y=fromOracle o td r heap (node r g j) from value o td _ _ _ r g j small (by omega) m pairs,
      here_eq r g j,installed (node r g 0) j (fromOracle o td r heap) heap] at st
    exact (show j+(k+1)=j+1+k by omega) ▸ ih _ (j+1) (by omega) (cursor_after cur (by omega) y) st

theorem complete_prefix (r : Fin 5) (g : Nat) (writes heap : Heap) :
    partialRow (node r g 0) (width r) writes heap=Replay.row (65536+g) (width r) writes heap := by
  funext n;simp only [partialRow,node,Nat.add_zero,Replay.row,Replay.InRow,Nat.mul_add,Nat.mul_one]

end CommitGolfCandidate.W64.ReplayStep
