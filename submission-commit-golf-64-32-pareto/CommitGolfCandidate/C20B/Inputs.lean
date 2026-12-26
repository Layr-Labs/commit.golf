import CommitGolfCandidate.C20B.Rows

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


/-- Physical source of the first compression pair for this 64-leaf group. -/
def firstSource (i : Index) := 4848615424 + (i.val / 64)*13312 + 65536*((i.val+64)/128) + 176
def firstParent (i : Index) := 8388608 + (i.val / 64)*32

theorem Stored.leaf_node {s : MachineState} {td : TD} (h : Stored td s) (o : Oracle)
    (i : Index) :
    readBuffer s (4311744512+digestAt i) 32 =
      nodes (sparse td) o.compression (LENGTH+i.val) := by
  have len : LENGTH = 16777216 := rfl
  rw [h.digest,nodes,ite_eq_right (by omega : ¬ (LENGTH+i.val < 524288 ∧ (LENGTH+i.val < 131072 ∨ 262144 ≤ LENGTH+i.val))),gradedHeap_leaf]

theorem Stored.first_inputs {s : MachineState} {td : TD} (h : Stored td s)
    (o : Oracle) (i : Index) :
    Inputs td o s (firstSource i) 2048 416 (firstParent i) 32 0 := by
  have len : LENGTH = 16777216 := rfl
  intro k hk
  have ub : i.val < 16777216 := i.isLt
  dsimp only [firstSource,firstParent]
  refine ⟨by omega,by omega,Or.inr (by omega),by omega,by omega,
    (ite_eq_right (by omega)).symm,?_,?_⟩
  · let ix : Index := ⟨64*(i.val/64)+2*k,by omega⟩
    convert h.leaf_node o ix using 2
    all_goals (simp only [digestAt,pairAt,ix]; omega)
  · let ix : Index := ⟨64*(i.val/64)+2*k+1,by omega⟩
    convert h.leaf_node o ix using 2
    all_goals (simp only [digestAt,pairAt,ix]; omega)

/-- Each later loop consumes exactly the adjacent children from the
previous loop's output, then stores truncated parents immediately after it. -/
theorem HeapRow.inputs {s : MachineState} {td : TD} {o : Oracle} {x y j n : Nat}
    (h : HeapRow td o s x (2*j) (2*n)) (al : x%8=0)
    (adj : x+64*n = y) (yb : y ≤ 8192) (lo : 524288 ≤ j) (hi : j+n ≤ LENGTH/2) :
    Inputs td o s x y 64 j n 1 := by
  intro i hi'
  dsimp only
  refine ⟨by omega,by omega,Or.inl (by omega),by omega,by omega,
    (ite_eq_left (by omega)).symm,?_,?_⟩
  · rw [show x+64*i=x+32*(2*i) by omega,show 2*(j+i)=2*j+2*i by omega]
    exact h _ (by omega)
  · rw [show x+64*i+32=x+32*(2*i+1) by omega,show 2*(j+i)+1=2*j+(2*i+1) by omega]
    exact h _ (by omega)

/-- Frame for the entire group and all future requests to this storage. -/
theorem Stored.away {s v : MachineState} {td : TD} {y n : Nat} (h : Stored td s)
    (keep : Away s v y n) (small : y+n ≤ 4311744512) : Stored td v :=
  h.frame fun z lo _ => keep z (Or.inr (by omega))

end C20B
