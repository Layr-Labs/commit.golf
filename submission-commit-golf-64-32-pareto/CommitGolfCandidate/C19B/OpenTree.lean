import CommitGolfCandidate.C19B.OpenPulse
import CommitGolfCandidate.C18.Codec

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Relate the branchless unrolled scan to the canonical recursive frontier. -/
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18 GradedParent.C4

def picked (g : List Nat) (n d : Nat) : List Nat :=
  if capIsMarked g (n/2) (d+1) then capFrontierNodes g n d else []

theorem picked_zero (g : List Nat) (n : Nat) (b : lvl 0 n) :
    (picked g n 0).length = addSlot g n 0 ∧
    leaves16 (picked g n 0) = extra n (addSlot g n 0) := by
  have ge : 256 ≤ n := by unfold lvl at b; omega
  unfold picked addSlot extra
  cases capIsMarked g (n/2) (0+1) <;> cases hv : capIsMarked g n 0 <;>
    simp [capFrontierNodes,leaves16,hv,ge]

theorem picked_succ (g : List Nat) (d n : Nat) (lt : d+1 < 9) (b : lvl (d+1) n) :
    let l := picked g (2*n) d
    let r := picked g (2*n+1) d
    let h := picked g n (d+1)
    h.length = addSlot g n (d+1) + l.length + r.length ∧
      leaves16 h = extra n (addSlot g n (d+1)) + leaves16 l + leaves16 r := by
  dsimp only [picked]
  rw [show 2*n/2=n by omega,show (2*n+1)/2=n by omega]
  have cl : capIsMarked g n (d+1) = true → capIsMarked g (n/2) (d+1+1) = true := by
    rw [cap_marked_children g (n/2),Bool.or_eq_true]
    intro hm
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with h|h
    · left; rwa [← h]
    · right; rwa [← h]
  unfold extra addSlot
  by_cases h256 : 256 ≤ n
  · cases hm : capIsMarked g n (d+1)
    · cases hp : capIsMarked g (n/2) (d+1+1) <;>
        simp [capFrontierNodes,hm,leaves16,h256]
    · rw [cl hm]; simp [capFrontierNodes,hm,leaves16,h256]
  · cases hm : capIsMarked g n (d+1)
    · cases hp : capIsMarked g (n/2) (d+1+1) <;>
        simp [capFrontierNodes,hm,leaves16,h256]
    · rw [cl hm]; simp [capFrontierNodes,hm,leaves16,h256]

theorem child_bounds {d n : Nat} (lt : d+1 < 9) (b : lvl (d+1) n) :
    lvl d (2*n) ∧ lvl d (2*n+1) := by
  have e : 2^(9-d) = 2*2^(9-(d+1)) := by
    rw [show 9-d=9-(d+1)+1 by omega,pow_succ,Nat.mul_comm]
  unfold lvl at *; omega

theorem scan_count {s : MachineState} {g : List Nat} {k f l p n : Nat} (d : Nat)
    (pc : At p s) (cov : covers p (dfs n d) = true) (state : Scan k g f l s)
    (lim : k ≤ 16777216) (space : 8*f+(dfs n d).length ≤ 8000) (hd : d < 9) (b : lvl d n) :
    Seg s (dfs n d).length 0 (fun v => At (p+(dfs n d).length) v ∧
      Scan k g (f+(picked g n d).length) (l+leaves16 (picked g n d)) v ∧
      8*(picked g n d).length ≤ (dfs n d).length) := by
  induction d generalizing s f l p n with
  | zero =>
    rw [dfs] at cov space ⊢
    apply (slot pc cov state lim (by omega) hd b).imp
    rintro v ⟨a,m⟩
    rw [(picked_zero g n b).1,(picked_zero g n b).2]
    refine ⟨a,m,?_⟩
    have len : 8 ≤ (scanStep n).length := by unfold scanStep; split <;> simp [scanHead]
    unfold addSlot; split <;> omega
  | succ d ih =>
    let z := (scanStep n).length
    let a := (dfs (2*n) d).length
    let y := (dfs (2*n+1) d).length
    have len : 8 ≤ z := by unfold z scanStep; split <;> simp [scanHead]
    have sel : addSlot g n (d+1) ≤ 1 := by unfold addSlot; split <;> decide
    rw [dfs,covers_append] at cov
    simp only [covers_append] at cov
    rw [dfs,List.length_append,List.length_append] at space ⊢
    obtain ⟨lb,rb⟩ := child_bounds hd b
    refine (slot pc cov.1 state lim (by omega) hd b).bind (a := a+y) (b := 0) ?_
    rintro v ⟨pcv,m⟩
    have left := ih pcv cov.2.1 m (by omega) (by omega) lb
    refine left.bind (a := y) (b := 0) ?_
    rintro t ⟨pct,mt,c⟩
    have right := ih pct cov.2.2 mt (by omega) (by omega) rb
    apply right.imp
    rintro u ⟨pcu,mu,c'⟩
    obtain ⟨fe,le⟩ := picked_succ g d n hd b
    rw [fe,le]
    refine ⟨by unfold At at *; omega,?_,by omega⟩
    simp only [Nat.add_assoc] at mu ⊢
    exact mu

end C19B.Op
