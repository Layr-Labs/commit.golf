import CommitGolfCandidate.C20G.Write

namespace C20G
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open C20E (CapRegs addr)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- Cap links only require the 238-bit `drop22_23` bound (`W2 < 2^46`). -/
def Small (s : MachineState) : Prop := ∀ k, k < 1024 → w2Bound (nw s (addr k) 4) 46

def value (s : MachineState) (k : Nat) := BitVec.ofNat 256 (nw s (addr k) 4)

theorem narrow {h : Nat} (lo : 16 ≤ h) : T.Rows.grade (h+1) = .narrow := by
  unfold T.Rows.grade
  rw [ite_eq_right (by omega),ite_eq_right (by omega),dite_eq_right (by omega)]

theorem hard16 : T.Rows.grade (15+1) = .hard ⟨7, by decide⟩ := by
  unfold T.Rows.grade; decide

/-- The two possible orientations use the very same machine compression row.
The child and sibling words are arbitrary subject to the slot bounds. -/
theorem row_step {o : Oracle} {s t : MachineState} {n k h : Nat} {L : List PublicRow}
    (small : Small s) (hi : n < 256) (parent : k/2=n) (lo : 16 ≤ h)
    (hit : row o s n ∈ L)
    (out : nw t (addr n) 4 = maskW2 (o.compression (cin s (addr (2*n)))).toNat 46) :
    T.Rows.GradedStep L k h (value s k) (value t n) := by
  let K := cin s (addr (2*n))
  have key : K.toNat = nw s (addr (2*n)) 4 + 2^256 * nw s (addr (2*n+1)) 4 := by
    rw [show K = cin s (addr (2*n)) from rfl,cin_nw s _ (by unfold addr;omega)
      (by unfold addr;omega),nw_split,show addr (2*n)+32=addr (2*n+1) by unfold addr;omega]
  unfold T.Rows.GradedStep value
  rw [narrow lo,out]
  have l := small (2*n) (by omega)
  have r := small (2*n+1) (by omega)
  by_cases even : k%2=0
  · have eq : k=2*n := by omega
    refine step_narrow (w2Bound_mono (small k (by omega)) (by decide)) (w2Bound_mono r (by decide)) ?_ hit
    rw [oriented,ite_eq_left even,eq]
    exact key
  · have eq : k=2*n+1 := by omega
    refine step_narrow (w2Bound_mono (small k (by omega)) (by decide)) (w2Bound_mono l (by decide)) ?_ hit
    rw [oriented,ite_eq_right even,eq]
    exact key

theorem row_step_A {o : Oracle} {s t : MachineState} {n k : Nat} {K : BitVec 512} {L : List PublicRow}
    (small : Small s) (lo : 256 ≤ n) (hi : n < 512) (parent : k/2=n)
    (hK : K.toNat = nw s (addr (2*n)) 4 + 2^256 * (nw s (addr (2*n+1)) 4 + 2^176 * 17))
    (hL : ∀ j < 17, PublicRow.compression (ck o.compression (273 * 2^176) K j)
        (o.compression (ck o.compression (273 * 2^176) K j)) ∈ L)
    (out : nw t (addr n) 4 = maskW2 (o.compression (ck o.compression (273 * 2^176) K 16)).toNat 38) :
    T.Rows.GradedStep L k 15 (value s k) (value t n) := by
  unfold T.Rows.GradedStep value
  rw [hard16, out]
  have l := small (2*n) (by omega)
  have r := small (2*n+1) (by omega)
  by_cases even : k%2=0
  · have eq : k=2*n := by omega
    refine step_hard ⟨7, by decide⟩ o.compression (small k (by omega)) r ?_ hL
    rw [oriented, ite_eq_left even, eq, hK]; ring
  · have eq : k=2*n+1 := by omega
    refine step_hard ⟨7, by decide⟩ o.compression (small k (by omega)) l ?_ hL
    rw [oriented, ite_eq_right even, eq, hK]; ring

end C20G
