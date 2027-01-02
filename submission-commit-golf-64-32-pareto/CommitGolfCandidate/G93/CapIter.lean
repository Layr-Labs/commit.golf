import CommitGolfCandidate.G93.CapCore
set_option linter.deprecated false

/-! # P93 binary cap loop (nodes 511..128): R1's C20-G Step/Write/Iteration relocated. -/
namespace G93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

-- ===== from C20G/Write.lean =====

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


/-- The exact public row for the two child digests at the compression call. -/
def row (o : Oracle) (s : MachineState) (n : Nat) : PublicRow :=
  .compression (cin s (addr (2*n))) (o.compression (cin s (addr (2*n))))

/-- Refine capWrite at its existential row cut, using the same setup and mask. -/
theorem write_row (o : Oracle) {s : MachineState} {n : Nat} (pc : At 5298 s)
    (g : CapRegs s n) (hi : n < 256) :
    ∃ t, Reach o s t [row o s n] ∧ At 5306 t ∧ CapRegs t n ∧
      nw t (addr n) 4 = maskW2 (o.compression (cin s (addr (2*n)))).toNat 46 ∧
      ∀ a, a%8=0 → a+8 ≤ W64 → (a+8 ≤ addr n ∨ addr n+32 ≤ a) →
        t.getMem (bv a) = s.getMem (bv a) := by
  have ok : linearOK s setupCap := by sym [setupCap]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 5298 setupCap = true by decide +kernel) ok
  let u := seq s setupCap
  have sh : bv n <<< (5 : Nat) = bv (n*32) := bv_shl 5 (by norm_num;omega)
  have x12 : u.getReg .x12 = bv (addr n) := by
    unfold u;sym [setupCap,g.x26,g.x9,sh];congr 1;unfold addr;omega
  have x10 : u.getReg .x10 = bv (addr (2*n)) := by
    unfold u;sym [setupCap,g.x26,g.x9,sh];congr 1;unfold addr;omega
  have al : addr n%8=0 := by unfold addr;omega
  have lim : addr n+32 ≤ 32768 := by unfold addr;omega
  obtain ⟨v,r',a',G,e,M⟩ := compress_run (o := o) (show At 5301 u from a)
    (by decide +kernel) g.x5 g.x13 g.x11 x10 x12 (by unfold addr;omega) al (by unfold addr;omega) (by omega)
  obtain ⟨t,rt,at',val,F,T⟩ := capMask o a' ((G _).trans x12) al lim
  refine ⟨t,?_,at',⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · have run := (r.trans r').trans rt
    rw [cin_of_mem (show u.mem=s.mem from rfl)] at run
    exact run
  · rw [F _ (by decide),G];exact g.x5
  · rw [F _ (by decide),G];exact g.x8
  · rw [F _ (by decide),G];exact g.x9
  · rw [F _ (by decide),G];exact g.x11
  · rw [F _ (by decide),G];exact g.x13
  · rw [F _ (by decide),G];exact g.x26
  · rw [val,e,cin_of_mem (show u.mem=s.mem from rfl)]
  · intro b bl bh out
    exact (T _ bl bh (by omega)).trans (M b bl bh out)


-- ===== from C20G/Step.lean =====

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- Cap links only require the 238-bit `drop22_23` bound (`W2 < 2^46`). -/
def Small (s : MachineState) : Prop := ∀ k, 128 ≤ k → k < 1024 → w2Bound (nw s (addr k) 4) 46

def value (s : MachineState) (k : Nat) := BitVec.ofNat 256 (nw s (addr k) 4)

theorem narrow {h : Nat} (lo : 16 ≤ h) : T.Rows.grade (h+1) = .narrow := by
  unfold T.Rows.grade
  rw [ite_eq_right (by omega),ite_eq_right (by omega),dite_eq_right (by omega)]

theorem hard16 : T.Rows.grade (15+1) = .hard ⟨7, by decide⟩ := by
  unfold T.Rows.grade; decide

/-- The two possible orientations use the very same machine compression row.
The child and sibling words are arbitrary subject to the slot bounds. -/
theorem row_step {o : Oracle} {s t : MachineState} {n k h : Nat} {L : List PublicRow}
    (small : Small s) (nlo : 64 ≤ n) (hi : n < 256) (parent : k/2=n) (lo : 16 ≤ h)
    (hit : row o s n ∈ L)
    (out : nw t (addr n) 4 = maskW2 (o.compression (cin s (addr (2*n)))).toNat 46) :
    T.Rows.GradedStep L k h (value s k) (value t n) := by
  let K := cin s (addr (2*n))
  have key : K.toNat = nw s (addr (2*n)) 4 + 2^256 * nw s (addr (2*n+1)) 4 := by
    rw [show K = cin s (addr (2*n)) from rfl,cin_nw s _ (by unfold addr;omega)
      (by unfold addr;omega),nw_split,show addr (2*n)+32=addr (2*n+1) by unfold addr;omega]
  unfold T.Rows.GradedStep value
  rw [narrow lo,out]
  have l := small (2*n) (by omega) (by omega)
  have r := small (2*n+1) (by omega) (by omega)
  by_cases even : k%2=0
  · have eq : k=2*n := by omega
    refine step_narrow (w2Bound_mono (small k (by omega) (by omega)) (by decide)) (w2Bound_mono r (by decide)) ?_ hit
    rw [oriented,ite_eq_left even,eq]
    exact key
  · have eq : k=2*n+1 := by omega
    refine step_narrow (w2Bound_mono (small k (by omega) (by omega)) (by decide)) (w2Bound_mono l (by decide)) ?_ hit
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
  have l := small (2*n) (by omega) (by omega)
  have r := small (2*n+1) (by omega) (by omega)
  by_cases even : k%2=0
  · have eq : k=2*n := by omega
    refine step_hard ⟨7, by decide⟩ o.compression (small k (by omega) (by omega)) r ?_ hL
    rw [oriented, ite_eq_left even, eq, hK]; ring
  · have eq : k=2*n+1 := by omega
    refine step_hard ⟨7, by decide⟩ o.compression (small k (by omega) (by omega)) l ?_ hL
    rw [oriented, ite_eq_right even, eq, hK]; ring


end G93
