import CommitGolfCandidate.A93.TailHonest

/-! # ACC: end of the P93 frontier reader (pc 5223 with an exhausted queue) → pad check (5289–5293)
→ loop-A setup (15302–15304) → `tail_honest`. Port of R1 `C20E.padding_run` / `after_border`. -/
namespace A93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open G93
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem padding_run93 (o : Oracle) {s : MachineState} {Q : Nat}
    (pc : At 5289 s) (x5 : s.getReg .x5 = 0) (x8 : s.getReg .x8 = bv 4294971392) (x9 : s.getReg .x9 = bv 16384)
    (x22 : s.getReg .x22 = bv (8*(Q/64))) (x23 : s.getReg .x23 = bv (Q%64))
    (lim : 8*(Q/64)+8 ≤ 68719476736) (padding : s.getMem (bv (8*(Q/64))) >>> (Q%64) = 0) :
    ∃ t, Reach o s t [] ∧ At 15305 t ∧ CapRegs t 511 ∧ t.mem = s.mem := by
  let l := [Instr.LD .x1 .x22 0,.SRL .x1 .x1 .x23]
  have eu : (bv (Q%64)).toNat % 64 = Q%64 := by rw [bv_toNat (by omega)];omega
  have ok : linearOK s l := by sym [l,x22,x23,eu]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 5289 l = true by decide +kernel) ok
  let u := seq s l
  have eq : u.getReg .x1 = u.getReg .x0 := by
    unfold u;sym [l,x22,x23,eu,getReg_x0',padding]
  have op : instr 5291 = some (.BEQ .x1 .x0 (BitVec.ofNat 13 (4*2))) := by decide +kernel
  obtain ⟨v,rv,av,G,M,_⟩ := beq_to (o := o) 2 (show At 5291 u from a) op
    (by decide) (by decide) (by decide)
  rw [ite_eq_left eq] at av
  have op1 : instr 5293 = some (.JAL .x0 (BitVec.ofNat 21 (4*(15302-5293)))) := by decide +kernel
  obtain ⟨v1,rv1,av1,G1,M1,_⟩ := jal_to (o := o) 15302 (show At 5293 v from av) op1
    (by decide) (by decide)
  let b := [Instr.ADDI .x26 .x0 511,.ADDI .x11 .x0 64,.ADDI .x13 .x0 0]
  obtain ⟨rt,at'⟩ := straight (o := o) (show At 15302 v1 from av1)
    (show covers 15302 b = true by decide +kernel) (by sym [b])
  have u5 : u.getReg .x5 = s.getReg .x5 := by unfold u; sym [l]
  have u8 : u.getReg .x8 = s.getReg .x8 := by unfold u; sym [l]
  have u9 : u.getReg .x9 = s.getReg .x9 := by unfold u; sym [l]
  exact ⟨_,((r.trans rv).trans rv1).trans rt,at',⟨(G1 .x5).trans ((G .x5).trans (u5.trans x5)),
    (G1 .x8).trans ((G .x8).trans (u8.trans x8)),(G1 .x9).trans ((G .x9).trans (u9.trans x9)),
    rfl,rfl,rfl⟩,(show v1.mem=v.mem from funext M1).trans (show v.mem=u.mem from funext M)⟩

theorem small_of_mem {s t : MachineState} (m : t.mem = s.mem) (h : Small s) : Small t := by
  intro k a b; rw [nw_of_mem m]; exact h k a b

theorem padok_of_mem {s t : MachineState} (m : t.mem = s.mem) (h : PadOK s) : PadOK t := by
  have e : ∀ c, t.getMem c = s.getMem c := fun c => by unfold MachineState.getMem; rw [m]
  exact ⟨(e _).trans h.1, (e _).trans h.2.1, by rw [e]; exact h.2.2.1, (e _).trans h.2.2.2⟩

theorem flag_of_mem' {s t : MachineState} (m : t.mem = s.mem) (k : Nat) : flag t k = flag s k := by
  unfold flag C19B.mb MachineState.getByte MachineState.getMem; rw [m]

theorem value_of_mem' {s t : MachineState} (m : t.mem = s.mem) (k : Nat) : value t k = value s k := by
  unfold value; rw [nw_of_mem m]

/-- **Honest acceptance after the frontier reader** (P93 `after_border`): at the queue test
`beq x20,x21` (pc 5223) with an exhausted queue and zero stream padding, honest slot contents
make the checker succeed. -/
theorem after_border93 (o : Oracle) {s : MachineState} {Q : Nat}
    (pc : At 5223 s) (x5 : s.getReg .x5 = 0) (x8 : s.getReg .x8 = bv 4294971392) (x9 : s.getReg .x9 = bv 16384)
    (x22 : s.getReg .x22 = bv (8*(Q/64))) (x23 : s.getReg .x23 = bv (Q%64))
    (lim : 8*(Q/64)+8 ≤ 68719476736) (padding : s.getMem (bv (8*(Q/64))) >>> (Q%64) = 0)
    (empty : s.getReg .x20 = s.getReg .x21)
    (small : Small s) (pad : PadOK s) (f : Nat → BitVec 256)
    (hsup : ∀ k, 128 ≤ k → k < 1024 → Need s k → (flag s k = 0 ∨ 512 ≤ k) → W s k = (f k).toNat)
    (hpar : ∀ k, 128 ≤ k → k < 512 → flag s k ≠ 0 →
      (f k).toNat = par o k (f (2 * k)).toNat (f (2 * k + 1)).toNat)
    (hTv : ∀ j, j < 22 → flag s (32 + j) = 0 → flag s (16 + j / 5) ≠ 0 → value s (32 + j) = tN o f j)
    (hUv : ∀ k, k < 5 → flag s (16 + k) = 0 → value s (16 + k) = uN o f k)
    (cm : nw s 4294971392 4 = (rN o f).toNat) : Succeeds o s := by
  have op : instr 5223 = some (.BEQ .x20 .x21 (BitVec.ofNat 13 (4*66))) := by decide +kernel
  obtain ⟨u,r,pcu,G,M,_⟩ := beq_to (o := o) 66 pc op (by decide) (by decide) (by decide)
  rw [ite_eq_left empty] at pcu
  have um : u.mem = s.mem := funext M
  obtain ⟨v,rv,av,g,vm⟩ := padding_run93 o (Q := Q) pcu ((G _).trans x5) ((G _).trans x8) ((G _).trans x9)
    ((G _).trans x22) ((G _).trans x23) lim (by rw [M]; exact padding)
  have m : v.mem = s.mem := vm.trans um
  have nd : ∀ k, Need v k ↔ Need s k := by
    intro k; unfold Need; rw [flag_of_mem' m, flag_of_mem' m]
  refine wp_reach (r.trans rv) (tail_honest o av g (small_of_mem m small) (padok_of_mem m pad) f ?_ ?_ ?_ ?_ ?_)
  · intro k a b n z
    rw [show W v k = W s k from nw_of_mem m _ _]
    exact hsup k a b ((nd k).mp n) (by rw [← flag_of_mem' m]; exact z)
  · intro k a b z
    exact hpar k a b (by rw [← flag_of_mem' m]; exact z)
  · intro j hj z fu
    rw [value_of_mem' m]
    exact hTv j hj (by rw [← flag_of_mem' m]; exact z) (by rw [← flag_of_mem' m]; exact fu)
  · intro k hk z
    rw [value_of_mem' m]
    exact hUv k hk (by rw [← flag_of_mem' m]; exact z)
  · rw [nw_of_mem m]; exact cm

end A93
