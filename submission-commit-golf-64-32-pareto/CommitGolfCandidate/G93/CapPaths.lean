import CommitGolfCandidate.G93.CapLoop
set_option linter.deprecated false

/-! # P93 cap: the binary part of `C20C.CapSpec` (nodes 511..128, graded heights 15→17)

`cap_paths_of (perm : PermSpec) : C20C.CapSpec`. The remaining obligation `PermSpec` is the
permutation cap stage (pc 5309–7075: T_j, U_k, root) followed by the root comparison
(7076–7098), starting from the machine state reached after node 128. -/
namespace G93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- At the end of the descending loop the final slots witness every marked edge whose parent
lies in `[128, n]`. -/
structure Links (s t : MachineState) (n : Nat) (L : List PublicRow) : Prop where
  root : nw t 4294971392 4 = nw s 4294971392 4
  keep : ∀ k, k < 1024 → n < k → value t k = value s k
  flags : ∀ j, j < 512 → flag t j = flag s j
  small : Small t
  step : ∀ k h, 128 ≤ k/2 → k/2 ≤ n → (if k/2 < 256 then 16 ≤ h else h = 15) → flag s (k/2) ≠ 0 →
    T.Rows.GradedStep L k h (value t k) (value t (k/2))

theorem join {s u t : MachineState} {n : Nat} {A B : List PublicRow} (hi : n < 511)
    (a : Effect s u (n+1) A) (b : Links u t n B) : Links s t (n+1) (A++B) := by
  refine ⟨b.root.trans a.root,fun k hk lo => (b.keep k hk (by omega)).trans
    (a.keep k hk lo),fun j hj => (b.flags j hj).trans (a.flags j hj),b.small,?_⟩
  intro k h pos lim lo hit
  by_cases eq : k/2=n+1
  · have nz : flag s (n+1) ≠ 0 := eq ▸ hit
    have lo' : if n + 1 < 256 then 16 ≤ h else h = 15 := eq ▸ lo
    rw [eq,b.keep k (by omega) (by omega),b.keep (n+1) (by omega) (by omega)]
    exact gs_mono (fun _ hv => List.mem_append_left _ hv) (a.link nz k h eq lo')
  · have nz : flag u (k/2) ≠ 0 := by rw [a.flags _ (by omega)];exact hit
    exact gs_mono (fun _ hv => List.mem_append_right _ hv) (b.step k h pos (by omega) lo nz)

theorem links_base (s : MachineState) (small : Small s) : Links s s 127 [] :=
  ⟨rfl,fun _ _ _ => rfl,fun _ _ => rfl,small,fun _ _ pos lim => False.elim (by omega)⟩

theorem run_cap (o : Oracle) {s : MachineState} {n : Nat} (lo : 127 ≤ n) (hi : n ≤ 255)
    (pc : At (if n=127 then 5309 else 5296) s) (g : CapRegs s n) (small : Small s) :
    ∃ t L, Reach o s t L ∧ At 5309 t ∧ CapRegs t 127 ∧ Links s t n L := by
  induction k : n - 127 generalizing s n with
  | zero =>
    have hn : n = 127 := by omega
    subst hn
    rw [ite_eq_left rfl] at pc
    exact ⟨s,[],.refl _,pc,g,links_base s small⟩
  | succ m ih =>
    have hn : n ≠ 127 := by omega
    rw [ite_eq_right hn] at pc
    have gn : CapRegs s ((n - 1) + 1) := by rwa [show n - 1 + 1 = n by omega]
    obtain ⟨u,A,ru,pu,gu,a⟩ := iteration o (by omega) (by omega) pc gn small
    obtain ⟨t,B,rt,pt,gt,b⟩ := ih (by omega) (by omega) pu gu a.small (by omega)
    have hjoin := join (by omega) a b
    rw [show n - 1 + 1 = n by omega] at hjoin
    exact ⟨t,_,ru.trans rt,pt,gt,hjoin⟩

theorem run_capA (o : Oracle) {s : MachineState} {n : Nat} (lo : 255 ≤ n) (hi : n ≤ 511)
    (pc : At (if n=255 then 5296 else 15305) s) (g : CapRegs s n) (small : Small s) (pad : PadOK s) :
    ∃ t L, Reach o s t L ∧ At 5309 t ∧ CapRegs t 127 ∧ Links s t n L := by
  induction k : n - 255 generalizing s n with
  | zero =>
    have hn : n = 255 := by omega
    subst hn
    rw [ite_eq_left rfl] at pc
    exact run_cap o (by decide) le_rfl (by rw [if_neg (by decide)]; exact pc) g small
  | succ m ih =>
    have hn : n ≠ 255 := by omega
    rw [ite_eq_right hn] at pc
    have gn : CapRegs s ((n - 1) + 1) := by rwa [show n - 1 + 1 = n by omega]
    obtain ⟨u,A,ru,pu,gu,upad,a⟩ := iterationA o (by omega) (by omega) pc gn small pad
    obtain ⟨t,B,rt,pt,gt,b⟩ := ih (by omega) (by omega) pu gu a.small upad (by omega)
    have hjoin := join (by omega) a b
    rw [show n - 1 + 1 = n by omega] at hjoin
    exact ⟨t,_,ru.trans rt,pt,gt,hjoin⟩

theorem node17 (i : Index) : nodeAt i.val 17 = 128 + i.val / 2 ^ 17 := by
  have b : i.val < 16777216 := i.isLt
  norm_num [nodeAt]; omega

/-- The two graded steps 15 → 16 → 17 in the final memory. -/
theorem upper_path {x : CheckInput} {s t : MachineState} {L : List PublicRow}
    (e : CapEntry x s) (links : Links s t 511 L) (i : Index) (hi : i ∈ x.positions) :
    T.Rows.Path (T.Rows.GradedStep L) (nodeAt i.val 15) 15 2
      (value s (nodeAt i.val 15)) (value t (nodeAt i.val 17)) := by
  have b : i.val < 16777216 := i.isLt
  have occ := (e.occupied i hi).1
  have n15 : 512 ≤ nodeAt i.val 15 ∧ nodeAt i.val 15 < 1024 := by norm_num [nodeAt]; omega
  have n16 : nodeAt i.val 16 = nodeAt i.val 15 / 2 := by rw [nodeAt_succ]
  have n17 : nodeAt i.val 17 = nodeAt i.val 16 / 2 := by rw [nodeAt_succ]
  have f16 : flag s (nodeAt i.val 15 / 2) ≠ 0 := by
    rw [← n16]; exact occ 16 (by decide) (by decide)
  have f17 : flag s (nodeAt i.val 16 / 2) ≠ 0 := by
    rw [← n17]; exact occ 17 (by decide) (by decide)
  have s1 := links.step (nodeAt i.val 15) 15 (by rw [← n16]; norm_num [nodeAt]; omega)
    (by omega) (by rw [if_neg (by rw [← n16]; norm_num [nodeAt]; omega)]) f16
  have s2 := links.step (nodeAt i.val 16) 16 (by rw [← n17]; norm_num [nodeAt]; omega)
    (by rw [← n17]; norm_num [nodeAt]; omega) (by rw [if_pos (by rw [← n17]; norm_num [nodeAt]; omega)]) f17
  rw [← n16] at s1
  rw [← n17] at s2
  rw [← links.keep _ n15.2 (by omega)]
  exact seg_cons s1 (seg_cons s2 (by rw [show 15 + 1 + 1 = 17 from rfl]; exact .done _ _ _))

/-- The machine state after the binary cap (pc 5309). -/
structure PermEntry (x : CheckInput) (t : MachineState) : Prop where
  pc : At 5309 t
  regs : CapRegs t 127
  /-- T (`32 + c/6`) and U (`16 + c/30`) of every requested position are marked. -/
  marks : ∀ i ∈ x.positions, flag t (32 + i.val / 2 ^ 17 / 6) ≠ 0 ∧ flag t (16 + i.val / 2 ^ 17 / 30) ≠ 0
  /-- Height-17 slots hold 238-bit (`drop22_23`) values. -/
  small : Small t
  commitment : nw t 4294971392 4 = x.commitment.toNat

/-- The permutation-cap obligation (pc 5309–7098). -/
def PermSpec : Prop :=
  ∀ (o : Oracle) (x : CheckInput) (t : MachineState), PermEntry x t →
    WP o t (fun e ts => e = .success → ∀ i ∈ x.positions,
      C18.CapPath ts (i.val / 2 ^ 17) (value t (128 + i.val / 2 ^ 17)) x.commitment)

theorem cap_paths_of (perm : PermSpec) : C20C.CapSpec := by
  intro o x s entry
  have regs : CapRegs s 511 :=
    ⟨entry.x5,entry.x8,entry.x9,entry.x11,entry.x13,entry.x26⟩
  have small : Small s := fun k lo hk => entry.slots k lo hk
  obtain ⟨t,L,r,pc,g,links⟩ := run_capA o (by decide) le_rfl (by rw [if_neg (by decide)]; exact entry.pc)
    regs small entry.pad
  have pe : PermEntry x t := by
    refine ⟨pc, g, ?_, links.small, by rw [links.root]; exact entry.commitment⟩
    intro i hi
    obtain ⟨_, oT, oU⟩ := entry.occupied i hi
    have b : i.val < 16777216 := i.isLt
    refine ⟨?_, ?_⟩
    · rw [links.flags _ (by omega)]; unfold flag C19B.mb
      rw [show 1024 + (32 + i.val / 2 ^ 17 / 6) = 1024 + 32 + i.val / 2 ^ 17 / 6 by omega]; exact oT
    · rw [links.flags _ (by omega)]; unfold flag C19B.mb
      rw [show 1024 + (16 + i.val / 2 ^ 17 / 30) = 1024 + 16 + i.val / 2 ^ 17 / 30 by omega]; exact oU
  refine wp_reach r (wp_mono (perm o x t pe) ?_)
  intro e ts H ok i hi
  refine ⟨value t (nodeAt i.val 17), ?_, ?_⟩
  · exact path_mono (fun _ hm => List.mem_append_left ts hm) (upper_path entry links i hi)
  · rw [node17]
    exact (H ok i hi).mono (fun _ hm => List.mem_append_right L hm)

end G93
