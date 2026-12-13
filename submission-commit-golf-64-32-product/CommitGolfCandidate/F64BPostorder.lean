import CommitGolfCandidate.CarrySetup
import CommitGolfCandidate.F64GroupLoop
import CommitGolfCandidate.F64BActionSites
import CommitGolfCandidate.F64BPostSetup
import CommitGolfCandidate.C3PCommitBlock

namespace CommitGolfCandidate.F64.BPostorder
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open Fused (GroupState Frame Realizes table executeGroup listedGroup)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits DetRun ArtifactEncoding.decode

private theorem removeBias (base bias : Nat) : W base = W (base+bias) + -W bias := by
  unfold W
  rw [BitVec.ofNat_add, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

private theorem nextMessagePtr (m : Nat) :
    wordAddress (E0 (4*m)) + 2097152 = wordAddress (E0 (4*(m+1))) := by
  calc
    _ = W (8 * E0 (4*m) + 2097152) := (BitVec.ofNat_add ..).symm
    _ = _ := congrArg W (by unfold E0; omega)

private theorem realizesOf (s : MachineState) (m g : Nat) (inv : PostInv s m g) :
    Realizes s (W (groupArena m g)) (W (groupRep m g)) (table (g % 32) none none) := by
  intro r v hv
  cases r <;> simp only [table, Option.some.injEq, reduceCtorEq] at hv <;> subst v
  · exact inv.x1
  · exact inv.x2
  · exact inv.x3
  · exact inv.x4
  · exact inv.x14
  · exact inv.x15
  · exact inv.x19
  · rw [inv.x22]; unfold Fused.Ptr.value groupArena
    have hsplit : tdBase + 32 * (2 ^ 18 + 128 * m + g) =
        (tdBase + 32 * (2 ^ 18 + 128 * m + 32 * (g / 32))) + 32 * (g % 32) := by omega
    rw [hsplit]; exact removeBias _ _
  · rw [inv.x23]; exact BitVec.ofNat_add (groupRep m g) 2360
  · exact inv.x24
  · exact inv.x25
  · exact inv.x26

private theorem oneGroupStep (o : Oracle) (m g : Nat) (hm : m < 2048) (hg : g < 128)
    (leaf : Nat → BitVec 256) (s : MachineState) (inv : PostInv s m g)
    (hrep : ∀ i < 32, readBuffer s (groupRep m g + 400 * i) 64 = leaf (2 * i + 1) ++ leaf (2 * i)) :
    let extraSteps := if g % 32 = 31 then 2 else 1
    ∃ t, DetRun o commitImg s (196 + extraSteps) t (637 + extraSteps) 63 ∧
      PostInv t m (g + 1) ∧
      Frame (groupArena m g) s t ∧
      (∀ r : Reg, r ∉ [Reg.x7, .x10, .x12, .x22, .x23] → t.getReg r = s.getReg r) ∧
      readBuffer t (groupArena m g) 32 = node (parent .B o.compression) leaf 6 0 := by
  intro extraSteps
  let bank : Nat → BitVec 256 := fun j => readBuffer s (cellAddr (groupArena m g) j) 32
  have gs : GroupState s (groupArena m g) (groupRep m g) (g % 32) leaf bank none none :=
    ⟨realizesOf s m g inv,
     ⟨by unfold groupArena tdBase; omega, fun _ _ => rfl⟩,
     hrep,
     by unfold groupArena groupRep tdBase replyOffset; omega,
     by unfold groupRep tdBase replyOffset MEMORY_BYTES; omega,
     by unfold groupArena tdBase; omega,
     by unfold groupRep tdBase replyOffset; omega,
     inv.x5, inv.x11, inv.x13, inv.x27⟩
  obtain ⟨u, rG, pcU, frU, keepU, rootU⟩ :=
    executeGroup ⟨g % 32, Nat.mod_lt g (by decide)⟩ commitImg o (BSites.groupStart g) gs inv.pc (listedGroup g hg)
  -- Step 1 after group: add x23, x23, x28
  let u1 := (u.setReg .x23 (u.getReg .x23 + u.getReg .x28)).setPC (u.pc + 4)
  have rAdd : DetRun o commitImg u 1 u1 1 0 :=
    DetRun.step1 (codeAt (BSites.groupStart g + 196) (by unfold BSites.groupStart; omega) u _
      (by simpa [cpc] using pcU) (fetchAdvanceRep ⟨g, hg⟩)) rfl rfl
  have u1_23 : u1.getReg .x23 = W (groupRep m (g + 1) + 2360) := by
    change u.getReg .x23 + u.getReg .x28 = _
    rw [keepU .x23 (by decide) (by decide) (by decide), keepU .x28 (by decide) (by decide) (by decide),
        inv.x23, inv.x28]
    calc
      _ = W (groupRep m g + 2360 + 12800) := (BitVec.ofNat_add ..).symm
      _ = _ := congrArg W (by unfold groupRep; omega)
  have u1Keep : ∀ q : Reg, q ≠ .x23 → u1.getReg q = u.getReg q := fun q hq => by
    simp only [u1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hq.symm]
  have pcU1 : u1.pc = W (4096 + 4 * (BSites.groupStart g + 197)) := by
    change u.pc + 4 = _; rw [pcU, show (4 : Word) = W 4 by rfl, ← BitVec.ofNat_add]
    exact congrArg W (by omega)
  have restFrame (t : MachineState) (mem : t.mem=u.mem) : Frame (groupArena m g) s t :=
    fun a n fit out => (read_buffer_memory_congr t u mem a n).trans (frU a n fit out)
  have restRoot (t : MachineState) (mem : t.mem=u.mem) :
      readBuffer t (groupArena m g) 32 = node (parent .B o.compression) leaf 6 0 :=
    (read_buffer_memory_congr t u mem _ _).trans rootU
  by_cases hwin : g % 32 = 31
  · have hstepEq : extraSteps = 2 := if_pos hwin
    let w := g / 32
    have hw : w < 4 := by dsimp [w]; omega
    have hgEq : g = 32 * w + 31 := by dsimp [w]; omega
    let t := (u1.setReg .x22 (u1.getReg .x22 + signExtend12 1024)).setPC (u1.pc + 4)
    have r22 : DetRun o commitImg u1 1 t 1 0 :=
      DetRun.step1 (codeAt (BSites.groupStart g + 197) (by unfold BSites.groupStart; omega) u1 _
        (by simpa [cpc] using pcU1) (by rw [hgEq]; exact fetchAdvanceArena ⟨w, hw⟩)) rfl rfl
    have pcT : t.pc = W (4096 + 4 * BSites.groupStart (g + 1)) := by
      change u1.pc + 4 = _; rw [pcU1, show (4 : Word) = W 4 by rfl, ← BitVec.ofNat_add]
      congr 1; unfold BSites.groupStart; omega
    have t22 : t.getReg .x22 = W (tdBase + 32 * (2 ^ 18 + 128 * m + 32 * ((g + 1) / 32))) := by
      change u1.getReg .x22 + signExtend12 1024 = _
      rw [u1Keep .x22 (by decide), keepU .x22 (by decide) (by decide) (by decide), inv.x22,
          show signExtend12 (1024 : BitVec 12) = W 1024 by decide, ← BitVec.ofNat_add]
      congr 1; omega
    have tKeep : ∀ q : Reg, q ≠ .x7 → q ≠ .x10 → q ≠ .x12 → q ≠ .x22 → q ≠ .x23 → t.getReg q = s.getReg q := by
      intro q h7 h10 h12 h22 h23
      have : t.getReg q = u1.getReg q := by
        simp only [t, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h22.symm]
      exact this.trans ((u1Keep q h23).trans (keepU q h7 h10 h12))
    refine ⟨t, by rw [hstepEq]; exact (rG.trans rAdd).trans r22, ?_, restFrame _ rfl, ?_, restRoot _ rfl⟩
    · refine ⟨pcT, t22, ?_,
        (tKeep .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x28,
        (tKeep .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x19,
        (tKeep .x24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x24,
        (tKeep .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x25,
        (tKeep .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x26,
        (tKeep .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x1,
        (tKeep .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x2,
        (tKeep .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x3,
        (tKeep .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x4,
        (tKeep .x14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x14,
        (tKeep .x15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x15,
        (tKeep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x5,
        (tKeep .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x11,
        (tKeep .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x13,
        (tKeep .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x27⟩
      exact (by simp only [t, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x22 ≠ .x23)] : t.getReg .x23 = u1.getReg .x23).trans u1_23
    · intro r hr; apply tKeep <;> (intro h; exact hr (by simp [h]))
  · have hstepEq : extraSteps = 1 := if_neg hwin
    have pcT : u1.pc = W (4096 + 4 * BSites.groupStart (g + 1)) := by
      rw [pcU1]; congr 1; unfold BSites.groupStart; omega
    have t22 : u1.getReg .x22 = W (tdBase + 32 * (2 ^ 18 + 128 * m + 32 * ((g + 1) / 32))) := by
      rw [u1Keep .x22 (by decide), keepU .x22 (by decide) (by decide) (by decide), inv.x22,
          show (g + 1) / 32 = g / 32 by omega]
    have tKeep : ∀ q : Reg, q ≠ .x7 → q ≠ .x10 → q ≠ .x12 → q ≠ .x23 → u1.getReg q = s.getReg q :=
      fun q h7 h10 h12 h23 => (u1Keep q h23).trans (keepU q h7 h10 h12)
    refine ⟨u1, by rw [hstepEq]; exact rG.trans rAdd, ?_, restFrame _ rfl, ?_, restRoot _ rfl⟩
    · refine ⟨pcT, t22, u1_23,
        (tKeep .x28 (by decide) (by decide) (by decide) (by decide)).trans inv.x28,
        (tKeep .x19 (by decide) (by decide) (by decide) (by decide)).trans inv.x19,
        (tKeep .x24 (by decide) (by decide) (by decide) (by decide)).trans inv.x24,
        (tKeep .x25 (by decide) (by decide) (by decide) (by decide)).trans inv.x25,
        (tKeep .x26 (by decide) (by decide) (by decide) (by decide)).trans inv.x26,
        (tKeep .x1 (by decide) (by decide) (by decide) (by decide)).trans inv.x1,
        (tKeep .x2 (by decide) (by decide) (by decide) (by decide)).trans inv.x2,
        (tKeep .x3 (by decide) (by decide) (by decide) (by decide)).trans inv.x3,
        (tKeep .x4 (by decide) (by decide) (by decide) (by decide)).trans inv.x4,
        (tKeep .x14 (by decide) (by decide) (by decide) (by decide)).trans inv.x14,
        (tKeep .x15 (by decide) (by decide) (by decide) (by decide)).trans inv.x15,
        (tKeep .x5 (by decide) (by decide) (by decide) (by decide)).trans inv.x5,
        (tKeep .x11 (by decide) (by decide) (by decide) (by decide)).trans inv.x11,
        (tKeep .x13 (by decide) (by decide) (by decide) (by decide)).trans inv.x13,
        (tKeep .x27 (by decide) (by decide) (by decide) (by decide)).trans inv.x27⟩
    · intro r hr; apply tKeep <;> (intro h; exact hr (by simp [h]))

private theorem runGroups (o : Oracle) (m : Nat) (hm : m < 2048) (leaves : Nat → BitVec 256) :
    ∀ k (hk : k ≤ 128) (s : MachineState),
      PostInv s m 0 →
      (∀ g < 128, ∀ i < 32, readBuffer s (groupRep m g + 400 * i) 64 =
        leaves (64 * g + 2 * i + 1) ++ leaves (64 * g + 2 * i)) →
      ∃ t, DetRun o commitImg s (197 * k + k / 32) t (638 * k + k / 32) (63 * k) ∧
        PostInv t m k ∧
        (∀ a n, a + n ≤ 2 ^ 64 → (a + n ≤ groupArena m 0 ∨ groupArena m 0 + 32 * (k + 17) ≤ a) →
          readBuffer t a n = readBuffer s a n) ∧
        (∀ r : Reg, r ∉ [Reg.x7, .x10, .x12, .x22, .x23] → t.getReg r = s.getReg r) ∧
        (∀ g < k, readBuffer t (groupArena m g) 32 =
          node (parent .B o.compression) (fun i => leaves (64 * g + i)) 6 0) := by
  intro k
  induction k with
  | zero =>
    intro _ s inv _
    exact ⟨s, DetRun.refl o commitImg s, inv, fun _ _ _ _ => rfl, fun _ _ => rfl, fun g hg => by omega⟩
  | succ k ih =>
    intro hk s inv hreps
    obtain ⟨u, rPrev, invU, frU, keepU, rootsU⟩ := ih (by omega) s inv hreps
    have hrepK : ∀ i < 32, readBuffer u (groupRep m k + 400 * i) 64 =
        leaves (64 * k + 2 * i + 1) ++ leaves (64 * k + 2 * i) := by
      intro i hi
      rw [frU (groupRep m k + 400 * i) 64 (by unfold groupRep tdBase replyOffset; omega)
          (Or.inr (by unfold groupArena groupRep tdBase replyOffset; omega))]
      exact hreps k (by omega) i hi
    obtain ⟨t, rStep, invT, frT, keepT, rootT⟩ :=
      oneGroupStep o m k hm (by omega) (fun i => leaves (64 * k + i)) u invU hrepK
    have hstepJoin : (197 * k + k / 32) + (196 + (if k % 32 = 31 then 2 else 1)) =
        197 * (k + 1) + (k + 1) / 32 := by split_ifs <;> omega
    have hcycJoin : (638 * k + k / 32) + (637 + (if k % 32 = 31 then 2 else 1)) =
        638 * (k + 1) + (k + 1) / 32 := by split_ifs <;> omega
    have hcallJoin : 63 * k + 63 = 63 * (k + 1) := by omega
    refine ⟨t, by rw [← hstepJoin, ← hcycJoin, ← hcallJoin]; exact rPrev.trans rStep, invT, ?_, ?_, ?_⟩
    · intro a n fit out
      have outT : a + n ≤ groupArena m k ∨ groupArena m k + 32 * 18 ≤ a := by
        rcases out with h1 | h2
        · left; unfold groupArena at h1 ⊢; omega
        · right; unfold groupArena at h2 ⊢; omega
      have outU : a + n ≤ groupArena m 0 ∨ groupArena m 0 + 32 * (k + 17) ≤ a := by
        rcases out with h1 | h2
        · left; exact h1
        · right; omega
      exact (frT a n fit outT).trans (frU a n fit outU)
    · intro r hr; exact (keepT r hr).trans (keepU r hr)
    · intro g hg
      by_cases eq : g = k
      · subst eq; exact rootT
      · have hfr : readBuffer t (groupArena m g) 32 = readBuffer u (groupArena m g) 32 :=
          frT (groupArena m g) 32 (by unfold groupArena tdBase; omega)
            (Or.inl (by unfold groupArena; omega))
        exact hfr.trans (rootsU g (by omega))

theorem runPostorderWithCarry (o : Oracle) (m : Nat) (hm : m < 2048) (leaves : Nat → BitVec 256)
    (s : MachineState)
    (hpc : s.pc = cpc 116796)
    (hx5 : s.getReg .x5 = 0) (hx8 : s.getReg .x8 = 4294971392) (hx9 : s.getReg .x9 = 4294971424)
    (hx12 : s.getReg .x12 = wordAddress (D0 (4 * (m + 1)) - 25))
    (hx17 : s.getReg .x17 = 2097152)
    (hx18 : s.getReg .x18 = wordAddress (E0 (4 * m)))
    (hx20 : s.getReg .x20 = wordAddress (D0 (4 * m) - 25))
    (hx21 : s.getReg .x21 = wordAddress (D0 8192 - 25))
    (hx22 : s.getReg .x22 = W (tdBase + 32 * (2 ^ 18 + 128 * m)))
    (hx27 : s.getReg .x27 = 16383)
    (hrep : ∀ g < 128, ∀ i < 32, readBuffer s (groupRep m g + 400 * i) 64 =
      leaves (64 * g + 2 * i + 1) ++ leaves (64 * g + 2 * i)) :
    let latchSteps := if m + 1 = 2048 then 2 else 3
    ∃ t, Carry.Cached t ∧
      (m + 1 ≠ 2048 → DetRun o commitImg s 25250 (t.setPC (cpc 142046)) 81698 8064) ∧ DetRun o commitImg s (25248 + latchSteps) t (81696 + latchSteps) 8064 ∧
      t.pc = (if m + 1 = 2048 then cpc 142047 else cpc 10291) ∧
      t.getReg .x8 = 4294971392 ∧ t.getReg .x9 = 4294971424 ∧
      t.getReg .x10 = wordAddress (E0 (4 * (m + 1))) ∧
      t.getReg .x17 = 2097152 ∧
      t.getReg .x20 = wordAddress (D0 (4 * (m + 1)) - 25) ∧
      t.getReg .x21 = wordAddress (D0 8192 - 25) ∧
      t.getReg .x22 = W (tdBase + 32 * (2 ^ 18 + 128 * (m + 1))) ∧
      t.getReg .x5 = 0 ∧ t.getReg .x11 = 64 ∧ t.getReg .x13 = 0 ∧ t.getReg .x27 = 16383 ∧
      (∀ a n, a + n ≤ 2 ^ 64 → (a + n ≤ groupArena m 0 ∨ groupArena m 0 + 32 * 145 ≤ a) →
        readBuffer t a n = readBuffer s a n) ∧
      (∀ g < 128, readBuffer t (groupArena m g) 32 =
        node (parent .B o.compression) (fun i => leaves (64 * g + i)) 6 0) := by
  intro latchSteps
  let u0 := Entry.runOpsC s postSetupOps
  have rSet := runPostSetup o s hpc
  have f0 := postSetup_facts s hpc
  have h23_0 : u0.getReg .x23 = W (groupRep m 0 + 2360) := by
    rw [f0.2.2.2.1, hx20]
    unfold wordAddress D0 replyW groupRep tdBase replyOffset
    rw [show (2728 : Word) = W 2728 by rfl, ← BitVec.ofNat_add]; congr 1; omega
  have inv0 : PostInv u0 m 0 :=
    ⟨f0.1, by rw [f0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 .x22 (by decide), hx22]; simp,
     h23_0, f0.2.2.1, f0.2.2.2.2.1, f0.2.2.2.2.2.1, f0.2.2.2.2.2.2.1, f0.2.2.2.2.2.2.2.1,
     f0.2.2.2.2.2.2.2.2.1, f0.2.2.2.2.2.2.2.2.2.1, f0.2.2.2.2.2.2.2.2.2.2.1, f0.2.2.2.2.2.2.2.2.2.2.2.1,
     f0.2.2.2.2.2.2.2.2.2.2.2.2.1, f0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (f0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 .x5 (by decide)).trans hx5,
     f0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, f0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (f0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 .x27 (by decide)).trans hx27⟩
  obtain ⟨u1, rGs, inv1, fr1, keep1, roots1⟩ := runGroups o m hm leaves 128 le_rfl u0 inv0
    (fun g hg i hi => (read_buffer_memory_congr u0 s f0.2.1 _ _).trans (hrep g hg i hi))
  have pc1 : u1.pc = cpc 142044 := inv1.pc
  have u1Keep : ∀ q : Reg, q ∉ [Reg.x7, .x10, .x12, .x22, .x23, .x28, .x19, .x24, .x25, .x26, .x1, .x2, .x3, .x4, .x14, .x15, .x20, .x11, .x13] →
      u1.getReg q = s.getReg q := by
    intro q hq
    exact (keep1 q (by intro h; exact hq (by simp_all))).trans
      (f0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 q (by intro h; exact hq (by simp_all)))
  have u1_20 : u1.getReg .x20 = wordAddress (D0 (4 * (m + 1)) - 25) :=
    (keep1 .x20 (by decide)).trans (f0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx12)
  have u1_21 : u1.getReg .x21 = wordAddress (D0 8192 - 25) := (u1Keep .x21 (by decide)).trans hx21
  have u1_18 : u1.getReg .x18 = wordAddress (E0 (4 * m)) := (u1Keep .x18 (by decide)).trans hx18
  have u1_17 : u1.getReg .x17 = 2097152 := (u1Keep .x17 (by decide)).trans hx17
  -- Latch step 1: add x10, x18, x17
  let u2 := (u1.setReg .x10 (u1.getReg .x18 + u1.getReg .x17)).setPC (u1.pc + 4)
  have rL1 : DetRun o commitImg u1 1 u2 1 0 :=
    DetRun.step1 (codeAt 142044 (by decide) u1 _ pc1 (fetchLatch ⟨0, by decide⟩)) rfl rfl
  have pc2 : u2.pc = cpc 142045 := by change u1.pc + 4 = _; rw [pc1]; decide
  have u2_10 : u2.getReg .x10 = wordAddress (E0 (4 * (m + 1))) := by
    change u1.getReg .x18 + u1.getReg .x17 = _
    rw [u1_18, u1_17]; exact nextMessagePtr m
  have u2Keep : ∀ q : Reg, q ≠ .x10 → u2.getReg q = u1.getReg q := fun q hq => by
    simp only [u2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hq.symm]
  have cmpEq : u2.getReg .x20 = u2.getReg .x21 ↔ m + 1 = 2048 := by
    rw [u2Keep .x20 (by decide), u2Keep .x21 (by decide), u1_20, u1_21]
    constructor
    · intro h
      have eq := wordAddress_injective_of_bound (a := D0 (4 * (m + 1)) - 25) (b := D0 8192 - 25)
        (by unfold D0 replyW; omega) (by unfold D0 replyW; omega) h
      unfold D0 at eq; omega
    · intro h; rw [h]
  have runLatch : ∃ t,
      (m + 1 ≠ 2048 → DetRun o commitImg u2 1 (t.setPC (cpc 142046)) 1 0) ∧ DetRun o commitImg u2 (if m + 1 = 2048 then 1 else 2) t (if m + 1 = 2048 then 1 else 2) 0 ∧
      t.pc = (if m + 1 = 2048 then cpc 142047 else cpc 10291) ∧
      t.mem = u2.mem ∧ (∀ q : Reg, t.getReg q = u2.getReg q) := by
    by_cases last : m + 1 = 2048
    · let t := u2.setPC (cpc 142047)
      have st : ordinaryStep u2 (.base (.BEQ .x20 .x21 8)) = some t := by
        have test := beq_iff_eq.mpr (cmpEq.mpr last)
        simp only [ordinaryStep, memoryArgumentsValid, memAccess, ite_true, execInstrBr, test, pc2, t] <;> rfl
      exact ⟨t, (fun h => (h last).elim), by rw [if_pos last]; exact DetRun.step1 (codeAt 142045 (by decide) u2 _ pc2 (fetchLatch ⟨1, by decide⟩)) st rfl,
        by simp only [last, t, ite_true, ite_false, MachineState.setPC], rfl, fun _ => rfl⟩
    · have ne : u2.getReg .x20 ≠ u2.getReg .x21 := fun h => last (cmpEq.mp h)
      let u3 := u2.setPC (cpc 142046)
      have st1 : ordinaryStep u2 (.base (.BEQ .x20 .x21 8)) = some u3 := by
        have test : (u2.getReg .x20 == u2.getReg .x21) = false := by simpa using ne
        simp only [ordinaryStep, memoryArgumentsValid, memAccess, ite_true, execInstrBr, test, Bool.false_eq_true, ite_false, pc2, u3] <;> rfl
      have r1 : DetRun o commitImg u2 1 u3 1 0 :=
        DetRun.step1 (codeAt 142045 (by decide) u2 _ pc2 (fetchLatch ⟨1, by decide⟩)) st1 rfl
      let t := u3.setPC (cpc 10291)
      have st2 : ordinaryStep u3 (.base (.JAL .x0 (BitVec.ofInt 21 (-527020)))) = some t := by
        change some (u3.setPC (cpc 142046 + signExtend21 (BitVec.ofInt 21 (-527020)))) = some t
        rfl
      have r2 : DetRun o commitImg u3 1 t 1 0 :=
        DetRun.step1 (codeAt 142046 (by decide) u3 _ rfl (fetchLatch ⟨2, by decide⟩)) st2 rfl
      exact ⟨t, (fun _ => r1), by rw [if_neg last]; exact r1.trans r2, by simp only [last, t, ite_true, ite_false, MachineState.setPC], rfl, fun _ => rfl⟩
  obtain ⟨t, cut, rL2, pcT, memT, regT⟩ := runLatch
  have rTotal := ((rSet.trans rGs).trans rL1).trans rL2
  have hmemEq : t.mem = u1.mem := memT
  have carried : Carry.Cached t := Carry.after_latch m u1 t inv1 u1_20
    (fun r hr => (regT r).trans (u2Keep r hr))
  have prefixRun (more : m + 1 ≠ 2048) :
      DetRun o commitImg s 25250 (t.setPC (cpc 142046)) 81698 8064 := by
    have partialRun := ((rSet.trans rGs).trans rL1).trans (cut more)
    convert partialRun using 1 <;> omega
  refine ⟨t, carried, prefixRun, ?_, pcT,
    (regT .x8).trans ((u2Keep .x8 (by decide)).trans ((u1Keep .x8 (by decide)).trans hx8)),
    (regT .x9).trans ((u2Keep .x9 (by decide)).trans ((u1Keep .x9 (by decide)).trans hx9)),
    (regT .x10).trans u2_10,
    (regT .x17).trans ((u2Keep .x17 (by decide)).trans u1_17),
    (regT .x20).trans ((u2Keep .x20 (by decide)).trans u1_20),
    (regT .x21).trans ((u2Keep .x21 (by decide)).trans u1_21),
    (regT .x22).trans ((u2Keep .x22 (by decide)).trans (by simpa [show 32 * (128 / 32) = 128 by rfl, Nat.mul_succ, Nat.add_assoc] using inv1.x22)),
    (regT .x5).trans ((u2Keep .x5 (by decide)).trans inv1.x5),
    (regT .x11).trans ((u2Keep .x11 (by decide)).trans inv1.x11),
    (regT .x13).trans ((u2Keep .x13 (by decide)).trans inv1.x13),
    (regT .x27).trans ((u2Keep .x27 (by decide)).trans inv1.x27),
    fun a n fit out => (read_buffer_memory_congr t u1 hmemEq a n).trans ((fr1 a n fit out).trans (read_buffer_memory_congr u0 s f0.2.1 a n)),
    fun g hg => (read_buffer_memory_congr t u1 hmemEq _ _).trans (roots1 g hg)⟩
  · by_cases last : m + 1 = 2048 <;> (simp only [latchSteps, last, ite_true, ite_false] at rTotal ⊢; convert rTotal using 1 <;> omega)

theorem runPostorderAndLatch (o : Oracle) (m : Nat) (hm : m < 2048) (leaves : Nat → BitVec 256)
    (s : MachineState)
    (hpc : s.pc = cpc 116796)
    (hx5 : s.getReg .x5 = 0) (hx8 : s.getReg .x8 = 4294971392) (hx9 : s.getReg .x9 = 4294971424)
    (hx12 : s.getReg .x12 = wordAddress (D0 (4 * (m + 1)) - 25))
    (hx17 : s.getReg .x17 = 2097152)
    (hx18 : s.getReg .x18 = wordAddress (E0 (4 * m)))
    (hx20 : s.getReg .x20 = wordAddress (D0 (4 * m) - 25))
    (hx21 : s.getReg .x21 = wordAddress (D0 8192 - 25))
    (hx22 : s.getReg .x22 = W (tdBase + 32 * (2 ^ 18 + 128 * m)))
    (hx27 : s.getReg .x27 = 16383)
    (hrep : ∀ g < 128, ∀ i < 32, readBuffer s (groupRep m g + 400 * i) 64 =
      leaves (64 * g + 2 * i + 1) ++ leaves (64 * g + 2 * i)) :
    let latchSteps := if m + 1 = 2048 then 2 else 3
    ∃ t, DetRun o commitImg s (25248 + latchSteps) t (81696 + latchSteps) 8064 ∧
      t.pc = (if m + 1 = 2048 then cpc 142047 else cpc 10291) ∧
      t.getReg .x8 = 4294971392 ∧ t.getReg .x9 = 4294971424 ∧
      t.getReg .x10 = wordAddress (E0 (4 * (m + 1))) ∧
      t.getReg .x17 = 2097152 ∧
      t.getReg .x20 = wordAddress (D0 (4 * (m + 1)) - 25) ∧
      t.getReg .x21 = wordAddress (D0 8192 - 25) ∧
      t.getReg .x22 = W (tdBase + 32 * (2 ^ 18 + 128 * (m + 1))) ∧
      t.getReg .x5 = 0 ∧ t.getReg .x11 = 64 ∧ t.getReg .x13 = 0 ∧ t.getReg .x27 = 16383 ∧
      (∀ a n, a + n ≤ 2 ^ 64 → (a + n ≤ groupArena m 0 ∨ groupArena m 0 + 32 * 145 ≤ a) →
        readBuffer t a n = readBuffer s a n) ∧
      (∀ g < 128, readBuffer t (groupArena m g) 32 =
        node (parent .B o.compression) (fun i => leaves (64 * g + i)) 6 0) := by
  obtain ⟨t,_,_,rest⟩:=runPostorderWithCarry o m hm leaves s hpc hx5 hx8 hx9 hx12 hx17 hx18 hx20 hx21 hx22 hx27 hrep
  exact ⟨t,rest⟩

end CommitGolfCandidate.F64.BPostorder
