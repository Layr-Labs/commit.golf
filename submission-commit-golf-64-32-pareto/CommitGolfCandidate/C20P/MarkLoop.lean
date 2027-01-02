import CommitGolfCandidate.C20P.MarkIter
import CommitGolfCandidate.C20P.Scan

/-! # C20-P. The whole P93 check mark loop and the jump to the DFS. -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem bne_eq (s : MachineState) (k : BitVec 13) :
    execInstrBr s (.BNE .x2 .x0 k) =
      if s.getReg .x2 != s.getReg .x0 then s.setPC (s.pc + signExtend13 k) else s.setPC (s.pc + 4) := rfl

theorem Up.mem {s t u : MachineState} (h : Up s t) (e : u.mem = t.mem) : Up s u :=
  fun y lo hy => (byte_congr e _).trans (h y lo hy)

theorem mark_step {o : Oracle} {x : CheckInput} {s : MachineState} {j : Nat}
    (h : MarkInv x j s) (lt : j < x.positions.card) :
    ∃ t, Reach o s t [] ∧ MarkInv x (j + 1) t := by
  have lim := card_bound x.positions
  have pc : At 13 s := by simpa [lt.ne] using h.pc
  have hj : j < (ordered x.positions).length := by simpa [ordered] using lt
  set i := (ordered x.positions)[j] with hi
  have hI : i.val.val < 16777216 := i.val.isLt
  have idx : s.getMem (bv (ixAddr j)) = bv i.val.val := by
    rw [h.up.word (by unfold ixAddr; omega) (by unfold ixAddr; omega) (by unfold ixAddr; omega)]
    exact ix_word x j (List.getElem?_eq_getElem hj)
  obtain ⟨t1, r1, a1, g1, o1, k1, x1f⟩ := body_run (o := o) pc h.x1 (by omega) idx hI h.x3
  obtain ⟨t2, r2, a2, y1, y2, k2, m2⟩ := bump_run' (o := o) a1
    ((k1 .x1 (by decide) (by decide)).trans h.x1) ((k1 .x2 (by decide) (by decide)).trans h.x2)
    (by omega)
  have keep : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x4 → q ≠ .x6 → t2.getReg q = s.getReg q :=
    fun q a b c d => (k2 q a b).trans (k1 q c d)
  have rb := one_step (o := o) (i := .BNE .x2 .x0 8120) a2 i31 (by simp) rfl
  rw [bne_eq] at rb
  have e1 : ixAddr j + 8 = ixAddr (j + 1) := by unfold ixAddr; omega
  have e2 : x.positions.card - j - 1 = x.positions.card - (j + 1) := by omega
  rw [e1] at y1; rw [e2] at y2
  -- the state after the branch has t2's registers and memory
  have post : ∀ (w : Word), At (if j + 1 = x.positions.card then 32 else 13) (t2.setPC w) →
      Reach o s (t2.setPC w) [] → ∃ t, Reach o s t [] ∧ MarkInv x (j + 1) t := by
    intro w aw rw'
    have mt : (t2.setPC w).mem = t1.mem := (mem_setPC _ _).trans m2
    have gt : Grow s (t2.setPC w) := g1.trans (Grow.ofMem mt)
    have kp : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x4 → q ≠ .x6 → (t2.setPC w).getReg q = s.getReg q :=
      fun q a b c d => by rw [MachineState.getReg_setPC]; exact keep q a b c d
    refine ⟨_, rw', aw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, gt.bits h.bits, ?_, h.up.trans gt.up, ?_, fun y hy => ?_⟩
    · rw [MachineState.getReg_setPC]; exact y1
    · rw [MachineState.getReg_setPC]; exact y2
    · rw [kp _ (by decide) (by decide) (by decide) (by decide)]; exact h.x3
    · rw [kp _ (by decide) (by decide) (by decide) (by decide)]; exact h.x8
    · rw [kp _ (by decide) (by decide) (by decide) (by decide)]; exact h.x9
    · rw [kp _ (by decide) (by decide) (by decide) (by decide)]; exact h.x14
    · rw [kp _ (by decide) (by decide) (by decide) (by decide)]; exact h.x15
    · rw [kp _ (by decide) (by decide) (by decide) (by decide)]; exact h.x16
    · rw [kp _ (by decide) (by decide) (by decide) (by decide)]; exact h.x17
    · rw [kp _ (by decide) (by decide) (by decide) (by decide)]; exact h.x18
    · intro k hk hkj
      have hk' : ((ordered x.positions)[k]).val.val < 16777216 := ((ordered x.positions)[k]).val.isLt
      by_cases e : k = j
      · subst e; exact o1.grow (Grow.ofMem mt) hk'
      · exact (h.occ k hk (by omega)).grow gt hk'
    · intro n hn
      have gs : grp x (j + 1) = grp x j ++ [nodeAt i.val.val 15] := by
        unfold grp; rw [List.take_succ_eq_append_getElem hj, List.map_append]; rfl
      have G1 : 512 ≤ nodeAt i.val.val 15 := by unfold nodeAt; norm_num; omega
      have G2 : nodeAt i.val.val 15 < 1024 := by unfold nodeAt; norm_num; omega
      have fe : flagOf (t2.setPC w) n = flagOf t1 n := by unfold flagOf; exact byte_congr mt _
      rw [fe, x1f n hn, h.exact n hn, gs, mk_snoc _ _ _ G1 G2 hn]
      cases mk (grp x j) n <;> cases hitN (nodeAt i.val.val 15) n <;> rfl
    · rcases gt y (by omega) with e | e
      · rw [e]; exact h.low y hy
      · omega
  by_cases z : x.positions.card - (j + 1) = 0
  · have ne : ¬ (t2.getReg .x2 != t2.getReg .x0) = true := by
      rw [y2, z, getReg_x0']; decide
    rw [if_neg ne] at rb
    exact post _ (by rw [if_pos (by omega)]; exact at_step a2 (by omega)) (r1.trans (r2.trans rb))
  · have ne : (t2.getReg .x2 != t2.getReg .x0) = true := by
      rw [y2, getReg_x0']
      simp only [bne_iff_ne, ne_eq]
      rw [show (0 : Word) = bv 0 from rfl, bv_inj (by omega) (by decide)]; exact z
    rw [if_pos ne] at rb
    exact post _ (by
      rw [if_neg (by omega)]
      exact at_back (p := 31) (d := 18) (q := 13) a2 rfl (by omega) (by omega) _ (by decide +kernel))
      (r1.trans (r2.trans rb))

end C20P
