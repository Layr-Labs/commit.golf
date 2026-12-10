import CommitGolfCandidate.C9GBits

/-! # C9 Phase C: one level of the record loop, forward and exact

Forward versions of C7's `lvl_full`, `lvl_wide`, `lvl_narrow`: the machine reaches the end of the
level (no dead alternative), the next `KB` half holds the stored parent computed from the current
`KB`, and the other half holds exactly the next sibling: its three section-A words from the record
(`s5 + o`) and, below the full level, its top word from the next stream bits. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7 CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- A sibling from three record words at `B` and a top word `t`. -/
def sib3 (m : Memory) (B : Nat) (t : Word) : BitVec 256 :=
  packDigestWords (fun i : Fin 4 => if i.val = 3 then t else m (B + i.val))

theorem sx12_of {o : Nat} (h : o < 2048) : signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 o := sx12_small o h

set_option maxHeartbeats 4000000 in
/-- **A wide level, forward** (parent height `h` in 2–5). -/
theorem glvl_wide (oracle : Oracle) {k h o : Nat} (hc : CodeAt k (lvWide h o ++ bitRead 48)) (hk : k + 34 ≤ 5830)
    (h1 : 1 ≤ h) (h2 : h < 24) (ho : o + 16 < 2048) (ho8 : o % 8 = 0)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k)
    (lr : LR a) {P : Nat} (hP : P < 2 ^ 24) (h27 : a.get .x27 = BitVec.ofNat 64 P)
    {Xw : Nat} (h21 : a.get .x21 = BitVec.ofNat 64 (8 * Xw)) (hXw : 400 ≤ Xw) (hXw2 : Xw + 300 ≤ 2 ^ 33)
    {SB Bw c : Nat} (bb : BB SB Bw c a) (sm : SM SB Bw a.m) (hBw : 400 ≤ Bw) (hcap : Bw + (c + 48) / 64 < 2 ^ 33)
    {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * (k + 34) →
      (∀ g, g ∉ lvRegs → a'.get g = a.get g) → (∀ X, X < 320 ∨ 328 ≤ X → a'.m X = a.m X) →
      KB a'.m (P / 2 ^ h % 2) (padLow (oracle.compression (packWords8 (window a.m 320))))
        (sib3 a.m (Xw + o / 8) (BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ 48))) → BB SB Bw (c + 48) a' →
      Go oracle (st', rows ++ [.compression (packWords8 (window a.m 320))
        (oracle.compression (packWords8 (window a.m 320)))]) R) :
    Go oracle (st, rows) R := by
  obtain ⟨o, rfl⟩ : ∃ o', o = 8 * o' := ⟨o / 8, by omega⟩
  have hcA : CodeAt k (lvWide h (8 * o)) := hc.left
  have hcB : CodeAt (k + 16) (bitRead 48) := hc.right
  have hP64 : P < 18446744073709551616 := by omega
  have e36 : (2 : Nat) ^ 36 = 68719476736 := by norm_num
  have e33 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  have ho1 : 8 * o + 8 < 2048 := by omega
  have ho2 : 8 * o + 16 < 2048 := ho
  have e8 : Xw + (8 * o + 8) / 8 = Xw + 8 * o / 8 + 1 := by omega
  have e16 : Xw + (8 * o + 16) / 8 = Xw + 8 * o / 8 + 2 := by omega
  obtain ⟨x4, x5, x11, x13, x20, x26⟩ := lr
  have hops : ∀ x ∈ Dsts (lvWide h (8 * o)), x ∈ lvRegs := by
    simp [Dsts, dst, lvWide, pro, call0, copy3, lvRegs]
  have b22 : ∀ g, g ∈ [Reg.x22, .x23, .x24] → (crun oracle (a, rows) (lvWide h (8 * o))).1.get g = a.get g := by
    intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      exact crun_get_of_not_mem oracle _ _ _ (by simp [Dsts, dst, lvWide, pro, call0, copy3])
  rcases Nat.mod_two_eq_zero_or_one (P / 2 ^ h) with hq | hq <;>
  · have hm0 : ∀ X, X ≥ 400 → (crun oracle (a, rows) (lvWide h (8 * o))).1.m X = a.m X := by
      intro X hX
      simp only [lvWide, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, h21, x5, x11, x13, x20, x26, hq, sx12_of ho, sx12_of ho1, sx12_of ho2]
    refine go_run oracle hs hpc rfl hcA (by show k + 16 ≤ 5830; omega) ?_ ?_
    · simp only [lvWide, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, h21, x5, x11, x13, x20, x26, hq, CAV, avalid, Straight, sx12_of ho, sx12_of ho1, sx12_of ho2]
      all_goals omega
    intro st1 hs1 hpc1
    refine gbitread oracle hcB (by omega) (by norm_num) (by norm_num) (by decide) hs1 hpc1
      (D := 324 - 4 * (P / 2 ^ h % 2)) ?_ (by rw [hq]; norm_num) (BB.congr bb b22)
      (fun u hu => (hm0 (Bw + u) (by omega)).trans (sm u hu)) hcap ?_
    · rw [hq]
      simp only [lvWide, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, h21, x5, x11, x13, x20, x26, hq]
    intro st2 a2 hs2 hpc2 hm bb2 hg
    simp only [hq, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd] at hm
    have erows : (crun oracle (a, rows) (lvWide h (8 * o))).2 = rows ++ [.compression (packWords8 (window a.m 320))
        (oracle.compression (packWords8 (window a.m 320)))] := by
      simp only [lvWide, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, x5, x11, x13, x20, x26, hq]
    rw [erows]
    refine hR st2 a2 hs2 (hpc2.trans (by omega)) (frame_two (ops := lvWide h (8 * o)) oracle rfl hops hg) ?_ ?_ bb2
    · intro X hX
      rw [hm]
      simp only [lvWide, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, h21, x5, x11, x13, x20, x26, hq, sx12_of ho, sx12_of ho1, sx12_of ho2]
    · rw [hq]
      refine ⟨?_, ?_⟩
      · refine Eq.trans ?_ (store_padLow' _)
        unfold W4
        congr 1
        funext i
        rw [hm]
        fin_cases i <;>
        · simp only [lvWide, pro, call0, copy3, List.cons_append, List.nil_append, window]
          c7run [h27, h21, x5, x11, x13, x20, x26, hq, sx12_of ho, sx12_of ho1, sx12_of ho2]
      · unfold W4 sib3
        congr 1
        funext i
        rw [hm]
        fin_cases i <;>
        · simp only [lvWide, pro, call0, copy3, List.cons_append, List.nil_append, window]
          c7run [h27, h21, x5, x11, x13, x20, x26, hq, sx12_of ho, sx12_of ho1, sx12_of ho2, e8, e16]
          all_goals rw [Nat.add_assoc]

set_option maxHeartbeats 4000000 in
/-- **A narrow level, forward** (parent height `h` in 6–8). -/
theorem glvl_narrow (oracle : Oracle) {k h o : Nat} (hc : CodeAt k (lvNarrow h o ++ bitRead 46)) (hk : k + 36 ≤ 5830)
    (h1 : 1 ≤ h) (h2 : h < 24) (ho : o + 16 < 2048) (ho8 : o % 8 = 0)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k)
    (lr : LR a) {P : Nat} (hP : P < 2 ^ 24) (h27 : a.get .x27 = BitVec.ofNat 64 P)
    {Xw : Nat} (h21 : a.get .x21 = BitVec.ofNat 64 (8 * Xw)) (hXw : 400 ≤ Xw) (hXw2 : Xw + 300 ≤ 2 ^ 33)
    {SB Bw c : Nat} (bb : BB SB Bw c a) (sm : SM SB Bw a.m) (hBw : 400 ≤ Bw) (hcap : Bw + (c + 46) / 64 < 2 ^ 33)
    {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * (k + 36) →
      (∀ g, g ∉ lvRegs → a'.get g = a.get g) → (∀ X, X < 320 ∨ 328 ≤ X → a'.m X = a.m X) →
      KB a'.m (P / 2 ^ h % 2) (narrowStore (oracle.compression (packWords8 (window a.m 320))))
        (sib3 a.m (Xw + o / 8) (BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ 46))) → BB SB Bw (c + 46) a' →
      Go oracle (st', rows ++ [.compression (packWords8 (window a.m 320))
        (oracle.compression (packWords8 (window a.m 320)))]) R) :
    Go oracle (st, rows) R := by
  obtain ⟨o, rfl⟩ : ∃ o', o = 8 * o' := ⟨o / 8, by omega⟩
  have hcA : CodeAt k (lvNarrow h (8 * o)) := hc.left
  have hcB : CodeAt (k + 18) (bitRead 46) := hc.right
  have hP64 : P < 18446744073709551616 := by omega
  have e36 : (2 : Nat) ^ 36 = 68719476736 := by norm_num
  have e33 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  have ho1 : 8 * o + 8 < 2048 := by omega
  have ho2 : 8 * o + 16 < 2048 := ho
  have e8 : Xw + (8 * o + 8) / 8 = Xw + 8 * o / 8 + 1 := by omega
  have e16 : Xw + (8 * o + 16) / 8 = Xw + 8 * o / 8 + 2 := by omega
  obtain ⟨x4, x5, x11, x13, x20, x26⟩ := lr
  have hops : ∀ x ∈ Dsts (lvNarrow h (8 * o)), x ∈ lvRegs := by
    simp [Dsts, dst, lvNarrow, pro, call0, copy3, lvRegs]
  have b22 : ∀ g, g ∈ [Reg.x22, .x23, .x24] → (crun oracle (a, rows) (lvNarrow h (8 * o))).1.get g = a.get g := by
    intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      exact crun_get_of_not_mem oracle _ _ _ (by simp [Dsts, dst, lvNarrow, pro, call0, copy3])
  rcases Nat.mod_two_eq_zero_or_one (P / 2 ^ h) with hq | hq <;>
  · have hm0 : ∀ X, X ≥ 400 → (crun oracle (a, rows) (lvNarrow h (8 * o))).1.m X = a.m X := by
      intro X hX
      simp only [lvNarrow, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, h21, x4, x5, x11, x13, x20, x26, hq, sx12_of ho, sx12_of ho1, sx12_of ho2]
    refine go_run oracle hs hpc rfl hcA (by show k + 18 ≤ 5830; omega) ?_ ?_
    · simp only [lvNarrow, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, h21, x4, x5, x11, x13, x20, x26, hq, CAV, avalid, Straight, sx12_of ho, sx12_of ho1, sx12_of ho2]
      all_goals omega
    intro st1 hs1 hpc1
    refine gbitread oracle hcB (by omega) (by norm_num) (by norm_num) (by decide) hs1 hpc1
      (D := 324 - 4 * (P / 2 ^ h % 2)) ?_ (by rw [hq]; norm_num) (BB.congr bb b22)
      (fun u hu => (hm0 (Bw + u) (by omega)).trans (sm u hu)) hcap ?_
    · rw [hq]
      simp only [lvNarrow, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, h21, x4, x5, x11, x13, x20, x26, hq]
    intro st2 a2 hs2 hpc2 hm bb2 hg
    simp only [hq, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd] at hm
    have erows : (crun oracle (a, rows) (lvNarrow h (8 * o))).2 = rows ++ [.compression (packWords8 (window a.m 320))
        (oracle.compression (packWords8 (window a.m 320)))] := by
      simp only [lvNarrow, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, x5, x11, x13, x20, x26, hq]
    rw [erows]
    refine hR st2 a2 hs2 (hpc2.trans (by omega)) (frame_two (ops := lvNarrow h (8 * o)) oracle rfl hops hg) ?_ ?_ bb2
    · intro X hX
      rw [hm]
      simp only [lvNarrow, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, h21, x4, x5, x11, x13, x20, x26, hq, sx12_of ho, sx12_of ho1, sx12_of ho2]
    · rw [hq]
      refine ⟨?_, ?_⟩
      · refine Eq.trans ?_ ((mask_norm _ _).trans (store_narrow _))
        unfold W4
        congr 1
        funext i
        rw [hm]
        fin_cases i <;>
        · simp only [lvNarrow, pro, call0, copy3, List.cons_append, List.nil_append, window, maskTop]
          c7run [h27, h21, x4, x5, x11, x13, x20, x26, hq, sx12_of ho, sx12_of ho1, sx12_of ho2]
      · unfold W4 sib3
        congr 1
        funext i
        rw [hm]
        fin_cases i <;>
        · simp only [lvNarrow, pro, call0, copy3, List.cons_append, List.nil_append, window]
          c7run [h27, h21, x4, x5, x11, x13, x20, x26, hq, sx12_of ho, sx12_of ho1, sx12_of ho2, e8, e16]
          all_goals rw [Nat.add_assoc]

set_option maxHeartbeats 4000000 in
/-- **Level 1, forward**: the full reply, and the level-1 sibling from record words 6–9. -/
theorem glvl_full (oracle : Oracle) {k : Nat} (hc : CodeAt k lvFull) (hk : k + 17 ≤ 5830)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k)
    (lr : LR a) {P : Nat} (hP : P < 2 ^ 24) (h27 : a.get .x27 = BitVec.ofNat 64 P)
    {Xw : Nat} (h21 : a.get .x21 = BitVec.ofNat 64 (8 * Xw)) (hXw : 400 ≤ Xw) (hXw2 : Xw + 300 ≤ 2 ^ 33)
    {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * (k + 17) →
      (∀ g, g ∉ lvRegs → a'.get g = a.get g) → (∀ X, X < 320 ∨ 328 ≤ X → a'.m X = a.m X) →
      (∀ g, g ∈ [Reg.x22, .x23, .x24] → a'.get g = a.get g) →
      KB a'.m (P / 2 % 2) (oracle.compression (packWords8 (window a.m 320))) (W4 a.m (Xw + 6)) →
      Go oracle (st', rows ++ [.compression (packWords8 (window a.m 320))
        (oracle.compression (packWords8 (window a.m 320)))]) R) :
    Go oracle (st, rows) R := by
  have hP64 : P < 18446744073709551616 := by omega
  have e36 : (2 : Nat) ^ 36 = 68719476736 := by norm_num
  have e33 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  obtain ⟨x4, x5, x11, x13, x20, x26⟩ := lr
  have hops : ∀ x ∈ Dsts lvFull, x ∈ lvRegs := by
    simp [Dsts, dst, lvFull, pro, call0, copy3, lvRegs]
  rcases Nat.mod_two_eq_zero_or_one (P / 2) with hq | hq <;>
  · refine go_run oracle hs hpc rfl hc (by show k + 17 ≤ 5830; omega) ?_ ?_
    · simp only [lvFull, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, h21, x5, x11, x13, x20, x26, hq, CAV, avalid, Straight]
      all_goals omega
    intro st1 hs1 hpc1
    have erows : (crun oracle (a, rows) lvFull).2 = rows ++ [.compression (packWords8 (window a.m 320))
        (oracle.compression (packWords8 (window a.m 320)))] := by
      simp only [lvFull, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, x5, x11, x13, x20, x26, hq]
    rw [erows]
    refine hR st1 _ hs1 hpc1 (fun g hg => crun_get_of_not_mem oracle _ _ g (fun h => hg (hops g h))) ?_ ?_ ?_
    · intro X hX
      simp only [lvFull, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, h21, x5, x11, x13, x20, x26, hq]
    · intro g hg
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl | rfl <;>
        exact crun_get_of_not_mem oracle _ _ _ (by simp [Dsts, dst, lvFull, pro, call0, copy3])
    · rw [hq]
      refine ⟨?_, ?_⟩
      · refine W4_of (fun i => ?_)
        fin_cases i <;>
        · simp only [lvFull, pro, call0, copy3, List.cons_append, List.nil_append]
          c7run [h27, h21, x5, x11, x13, x20, x26, hq]
      · unfold W4
        congr 1
        funext i
        fin_cases i <;>
        · simp only [lvFull, pro, call0, copy3, List.cons_append, List.nil_append, window]
          c7run [h27, h21, x5, x11, x13, x20, x26, hq]
          all_goals rw [Nat.add_assoc]

end CommitGolfCandidate.C9
