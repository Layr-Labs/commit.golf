import CommitGolfCandidate.C7Rec

/-! # C7: heights 17–24 (the cap tree) and acceptance

After the record loop every opened position has a graded path to its group root in
`CT(256 + g)`. The cap loop (words 5795–5807) recomputes every marked node `p < 256` from its
two children, records the call, and stores `narrowStore` of the reply. `cap_paths` turns the
final cap-table contents into the remaining eight narrow steps, ending at `CT(1)`, which the
final comparison equates with the input commitment. -/

namespace CommitGolfCandidate.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false

/-! ### Pure path completion -/

/-- The sibling of node `N`. -/
def sib (N : Nat) : Nat := if N % 2 = 0 then N + 1 else N - 1

theorem pack_ct (m : Memory) {N : Nat} (hN : 2 ≤ N) :
    packWords8 (window m (CTw (2 * (N / 2)))) = pathPair N (W4 m (CTw N)) (W4 m (CTw (sib N))) := by
  rw [pack8]
  unfold pathPair sib
  rcases Nat.mod_two_eq_zero_or_one N with h | h
  · rw [ite_eq_left h, ite_eq_left h]
    congr 2 <;> unfold CTw <;> omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 2 <;> unfold CTw <;> omega

theorem grade_narrow {x : Nat} (h : 17 ≤ x) : C2.T.Rows.grade x = .narrow := by
  unfold C2.T.Rows.grade
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  · rfl

/-- What the cap loop leaves for a marked node `p < 256`. -/
def CapDone (oracle : Oracle) (m : Memory) (rows : List PublicRow) (p : Nat) : Prop :=
  PublicRow.compression (packWords8 (window m (CTw (2 * p)))) (oracle.compression (packWords8 (window m (CTw (2 * p)))))
    ∈ rows ∧ W4 m (CTw p) = narrowStore (oracle.compression (packWords8 (window m (CTw (2 * p)))))

theorem W4_ct_lt {m : Memory} (ctb : CTB m) {n : Nat} (hn : n < 512) : (W4 m (CTw n)).toNat < 2 ^ 240 :=
  W4_lt (r := 48) (ctb n hn)

/-- One narrow step of the cap tree. -/
theorem cap_step (oracle : Oracle) (c : Ctx) {m : Memory} {rows : List PublicRow} (ctb : CTB m)
    (done : ∀ p, 1 ≤ p → p < 256 → C5.capMarked c.G p = true → CapDone oracle m rows p)
    {P : Nat} {leaf : State} {L N : Nat} (hL1 : 16 ≤ L) (hN : (LENGTH + P) / 2 ^ L = N) (hN1 : 2 ≤ N)
    (hN2 : N < 512) (cm : C5.capMarked c.G N = true)
    (path : C2.T.Rows.Path (GradedStep rows) (LENGTH + P) 0 L leaf (W4 m (CTw N))) :
    C2.T.Rows.Path (GradedStep rows) (LENGTH + P) 0 (L + 1) leaf (W4 m (CTw (N / 2))) ∧
      C5.capMarked c.G (N / 2) = true ∧ (LENGTH + P) / 2 ^ (L + 1) = N / 2 := by
  have cmp : C5.capMarked c.G (N / 2) = true := by
    rw [C6.cm_int c.G (p := N / 2) (by omega) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one N with h | h
    · rw [show 2 * (N / 2) = N by omega, cm, Bool.true_or]
    · rw [show 2 * (N / 2) + 1 = N by omega, cm, Bool.or_true]
  obtain ⟨hrow, hst⟩ := done (N / 2) (by omega) (by omega) cmp
  rw [pack_ct m hN1] at hrow hst
  refine ⟨path_snoc path ?_, cmp, ?_⟩
  · rw [hN]
    show StepAt _ (C2.T.Rows.grade (0 + L + 1)) _ _ _
    rw [grade_narrow (by omega)]
    refine ⟨W4 m (CTw (sib N)), _, hrow, u_pathPair _ _ _ (W4_ct_lt ctb hN2) (W4_ct_lt ctb ?_), hst⟩
    unfold sib; split <;> omega
  · rw [pow_succ, ← Nat.div_div_eq_div_mul, hN]

/-- **Heights 17–24.** From an opening to height 16 and the final cap table, a full graded
opening to `CT(1)`. -/
theorem cap_paths (oracle : Oracle) (c : Ctx) {m : Memory} {rows : List PublicRow} (mf : MF c m) (ctb : CTB m)
    (done : ∀ p, 1 ≤ p → p < 256 → C5.capMarked c.G p = true → CapDone oracle m rows p) {j : Nat} (hj : j < c.K)
    (o : Open16 oracle c rows j (W4 m (CTw (256 + c.grp j)))) :
    ∃ nonce : TwoPermutationPrototype.Words 2,
      C3PLeafRows rows oracle.compression oracle.permutation (c.pos j) nonce (c.vals j) ∧
      C2.T.Rows.Path (GradedStep rows) (LENGTH + (c.pos j).val) 0 24
        (c3pLeafDigest oracle.compression oracle.permutation (c.pos j) nonce (c.vals j)) (W4 m (CTw 1)) := by
  obtain ⟨nonce, leaf, p16⟩ := o
  refine ⟨nonce, leaf, ?_⟩
  have hP : (c.pos j).val < 2 ^ 24 := (c.pos j).isLt
  have n16 : (LENGTH + (c.pos j).val) / 2 ^ 16 = 256 + c.grp j := by
    unfold Ctx.grp
    generalize (c.pos j).val = P at hP ⊢
    show (2 ^ 24 + P) / 2 ^ 16 = 256 + P / 2 ^ 16
    omega
  have cm16 : C5.capMarked c.G (256 + c.grp j) = true := by
    rw [C6.cm_leaf _ (by omega)]
    exact decide_eq_true (mf.gmem j hj)
  have g := grp_lt c j
  obtain ⟨p17, cm17, n17⟩ := cap_step oracle c ctb done (L := 16) le_rfl n16 (by omega) (by omega) cm16 p16
  obtain ⟨p18, cm18, n18⟩ := cap_step oracle c ctb done (L := 17) (by omega) n17 (by omega) (by omega) cm17 p17
  obtain ⟨p19, cm19, n19⟩ := cap_step oracle c ctb done (L := 18) (by omega) n18 (by omega) (by omega) cm18 p18
  obtain ⟨p20, cm20, n20⟩ := cap_step oracle c ctb done (L := 19) (by omega) n19 (by omega) (by omega) cm19 p19
  obtain ⟨p21, cm21, n21⟩ := cap_step oracle c ctb done (L := 20) (by omega) n20 (by omega) (by omega) cm20 p20
  obtain ⟨p22, cm22, n22⟩ := cap_step oracle c ctb done (L := 21) (by omega) n21 (by omega) (by omega) cm21 p21
  obtain ⟨p23, cm23, n23⟩ := cap_step oracle c ctb done (L := 22) (by omega) n22 (by omega) (by omega) cm22 p22
  obtain ⟨p24, -, -⟩ := cap_step oracle c ctb done (L := 23) (by omega) n23 (by omega) (by omega) cm23 p23
  rwa [show (256 + c.grp j) / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 = 1 by omega] at p24

/-! ### The cap loop (words 5795–5807) -/

/-- **Cap-loop invariant** at word 5795, before node `n`: nodes above `n` are done. -/
structure CI (oracle : Oracle) (c : Ctx) (n : Nat) (a : AS) (rows : List PublicRow) : Prop where
  n1 : 1 ≤ n
  n2 : n ≤ 255
  mf : MF c a.m
  ctb : CTB a.m
  x4 : a.get .x4 = 16383#64
  x5 : a.get .x5 = 0#64
  x6 : a.get .x6 = BitVec.ofNat 64 n
  x7 : a.get .x7 = BitVec.ofNat 64 n
  x8 : a.get .x8 = BitVec.ofNat 64 (8 * CMw)
  x9 : a.get .x9 = BitVec.ofNat 64 (8 * CTw 0)
  x11 : a.get .x11 = 64#64
  x13 : a.get .x13 = 0#64
  paths : ∀ j < c.K, Open16 oracle c rows j (W4 a.m (CTw (256 + c.grp j)))
  done : ∀ p, n < p → p < 256 → C5.capMarked c.G p = true → CapDone oracle a.m rows p

/-- A full graded opening of position `j` against the context root. -/
def Open24 (oracle : Oracle) (c : Ctx) (rows : List PublicRow) (j : Nat) : Prop :=
  ∃ nonce : TwoPermutationPrototype.Words 2,
    C3PLeafRows rows oracle.compression oracle.permutation (c.pos j) nonce (c.vals j) ∧
    C2.T.Rows.Path (GradedStep rows) (LENGTH + (c.pos j).val) 0 24
      (c3pLeafDigest oracle.compression oracle.permutation (c.pos j) nonce (c.vals j)) c.root

/-- The accepting halt at word 5826, with every opening established. -/
def AccAt (oracle : Oracle) (c : Ctx) (d : Cfg) : Prop :=
  ∃ a', Sim d.1 a' ∧ d.1.pc.toNat = 4096 + 4 * 5826 ∧ a'.get .x5 = 1#64 ∧ a'.get .x10 = 0#64 ∧
    ∀ j < c.K, Open24 oracle c d.2 j

def CapNext (oracle : Oracle) (c : Ctx) (n : Nat) (d : Cfg) : Prop :=
  (∃ a', Sim d.1 a' ∧ d.1.pc.toNat = 4096 + 4 * 5795 ∧ CI oracle c (n - 1) a' d.2) ∨ AccAt oracle c d

theorem window_frame {n : Nat} {m m' : Memory} {s : Nat} (h : ∀ X, s ≤ X → X < s + n → m' X = m X) :
    (window m' s : Words n) = window m s := by
  funext i
  exact h _ (by omega) (by omega)

theorem dec_ofNat (n : Nat) (h1 : 1 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 (n + 18446744073709551615) = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-- Comparison of `CT(1)` with the commitment, one word. -/
theorem cmp_root (oracle : Oracle) {k i : Nat} {off : BitVec 21} (hi : i < 4)
    (hc : CodeAt k [.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * i)), .LD .x30 .x8 (BitVec.ofNat 12 (8 * i)),
      .BEQ .x29 .x30 8#13, .JAL .x0 off]) (hk : k + 3 < 5827)
    (hoff : (signExtend21 off).toNat = 4 * (5827 - (k + 3)))
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k)
    (x9 : a.get .x9 = BitVec.ofNat 64 (8 * CTw 0)) (x8 : a.get .x8 = BitVec.ofNat 64 (8 * CMw)) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * (k + 4) →
      (∀ g, g ≠ .x29 → g ≠ .x30 → a'.get g = a.get g) → a'.m = a.m → a.m (CTw 1 + i) = a.m (CMw + i) →
      Reach oracle (st', rows) R) :
    Reach oracle (st, rows) R := by
  have cL : CodeAt k [.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * i)), .LD .x30 .x8 (BitVec.ofNat 12 (8 * i))] :=
    hc.left (ys := [_, _])
  have cB : C6.prog.getD (k + 2) .ECALL = .BEQ .x29 .x30 8#13 := (hc.right (xs := [_, _])).head
  have cJ : C6.prog.getD (k + 3) .ECALL = .JAL .x0 off := (hc.right (xs := [_, _, _])).head
  have x9' : a.get .x9 = BitVec.ofNat 64 33548288 := x9
  have x8' : a.get .x8 = BitVec.ofNat 64 4294971392 := x8
  have e29 : (arun a [.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * i)), .LD .x30 .x8 (BitVec.ofNat 12 (8 * i))]).get
      .x29 = a.m (CTw 1 + i) := by
    unfold CTw
    interval_cases i <;> c7run [arun_cons, arun_nil, x9', x8']
  have e30 : (arun a [.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * i)), .LD .x30 .x8 (BitVec.ofNat 12 (8 * i))]).get
      .x30 = a.m (CMw + i) := by
    unfold CMw
    interval_cases i <;> c7run [arun_cons, arun_nil, x9', x8']
  have em : (arun a [.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * i)), .LD .x30 .x8 (BitVec.ofNat 12 (8 * i))]).m =
      a.m := by
    simp only [arun_cons, arun_nil, astep, AS.m_set]
  refine reach_arun_then oracle hs hpc rfl cL (by simp; omega) ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * (k + 2) := hpc1
  have hd := dstep_beq oracle (rows := rows) hs1 hpc1' (by omega) cB
  refine reach_br oracle hd hs1 (fun hcnd => ?_) (fun hcnd => ?_)
  · rw [e29, e30, beq_iff_eq] at hcnd
    refine hR _ _ (sim_setPC hs1 _) ?_ (fun g h1 h2 => ?_) em hcnd
    · rw [pc_setPC]; exact (pc_fwd hpc1' (d := 2) (by decide) (by omega)).trans (by omega)
    · exact arun_get_of_not_mem _ _ _ (by
        simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
          not_or]
        exact ⟨h1, h2⟩)
  · have hpc2 : (st1.setPC (st1.pc + 4)).pc.toNat = 4096 + 4 * (k + 3) := by
      rw [pc_setPC]; exact pc_next hpc1' (by omega)
    refine Reach.step (dstep_jal oracle (rows := rows) hpc2 (by omega) cJ) ?_
    refine reach_reject oracle (sim_setPC (sim_setPC hs1 _) _) ?_
    rw [pc_setPC]
    exact (pc_fwd hpc2 (d := 5827 - (k + 3)) hoff (by omega)).trans (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **Acceptance** (words 5808–5825): `CT(1)` equals the commitment, then the accepting halt. -/
theorem accept (oracle : Oracle) (c : Ctx) {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a)
    (hpc : st.pc.toNat = 4096 + 4 * 5808) (mf : MF c a.m) (ctb : CTB a.m)
    (x8 : a.get .x8 = BitVec.ofNat 64 (8 * CMw)) (x9 : a.get .x9 = BitVec.ofNat 64 (8 * CTw 0))
    (paths : ∀ j < c.K, Open16 oracle c rows j (W4 a.m (CTw (256 + c.grp j))))
    (done : ∀ p, 1 ≤ p → p < 256 → C5.capMarked c.G p = true → CapDone oracle a.m rows p) :
    Reach oracle (st, rows) (AccAt oracle c) := by
  have u0 : CodeAt 5808 [.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * 0)), .LD .x30 .x8 (BitVec.ofNat 12 (8 * 0)),
      .BEQ .x29 .x30 8#13, .JAL .x0 64#21] := codeAt_A (m := 929) (by rfl) (by decide)
  have u1 : CodeAt 5812 [.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * 1)), .LD .x30 .x8 (BitVec.ofNat 12 (8 * 1)),
      .BEQ .x29 .x30 8#13, .JAL .x0 48#21] := codeAt_A (m := 933) (by rfl) (by decide)
  have u2 : CodeAt 5816 [.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * 2)), .LD .x30 .x8 (BitVec.ofNat 12 (8 * 2)),
      .BEQ .x29 .x30 8#13, .JAL .x0 32#21] := codeAt_A (m := 937) (by rfl) (by decide)
  have u3 : CodeAt 5820 [.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * 3)), .LD .x30 .x8 (BitVec.ofNat 12 (8 * 3)),
      .BEQ .x29 .x30 8#13, .JAL .x0 16#21] := codeAt_A (m := 941) (by rfl) (by decide)
  have cE : CodeAt 5824 [.ADDI .x5 .x0 1#12, .ADDI .x10 .x0 0#12] := codeAt_A (m := 945) (by rfl) (by decide)
  refine cmp_root oracle (i := 0) (by decide) u0 (by decide) (by decide) hs hpc x9 x8 ?_
  intro s1 b1 hs1 hpc1 fr1 em1 q0
  have b1x8 := (fr1 .x8 (by decide) (by decide)).trans x8
  have b1x9 := (fr1 .x9 (by decide) (by decide)).trans x9
  refine cmp_root oracle (i := 1) (by decide) u1 (by decide) (by decide) hs1 hpc1 b1x9 b1x8 ?_
  intro s2 b2 hs2 hpc2 fr2 em2 q1
  have b2x8 := (fr2 .x8 (by decide) (by decide)).trans b1x8
  have b2x9 := (fr2 .x9 (by decide) (by decide)).trans b1x9
  refine cmp_root oracle (i := 2) (by decide) u2 (by decide) (by decide) hs2 hpc2 b2x9 b2x8 ?_
  intro s3 b3 hs3 hpc3 fr3 em3 q2
  have b3x8 := (fr3 .x8 (by decide) (by decide)).trans b2x8
  have b3x9 := (fr3 .x9 (by decide) (by decide)).trans b2x9
  refine cmp_root oracle (i := 3) (by decide) u3 (by decide) (by decide) hs3 hpc3 b3x9 b3x8 ?_
  intro s4 b4 hs4 hpc4 fr4 em4 q3
  rw [em3, em2, em1] at q3
  rw [em2, em1] at q2
  rw [em1] at q1
  have hroot : W4 a.m (CTw 1) = c.root := by
    rw [← mf.cm]
    refine W4_shift fun i hi => ?_
    interval_cases i
    · exact q0
    · exact q1
    · exact q2
    · exact q3
  refine reach_arun oracle hs4 hpc4 rfl cE (by decide) (by decide) ?_
  intro s5 hs5 hpc5
  refine ⟨_, hs5, hpc5, ?_, ?_, fun j hj => ?_⟩
  · c7run [arun_cons, arun_nil, BitVec.zero_add]
  · c7run [arun_cons, arun_nil, BitVec.zero_add]
  · have h := cap_paths oracle c mf ctb done hj (paths j hj)
    rw [hroot] at h
    exact h

/-! ### One cap-loop iteration -/

def capC : List Instr := [.ECALL, .LWU .x29 .x12 28#12, .AND .x29 .x29 .x4, .SW .x12 .x29 28#12]

set_option maxHeartbeats 2000000 in
/-- The node call of the cap loop and the 238-bit store of its reply. -/
theorem capcall_run (oracle : Oracle) (b : AS) (rows : List PublicRow) {C1 C2 : Nat} (h1 : C1 + 8 ≤ 2 ^ 33)
    (h2 : C2 + 4 ≤ 2 ^ 33) (x4 : b.get .x4 = 16383#64) (x5 : b.get .x5 = 0#64)
    (x10 : b.get .x10 = BitVec.ofNat 64 (8 * C1)) (x11 : b.get .x11 = 64#64)
    (x12 : b.get .x12 = BitVec.ofNat 64 (8 * C2)) (x13 : b.get .x13 = 0#64) :
    CValid oracle (b, rows) capC ∧
    (crun oracle (b, rows) capC).2 = rows ++
      [.compression (packWords8 (window b.m C1)) (oracle.compression (packWords8 (window b.m C1)))] ∧
    (∀ g, g ≠ .x29 → (crun oracle (b, rows) capC).1.get g = b.get g) ∧
    (∀ X, X < C2 ∨ C2 + 4 ≤ X → (crun oracle (b, rows) capC).1.m X = b.m X) ∧
    W4 (crun oracle (b, rows) capC).1.m C2 = narrowStore (oracle.compression (packWords8 (window b.m C1))) := by
  have h1' : C1 + 8 ≤ 8589934592 := h1
  have h2' : C2 + 4 ≤ 8589934592 := h2
  have h18 : 8 * C1 < 18446744073709551616 := by omega
  have h28 : 8 * C2 + 28 < 18446744073709551616 := by omega
  refine ⟨?_, ?_, fun g hg => crun_get_of_not_mem oracle _ _ g (by
    simp only [capC, Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil,
      or_false, or_self]
    exact hg), ?_, ?_⟩
  · simp only [capC]
    c7run [x4, x5, x10, x11, x12, x13, h1', h2', Nat.mul_mod_right, Nat.mul_add_mod, Nat.add_sub_cancel_left,
      true_or, Nat.sub_self, Nat.mul_zero]
  · simp only [capC]
    c7run [x4, x5, x10, x11, x12, x13, h1', h2', Nat.mul_mod_right, Nat.mul_add_mod, Nat.add_sub_cancel_left,
      true_or, Nat.sub_self, Nat.mul_zero]
  · intro X hX
    simp only [capC]
    c7run [x4, x5, x10, x11, x12, x13, h1', h2', Nat.mul_mod_right, Nat.mul_add_mod, Nat.add_sub_cancel_left,
      true_or, Nat.sub_self, Nat.mul_zero]
  · refine Eq.trans ?_ (store_narrow (oracle.compression (packWords8 (window b.m C1))))
    unfold W4
    congr 1
    funext i
    fin_cases i <;> simp only [capC, window, maskTop] <;>
      c7run [x4, x5, x10, x11, x12, x13, h1', h2', Nat.mul_mod_right, Nat.mul_add_mod, Nat.add_sub_cancel_left,
        true_or, Nat.sub_self, Nat.mul_zero]
    all_goals rfl

set_option maxRecDepth 20000 in
/-- Words 5805–5807: count down, loop or go on to the comparison. -/
theorem cap_tail (oracle : Oracle) (c : Ctx) {n : Nat} {st : MachineState} {b : AS} {rows : List PublicRow}
    (hs : Sim st b) (hpc : st.pc.toNat = 4096 + 4 * 5805) (n1 : 1 ≤ n) (n2 : n ≤ 255) (mf : MF c b.m)
    (ctb : CTB b.m) (x4 : b.get .x4 = 16383#64) (x5 : b.get .x5 = 0#64) (x6 : b.get .x6 = BitVec.ofNat 64 n)
    (x7 : b.get .x7 = BitVec.ofNat 64 n) (x8 : b.get .x8 = BitVec.ofNat 64 (8 * CMw))
    (x9 : b.get .x9 = BitVec.ofNat 64 (8 * CTw 0)) (x11 : b.get .x11 = 64#64) (x13 : b.get .x13 = 0#64)
    (paths : ∀ j < c.K, Open16 oracle c rows j (W4 b.m (CTw (256 + c.grp j))))
    (done : ∀ p, n - 1 < p → p < 256 → C5.capMarked c.G p = true → CapDone oracle b.m rows p) :
    Reach oracle (st, rows) (CapNext oracle c n) := by
  have c0 : CodeAt 5805 [.ADDI .x6 .x6 4095#12, .ADDI .x7 .x7 4095#12] := codeAt_A (m := 926) (by rfl) (by decide)
  have cB : C6.prog.getD 5807 .ECALL = .BNE .x7 .x0 8144#13 :=
    (codeAt_A (m := 928) (ops := [.BNE .x7 .x0 8144#13]) (by rfl) (by decide)).head
  have dn := dec_ofNat n n1 (by omega)
  refine reach_arun_then oracle hs hpc rfl c0 (by decide) ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 5807 := hpc1
  set b1 := arun b [.ADDI .x6 .x6 4095#12, .ADDI .x7 .x7 4095#12] with hb1
  have fr1 : ∀ g, g ≠ .x6 → g ≠ .x7 → b1.get g = b.get g := fun g h1 h2 =>
    arun_get_of_not_mem _ _ _ (by
      simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or]
      exact ⟨h1, h2⟩)
  have em1 : b1.m = b.m := by simp only [hb1, arun_cons, arun_nil, astep, AS.m_set]
  have e6 : b1.get .x6 = BitVec.ofNat 64 (n - 1) := by rw [hb1]; c7run [arun_cons, arun_nil, x6, x7, dn]
  have e7 : b1.get .x7 = BitVec.ofNat 64 (n - 1) := by rw [hb1]; c7run [arun_cons, arun_nil, x6, x7, dn]
  have hd := dstep_bne oracle (rows := rows) hs1 hpc1' (by decide) cB
  refine reach_br_tf oracle hd (fun hcnd => ?_) (fun hcnd => ?_)
  · rw [e7, AS.get_x0] at hcnd
    have hn : 1 ≤ n - 1 := by
      by_contra h
      rw [show n - 1 = 0 by omega] at hcnd
      simp at hcnd
    refine Or.inl ⟨b1, sim_setPC hs1 _, ?_, ⟨hn, by omega, by rw [em1]; exact mf, by rw [em1]; exact ctb,
      (fr1 _ (by decide) (by decide)).trans x4, (fr1 _ (by decide) (by decide)).trans x5, e6, e7,
      (fr1 _ (by decide) (by decide)).trans x8, (fr1 _ (by decide) (by decide)).trans x9,
      (fr1 _ (by decide) (by decide)).trans x11, (fr1 _ (by decide) (by decide)).trans x13,
      by rw [em1]; exact paths, by rw [em1]; exact done⟩⟩
    rw [pc_setPC]
    exact (pc_back hpc1' (d := 12) (by decide) (by decide) (by decide)).trans (by decide)
  · rw [e7, AS.get_x0] at hcnd
    have hn : n = 1 := by
      by_contra h
      have : BitVec.ofNat 64 (n - 1) ≠ 0#64 := by
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        simp at this
        omega
      simp [this] at hcnd
    have hpc2 : (st1.setPC (st1.pc + 4)).pc.toNat = 4096 + 4 * 5808 := by
      rw [pc_setPC]; exact pc_next hpc1' (by decide)
    refine Reach.mono (accept oracle c (sim_setPC hs1 _) hpc2 (by rw [em1]; exact mf) (by rw [em1]; exact ctb)
      ((fr1 _ (by decide) (by decide)).trans x8) ((fr1 _ (by decide) (by decide)).trans x9)
      (by rw [em1]; exact paths) (fun p h1 h2 h3 => by rw [em1]; exact done p (by omega) h2 h3))
      (fun d h => Or.inr h)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **One cap-loop iteration** (words 5795–5807). -/
theorem cap_body (oracle : Oracle) (c : Ctx) {n : Nat} {st : MachineState} {a : AS} {rows : List PublicRow}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 5795) (ci : CI oracle c n a rows) :
    Reach oracle (st, rows) (CapNext oracle c n) := by
  have n1 := ci.n1
  have n2 := ci.n2
  have c0 : CodeAt 5795 [.LBU .x28 .x6 0#12] := codeAt_A (m := 916) (by rfl) (by decide)
  have cB : C6.prog.getD 5796 .ECALL = .BEQ .x28 .x0 36#13 :=
    (codeAt_A (m := 917) (ops := [.BEQ .x28 .x0 36#13]) (by rfl) (by decide)).head
  have cS : CodeAt 5797 [.SLLI .x10 .x7 6#6, .ADD .x10 .x10 .x9, .SLLI .x12 .x7 5#6, .ADD .x12 .x12 .x9] :=
    codeAt_A (m := 918) (by rfl) (by decide)
  have cC : CodeAt 5801 capC := codeAt_A (m := 922) (by rfl) (by decide)
  refine reach_arun_then oracle hs hpc rfl c0 (by decide) ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 5796 := hpc1
  set a1 := arun a [.LBU .x28 .x6 0#12] with ha1
  have fr1 : ∀ g, g ≠ .x28 → a1.get g = a.get g := fun g h1 =>
    arun_get_of_not_mem _ _ _ (by
      simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false]
      exact h1)
  have em1 : a1.m = a.m := by simp only [ha1, arun_cons, arun_nil, astep, AS.m_set]
  have e28 : a1.get .x28 = (C6.b2 (C5.capMarked c.G n)).zeroExtend 64 := by
    rw [← ci.mf.marks n n1 (by omega), ha1]
    unfold mbA
    c7run [arun_cons, arun_nil, ci.x6, BitVec.add_zero]
  have hd := dstep_beq oracle (rows := rows) hs1 hpc1' (by decide) cB
  have x6' : a1.get .x6 = BitVec.ofNat 64 n := (fr1 _ (by decide)).trans ci.x6
  have x7' : a1.get .x7 = BitVec.ofNat 64 n := (fr1 _ (by decide)).trans ci.x7
  refine reach_br oracle hd hs1 (fun hcnd => ?_) (fun hcnd => ?_)
  · -- unmarked: nothing to do
    rw [e28, AS.get_x0] at hcnd
    have hcm : C5.capMarked c.G n = false := by
      cases h : C5.capMarked c.G n
      · rfl
      · rw [h] at hcnd; exact absurd hcnd (by decide)
    have hpc2 : (st1.setPC (st1.pc + signExtend13 36#13)).pc.toNat = 4096 + 4 * 5805 := by
      rw [pc_setPC]; exact (pc_fwd hpc1' (d := 9) (by decide) (by decide)).trans (by decide)
    refine cap_tail oracle c (sim_setPC hs1 _) hpc2 n1 n2 (by rw [em1]; exact ci.mf) (by rw [em1]; exact ci.ctb)
      ((fr1 _ (by decide)).trans ci.x4) ((fr1 _ (by decide)).trans ci.x5) x6' x7'
      ((fr1 _ (by decide)).trans ci.x8) ((fr1 _ (by decide)).trans ci.x9) ((fr1 _ (by decide)).trans ci.x11)
      ((fr1 _ (by decide)).trans ci.x13) (by rw [em1]; exact ci.paths) (fun p h1 h2 h3 => ?_)
    rw [em1]
    rcases Nat.lt_or_ge n p with h | h
    · exact ci.done p h h2 h3
    · rw [show p = n by omega, hcm] at h3
      exact absurd h3 (by decide)
  · -- marked: recompute the node
    rw [e28, AS.get_x0] at hcnd
    have hcm : C5.capMarked c.G n = true := by
      cases h : C5.capMarked c.G n
      · rw [h] at hcnd; exact absurd hcnd (by decide)
      · rfl
    have hpc2 : (st1.setPC (st1.pc + 4)).pc.toNat = 4096 + 4 * 5797 := by
      rw [pc_setPC]; exact pc_next hpc1' (by decide)
    refine reach_arun_then oracle (sim_setPC hs1 _) hpc2 rfl cS (by decide) ?_
    intro st2 hs2 hpc3
    set a2 := arun a1 [.SLLI .x10 .x7 6#6, .ADD .x10 .x10 .x9, .SLLI .x12 .x7 5#6, .ADD .x12 .x12 .x9] with ha2
    have fr2 : ∀ g, g ≠ .x10 → g ≠ .x12 → a2.get g = a1.get g := fun g h1 h2 =>
      arun_get_of_not_mem _ _ _ (by
        simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
          not_or]
        exact ⟨h1, h1, h2, h2⟩)
    have em2 : a2.m = a.m := by rw [← em1]; simp only [ha2, arun_cons, arun_nil, astep, AS.m_set]
    have x9' : a1.get .x9 = BitVec.ofNat 64 (8 * CTw 0) := (fr1 _ (by decide)).trans ci.x9
    have e10 : a2.get .x10 = BitVec.ofNat 64 (8 * CTw (2 * n)) := by
      rw [show 8 * CTw (2 * n) = n * 2 ^ 6 + 8 * CTw 0 by unfold CTw; omega, ha2]
      c7run [arun_cons, arun_nil, x7', x9']
    have e12 : a2.get .x12 = BitVec.ofNat 64 (8 * CTw n) := by
      rw [show 8 * CTw n = n * 2 ^ 5 + 8 * CTw 0 by unfold CTw; omega, ha2]
      c7run [arun_cons, arun_nil, x7', x9']
    have g : ∀ g, g ≠ .x10 → g ≠ .x12 → g ≠ .x28 → a2.get g = a.get g := fun g h1 h2 h3 =>
      (fr2 g h1 h2).trans (fr1 g h3)
    obtain ⟨cv, crows, cregs, cmo, cw⟩ := capcall_run oracle a2 rows (C1 := CTw (2 * n)) (C2 := CTw n)
      (by unfold CTw; omega) (by unfold CTw; omega) ((g _ (by decide) (by decide) (by decide)).trans ci.x4)
      ((g _ (by decide) (by decide) (by decide)).trans ci.x5) e10 ((g _ (by decide) (by decide) (by decide)).trans ci.x11)
      e12 ((g _ (by decide) (by decide) (by decide)).trans ci.x13)
    refine reach_run_then oracle hs2 hpc3 rfl cC (by decide) cv ?_
    intro st3 hs3 hpc4
    set a3 := (crun oracle (a2, rows) capC).1 with ha3
    have hw : (window a2.m (CTw (2 * n)) : Words 8) = window a.m (CTw (2 * n)) := by rw [em2]
    rw [hw] at crows cw
    have mo : ∀ X, X < CTw n ∨ CTw n + 4 ≤ X → a3.m X = a.m X := fun X hX => (cmo X hX).trans (by rw [em2])
    have win : ∀ p, n ≤ p → (window a3.m (CTw (2 * p)) : Words 8) = window a.m (CTw (2 * p)) := fun p hp =>
      window_frame fun X h1 h2 => mo X (by unfold CTw at *; omega)
    have reg : ∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → a3.get r = a.get r := fun r h1 h2 h3 h4 =>
      (cregs r h4).trans (g r h1 h2 h3)
    have hpc5 : st3.pc.toNat = 4096 + 4 * 5805 := hpc4
    rw [crows]
    have inc : ∀ x ∈ rows, x ∈ rows ++ [PublicRow.compression (packWords8 (window a.m (CTw (2 * n))))
        (oracle.compression (packWords8 (window a.m (CTw (2 * n)))))] := fun x hx => List.mem_append_left _ hx
    have fr : Frame a.m a3.m := fun X hX => mo X (by unfold CTw at hX ⊢; omega)
    have ctb3 : CTB a3.m := by
      intro p hp
      rcases Nat.lt_or_ge p n with h | h
      · rw [mo _ (Or.inl (by unfold CTw; omega))]; exact ci.ctb p hp
      · rcases Nat.eq_or_lt_of_le h with h | h
        · rw [← h]
          have t := top_lt_of_W4 (r := 46) (m := a3.m) (A := CTw n)
            (by rw [cw]; exact lt_of_lt_of_eq (narrowStore_lt _) (by norm_num))
          exact lt_of_lt_of_le t (by norm_num)
        · rw [mo _ (Or.inr (by unfold CTw; omega))]; exact ci.ctb p hp
    have paths3 : ∀ j < c.K, Open16 oracle c (rows ++ [PublicRow.compression
        (packWords8 (window a.m (CTw (2 * n)))) (oracle.compression (packWords8 (window a.m (CTw (2 * n)))))]) j
        (W4 a3.m (CTw (256 + c.grp j))) := fun j hj => by
      have e : W4 a3.m (CTw (256 + c.grp j)) = W4 a.m (CTw (256 + c.grp j)) :=
        W4_congr fun i hi => mo _ (Or.inr (by unfold CTw; omega))
      rw [e]
      exact (ci.paths j hj).mono inc
    have done3 : ∀ p, n - 1 < p → p < 256 → C5.capMarked c.G p = true → CapDone oracle a3.m (rows ++
        [PublicRow.compression (packWords8 (window a.m (CTw (2 * n))))
          (oracle.compression (packWords8 (window a.m (CTw (2 * n)))))]) p := by
      intro p h1 h2 h3
      unfold CapDone
      rw [win p (by omega)]
      rcases Nat.eq_or_lt_of_le (show n ≤ p by omega) with h | h
      · rw [← h]
        exact ⟨List.mem_append_right _ (List.mem_singleton_self _), cw⟩
      · obtain ⟨r1, r2⟩ := ci.done p h h2 h3
        refine ⟨inc _ r1, ?_⟩
        rw [← r2]
        exact W4_congr fun i hi => mo _ (Or.inr (by unfold CTw; omega))
    exact cap_tail oracle c hs3 hpc5 n1 n2 (ci.mf.frame fr) ctb3
      ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ci.x4)
      ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ci.x5)
      ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ci.x6)
      ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ci.x7)
      ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ci.x8)
      ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ci.x9)
      ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ci.x11)
      ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ci.x13) paths3 done3

end CommitGolfCandidate.C7
