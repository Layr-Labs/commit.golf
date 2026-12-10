import CommitGolfCandidate.C9GFr

/-! # C9 Phase C: the frontier exit, the cap loop and acceptance, forward and exact

After the frontier loop the stream must be exhausted (`s7 = 0`); for an honest proof it is. The
cap loop then recomputes every marked node `p < 256` from its two children; each child is a
marked node already recomputed, an opened group root, or a frontier node, so it holds its
honest heap value and so does `CT(p)`. Finally `CT(1)` is the honest root, which is the
commitment, and the checker accepts. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7 CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ### The heap at cap nodes -/

/-- Cap levels (parent in `[1, 256)`): the low 238 bits of the call on the two children. -/
theorem heap_step_cap (compress : Compression) (L : DigestTape) (C : Nat) (h1 : 2 ≤ C) (h2 : C < 512) :
    C8.gradedHeap compress L (C / 2) =
      narrowStore (compress (pathPair C (C8.gradedHeap compress L C) (C8.gradedHeap compress L (C ^^^ 1)))) := by
  rw [heap_nonhard compress L (by omega) (by rw [LENGTH_eq]; omega) (by omega)]
  have ha : C / 2 < LENGTH / 2 := by rw [LENGTH_eq]; omega
  have hb : C / 2 < 524288 := by omega
  unfold TwoPermutationPrototype.Hybrid.normalize
  rw [ite_eq_left ha, ite_eq_left hb, combine_pathPair]
  rfl

theorem cm_half {G : Finset Nat} {q : Nat} (h2 : 2 ≤ q) (h5 : q < 512) (hq : C5.capMarked G q = true) :
    C5.capMarked G (q / 2) = true := by
  rw [C6.cm_int G (p := q / 2) (by omega) (by omega)]
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · rw [show 2 * (q / 2) = q by omega, hq, Bool.true_or]
  · rw [show 2 * (q / 2) + 1 = q by omega, hq, Bool.or_true]

theorem cm_one {G : Finset Nat} : ∀ q, 1 ≤ q → q < 512 → C5.capMarked G q = true → C5.capMarked G 1 = true
  | q, h1, h5, hq => by
    rcases Nat.lt_or_ge q 2 with h | h
    · rwa [show q = 1 by omega] at hq
    · exact cm_one (q / 2) (by omega) (by omega) (cm_half h h5 hq)
termination_by q => q

/-! ### Cap-loop state -/

/-- **Cap-loop state** before node `n`: every frontier node and opened group root holds its honest
value, and so does every marked node above `n`. -/
structure GCI (hp : Nat → Digest) (c : Ctx) (n : Nat) (a : AS) : Prop where
  n1 : 1 ≤ n
  n2 : n ≤ 255
  mf : MF c a.m
  x4 : a.get .x4 = 16383#64
  x5 : a.get .x5 = 0#64
  x6 : a.get .x6 = BitVec.ofNat 64 n
  x7 : a.get .x7 = BitVec.ofNat 64 n
  x8 : a.get .x8 = BitVec.ofNat 64 (8 * CMw)
  x9 : a.get .x9 = BitVec.ofNat 64 (8 * CTw 0)
  x11 : a.get .x11 = 64#64
  x13 : a.get .x13 = 0#64
  ch : ∀ q, 2 ≤ q → q < 512 → (C6.fr c.G q = true ∨ (256 ≤ q ∧ C5.capMarked c.G q = true)) →
    W4 a.m (CTw q) = hp q
  done : ∀ p, n < p → p < 256 → C5.capMarked c.G p = true → W4 a.m (CTw p) = hp p

/-- The facts at the comparison (word 5808). -/
structure GCF (hp : Nat → Digest) (c : Ctx) (a : AS) : Prop where
  mf : MF c a.m
  x8 : a.get .x8 = BitVec.ofNat 64 (8 * CMw)
  x9 : a.get .x9 = BitVec.ofNat 64 (8 * CTw 0)
  done : ∀ p, 1 ≤ p → p < 256 → C5.capMarked c.G p = true → W4 a.m (CTw p) = hp p

def GCapNext (hp : Nat → Digest) (c : Ctx) (n : Nat) (d : Cfg) : Prop :=
  ∃ a, Sim d.1 a ∧ ((d.1.pc.toNat = 4096 + 4 * 5795 ∧ GCI hp c (n - 1) a) ∨
    (d.1.pc.toNat = 4096 + 4 * 5808 ∧ GCF hp c a))

/-! ### The frontier exit (words 5789–5794) -/

set_option maxRecDepth 20000 in
/-- **The frontier exit, forward**: the honest stream is exhausted, so the cap loop starts. -/
theorem gfr_exit (oracle : Oracle) (hp : Nat → Digest) (c : Ctx) {SB Bw : Nat} {st : MachineState} {a : AS}
    {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 5789)
    (gs : GFL oracle hp c SB Bw c.cnt a) (hSB : SB < 2 ^ (610 * c.K + frOff c c.cnt))
    (hsurj : ∀ q, 2 ≤ q → q < 512 → C6.fr c.G q = true → ∃ i < c.cnt, c.fl i = q)
    (hG : ∀ g ∈ c.G, ∃ j < c.K, 256 + c.grp j = g) :
    Go oracle (st, rows) (fun d => ∃ a', Sim d.1 a' ∧ d.1.pc.toNat = 4096 + 4 * 5795 ∧ GCI hp c 255 a') := by
  have cB : C6.prog.getD 5789 .ECALL = .BEQ .x23 .x0 8#13 :=
    (codeAt_A (m := 910) (ops := [.BEQ .x23 .x0 8#13]) (by rfl) (by decide)).head
  have cI : CodeAt 5791 [.ADDI .x11 .x0 64#12, .ADDI .x13 .x0 0#12, .ADDI .x7 .x0 255#12, .ADDI .x6 .x20 2303#12] :=
    codeAt_A (m := 912) (by rfl) (by decide)
  obtain ⟨u, nb, h22, h24, hnb, hcu, h23⟩ := gs.bb
  have z23 : a.get .x23 = 0#64 := by
    rw [h23, Nat.div_eq_of_lt hSB, Nat.zero_mod]
  have hd := dstep_beq oracle (rows := rows) hs hpc (by decide) cB
  rw [z23, AS.get_x0] at hd
  refine Go.step (by rw [hd]) ?_
  have hpc2 : (st.setPC (st.pc + signExtend13 8#13)).pc.toNat = 4096 + 4 * 5791 := by
    rw [pc_setPC]; exact (pc_fwd hpc (d := 2) (by decide) (by decide)).trans (by decide)
  refine go_arun oracle (sim_setPC hs _) hpc2 rfl cI (by decide) (by simp [AValid, avalid]) ?_
  intro s1 hs1 hpc1
  set b := arun a [.ADDI .x11 .x0 64#12, .ADDI .x13 .x0 0#12, .ADDI .x7 .x0 255#12, .ADDI .x6 .x20 2303#12]
    with hb
  have fr1 : ∀ g, g ≠ .x11 → g ≠ .x13 → g ≠ .x7 → g ≠ .x6 → b.get g = a.get g := fun g h1 h2 h3 h4 =>
    arun_get_of_not_mem _ _ _ (by
      simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or]
      exact ⟨h1, h2, h3, h4⟩)
  have em : b.m = a.m := by simp only [hb, arun_cons, arun_nil, astep, AS.m_set]
  have x20 := gs.x20
  refine Go.done ⟨b, hs1, hpc1, ⟨by norm_num, le_rfl, by rw [em]; exact gs.mf,
    (fr1 _ (by decide) (by decide) (by decide) (by decide)).trans gs.x4,
    (fr1 _ (by decide) (by decide) (by decide) (by decide)).trans gs.x5, ?_, ?_,
    (fr1 _ (by decide) (by decide) (by decide) (by decide)).trans gs.x8,
    (fr1 _ (by decide) (by decide) (by decide) (by decide)).trans gs.x9, ?_, ?_, fun q h1 h2 hq => ?_,
    fun p h1 h2 _ => absurd h2 (by omega)⟩⟩
  · rw [hb]; c7run [arun_cons, arun_nil, x20]
  · rw [hb]; c7run [arun_cons, arun_nil, x20]
  · rw [hb]; c7run [arun_cons, arun_nil, x20]
  · rw [hb]; c7run [arun_cons, arun_nil, x20]
  · rw [em]
    rcases hq with hq | ⟨h256, hq⟩
    · obtain ⟨i, hi, rfl⟩ := hsurj q h1 h2 hq
      exact gs.fv i hi
    · rw [C6.cm_leaf _ h256] at hq
      obtain ⟨j, hj, rfl⟩ := hG q (of_decide_eq_true hq)
      exact gs.ct j hj

/-! ### The cap loop (words 5795–5807) -/

/-- Both children of a marked node `n < 256` hold their honest values. -/
theorem gci_child {hp : Nat → Digest} {c : Ctx} {n : Nat} {a : AS} (ci : GCI hp c n a)
    (hcm : C5.capMarked c.G n = true) {q : Nat} (hq : q = 2 * n ∨ q = 2 * n + 1) : W4 a.m (CTw q) = hp q := by
  have n1 := ci.n1
  have n2 := ci.n2
  cases h : C5.capMarked c.G q with
  | true =>
    rcases Nat.lt_or_ge q 256 with hl | hl
    · exact ci.done q (by omega) hl h
    · exact ci.ch q (by omega) (by omega) (Or.inr ⟨hl, h⟩)
  | false =>
    refine ci.ch q (by omega) (by omega) (Or.inl ?_)
    unfold C6.fr
    rw [h, show q / 2 = n by omega, hcm]
    rfl

set_option maxRecDepth 20000 in
/-- Words 5805–5807, forward: count down, loop or go on to the comparison. -/
theorem gcap_tail (oracle : Oracle) (hp : Nat → Digest) (c : Ctx) {n : Nat} {st : MachineState} {b : AS}
    {rows : List PublicRow} (hs : Sim st b) (hpc : st.pc.toNat = 4096 + 4 * 5805) (n1 : 1 ≤ n) (n2 : n ≤ 255)
    (mf : MF c b.m) (x4 : b.get .x4 = 16383#64) (x5 : b.get .x5 = 0#64) (x6 : b.get .x6 = BitVec.ofNat 64 n)
    (x7 : b.get .x7 = BitVec.ofNat 64 n) (x8 : b.get .x8 = BitVec.ofNat 64 (8 * CMw))
    (x9 : b.get .x9 = BitVec.ofNat 64 (8 * CTw 0)) (x11 : b.get .x11 = 64#64) (x13 : b.get .x13 = 0#64)
    (ch : ∀ q, 2 ≤ q → q < 512 → (C6.fr c.G q = true ∨ (256 ≤ q ∧ C5.capMarked c.G q = true)) →
      W4 b.m (CTw q) = hp q)
    (done : ∀ p, n - 1 < p → p < 256 → C5.capMarked c.G p = true → W4 b.m (CTw p) = hp p) :
    Go oracle (st, rows) (GCapNext hp c n) := by
  have c0 : CodeAt 5805 [.ADDI .x6 .x6 4095#12, .ADDI .x7 .x7 4095#12] := codeAt_A (m := 926) (by rfl) (by decide)
  have cB : C6.prog.getD 5807 .ECALL = .BNE .x7 .x0 8144#13 :=
    (codeAt_A (m := 928) (ops := [.BNE .x7 .x0 8144#13]) (by rfl) (by decide)).head
  have dn := dec_ofNat n n1 (by omega)
  refine go_arun oracle hs hpc rfl c0 (by decide) (by simp [AValid, avalid]) ?_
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
  rw [e7, AS.get_x0] at hd
  refine go_br oracle hd (fun hcnd => ?_) (fun hcnd => ?_)
  · have hn : 1 ≤ n - 1 := by
      by_contra h
      rw [show n - 1 = 0 by omega] at hcnd
      simp at hcnd
    refine Go.done ⟨b1, sim_setPC hs1 _, Or.inl ⟨?_, ⟨hn, by omega, by rw [em1]; exact mf,
      (fr1 _ (by decide) (by decide)).trans x4, (fr1 _ (by decide) (by decide)).trans x5, e6, e7,
      (fr1 _ (by decide) (by decide)).trans x8, (fr1 _ (by decide) (by decide)).trans x9,
      (fr1 _ (by decide) (by decide)).trans x11, (fr1 _ (by decide) (by decide)).trans x13,
      by rw [em1]; exact ch, by rw [em1]; exact done⟩⟩⟩
    rw [pc_setPC]
    exact (pc_back hpc1' (d := 12) (by decide) (by decide) (by decide)).trans (by decide)
  · have hn : n = 1 := by
      by_contra h
      have : BitVec.ofNat 64 (n - 1) ≠ 0#64 := by
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        simp at this
        omega
      simp [this] at hcnd
    refine Go.done ⟨b1, sim_setPC hs1 _, Or.inr ⟨?_, ⟨by rw [em1]; exact mf,
      (fr1 _ (by decide) (by decide)).trans x8, (fr1 _ (by decide) (by decide)).trans x9,
      fun p h1 h2 h3 => by rw [em1]; exact done p (by omega) h2 h3⟩⟩⟩
    rw [pc_setPC]
    exact pc_next hpc1' (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **One cap-loop iteration, forward and exact** (words 5795–5807). -/
theorem gcap_body (oracle : Oracle) (L : DigestTape) (c : Ctx) {n : Nat} {st : MachineState} {a : AS}
    {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 5795)
    (ci : GCI (C8.gradedHeap oracle.compression L) c n a) :
    Go oracle (st, rows) (GCapNext (C8.gradedHeap oracle.compression L) c n) := by
  have n1 := ci.n1
  have n2 := ci.n2
  have c0 : CodeAt 5795 [.LBU .x28 .x6 0#12] := codeAt_A (m := 916) (by rfl) (by decide)
  have cB : C6.prog.getD 5796 .ECALL = .BEQ .x28 .x0 36#13 :=
    (codeAt_A (m := 917) (ops := [.BEQ .x28 .x0 36#13]) (by rfl) (by decide)).head
  have cS : CodeAt 5797 [.SLLI .x10 .x7 6#6, .ADD .x10 .x10 .x9, .SLLI .x12 .x7 5#6, .ADD .x12 .x12 .x9] :=
    codeAt_A (m := 918) (by rfl) (by decide)
  have cC : CodeAt 5801 capC := codeAt_A (m := 922) (by rfl) (by decide)
  have hv0 : AValid a [.LBU .x28 .x6 0#12] := by
    refine ⟨?_, trivial⟩
    show (ea a .x6 0#12).toNat + 1 ≤ 2 ^ 36
    unfold ea
    rw [ci.x6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat]
    omega
  refine go_arun oracle hs hpc rfl c0 (by decide) hv0 ?_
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
  refine go_br oracle hd (fun hcnd => ?_) (fun hcnd => ?_)
  · -- unmarked: nothing to do
    rw [e28, AS.get_x0] at hcnd
    have hcm : C5.capMarked c.G n = false := by
      cases h : C5.capMarked c.G n
      · rfl
      · rw [h] at hcnd; exact absurd hcnd (by decide)
    have hpc2 : (st1.setPC (st1.pc + signExtend13 36#13)).pc.toNat = 4096 + 4 * 5805 := by
      rw [pc_setPC]; exact (pc_fwd hpc1' (d := 9) (by decide) (by decide)).trans (by decide)
    refine gcap_tail oracle _ c (sim_setPC hs1 _) hpc2 n1 n2 (by rw [em1]; exact ci.mf)
      ((fr1 _ (by decide)).trans ci.x4) ((fr1 _ (by decide)).trans ci.x5) x6' x7'
      ((fr1 _ (by decide)).trans ci.x8) ((fr1 _ (by decide)).trans ci.x9) ((fr1 _ (by decide)).trans ci.x11)
      ((fr1 _ (by decide)).trans ci.x13) (by rw [em1]; exact ci.ch) (fun p h1 h2 h3 => ?_)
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
    refine go_arun oracle (sim_setPC hs1 _) hpc2 rfl cS (by decide) (by simp [AValid, avalid]) ?_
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
    have x4 := (g _ (by decide) (by decide) (by decide)).trans ci.x4
    have x5 := (g _ (by decide) (by decide) (by decide)).trans ci.x5
    have x11 := (g _ (by decide) (by decide) (by decide)).trans ci.x11
    have x13 := (g _ (by decide) (by decide) (by decide)).trans ci.x13
    obtain ⟨-, crows, cregs, cmo, cw⟩ := capcall_run oracle a2 rows (C1 := CTw (2 * n)) (C2 := CTw n)
      (by unfold CTw; omega) (by unfold CTw; omega) x4 x5 e10 x11 e12 x13
    have hcav : CAV oracle (a2, rows) capC := by
      have h1' : CTw (2 * n) + 8 ≤ 8589934592 := by unfold CTw; omega
      have h2' : CTw n + 4 ≤ 8589934592 := by unfold CTw; omega
      have h28 : 8 * CTw n + 28 < 18446744073709551616 := by omega
      simp only [capC]
      c7run [x4, x5, e10, x11, e12, x13, h1', h2', Nat.mul_mod_right, Nat.mul_add_mod, Nat.add_sub_cancel_left,
        true_or, Nat.sub_self, Nat.mul_zero, CAV, avalid, Straight]
      all_goals omega
    refine go_run oracle hs2 hpc3 rfl cC (by decide) hcav ?_
    intro st3 hs3 hpc4
    set a3 := (crun oracle (a2, rows) capC).1 with ha3
    have hw : (window a2.m (CTw (2 * n)) : Words 8) = window a.m (CTw (2 * n)) := by rw [em2]
    rw [hw] at cw
    have mo : ∀ X, X < CTw n ∨ CTw n + 4 ≤ X → a3.m X = a.m X := fun X hX => (cmo X hX).trans (by rw [em2])
    have reg : ∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → a3.get r = a.get r := fun r h1 h2 h3 h4 =>
      (cregs r h4).trans (g r h1 h2 h3)
    have hpc5 : st3.pc.toNat = 4096 + 4 * 5805 := hpc4
    have fr : Frame a.m a3.m := fun X hX => mo X (by unfold CTw at hX ⊢; omega)
    -- the new node value
    have hval : W4 a3.m (CTw n) = C8.gradedHeap oracle.compression L n := by
      rw [cw]
      have pk := pack_ct a.m (N := 2 * n) (by omega)
      rw [show 2 * (2 * n / 2) = 2 * n by omega] at pk
      have hsib : sib (2 * n) = 2 * n + 1 := by unfold sib; rw [ite_eq_left (by omega)]
      rw [pk, hsib, gci_child ci hcm (Or.inl rfl), gci_child ci hcm (Or.inr rfl)]
      have hs := heap_step_cap oracle.compression L (2 * n) (by omega) (by omega)
      rw [show 2 * n / 2 = n by omega, xor1_even (by omega)] at hs
      exact hs.symm
    refine gcap_tail oracle _ c hs3 hpc5 n1 n2 (ci.mf.frame fr)
      ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ci.x4)
      ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ci.x5)
      ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ci.x6)
      ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ci.x7)
      ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ci.x8)
      ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ci.x9)
      ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ci.x11)
      ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ci.x13) (fun q h1 h2 hq => ?_)
      (fun p h1 h2 h3 => ?_)
    · have hne : q ≠ n := by
        rintro rfl
        rcases hq with hq | ⟨hl, _⟩
        · unfold C6.fr at hq
          rw [hcm] at hq
          simp at hq
        · omega
      rw [ct_frame hne mo]
      exact ci.ch q h1 h2 hq
    · rcases Nat.eq_or_lt_of_le (show n ≤ p by omega) with h | h
      · rw [← h]; exact hval
      · rw [ct_frame (show p ≠ n by omega) mo]
        exact ci.done p h h2 h3

/-! ### Acceptance (words 5808–5826) -/

set_option maxRecDepth 20000 in
/-- One word of the root comparison, forward: equal words fall through to the next comparison. -/
theorem gcmp_root (oracle : Oracle) {k i : Nat} {off : BitVec 21} (hi : i < 4)
    (hc : CodeAt k [.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * i)), .LD .x30 .x8 (BitVec.ofNat 12 (8 * i)),
      .BEQ .x29 .x30 8#13, .JAL .x0 off]) (hk : k + 3 < 5827)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k)
    (x9 : a.get .x9 = BitVec.ofNat 64 (8 * CTw 0)) (x8 : a.get .x8 = BitVec.ofNat 64 (8 * CMw))
    (heq : a.m (CTw 1 + i) = a.m (CMw + i)) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * (k + 4) →
      (∀ g, g ≠ .x29 → g ≠ .x30 → a'.get g = a.get g) → a'.m = a.m → Go oracle (st', rows) R) :
    Go oracle (st, rows) R := by
  have cL : CodeAt k [.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * i)), .LD .x30 .x8 (BitVec.ofNat 12 (8 * i))] :=
    hc.left (ys := [_, _])
  have cB : C6.prog.getD (k + 2) .ECALL = .BEQ .x29 .x30 8#13 := (hc.right (xs := [_, _])).head
  have x9' : a.get .x9 = BitVec.ofNat 64 33548288 := x9
  have x8' : a.get .x8 = BitVec.ofNat 64 4294971392 := x8
  set ops : List Instr := [.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * i)), .LD .x30 .x8 (BitVec.ofNat 12 (8 * i))]
    with hops
  have e29 : (arun a ops).get .x29 = a.m (CTw 1 + i) := by
    unfold CTw
    interval_cases i <;> c7run [hops, arun_cons, arun_nil, x9', x8']
  have e30 : (arun a ops).get .x30 = a.m (CMw + i) := by
    unfold CMw
    interval_cases i <;> c7run [hops, arun_cons, arun_nil, x9', x8']
  have em : (arun a ops).m = a.m := by
    simp only [hops, arun_cons, arun_nil, astep, AS.m_set]
  have e8 : (astep a (.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * i)))).get .x8 = a.get .x8 :=
    astep_get_other _ _ _ (by simp [dst])
  have hv : AValid a ops := by
    rw [hops]
    refine ⟨?_, ?_, trivial⟩
    · simp only [avalid, ea, x9', sx12_of (show 32 + 8 * i < 2048 by omega), BitVec.ofNat_add_ofNat,
        BitVec.toNat_ofNat]
      omega
    · simp only [avalid, ea, e8, x8', sx12_of (show 8 * i < 2048 by omega), BitVec.ofNat_add_ofNat,
        BitVec.toNat_ofNat]
      omega
  refine go_arun oracle hs hpc rfl cL (by simp [hops]; omega) hv ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * (k + 2) := hpc1
  have hd := dstep_beq oracle (rows := rows) hs1 hpc1' (by omega) cB
  rw [e29, e30, heq, beq_self_eq_true] at hd
  refine Go.step (by rw [hd]) ?_
  refine hR _ _ (sim_setPC hs1 _) ?_ (fun g h1 h2 => ?_) em
  · rw [pc_setPC]; exact (pc_fwd hpc1' (d := 2) (by decide) (by omega)).trans (by omega)
  · exact arun_get_of_not_mem _ _ _ (by
      simp only [hops, Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or]
      exact ⟨h1, h2⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **Acceptance, forward**: `CT(1)` is the honest root, which is the commitment. -/
theorem gaccept (oracle : Oracle) (hp : Nat → Digest) (c : Ctx) {st : MachineState} {a : AS}
    {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 5808) (cf : GCF hp c a)
    (hK : 1 ≤ c.K) (hroot : hp 1 = c.root) : Go oracle (st, rows) (Acc img) := by
  have u0 : CodeAt 5808 [.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * 0)), .LD .x30 .x8 (BitVec.ofNat 12 (8 * 0)),
      .BEQ .x29 .x30 8#13, .JAL .x0 64#21] := codeAt_A (m := 929) (by rfl) (by decide)
  have u1 : CodeAt 5812 [.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * 1)), .LD .x30 .x8 (BitVec.ofNat 12 (8 * 1)),
      .BEQ .x29 .x30 8#13, .JAL .x0 48#21] := codeAt_A (m := 933) (by rfl) (by decide)
  have u2 : CodeAt 5816 [.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * 2)), .LD .x30 .x8 (BitVec.ofNat 12 (8 * 2)),
      .BEQ .x29 .x30 8#13, .JAL .x0 32#21] := codeAt_A (m := 937) (by rfl) (by decide)
  have u3 : CodeAt 5820 [.LD .x29 .x9 (BitVec.ofNat 12 (32 + 8 * 3)), .LD .x30 .x8 (BitVec.ofNat 12 (8 * 3)),
      .BEQ .x29 .x30 8#13, .JAL .x0 16#21] := codeAt_A (m := 941) (by rfl) (by decide)
  have cE : CodeAt 5824 [.ADDI .x5 .x0 1#12, .ADDI .x10 .x0 0#12] := codeAt_A (m := 945) (by rfl) (by decide)
  have c26 : C6.prog.getD 5826 .ECALL = .ECALL :=
    (codeAt_A (m := 947) (ops := [.ECALL]) (by rfl) (by decide)).head
  -- `CT(1)` equals the commitment, word by word
  have hm1 : C5.capMarked c.G 1 = true := by
    have g0 := cf.mf.gmem 0 (by omega)
    have gl := cf.mf.gok _ g0
    refine cm_one (256 + c.grp 0) (by omega) (by omega) ?_
    rw [C6.cm_leaf _ (by omega)]
    exact decide_eq_true g0
  have w1 : W4 a.m (CTw 1) = c.root := (cf.done 1 le_rfl (by norm_num) hm1).trans hroot
  have q : ∀ i, i < 4 → a.m (CTw 1 + i) = a.m (CMw + i) := fun i hi =>
    (W4_word w1 ⟨i, hi⟩).trans (W4_word cf.mf.cm ⟨i, hi⟩).symm
  refine gcmp_root oracle (i := 0) (by decide) u0 (by decide) hs hpc cf.x9 cf.x8 (q 0 (by decide)) ?_
  intro s1 b1 hs1 hpc1 fr1 em1
  have b1x8 := (fr1 .x8 (by decide) (by decide)).trans cf.x8
  have b1x9 := (fr1 .x9 (by decide) (by decide)).trans cf.x9
  refine gcmp_root oracle (i := 1) (by decide) u1 (by decide) hs1 hpc1 b1x9 b1x8 (by rw [em1]; exact q 1 (by decide)) ?_
  intro s2 b2 hs2 hpc2 fr2 em2
  have b2x8 := (fr2 .x8 (by decide) (by decide)).trans b1x8
  have b2x9 := (fr2 .x9 (by decide) (by decide)).trans b1x9
  refine gcmp_root oracle (i := 2) (by decide) u2 (by decide) hs2 hpc2 b2x9 b2x8
    (by rw [em2, em1]; exact q 2 (by decide)) ?_
  intro s3 b3 hs3 hpc3 fr3 em3
  have b3x8 := (fr3 .x8 (by decide) (by decide)).trans b2x8
  have b3x9 := (fr3 .x9 (by decide) (by decide)).trans b2x9
  refine gcmp_root oracle (i := 3) (by decide) u3 (by decide) hs3 hpc3 b3x9 b3x8
    (by rw [em3, em2, em1]; exact q 3 (by decide)) ?_
  intro s4 b4 hs4 hpc4 _ _
  refine go_arun oracle hs4 hpc4 rfl cE (by decide) (by simp [AValid, avalid]) ?_
  intro s5 hs5 hpc5
  have hpc5' : s5.pc.toNat = 4096 + 4 * 5826 := hpc5
  have x5 : (arun b4 [.ADDI .x5 .x0 1#12, .ADDI .x10 .x0 0#12]).get .x5 = 1#64 := by
    c7run [arun_cons, arun_nil, BitVec.zero_add]
  have x10 : (arun b4 [.ADDI .x5 .x0 1#12, .ADDI .x10 .x0 0#12]).get .x10 = 0#64 := by
    c7run [arun_cons, arun_nil, BitVec.zero_add]
  exact Go.done ⟨fetch_at hpc5' (by decide) c26, (hs5.1 .x5).trans x5, (hs5.1 .x10).trans x10⟩

/-! ### The cap loop and acceptance, composed -/

theorem gcap_loop (oracle : Oracle) (L : DigestTape) (c : Ctx) (hK : 1 ≤ c.K)
    (hroot : C8.gradedHeap oracle.compression L 1 = c.root) :
    ∀ (n : Nat) (st : MachineState) (a : AS) (rows : List PublicRow), Sim st a →
      st.pc.toNat = 4096 + 4 * 5795 → GCI (C8.gradedHeap oracle.compression L) c n a →
      Go oracle (st, rows) (Acc img)
  | n, st, a, rows, hs, hpc, ci => by
    refine Go.bind (gcap_body oracle L c hs hpc ci) fun d h => ?_
    obtain ⟨st', rows'⟩ := d
    obtain ⟨a', hs', (⟨hpc', ci'⟩ | ⟨hpc', cf⟩)⟩ := h
    · have := ci.n1
      exact gcap_loop oracle L c hK hroot (n - 1) st' a' rows' hs' hpc' ci'
    · exact gaccept oracle _ c hs' hpc' cf hK hroot
termination_by n => n
decreasing_by have := ci.n1; omega

end CommitGolfCandidate.C9
