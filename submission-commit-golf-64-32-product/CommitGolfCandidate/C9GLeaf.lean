import CommitGolfCandidate.C9GHard

/-! # C9 Phase C: the leaf block, forward and exact

Forward versions of C7's `leaf_even` and `leaf_odd`: the machine reaches the first path level, the
leaf half of `KB` holds the leaf digest of the record's salt and the opened value, and the other
half holds exactly the level-0 sibling from record words 2–5. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7 CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- Instructions with no memory access (the only ones in `leafA` and `permCall`). -/
def NoMem : Instr → Bool
  | .ADDI .. => true
  | .ECALL => true
  | _ => false

theorem avalid_nomem (a : AS) (i : Instr) (h : NoMem i = true) : avalid a i := by
  cases i <;> first | trivial | simp [NoMem] at h

theorem cav_of_cvalid (oracle : Oracle) : ∀ (ops : List Instr) (c : AS × List PublicRow),
    ops.all NoMem = true → CValid oracle c ops → CAV oracle c ops
  | [], _, _, _ => trivial
  | i :: is, c, hn, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at hn
    exact ⟨fun _ => avalid_nomem c.1 i hn.1, hv.1, cav_of_cvalid oracle is _ hn.2 hv.2⟩

set_option maxHeartbeats 10000000 in
theorem leafEB1_aval (b : AS) {Vw Xw : Nat} (x20 : b.get .x20 = 2048#64) (x21 : b.get .x21 = BitVec.ofNat 64 (8 * Xw))
    (x25 : b.get .x25 = BitVec.ofNat 64 (8 * Vw)) (hVw' : Vw + 32 ≤ 2 ^ 33) (hXw' : Xw + 6 ≤ 2 ^ 33) :
    AValid b leafEB1 := by
  have hV8 : 8 * Vw + 256 < 18446744073709551616 := by omega
  have hX8 : 8 * Xw + 48 < 18446744073709551616 := by omega
  have e36 : (2 : Nat) ^ 36 = 68719476736 := by norm_num
  have e33 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  simp only [leafEB1]
  c7run [x20, x21, x25, AValid, avalid]
  all_goals omega

set_option maxHeartbeats 10000000 in
theorem leafOB1_aval (b : AS) {Vw Xw : Nat} (x20 : b.get .x20 = 2048#64) (x21 : b.get .x21 = BitVec.ofNat 64 (8 * Xw))
    (x25 : b.get .x25 = BitVec.ofNat 64 (8 * Vw)) (hVw' : Vw + 32 ≤ 2 ^ 33) (hXw' : Xw + 6 ≤ 2 ^ 33) :
    AValid b leafOB1 := by
  have hV8 : 8 * Vw + 256 < 18446744073709551616 := by omega
  have hX8 : 8 * Xw + 48 < 18446744073709551616 := by omega
  have e36 : (2 : Nat) ^ 36 = 68719476736 := by norm_num
  have e33 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  simp only [leafOB1]
  c7run [x20, x21, x25, AValid, avalid]
  all_goals omega

theorem leafEC_aval (b : AS) {Xw : Nat} (x20 : b.get .x20 = 2048#64) (x21 : b.get .x21 = BitVec.ofNat 64 (8 * Xw))
    (hXw' : Xw + 6 ≤ 2 ^ 33) : AValid b leafEC := by
  have hX8 : 8 * Xw + 48 < 18446744073709551616 := by omega
  have e36 : (2 : Nat) ^ 36 = 68719476736 := by norm_num
  have e33 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  simp only [leafEC]
  c7run [x20, x21, AValid, avalid]
  all_goals omega

theorem leafOC_aval (b : AS) {Xw : Nat} (x20 : b.get .x20 = 2048#64) (x21 : b.get .x21 = BitVec.ofNat 64 (8 * Xw))
    (hXw' : Xw + 6 ≤ 2 ^ 33) : AValid b leafOC := by
  have hX8 : 8 * Xw + 48 < 18446744073709551616 := by omega
  have e36 : (2 : Nat) ^ 36 = 68719476736 := by norm_num
  have e33 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  simp only [leafOC]
  c7run [x20, x21, AValid, avalid]
  all_goals omega

/-- The even write-back copies record words 2–5 (the level-0 sibling) to the high half of `KB`. -/
theorem leafEC_sib (b : AS) {Xw : Nat} (x20 : b.get .x20 = 2048#64) (x21 : b.get .x21 = BitVec.ofNat 64 (8 * Xw))
    (hXw : 394 ≤ Xw) (hXw' : Xw + 6 ≤ 2 ^ 33) (i : Nat) (hi : i < 4) :
    (arun b leafEC).m (324 + i) = b.m (Xw + 2 + i) := by
  have hX8 : 8 * Xw + 48 < 18446744073709551616 := by omega
  have e33 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  interval_cases i <;> simp only [leafEC, arun_cons, arun_nil] <;> c7run [x20, x21]
  all_goals first | rfl | (congr 1; omega)

/-- The odd write-back copies record words 2–5 (the level-0 sibling) to the low half of `KB`. -/
theorem leafOC_sib (b : AS) {Xw : Nat} (x20 : b.get .x20 = 2048#64) (x21 : b.get .x21 = BitVec.ofNat 64 (8 * Xw))
    (hXw : 394 ≤ Xw) (hXw' : Xw + 6 ≤ 2 ^ 33) (i : Nat) (hi : i < 4) :
    (arun b leafOC).m (320 + i) = b.m (Xw + 2 + i) := by
  have hX8 : 8 * Xw + 48 < 18446744073709551616 := by omega
  have e33 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  interval_cases i <;> simp only [leafOC, arun_cons, arun_nil] <;> c7run [x20, x21]
  all_goals first | rfl | (congr 1; omega)

/-- What a forward leaf block establishes, at the code position `k` where the path levels start. -/
def GLeafPost (oracle : Oracle) (a : AS) (index : Index) (Xw : Nat) (v : Words 32) (k : Nat)
    (R : Cfg → Prop) : Prop :=
  ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' → st'.pc.toNat = 4096 + 4 * k →
    (∀ g, g ∉ leafRegs → a'.get g = a.get g) → a'.get .x11 = 64#64 → a'.get .x13 = 0#64 →
    (∀ X, X < 320 ∨ (328 ≤ X ∧ X < 336) ∨ 394 ≤ X → a'.m X = a.m X) →
    KB a'.m (index.val % 2)
      (c3pLeafDigest oracle.compression oracle.permutation index (fun i => a.m (Xw + i.val)) v) (W4 a.m (Xw + 2)) →
    Go oracle (st', rows') R

set_option maxHeartbeats 2000000 in
/-- **The even leaf, forward.** -/
theorem gleaf_even (oracle : Oracle) {w : Nat} (hc : CodeAt w (leafE ++ [.JAL .x0 316#21])) (hw : w + 158 < 5830)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (x5 : a.get .x5 = 0#64) (x20 : a.get .x20 = 2048#64) {Vw Xw : Nat}
    (x21 : a.get .x21 = BitVec.ofNat 64 (8 * Xw)) (x25 : a.get .x25 = BitVec.ofNat 64 (8 * Vw))
    (index : Index) (x27 : a.get .x27 = BitVec.ofNat 64 index.val) (he : index.val % 2 = 0)
    (hVw : 394 ≤ Vw) (hVw' : Vw + 32 ≤ 2 ^ 33) (hXw : 394 ≤ Xw) (hXw' : Xw + 6 ≤ 2 ^ 33)
    {v : Words 32} (hv : ∀ i (h : i < 32), a.m (Vw + i) = v ⟨i, h⟩) {R : Cfg → Prop}
    (hR : GLeafPost oracle a index Xw v (w + 158) R) : Go oracle (st, rows) R := by
  have hP : index.val < 2 ^ 24 := index.isLt
  have nd : ∀ (ops : List Instr), (∀ x ∈ Dsts ops, x ∈ leafRegs) → ∀ g, g ∉ leafRegs → g ∉ Dsts ops :=
    fun _ h g hg hm => hg (h g hm)
  have cA : CodeAt w (leafA 840) := hc.left.left.left.left
  have cB : CodeAt (w + 11) leafEB1 := codeAt_eq hc.left.left.left.right (by rfl)
  have cP : CodeAt (w + 56) permCall := codeAt_eq hc.left.left.right (by rfl)
  have cC : CodeAt (w + 61) leafEC := codeAt_eq hc.left.right (by rfl)
  obtain ⟨av, arows, am, -, -, ag⟩ := leafA_run oracle a rows (zo := 840) (Or.inl rfl) x5 x20 x25 hVw hVw' hv
  rw [show 256 + 840 / 8 = 361 from rfl] at am
  refine go_run oracle hs hpc rfl cA (by show w + 11 ≤ 5830; omega) (cav_of_cvalid oracle _ _ (by decide) av) ?_
  intro st1 hs1 hpc1
  set b1 := (crun oracle (a, rows) (leafA 840)).1 with hb1
  set rows1 := (crun oracle (a, rows) (leafA 840)).2 with hrows1
  have r1 : ∀ g, g ∉ Dsts (leafA 840) → b1.get g = a.get g := ag
  obtain ⟨bw, bm⟩ := leafEB1_run b1 (m0 := a.m) index am ((r1 .x20 (by decide)).trans x20)
    ((r1 .x21 (by decide)).trans x21) ((r1 .x25 (by decide)).trans x25) ((r1 .x27 (by decide)).trans x27) hP he
    hVw hVw' hXw hXw' hv
  refine go_arun oracle hs1 (hpc1.trans (by rfl)) rfl cB (by show w + 11 + 45 ≤ 5830; omega)
    (leafEB1_aval b1 ((r1 .x20 (by decide)).trans x20) ((r1 .x21 (by decide)).trans x21)
      ((r1 .x25 (by decide)).trans x25) hVw' hXw') ?_
  intro st2 hs2 hpc2
  set b2 := arun b1 leafEB1 with hb2
  have r2 : ∀ g, g ∉ Dsts leafEB1 → b2.get g = b1.get g := fun g hg => arun_get_of_not_mem _ b1 g hg
  obtain ⟨pv, prows, pm, pg⟩ := permCall_run oracle b2 rows1 (((r2 .x5 (by decide)).trans (r1 .x5 (by decide))).trans x5)
    (((r2 .x20 (by decide)).trans (r1 .x20 (by decide))).trans x20)
  refine go_run oracle hs2 (hpc2.trans (by rfl)) rfl cP (by show w + 56 + 5 ≤ 5830; omega)
    (cav_of_cvalid oracle _ _ (by decide) pv) ?_
  intro st3 hs3 hpc3
  set b3 := (crun oracle (b2, rows1) permCall).1 with hb3
  set rows3 := (crun oracle (b2, rows1) permCall).2 with hrows3
  have g3 : ∀ g, g ∉ leafRegs → b3.get g = a.get g := fun g hg => by
    rw [pg g (nd _ (by decide) g hg), r2 g (nd _ (by decide) g hg), r1 g (nd _ (by decide) g hg)]
  obtain ⟨c11, c13, cw, cm⟩ := leafEC_run b3 ((g3 .x20 (by decide)).trans x20) ((g3 .x21 (by decide)).trans x21) hXw'
  have hperm : c3pPermInput oracle.compression index (fun i => a.m (Xw + i.val)) v = packBuffer (window b2.m 344) := by
    rw [bw]
    unfold c3pPermInput c3pPermWords
    rw [ite_eq_left_of_eq_true (c := c3pEven index) _ _ (eq_true he)]
  have hd : c3pLeafDigest oracle.compression oracle.permutation index (fun i => a.m (Xw + i.val)) v =
      c3pEvenDigest (oracle.permutation (packBuffer (window b2.m 344))) := by
    rw [← hperm]
    simp only [c3pLeafDigest, c3pDigestWindow, c3pEven, he, Nat.one_ne_zero, eq_self_iff_true, ↓reduceIte]
  have f3 : ∀ X, 394 ≤ X → b3.m X = a.m X := by
    intro X hX
    rw [pm, wwin_out _ _ _ _ (by omega), bm X (by omega), am, wwin_out _ _ _ _ (by omega),
      wwin_out _ _ _ _ (by omega), wwin_out _ _ _ _ (by omega)]
  refine go_arun oracle hs3 (hpc3.trans (by rfl)) rfl cC (by show w + 61 + 18 ≤ 5830; omega)
    (leafEC_aval b3 ((g3 .x20 (by decide)).trans x20) ((g3 .x21 (by decide)).trans x21) hXw') ?_
  intro st4 hs4 hpc4
  have cJ : C6.prog.getD (w + 79) .ECALL = .JAL .x0 316#21 := (codeAt_eq hc.right (by rfl)).head
  have hpc4' : st4.pc.toNat = 4096 + 4 * (w + 79) := hpc4.trans (by rfl)
  refine Go.step (dstep_jal oracle (rows := rows3) hpc4' (by omega) cJ) ?_
  have frame : ∀ X, X < 320 ∨ (328 ≤ X ∧ X < 336) ∨ 394 ≤ X → (arun b3 leafEC).m X = a.m X := by
    intro X hX
    rw [cm X (by omega), pm, wwin_out _ _ _ _ (by omega), bm X (by omega), am, wwin_out _ _ _ _ (by omega),
      wwin_out _ _ _ _ (by omega), wwin_out _ _ _ _ (by omega)]
  have regs : ∀ g, g ∉ leafRegs → (arun b3 leafEC).get g = a.get g := fun g hg => by
    rw [arun_get_of_not_mem _ b3 g (nd _ (by decide) g hg), g3 g hg]
  have kb : KB (arun b3 leafEC).m (index.val % 2)
      (c3pLeafDigest oracle.compression oracle.permutation index (fun i => a.m (Xw + i.val)) v) (W4 a.m (Xw + 2)) := by
    rw [he, hd]
    refine ⟨?_, ?_⟩
    · show W4 (arun b3 leafEC).m 320 = _
      refine W4_of (fun i => ?_)
      rw [cw i.val i.isLt, pm, wwin_in _ _ _ _ (by omega) (by omega)]
      exact (replyWords_congr _ _ _ (by omega)).trans (reply_even _ i)
    · show W4 (arun b3 leafEC).m 324 = _
      unfold W4
      refine congrArg packDigestWords (funext fun i => ?_)
      show (arun b3 leafEC).m (324 + i.val) = a.m (Xw + 2 + i.val)
      rw [leafEC_sib b3 ((g3 .x20 (by decide)).trans x20) ((g3 .x21 (by decide)).trans x21) hXw hXw' i.val i.isLt]
      exact f3 _ (by omega)
  refine hR _ _ rows3 (sim_setPC hs4 _) ?_ regs c11 c13 frame kb
  rw [pc_setPC]
  exact (pc_fwd hpc4' (d := 79) (by decide) (by omega)).trans (by omega)

set_option maxHeartbeats 2000000 in
/-- **The odd leaf, forward.** -/
theorem gleaf_odd (oracle : Oracle) {w : Nat} (hc : CodeAt w leafO) (hw : w + 78 ≤ 5830)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (x5 : a.get .x5 = 0#64) (x20 : a.get .x20 = 2048#64) {Vw Xw : Nat}
    (x21 : a.get .x21 = BitVec.ofNat 64 (8 * Xw)) (x25 : a.get .x25 = BitVec.ofNat 64 (8 * Vw))
    (index : Index) (x27 : a.get .x27 = BitVec.ofNat 64 index.val) (ho : index.val % 2 = 1)
    (hVw : 394 ≤ Vw) (hVw' : Vw + 32 ≤ 2 ^ 33) (hXw : 394 ≤ Xw) (hXw' : Xw + 6 ≤ 2 ^ 33)
    {v : Words 32} (hv : ∀ i (h : i < 32), a.m (Vw + i) = v ⟨i, h⟩) {R : Cfg → Prop}
    (hR : GLeafPost oracle a index Xw v (w + 78) R) : Go oracle (st, rows) R := by
  have hP : index.val < 2 ^ 24 := index.isLt
  have nd : ∀ (ops : List Instr), (∀ x ∈ Dsts ops, x ∈ leafRegs) → ∀ g, g ∉ leafRegs → g ∉ Dsts ops :=
    fun _ h g hg hm => hg (h g hm)
  have cA : CodeAt w (leafA 736) := hc.left.left.left
  have cB : CodeAt (w + 11) leafOB1 := codeAt_eq hc.left.left.right (by rfl)
  have cP : CodeAt (w + 55) permCall := codeAt_eq hc.left.right (by rfl)
  have cC : CodeAt (w + 60) leafOC := codeAt_eq hc.right (by rfl)
  obtain ⟨av, arows, am, -, -, ag⟩ := leafA_run oracle a rows (zo := 736) (Or.inr rfl) x5 x20 x25 hVw hVw' hv
  rw [show 256 + 736 / 8 = 348 from rfl] at am
  refine go_run oracle hs hpc rfl cA (by show w + 11 ≤ 5830; omega) (cav_of_cvalid oracle _ _ (by decide) av) ?_
  intro st1 hs1 hpc1
  set b1 := (crun oracle (a, rows) (leafA 736)).1 with hb1
  set rows1 := (crun oracle (a, rows) (leafA 736)).2 with hrows1
  have r1 : ∀ g, g ∉ Dsts (leafA 736) → b1.get g = a.get g := ag
  obtain ⟨bw, bm⟩ := leafOB1_run b1 (m0 := a.m) index am ((r1 .x20 (by decide)).trans x20)
    ((r1 .x21 (by decide)).trans x21) ((r1 .x25 (by decide)).trans x25) ((r1 .x27 (by decide)).trans x27) hP ho
    hVw hVw' hXw hXw' hv
  refine go_arun oracle hs1 (hpc1.trans (by rfl)) rfl cB (by show w + 11 + 44 ≤ 5830; omega)
    (leafOB1_aval b1 ((r1 .x20 (by decide)).trans x20) ((r1 .x21 (by decide)).trans x21)
      ((r1 .x25 (by decide)).trans x25) hVw' hXw') ?_
  intro st2 hs2 hpc2
  set b2 := arun b1 leafOB1 with hb2
  have r2 : ∀ g, g ∉ Dsts leafOB1 → b2.get g = b1.get g := fun g hg => arun_get_of_not_mem _ b1 g hg
  obtain ⟨pv, prows, pm, pg⟩ := permCall_run oracle b2 rows1 (((r2 .x5 (by decide)).trans (r1 .x5 (by decide))).trans x5)
    (((r2 .x20 (by decide)).trans (r1 .x20 (by decide))).trans x20)
  refine go_run oracle hs2 (hpc2.trans (by rfl)) rfl cP (by show w + 55 + 5 ≤ 5830; omega)
    (cav_of_cvalid oracle _ _ (by decide) pv) ?_
  intro st3 hs3 hpc3
  set b3 := (crun oracle (b2, rows1) permCall).1 with hb3
  set rows3 := (crun oracle (b2, rows1) permCall).2 with hrows3
  have g3 : ∀ g, g ∉ leafRegs → b3.get g = a.get g := fun g hg => by
    rw [pg g (nd _ (by decide) g hg), r2 g (nd _ (by decide) g hg), r1 g (nd _ (by decide) g hg)]
  obtain ⟨c11, c13, cw, cm⟩ := leafOC_run b3 ((g3 .x20 (by decide)).trans x20) ((g3 .x21 (by decide)).trans x21) hXw'
  have hperm : c3pPermInput oracle.compression index (fun i => a.m (Xw + i.val)) v = packBuffer (window b2.m 344) := by
    rw [bw]
    unfold c3pPermInput c3pPermWords
    rw [ite_eq_right_of_eq_false (c := c3pEven index) _ _ (eq_false (by unfold c3pEven; omega))]
  have hd : c3pLeafDigest oracle.compression oracle.permutation index (fun i => a.m (Xw + i.val)) v =
      outputDigest (oracle.permutation (packBuffer (window b2.m 344))) := by
    rw [← hperm]
    simp only [c3pLeafDigest, c3pDigestWindow, c3pEven, ho, Nat.one_ne_zero, eq_self_iff_true, ↓reduceIte]
  have f3 : ∀ X, 394 ≤ X → b3.m X = a.m X := by
    intro X hX
    rw [pm, wwin_out _ _ _ _ (by omega), bm X (by omega), am, wwin_out _ _ _ _ (by omega),
      wwin_out _ _ _ _ (by omega), wwin_out _ _ _ _ (by omega)]
  refine go_arun oracle hs3 (hpc3.trans (by rfl)) rfl cC (by show w + 60 + 18 ≤ 5830; omega)
    (leafOC_aval b3 ((g3 .x20 (by decide)).trans x20) ((g3 .x21 (by decide)).trans x21) hXw') ?_
  intro st4 hs4 hpc4
  have frame : ∀ X, X < 320 ∨ (328 ≤ X ∧ X < 336) ∨ 394 ≤ X → (arun b3 leafOC).m X = a.m X := by
    intro X hX
    rw [cm X (by omega), pm, wwin_out _ _ _ _ (by omega), bm X (by omega), am, wwin_out _ _ _ _ (by omega),
      wwin_out _ _ _ _ (by omega), wwin_out _ _ _ _ (by omega)]
  have regs : ∀ g, g ∉ leafRegs → (arun b3 leafOC).get g = a.get g := fun g hg => by
    rw [arun_get_of_not_mem _ b3 g (nd _ (by decide) g hg), g3 g hg]
  have kb : KB (arun b3 leafOC).m (index.val % 2)
      (c3pLeafDigest oracle.compression oracle.permutation index (fun i => a.m (Xw + i.val)) v) (W4 a.m (Xw + 2)) := by
    rw [ho, hd]
    refine ⟨?_, ?_⟩
    · show W4 (arun b3 leafOC).m 324 = _
      refine W4_of (fun i => ?_)
      rw [cw i.val i.isLt, pm, wwin_in _ _ _ _ (by omega) (by omega)]
      exact (replyWords_congr _ _ _ (by omega)).trans (reply_odd _ i)
    · show W4 (arun b3 leafOC).m 320 = _
      unfold W4
      refine congrArg packDigestWords (funext fun i => ?_)
      show (arun b3 leafOC).m (320 + i.val) = a.m (Xw + 2 + i.val)
      rw [leafOC_sib b3 ((g3 .x20 (by decide)).trans x20) ((g3 .x21 (by decide)).trans x21) hXw hXw' i.val i.isLt]
      exact f3 _ (by omega)
  exact hR st4 _ rows3 hs4 (hpc4.trans (by rfl)) regs c11 c13 frame kb

end CommitGolfCandidate.C9
