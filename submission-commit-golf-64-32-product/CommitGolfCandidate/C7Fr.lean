import CommitGolfCandidate.C7Cap

/-! # C7: the frontier loop (words 5750–5794)

After the record loop, the checker writes one proof-supplied sibling into `CT(n)` for every
frontier node `n = FL[i]` (three whole words and an `r`-bit top word, `r ∈ {39, 46}`), checks
that the bit stream is exhausted, and sets up the cap loop. Every frontier node is unmarked
and every opened group root is marked, so the opened group roots are untouched; every written
top word is below `2^48`, so the cap-table bound `CTB` is kept. Whatever the proof holds. -/

namespace CommitGolfCandidate.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false

/-- Facts kept from the end of the record loop to the cap loop. -/
structure FO (oracle : Oracle) (c : Ctx) (a : AS) (rows : List PublicRow) : Prop where
  mf : MF c a.m
  ctb : CTB a.m
  x4 : a.get .x4 = 16383#64
  x5 : a.get .x5 = 0#64
  x8 : a.get .x8 = BitVec.ofNat 64 (8 * CMw)
  x9 : a.get .x9 = BitVec.ofNat 64 (8 * CTw 0)
  x20 : a.get .x20 = 2048#64
  paths : ∀ j < c.K, Open16 oracle c rows j (W4 a.m (CTw (256 + c.grp j)))

/-- **Frontier-loop invariant** at word 5754, before frontier entry `i`. -/
structure FI (oracle : Oracle) (c : Ctx) (i : Nat) (a : AS) (rows : List PublicRow) : Prop where
  fo : FO oracle c a rows
  il : i < c.cnt
  x3 : a.get .x3 = BitVec.ofNat 64 (512 + 8 * c.cnt)
  x6 : a.get .x6 = BitVec.ofNat 64 (8 * (64 + i))

def CapHead (oracle : Oracle) (c : Ctx) (d : Cfg) : Prop :=
  ∃ a', Sim d.1 a' ∧ d.1.pc.toNat = 4096 + 4 * 5795 ∧ CI oracle c 255 a' d.2

def FrAt (oracle : Oracle) (c : Ctx) (i : Nat) (d : Cfg) : Prop :=
  ∃ a', Sim d.1 a' ∧ ((d.1.pc.toNat = 4096 + 4 * 5754 ∧ FI oracle c i a' d.2) ∨
    (d.1.pc.toNat = 4096 + 4 * 5795 ∧ CI oracle c 255 a' d.2))

/-- A frontier node is never an opened group root. -/
theorem fr_ne_root {c : Ctx} {m : Memory} (mf : MF c m) {i j : Nat} (hi : i < c.cnt) (hj : j < c.K) :
    c.fl i ≠ 256 + c.grp j := by
  intro e
  have h1 := (mf.flfr i hi).1
  have h2 : C5.capMarked c.G (256 + c.grp j) = true := by
    rw [C6.cm_leaf _ (by omega)]
    exact decide_eq_true (mf.gmem j hj)
  unfold C6.fr at h1
  rw [e, h2] at h1
  simp at h1

/-- Writing a frontier entry keeps the facts. -/
theorem fo_store {oracle : Oracle} {c : Ctx} {a b : AS} {rows : List PublicRow} (fo : FO oracle c a rows) {i : Nat}
    (hi : i < c.cnt) (hm : ∀ X, X < CTw (c.fl i) ∨ CTw (c.fl i) + 4 ≤ X → b.m X = a.m X)
    (h3 : (b.m (CTw (c.fl i) + 3)).toNat < 2 ^ 48) (x4 : b.get .x4 = a.get .x4) (x5 : b.get .x5 = a.get .x5)
    (x8 : b.get .x8 = a.get .x8) (x9 : b.get .x9 = a.get .x9) (x20 : b.get .x20 = a.get .x20) :
    FO oracle c b rows := by
  obtain ⟨-, hn2, hn5⟩ := fo.mf.flfr i hi
  refine ⟨fo.mf.frame fun X hX => hm X (by unfold CTw at hX ⊢; omega), fun p hp => ?_, x4.trans fo.x4,
    x5.trans fo.x5, x8.trans fo.x8, x9.trans fo.x9, x20.trans fo.x20, fun j hj => ?_⟩
  · rcases Nat.lt_trichotomy p (c.fl i) with h | h | h
    · rw [hm _ (Or.inl (by unfold CTw; omega))]; exact fo.ctb p hp
    · rw [h]; exact h3
    · rw [hm _ (Or.inr (by unfold CTw; omega))]; exact fo.ctb p hp
  · have hne := fr_ne_root fo.mf hi hj
    have e : W4 b.m (CTw (256 + c.grp j)) = W4 a.m (CTw (256 + c.grp j)) :=
      W4_congr fun k hk => hm _ (by unfold CTw; omega)
    rw [e]
    exact fo.paths j hj

/-- A branch whose taken successor continues and whose fall-through is final. -/
theorem reach_br_ft (oracle : Oracle) {st : MachineState} {rows : List PublicRow} {R : Cfg → Prop}
    {cond : Bool} {off : BitVec 13}
    (hd : dstep oracle img (st, rows) = some (st.setPC (if cond then st.pc + signExtend13 off else st.pc + 4), rows))
    (ht : cond = true → Reach oracle ((st.setPC (st.pc + signExtend13 off)), rows) R)
    (hf : cond = false → R ((st.setPC (st.pc + 4)), rows)) : Reach oracle (st, rows) R := by
  cases cond with
  | true => exact Reach.step hd (ht rfl)
  | false => exact Reach.of_steps1 (Steps1.of_step hd) (hf rfl)

/-! ### The exit (words 5789–5794) -/

set_option maxRecDepth 20000 in
/-- The stream must be exhausted; then the cap loop starts at node 255. -/
theorem fr_exit (oracle : Oracle) (c : Ctx) {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a)
    (hpc : st.pc.toNat = 4096 + 4 * 5789) (fo : FO oracle c a rows) : Reach oracle (st, rows) (CapHead oracle c) := by
  have cB : C6.prog.getD 5789 .ECALL = .BEQ .x23 .x0 8#13 :=
    (codeAt_A (m := 910) (ops := [.BEQ .x23 .x0 8#13]) (by rfl) (by decide)).head
  have cJ : C6.prog.getD 5790 .ECALL = .JAL .x0 148#21 :=
    (codeAt_A (m := 911) (ops := [.JAL .x0 148#21]) (by rfl) (by decide)).head
  have cI : CodeAt 5791 [.ADDI .x11 .x0 64#12, .ADDI .x13 .x0 0#12, .ADDI .x7 .x0 255#12, .ADDI .x6 .x20 2303#12] :=
    codeAt_A (m := 912) (by rfl) (by decide)
  have hd := dstep_beq oracle (rows := rows) hs hpc (by decide) cB
  refine reach_br oracle hd hs (fun _ => ?_) (fun _ => ?_)
  · have hpc2 : (st.setPC (st.pc + signExtend13 8#13)).pc.toNat = 4096 + 4 * 5791 := by
      rw [pc_setPC]; exact (pc_fwd hpc (d := 2) (by decide) (by decide)).trans (by decide)
    refine reach_arun oracle (sim_setPC hs _) hpc2 rfl cI (by decide) (by decide) ?_
    intro s1 hs1 hpc1
    set b := arun a [.ADDI .x11 .x0 64#12, .ADDI .x13 .x0 0#12, .ADDI .x7 .x0 255#12, .ADDI .x6 .x20 2303#12]
      with hb
    have fr1 : ∀ g, g ≠ .x11 → g ≠ .x13 → g ≠ .x7 → g ≠ .x6 → b.get g = a.get g := fun g h1 h2 h3 h4 =>
      arun_get_of_not_mem _ _ _ (by
        simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
          not_or]
        exact ⟨h1, h2, h3, h4⟩)
    have em : b.m = a.m := by simp only [hb, arun_cons, arun_nil, astep, AS.m_set]
    have x20 := fo.x20
    refine ⟨b, hs1, hpc1, ⟨by norm_num, le_rfl, by rw [em]; exact fo.mf, by rw [em]; exact fo.ctb,
      (fr1 _ (by decide) (by decide) (by decide) (by decide)).trans fo.x4,
      (fr1 _ (by decide) (by decide) (by decide) (by decide)).trans fo.x5, ?_, ?_,
      (fr1 _ (by decide) (by decide) (by decide) (by decide)).trans fo.x8,
      (fr1 _ (by decide) (by decide) (by decide) (by decide)).trans fo.x9, ?_, ?_, by rw [em]; exact fo.paths,
      fun p h1 h2 _ => absurd h2 (by omega)⟩⟩
    · rw [hb]; c7run [arun_cons, arun_nil, x20]
    · rw [hb]; c7run [arun_cons, arun_nil, x20]
    · rw [hb]; c7run [arun_cons, arun_nil, x20]
    · rw [hb]; c7run [arun_cons, arun_nil, x20]
  · have hpc2 : (st.setPC (st.pc + 4)).pc.toNat = 4096 + 4 * 5790 := by
      rw [pc_setPC]; exact pc_next hpc (by decide)
    refine Reach.step (dstep_jal oracle (rows := rows) hpc2 (by decide) cJ) ?_
    refine reach_reject oracle (sim_setPC (sim_setPC hs _) _) ?_
    rw [pc_setPC]
    exact (pc_fwd hpc2 (d := 37) (by decide) (by decide)).trans (by decide)

/-! ### The entry (words 5750–5753) -/

set_option maxRecDepth 20000 in
theorem fr_entry (oracle : Oracle) (c : Ctx) {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a)
    (hpc : st.pc.toNat = 4096 + 4 * 5750) (rx : RX oracle c a rows) : Reach oracle (st, rows) (FrAt oracle c 0) := by
  have c0 : CodeAt 5750 [.LUI .x29 2#20, .SUB .x9 .x17 .x29, .ADDI .x6 .x20 2560#12] :=
    codeAt_A (m := 871) (by rfl) (by decide)
  have cB : C6.prog.getD 5753 .ECALL = .BEQ .x6 .x3 144#13 :=
    (codeAt_A (m := 874) (ops := [.BEQ .x6 .x3 144#13]) (by rfl) (by decide)).head
  refine reach_arun_then oracle hs hpc rfl c0 (by decide) ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 5753 := hpc1
  set a1 := arun a [.LUI .x29 2#20, .SUB .x9 .x17 .x29, .ADDI .x6 .x20 2560#12] with ha1
  have fr1 : ∀ g, g ≠ .x29 → g ≠ .x9 → g ≠ .x6 → a1.get g = a.get g := fun g h1 h2 h3 =>
    arun_get_of_not_mem _ _ _ (by
      simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or]
      exact ⟨h1, h2, h3⟩)
  have em1 : a1.m = a.m := by simp only [ha1, arun_cons, arun_nil, astep, AS.m_set]
  have x17' : a.get .x17 = BitVec.ofNat 64 33556480 := rx.x17
  have x20 := rx.lr.x20
  have e9 : a1.get .x9 = BitVec.ofNat 64 (8 * CTw 0) := by
    show _ = BitVec.ofNat 64 33548288
    rw [ha1]; c7run [arun_cons, arun_nil, x17', x20]
  have e6 : a1.get .x6 = BitVec.ofNat 64 512 := by
    rw [ha1]; c7run [arun_cons, arun_nil, x17', x20]
  have fo : FO oracle c a1 rows := ⟨by rw [em1]; exact rx.mf, by rw [em1]; exact rx.ctb,
    (fr1 _ (by decide) (by decide) (by decide)).trans rx.lr.x4, (fr1 _ (by decide) (by decide) (by decide)).trans rx.lr.x5,
    (fr1 _ (by decide) (by decide) (by decide)).trans rx.x8, e9,
    (fr1 _ (by decide) (by decide) (by decide)).trans rx.lr.x20, by rw [em1]; exact rx.paths⟩
  have x3' : a1.get .x3 = BitVec.ofNat 64 (512 + 8 * c.cnt) := (fr1 _ (by decide) (by decide) (by decide)).trans rx.x3
  have hd := dstep_beq oracle (rows := rows) hs1 hpc1' (by decide) cB
  have hcnt := rx.mf.cnt
  refine reach_br_ft oracle hd (fun _ => ?_) (fun hcnd => ?_)
  · have hpc2 : (st1.setPC (st1.pc + signExtend13 144#13)).pc.toNat = 4096 + 4 * 5789 := by
      rw [pc_setPC]; exact (pc_fwd hpc1' (d := 36) (by decide) (by decide)).trans (by decide)
    exact Reach.mono (fr_exit oracle c (sim_setPC hs1 _) hpc2 fo) fun d ⟨a', h1, h2, h3⟩ => ⟨a', h1, Or.inr ⟨h2, h3⟩⟩
  · rw [e6, x3'] at hcnd
    have h0 : 0 < c.cnt := by
      rcases Nat.eq_zero_or_pos c.cnt with h | h
      · rw [h] at hcnd; simp at hcnd
      · exact h
    refine ⟨a1, sim_setPC hs1 _, Or.inl ⟨?_, ⟨fo, h0, x3', e6.trans rfl⟩⟩⟩
    rw [pc_setPC]; exact pc_next hpc1' (by decide)

/-! ### The loop tail (words 5786–5788) -/

set_option maxRecDepth 20000 in
theorem fr_tail (oracle : Oracle) (c : Ctx) {i : Nat} {st : MachineState} {b : AS} {rows : List PublicRow}
    (hs : Sim st b) (hpc : st.pc.toNat = 4096 + 4 * 5788) (fo : FO oracle c b rows) (hi : i < c.cnt)
    (x3 : b.get .x3 = BitVec.ofNat 64 (512 + 8 * c.cnt)) (x6 : b.get .x6 = BitVec.ofNat 64 (8 * (64 + (i + 1)))) :
    Reach oracle (st, rows) (FrAt oracle c (i + 1)) := by
  have cB : C6.prog.getD 5788 .ECALL = .BNE .x6 .x3 8056#13 :=
    (codeAt_A (m := 909) (ops := [.BNE .x6 .x3 8056#13]) (by rfl) (by decide)).head
  have hd := dstep_bne oracle (rows := rows) hs hpc (by decide) cB
  have hcnt := fo.mf.cnt
  have e : ∀ x y : Nat, x < 2 ^ 64 → y < 2 ^ 64 → BitVec.ofNat 64 x = BitVec.ofNat 64 y → x = y := by
    intro x y hx hy h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  refine reach_br_tf oracle hd (fun hcnd => ?_) (fun hcnd => ?_)
  · rw [x6, x3] at hcnd
    have hne : i + 1 ≠ c.cnt := by
      intro h
      have : BitVec.ofNat 64 (8 * (64 + (i + 1))) = BitVec.ofNat 64 (512 + 8 * c.cnt) := by
        congr 1; omega
      rw [this] at hcnd
      simp at hcnd
    refine ⟨b, sim_setPC hs _, Or.inl ⟨?_, ⟨fo, by omega, x3, x6⟩⟩⟩
    rw [pc_setPC]
    exact (pc_back hpc (d := 34) (by decide) (by decide) (by decide)).trans (by decide)
  · rw [x6, x3] at hcnd
    have hq : BitVec.ofNat 64 (8 * (64 + (i + 1))) = BitVec.ofNat 64 (512 + 8 * c.cnt) := by
      by_contra hne
      have h' : (BitVec.ofNat 64 (8 * (64 + (i + 1))) != BitVec.ofNat 64 (512 + 8 * c.cnt)) = true :=
        bne_iff_ne.mpr hne
      rw [h'] at hcnd
      exact absurd hcnd (by decide)
    have he := e _ _ (by omega) (by omega) hq
    have hpc2 : (st.setPC (st.pc + 4)).pc.toNat = 4096 + 4 * 5789 := by
      rw [pc_setPC]; exact pc_next hpc (by decide)
    exact Reach.mono (fr_exit oracle c (sim_setPC hs _) hpc2 fo) fun d ⟨a', h1, h2, h3⟩ => ⟨a', h1, Or.inr ⟨h2, h3⟩⟩

/-- The registers the loop body may change. -/
def frRegs : List Reg := [.x7, .x10, .x13, .x21, .x22, .x23, .x24, .x28, .x29, .x30, .x31]

set_option maxRecDepth 20000 in
/-- Word 5786–5787: store the top word, advance; then the tail. -/
theorem fr_st (oracle : Oracle) (c : Ctx) {i : Nat} {st : MachineState} {a b : AS} {rows : List PublicRow}
    (hs : Sim st b) (hpc : st.pc.toNat = 4096 + 4 * 5786) (fi : FI oracle c i a rows)
    (x28 : b.get .x28 = BitVec.ofNat 64 (8 * CTw (c.fl i))) (x10 : (b.get .x10).toNat < 2 ^ 48)
    (hm : ∀ X, X < CTw (c.fl i) ∨ CTw (c.fl i) + 3 ≤ X → b.m X = a.m X)
    (regs : ∀ g, g ∉ frRegs → b.get g = a.get g) : Reach oracle (st, rows) (FrAt oracle c (i + 1)) := by
  have c0 : CodeAt 5786 [.SD .x28 .x10 24#12, .ADDI .x6 .x6 8#12] := codeAt_A (m := 907) (by rfl) (by decide)
  obtain ⟨-, hn2, hn5⟩ := fi.fo.mf.flfr i fi.il
  have hcnt := fi.fo.mf.cnt
  have hil := fi.il
  refine reach_arun_then oracle hs hpc rfl c0 (by decide) ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 5788 := hpc1
  set b1 := arun b [.SD .x28 .x10 24#12, .ADDI .x6 .x6 8#12] with hb1
  have fr1 : ∀ g, g ≠ .x6 → b1.get g = b.get g := fun g h1 =>
    arun_get_of_not_mem _ _ _ (by
      simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false]
      exact h1)
  have hm1 : b1.m = writeWord b.m (CTw (c.fl i) + 3) (b.get .x10) := by
    have hC8 : 8 * CTw (c.fl i) + 32 < 18446744073709551616 := by unfold CTw; omega
    rw [hb1]
    generalize CTw (c.fl i) = C at x28 hC8 ⊢
    c7run [arun_cons, arun_nil, x28]
  have x6a : b.get .x6 = BitVec.ofNat 64 (8 * (64 + i)) := (regs _ (by decide)).trans fi.x6
  have e6 : b1.get .x6 = BitVec.ofNat 64 (8 * (64 + (i + 1))) := by
    rw [show 8 * (64 + (i + 1)) = 8 * (64 + i) + 8 by ring, hb1]
    c7run [arun_cons, arun_nil, x6a]
  have fo1 : FO oracle c b1 rows := fo_store fi.fo fi.il
    (fun X hX => by
      rw [hm1, ww_ne _ _ (by omega)]
      exact hm X (by omega))
    (by rw [hm1, ww_same]; exact x10)
    ((fr1 _ (by decide)).trans (regs _ (by decide))) ((fr1 _ (by decide)).trans (regs _ (by decide)))
    ((fr1 _ (by decide)).trans (regs _ (by decide))) ((fr1 _ (by decide)).trans (regs _ (by decide)))
    ((fr1 _ (by decide)).trans (regs _ (by decide)))
  exact fr_tail oracle c hs1 hpc1' fo1 fi.il ((fr1 _ (by decide)).trans ((regs _ (by decide)).trans fi.x3)) e6

/-! ### The loop body (words 5754–5785) -/

def frA : List Instr :=
  [.LD .x7 .x6 0#12, .SLLI .x28 .x7 5#6, .ADD .x28 .x28 .x9, .LD .x29 .x21 0#12, .SD .x28 .x29 0#12,
   .LD .x29 .x21 8#12, .SD .x28 .x29 8#12, .LD .x29 .x21 16#12, .SD .x28 .x29 16#12, .ADDI .x21 .x21 24#12,
   .SLTIU .x30 .x7 256#12, .SLLI .x31 .x30 3#6, .SUB .x31 .x31 .x30, .ADDI .x31 .x31 39#12, .ADDI .x13 .x0 64#12,
   .SUB .x13 .x13 .x31]

def frFast : List Instr := [.SLL .x10 .x23 .x13, .SRL .x10 .x10 .x13, .SRL .x23 .x23 .x31, .SUB .x24 .x24 .x31]

def frSlow : List Instr :=
  [.LD .x30 .x22 0#12, .ADDI .x22 .x22 8#12, .SLL .x29 .x30 .x24, .OR .x10 .x23 .x29, .SLL .x10 .x10 .x13,
   .SRL .x10 .x10 .x13, .SUB .x29 .x31 .x24, .SRL .x23 .x30 .x29, .ADDI .x24 .x24 64#12, .SUB .x24 .x24 .x31]

theorem frA_dsts : ∀ d ∈ Dsts frA, d ∈ frRegs := by decide
theorem frFast_dsts : ∀ d ∈ Dsts frFast, d ∈ frRegs := by decide
theorem frSlow_dsts : ∀ d ∈ Dsts frSlow, d ∈ frRegs := by decide

theorem shl_shr_48 (x : Word) {r : Nat} (h1 : 39 ≤ r) (h2 : r ≤ 46) :
    ((x <<< ((BitVec.ofNat 64 (64 - r)).toNat % 64)) >>> ((BitVec.ofNat 64 (64 - r)).toNat % 64)).toNat < 2 ^ 48 := by
  have hsh : (BitVec.ofNat 64 (64 - r)).toNat % 64 = 64 - r := by rw [BitVec.toNat_ofNat]; omega
  rw [hsh]
  exact lt_of_lt_of_le (shl_shr_lt x (n := 64 - r) (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **One frontier-loop iteration** (words 5754–5788). -/
theorem fr_body (oracle : Oracle) (c : Ctx) {i : Nat} {st : MachineState} {a : AS} {rows : List PublicRow}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 5754) (fi : FI oracle c i a rows) :
    Reach oracle (st, rows) (FrAt oracle c (i + 1)) := by
  have cA : CodeAt 5754 frA := codeAt_A (m := 875) (by rfl) (by decide)
  have cB : C6.prog.getD 5770 .ECALL = .BLTU .x24 .x31 24#13 :=
    (codeAt_A (m := 891) (ops := [.BLTU .x24 .x31 24#13]) (by rfl) (by decide)).head
  have cF : CodeAt 5771 frFast := codeAt_A (m := 892) (by rfl) (by decide)
  have cJ : C6.prog.getD 5775 .ECALL = .JAL .x0 44#21 :=
    (codeAt_A (m := 896) (ops := [.JAL .x0 44#21]) (by rfl) (by decide)).head
  have cS : CodeAt 5776 frSlow := codeAt_A (m := 897) (by rfl) (by decide)
  obtain ⟨-, hn2, hn5⟩ := fi.fo.mf.flfr i fi.il
  have hcnt := fi.fo.mf.cnt
  have hil := fi.il
  have hfl : a.m (64 + i) = BitVec.ofNat 64 (c.fl i) := fi.fo.mf.flmem i fi.il
  have x6a := fi.x6
  have x9' : a.get .x9 = BitVec.ofNat 64 33548288 := fi.fo.x9
  refine reach_arun_then oracle hs hpc rfl cA (by decide) ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 5770 := hpc1
  set a1 := arun a frA with ha1
  set n := c.fl i with hn
  have r1 : ∀ g, g ∉ frRegs → a1.get g = a.get g := fun g hg =>
    arun_get_of_not_mem _ _ _ (fun h => hg (frA_dsts g h))
  have e28 : a1.get .x28 = BitVec.ofNat 64 (8 * CTw n) := by
    rw [show 8 * CTw n = n * 2 ^ 5 + 33548288 by unfold CTw; omega, ha1]
    c7run [frA, arun_cons, arun_nil, x6a, x9', hfl]
  have m1 : ∀ X, X < CTw n ∨ CTw n + 3 ≤ X → a1.m X = a.m X := by
    intro X hX
    unfold CTw at hX
    rw [ha1]
    c7run [frA, arun_cons, arun_nil, x6a, x9', hfl]
  obtain ⟨r, hr1, hr2, e13⟩ : ∃ r, 39 ≤ r ∧ r ≤ 46 ∧ a1.get .x13 = BitVec.ofNat 64 (64 - r) := by
    by_cases hlt : n < 256
    · refine ⟨46, by norm_num, le_rfl, ?_⟩
      rw [ha1]
      c7run [frA, arun_cons, arun_nil, x6a, x9', hfl, BitVec.ult, hlt, BitVec.reduceSub, BitVec.reduceAdd]
    · refine ⟨39, le_rfl, by norm_num, ?_⟩
      rw [ha1]
      c7run [frA, arun_cons, arun_nil, x6a, x9', hfl, BitVec.ult, hlt, BitVec.reduceSub, BitVec.reduceAdd]
  have hd := dstep_bltu oracle (rows := rows) hs1 hpc1' (by decide) cB
  refine reach_br oracle hd hs1 (fun _ => ?_) (fun _ => ?_)
  · -- slow path: load the next stream word
    have hpc2 : (st1.setPC (st1.pc + signExtend13 24#13)).pc.toNat = 4096 + 4 * 5776 := by
      rw [pc_setPC]; exact (pc_fwd hpc1' (d := 6) (by decide) (by decide)).trans (by decide)
    refine reach_arun_then oracle (sim_setPC hs1 _) hpc2 rfl cS (by decide) ?_
    intro st2 hs2 hpc3
    set a2 := arun a1 frSlow with ha2
    have r2 : ∀ g, g ∉ frRegs → a2.get g = a1.get g := fun g hg =>
      arun_get_of_not_mem _ _ _ (fun h => hg (frSlow_dsts g h))
    have em2 : a2.m = a1.m := by simp only [ha2, frSlow, arun_cons, arun_nil, astep, AS.m_set]
    refine fr_st oracle c (a := a) hs2 hpc3 fi ((arun_get_of_not_mem frSlow a1 .x28 (by decide)).trans e28) ?_ (fun X hX => by
      rw [em2]; exact m1 X hX) (fun g hg => (r2 g hg).trans (r1 g hg))
    rw [ha2]
    simp (disch := decide) only [frSlow, arun_cons, arun_nil, astep, AS.get_set_ne, AS.get_set_self, e13]
    exact shl_shr_48 _ hr1 hr2
  · -- fast path: the buffer holds enough bits
    have hpc2 : (st1.setPC (st1.pc + 4)).pc.toNat = 4096 + 4 * 5771 := by
      rw [pc_setPC]; exact pc_next hpc1' (by decide)
    refine reach_arun_then oracle (sim_setPC hs1 _) hpc2 rfl cF (by decide) ?_
    intro st2 hs2 hpc3
    have hpc3' : st2.pc.toNat = 4096 + 4 * 5775 := hpc3
    set a2 := arun a1 frFast with ha2
    have r2 : ∀ g, g ∉ frRegs → a2.get g = a1.get g := fun g hg =>
      arun_get_of_not_mem _ _ _ (fun h => hg (frFast_dsts g h))
    have em2 : a2.m = a1.m := by simp only [ha2, frFast, arun_cons, arun_nil, astep, AS.m_set]
    refine Reach.step (dstep_jal oracle (rows := rows) hpc3' (by decide) cJ) ?_
    have hpc4 : (st2.setPC (st2.pc + signExtend21 44#21)).pc.toNat = 4096 + 4 * 5786 := by
      rw [pc_setPC]; exact (pc_fwd hpc3' (d := 11) (by decide) (by decide)).trans (by decide)
    refine fr_st oracle c (a := a) (sim_setPC hs2 _) hpc4 fi
      ((arun_get_of_not_mem frFast a1 .x28 (by decide)).trans e28) ?_ (fun X hX => by
      rw [em2]; exact m1 X hX) (fun g hg => (r2 g hg).trans (r1 g hg))
    rw [ha2]
    simp (disch := decide) only [frFast, arun_cons, arun_nil, astep, AS.get_set_ne, AS.get_set_self, e13]
    exact shl_shr_48 _ hr1 hr2

/-- **The frontier loop**, from the end of the record loop to the cap loop: every iteration
either continues at word 5754 with the next index or has reached the cap-loop head. -/
theorem fr_step (oracle : Oracle) (c : Ctx) {i : Nat} {d : Cfg} (h : FrAt oracle c i d) :
    (∃ a', Sim d.1 a' ∧ d.1.pc.toNat = 4096 + 4 * 5795 ∧ CI oracle c 255 a' d.2) ∨
      Reach oracle d (FrAt oracle c (i + 1)) := by
  obtain ⟨a', hs, (⟨hpc, fi⟩ | ⟨hpc, ci⟩)⟩ := h
  · exact Or.inr (fr_body oracle c hs hpc fi)
  · exact Or.inl ⟨a', hs, hpc, ci⟩

end CommitGolfCandidate.C7
