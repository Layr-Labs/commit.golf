import CommitGolfCandidate.C7Pos

/-! # C7: the record loop (words 4916–5749)

Each iteration reads one position, runs its leaf and its sixteen path levels, and stores or
compares the group root. The loop invariant `RI J` records, for every processed position `j < J`,
its recorded leaf rows and a graded path from its leaf digest to the stored group root
`CT(256 + P_j >> 16)`. Memory facts that hold from the end of the front onward are collected in
`MF`; the record loop writes only `KB`/`S`/`GR` (words 320–397) and the cap table. -/

namespace CommitGolfCandidate.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false

/-! ### Fixed word addresses -/

/-- Positions buffer (`8187289632 / 8`). -/
def IDXw : Nat := 1023411204
/-- Values buffer (`8321507424 / 8`). -/
def VALw : Nat := 1040188428
/-- Proof buffer (`12616474720 / 8`). -/
def PRFw : Nat := 1577059340
/-- Commitment buffer (`4294971392 / 8`). -/
def CMw : Nat := 536871424
/-- Cap-table entry `n` (byte address `33548288 + 32 n`). -/
def CTw (n : Nat) : Nat := 4193536 + 4 * n

/-- Mark byte `n` of an abstract memory. -/
def mbA (m : Memory) (n : Nat) : BitVec 8 := extractByte (m (n / 8)) (n % 8)

/-- The data fixed by the front: positions, values, marked groups, frontier list and root. -/
structure Ctx where
  K : Nat
  pos : Nat → Index
  vals : Nat → Words 32
  G : Finset Nat
  cnt : Nat
  fl : Nat → Nat
  root : BitVec 256

/-- The group of position `j`. -/
def Ctx.grp (c : Ctx) (j : Nat) : Nat := (c.pos j).val / 2 ^ 16

/-- Memory facts established by the front and kept to the end. -/
structure MF (c : Ctx) (m : Memory) : Prop where
  k1 : 1 ≤ c.K
  k2 : c.K ≤ 2 ^ 24
  pmem : ∀ j < c.K, m (IDXw + j) = BitVec.ofNat 64 (c.pos j).val
  psort : ∀ j, j + 1 < c.K → (c.pos j).val < (c.pos (j + 1)).val
  vmem : ∀ j < c.K, ∀ i (h : i < 32), m (VALw + 32 * j + i) = c.vals j ⟨i, h⟩
  marks : ∀ n, 1 ≤ n → n < 512 → mbA m n = C6.b2 (C5.capMarked c.G n)
  gmem : ∀ j < c.K, 256 + c.grp j ∈ c.G
  gok : ∀ g ∈ c.G, 256 ≤ g ∧ g < 512
  cnt : c.cnt ≤ 255
  flmem : ∀ i < c.cnt, m (64 + i) = BitVec.ofNat 64 (c.fl i)
  flfr : ∀ i < c.cnt, C6.fr c.G (c.fl i) = true ∧ 2 ≤ c.fl i ∧ c.fl i < 512
  cm : W4 m CMw = c.root

/-- Memory outside `KB`–`GR` and the cap table is unchanged. -/
def Frame (m m' : Memory) : Prop := ∀ X, X < 320 ∨ (398 ≤ X ∧ X < CTw 0) ∨ CTw 512 ≤ X → m' X = m X

theorem Frame.trans {m1 m2 m3 : Memory} (h1 : Frame m1 m2) (h2 : Frame m2 m3) : Frame m1 m3 :=
  fun X hX => (h2 X hX).trans (h1 X hX)

theorem MF.frame {c : Ctx} {m m' : Memory} (mf : MF c m) (f : Frame m m') : MF c m' where
  k1 := mf.k1
  k2 := mf.k2
  pmem := fun j hj => (f _ (Or.inr (Or.inr (by unfold CTw IDXw; omega)))).trans (mf.pmem j hj)
  psort := mf.psort
  vmem := fun j hj i hi => (f _ (Or.inr (Or.inr (by unfold CTw VALw; omega)))).trans (mf.vmem j hj i hi)
  marks := fun n h1 h2 => by unfold mbA; rw [f _ (Or.inl (by omega))]; exact mf.marks n h1 h2
  gmem := mf.gmem
  gok := mf.gok
  cnt := mf.cnt
  flmem := fun i hi => (f _ (Or.inl (by have := mf.cnt; omega))).trans (mf.flmem i hi)
  flfr := mf.flfr
  cm := (W4_congr fun i hi => f _ (Or.inr (Or.inr (by unfold CTw CMw; omega)))).trans mf.cm

/-- Every cap-table entry is below `2^240`: its top word is below `2^48`. -/
def CTB (m : Memory) : Prop := ∀ n < 512, (m (CTw n + 3)).toNat < 2 ^ 48

theorem psorted {c : Ctx} {m : Memory} (mf : MF c m) : ∀ d i, i + d < c.K → (c.pos i).val ≤ (c.pos (i + d)).val
  | 0, _, _ => le_rfl
  | d + 1, i, h => le_trans (psorted mf d i (by omega))
      (le_of_lt (by rw [show i + (d + 1) = i + d + 1 by omega]; exact mf.psort _ (by omega)))

theorem grp_lt (c : Ctx) (j : Nat) : c.grp j < 256 := by
  unfold Ctx.grp
  have := (c.pos j).isLt
  change (c.pos j).val < 2 ^ 24 at this
  omega

/-- A position's opening up to height 16, ending at `v`. -/
def Open16 (oracle : Oracle) (c : Ctx) (rows : List PublicRow) (j : Nat) (v : State) : Prop :=
  ∃ nonce : TwoPermutationPrototype.Words 2,
    C3PLeafRows rows oracle.compression oracle.permutation (c.pos j) nonce (c.vals j) ∧
    C2.T.Rows.Path (GradedStep rows) (LENGTH + (c.pos j).val) 0 16
      (c3pLeafDigest oracle.compression oracle.permutation (c.pos j) nonce (c.vals j)) v

theorem Open16.mono {oracle : Oracle} {c : Ctx} {rows rows' : List PublicRow} {j : Nat} {v : State}
    (o : Open16 oracle c rows j v) (inc : ∀ x ∈ rows, x ∈ rows') : Open16 oracle c rows' j v := by
  obtain ⟨n, l, p⟩ := o
  exact ⟨n, l.mono inc, path_rows_mono inc p⟩

/-! ### The reject tail -/

set_option maxRecDepth 20000 in
theorem reach_reject (oracle : Oracle) {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a)
    (hpc : st.pc.toNat = 4096 + 4 * 5827) {R : Cfg → Prop} : Reach oracle (st, rows) R := by
  have c0 : CodeAt 5827 [.ADDI .x5 .x0 1#12, .ADDI .x10 .x0 1#12] := codeAt_A (m := 948) (by rfl) (by decide)
  have c2 : C6.prog.getD 5829 .ECALL = .ECALL := (codeAt_A (m := 950) (ops := [.ECALL]) (by rfl) (by decide)).head
  refine reach_arun_then oracle hs hpc rfl c0 (by decide) ?_
  intro st1 hs1 hpc1
  have hf := fetch_at (st := st1) (k := 5829) hpc1 (by decide) c2
  have h5 : st1.getReg .x5 = 1#64 := by
    rw [hs1.1]
    c7run [arun_cons, arun_nil, BitVec.zero_add]
  have h10 : st1.getReg .x10 = 1#64 := by
    rw [hs1.1]
    c7run [arun_cons, arun_nil, BitVec.zero_add]
  refine Or.inl ⟨_, Steps.refl oracle _, ?_, ?_⟩
  · have h5' : st1.getReg .x5 ≠ 0 := by rw [h5]; decide
    simp only [dstep, hf, h5', ite_false]
  · rintro ⟨-, -, h⟩
    rw [h10] at h
    exact absurd h (by decide)

/-! ### Group-root comparison -/

/-- One word of the group-root comparison: equal words continue, unequal words reject. -/
theorem cmp_unit (oracle : Oracle) {k i : Nat} {off : BitVec 21} (hi : i < 4)
    (hc : CodeAt k [.LD .x29 .x20 (BitVec.ofNat 12 (1104 + 8 * i)), .LD .x30 .x28 (BitVec.ofNat 12 (8 * i)),
      .BEQ .x29 .x30 8#13, .JAL .x0 off]) (hk : k + 3 < 5827)
    (hoff : (signExtend21 off).toNat = 4 * (5827 - (k + 3)))
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k)
    (x20 : a.get .x20 = 2048#64) {D : Nat} (x28 : a.get .x28 = BitVec.ofNat 64 (8 * D)) (hD : D + 4 ≤ 2 ^ 33)
    {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * (k + 4) →
      (∀ g, g ≠ .x29 → g ≠ .x30 → a'.get g = a.get g) → a'.m = a.m → a.m (394 + i) = a.m (D + i) →
      Reach oracle (st', rows) R) :
    Reach oracle (st, rows) R := by
  have cL : CodeAt k [.LD .x29 .x20 (BitVec.ofNat 12 (1104 + 8 * i)), .LD .x30 .x28 (BitVec.ofNat 12 (8 * i))] :=
    hc.left (ys := [_, _])
  have cB : C6.prog.getD (k + 2) .ECALL = .BEQ .x29 .x30 8#13 := (hc.right (xs := [_, _])).head
  have cJ : C6.prog.getD (k + 3) .ECALL = .JAL .x0 off :=
    (hc.right (xs := [_, _, _])).head
  have hD8 : 8 * D + 32 < 18446744073709551616 := by omega
  have e29 : (arun a [.LD .x29 .x20 (BitVec.ofNat 12 (1104 + 8 * i)), .LD .x30 .x28 (BitVec.ofNat 12 (8 * i))]).get
      .x29 = a.m (394 + i) := by
    interval_cases i <;> c7run [arun_cons, arun_nil, x20, x28]
  have e30 : (arun a [.LD .x29 .x20 (BitVec.ofNat 12 (1104 + 8 * i)), .LD .x30 .x28 (BitVec.ofNat 12 (8 * i))]).get
      .x30 = a.m (D + i) := by
    interval_cases i <;> c7run [arun_cons, arun_nil, x20, x28]
  have em : (arun a [.LD .x29 .x20 (BitVec.ofNat 12 (1104 + 8 * i)), .LD .x30 .x28 (BitVec.ofNat 12 (8 * i))]).m =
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

theorem W4_shift {m m' : Memory} {A B : Nat} (h : ∀ i, i < 4 → m' (A + i) = m (B + i)) : W4 m' A = W4 m B := by
  unfold W4
  congr 1
  funext i
  exact h i.val i.isLt

theorem top_lt_of_W4 {m : Memory} {A r : Nat} (h : (W4 m A).toNat < 2 ^ (192 + r)) : (m (A + 3)).toNat < 2 ^ r := by
  rw [W4_toNat] at h
  rw [pow_add] at h
  have := Nat.lt_of_mul_lt_mul_left (a := 2 ^ 192) (lt_of_le_of_lt (Nat.le_add_left _ _) h)
  exact this

/-! ### The group block (words 5715–5744) -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **Group root.** A new group copies `GR` into `CT(256 + g)`; a repeated group must find
`CT(256 + g) = GR`, else the checker rejects. -/
theorem grp_blk (oracle : Oracle) {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a)
    (hpc : st.pc.toNat = 4096 + 4 * 5715) (x20 : a.get .x20 = 2048#64) {P : Nat} (hP : P < 2 ^ 24)
    (x27 : a.get .x27 = BitVec.ofNat 64 P) (x17 : a.get .x17 = BitVec.ofNat 64 (8 * CTw 256)) {G16 : Nat}
    (hG : G16 < 2 ^ 64) (x16 : a.get .x16 = BitVec.ofNat 64 G16) {R : Cfg → Prop}
    (hnew : P / 2 ^ 16 ≠ G16 → ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * 5745 →
      (∀ g, g ≠ .x6 → g ≠ .x16 → g ≠ .x28 → g ≠ .x29 → a'.get g = a.get g) →
      a'.get .x16 = BitVec.ofNat 64 (P / 2 ^ 16) →
      (∀ X, X < CTw (256 + P / 2 ^ 16) ∨ CTw (256 + P / 2 ^ 16) + 4 ≤ X → a'.m X = a.m X) →
      (∀ i, i < 4 → a'.m (CTw (256 + P / 2 ^ 16) + i) = a.m (394 + i)) → Reach oracle (st', rows) R)
    (hsame : P / 2 ^ 16 = G16 → ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * 5745 →
      (∀ g, g ≠ .x6 → g ≠ .x28 → g ≠ .x29 → g ≠ .x30 → a'.get g = a.get g) → a'.m = a.m →
      W4 a.m (CTw (256 + P / 2 ^ 16)) = W4 a.m 394 → Reach oracle (st', rows) R) :
    Reach oracle (st, rows) R := by
  have c0 : CodeAt 5715 [.SRLI .x6 .x27 16#6, .SLLI .x28 .x6 5#6, .ADD .x28 .x28 .x17] :=
    codeAt_A (m := 836) (by rfl) (by decide)
  have cB : C6.prog.getD 5718 .ECALL = .BEQ .x6 .x16 44#13 :=
    (codeAt_A (m := 839) (ops := [.BEQ .x6 .x16 44#13]) (by rfl) (by decide)).head
  have cN : CodeAt 5719 [.ADDI .x16 .x6 0#12, .LD .x29 .x20 1104#12, .SD .x28 .x29 0#12, .LD .x29 .x20 1112#12,
      .SD .x28 .x29 8#12, .LD .x29 .x20 1120#12, .SD .x28 .x29 16#12, .LD .x29 .x20 1128#12, .SD .x28 .x29 24#12] :=
    codeAt_A (m := 840) (by rfl) (by decide)
  have cJ : C6.prog.getD 5728 .ECALL = .JAL .x0 68#21 :=
    (codeAt_A (m := 849) (ops := [.JAL .x0 68#21]) (by rfl) (by decide)).head
  have u0 : CodeAt 5729 [.LD .x29 .x20 (BitVec.ofNat 12 (1104 + 8 * 0)), .LD .x30 .x28 (BitVec.ofNat 12 (8 * 0)),
      .BEQ .x29 .x30 8#13, .JAL .x0 380#21] := codeAt_A (m := 850) (by rfl) (by decide)
  have u1 : CodeAt 5733 [.LD .x29 .x20 (BitVec.ofNat 12 (1104 + 8 * 1)), .LD .x30 .x28 (BitVec.ofNat 12 (8 * 1)),
      .BEQ .x29 .x30 8#13, .JAL .x0 364#21] := codeAt_A (m := 854) (by rfl) (by decide)
  have u2 : CodeAt 5737 [.LD .x29 .x20 (BitVec.ofNat 12 (1104 + 8 * 2)), .LD .x30 .x28 (BitVec.ofNat 12 (8 * 2)),
      .BEQ .x29 .x30 8#13, .JAL .x0 348#21] := codeAt_A (m := 858) (by rfl) (by decide)
  have u3 : CodeAt 5741 [.LD .x29 .x20 (BitVec.ofNat 12 (1104 + 8 * 3)), .LD .x30 .x28 (BitVec.ofNat 12 (8 * 3)),
      .BEQ .x29 .x30 8#13, .JAL .x0 332#21] := codeAt_A (m := 862) (by rfl) (by decide)
  have hg : P / 2 ^ 16 < 256 := by omega
  have hC1 : 398 ≤ CTw (256 + P / 2 ^ 16) := by unfold CTw; omega
  have hC2 : CTw (256 + P / 2 ^ 16) + 4 ≤ 2 ^ 33 := by unfold CTw; omega
  have hC8 : 8 * CTw (256 + P / 2 ^ 16) + 32 < 18446744073709551616 := by omega
  refine reach_arun_then oracle hs hpc rfl c0 (by decide) ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 5718 := hpc1
  set a1 := arun a [.SRLI .x6 .x27 16#6, .SLLI .x28 .x6 5#6, .ADD .x28 .x28 .x17] with ha1
  have fr1 : ∀ g, g ≠ .x6 → g ≠ .x28 → a1.get g = a.get g := fun g h1 h2 =>
    arun_get_of_not_mem _ _ _ (by
      simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or]
      exact ⟨h1, h2, h2⟩)
  have em1 : a1.m = a.m := by simp only [ha1, arun_cons, arun_nil, astep, AS.m_set]
  have e6 : a1.get .x6 = BitVec.ofNat 64 (P / 2 ^ 16) := by
    rw [ha1]
    c7run [arun_cons, arun_nil, x27]
  have e28 : a1.get .x28 = BitVec.ofNat 64 (8 * CTw (256 + P / 2 ^ 16)) := by
    rw [show 8 * CTw (256 + P / 2 ^ 16) = P / 2 ^ 16 * 2 ^ 5 + 8 * CTw 256 by unfold CTw; omega, ha1]
    c7run [arun_cons, arun_nil, x27, x17]
  have e20 : a1.get .x20 = 2048#64 := (fr1 _ (by decide) (by decide)).trans x20
  have e16 : a1.get .x16 = BitVec.ofNat 64 G16 := (fr1 _ (by decide) (by decide)).trans x16
  have hd := dstep_beq oracle (rows := rows) hs1 hpc1' (by decide) cB
  refine reach_br oracle hd hs1 (fun hcnd => ?_) (fun hcnd => ?_)
  · -- the same group as the previous position: compare
    rw [e6, e16, beq_iff_eq] at hcnd
    have hgG : P / 2 ^ 16 = G16 := by
      have := congrArg BitVec.toNat hcnd
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    have hpc2 : (st1.setPC (st1.pc + signExtend13 44#13)).pc.toNat = 4096 + 4 * 5729 := by
      rw [pc_setPC]; exact (pc_fwd hpc1' (d := 11) (by decide) (by decide)).trans (by decide)
    refine cmp_unit oracle (i := 0) (by decide) u0 (by decide) (by decide) (sim_setPC hs1 _) hpc2 e20 e28 hC2 ?_
    intro s2 b2 hs2 hpc2 fr2 em2 q0
    have b2x20 : b2.get .x20 = 2048#64 := (fr2 _ (by decide) (by decide)).trans e20
    have b2x28 : b2.get .x28 = BitVec.ofNat 64 (8 * CTw (256 + P / 2 ^ 16)) := (fr2 _ (by decide) (by decide)).trans e28
    refine cmp_unit oracle (i := 1) (by decide) u1 (by decide) (by decide) hs2 hpc2 b2x20 b2x28 hC2 ?_
    intro s3 b3 hs3 hpc3 fr3 em3 q1
    have b3x20 : b3.get .x20 = 2048#64 := (fr3 _ (by decide) (by decide)).trans b2x20
    have b3x28 : b3.get .x28 = BitVec.ofNat 64 (8 * CTw (256 + P / 2 ^ 16)) := (fr3 _ (by decide) (by decide)).trans b2x28
    refine cmp_unit oracle (i := 2) (by decide) u2 (by decide) (by decide) hs3 hpc3 b3x20 b3x28 hC2 ?_
    intro s4 b4 hs4 hpc4 fr4 em4 q2
    have b4x20 : b4.get .x20 = 2048#64 := (fr4 _ (by decide) (by decide)).trans b3x20
    have b4x28 : b4.get .x28 = BitVec.ofNat 64 (8 * CTw (256 + P / 2 ^ 16)) := (fr4 _ (by decide) (by decide)).trans b3x28
    refine cmp_unit oracle (i := 3) (by decide) u3 (by decide) (by decide) hs4 hpc4 b4x20 b4x28 hC2 ?_
    intro s5 b5 hs5 hpc5 fr5 em5 q3
    rw [em4, em3, em2, em1] at q3
    rw [em3, em2, em1] at q2
    rw [em2, em1] at q1
    rw [em1] at q0
    refine hsame hgG s5 b5 hs5 hpc5 (fun g h1 h2 h3 h4 => ?_) (by rw [em5, em4, em3, em2, em1]) ?_
    · rw [fr5 g h3 h4, fr4 g h3 h4, fr3 g h3 h4, fr2 g h3 h4, fr1 g h1 h2]
    · refine W4_shift fun i hi => ?_
      interval_cases i
      · exact q0.symm
      · exact q1.symm
      · exact q2.symm
      · exact q3.symm
  · -- a new group: store the group root
    have hpc2 : (st1.setPC (st1.pc + 4)).pc.toNat = 4096 + 4 * 5719 := by
      rw [pc_setPC]; exact pc_next hpc1' (by decide)
    refine reach_arun_then oracle (sim_setPC hs1 _) hpc2 rfl cN (by decide) ?_
    intro st2 hs2 hpc3
    have hpc3' : st2.pc.toNat = 4096 + 4 * 5728 := hpc3
    have hgG : P / 2 ^ 16 ≠ G16 := by
      intro e
      rw [e6, e16, e] at hcnd
      simp at hcnd
    refine Reach.step (dstep_jal oracle (rows := rows) hpc3' (by decide) cJ) ?_
    refine hnew hgG _ _ (sim_setPC hs2 _) ?_ (fun g h1 h2 h3 h4 => ?_) ?_ ?_ ?_
    · rw [pc_setPC]; exact (pc_fwd hpc3' (d := 17) (by decide) (by decide)).trans (by decide)
    · rw [arun_get_of_not_mem _ _ _ (by
        simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
          not_or]
        exact ⟨h2, h4, h4, h4, h4⟩), fr1 g h1 h3]
    · c7run [arun_cons, arun_nil, e6, BitVec.add_zero]
    · intro X hX
      generalize CTw (256 + P / 2 ^ 16) = C at e28 hC1 hC2 hC8 hX ⊢
      c7run [arun_cons, arun_nil, e20, e28, em1]
    · intro i hi
      generalize CTw (256 + P / 2 ^ 16) = C at e28 hC1 hC2 hC8 ⊢
      interval_cases i <;> c7run [arun_cons, arun_nil, e20, e28, em1]

/-- A branch whose taken successor is final and whose fall-through continues. -/
theorem reach_br_tf (oracle : Oracle) {st : MachineState} {rows : List PublicRow} {R : Cfg → Prop}
    {cond : Bool} {off : BitVec 13}
    (hd : dstep oracle img (st, rows) = some (st.setPC (if cond then st.pc + signExtend13 off else st.pc + 4), rows))
    (ht : cond = true → R ((st.setPC (st.pc + signExtend13 off)), rows))
    (hf : cond = false → Reach oracle ((st.setPC (st.pc + 4)), rows) R) : Reach oracle (st, rows) R := by
  cases cond with
  | true => exact Reach.of_steps1 (Steps1.of_step hd) (ht rfl)
  | false => exact Reach.step hd (hf rfl)

/-! ### The latch (words 5745–5749) -/

set_option maxRecDepth 20000 in
theorem latch (oracle : Oracle) {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a)
    (hpc : st.pc.toNat = 4096 + 4 * 5745) {J K : Nat} (hJK : J < K) (hK : K ≤ 2 ^ 24)
    (x14 : a.get .x14 = BitVec.ofNat 64 (8 * (IDXw + J))) (x15 : a.get .x15 = BitVec.ofNat 64 (8 * (IDXw + K)))
    (x21 : a.get .x21 = BitVec.ofNat 64 (8 * (PRFw + 52 * J)))
    (x25 : a.get .x25 = BitVec.ofNat 64 (8 * (VALw + 32 * J))) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS), Sim st' a' →
      (∀ g, g ≠ .x14 → g ≠ .x21 → g ≠ .x25 → a'.get g = a.get g) → a'.m = a.m →
      a'.get .x14 = BitVec.ofNat 64 (8 * (IDXw + (J + 1))) →
      a'.get .x21 = BitVec.ofNat 64 (8 * (PRFw + 52 * (J + 1))) →
      a'.get .x25 = BitVec.ofNat 64 (8 * (VALw + 32 * (J + 1))) →
      (J + 1 < K ∧ st'.pc.toNat = 4096 + 4 * 4916) ∨ (J + 1 = K ∧ st'.pc.toNat = 4096 + 4 * 5750) →
      R (st', rows)) :
    Reach oracle (st, rows) R := by
  have c0 : CodeAt 5745 [.ADDI .x25 .x25 256#12, .ADDI .x21 .x21 416#12, .ADDI .x14 .x14 8#12] :=
    codeAt_A (m := 866) (by rfl) (by decide)
  have cB : C6.prog.getD 5748 .ECALL = .BEQ .x14 .x15 8#13 :=
    (codeAt_A (m := 869) (ops := [.BEQ .x14 .x15 8#13]) (by rfl) (by decide)).head
  have cJ : C6.prog.getD 5749 .ECALL = .JAL .x0 2093820#21 :=
    (codeAt_A (m := 870) (ops := [.JAL .x0 2093820#21]) (by rfl) (by decide)).head
  have b1 : 8 * (IDXw + K) < 18446744073709551616 := by unfold IDXw; omega
  have b2 : 8 * (PRFw + 52 * K) < 18446744073709551616 := by unfold PRFw; omega
  have b3 : 8 * (VALw + 32 * K) < 18446744073709551616 := by unfold VALw; omega
  refine reach_arun_then oracle hs hpc rfl c0 (by decide) ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 5748 := hpc1
  set a1 := arun a [.ADDI .x25 .x25 256#12, .ADDI .x21 .x21 416#12, .ADDI .x14 .x14 8#12] with ha1
  have fr1 : ∀ g, g ≠ .x14 → g ≠ .x21 → g ≠ .x25 → a1.get g = a.get g := fun g h1 h2 h3 =>
    arun_get_of_not_mem _ _ _ (by
      simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or]
      exact ⟨h3, h2, h1⟩)
  have em1 : a1.m = a.m := by simp only [ha1, arun_cons, arun_nil, astep, AS.m_set]
  have e14 : a1.get .x14 = BitVec.ofNat 64 (8 * (IDXw + (J + 1))) := by
    rw [show 8 * (IDXw + (J + 1)) = 8 * (IDXw + J) + 8 by omega, ha1]
    c7run [arun_cons, arun_nil, x14]
  have e21 : a1.get .x21 = BitVec.ofNat 64 (8 * (PRFw + 52 * (J + 1))) := by
    rw [show 8 * (PRFw + 52 * (J + 1)) = 8 * (PRFw + 52 * J) + 416 by omega, ha1]
    c7run [arun_cons, arun_nil, x21]
  have e25 : a1.get .x25 = BitVec.ofNat 64 (8 * (VALw + 32 * (J + 1))) := by
    rw [show 8 * (VALw + 32 * (J + 1)) = 8 * (VALw + 32 * J) + 256 by omega, ha1]
    c7run [arun_cons, arun_nil, x25]
  have e15 : a1.get .x15 = BitVec.ofNat 64 (8 * (IDXw + K)) := (fr1 _ (by decide) (by decide) (by decide)).trans x15
  have hd := dstep_beq oracle (rows := rows) hs1 hpc1' (by decide) cB
  refine reach_br_tf oracle hd (fun hcnd => ?_) (fun hcnd => ?_)
  · rw [e14, e15, beq_iff_eq] at hcnd
    have hJ : J + 1 = K := by
      have := congrArg BitVec.toNat hcnd
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt b1] at this
      omega
    refine hR _ a1 (sim_setPC hs1 _) fr1 em1 e14 e21 e25 (Or.inr ⟨hJ, ?_⟩)
    rw [pc_setPC]; exact (pc_fwd hpc1' (d := 2) (by decide) (by decide)).trans (by decide)
  · rw [e14, e15] at hcnd
    have hJ : J + 1 ≠ K := by
      intro e
      rw [e] at hcnd
      simp at hcnd
    have hpc2 : (st1.setPC (st1.pc + 4)).pc.toNat = 4096 + 4 * 5749 := by
      rw [pc_setPC]; exact pc_next hpc1' (by decide)
    refine Reach.of_steps1 (Steps1.of_step (dstep_jal oracle (rows := rows) hpc2 (by decide) cJ)) ?_
    refine hR _ a1 (sim_setPC (sim_setPC hs1 _) _) fr1 em1 e14 e21 e25 (Or.inl ⟨by omega, ?_⟩)
    rw [pc_setPC]
    exact (pc_back hpc2 (d := 833) (by decide) (by decide) (by decide)).trans (by decide)

/-! ### The loop invariant -/

theorem LR.of_regs {a a' : AS} (lr : LR a) (h : ∀ g, g ∈ [Reg.x4, .x5, .x11, .x13, .x20, .x26] → a'.get g = a.get g) :
    LR a' :=
  ⟨(h _ (by decide)).trans lr.x4, (h _ (by decide)).trans lr.x5, (h _ (by decide)).trans lr.x11,
    (h _ (by decide)).trans lr.x13, (h _ (by decide)).trans lr.x20, (h _ (by decide)).trans lr.x26⟩

/-- The registers the record loop needs at its head; the leaf sets `a1` and `a3` itself. -/
structure LR0 (a : AS) : Prop where
  x4 : a.get .x4 = 16383#64
  x5 : a.get .x5 = 0#64
  x20 : a.get .x20 = 2048#64
  x26 : a.get .x26 = 2560#64

theorem LR.lr0 {a : AS} (lr : LR a) : LR0 a := ⟨lr.x4, lr.x5, lr.x20, lr.x26⟩

/-- **Record-loop invariant** at word 4916, before position `J`. -/
structure RI (oracle : Oracle) (c : Ctx) (J : Nat) (a : AS) (rows : List PublicRow) : Prop where
  jk : J < c.K
  lr : LR0 a
  mf : MF c a.m
  ctb : CTB a.m
  pad : Pad a.m
  x3 : a.get .x3 = BitVec.ofNat 64 (512 + 8 * c.cnt)
  x8 : a.get .x8 = BitVec.ofNat 64 (8 * CMw)
  x14 : a.get .x14 = BitVec.ofNat 64 (8 * (IDXw + J))
  x15 : a.get .x15 = BitVec.ofNat 64 (8 * (IDXw + c.K))
  x16 : a.get .x16 = BitVec.ofNat 64 (if J = 0 then 18446744073709551615 else c.grp (J - 1))
  x17 : a.get .x17 = BitVec.ofNat 64 (8 * CTw 256)
  x21 : a.get .x21 = BitVec.ofNat 64 (8 * (PRFw + 52 * J))
  x25 : a.get .x25 = BitVec.ofNat 64 (8 * (VALw + 32 * J))
  paths : ∀ j < J, Open16 oracle c rows j (W4 a.m (CTw (256 + c.grp j)))

/-- After the record loop (word 5750). -/
structure RX (oracle : Oracle) (c : Ctx) (a : AS) (rows : List PublicRow) : Prop where
  lr : LR a
  mf : MF c a.m
  ctb : CTB a.m
  x3 : a.get .x3 = BitVec.ofNat 64 (512 + 8 * c.cnt)
  x8 : a.get .x8 = BitVec.ofNat 64 (8 * CMw)
  x17 : a.get .x17 = BitVec.ofNat 64 (8 * CTw 256)
  paths : ∀ j < c.K, Open16 oracle c rows j (W4 a.m (CTw (256 + c.grp j)))

def RecNext (oracle : Oracle) (c : Ctx) (J : Nat) (d : Cfg) : Prop :=
  ∃ a', Sim d.1 a' ∧ ((d.1.pc.toNat = 4096 + 4 * 4916 ∧ RI oracle c (J + 1) a' d.2) ∨
    (d.1.pc.toNat = 4096 + 4 * 5750 ∧ RX oracle c a' d.2))

/-! ### Dispatch and leaf -/

set_option maxHeartbeats 1000000 in
/-- Words 4916–5076: read the position, dispatch on its parity and run the leaf. -/
theorem pos_entry (oracle : Oracle) (c : Ctx) {J : Nat} {st : MachineState} {a : AS} {rows : List PublicRow}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 4916) (lr : LR0 a) (mf : MF c a.m) (hJ : J < c.K)
    (pad : Pad a.m) (x14 : a.get .x14 = BitVec.ofNat 64 (8 * (IDXw + J)))
    (x21 : a.get .x21 = BitVec.ofNat 64 (8 * (PRFw + 52 * J)))
    (x25 : a.get .x25 = BitVec.ofNat 64 (8 * (VALw + 32 * J))) {R : Cfg → Prop}
    (hR : ∀ (st1 : MachineState) (a1 : AS) (rows1 : List PublicRow) (nonce : TwoPermutationPrototype.Words 2),
      Sim st1 a1 → st1.pc.toNat = 4096 + 4 * 5077 → (∀ x ∈ rows, x ∈ rows1) →
      PI oracle a rows1 (c.pos J).val
        (c3pLeafDigest oracle.compression oracle.permutation (c.pos J) nonce (c.vals J)) 0 256 256 a1 rows1 →
      C3PLeafRows rows1 oracle.compression oracle.permutation (c.pos J) nonce (c.vals J) →
      Reach oracle (st1, rows1) R) :
    Reach oracle (st, rows) R := by
  have cD := code_disp
  have hI : 8 * (IDXw + J) < 18446744073709551616 := by unfold IDXw; have := mf.k2; omega
  have hK := mf.k2
  refine reach_arun_then oracle hs hpc rfl cD.left (by decide) ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 4918 := hpc1
  set ad := arun a disp with had
  have frd : ∀ g, g ≠ .x27 → g ≠ .x6 → ad.get g = a.get g := fun g h1 h2 =>
    arun_get_of_not_mem _ _ _ (by
      simp only [disp, Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or]
      exact ⟨h1, h2⟩)
  have emd : ad.m = a.m := by simp only [had, disp, arun_cons, arun_nil, astep, AS.m_set]
  have pm := mf.pmem J hJ
  have e27 : ad.get .x27 = BitVec.ofNat 64 (c.pos J).val := by
    rw [had]; unfold disp; c7run [arun_cons, arun_nil, x14, pm, BitVec.add_zero]
  have e6 : ad.get .x6 = BitVec.ofNat 64 ((c.pos J).val % 2) := by
    rw [had]; unfold disp; c7run [arun_cons, arun_nil, x14, pm, BitVec.add_zero]
  have cB : C6.prog.getD 4918 .ECALL = .BNE .x6 .x0 324#13 := (cD.right (xs := disp)).head
  have hd := dstep_bne oracle (rows := rows) hs1 hpc1' (by decide) cB
  have hVw : 394 ≤ VALw + 32 * J := by unfold VALw; omega
  have hVw' : VALw + 32 * J + 32 ≤ 2 ^ 33 := by unfold VALw; omega
  have hXw : 394 ≤ PRFw + 52 * J := by unfold PRFw; omega
  have hXw' : PRFw + 52 * J + 6 ≤ 2 ^ 33 := by unfold PRFw; omega
  have hv : ∀ i (h : i < 32), ad.m (VALw + 32 * J + i) = c.vals J ⟨i, h⟩ := fun i h => by
    rw [emd]; exact mf.vmem J hJ i h
  have x5 : ad.get .x5 = 0#64 := (frd _ (by decide) (by decide)).trans lr.x5
  have x20 : ad.get .x20 = 2048#64 := (frd _ (by decide) (by decide)).trans lr.x20
  have x21' : ad.get .x21 = BitVec.ofNat 64 (8 * (PRFw + 52 * J)) := (frd _ (by decide) (by decide)).trans x21
  have x25' : ad.get .x25 = BitVec.ofNat 64 (8 * (VALw + 32 * J)) := (frd _ (by decide) (by decide)).trans x25
  have post : LeafPost oracle ad rows (c.pos J) (PRFw + 52 * J) (c.vals J) 5077 (fun d => Reach oracle d R) := by
    intro st2 a2 rows2 hs2 hpc2 hreg h11 h13 hmem hinc hleaf hkb
    obtain ⟨s, kb⟩ := hkb
    refine hR st2 a2 rows2 _ hs2 hpc2 hinc ⟨?_, ?_, ?_, ?_, ?_, fun _ h => h, ?_⟩ hleaf
    · exact ⟨(hreg _ (by decide)).trans ((frd _ (by decide) (by decide)).trans lr.x4),
        (hreg _ (by decide)).trans ((frd _ (by decide) (by decide)).trans lr.x5), h11, h13,
        (hreg _ (by decide)).trans ((frd _ (by decide) (by decide)).trans lr.x20),
        (hreg _ (by decide)).trans ((frd _ (by decide) (by decide)).trans lr.x26)⟩
    · exact (hreg _ (by decide)).trans e27
    · intro g hg
      have n27 : g ≠ .x27 := fun e => hg (e ▸ (by decide))
      have n6 : g ≠ .x6 := fun e => hg (e ▸ (by decide))
      exact (hreg g (fun h => hg (leaf_pos g h))).trans (frd g n27 n6)
    · intro X hX
      exact (hmem X (by omega)).trans (by rw [emd])
    · refine pad_congr pad (fun X h1 h2 => (hmem X (by omega)).trans (by rw [emd])) ?_
      rw [hmem 335 (by omega), emd]
      exact pad.2.2.2
    · refine ⟨_, s, C2.T.Rows.Path.done _ _ _, ?_, BitVec.isLt _, BitVec.isLt _⟩
      rw [pow_zero, Nat.div_one]
      exact kb
  refine reach_br oracle hd hs1 (fun hcnd => ?_) (fun hcnd => ?_)
  · -- odd
    have ho : (c.pos J).val % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (c.pos J).val with h | h
      · rw [e6, h, AS.get_x0] at hcnd
        simp at hcnd
      · exact h
    have hpc2 : (st1.setPC (st1.pc + signExtend13 324#13)).pc.toNat = 4096 + 4 * 4999 := by
      rw [pc_setPC]; exact (pc_fwd hpc1' (d := 81) (by decide) (by decide)).trans (by decide)
    exact Reach.bind (Q := fun d => Reach oracle d R)
      (leaf_odd oracle code_leafO (by decide) (sim_setPC hs1 _) hpc2 x5 x20 x21' x25' (c.pos J) e27 ho hVw hVw' hXw
        hXw' hv post) (fun _ h => h)
  · -- even
    have he : (c.pos J).val % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (c.pos J).val with h | h
      · exact h
      · rw [e6, h, AS.get_x0] at hcnd
        simp at hcnd
    have hpc2 : (st1.setPC (st1.pc + 4)).pc.toNat = 4096 + 4 * 4919 := by
      rw [pc_setPC]; exact pc_next hpc1' (by decide)
    exact Reach.bind (Q := fun d => Reach oracle d R)
      (leaf_even oracle code_leafE (by decide) (sim_setPC hs1 _) hpc2 x5 x20 x21' x25' (c.pos J) e27 he hVw hVw' hXw
        hXw' hv post) (fun _ h => h)

/-! ### One iteration -/

/-- The latch and the invariant for the next position. -/
theorem rec_finish (oracle : Oracle) (c : Ctx) {J : Nat} {a : AS} {rows : List PublicRow}
    (ri : RI oracle c J a rows) {st3 : MachineState} {a3 : AS} {rows3 : List PublicRow} (hs3 : Sim st3 a3)
    (hpc3 : st3.pc.toNat = 4096 + 4 * 5745) (hreg : ∀ g, g ∉ posRegs → g ≠ .x16 → a3.get g = a.get g)
    (lr3 : LR a3) (x16 : a3.get .x16 = BitVec.ofNat 64 (c.grp J)) (fr : Frame a.m a3.m) (ctb : CTB a3.m)
    (pad : Pad a3.m) (paths : ∀ j < J + 1, Open16 oracle c rows3 j (W4 a3.m (CTw (256 + c.grp j)))) :
    Reach oracle (st3, rows3) (RecNext oracle c J) := by
  have g3 : a3.get .x3 = a.get .x3 := hreg _ (by decide) (by decide)
  have g8 : a3.get .x8 = a.get .x8 := hreg _ (by decide) (by decide)
  have g14 : a3.get .x14 = a.get .x14 := hreg _ (by decide) (by decide)
  have g15 : a3.get .x15 = a.get .x15 := hreg _ (by decide) (by decide)
  have g17 : a3.get .x17 = a.get .x17 := hreg _ (by decide) (by decide)
  have g21 : a3.get .x21 = a.get .x21 := hreg _ (by decide) (by decide)
  have g25 : a3.get .x25 = a.get .x25 := hreg _ (by decide) (by decide)
  refine latch oracle hs3 hpc3 ri.jk ri.mf.k2 (g14.trans ri.x14) (g15.trans ri.x15) (g21.trans ri.x21)
    (g25.trans ri.x25) ?_
  intro st4 a4 hs4 fr4 em4 e14 e21 e25 hcase
  have lr4 : LR a4 := LR.of_regs lr3 fun g hg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact fr4 _ (by decide) (by decide) (by decide)
  have mf4 : MF c a4.m := ri.mf.frame (by rw [em4]; exact fr)
  have paths4 : ∀ j < J + 1, Open16 oracle c rows3 j (W4 a4.m (CTw (256 + c.grp j))) := by
    rw [em4]; exact paths
  rcases hcase with ⟨hlt, hpc4⟩ | ⟨heq, hpc4⟩
  · refine ⟨a4, hs4, Or.inl ⟨hpc4, ⟨hlt, lr4.lr0, mf4, by rw [em4]; exact ctb, by rw [em4]; exact pad, ?_, ?_, e14, ?_,
      ?_, ?_, e21, e25, paths4⟩⟩⟩
    · exact (fr4 _ (by decide) (by decide) (by decide)).trans (g3.trans ri.x3)
    · exact (fr4 _ (by decide) (by decide) (by decide)).trans (g8.trans ri.x8)
    · exact (fr4 _ (by decide) (by decide) (by decide)).trans (g15.trans ri.x15)
    · rw [fr4 _ (by decide) (by decide) (by decide), x16]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    · exact (fr4 _ (by decide) (by decide) (by decide)).trans (g17.trans ri.x17)
  · refine ⟨a4, hs4, Or.inr ⟨hpc4, ⟨lr4, mf4, by rw [em4]; exact ctb, ?_, ?_, ?_, ?_⟩⟩⟩
    · exact (fr4 _ (by decide) (by decide) (by decide)).trans (g3.trans ri.x3)
    · exact (fr4 _ (by decide) (by decide) (by decide)).trans (g8.trans ri.x8)
    · exact (fr4 _ (by decide) (by decide) (by decide)).trans (g17.trans ri.x17)
    · rw [← heq]; exact paths4

set_option maxHeartbeats 2000000 in
/-- **One record-loop iteration** from `RI J`. -/
theorem rec_step (oracle : Oracle) (c : Ctx) {J : Nat} {st : MachineState} {a : AS} {rows : List PublicRow}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 4916) (ri : RI oracle c J a rows) :
    Reach oracle (st, rows) (RecNext oracle c J) := by
  refine pos_entry oracle c hs hpc ri.lr ri.mf ri.jk ri.pad ri.x14 ri.x21 ri.x25 ?_
  intro st1 a1 rows1 nonce hs1 hpc1 hinc1 pi hleaf
  refine Reach.bind (Q := fun d => Reach oracle d (RecNext oracle c J))
    (pos_levels oracle (c.pos J).isLt hs1 hpc1 pi ?_) (fun _ h => h)
  intro st2 a2 rows2 hs2 hpc2 pg
  have hP : (c.pos J).val < 2 ^ 24 := (c.pos J).isLt
  have hgJ : c.grp J = (c.pos J).val / 2 ^ 16 := rfl
  have e16 : a2.get .x16 = BitVec.ofNat 64 (if J = 0 then 18446744073709551615 else c.grp (J - 1)) :=
    (pg.regs _ (by decide)).trans ri.x16
  have e17 : a2.get .x17 = BitVec.ofNat 64 (8 * CTw 256) := (pg.regs _ (by decide)).trans ri.x17
  have hG : (if J = 0 then 18446744073709551615 else c.grp (J - 1)) < 2 ^ 64 := by
    split
    · norm_num
    · have := grp_lt c (J - 1); omega
  have inc : ∀ x ∈ rows, x ∈ rows2 := fun x hx => pg.grow x (hinc1 x hx)
  have hg256 : (c.pos J).val / 2 ^ 16 < 256 := by omega
  have hC : CTw (256 + (c.pos J).val / 2 ^ 16) = 4193536 + 4 * (256 + (c.pos J).val / 2 ^ 16) := rfl
  have hJK := ri.jk
  refine grp_blk oracle hs2 hpc2 pg.lr.x20 hP pg.x27 e17 hG e16 ?_ ?_
  · -- new group
    intro hne st3 a3 hs3 hpc3 fr3 x16' mo3 mi3
    have mo : ∀ X, X < 320 ∨ (398 ≤ X ∧ X < CTw (256 + (c.pos J).val / 2 ^ 16)) ∨
        CTw (256 + (c.pos J).val / 2 ^ 16) + 4 ≤ X → a3.m X = a.m X := fun X hX =>
      (mo3 X (by omega)).trans (pg.mem X (by omega))
    refine rec_finish oracle c ri hs3 hpc3 (fun g hg h16 => ?_) ?_ x16' ?_ ?_ ?_ ?_
    · have n6 : g ≠ .x6 := fun e => hg (e ▸ (by decide))
      have n28 : g ≠ .x28 := fun e => hg (e ▸ (by decide))
      have n29 : g ≠ .x29 := fun e => hg (e ▸ (by decide))
      exact (fr3 g n6 h16 n28 n29).trans (pg.regs g hg)
    · refine LR.of_regs pg.lr fun g hg => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact fr3 _ (by decide) (by decide) (by decide) (by decide)
    · intro X hX
      exact mo X (by unfold CTw at *; omega)
    · intro n hn
      by_cases hn' : n = 256 + (c.pos J).val / 2 ^ 16
      · subst hn'
        rw [mi3 3 (by decide)]
        have := top_lt_of_W4 (r := 43) (A := 394) pg.small
        omega
      · rw [mo _ (by unfold CTw; omega)]
        exact ri.ctb n hn
    · refine pad_congr pg.pad (fun X h1 h2 => mo3 X (by unfold CTw; omega)) ?_
      rw [mo3 335 (by unfold CTw; omega)]
      exact pg.pad.2.2.2
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · have hJ0 : J ≠ 0 := by omega
        have hne' : (c.pos J).val / 2 ^ 16 ≠ c.grp (J - 1) := by
          simp only [hJ0, ↓reduceIte] at hne
          exact hne
        have s1 : (c.pos j).val ≤ (c.pos (J - 1)).val := by
          have := psorted ri.mf (J - 1 - j) j (by omega)
          rwa [show j + (J - 1 - j) = J - 1 by omega] at this
        have s2 : (c.pos (J - 1)).val < (c.pos J).val := by
          have := ri.mf.psort (J - 1) (by omega)
          rwa [show J - 1 + 1 = J by omega] at this
        have g1 : c.grp j ≤ c.grp (J - 1) := Nat.div_le_div_right s1
        have g2 : c.grp (J - 1) ≤ (c.pos J).val / 2 ^ 16 := Nat.div_le_div_right s2.le
        have glt : c.grp j < (c.pos J).val / 2 ^ 16 := by omega
        have e : W4 a3.m (CTw (256 + c.grp j)) = W4 a.m (CTw (256 + c.grp j)) :=
          W4_congr fun i hi => mo _ (by unfold CTw; omega)
        rw [e]
        exact (ri.paths j hj).mono inc
      · refine ⟨nonce, hleaf.mono pg.grow, ?_⟩
        rw [show W4 a3.m (CTw (256 + c.grp j)) = W4 a2.m 394 from W4_shift mi3]
        exact pg.path
  · -- the group of the previous position
    intro heq st3 a3 hs3 hpc3 fr3 em3 hw
    have mo : ∀ X, X < 320 ∨ 398 ≤ X → a3.m X = a.m X := fun X hX => by rw [em3]; exact pg.mem X hX
    refine rec_finish oracle c ri hs3 hpc3 (fun g hg h16 => ?_) ?_ ?_ ?_ ?_ ?_ ?_
    · have n6 : g ≠ .x6 := fun e => hg (e ▸ (by decide))
      have n28 : g ≠ .x28 := fun e => hg (e ▸ (by decide))
      have n29 : g ≠ .x29 := fun e => hg (e ▸ (by decide))
      have n30 : g ≠ .x30 := fun e => hg (e ▸ (by decide))
      exact (fr3 g n6 n28 n29 n30).trans (pg.regs g hg)
    · refine LR.of_regs pg.lr fun g hg => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact fr3 _ (by decide) (by decide) (by decide) (by decide)
    · rw [hgJ, fr3 _ (by decide) (by decide) (by decide) (by decide), e16, ← heq]
    · intro X hX
      exact mo X (by unfold CTw at *; omega)
    · intro n hn
      rw [mo _ (by unfold CTw; omega)]
      exact ri.ctb n hn
    · rw [em3]; exact pg.pad
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · have e : W4 a3.m (CTw (256 + c.grp j)) = W4 a.m (CTw (256 + c.grp j)) :=
          W4_congr fun i hi => mo _ (by unfold CTw; omega)
        rw [e]
        exact (ri.paths j hj).mono inc
      · refine ⟨nonce, hleaf.mono pg.grow, ?_⟩
        rw [em3, show c.grp j = (c.pos j).val / 2 ^ 16 from rfl, hw]
        exact pg.path

end CommitGolfCandidate.C7
