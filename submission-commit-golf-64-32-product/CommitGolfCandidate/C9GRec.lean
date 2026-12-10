import CommitGolfCandidate.C9GPos

/-! # C9 Phase C: the record loop, forward and exact

Forward versions of C7's record-loop blocks (dispatch and leaf, the sixteen levels, the group-root
store or comparison, the latch). The loop invariant `GRI` adds to C7's register and memory facts
the exact contents of the cap-table entries written so far (`CT(256 + g)` holds the honest group
root) and the bit-buffer position (`610 J` stream bits consumed before record `J`). The record
words and stream bits are required to encode the honest values (`HRec`); a repeated group then
always passes the comparison, so the loop never rejects. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7 CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ### Record contents -/

/-! ### Frontier fields -/

/-- Stream width of the top word of a cap-frontier node (`capWidth - 192`). -/
def frW (n : Nat) : Nat := if 256 ≤ n then 39 else 46

theorem frW_ge (n : Nat) : 39 ≤ frW n := by unfold frW; split <;> omega
theorem frW_le (n : Nat) : frW n ≤ 46 := by unfold frW; split <;> omega

/-- Stream bits of the frontier entries before entry `i`. -/
def frOff (c : Ctx) : Nat → Nat
  | 0 => 0
  | i + 1 => frOff c i + frW (c.fl i)

theorem frOff_mono (c : Ctx) : ∀ d i, frOff c i ≤ frOff c (i + d)
  | 0, _ => le_rfl
  | d + 1, i => le_trans (frOff_mono c d i) (by rw [show i + (d + 1) = i + d + 1 by omega]; exact Nat.le_add_right _ _)

/-- The frontier entries: three section-A words and `frW` stream bits encode the honest node. -/
def FrOK (hp : Nat → Digest) (c : Ctx) (SB Aw c0 : Nat) (m : Memory) : Prop :=
  ∀ i < c.cnt, sib3 m (Aw + 3 * i) (BitVec.ofNat 64 (SB / 2 ^ (c0 + frOff c i) % 2 ^ frW (c.fl i))) = hp (c.fl i)

theorem FrOK.frame {hp : Nat → Digest} {c : Ctx} {SB Aw c0 : Nat} {m m' : Memory} (h : FrOK hp c SB Aw c0 m)
    (f : ∀ X, Aw ≤ X → m' X = m X) : FrOK hp c SB Aw c0 m' := fun i hi => by
  rw [← h i hi]
  exact sib3_congr _ (fun k hk => f _ (by omega))

/-- The record of position `j` (A words from `PRFw + 52 j`, stream bits from `610 j`) and the stream
encode the honest leaf, its level-0 sibling and its siblings at heights 1–15. -/
structure HRec (oracle : Oracle) (hp : Nat → Digest) (c : Ctx) (SB Bw : Nat) (m : Memory) : Prop where
  leaf : ∀ j < c.K, c3pLeafDigest oracle.compression oracle.permutation (c.pos j)
      (fun i => m (PRFw + 52 * j + i.val)) (c.vals j) = hp (LENGTH + (c.pos j).val)
  l0 : ∀ j < c.K, W4 m (PRFw + 52 * j + 2) = hp ((LENGTH + (c.pos j).val) ^^^ 1)
  rc : ∀ j < c.K, RecOK m hp (c.pos j).val (PRFw + 52 * j) SB (610 * j)
  sm : SM SB Bw m
  bw1 : PRFw + 52 * c.K ≤ Bw
  bw2 : Bw + (610 * c.K) / 64 + 1 < 2 ^ 33
  fk : FrOK hp c SB (PRFw + 52 * c.K) (610 * c.K) m
  aw : PRFw + 52 * c.K + 3 * c.cnt ≤ Bw
  bw3 : Bw + (610 * c.K + frOff c c.cnt) / 64 + 1 < 2 ^ 33

/-- `HRec` depends only on memory at and above `PRFw`. -/
theorem HRec.frame {oracle : Oracle} {hp : Nat → Digest} {c : Ctx} {SB Bw : Nat} {m m' : Memory}
    (h : HRec oracle hp c SB Bw m) (f : ∀ X, PRFw ≤ X → m' X = m X) : HRec oracle hp c SB Bw m' := by
  have hbw := h.bw1
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun u hu => ?_, h.bw1, h.bw2,
    h.fk.frame fun X hX => f X (by omega), h.aw, h.bw3⟩
  · rw [← h.leaf j hj]
    congr 1
    funext i
    exact f _ (by omega)
  · rw [← h.l0 j hj]
    exact W4_congr fun i hi => f _ (by omega)
  · have r := h.rc j hj
    refine ⟨?_, fun l h1 h2 => ?_⟩
    · rw [← r.l1]
      exact W4_congr fun i hi => f _ (by omega)
    · rw [← r.lv l h1 h2]
      exact sib3_congr _ (fun i hi => f _ (by omega))
  · rw [f _ (by omega)]
    exact h.sm u hu

/-! ### Dispatch and leaf -/

set_option maxHeartbeats 1000000 in
/-- Words 4916–5076, forward: read the position, dispatch on its parity, run the leaf; the level
invariant `GPI` holds at height 0. -/
theorem gpos_entry (oracle : Oracle) (c : Ctx) {J : Nat} {st : MachineState} {a : AS} {rows : List PublicRow}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 4916) (lr : LR0 a) (mf : MF c a.m) (hJ : J < c.K)
    (pad : Pad a.m) (x14 : a.get .x14 = BitVec.ofNat 64 (8 * (IDXw + J)))
    (x21 : a.get .x21 = BitVec.ofNat 64 (8 * (PRFw + 52 * J)))
    (x25 : a.get .x25 = BitVec.ofNat 64 (8 * (VALw + 32 * J)))
    {hp : Nat → Digest} {SB Bw cb : Nat} (bb : BB SB Bw cb a)
    (hleaf : c3pLeafDigest oracle.compression oracle.permutation (c.pos J)
      (fun i => a.m (PRFw + 52 * J + i.val)) (c.vals J) = hp (LENGTH + (c.pos J).val))
    (hl0 : W4 a.m (PRFw + 52 * J + 2) = hp ((LENGTH + (c.pos J).val) ^^^ 1)) {R : Cfg → Prop}
    (hR : ∀ (st1 : MachineState) (a1 : AS) (rows1 : List PublicRow), Sim st1 a1 →
      st1.pc.toNat = 4096 + 4 * 5077 → GPI a hp (c.pos J).val SB Bw 0 cb a1 → Go oracle (st1, rows1) R) :
    Go oracle (st, rows) R := by
  have cD := code_disp
  have hI : 8 * (IDXw + J) < 18446744073709551616 := by unfold IDXw; have := mf.k2; omega
  have hK := mf.k2
  have hv : AValid a disp := by
    simp only [disp, AValid, avalid, ea, arun_cons, arun_nil]
    c7run [x14]
    all_goals unfold IDXw at *; omega
  refine go_arun oracle hs hpc rfl cD.left (by decide) hv ?_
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
  have post : ∀ k, GLeafPost oracle ad (c.pos J) (PRFw + 52 * J) (c.vals J) k
      (fun d => k = 5077 → Go oracle d R) := by
    intro k st2 a2 rows2 hs2 hpc2 hreg h11 h13 hmem kb
    refine Go.done fun hk => ?_
    subst hk
    refine hR st2 a2 rows2 hs2 hpc2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · refine BB.congr bb fun g hg => ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl | rfl <;>
        exact (hreg _ (by decide)).trans (frd _ (by decide) (by decide))
    · rw [pow_zero, Nat.div_one, Nat.div_one, ← hleaf, ← hl0]
      exact kb
  refine go_br oracle hd (fun hcnd => ?_) (fun hcnd => ?_)
  · -- odd
    have ho : (c.pos J).val % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (c.pos J).val with h | h
      · rw [e6, h, AS.get_x0] at hcnd
        simp at hcnd
      · exact h
    have hpc2 : (st1.setPC (st1.pc + signExtend13 324#13)).pc.toNat = 4096 + 4 * 4999 := by
      rw [pc_setPC]; exact (pc_fwd hpc1' (d := 81) (by decide) (by decide)).trans (by decide)
    exact Go.bind (gleaf_odd oracle code_leafO (by decide) (sim_setPC hs1 _) hpc2 x5 x20 x21' x25' (c.pos J) e27 ho
      hVw hVw' hXw hXw' hv (post _)) (fun _ h => h rfl)
  · -- even
    have he : (c.pos J).val % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (c.pos J).val with h | h
      · exact h
      · rw [e6, h, AS.get_x0] at hcnd
        simp at hcnd
    have hpc2 : (st1.setPC (st1.pc + 4)).pc.toNat = 4096 + 4 * 4919 := by
      rw [pc_setPC]; exact pc_next hpc1' (by decide)
    exact Go.bind (gleaf_even oracle code_leafE (by decide) (sim_setPC hs1 _) hpc2 x5 x20 x21' x25' (c.pos J) e27 he
      hVw hVw' hXw hXw' hv (post _)) (fun _ h => h rfl)

/-! ### Group-root comparison, forward -/

set_option maxHeartbeats 1000000 in
/-- One word of the group-root comparison with equal words: the branch skips the reject jump. -/
theorem gcmp_unit (oracle : Oracle) {k i : Nat} {off : BitVec 21} (hi : i < 4)
    (hc : CodeAt k [.LD .x29 .x20 (BitVec.ofNat 12 (1104 + 8 * i)), .LD .x30 .x28 (BitVec.ofNat 12 (8 * i)),
      .BEQ .x29 .x30 8#13, .JAL .x0 off]) (hk : k + 4 < 5830)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k)
    (x20 : a.get .x20 = 2048#64) {D : Nat} (x28 : a.get .x28 = BitVec.ofNat 64 (8 * D)) (hD : D + 4 ≤ 2 ^ 33)
    (heq : a.m (394 + i) = a.m (D + i)) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * (k + 4) →
      (∀ g, g ≠ .x29 → g ≠ .x30 → a'.get g = a.get g) → a'.m = a.m → Go oracle (st', rows) R) :
    Go oracle (st, rows) R := by
  have cL : CodeAt k [.LD .x29 .x20 (BitVec.ofNat 12 (1104 + 8 * i)), .LD .x30 .x28 (BitVec.ofNat 12 (8 * i))] :=
    hc.left (ys := [_, _])
  have cB : C6.prog.getD (k + 2) .ECALL = .BEQ .x29 .x30 8#13 := (hc.right (xs := [_, _])).head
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
  have hv : AValid a [.LD .x29 .x20 (BitVec.ofNat 12 (1104 + 8 * i)), .LD .x30 .x28 (BitVec.ofNat 12 (8 * i))] := by
    interval_cases i <;>
    · simp only [AValid, avalid, ea, arun_cons, arun_nil]
      c7run [x20, x28]
      all_goals omega
  refine go_arun oracle hs hpc rfl cL (by simp; omega) hv ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * (k + 2) := hpc1
  have hd := dstep_beq oracle (rows := rows) hs1 hpc1' (by omega) cB
  refine go_br oracle hd (fun hcnd => ?_) (fun hcnd => ?_)
  · refine hR _ _ (sim_setPC hs1 _) ?_ (fun g h1 h2 => ?_) em
    · rw [pc_setPC]; exact (pc_fwd hpc1' (d := 2) (by decide) (by omega)).trans (by omega)
    · exact arun_get_of_not_mem _ _ _ (by
        simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
          not_or]
        exact ⟨h1, h2⟩)
  · rw [e29, e30, heq] at hcnd
    simp at hcnd

/-! ### The group block (words 5715–5744), forward -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **Group root, forward.** A new group copies `GR` into `CT(256 + g)`; a repeated group whose
`CT(256 + g)` equals `GR` passes the comparison. -/
theorem ggrp_blk (oracle : Oracle) {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a)
    (hpc : st.pc.toNat = 4096 + 4 * 5715) (x20 : a.get .x20 = 2048#64) {P : Nat} (hP : P < 2 ^ 24)
    (x27 : a.get .x27 = BitVec.ofNat 64 P) (x17 : a.get .x17 = BitVec.ofNat 64 (8 * CTw 256)) {G16 : Nat}
    (hG : G16 < 2 ^ 64) (x16 : a.get .x16 = BitVec.ofNat 64 G16)
    (hcmp : P / 2 ^ 16 = G16 → W4 a.m (CTw (256 + P / 2 ^ 16)) = W4 a.m 394) {R : Cfg → Prop}
    (hnew : P / 2 ^ 16 ≠ G16 → ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * 5745 →
      (∀ g, g ≠ .x6 → g ≠ .x16 → g ≠ .x28 → g ≠ .x29 → a'.get g = a.get g) →
      a'.get .x16 = BitVec.ofNat 64 (P / 2 ^ 16) →
      (∀ X, X < CTw (256 + P / 2 ^ 16) ∨ CTw (256 + P / 2 ^ 16) + 4 ≤ X → a'.m X = a.m X) →
      (∀ i, i < 4 → a'.m (CTw (256 + P / 2 ^ 16) + i) = a.m (394 + i)) → Go oracle (st', rows) R)
    (hsame : P / 2 ^ 16 = G16 → ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * 5745 →
      (∀ g, g ≠ .x6 → g ≠ .x28 → g ≠ .x29 → g ≠ .x30 → a'.get g = a.get g) → a'.m = a.m →
      Go oracle (st', rows) R) :
    Go oracle (st, rows) R := by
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
  refine go_arun oracle hs hpc rfl c0 (by decide) (by simp [AValid, avalid]) ?_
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
  refine go_br oracle hd (fun hcnd => ?_) (fun hcnd => ?_)
  · -- the same group as the previous position: compare
    rw [e6, e16, beq_iff_eq] at hcnd
    have hgG : P / 2 ^ 16 = G16 := by
      have := congrArg BitVec.toNat hcnd
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    have hw := hcmp hgG
    have q : ∀ i, i < 4 → a1.m (394 + i) = a1.m (CTw (256 + P / 2 ^ 16) + i) := by
      intro i hi
      have := congrArg (fun x : BitVec 256 => digestWords x ⟨i, hi⟩) hw
      simp only [W4, digest_words_pack] at this
      rw [em1]
      exact this.symm
    have hpc2 : (st1.setPC (st1.pc + signExtend13 44#13)).pc.toNat = 4096 + 4 * 5729 := by
      rw [pc_setPC]; exact (pc_fwd hpc1' (d := 11) (by decide) (by decide)).trans (by decide)
    refine gcmp_unit oracle (i := 0) (by decide) u0 (by decide) (sim_setPC hs1 _) hpc2 e20 e28 hC2 (q 0 (by decide)) ?_
    intro s2 b2 hs2 hpc2 fr2 em2
    have b2x20 : b2.get .x20 = 2048#64 := (fr2 _ (by decide) (by decide)).trans e20
    have b2x28 : b2.get .x28 = BitVec.ofNat 64 (8 * CTw (256 + P / 2 ^ 16)) := (fr2 _ (by decide) (by decide)).trans e28
    refine gcmp_unit oracle (i := 1) (by decide) u1 (by decide) hs2 hpc2 b2x20 b2x28 hC2
      (by rw [em2]; exact q 1 (by decide)) ?_
    intro s3 b3 hs3 hpc3 fr3 em3
    have b3x20 : b3.get .x20 = 2048#64 := (fr3 _ (by decide) (by decide)).trans b2x20
    have b3x28 : b3.get .x28 = BitVec.ofNat 64 (8 * CTw (256 + P / 2 ^ 16)) := (fr3 _ (by decide) (by decide)).trans b2x28
    refine gcmp_unit oracle (i := 2) (by decide) u2 (by decide) hs3 hpc3 b3x20 b3x28 hC2
      (by rw [em3, em2]; exact q 2 (by decide)) ?_
    intro s4 b4 hs4 hpc4 fr4 em4
    have b4x20 : b4.get .x20 = 2048#64 := (fr4 _ (by decide) (by decide)).trans b3x20
    have b4x28 : b4.get .x28 = BitVec.ofNat 64 (8 * CTw (256 + P / 2 ^ 16)) := (fr4 _ (by decide) (by decide)).trans b3x28
    refine gcmp_unit oracle (i := 3) (by decide) u3 (by decide) hs4 hpc4 b4x20 b4x28 hC2
      (by rw [em4, em3, em2]; exact q 3 (by decide)) ?_
    intro s5 b5 hs5 hpc5 fr5 em5
    refine hsame hgG s5 b5 hs5 hpc5 (fun g h1 h2 h3 h4 => ?_) (by rw [em5, em4, em3, em2, em1])
    rw [fr5 g h3 h4, fr4 g h3 h4, fr3 g h3 h4, fr2 g h3 h4, fr1 g h1 h2]
  · -- a new group: store the group root
    have hpc2 : (st1.setPC (st1.pc + 4)).pc.toNat = 4096 + 4 * 5719 := by
      rw [pc_setPC]; exact pc_next hpc1' (by decide)
    have hvN : AValid a1 [.ADDI .x16 .x6 0#12, .LD .x29 .x20 1104#12, .SD .x28 .x29 0#12, .LD .x29 .x20 1112#12,
        .SD .x28 .x29 8#12, .LD .x29 .x20 1120#12, .SD .x28 .x29 16#12, .LD .x29 .x20 1128#12,
        .SD .x28 .x29 24#12] := by
      generalize CTw (256 + P / 2 ^ 16) = C at e28 hC1 hC2 hC8 ⊢
      simp only [AValid, avalid, ea, arun_cons, arun_nil]
      c7run [e20, e28]
      all_goals omega
    refine go_arun oracle (sim_setPC hs1 _) hpc2 rfl cN (by decide) hvN ?_
    intro st2 hs2 hpc3
    have hpc3' : st2.pc.toNat = 4096 + 4 * 5728 := hpc3
    have hgG : P / 2 ^ 16 ≠ G16 := by
      intro e
      rw [e6, e16, e] at hcnd
      simp at hcnd
    refine Go.step (dstep_jal oracle (rows := rows) hpc3' (by decide) cJ) ?_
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

/-! ### The latch (words 5745–5749), forward -/

set_option maxRecDepth 20000 in
theorem glatch (oracle : Oracle) {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a)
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
      Go oracle (st', rows) R) :
    Go oracle (st, rows) R := by
  have c0 : CodeAt 5745 [.ADDI .x25 .x25 256#12, .ADDI .x21 .x21 416#12, .ADDI .x14 .x14 8#12] :=
    codeAt_A (m := 866) (by rfl) (by decide)
  have cB : C6.prog.getD 5748 .ECALL = .BEQ .x14 .x15 8#13 :=
    (codeAt_A (m := 869) (ops := [.BEQ .x14 .x15 8#13]) (by rfl) (by decide)).head
  have cJ : C6.prog.getD 5749 .ECALL = .JAL .x0 2093820#21 :=
    (codeAt_A (m := 870) (ops := [.JAL .x0 2093820#21]) (by rfl) (by decide)).head
  have b1 : 8 * (IDXw + K) < 18446744073709551616 := by unfold IDXw; omega
  have b2 : 8 * (PRFw + 52 * K) < 18446744073709551616 := by unfold PRFw; omega
  have b3 : 8 * (VALw + 32 * K) < 18446744073709551616 := by unfold VALw; omega
  refine go_arun oracle hs hpc rfl c0 (by decide) (by simp [AValid, avalid]) ?_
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
  refine go_br oracle hd (fun hcnd => ?_) (fun hcnd => ?_)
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
    refine Go.step (dstep_jal oracle (rows := rows) hpc2 (by decide) cJ) ?_
    refine hR _ a1 (sim_setPC (sim_setPC hs1 _) _) fr1 em1 e14 e21 e25 (Or.inl ⟨by omega, ?_⟩)
    rw [pc_setPC]
    exact (pc_back hpc2 (d := 833) (by decide) (by decide) (by decide)).trans (by decide)

/-! ### The loop invariant, exact -/

/-- **Record-loop invariant, exact**, at word 4916 before position `J`. -/
structure GRI (oracle : Oracle) (hp : Nat → Digest) (c : Ctx) (SB Bw J : Nat) (a : AS) : Prop where
  jk : J < c.K
  lr : LR0 a
  mf : MF c a.m
  pad : Pad a.m
  x3 : a.get .x3 = BitVec.ofNat 64 (512 + 8 * c.cnt)
  x8 : a.get .x8 = BitVec.ofNat 64 (8 * CMw)
  x14 : a.get .x14 = BitVec.ofNat 64 (8 * (IDXw + J))
  x15 : a.get .x15 = BitVec.ofNat 64 (8 * (IDXw + c.K))
  x16 : a.get .x16 = BitVec.ofNat 64 (if J = 0 then 18446744073709551615 else c.grp (J - 1))
  x17 : a.get .x17 = BitVec.ofNat 64 (8 * CTw 256)
  x21 : a.get .x21 = BitVec.ofNat 64 (8 * (PRFw + 52 * J))
  x25 : a.get .x25 = BitVec.ofNat 64 (8 * (VALw + 32 * J))
  hr : HRec oracle hp c SB Bw a.m
  bb : BB SB Bw (610 * J) a
  ct : ∀ j < J, W4 a.m (CTw (256 + c.grp j)) = hp (256 + c.grp j)

/-- After the record loop (word 5750), exact. -/
structure GRX (oracle : Oracle) (hp : Nat → Digest) (c : Ctx) (SB Bw : Nat) (a : AS) : Prop where
  lr : LR a
  mf : MF c a.m
  x3 : a.get .x3 = BitVec.ofNat 64 (512 + 8 * c.cnt)
  x8 : a.get .x8 = BitVec.ofNat 64 (8 * CMw)
  x17 : a.get .x17 = BitVec.ofNat 64 (8 * CTw 256)
  x21 : a.get .x21 = BitVec.ofNat 64 (8 * (PRFw + 52 * c.K))
  hr : HRec oracle hp c SB Bw a.m
  bb : BB SB Bw (610 * c.K) a
  ct : ∀ j < c.K, W4 a.m (CTw (256 + c.grp j)) = hp (256 + c.grp j)

def GRNext (oracle : Oracle) (hp : Nat → Digest) (c : Ctx) (SB Bw J : Nat) (d : Cfg) : Prop :=
  ∃ a', Sim d.1 a' ∧ ((d.1.pc.toNat = 4096 + 4 * 4916 ∧ GRI oracle hp c SB Bw (J + 1) a') ∨
    (d.1.pc.toNat = 4096 + 4 * 5750 ∧ GRX oracle hp c SB Bw a'))

theorem grp_node (P : Nat) : (LENGTH + P) / 2 ^ 16 = 256 + P / 2 ^ 16 := by
  have : LENGTH = 16777216 := rfl
  rw [this]
  omega

/-- The latch and the invariant for the next position. -/
theorem grec_finish (oracle : Oracle) (L : DigestTape) (c : Ctx) {SB Bw J : Nat} {a : AS}
    (ri : GRI oracle (C8.gradedHeap oracle.compression L) c SB Bw J a) {st3 : MachineState} {a3 : AS}
    {rows3 : List PublicRow} (hs3 : Sim st3 a3)
    (hpc3 : st3.pc.toNat = 4096 + 4 * 5745) (hreg : ∀ g, g ∉ posRegs → g ≠ .x16 → a3.get g = a.get g)
    (lr3 : LR a3) (x16 : a3.get .x16 = BitVec.ofNat 64 (c.grp J)) (fr : Frame a.m a3.m)
    (pad : Pad a3.m) (bb : BB SB Bw (610 * (J + 1)) a3)
    (ct : ∀ j < J + 1, W4 a3.m (CTw (256 + c.grp j)) = C8.gradedHeap oracle.compression L (256 + c.grp j)) :
    Go oracle (st3, rows3) (GRNext oracle (C8.gradedHeap oracle.compression L) c SB Bw J) := by
  have g3 : a3.get .x3 = a.get .x3 := hreg _ (by decide) (by decide)
  have g8 : a3.get .x8 = a.get .x8 := hreg _ (by decide) (by decide)
  have g14 : a3.get .x14 = a.get .x14 := hreg _ (by decide) (by decide)
  have g15 : a3.get .x15 = a.get .x15 := hreg _ (by decide) (by decide)
  have g17 : a3.get .x17 = a.get .x17 := hreg _ (by decide) (by decide)
  have g21 : a3.get .x21 = a.get .x21 := hreg _ (by decide) (by decide)
  have g25 : a3.get .x25 = a.get .x25 := hreg _ (by decide) (by decide)
  refine glatch oracle hs3 hpc3 ri.jk ri.mf.k2 (g14.trans ri.x14) (g15.trans ri.x15) (g21.trans ri.x21)
    (g25.trans ri.x25) ?_
  intro st4 a4 hs4 fr4 em4 e14 e21 e25 hcase
  refine Go.done ?_
  have lr4 : LR a4 := LR.of_regs lr3 fun g hg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact fr4 _ (by decide) (by decide) (by decide)
  have mf4 : MF c a4.m := ri.mf.frame (by rw [em4]; exact fr)
  have hr4 : HRec oracle _ c SB Bw a4.m := ri.hr.frame fun X hX => by
    rw [em4]; exact fr X (Or.inr (Or.inr (by unfold CTw PRFw at *; omega)))
  have bb4 : BB SB Bw (610 * (J + 1)) a4 := BB.congr bb fun g hg => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact fr4 _ (by decide) (by decide) (by decide)
  have ct4 : ∀ j < J + 1, W4 a4.m (CTw (256 + c.grp j)) = C8.gradedHeap oracle.compression L (256 + c.grp j) := by
    rw [em4]; exact ct
  rcases hcase with ⟨hlt, hpc4⟩ | ⟨heq, hpc4⟩
  · refine ⟨a4, hs4, Or.inl ⟨hpc4, ⟨hlt, lr4.lr0, mf4, by rw [em4]; exact pad, ?_, ?_, e14, ?_,
      ?_, ?_, e21, e25, hr4, bb4, ct4⟩⟩⟩
    · exact (fr4 _ (by decide) (by decide) (by decide)).trans (g3.trans ri.x3)
    · exact (fr4 _ (by decide) (by decide) (by decide)).trans (g8.trans ri.x8)
    · exact (fr4 _ (by decide) (by decide) (by decide)).trans (g15.trans ri.x15)
    · rw [fr4 _ (by decide) (by decide) (by decide), x16]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    · exact (fr4 _ (by decide) (by decide) (by decide)).trans (g17.trans ri.x17)
  · refine ⟨a4, hs4, Or.inr ⟨hpc4, ⟨lr4, mf4, ?_, ?_, ?_, by rw [e21, heq], hr4, by rw [← heq]; exact bb4,
      by rw [← heq]; exact ct4⟩⟩⟩
    · exact (fr4 _ (by decide) (by decide) (by decide)).trans (g3.trans ri.x3)
    · exact (fr4 _ (by decide) (by decide) (by decide)).trans (g8.trans ri.x8)
    · exact (fr4 _ (by decide) (by decide) (by decide)).trans (g17.trans ri.x17)

set_option maxHeartbeats 4000000 in
/-- **One record-loop iteration, forward and exact.** -/
theorem grec_step (oracle : Oracle) (L : DigestTape) (c : Ctx) {SB Bw J : Nat} {st : MachineState} {a : AS}
    {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 4916)
    (ri : GRI oracle (C8.gradedHeap oracle.compression L) c SB Bw J a) :
    Go oracle (st, rows) (GRNext oracle (C8.gradedHeap oracle.compression L) c SB Bw J) := by
  have hJK := ri.jk
  have hbw1 := ri.hr.bw1
  have hbw2 := ri.hr.bw2
  have hK := ri.mf.k2
  have hP : (c.pos J).val < 2 ^ 24 := (c.pos J).isLt
  have hsk : 610 * J + 610 ≤ 610 * c.K := by omega
  have hdiv : (610 * J + 610) / 64 ≤ 610 * c.K / 64 := Nat.div_le_div_right hsk
  refine gpos_entry oracle c hs hpc ri.lr ri.mf ri.jk ri.pad ri.x14 ri.x21 ri.x25 ri.bb
    (ri.hr.leaf J ri.jk) (ri.hr.l0 J ri.jk) ?_
  intro st1 a1 rows1 hs1 hpc1 gi
  refine gpos_levels oracle L hP ri.x21 (by unfold PRFw; omega) (by unfold PRFw; omega) ri.hr.sm (by unfold PRFw at hbw1; omega)
    (by omega) (ri.hr.rc J ri.jk) hs1 hpc1 gi ?_
  intro st2 a2 rows2 hs2 hpc2 pg
  have hgJ : c.grp J = (c.pos J).val / 2 ^ 16 := rfl
  have e16 : a2.get .x16 = BitVec.ofNat 64 (if J = 0 then 18446744073709551615 else c.grp (J - 1)) :=
    (pg.regs _ (by decide)).trans ri.x16
  have e17 : a2.get .x17 = BitVec.ofNat 64 (8 * CTw 256) := (pg.regs _ (by decide)).trans ri.x17
  have hG : (if J = 0 then 18446744073709551615 else c.grp (J - 1)) < 2 ^ 64 := by
    split
    · norm_num
    · have := grp_lt c (J - 1); omega
  have hg256 : (c.pos J).val / 2 ^ 16 < 256 := by omega
  have root : W4 a2.m 394 = C8.gradedHeap oracle.compression L (256 + c.grp J) := by
    rw [pg.root, grp_node]; rfl
  have hC : CTw (256 + (c.pos J).val / 2 ^ 16) = 4193536 + 4 * (256 + (c.pos J).val / 2 ^ 16) := rfl
  refine ggrp_blk oracle hs2 hpc2 pg.lr.x20 hP pg.x27 e17 hG e16 ?_ ?_ ?_
  · -- a repeated group finds the honest group root
    intro heq
    have hJ0 : J ≠ 0 := by
      intro h0
      rw [ite_eq_left h0] at heq
      omega
    rw [ite_eq_right hJ0] at heq
    rw [root, hgJ]
    have e : W4 a2.m (CTw (256 + (c.pos J).val / 2 ^ 16)) = W4 a.m (CTw (256 + (c.pos J).val / 2 ^ 16)) :=
      W4_congr fun i hi => pg.mem _ (Or.inr (by unfold CTw; omega))
    rw [e, heq]
    exact ri.ct (J - 1) (by omega)
  · -- new group
    intro hne st3 a3 hs3 hpc3 fr3 x16' mo3 mi3
    have mo : ∀ X, X < 320 ∨ (398 ≤ X ∧ X < CTw (256 + (c.pos J).val / 2 ^ 16)) ∨
        CTw (256 + (c.pos J).val / 2 ^ 16) + 4 ≤ X → a3.m X = a.m X := fun X hX =>
      (mo3 X (by omega)).trans (pg.mem X (by omega))
    refine grec_finish oracle L c ri hs3 hpc3 (fun g hg h16 => ?_) ?_ x16' ?_ ?_ ?_ ?_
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
    · refine pad_congr pg.pad (fun X h1 h2 => mo3 X (by unfold CTw; omega)) ?_
      rw [mo3 335 (by unfold CTw; omega)]
      exact pg.pad.2.2.2
    · refine BB.congr pg.bb fun g hg => ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> exact fr3 _ (by decide) (by decide) (by decide) (by decide)
      all_goals rw [show 610 * (J + 1) = 610 * J + 610 by ring]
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
        exact ri.ct j hj
      · rw [show W4 a3.m (CTw (256 + c.grp j)) = W4 a2.m 394 from W4_shift mi3]
        exact root
  · -- the group of the previous position
    intro heq st3 a3 hs3 hpc3 fr3 em3
    have mo : ∀ X, X < 320 ∨ 398 ≤ X → a3.m X = a.m X := fun X hX => by rw [em3]; exact pg.mem X hX
    refine grec_finish oracle L c ri hs3 hpc3 (fun g hg h16 => ?_) ?_ ?_ ?_ ?_ ?_ ?_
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
    · rw [em3]; exact pg.pad
    · refine BB.congr pg.bb fun g hg => ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> exact fr3 _ (by decide) (by decide) (by decide) (by decide)
      all_goals rw [show 610 * (J + 1) = 610 * J + 610 by ring]
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · have e : W4 a3.m (CTw (256 + c.grp j)) = W4 a.m (CTw (256 + c.grp j)) :=
          W4_congr fun i hi => mo _ (by unfold CTw; omega)
        rw [e]
        exact ri.ct j hj
      · rw [em3, ← root]
        have hJ0 : j ≠ 0 := by
          intro h0
          rw [ite_eq_left h0] at heq
          omega
        rw [ite_eq_right hJ0] at heq
        have e : W4 a2.m (CTw (256 + c.grp j)) = W4 a.m (CTw (256 + c.grp j)) :=
          W4_congr fun i hi => pg.mem _ (Or.inr (by unfold CTw; omega))
        rw [e, show c.grp j = c.grp (j - 1) from heq, ri.ct (j - 1) (by omega), root, hgJ, heq]

/-- **The whole record loop, forward and exact.** -/
theorem grec_loop (oracle : Oracle) (L : DigestTape) (c : Ctx) {SB Bw : Nat} :
    ∀ (n J : Nat) (st : MachineState) (a : AS) (rows : List PublicRow), c.K = J + n + 1 →
      Sim st a → st.pc.toNat = 4096 + 4 * 4916 → GRI oracle (C8.gradedHeap oracle.compression L) c SB Bw J a →
      Go oracle (st, rows) (fun d => ∃ a', Sim d.1 a' ∧ d.1.pc.toNat = 4096 + 4 * 5750 ∧
        GRX oracle (C8.gradedHeap oracle.compression L) c SB Bw a')
  | n, J, st, a, rows, hn, hs, hpc, ri => by
    refine Go.bind (grec_step oracle L c hs hpc ri) ?_
    rintro ⟨st', rows'⟩ ⟨a', hs', (⟨hpc', ri'⟩ | ⟨hpc', rx⟩)⟩
    · cases n with
      | zero => exact absurd ri'.jk (by omega)
      | succ n => exact grec_loop oracle L c n (J + 1) st' a' rows' (by omega) hs' hpc' ri'
    · exact Go.done ⟨a', hs', hpc', rx⟩

end CommitGolfCandidate.C9
