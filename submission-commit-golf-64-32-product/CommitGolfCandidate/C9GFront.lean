import CommitGolfCandidate.C9GRec

/-! # C9 Phase C: the checker front, forward

Forward versions of C7's front (words 0–4915): the register copies, the position loop (honest
positions are strictly increasing and below `2^24`, so both checks pass), mark propagation, the
frontier scan (now also counting the height-16 frontier nodes in `t2`) and the setup, whose
proof-length check passes when the proof has the split-codec length. The record-loop invariant
`GRI 0` then holds, given record contents that encode the honest values. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7 CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ### Helpers -/

theorem mul_ofNat (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

theorem av_lbu20 {a : AS} (h20 : a.get .x20 = 2048#64) {x : Nat} (hx : x < 512) (rd : Reg) :
    avalid a (.LBU rd .x20 (BitVec.ofNat 12 (2048 + x))) := by
  show (ea a .x20 (BitVec.ofNat 12 (2048 + x))).toNat + 1 ≤ 2 ^ 36
  unfold ea
  rw [h20, mark_addr x hx, BitVec.toNat_ofNat]
  omega

theorem av_sb20 {a : AS} (h20 : a.get .x20 = 2048#64) {x : Nat} (hx : x < 512) (rv : Reg) :
    avalid a (.SB .x20 rv (BitVec.ofNat 12 (2048 + x))) := by
  show (ea a .x20 (BitVec.ofNat 12 (2048 + x))).toNat + 1 ≤ 2 ^ 36
  unfold ea
  rw [h20, mark_addr x hx, BitVec.toNat_ofNat]
  omega

theorem keep20 {b : AS} (i : Instr) (h : dst i ≠ some .x20) (hb : b.get .x20 = 2048#64) :
    (astep b i).get .x20 = 2048#64 :=
  (astep_get_other b i _ h).trans hb

/-! ### Words 0–19 -/

set_option maxRecDepth 20000 in
/-- **Words 0–19, forward**: copy the inputs, `K ≠ 0`, start the position loop. -/
theorem gfront_start (oracle : Oracle) (input : CheckInput) (hK : 1 ≤ input.positions.card) :
    Go oracle (st0 input, []) (PLAt input 0) := by
  have cA : CodeAt 0 sA := codeAt_F (by decide) (by decide)
  have cB : C6.prog.getD 7 .ECALL = .BNE .x18 .x0 24#13 := C6.front_at (by decide) rfl
  have cC : CodeAt 13 sB := codeAt_F (by decide) (by decide)
  have cJ : C6.prog.getD 19 .ECALL = .JAL .x0 20#21 := C6.front_at (by decide) rfl
  have hK2 := card_le input
  have hpc : (st0 input).pc.toNat = 4096 + 4 * 0 := by rw [C6.init_pc]; rfl
  have x11 : (a0 input).get .x11 = BitVec.ofNat 64 4294971392 := a0_get _ _
  have x13 : (a0 input).get .x13 = BitVec.ofNat 64 8187289632 := a0_get _ _
  have x14 : (a0 input).get .x14 = BitVec.ofNat 64 8321507424 := a0_get _ _
  have x15 : (a0 input).get .x15 = BitVec.ofNat 64 12616474720 := a0_get _ _
  have x16 : (a0 input).get .x16 = BitVec.ofNat 64 input.positions.card := a0_get _ _
  have x17 : (a0 input).get .x17 = BitVec.ofNat 64 input.proof.length := a0_get _ _
  refine go_arun oracle (sim0 input) hpc rfl cA (by decide) (by simp [sA, AValid, avalid]) ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 7 := hpc1
  set a1 := arun (a0 input) sA with ha1
  have fr1 : FRg input a1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ha1] <;>
      c7run [sA, arun_cons, arun_nil, x11, x13, x14, x15, x16, x17, CMw, IDXw, PRFw, VALw]
  have em1 : a1.m = memoryView (st0 input) := by
    simp only [ha1, sA, arun_cons, arun_nil, astep, AS.m_set]; rfl
  have hd := dstep_bne oracle (rows := []) hs1 hpc1' (by decide) cB
  refine go_br oracle hd (fun _ => ?_) (fun hcnd => ?_)
  · have hpc2 : (st1.setPC (st1.pc + signExtend13 24#13)).pc.toNat = 4096 + 4 * 13 := by
      rw [pc_setPC]; exact (pc_fwd hpc1' (d := 6) (by decide) (by decide)).trans (by decide)
    have x9 : a1.get .x9 = BitVec.ofNat 64 8187289632 := fr1.x9
    have hvB : AValid a1 sB := by
      simp only [sB, AValid, avalid, ea, arun_cons, arun_nil]
      c7run [x9]
    refine go_arun oracle (sim_setPC hs1 _) hpc2 rfl cC (by decide) hvB ?_
    intro st2 hs2 hpc3
    have hpc3' : st2.pc.toNat = 4096 + 4 * 19 := hpc3
    refine Go.step (dstep_jal oracle (rows := []) hpc3' (by decide) cJ) (Go.done ?_)
    have x18 := fr1.x18
    have v0 := view_pos input (j := 0) hK
    rw [show IDXw + 0 = 1023411204 from rfl] at v0
    refine ⟨arun a1 sB, sim_setPC hs2 _, ?_, ⟨fr1.arun sB (by decide), hK, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [pc_setPC]; exact (pc_fwd hpc3' (d := 5) (by decide) (by decide)).trans (by decide)
    · c7run [sB, arun_cons, arun_nil, x9]
    · rw [show 8 * (IDXw + input.positions.card) = input.positions.card * 2 ^ 3 + 8187289632 by unfold IDXw; omega]
      c7run [sB, arun_cons, arun_nil, x9, x18]
    · c7run [sB, arun_cons, arun_nil, x9, em1, v0]
    · c7run [sB, arun_cons, arun_nil]
    · c7run [sB, arun_cons, arun_nil]
    · intro X _
      simp only [sB, arun_cons, arun_nil, astep, AS.m_set, em1]
    · intro n hn
      simp only [sB, arun_cons, arun_nil, astep, AS.m_set, em1]
      rw [view_mark0 input hn]
      simp [Gi, C6.b2]
  · exfalso
    rw [fr1.x18, AS.get_x0] at hcnd
    have hne : BitVec.ofNat 64 input.positions.card ≠ (0 : Word) := by
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show input.positions.card < 2 ^ 64 by omega)] at this
      change input.positions.card = 0 at this
      omega
    have h' : (BitVec.ofNat 64 input.positions.card != (0 : Word)) = true := bne_iff_ne.mpr hne
    rw [h'] at hcnd
    exact absurd hcnd (by decide)

/-! ### One position (words 20–30) -/

theorem ult_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **One position, forward**: the range check passes, the group is marked, and the next position is
strictly larger. -/
theorem gpl_step (oracle : Oracle) (input : CheckInput) {i : Nat} {st : MachineState} {a : AS}
    {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 24) (pl : PL input i a) :
    Go oracle (st, rows) (fun d => PLAt input (i + 1) d ∨ MPAt input 255 d) := by
  have c24 : C6.prog.getD 24 .ECALL = .BLTU .x28 .x31 8#13 := C6.front_at (by decide) rfl
  have cA : CodeAt 26 pA := codeAt_F (by decide) (by decide)
  have c30 : C6.prog.getD 30 .ECALL = .BNE .x6 .x7 8152#13 := C6.front_at (by decide) rfl
  have c20 : CodeAt 20 [.LD .x29 .x6 0#12] := codeAt_F (by decide) (by decide)
  have c21 : C6.prog.getD 21 .ECALL = .BLTU .x28 .x29 8#13 := C6.front_at (by decide) rfl
  have c23 : CodeAt 23 [.ADDI .x28 .x29 0#12] := codeAt_F (by decide) (by decide)
  have hK2 := card_le input
  have il := pl.il
  obtain ⟨fm, f6, fo⟩ := pA_facts input pl
  set a4 := arun a pA with ha4
  set A := 256 + (posOf input i).val / 65536 with hAdef
  have hp : (posOf input i).val < 16777216 := (posOf input i).isLt
  have hA : A < 512 := by omega
  have mem4 : ∀ X, 64 ≤ X → a4.m X = memoryView (st0 input) X := by
    intro X hX
    rw [fm, ww_ne _ _ (by omega)]; exact pl.mem X hX
  have marks4 : ∀ p, p < 512 → mbA a4.m p = C6.b2 (decide (p ∈ Gi input (i + 1))) := by
    intro p hp
    rw [fm, mbA_store, Gi_succ]
    by_cases h : p = A
    · rw [ite_eq_left h, h, hAdef]; simp [C6.b2]
    · rw [ite_eq_right h, pl.marks p hp, show (2 : ℕ) ^ 16 = 65536 from rfl, ← hAdef]
      simp [Finset.mem_insert, h]
  have fr4 : FRg input a4 := pl.fr.of fun g hg => fo g (nf hg (by decide)) (nf hg (by decide))
  have hd := dstep_bltu oracle (rows := rows) hs hpc (by decide) c24
  refine go_br oracle hd (fun _ => ?_) (fun hcnd => ?_)
  swap
  · exfalso
    rw [pl.x28, pl.x31, ult_ofNat (by omega) (by norm_num)] at hcnd
    simp only [decide_eq_false_iff_not] at hcnd
    omega
  have hpc26 : (st.setPC (st.pc + signExtend13 8#13)).pc.toNat = 4096 + 4 * 26 := by
    rw [pc_setPC]; exact (pc_fwd hpc (d := 2) (by decide) (by decide)).trans (by decide)
  have hvA : AValid a pA := by
    have x28 := pl.x28
    have x20 := pl.fr.x20
    simp only [pA, AValid, avalid, ea, arun_cons, arun_nil]
    c7run [x28, x20]
    all_goals omega
  refine go_arun oracle (sim_setPC hs _) hpc26 rfl cA (by decide) hvA ?_
  intro st4 hs4 hpc4
  have hpc4' : st4.pc.toNat = 4096 + 4 * 30 := hpc4
  have hd30 := dstep_bne oracle (rows := rows) hs4 hpc4' (by decide) c30
  have x7 : a4.get .x7 = BitVec.ofNat 64 (8 * (IDXw + input.positions.card)) := (fo .x7 (by decide) (by decide)).trans pl.x7
  rw [f6, x7] at hd30
  refine go_br oracle hd30 (fun hne => ?_) (fun heq => ?_)
  · -- next position
    have hi1 : i + 1 < input.positions.card := by
      rcases Nat.lt_or_ge (i + 1) input.positions.card with h | h
      · exact h
      · have : i + 1 = input.positions.card := by omega
        rw [this] at hne
        simp at hne
    have hpc20 : (st4.setPC (st4.pc + signExtend13 8152#13)).pc.toNat = 4096 + 4 * 20 := by
      rw [pc_setPC]; exact (pc_back hpc4' (d := 10) (by decide) (by decide) (by decide)).trans (by decide)
    have hX : IDXw + (i + 1) < 2 ^ 64 := by unfold IDXw; omega
    have hv20 : AValid a4 [.LD .x29 .x6 0#12] := by
      simp only [AValid, avalid, ea, f6]
      rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat]
      unfold IDXw at *
      refine ⟨⟨by omega, by omega⟩, trivial⟩
    refine go_arun oracle (sim_setPC hs4 _) hpc20 rfl c20 (by decide) hv20 ?_
    intro st5 hs5 hpc5
    have hpc5' : st5.pc.toNat = 4096 + 4 * 21 := hpc5
    have vq := view_pos input hi1
    have l29 : (arun a4 [.LD .x29 .x6 0#12]).get .x29 = BitVec.ofNat 64 (posOf input (i + 1)).val := by
      simp only [arun_cons, arun_nil, astep, ea, f6]
      rw [AS.get_set_self _ _ (by decide), show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold IDXw; omega),
        show 8 * (IDXw + (i + 1)) / 8 = IDXw + (i + 1) by omega, mem4 _ (by unfold IDXw; omega), vq]
    set a5 := arun a4 [.LD .x29 .x6 0#12]
    have e5 : ∀ r, r ≠ .x29 → a5.get r = a4.get r := fun r hr =>
      arun_get_of_not_mem _ _ _ (by simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons,
        List.not_mem_nil, or_false]; exact hr)
    have hd21 := dstep_bltu oracle (rows := rows) hs5 hpc5' (by decide) c21
    have hp1 : (posOf input (i + 1)).val < 16777216 := (posOf input (i + 1)).isLt
    have hlt := posOf_strict input hi1
    refine go_br oracle hd21 (fun _ => ?_) (fun hcnd => ?_)
    swap
    · exfalso
      rw [e5 _ (by decide), (fo .x28 (by decide) (by decide)), pl.x28, l29, ult_ofNat (by omega) (by omega)] at hcnd
      simp only [decide_eq_false_iff_not] at hcnd
      omega
    have hpc23 : (st5.setPC (st5.pc + signExtend13 8#13)).pc.toNat = 4096 + 4 * 23 := by
      rw [pc_setPC]; exact (pc_fwd hpc5' (d := 2) (by decide) (by decide)).trans (by decide)
    refine go_arun oracle (sim_setPC hs5 _) hpc23 rfl c23 (by decide) (by simp [AValid, avalid]) ?_
    intro st6 hs6 hpc6
    refine Go.done (Or.inl ⟨_, hs6, hpc6, ?_⟩)
    have e6 : ∀ r, r ≠ .x28 → (arun a5 [.ADDI .x28 .x29 0#12]).get r = a5.get r := fun r hr =>
      arun_get_of_not_mem _ _ _ (by simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons,
        List.not_mem_nil, or_false]; exact hr)
    have m6 : (arun a5 [.ADDI .x28 .x29 0#12]).m = a4.m := by
      simp only [a5, arun_cons, arun_nil, astep, AS.m_set]
    have g : ∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x6 →
        (arun a5 [.ADDI .x28 .x29 0#12]).get r = a.get r := fun r h28 h29 h6 =>
      ((e6 r h28).trans (e5 r h29)).trans (fo r h29 h6)
    refine ⟨pl.fr.of fun r hr => g r (nf hr (by decide)) (nf hr (by decide)) (nf hr (by decide)),
      hi1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e6 _ (by decide), e5 _ (by decide), f6]
    · rw [g _ (by decide) (by decide) (by decide)]; exact pl.x7
    · simp only [arun_cons, arun_nil, astep]
      rw [AS.get_set_self _ _ (by decide)]
      have : a5.get .x29 = _ := l29
      rw [this, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    · rw [g _ (by decide) (by decide) (by decide)]; exact pl.x30
    · rw [g _ (by decide) (by decide) (by decide)]; exact pl.x31
    · intro X hX; rw [m6]; exact mem4 X hX
    · intro p hp; rw [m6]; exact marks4 p hp
  · -- last position: mark propagation
    have hK : i + 1 = input.positions.card := by
      by_contra hne
      have h8 : BitVec.ofNat 64 (8 * (IDXw + (i + 1))) ≠ BitVec.ofNat 64 (8 * (IDXw + input.positions.card)) := by
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold IDXw; omega),
          Nat.mod_eq_of_lt (by unfold IDXw; omega)] at this
        omega
      rw [bne_iff_ne.mpr h8] at heq
      exact absurd heq (by decide)
    have hpc31 : (st4.setPC (st4.pc + 4)).pc.toNat = 4096 + 4 * (31 + 4 * (255 - 255)) := by
      rw [pc_setPC]; exact pc_next hpc4' (by decide)
    refine Go.done (Or.inr ⟨a4, sim_setPC hs4 _, hpc31, fr4, mem4, fun p hp => ?_⟩)
    rw [marks4 p hp, hK, Gi_card]
    exact marks_K input hp

/-! ### Mark propagation (words 31–1050), forward -/

theorem gmp_step (oracle : Oracle) (input : CheckInput) {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 255) {st : MachineState}
    {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * (31 + 4 * (255 - n)))
    (mp : MPI input n a) : Go oracle (st, rows) (MPAt input (n - 1)) := by
  obtain ⟨fm, fo⟩ := mp_facts input h1 h2 mp
  have hc : CodeAt (31 + 4 * (255 - n)) (C6.mpBlock n) := fun j hj =>
    C6.prog_mp h1 h2 (by rw [C6.mpBlock_length] at hj; exact hj)
  have x20 := mp.fr.x20
  have hv : AValid a (C6.mpBlock n) := by
    have e1 := keep20 (b := a) (.LBU .x28 .x20 (BitVec.ofNat 12 (2048 + 2 * n))) (by simp [dst]) x20
    have e2 := keep20 (.LBU .x29 .x20 (BitVec.ofNat 12 (2048 + 2 * n + 1))) (by simp [dst]) e1
    have e3 := keep20 (.OR .x28 .x28 .x29) (by simp [dst]) e2
    have v2 := av_lbu20 e1 (x := 2 * n + 1) (by omega) .x29
    rw [← Nat.add_assoc] at v2
    exact ⟨av_lbu20 x20 (by omega) _, v2, trivial, av_sb20 e3 (by omega) _, trivial⟩
  refine go_arun oracle hs hpc rfl hc (by rw [C6.mpBlock_length]; omega) hv ?_
  intro st' hs' hpc'
  refine Go.done ⟨_, hs', by rw [hpc', C6.mpBlock_length]; omega, ?_, ?_, ?_⟩
  · exact mp.fr.of fun g hg => fo g (nf hg (by decide)) (nf hg (by decide))
  · intro X hX
    rw [fm, ww_ne _ _ (by omega)]
    exact mp.mem X hX
  · intro p hp
    rw [fm, mbA_store]
    by_cases hpn : p = n
    · rw [ite_eq_left hpn, hpn, ite_eq_left (by omega)]
    · rw [ite_eq_right hpn, mp.marks p hp]
      by_cases h : n < p
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

/-! ### The frontier scan (words 1051–4878), forward, with the height-16 count -/

/-- The number of height-16 nodes (`≥ 256`) among the first frontier entries. -/
def cnt16 (G : Finset Nat) (b : Nat) : Nat := ((flPre G b).filter (fun n => decide (256 ≤ n))).length

theorem cnt16_le (G : Finset Nat) (b : Nat) : cnt16 G b ≤ C6.cntP G b := by
  unfold cnt16
  rw [← flPre_length]
  exact List.length_filter_le _ _

theorem cnt16_succ (G : Finset Nat) {b : Nat} (hb : b < 510) :
    cnt16 G (b + 1) = cnt16 G b + (if C6.fr G (C6.node b) && decide (256 ≤ C6.node b) then 1 else 0) := by
  unfold cnt16
  rw [flPre_succ _ hb, List.filter_append, List.length_append]
  cases h : C6.fr G (C6.node b) <;> by_cases h2 : 256 ≤ C6.node b <;> simp [List.filter, h, h2]

/-- Scan state with the height-16 count in `t2`. -/
structure GFS (input : CheckInput) (b : Nat) (a : AS) : Prop where
  fs : FSI input b a
  x7 : a.get .x7 = BitVec.ofNat 64 (cnt16 (grpSet input) b)

def GFSAt (input : CheckInput) (b : Nat) (d : Cfg) : Prop :=
  ∃ a, Sim d.1 a ∧ d.1.pc.toNat = 4096 + 4 * (1053 + C6.fsOff b) ∧ GFS input b a

theorem gfs_head (oracle : Oracle) (input : CheckInput) {st : MachineState} {a : AS} {rows : List PublicRow}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * (31 + 4 * (255 - 0))) (mp : MPI input 0 a) :
    Go oracle (st, rows) (GFSAt input 0) := by
  have hc : CodeAt 1051 C6.fsHead := fun j hj => C6.prog_head hj
  have x20 := mp.fr.x20
  refine go_arun oracle hs hpc rfl hc (by decide) (by simp [C6.fsHead, AValid, avalid]) ?_
  intro st' hs' hpc'
  have m : (arun a C6.fsHead).m = a.m := by simp only [C6.fsHead, arun_cons, arun_nil, astep, AS.m_set]
  refine Go.done ⟨_, hs', by rw [hpc']; rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact mp.fr.arun _ (by decide)
  · intro X hX; rw [m]; exact mp.mem X (by omega)
  · intro p hp; rw [m, mp.marks p hp]
  · rw [C6.cntP_zero]; c7run [C6.fsHead, arun_cons, arun_nil, x20]
  · intro i hi; rw [C6.cntP_zero] at hi; omega
  · show _ = BitVec.ofNat 64 0
    c7run [C6.fsHead, arun_cons, arun_nil]

theorem fs_pre_x30 (a : AS) {n W : Nat} {x y : Bool} (hn1 : 2 ≤ n) (hn2 : n < 512)
    (x20 : a.get .x20 = 2048#64) (m1 : mbA a.m n = C6.b2 x) (m2 : mbA a.m (n / 2) = C6.b2 y) :
    (arun a (fsPre n)).get .x30 = BitVec.ofNat 64 (if (!x && y) then 1 else 0) := by
  have e : arun a (fsPre n) = astep (astep (astep (astep (astep (astep (astep a
      (.LBU .x28 .x20 (BitVec.ofNat 12 (2048 + n)))) (.LBU .x29 .x20 (BitVec.ofNat 12 (2048 + n / 2))))
      (.SLTU .x30 .x28 .x29)) (.ADDI .x31 .x0 (BitVec.ofNat 12 n))) (.SD .x6 .x31 (BitVec.ofNat 12 0)))
      (.SLLI .x31 .x30 (BitVec.ofNat 6 3))) (.ADD .x6 .x6 .x31) := rfl
  rw [e, astep_lbu a _ _ _ (A := n) (by rw [x20]; exact mark_addr _ hn2) (by omega), m1,
    astep_lbu _ _ _ _ (A := n / 2) (by rw [AS.get_set_ne _ _ (by decide), x20]; exact mark_addr _ (by omega))
      (by omega), AS.m_set, m2]
  rw [astep_get_other _ _ _ (by simp [dst]), astep_get_other _ _ _ (by simp [dst]),
    astep_get_other _ _ _ (by simp [dst]), astep_get_other _ _ _ (by simp [dst])]
  cases x <;> cases y <;> c7run [C6.b2]

theorem fsTail_x7 (b : AS) (n : Nat) :
    (arun b (fsTail n)).get .x7 = if 256 ≤ n then b.get .x7 + b.get .x30 else b.get .x7 := by
  unfold fsTail
  split
  · simp only [arun_cons, arun_nil, astep, AS.get_set_self _ _ (show Reg.x7 ≠ .x0 by decide)]
  · rfl

/-- **One frontier-scan block, forward**, with the height-16 count. -/
theorem gfs_step (oracle : Oracle) (input : CheckInput) {b : Nat} (hb : b < 510) {st : MachineState} {a : AS}
    {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * (1053 + C6.fsOff b))
    (gs : GFS input b a) : Go oracle (st, rows) (GFSAt input (b + 1)) := by
  have fs := gs.fs
  obtain ⟨hn1, hn2⟩ := C6.node_range hb
  have hcnt := C6.cntP_le (grpSet input) b
  have hc : CodeAt (1053 + C6.fsOff b) (C6.fsBlock (C6.node b)) := fun j hj => C6.prog_fs hb hj
  have hoff := C6.fsOff_succ hb
  have hmono := C6.fsOff_mono (510 - (b + 1)) (b + 1) (by omega)
  rw [show b + 1 + (510 - (b + 1)) = 510 by omega, C6.fsOff_510] at hmono
  have hS : (C6.fsBlock (C6.node b)).all Straight = true := by unfold C6.fsBlock; split <;> rfl
  have m1 : mbA a.m (C6.node b) = C6.b2 (C5.capMarked (grpSet input) (C6.node b)) := by
    rw [fs.marks _ hn2, ite_eq_left (by omega)]
  have m2 : mbA a.m (C6.node b / 2) = C6.b2 (C5.capMarked (grpSet input) (C6.node b / 2)) := by
    rw [fs.marks _ (by omega), ite_eq_left (by omega)]
  have x20 := fs.fr.x20
  have x6 := fs.x6
  have hv : AValid a (C6.fsBlock (C6.node b)) := by
    rw [fsBlock_eq]
    have e1 := keep20 (b := a) (.LBU .x28 .x20 (BitVec.ofNat 12 (2048 + C6.node b))) (by simp [dst]) x20
    have g6 : ∀ (c : AS) (i : Instr), dst i ≠ some .x6 → c.get .x6 = a.get .x6 → (astep c i).get .x6 = a.get .x6 :=
      fun c i h hc => (astep_get_other c i _ h).trans hc
    have f1 := g6 a (.LBU .x28 .x20 (BitVec.ofNat 12 (2048 + C6.node b))) (by simp [dst]) rfl
    have f2 := g6 _ (.LBU .x29 .x20 (BitVec.ofNat 12 (2048 + C6.node b / 2))) (by simp [dst]) f1
    have f3 := g6 _ (.SLTU .x30 .x28 .x29) (by simp [dst]) f2
    have f4 := g6 _ (.ADDI .x31 .x0 (BitVec.ofNat 12 (C6.node b))) (by simp [dst]) f3
    have hW : 8 * (64 + C6.cntP (grpSet input) b) + 8 ≤ 2 ^ 36 := by omega
    refine ⟨av_lbu20 x20 hn2 _, av_lbu20 e1 (by omega) _, trivial, trivial, ?_, ?_⟩
    · show (ea _ .x6 (BitVec.ofNat 12 0)).toNat + 8 ≤ 2 ^ 36 ∧ (ea _ .x6 (BitVec.ofNat 12 0)).toNat % 8 = 0
      unfold ea
      rw [f4, x6, show signExtend12 (BitVec.ofNat 12 0) = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · unfold fsTail
      split <;> simp [AValid, avalid]
  refine go_arun oracle hs hpc hS hc (by omega) hv ?_
  intro st' hs' hpc'
  obtain ⟨pm, p6, po⟩ := fs_pre a (W := 64 + C6.cntP (grpSet input) b) hn1 hn2 (by omega) fs.fr.x20 fs.x6 m1 m2
  have p30 := fs_pre_x30 a (W := 64 + C6.cntP (grpSet input) b) hn1 hn2 fs.fr.x20 m1 m2
  obtain ⟨tm, tg⟩ := fsTail_facts (arun a (fsPre (C6.node b))) (C6.node b)
  have eA : arun a (C6.fsBlock (C6.node b)) = arun (arun a (fsPre (C6.node b))) (fsTail (C6.node b)) := by
    rw [fsBlock_eq, arun_append]
  have fm : (arun a (C6.fsBlock (C6.node b))).m =
      writeWord a.m (64 + C6.cntP (grpSet input) b) (BitVec.ofNat 64 (C6.node b)) := by
    rw [eA, tm, pm]
  have fo : ∀ r, r ∈ fRegs → (arun a (C6.fsBlock (C6.node b))).get r = a.get r := by
    intro r hr
    rw [eA, tg r (nf hr (by decide)), po r (nf hr (by decide)) (nf hr (by decide)) (nf hr (by decide))
      (nf hr (by decide)) (nf hr (by decide))]
  have h16 := cnt16_le (grpSet input) b
  refine Go.done ⟨_, hs', by rw [hpc', hoff]; omega, ⟨fs.fr.of fo, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro X hX
    rw [fm, ww_ne _ _ (by omega)]
    exact fs.mem X hX
  · intro p hp
    unfold mbA
    rw [fm, ww_ne _ _ (by omega)]
    exact fs.marks p hp
  · rw [eA, tg _ (by decide), p6, C6.cntP_succ _ hb, ← Nat.add_assoc]
    rfl
  · intro i hi
    rw [fm, flPre_succ _ hb]
    rw [C6.cntP_succ _ hb] at hi
    by_cases hlt : i < C6.cntP (grpSet input) b
    · rw [ww_ne _ _ (by omega), fs.fl i hlt, List.getD_append _ _ _ _ (by rw [flPre_length]; exact hlt)]
    · have hfr : C6.fr (grpSet input) (C6.node b) = true := by
        by_contra h
        rw [ite_eq_right h] at hi
        omega
      have hi' : i = C6.cntP (grpSet input) b := by rw [ite_eq_left hfr] at hi; omega
      rw [hi', ww_same, List.getD_append_right _ _ _ _ (by rw [flPre_length]), flPre_length, Nat.sub_self,
        ite_eq_left hfr]
      rfl
  · rw [eA, fsTail_x7, cnt16_succ _ hb]
    have x7' : (arun a (fsPre (C6.node b))).get .x7 = BitVec.ofNat 64 (cnt16 (grpSet input) b) :=
      (po _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans gs.x7
    have hfr : (!C5.capMarked (grpSet input) (C6.node b) && C5.capMarked (grpSet input) (C6.node b / 2)) =
        C6.fr (grpSet input) (C6.node b) := rfl
    rw [p30, hfr, x7']
    by_cases h2 : 256 ≤ C6.node b
    · rw [ite_eq_left h2]
      cases C6.fr (grpSet input) (C6.node b) <;> simp [h2] <;> c7run []
    · rw [ite_eq_right h2]
      simp [h2]

/-! ### Setup (words 4879–4915), forward: the length check passes -/

def sU1 : List Instr := [.ADDI .x3 .x6 0#12, .ADDI .x28 .x20 2560#12]

def sU2 : List Instr := [.SUB .x28 .x6 .x28, .SRLI .x28 .x28 3#6,
  .SLLI .x29 .x28 1#6, .ADD .x29 .x29 .x28, .SLLI .x29 .x29 3#6, .ADDI .x30 .x0 416#12, .MUL .x30 .x30 .x18,
  .ADD .x29 .x29 .x30, .ADDI .x30 .x0 610#12, .MUL .x30 .x30 .x18, .ADDI .x31 .x0 46#12, .MUL .x31 .x31 .x28,
  .ADD .x30 .x30 .x31, .SLLI .x31 .x7 3#6, .SUB .x31 .x31 .x7, .SUB .x30 .x30 .x31, .ADDI .x30 .x30 7#12,
  .SRLI .x30 .x30 3#6, .ADD .x30 .x30 .x29]

theorem sU_split : sU = sU1 ++ sU2 := rfl

/-- The split-codec proof length for `K` positions, `F` frontier nodes of which `F16` at height 16. -/
def splitLen (K F F16 : Nat) : Nat := 8 * (52 * K + 3 * F) + (610 * K + 46 * F - 7 * F16 + 7) / 8

/-- The section-B word address of the frozen layout. -/
def bwOf (K F : Nat) : Nat := PRFw + 52 * K + 3 * F

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **Setup, forward**: the proof-length check passes and `GRI 0` holds. -/
theorem gsetup (oracle : Oracle) (L : DigestTape) (input : CheckInput) (hK : 1 ≤ input.positions.card) {SB : Nat}
    (hr : HRec oracle (C8.gradedHeap oracle.compression L) (ctxOf input) SB
      (bwOf input.positions.card (C6.cntP (grpSet input) 510)) (memoryView (st0 input)))
    (hlen : input.proof.length =
      splitLen input.positions.card (C6.cntP (grpSet input) 510) (cnt16 (grpSet input) 510))
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a)
    (hpc : st.pc.toNat = 4096 + 4 * (1053 + C6.fsOff 510)) (gs : GFS input 510 a) :
    Go oracle (st, rows) (fun d => ∃ a', Sim d.1 a' ∧ d.1.pc.toNat = 4096 + 4 * 4916 ∧
      GRI oracle (C8.gradedHeap oracle.compression L) (ctxOf input) SB
        (bwOf input.positions.card (C6.cntP (grpSet input) 510)) 0 a') := by
  have fs := gs.fs
  have cU : CodeAt 4879 sU := codeAt_A (m := 0) (by rfl) (by decide)
  have cB : C6.prog.getD 4900 .ECALL = .BEQ .x30 .x17 8#13 :=
    (codeAt_A (m := 21) (ops := [.BEQ .x30 .x17 8#13]) (by rfl) (by decide)).head
  have cV : CodeAt 4902 sV := codeAt_A (m := 23) (by rfl) (by decide)
  have hK2 := card_le input
  have hF := C6.cntP_le (grpSet input) 510
  have hF16 := cnt16_le (grpSet input) 510
  set K := input.positions.card with hKdef
  set F := C6.cntP (grpSet input) 510 with hFdef
  set F16 := cnt16 (grpSet input) 510 with hF16def
  rw [C6.fsOff_510] at hpc
  refine go_arun oracle hs hpc rfl cU (by decide) (by simp [sU, AValid, avalid]) ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 4900 := hpc1
  have x6 := fs.x6
  have x7 := gs.x7
  have x20 := fs.fr.x20
  have x18 := fs.fr.x18
  have x17 := fs.fr.x17
  set b1 := arun a sU1 with hb1
  have e512 : (2048#64 : Word) + signExtend12 (2560#12) = 512#64 := by decide
  have b28 : b1.get .x28 = 512#64 := by
    simp only [hb1, sU1, arun_cons, arun_nil, astep, AS.get_set_self _ _ (show Reg.x28 ≠ .x0 by decide),
      AS.get_set_ne _ _ (show Reg.x20 ≠ .x3 by decide), x20]
    exact e512
  have bo : ∀ r, r ≠ .x3 → r ≠ .x28 → b1.get r = a.get r := fun r h1 h2 =>
    arun_get_of_not_mem _ _ _ (by
      simp only [sU1, Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or]
      exact ⟨h1, h2⟩)
  have b6 : b1.get .x6 = BitVec.ofNat 64 (8 * (64 + F)) := (bo _ (by decide) (by decide)).trans x6
  have b7 : b1.get .x7 = BitVec.ofNat 64 F16 := (bo _ (by decide) (by decide)).trans x7
  have b18 : b1.get .x18 = BitVec.ofNat 64 K := (bo _ (by decide) (by decide)).trans x18
  have v30 : (arun a sU).get .x30 =
      BitVec.ofNat 64 ((610 * K + 46 * F - 7 * F16 + 7) / 8 + 8 * (52 * K + 3 * F)) := by
    rw [sU_split, arun_append, ← hb1]
    have h512 : (512#64 : Word) = BitVec.ofNat 64 512 := rfl
    rw [h512] at b28
    simp only [sU2]
    c7run [arun_cons, arun_nil, b28, b6, b7, b18, mul_ofNat]
    congr 1
    omega
  have v29 : (arun a sU).get .x29 = BitVec.ofNat 64 (24 * F + 416 * K) := by
    rw [sU_split, arun_append, ← hb1]
    have h512 : (512#64 : Word) = BitVec.ofNat 64 512 := rfl
    rw [h512] at b28
    simp only [sU2]
    c7run [arun_cons, arun_nil, b28, b6, b7, b18, mul_ofNat]
    congr 1
    omega
  have v17 : (arun a sU).get .x17 = BitVec.ofNat 64 input.proof.length :=
    (arun_get_of_not_mem _ _ _ (by decide)).trans x17
  have hd := dstep_beq oracle (rows := rows) hs1 hpc1' (by decide) cB
  refine go_br oracle hd (fun _ => ?_) (fun hcnd => ?_)
  swap
  · exfalso
    rw [v30, v17, hlen] at hcnd
    unfold splitLen at hcnd
    rw [Nat.add_comm (8 * _)] at hcnd
    simp at hcnd
  have hpc2 : (st1.setPC (st1.pc + signExtend13 8#13)).pc.toNat = 4096 + 4 * 4902 := by
    rw [pc_setPC]; exact (pc_fwd hpc1' (d := 2) (by decide) (by decide)).trans (by decide)
  refine go_arun oracle (sim_setPC hs1 _) hpc2 rfl cV (by decide) (by simp [sV, AValid, avalid]) ?_
  intro st2 hs2 hpc3
  refine Go.done ⟨_, hs2, hpc3, ?_⟩
  have fr1 : FRg input (arun a sU) := fs.fr.arun sU (by decide)
  have x3 : (arun a sU).get .x3 = BitVec.ofNat 64 (512 + 8 * F) := by
    rw [show sU = [.ADDI .x3 .x6 0#12] ++ sU.tail from rfl, arun_append, arun_get_of_not_mem _ _ _ (by decide)]
    simp only [arun_cons, arun_nil, astep, AS.get_set_self _ _ (show Reg.x3 ≠ .x0 by decide)]
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, fs.x6, show 8 * (64 + F) = 512 + 8 * F by ring]
  have m1 : (arun (arun a sU) sV).m = a.m := by
    simp only [sU, sV, arun_cons, arun_nil, astep, AS.m_set]
  have x9 : (arun a sU).get .x9 = BitVec.ofNat 64 8187289632 := fr1.x9
  have x19 := fr1.x19
  have x20' := fr1.x20
  have x18' := fr1.x18
  have mf := mf_of input hK fs
  rw [← m1] at mf
  refine ⟨hK, ⟨?_, ?_, ?_, ?_⟩, mf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => absurd hj (by omega)⟩
  · c7run [sV, arun_cons, arun_nil]
  · c7run [sV, arun_cons, arun_nil]
  · c7run [sV, arun_cons, arun_nil, x20']
  · c7run [sV, arun_cons, arun_nil, x20']
  · rw [m1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [fs.mem _ (by omega), view_low input (by unfold CMw; omega)] <;> decide
  · rw [arun_get_of_not_mem _ _ _ (by decide)]; exact x3
  · rw [arun_get_of_not_mem _ _ _ (by decide)]; exact fr1.x8
  · rw [show 8 * (IDXw + 0) = 8187289632 from rfl]; c7run [sV, arun_cons, arun_nil, x9]
  · rw [show 8 * (IDXw + (ctxOf input).K) = input.positions.card * 2 ^ 3 + 8187289632 by
      show 8 * (IDXw + input.positions.card) = _; unfold IDXw; omega]
    c7run [sV, arun_cons, arun_nil, x9, x18']
  · c7run [sV, arun_cons, arun_nil]
  · c7run [sV, arun_cons, arun_nil, x20']
  · rw [show 8 * (PRFw + 52 * 0) = 8 * PRFw from rfl]; c7run [sV, arun_cons, arun_nil, x19]
  · rw [show 8 * (VALw + 32 * 0) = 8 * VALw from rfl, arun_get_of_not_mem _ _ _ (by decide)]; exact fr1.x25
  · rw [m1]
    exact hr.frame fun X hX => fs.mem X (by unfold PRFw at hX; omega)
  · refine bb_start _ _ _ ?_ ?_ ?_
    · have e : 8 * bwOf K F = 8 * PRFw + (24 * F + 416 * K) := by unfold bwOf; ring
      rw [e]
      c7run [sV, arun_cons, arun_nil, x19, v29]
    · c7run [sV, arun_cons, arun_nil]
    · c7run [sV, arun_cons, arun_nil]

/-! ### The whole front -/

theorem gpl_loop (oracle : Oracle) (input : CheckInput) :
    ∀ (n i : Nat) (d : Cfg), input.positions.card = i + n + 1 → PLAt input i d → Go oracle d (MPAt input 255)
  | n, i, ⟨st, rows⟩, hn, ⟨a, hs, hpc, pl⟩ => by
    refine Go.bind (gpl_step oracle input hs hpc pl) ?_
    rintro d (h | h)
    · cases n with
      | zero => obtain ⟨_, _, _, pl'⟩ := h; exact absurd pl'.il (by omega)
      | succ n => exact gpl_loop oracle input n (i + 1) d (by omega) h
    · exact Go.done h

theorem gmp_loop (oracle : Oracle) (input : CheckInput) :
    ∀ (n : Nat) (d : Cfg), n ≤ 255 → MPAt input n d → Go oracle d (MPAt input 0)
  | 0, d, _, h => Go.done h
  | n + 1, ⟨st, rows⟩, hn, ⟨a, hs, hpc, mp⟩ =>
    Go.bind (gmp_step oracle input (n := n + 1) (by omega) hn hs hpc mp) fun d h =>
      gmp_loop oracle input n d (by omega) h

theorem gfs_loop (oracle : Oracle) (input : CheckInput) :
    ∀ (n b : Nat) (d : Cfg), b + n = 510 → GFSAt input b d → Go oracle d (GFSAt input 510)
  | 0, b, d, hb, h => by rw [show b = 510 by omega] at h; exact Go.done h
  | n + 1, b, ⟨st, rows⟩, hb, ⟨a, hs, hpc, gs⟩ =>
    Go.bind (gfs_step oracle input (b := b) (by omega) hs hpc gs) fun d h =>
      gfs_loop oracle input n (b + 1) d (by omega) h

/-- **The front, forward**: from the official initial state to `GRI 0` at the record-loop head. -/
theorem gfront (oracle : Oracle) (L : DigestTape) (input : CheckInput) (hK : 1 ≤ input.positions.card) {SB : Nat}
    (hr : HRec oracle (C8.gradedHeap oracle.compression L) (ctxOf input) SB
      (bwOf input.positions.card (C6.cntP (grpSet input) 510)) (memoryView (st0 input)))
    (hlen : input.proof.length =
      splitLen input.positions.card (C6.cntP (grpSet input) 510) (cnt16 (grpSet input) 510)) :
    Go oracle (st0 input, []) (fun d => ∃ a', Sim d.1 a' ∧ d.1.pc.toNat = 4096 + 4 * 4916 ∧
      GRI oracle (C8.gradedHeap oracle.compression L) (ctxOf input) SB
        (bwOf input.positions.card (C6.cntP (grpSet input) 510)) 0 a') := by
  refine Go.bind (gfront_start oracle input hK) fun d h => ?_
  refine Go.bind (gpl_loop oracle input (input.positions.card - 1) 0 d (by omega) h) fun d h => ?_
  refine Go.bind (gmp_loop oracle input 255 d le_rfl h) fun d h => ?_
  obtain ⟨st, rows⟩ := d
  obtain ⟨a, hs, hpc, mp⟩ := h
  refine Go.bind (gfs_head oracle input hs hpc mp) fun d h => ?_
  refine Go.bind (gfs_loop oracle input 510 0 d (by omega) h) fun d h => ?_
  obtain ⟨st, rows⟩ := d
  obtain ⟨a, hs, hpc, gs⟩ := h
  exact gsetup oracle L input hK hr hlen hs hpc gs

end CommitGolfCandidate.C9
