import CommitGolfCandidate.C7Load

/-! # C7: the front of the checker (words 0–4915)

From the official initial state to the record-loop head with `RI 0`: the register copies (words
0–12), the position loop (13–30: strictly increasing, below `2^24`, one mark per opened group),
mark propagation (31–1050: `mark[n] = mark[2n] | mark[2n+1]`), the frontier scan (1051–4878: the
frontier list in `fsOrder` order) and the setup (4879–4915, including the proof-length check).
Every rejecting branch is a `Reach` to the reject tail. -/

namespace CommitGolfCandidate.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false

/-! ### Helpers -/

theorem arun_append (a : AS) (l₁ l₂ : List Instr) : arun a (l₁ ++ l₂) = arun (arun a l₁) l₂ :=
  List.foldl_append ..

theorem mbA_store (m : Memory) (A : Nat) (b : BitVec 8) (n : Nat) :
    mbA (writeWord m (A / 8) (replaceByte (m (A / 8)) (A % 8) b)) n = if n = A then b else mbA m n := by
  unfold mbA
  by_cases hw : n / 8 = A / 8
  · rw [hw, ww_same]
    by_cases hk : n % 8 = A % 8
    · rw [hk, ite_eq_left (by omega)]
      exact extractByte_replaceByte_same _ ⟨A % 8, Nat.mod_lt _ (by norm_num)⟩ b
    · rw [ite_eq_right (by omega)]
      exact C6.extractByte_replaceByte_ne _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) hk
  · rw [ww_ne _ _ hw, ite_eq_right (by omega)]

theorem astep_lbu (a : AS) (rd rb : Reg) (off : BitVec 12) {A : Nat}
    (hA : a.get rb + signExtend12 off = BitVec.ofNat 64 A) (hA2 : A < 2 ^ 64) :
    astep a (.LBU rd rb off) = a.set rd ((mbA a.m A).zeroExtend 64) := by
  simp only [astep, ea, hA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA2]
  rfl

theorem astep_sb (a : AS) (rb rv : Reg) (off : BitVec 12) {A : Nat}
    (hA : a.get rb + signExtend12 off = BitVec.ofNat 64 A) (hA2 : A < 2 ^ 64) :
    astep a (.SB rb rv off) = a.st8 (A / 8) (replaceByte (a.m (A / 8)) (A % 8) ((a.get rv).truncate 8)) := by
  simp only [astep, ea, hA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA2]

theorem codeAt_F {k : Nat} {ops : List Instr} (hk : k + ops.length ≤ 31)
    (h : ∀ i < ops.length, C6.Data.progFront.getD (k + i) .ECALL = ops.getD i .ECALL) : CodeAt k ops :=
  fun i hi => C6.front_at (by omega) (h i hi)

theorem mark_addr (x : Nat) (hx : x < 512) :
    (2048#64 : Word) + signExtend12 (BitVec.ofNat 12 (2048 + x)) = BitVec.ofNat 64 x := C6.addr_lo_all x hx

theorem sb_addr (g : Nat) :
    BitVec.ofNat 64 (g + 2048) + signExtend12 2304#12 = BitVec.ofNat 64 (256 + g) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, C6.sx2304]
  omega

/-! ### The initial abstract state -/

def a0 (input : CheckInput) : AS := ⟨fun r => (st0 input).getReg r, memoryView (st0 input)⟩

theorem a0_get (input : CheckInput) (r : Reg) : (a0 input).get r = (st0 input).getReg r := by
  cases r <;> rfl

theorem sim0 (input : CheckInput) : Sim (st0 input) (a0 input) :=
  ⟨fun r => (a0_get input r).symm, fun _ _ => rfl⟩

/-- Registers fixed from word 7 to the record loop. -/
structure FRg (input : CheckInput) (a : AS) : Prop where
  x8 : a.get .x8 = BitVec.ofNat 64 (8 * CMw)
  x9 : a.get .x9 = BitVec.ofNat 64 (8 * IDXw)
  x17 : a.get .x17 = BitVec.ofNat 64 input.proof.length
  x18 : a.get .x18 = BitVec.ofNat 64 input.positions.card
  x19 : a.get .x19 = BitVec.ofNat 64 (8 * PRFw)
  x20 : a.get .x20 = 2048#64
  x25 : a.get .x25 = BitVec.ofNat 64 (8 * VALw)

def fRegs : List Reg := [.x8, .x9, .x17, .x18, .x19, .x20, .x25]

theorem FRg.of {input : CheckInput} {a b : AS} (f : FRg input a) (h : ∀ g, g ∈ fRegs → b.get g = a.get g) :
    FRg input b :=
  ⟨(h _ (by decide)).trans f.x8, (h _ (by decide)).trans f.x9, (h _ (by decide)).trans f.x17,
    (h _ (by decide)).trans f.x18, (h _ (by decide)).trans f.x19, (h _ (by decide)).trans f.x20,
    (h _ (by decide)).trans f.x25⟩

theorem FRg.arun {input : CheckInput} {a : AS} (f : FRg input a) (ops : List Instr)
    (h : ∀ g ∈ Dsts ops, g ∉ fRegs) : FRg input (arun a ops) :=
  f.of fun g hg => arun_get_of_not_mem _ _ _ (fun hm => h g hm hg)

/-! ### The position loop (words 13–30) -/

/-- The groups marked after `i` positions. -/
def Gi (input : CheckInput) (i : Nat) : Finset Nat :=
  (Finset.range i).image fun j => 256 + (posOf input j).val / 2 ^ 16

theorem Gi_succ (input : CheckInput) (i : Nat) :
    Gi input (i + 1) = insert (256 + (posOf input i).val / 2 ^ 16) (Gi input i) := by
  unfold Gi
  rw [Finset.range_add_one, Finset.image_insert]

theorem Gi_card (input : CheckInput) : Gi input input.positions.card = grpSet input := rfl

/-- **Position-loop invariant** at word 24, for position `i`. -/
structure PL (input : CheckInput) (i : Nat) (a : AS) : Prop where
  fr : FRg input a
  il : i < input.positions.card
  x6 : a.get .x6 = BitVec.ofNat 64 (8 * (IDXw + i))
  x7 : a.get .x7 = BitVec.ofNat 64 (8 * (IDXw + input.positions.card))
  x28 : a.get .x28 = BitVec.ofNat 64 (posOf input i).val
  x30 : a.get .x30 = 1#64
  x31 : a.get .x31 = BitVec.ofNat 64 16777216
  mem : ∀ X, 64 ≤ X → a.m X = memoryView (st0 input) X
  marks : ∀ n, n < 512 → mbA a.m n = C6.b2 (decide (n ∈ Gi input i))

def PLAt (input : CheckInput) (i : Nat) (d : Cfg) : Prop :=
  ∃ a, Sim d.1 a ∧ d.1.pc.toNat = 4096 + 4 * 24 ∧ PL input i a

def sA : List Instr := [.ADDI .x8 .x11 0#12, .ADDI .x9 .x13 0#12, .ADDI .x18 .x16 0#12, .ADDI .x19 .x15 0#12,
  .ADDI .x25 .x14 0#12, .LUI .x20 1#20, .ADDI .x20 .x20 2048#12]

def sB : List Instr := [.ADDI .x6 .x9 0#12, .SLLI .x7 .x18 3#6, .ADD .x7 .x7 .x9, .LUI .x31 4096#20,
  .ADDI .x30 .x0 1#12, .LD .x28 .x6 0#12]

theorem view_mark0 (input : CheckInput) {n : Nat} (hn : n < 512) : mbA (memoryView (st0 input)) n = 0 := by
  unfold mbA
  rw [view_low input (by unfold CMw; omega), C6.extractByte_zero]

set_option maxRecDepth 20000 in
/-- **Words 0–19**: copy the inputs, require `K ≠ 0`, start the position loop. -/
theorem front_start (oracle : Oracle) (input : CheckInput) (hK : 1 ≤ input.positions.card) :
    Reach oracle (st0 input, []) (PLAt input 0) := by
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
  refine reach_arun_then oracle (sim0 input) hpc rfl cA (by decide) ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 7 := hpc1
  set a1 := arun (a0 input) sA with ha1
  have fr1 : FRg input a1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ha1] <;>
      c7run [sA, arun_cons, arun_nil, x11, x13, x14, x15, x16, x17, CMw, IDXw, PRFw, VALw]
  have em1 : a1.m = memoryView (st0 input) := by
    simp only [ha1, sA, arun_cons, arun_nil, astep, AS.m_set]; rfl
  have hd := dstep_bne oracle (rows := []) hs1 hpc1' (by decide) cB
  refine reach_br oracle hd hs1 (fun _ => ?_) (fun hcnd => ?_)
  · have hpc2 : (st1.setPC (st1.pc + signExtend13 24#13)).pc.toNat = 4096 + 4 * 13 := by
      rw [pc_setPC]; exact (pc_fwd hpc1' (d := 6) (by decide) (by decide)).trans (by decide)
    refine reach_arun_then oracle (sim_setPC hs1 _) hpc2 rfl cC (by decide) ?_
    intro st2 hs2 hpc3
    have hpc3' : st2.pc.toNat = 4096 + 4 * 19 := hpc3
    refine Reach.of_steps1 (Steps1.of_step (dstep_jal oracle (rows := []) hpc3' (by decide) cJ)) ?_
    have x9 : a1.get .x9 = BitVec.ofNat 64 8187289632 := fr1.x9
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

theorem nf {g r : Reg} (hg : g ∈ fRegs) (hr : r ∉ fRegs) : g ≠ r := fun e => hr (e ▸ hg)

def pA : List Instr := [.SRLI .x29 .x28 16#6, .ADD .x29 .x29 .x20, .SB .x29 .x30 2304#12, .ADDI .x6 .x6 8#12]

/-- Mark propagation, block `n` next (`n = 255` at word 31; `n = 0` at the scan head, word 1051). -/
structure MPI (input : CheckInput) (n : Nat) (a : AS) : Prop where
  fr : FRg input a
  mem : ∀ X, 64 ≤ X → a.m X = memoryView (st0 input) X
  marks : ∀ p, p < 512 → mbA a.m p = if n < p then C6.b2 (C5.capMarked (grpSet input) p) else 0

def MPAt (input : CheckInput) (n : Nat) (d : Cfg) : Prop :=
  ∃ a, Sim d.1 a ∧ d.1.pc.toNat = 4096 + 4 * (31 + 4 * (255 - n)) ∧ MPI input n a

theorem pA_facts (input : CheckInput) {i : Nat} {a : AS} (pl : PL input i a) :
    (arun a pA).m = writeWord a.m ((256 + (posOf input i).val / 65536) / 8)
        (replaceByte (a.m ((256 + (posOf input i).val / 65536) / 8)) ((256 + (posOf input i).val / 65536) % 8) 1#8) ∧
      (arun a pA).get .x6 = BitVec.ofNat 64 (8 * (IDXw + (i + 1))) ∧
      ∀ r, r ≠ .x29 → r ≠ .x6 → (arun a pA).get r = a.get r := by
  have hp : (posOf input i).val < 16777216 := (posOf input i).isLt
  generalize hP : (posOf input i).val = P at hp ⊢
  have x28 : a.get .x28 = BitVec.ofNat 64 P := hP ▸ pl.x28
  set b := astep (astep a (.SRLI .x29 .x28 16#6)) (.ADD .x29 .x29 .x20) with hb
  have bm : b.m = a.m := by rw [hb]; simp only [astep, AS.m_set]
  have b29 : b.get .x29 = BitVec.ofNat 64 (P / 65536 + 2048) := by
    rw [hb]; c7run [x28, pl.fr.x20]
  have b30 : b.get .x30 = 1#64 := by rw [hb]; c7run [pl.x30]
  have b6 : b.get .x6 = a.get .x6 := by rw [hb]; c7run []
  have bo : ∀ r, r ≠ .x29 → b.get r = a.get r := by
    intro r hr
    rw [hb]
    simp only [astep]
    rw [AS.get_set_ne _ _ hr, AS.get_set_ne _ _ hr]
  have hA : b.get .x29 + signExtend12 2304#12 = BitVec.ofNat 64 (256 + P / 65536) := by
    rw [b29]; exact sb_addr (P / 65536)
  have e : arun a pA = astep (astep b (.SB .x29 .x30 2304#12)) (.ADDI .x6 .x6 8#12) := rfl
  rw [e, astep_sb b _ _ _ hA (by omega), b30]
  refine ⟨?_, ?_, ?_⟩
  · simp only [astep, AS.m_set, AS.st8, bm]; rfl
  · rw [show 8 * (IDXw + (i + 1)) = 8 * (IDXw + i) + 8 by ring]
    c7run [b6, pl.x6]
  · intro r h29 h6
    simp only [astep]
    rw [AS.get_set_ne _ _ h6, AS.get_st8, bo r h29]

theorem marks_K (input : CheckInput) {p : Nat} (hp : p < 512) :
    C6.b2 (decide (p ∈ grpSet input)) = if 255 < p then C6.b2 (C5.capMarked (grpSet input) p) else 0 := by
  by_cases h : 255 < p
  · rw [ite_eq_left h, C6.cm_leaf _ (by omega)]
  · rw [ite_eq_right h]
    have : p ∉ grpSet input := fun hm => by have := (grpSet_ok input p hm).1; omega
    simp [this, C6.b2]

set_option maxRecDepth 20000 in
/-- **One position of the loop**: range check, mark its group, then either the next position
(strictly increasing) or mark propagation. -/
theorem pl_step (oracle : Oracle) (input : CheckInput) {i : Nat} {st : MachineState} {a : AS}
    {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 24) (pl : PL input i a) :
    Reach oracle (st, rows) (fun d => PLAt input (i + 1) d ∨ MPAt input 255 d) := by
  have c24 : C6.prog.getD 24 .ECALL = .BLTU .x28 .x31 8#13 := C6.front_at (by decide) rfl
  have c25 : C6.prog.getD 25 .ECALL = .JAL .x0 23208#21 := C6.front_at (by decide) rfl
  have cA : CodeAt 26 pA := codeAt_F (by decide) (by decide)
  have c30 : C6.prog.getD 30 .ECALL = .BNE .x6 .x7 8152#13 := C6.front_at (by decide) rfl
  have c20 : CodeAt 20 [.LD .x29 .x6 0#12] := codeAt_F (by decide) (by decide)
  have c21 : C6.prog.getD 21 .ECALL = .BLTU .x28 .x29 8#13 := C6.front_at (by decide) rfl
  have c22 : C6.prog.getD 22 .ECALL = .JAL .x0 23220#21 := C6.front_at (by decide) rfl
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
  refine reach_br oracle hd hs (fun _ => ?_) (fun _ => ?_)
  swap
  · have hpc2 : (st.setPC (st.pc + 4)).pc.toNat = 4096 + 4 * 25 := by
      rw [pc_setPC]; exact pc_next hpc (by decide)
    refine Reach.step (dstep_jal oracle (rows := rows) hpc2 (by decide) c25) ?_
    refine reach_reject oracle (sim_setPC (sim_setPC hs _) _) ?_
    rw [pc_setPC]
    exact (pc_fwd hpc2 (d := 5802) (by decide) (by decide)).trans (by decide)
  have hpc26 : (st.setPC (st.pc + signExtend13 8#13)).pc.toNat = 4096 + 4 * 26 := by
    rw [pc_setPC]; exact (pc_fwd hpc (d := 2) (by decide) (by decide)).trans (by decide)
  refine reach_arun_then oracle (sim_setPC hs _) hpc26 rfl cA (by decide) ?_
  intro st4 hs4 hpc4
  have hpc4' : st4.pc.toNat = 4096 + 4 * 30 := hpc4
  have hd30 := dstep_bne oracle (rows := rows) hs4 hpc4' (by decide) c30
  have x7 : a4.get .x7 = BitVec.ofNat 64 (8 * (IDXw + input.positions.card)) := (fo .x7 (by decide) (by decide)).trans pl.x7
  rw [f6, x7] at hd30
  refine reach_br_ft oracle hd30 (fun hne => ?_) (fun heq => ?_)
  · -- next position
    have hi1 : i + 1 < input.positions.card := by
      rcases Nat.lt_or_ge (i + 1) input.positions.card with h | h
      · exact h
      · have : i + 1 = input.positions.card := by omega
        rw [this] at hne
        simp at hne
    have hpc20 : (st4.setPC (st4.pc + signExtend13 8152#13)).pc.toNat = 4096 + 4 * 20 := by
      rw [pc_setPC]; exact (pc_back hpc4' (d := 10) (by decide) (by decide) (by decide)).trans (by decide)
    refine reach_arun_then oracle (sim_setPC hs4 _) hpc20 rfl c20 (by decide) ?_
    intro st5 hs5 hpc5
    have hpc5' : st5.pc.toNat = 4096 + 4 * 21 := hpc5
    have vq := view_pos input hi1
    have l29 : (arun a4 [.LD .x29 .x6 0#12]).get .x29 = BitVec.ofNat 64 (posOf input (i + 1)).val := by
      have hX : IDXw + (i + 1) < 2 ^ 64 := by unfold IDXw; omega
      simp only [arun_cons, arun_nil, astep, ea, f6]
      rw [AS.get_set_self _ _ (by decide), show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold IDXw; omega),
        show 8 * (IDXw + (i + 1)) / 8 = IDXw + (i + 1) by omega, mem4 _ (by unfold IDXw; omega), vq]
    have hd21 := dstep_bltu oracle (rows := rows) hs5 hpc5' (by decide) c21
    refine reach_br oracle hd21 hs5 (fun _ => ?_) (fun _ => ?_)
    swap
    · have hpc2 : (st5.setPC (st5.pc + 4)).pc.toNat = 4096 + 4 * 22 := by
        rw [pc_setPC]; exact pc_next hpc5' (by decide)
      refine Reach.step (dstep_jal oracle (rows := rows) hpc2 (by decide) c22) ?_
      refine reach_reject oracle (sim_setPC (sim_setPC hs5 _) _) ?_
      rw [pc_setPC]
      exact (pc_fwd hpc2 (d := 5805) (by decide) (by decide)).trans (by decide)
    have hpc23 : (st5.setPC (st5.pc + signExtend13 8#13)).pc.toNat = 4096 + 4 * 23 := by
      rw [pc_setPC]; exact (pc_fwd hpc5' (d := 2) (by decide) (by decide)).trans (by decide)
    refine reach_arun oracle (sim_setPC hs5 _) hpc23 rfl c23 (by decide) (by decide) ?_
    intro st6 hs6 hpc6
    refine Or.inl ⟨_, hs6, hpc6, ?_⟩
    set a5 := arun a4 [.LD .x29 .x6 0#12]
    have e5 : ∀ r, r ≠ .x29 → a5.get r = a4.get r := fun r hr =>
      arun_get_of_not_mem _ _ _ (by simp only [Dsts, dst, List.filterMap_cons, List.filterMap_nil, List.mem_cons,
        List.not_mem_nil, or_false]; exact hr)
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
    refine Or.inr ⟨a4, sim_setPC hs4 _, hpc31, fr4, mem4, fun p hp => ?_⟩
    rw [marks4 p hp, hK, Gi_card]
    exact marks_K input hp

/-! ### Mark propagation (words 31–1050) -/

theorem mp_facts (input : CheckInput) {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 255) {a : AS} (mp : MPI input n a) :
    (arun a (C6.mpBlock n)).m =
      writeWord a.m (n / 8) (replaceByte (a.m (n / 8)) (n % 8) (C6.b2 (C5.capMarked (grpSet input) n))) ∧
    ∀ r, r ≠ .x28 → r ≠ .x29 → (arun a (C6.mpBlock n)).get r = a.get r := by
  have x20 := mp.fr.x20
  have m2 : mbA a.m (2 * n) = C6.b2 (C5.capMarked (grpSet input) (2 * n)) := by
    rw [mp.marks _ (by omega), ite_eq_left (by omega)]
  have m3 : mbA a.m (2 * n + 1) = C6.b2 (C5.capMarked (grpSet input) (2 * n + 1)) := by
    rw [mp.marks _ (by omega), ite_eq_left (by omega)]
  have e : arun a (C6.mpBlock n) = astep (astep (astep (astep a
      (.LBU .x28 .x20 (BitVec.ofNat 12 (2048 + 2 * n)))) (.LBU .x29 .x20 (BitVec.ofNat 12 (2048 + 2 * n + 1))))
      (.OR .x28 .x28 .x29)) (.SB .x20 .x28 (BitVec.ofNat 12 (2048 + n))) := rfl
  rw [e, astep_lbu a _ _ _ (A := 2 * n) (by rw [x20]; exact mark_addr _ (by omega)) (by omega), m2,
    astep_lbu _ _ _ _ (A := 2 * n + 1) (by
      rw [AS.get_set_ne _ _ (by decide), x20, show 2048 + 2 * n + 1 = 2048 + (2 * n + 1) by omega]
      exact mark_addr _ (by omega)) (by omega), AS.m_set, m3]
  simp only [astep, ea, AS.m_set, AS.get_set_self _ _ (show Reg.x28 ≠ .x0 by decide),
    AS.get_set_self _ _ (show Reg.x29 ≠ .x0 by decide), AS.get_set_ne _ _ (show Reg.x28 ≠ .x29 by decide),
    AS.get_set_ne _ _ (show Reg.x20 ≠ .x28 by decide), AS.get_set_ne _ _ (show Reg.x20 ≠ .x29 by decide), x20]
  rw [mark_addr n (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), C6.or_b2,
    ← C6.cm_int _ h1 (by omega)]
  refine ⟨by simp only [AS.st8, AS.m_set], fun r h28 h29 => ?_⟩
  rw [AS.get_st8, AS.get_set_ne _ _ h28, AS.get_set_ne _ _ h29, AS.get_set_ne _ _ h28]

/-- **One mark-propagation block**: `mark[n] := mark[2n] | mark[2n+1]`. -/
theorem mp_step (oracle : Oracle) (input : CheckInput) {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 255) {st : MachineState}
    {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * (31 + 4 * (255 - n)))
    (mp : MPI input n a) : Reach oracle (st, rows) (MPAt input (n - 1)) := by
  obtain ⟨fm, fo⟩ := mp_facts input h1 h2 mp
  have hc : CodeAt (31 + 4 * (255 - n)) (C6.mpBlock n) := fun j hj =>
    C6.prog_mp h1 h2 (by rw [C6.mpBlock_length] at hj; exact hj)
  refine reach_arun oracle hs hpc rfl hc (by rw [C6.mpBlock_length]; omega) (by rw [C6.mpBlock_length]; decide) ?_
  intro st' hs' hpc'
  refine ⟨_, hs', by rw [hpc', C6.mpBlock_length]; omega, ?_, ?_, ?_⟩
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

/-! ### The frontier scan (words 1051–4878) -/

def flPre (G : Finset Nat) (b : Nat) : List Nat := (C6.fsOrder.take b).filter (C6.fr G)

theorem flPre_length (G : Finset Nat) (b : Nat) : (flPre G b).length = C6.cntP G b := rfl

/-- Scan state before block `b`: marks final, the frontier list so far at words `64…`. -/
structure FSI (input : CheckInput) (b : Nat) (a : AS) : Prop where
  fr : FRg input a
  mem : ∀ X, 320 ≤ X → a.m X = memoryView (st0 input) X
  marks : ∀ p, p < 512 → mbA a.m p = if 0 < p then C6.b2 (C5.capMarked (grpSet input) p) else 0
  x6 : a.get .x6 = BitVec.ofNat 64 (8 * (64 + C6.cntP (grpSet input) b))
  fl : ∀ i < C6.cntP (grpSet input) b, a.m (64 + i) = BitVec.ofNat 64 ((flPre (grpSet input) b).getD i 0)

def FSAt (input : CheckInput) (b : Nat) (d : Cfg) : Prop :=
  ∃ a, Sim d.1 a ∧ d.1.pc.toNat = 4096 + 4 * (1053 + C6.fsOff b) ∧ FSI input b a

theorem fs_head (oracle : Oracle) (input : CheckInput) {st : MachineState} {a : AS} {rows : List PublicRow}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * (31 + 4 * (255 - 0))) (mp : MPI input 0 a) :
    Reach oracle (st, rows) (FSAt input 0) := by
  have hc : CodeAt 1051 C6.fsHead := fun j hj => C6.prog_head hj
  have x20 := mp.fr.x20
  refine reach_arun oracle hs hpc rfl hc (by decide) (by decide) ?_
  intro st' hs' hpc'
  have m : (arun a C6.fsHead).m = a.m := by simp only [C6.fsHead, arun_cons, arun_nil, astep, AS.m_set]
  refine ⟨_, hs', by rw [hpc']; rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact mp.fr.arun _ (by decide)
  · intro X hX; rw [m]; exact mp.mem X (by omega)
  · intro p hp; rw [m, mp.marks p hp]
  · rw [C6.cntP_zero]; c7run [C6.fsHead, arun_cons, arun_nil, x20]
  · intro i hi; rw [C6.cntP_zero] at hi; omega

theorem one_shl3 : (1 : Word) <<< (3 : Nat) = 8#64 := rfl

def fsPre (n : Nat) : List Instr :=
  [.LBU .x28 .x20 (BitVec.ofNat 12 (2048 + n)), .LBU .x29 .x20 (BitVec.ofNat 12 (2048 + n / 2)),
   .SLTU .x30 .x28 .x29, .ADDI .x31 .x0 (BitVec.ofNat 12 n), .SD .x6 .x31 (BitVec.ofNat 12 0),
   .SLLI .x31 .x30 (BitVec.ofNat 6 3), .ADD .x6 .x6 .x31]

def fsTail (n : Nat) : List Instr := if 256 ≤ n then [.ADD .x7 .x7 .x30] else []

theorem fsBlock_eq (n : Nat) : C6.fsBlock n = fsPre n ++ fsTail n := rfl

theorem fsTail_facts (a : AS) (n : Nat) : (arun a (fsTail n)).m = a.m ∧ ∀ r, r ≠ .x7 → (arun a (fsTail n)).get r = a.get r := by
  unfold fsTail
  split
  · refine ⟨by simp only [arun_cons, arun_nil, astep, AS.m_set], fun r hr => ?_⟩
    simp only [arun_cons, arun_nil, astep]
    exact AS.get_set_ne _ _ hr
  · exact ⟨rfl, fun _ _ => rfl⟩

theorem fs_pre (a : AS) {n W : Nat} {x y : Bool} (hn1 : 2 ≤ n) (hn2 : n < 512) (hW : W < 2 ^ 60)
    (x20 : a.get .x20 = 2048#64) (x6 : a.get .x6 = BitVec.ofNat 64 (8 * W))
    (m1 : mbA a.m n = C6.b2 x) (m2 : mbA a.m (n / 2) = C6.b2 y) :
    (arun a (fsPre n)).m = writeWord a.m W (BitVec.ofNat 64 n) ∧
    (arun a (fsPre n)).get .x6 = BitVec.ofNat 64 (8 * (W + if (!x && y) then 1 else 0)) ∧
    ∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → r ≠ .x6 → (arun a (fsPre n)).get r = a.get r := by
  have e : arun a (fsPre n) = astep (astep (astep (astep (astep (astep (astep a
      (.LBU .x28 .x20 (BitVec.ofNat 12 (2048 + n)))) (.LBU .x29 .x20 (BitVec.ofNat 12 (2048 + n / 2))))
      (.SLTU .x30 .x28 .x29)) (.ADDI .x31 .x0 (BitVec.ofNat 12 n))) (.SD .x6 .x31 (BitVec.ofNat 12 0)))
      (.SLLI .x31 .x30 (BitVec.ofNat 6 3))) (.ADD .x6 .x6 .x31) := rfl
  rw [e, astep_lbu a _ _ _ (A := n) (by rw [x20]; exact mark_addr _ hn2) (by omega), m1,
    astep_lbu _ _ _ _ (A := n / 2) (by rw [AS.get_set_ne _ _ (by decide), x20]; exact mark_addr _ (by omega))
      (by omega), AS.m_set, m2]
  have hI : ∀ b : AS, astep b (.ADDI .x31 .x0 (BitVec.ofNat 12 n)) = b.set .x31 (BitVec.ofNat 64 n) := by
    intro b
    simp only [astep, AS.get_x0]
    rw [C6.imm_lo_all n hn2]
  have hSD : ∀ b : AS, b.get .x6 = BitVec.ofNat 64 (8 * W) →
      astep b (.SD .x6 .x31 (BitVec.ofNat 12 0)) = b.st8 W (b.get .x31) := by
    intro b hb
    simp only [astep, ea, hb]
    rw [show signExtend12 (BitVec.ofNat 12 0) = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), show 8 * W / 8 = W by omega]
  rw [hI, hSD _ (by
    rw [AS.get_set_ne _ _ (by decide), astep_get_other _ _ _ (by decide), AS.get_set_ne _ _ (by decide),
      AS.get_set_ne _ _ (by decide), x6])]
  rw [AS.get_set_self _ _ (by decide)]
  refine ⟨?_, ?_, ?_⟩
  · simp only [astep, AS.m_set, AS.st8]
  · cases x <;> cases y <;> c7run [C6.b2, x6, Nat.zero_add, Nat.add_zero, Nat.mul_add, one_shl3]
  · intro r h28 h29 h30 h31 h6
    simp only [astep]
    rw [AS.get_set_ne _ _ h6, AS.get_set_ne _ _ h31, AS.get_st8, AS.get_set_ne _ _ h31, AS.get_set_ne _ _ h30,
      AS.get_set_ne _ _ h29, AS.get_set_ne _ _ h28]

theorem flPre_succ (G : Finset Nat) {b : Nat} (hb : b < 510) :
    flPre G (b + 1) = flPre G b ++ (if C6.fr G (C6.node b) then [C6.node b] else []) := by
  unfold flPre
  rw [C6.take_succ_node hb, List.filter_append]
  cases h : C6.fr G (C6.node b) <;> simp [List.filter, h]

/-- **One frontier-scan block** for node `node b`: append it to the list iff it is a frontier node. -/
theorem fs_step (oracle : Oracle) (input : CheckInput) {b : Nat} (hb : b < 510) {st : MachineState} {a : AS}
    {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * (1053 + C6.fsOff b))
    (fs : FSI input b a) : Reach oracle (st, rows) (FSAt input (b + 1)) := by
  obtain ⟨hn1, hn2⟩ := C6.node_range hb
  have hcnt := C6.cntP_le (grpSet input) b
  have hc : CodeAt (1053 + C6.fsOff b) (C6.fsBlock (C6.node b)) := fun j hj => C6.prog_fs hb hj
  have hoff := C6.fsOff_succ hb
  have hmono := C6.fsOff_mono (510 - (b + 1)) (b + 1) (by omega)
  rw [show b + 1 + (510 - (b + 1)) = 510 by omega, C6.fsOff_510] at hmono
  have hS : (C6.fsBlock (C6.node b)).all Straight = true := by unfold C6.fsBlock; split <;> rfl
  have hlen : 0 < (C6.fsBlock (C6.node b)).length := by rw [C6.fsBlock_length]; split <;> omega
  refine reach_arun oracle hs hpc hS hc (by omega) hlen ?_
  intro st' hs' hpc'
  have m1 : mbA a.m (C6.node b) = C6.b2 (C5.capMarked (grpSet input) (C6.node b)) := by
    rw [fs.marks _ hn2, ite_eq_left (by omega)]
  have m2 : mbA a.m (C6.node b / 2) = C6.b2 (C5.capMarked (grpSet input) (C6.node b / 2)) := by
    rw [fs.marks _ (by omega), ite_eq_left (by omega)]
  obtain ⟨pm, p6, po⟩ := fs_pre a (W := 64 + C6.cntP (grpSet input) b) hn1 hn2 (by omega) fs.fr.x20 fs.x6 m1 m2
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
  refine ⟨_, hs', by rw [hpc', hoff]; omega, fs.fr.of fo, ?_, ?_, ?_, ?_⟩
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

/-! ### Setup (words 4879–4915): the proof-length check and the record-loop registers -/

def sU : List Instr := [.ADDI .x3 .x6 0#12, .ADDI .x28 .x20 2560#12, .SUB .x28 .x6 .x28, .SRLI .x28 .x28 3#6,
  .SLLI .x29 .x28 1#6, .ADD .x29 .x29 .x28, .SLLI .x29 .x29 3#6, .ADDI .x30 .x0 416#12, .MUL .x30 .x30 .x18,
  .ADD .x29 .x29 .x30, .ADDI .x30 .x0 610#12, .MUL .x30 .x30 .x18, .ADDI .x31 .x0 46#12, .MUL .x31 .x31 .x28,
  .ADD .x30 .x30 .x31, .SLLI .x31 .x7 3#6, .SUB .x31 .x31 .x7, .SUB .x30 .x30 .x31, .ADDI .x30 .x30 7#12,
  .SRLI .x30 .x30 3#6, .ADD .x30 .x30 .x29]

def sV : List Instr := [.ADDI .x21 .x19 0#12, .ADD .x22 .x19 .x29, .ADDI .x23 .x0 0#12, .ADDI .x24 .x0 0#12,
  .ADDI .x26 .x20 512#12, .LUI .x17 8192#20, .ADD .x17 .x17 .x20, .LUI .x4 4#20, .ADDI .x4 .x4 4095#12,
  .ADDI .x16 .x0 4095#12, .ADDI .x14 .x9 0#12, .SLLI .x15 .x18 3#6, .ADD .x15 .x15 .x9, .ADDI .x5 .x0 0#12]

def RIAt (oracle : Oracle) (input : CheckInput) (J : Nat) (d : Cfg) : Prop :=
  ∃ a, Sim d.1 a ∧ d.1.pc.toNat = 4096 + 4 * 4916 ∧ RI oracle (ctxOf input) J a d.2

theorem flfr_of (input : CheckInput) {i : Nat} (hi : i < C6.cntP (grpSet input) 510) :
    C6.fr (grpSet input) ((flList (grpSet input)).getD i 0) = true ∧ 2 ≤ (flList (grpSet input)).getD i 0 ∧
      (flList (grpSet input)).getD i 0 < 512 := by
  have hl : i < (flList (grpSet input)).length := hi
  have hmem : (flList (grpSet input)).getD i 0 ∈ flList (grpSet input) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    exact List.getElem_mem hl
  rw [flList, List.mem_filter] at hmem
  have r := C6.fsOrder_spec.2.2 _ (List.mem_of_mem_take hmem.1)
  exact ⟨hmem.2, r.1, r.2⟩

/-- The memory facts at the record-loop entry, for the context of the input. -/
theorem mf_of (input : CheckInput) (hK : 1 ≤ input.positions.card) {a : AS} (fs : FSI input 510 a) :
    MF (ctxOf input) a.m where
  k1 := hK
  k2 := card_le input
  pmem := fun j hj => (fs.mem _ (by have := card_le input; unfold IDXw; omega)).trans (view_pos input hj)
  psort := fun j hj => posOf_strict input hj
  vmem := fun j hj i hi => (fs.mem _ (by unfold VALw; omega)).trans (view_val input hj hi)
  marks := fun n h1 h2 => by rw [fs.marks n h2, ite_eq_left (by omega)]; rfl
  gmem := fun j hj => grpSet_mem input hj
  gok := grpSet_ok input
  cnt := C6.cntP_le _ _
  flmem := fun i hi => fs.fl i hi
  flfr := fun i hi => flfr_of input hi
  cm := by
    rw [W4_congr (m := memoryView (st0 input)) (fun i _ => fs.mem _ (by unfold CMw; omega))]
    exact view_W4_cm input

set_option maxRecDepth 20000 in
/-- **Setup**: from the end of the scan to the record-loop head with `RI 0` (or reject on a wrong
proof length). -/
theorem setup (oracle : Oracle) (input : CheckInput) (hK : 1 ≤ input.positions.card) {st : MachineState} {a : AS}
    {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * (1053 + C6.fsOff 510))
    (fs : FSI input 510 a) : Reach oracle (st, rows) (RIAt oracle input 0) := by
  have cU : CodeAt 4879 sU := codeAt_A (m := 0) (by rfl) (by decide)
  have cB : C6.prog.getD 4900 .ECALL = .BEQ .x30 .x17 8#13 :=
    (codeAt_A (m := 21) (ops := [.BEQ .x30 .x17 8#13]) (by rfl) (by decide)).head
  have cJ : C6.prog.getD 4901 .ECALL = .JAL .x0 3704#21 :=
    (codeAt_A (m := 22) (ops := [.JAL .x0 3704#21]) (by rfl) (by decide)).head
  have cV : CodeAt 4902 sV := codeAt_A (m := 23) (by rfl) (by decide)
  have hK2 := card_le input
  rw [C6.fsOff_510] at hpc
  refine reach_arun_then oracle hs hpc rfl cU (by decide) ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 4900 := hpc1
  have hd := dstep_beq oracle (rows := rows) hs1 hpc1' (by decide) cB
  refine reach_br oracle hd hs1 (fun _ => ?_) (fun _ => ?_)
  swap
  · have hpc2 : (st1.setPC (st1.pc + 4)).pc.toNat = 4096 + 4 * 4901 := by
      rw [pc_setPC]; exact pc_next hpc1' (by decide)
    refine Reach.step (dstep_jal oracle (rows := rows) hpc2 (by decide) cJ) ?_
    refine reach_reject oracle (sim_setPC (sim_setPC hs1 _) _) ?_
    rw [pc_setPC]
    exact (pc_fwd hpc2 (d := 926) (by decide) (by decide)).trans (by decide)
  have hpc2 : (st1.setPC (st1.pc + signExtend13 8#13)).pc.toNat = 4096 + 4 * 4902 := by
    rw [pc_setPC]; exact (pc_fwd hpc1' (d := 2) (by decide) (by decide)).trans (by decide)
  refine reach_arun oracle (sim_setPC hs1 _) hpc2 rfl cV (by decide) (by decide) ?_
  intro st2 hs2 hpc3
  refine ⟨_, hs2, hpc3, ?_⟩
  have fr1 : FRg input (arun a sU) := fs.fr.arun sU (by decide)
  have x3 : (arun a sU).get .x3 = BitVec.ofNat 64 (512 + 8 * C6.cntP (grpSet input) 510) := by
    rw [show sU = [.ADDI .x3 .x6 0#12] ++ sU.tail from rfl, arun_append, arun_get_of_not_mem _ _ _ (by decide)]
    simp only [arun_cons, arun_nil, astep, AS.get_set_self _ _ (show Reg.x3 ≠ .x0 by decide)]
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, fs.x6, show 8 * (64 + C6.cntP (grpSet input) 510) =
      512 + 8 * C6.cntP (grpSet input) 510 by ring]
  have m1 : (arun (arun a sU) sV).m = a.m := by
    simp only [sU, sV, arun_cons, arun_nil, astep, AS.m_set]
  have x20 := fr1.x20
  have x9 : (arun a sU).get .x9 = BitVec.ofNat 64 8187289632 := fr1.x9
  have x18 := fr1.x18
  have x19 := fr1.x19
  have mf := mf_of input hK fs
  rw [← m1] at mf
  refine ⟨hK, ⟨?_, ?_, ?_, ?_⟩, mf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => absurd hj (by omega)⟩
  · c7run [sV, arun_cons, arun_nil]
  · c7run [sV, arun_cons, arun_nil]
  · c7run [sV, arun_cons, arun_nil, x20]
  · c7run [sV, arun_cons, arun_nil, x20]
  · intro n hn
    rw [m1, fs.mem _ (by unfold CTw; omega), view_low input (by unfold CTw CMw; omega)]
    decide
  · rw [m1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [fs.mem _ (by omega), view_low input (by unfold CMw; omega)] <;> decide
  · rw [arun_get_of_not_mem _ _ _ (by decide)]; exact x3
  · rw [arun_get_of_not_mem _ _ _ (by decide)]; exact fr1.x8
  · rw [show 8 * (IDXw + 0) = 8187289632 from rfl]; c7run [sV, arun_cons, arun_nil, x9]
  · rw [show 8 * (IDXw + (ctxOf input).K) = input.positions.card * 2 ^ 3 + 8187289632 by
      show 8 * (IDXw + input.positions.card) = _; unfold IDXw; omega]
    c7run [sV, arun_cons, arun_nil, x9, x18]
  · c7run [sV, arun_cons, arun_nil]
  · c7run [sV, arun_cons, arun_nil, x20]
  · rw [show 8 * (PRFw + 52 * 0) = 8 * PRFw from rfl]; c7run [sV, arun_cons, arun_nil, x19]
  · rw [show 8 * (VALw + 32 * 0) = 8 * VALw from rfl, arun_get_of_not_mem _ _ _ (by decide)]; exact fr1.x25

end CommitGolfCandidate.C7
