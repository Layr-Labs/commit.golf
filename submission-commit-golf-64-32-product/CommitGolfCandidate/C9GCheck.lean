import CommitGolfCandidate.C9GCap

/-! # C9 Phase C: the whole checker, forward

From the official initial state of a check input, the frozen checker reaches its accepting halt
whenever (for at least one position) the proof has the split-codec length, its records and stream
encode the honest heap values (`HRec`), the stream has no bits beyond the frontier, and the
commitment is the honest root; with no positions, whenever the proof is empty. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7 CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ### The context's frontier list and groups -/

/-- The frontier-scan order visits every node in `[2, 512)`. -/
theorem fsOrder_mem {q : Nat} (h1 : 2 ≤ q) (h2 : q < 512) : q ∈ C6.fsOrder := by
  by_contra hq
  obtain ⟨hl, hnd, hr⟩ := C6.fsOrder_spec
  have hsub : C6.fsOrder.toFinset ⊆ (Finset.Ico 2 512).erase q := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rw [Finset.mem_erase, Finset.mem_Ico]
    exact ⟨fun e => hq (e ▸ hx), (hr x hx).1, (hr x hx).2⟩
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, hl, Finset.card_erase_of_mem (by simp; omega), Nat.card_Ico] at this
  omega

theorem ctx_surj (input : CheckInput) {q : Nat} (h1 : 2 ≤ q) (h2 : q < 512)
    (hq : C6.fr (ctxOf input).G q = true) : ∃ i < (ctxOf input).cnt, (ctxOf input).fl i = q := by
  have hm : q ∈ flList (grpSet input) := by
    unfold flList
    rw [List.mem_filter, List.take_of_length_le (by rw [C6.fsOrder_len])]
    exact ⟨fsOrder_mem h1 h2, hq⟩
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
  refine ⟨i, hi, ?_⟩
  show (flList (grpSet input)).getD i 0 = q
  rw [List.getD_eq_getElem _ _ hi, e]

theorem ctx_grp (input : CheckInput) {g : Nat} (hg : g ∈ (ctxOf input).G) :
    ∃ j < (ctxOf input).K, 256 + (ctxOf input).grp j = g := by
  obtain ⟨j, hj, e⟩ := Finset.mem_image.mp hg
  exact ⟨j, Finset.mem_range.mp hj, e⟩

/-! ### No positions -/

set_option maxRecDepth 20000 in
/-- **No positions, forward**: an empty proof is accepted. -/
theorem gcheck_zero (oracle : Oracle) (input : CheckInput) (hK : input.positions.card = 0)
    (hp : input.proof.length = 0) : Go oracle (st0 input, []) (Acc img) := by
  have cA : CodeAt 0 sA := codeAt_F (by decide) (by decide)
  have cB : C6.prog.getD 7 .ECALL = .BNE .x18 .x0 24#13 := C6.front_at (by decide) rfl
  have c8 : C6.prog.getD 8 .ECALL = .BEQ .x17 .x0 8#13 := C6.front_at (by decide) rfl
  have cH : CodeAt 10 [.ADDI .x5 .x0 1#12, .ADDI .x10 .x0 0#12] := codeAt_F (by decide) (by decide)
  have c12 : C6.prog.getD 12 .ECALL = .ECALL := C6.front_at (by decide) rfl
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
  have hd := dstep_bne oracle (rows := []) hs1 hpc1' (by decide) cB
  rw [fr1.x18, AS.get_x0, hK] at hd
  refine go_br oracle hd (fun hcnd => absurd hcnd (by decide)) (fun _ => ?_)
  have hpc2 : (st1.setPC (st1.pc + 4)).pc.toNat = 4096 + 4 * 8 := by
    rw [pc_setPC]; exact pc_next hpc1' (by decide)
  have hd8 := dstep_beq oracle (rows := []) (sim_setPC hs1 _) hpc2 (by decide) c8
  rw [fr1.x17, AS.get_x0, hp] at hd8
  refine go_br oracle hd8 (fun _ => ?_) (fun hcnd => absurd hcnd (by decide))
  have hpc3 : ((st1.setPC (st1.pc + 4)).setPC ((st1.setPC (st1.pc + 4)).pc + signExtend13 8#13)).pc.toNat =
      4096 + 4 * 10 := by
    rw [pc_setPC]; exact (pc_fwd hpc2 (d := 2) (by decide) (by decide)).trans (by decide)
  refine go_arun oracle (sim_setPC (sim_setPC hs1 _) _) hpc3 rfl cH (by decide) (by simp [AValid, avalid]) ?_
  intro s5 hs5 hpc5
  have hpc5' : s5.pc.toNat = 4096 + 4 * 12 := hpc5
  have x5 : (arun a1 [.ADDI .x5 .x0 1#12, .ADDI .x10 .x0 0#12]).get .x5 = 1#64 := by
    c7run [arun_cons, arun_nil, BitVec.zero_add]
  have x10 : (arun a1 [.ADDI .x5 .x0 1#12, .ADDI .x10 .x0 0#12]).get .x10 = 0#64 := by
    c7run [arun_cons, arun_nil, BitVec.zero_add]
  exact Go.done ⟨fetch_at hpc5' (by decide) c12, (hs5.1 .x5).trans x5, (hs5.1 .x10).trans x10⟩

/-! ### At least one position -/

/-- **The checker accepts, forward**, for at least one position, given the encoding facts. -/
theorem gcheck (oracle : Oracle) (L : DigestTape) (input : CheckInput) (hK : 1 ≤ input.positions.card) {SB : Nat}
    (hr : HRec oracle (C8.gradedHeap oracle.compression L) (ctxOf input) SB
      (bwOf input.positions.card (C6.cntP (grpSet input) 510)) (memoryView (st0 input)))
    (hlen : input.proof.length =
      splitLen input.positions.card (C6.cntP (grpSet input) 510) (cnt16 (grpSet input) 510))
    (hSB : SB < 2 ^ (610 * input.positions.card + frOff (ctxOf input) (C6.cntP (grpSet input) 510)))
    (hroot : C8.gradedHeap oracle.compression L 1 = input.commitment) :
    Go oracle (st0 input, []) (Acc img) := by
  refine Go.bind (gfront oracle L input hK hr hlen) fun d h => ?_
  obtain ⟨st, rows⟩ := d
  obtain ⟨a, hs, hpc, ri⟩ := h
  refine Go.bind (grec_loop oracle L (ctxOf input) (input.positions.card - 1) 0 st a rows
    (by show input.positions.card = _; omega) hs hpc ri) fun d h => ?_
  obtain ⟨st, rows⟩ := d
  obtain ⟨a, hs, hpc, rx⟩ := h
  refine Go.bind (gfr_entry oracle _ (ctxOf input) hs hpc rx) fun d h => ?_
  refine Go.bind (gfr_loop oracle _ (ctxOf input) (ctxOf input).cnt 0 d (by omega) h) fun d h => ?_
  obtain ⟨st, rows⟩ := d
  obtain ⟨a, hs, hpc, gs⟩ := h
  refine Go.bind (gfr_exit oracle _ (ctxOf input) hs hpc gs hSB (fun q h1 h2 hq => ctx_surj input h1 h2 hq)
    (fun g hg => ctx_grp input hg)) fun d h => ?_
  obtain ⟨st, rows⟩ := d
  obtain ⟨a, hs, hpc, ci⟩ := h
  exact gcap_loop oracle L (ctxOf input) hK hroot 255 st a rows hs hpc ci

end CommitGolfCandidate.C9
