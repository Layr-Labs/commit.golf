import CommitGolfCandidate.Opening.Codec

/-! 4-ary permutation cap traversal (`230..286`, `l = 0..3`) matching `octopus4Step`,
followed by Phase 3 init (`119..125`) and `open_phase3_loop` (`126..146`). -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp

attribute [local irreducible] CommitGolf.Artifact.openingCode CommitGolf.Artifact.openingData

/-! ### Helper Lemmas for `slot4Consume`, `group4Split`, and `octopus4Step` -/

theorem octopus4Step_cons (u : Nat) (rest : List Nat) :
    let (sibs, rem) := group4Split (u / 4) (u :: rest)
    let (ps, ss) := octopus4Step rem
    octopus4Step (u :: rest) = (u / 4 :: ps, sibs ++ ss) := by
  rw [octopus4Step.eq_def]

theorem slot4Consume_sibs_le1 (c : Nat) (cur : List Nat) :
    (slot4Consume c cur).1.length ≤ 1 := by
  cases cur with
  | nil => simp [slot4Consume]
  | cons a t => dsimp only [slot4Consume]; split_ifs <;> simp

/-! ### 1. Inner Slot Step (`242..277`, one child `c = 4*g + j`, `j < 4`) -/

theorem open_cap4_slot_step {b : Nat} (capTree : Nat → Nat → Digest)
    (l : Nat) (hl : l < 4)
    (active : List Nat) (hact_len : active.length ≤ 2 ^ (8 - 2 * l))
    (g j : Nat) (hg : g < 2 ^ (6 - 2 * l)) (hj : j < 4)
    (pos : Nat) (hpos : pos ≤ active.length)
    (prevLow prevCap : List Digest)
    (hlow_bd : prevLow.length + 1 < LENGTH) (hcap_bd : prevCap.length + 1 < 1000)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 242))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE)
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 pos)
    (hx15 : state.getReg .x15 = BitVec.ofNat 64 (4 * g))
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 j)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 l)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (2 ^ (8 - 2 * l)))
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 active.length)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * prevLow.length))
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 prevLow.length)
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * prevCap.length))
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 prevCap.length)
    (hidx : ∀ i (hi : i < active.length), pos ≤ i →
      state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active[i])
    (hact_lt : ∀ u ∈ active, u < 2 ^ (8 - 2 * l))
    (htrap : ∀ u < 2 ^ (8 - 2 * l),
      readBuffer state (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) u) 32 = capTree l u)
    (hlow : ∀ s (hs : s < prevLow.length), readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = prevLow[s])
    (hcap : ∀ s (hs : s < prevCap.length), readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = prevCap[s])
    {P : Execution → Prop}
    (hcont : ∀ (pos' : Nat) (s' : MachineState),
      let (sibs, remCur) := slot4Consume (4 * g + j) (active.drop pos)
      let prevLow' := if l = 0 then prevLow ++ sibs.map (capTree 0) else prevLow
      let prevCap' := if l = 0 then prevCap else prevCap ++ sibs.map (capTree l)
      pos ≤ pos' ∧ pos' ≤ active.length ∧
      remCur = active.drop pos' ∧
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if j + 1 < 4 then 242 else 278)) ∧
      s'.getReg .x10 = BitVec.ofNat 64 pos' ∧
      s'.getReg .x16 = BitVec.ofNat 64 (j + 1) ∧
      s'.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * prevLow'.length) ∧
      s'.getReg .x29 = BitVec.ofNat 64 prevLow'.length ∧
      s'.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * prevCap'.length) ∧
      s'.getReg .x31 = BitVec.ofNat 64 prevCap'.length ∧
      (∀ r, r ∉ [.x6, .x7, .x10, .x13, .x14, .x16, .x28, .x29, .x30, .x31] → s'.getReg r = state.getReg r) ∧
      (∀ s (hs : s < prevLow'.length), readBuffer s' (OPEN_SCRATCH_LOW + 32 * s) 32 = prevLow'[s]) ∧
      (∀ s (hs : s < prevCap'.length), readBuffer s' (OPEN_SCRATCH_CAP + 32 * s) 32 = prevCap'[s]) ∧
      (∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_LOW ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      OpenReachLe b s' (fun e => ∀ cy, cy ≤ 24 → P (e.charge cy 0))) :
    OpenReachLe (24 + b) state P := by
  have hM := o_mem_eq; have hL := o_len_eq; have hD := o_depth_eq; have hC := o_cap_eq
  have hpow_le : 2 ^ (8 - 2 * l) ≤ 256 := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hchild_lt : 4 * g + j < 2 ^ (8 - 2 * l) := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega
  have hslot_eq : 2 ^ (8 - 2 * l) + (4 * g + j) = heapSlot (CAP_START + 2 * l) (4 * g + j) := by
    unfold heapSlot; rw [hD, hC]; congr 1; congr 1; omega
  have hfinish : ∀ (cyPre : Nat) (hcyPre : cyPre + 3 ≤ 24) (pos' : Nat)
      (sibs remCur : List Nat) (s275 : MachineState),
      slot4Consume (4 * g + j) (active.drop pos) = (sibs, remCur) →
      let prevLow' := if l = 0 then prevLow ++ sibs.map (capTree 0) else prevLow
      let prevCap' := if l = 0 then prevCap else prevCap ++ sibs.map (capTree l)
      pos ≤ pos' → pos' ≤ active.length → remCur = active.drop pos' →
      s275.pc = BitVec.ofNat 64 (0x1000 + 4 * 275) →
      s275.getReg .x10 = BitVec.ofNat 64 pos' →
      s275.getReg .x16 = BitVec.ofNat 64 j →
      s275.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * prevLow'.length) →
      s275.getReg .x29 = BitVec.ofNat 64 prevLow'.length →
      s275.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * prevCap'.length) →
      s275.getReg .x31 = BitVec.ofNat 64 prevCap'.length →
      (∀ r, r ∉ [.x6, .x7, .x10, .x13, .x14, .x28, .x29, .x30, .x31] → s275.getReg r = state.getReg r) →
      (∀ s (hs : s < prevLow'.length), readBuffer s275 (OPEN_SCRATCH_LOW + 32 * s) 32 = prevLow'[s]) →
      (∀ s (hs : s < prevCap'.length), readBuffer s275 (OPEN_SCRATCH_CAP + 32 * s) 32 = prevCap'[s]) →
      (∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_LOW ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) →
        s275.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      OpenReachLe (3 + b) s275 (fun e => P (e.charge cyPre 0)) := by
    intro cyPre hcyPre pos' sibs remCur s275 hsc prevLow' prevCap' hle1 hle2 hrem h275_pc
      h275_10 h275_16 h275_28 h275_29 h275_30 h275_31 h275_reg h275_low h275_cap h275_mem
    let sN := openCap4CNextBlock.foldl execInstrBr s275
    let sB := execInstrBr sN (.BLTU .x16 .x6 0x1f74#13)
    have hN_pc : sN.pc = BitVec.ofNat 64 (0x1000 + 4 * 277) := by
      rw [pc_foldl_linear openCap4CNextBlock s275 (by decide), h275_pc, ← BitVec.ofNat_add]; rfl
    have hN_mem : ∀ a, sN.getMem a = s275.getMem a := fun a =>
      foldl_execInstrBr_getMem_outside_sd .x0 [] openCap4CNextBlock s275 a (by decide) (by simp)
    have hN_reg : ∀ r, r ∉ [.x6, .x16] → sN.getReg r = s275.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openCap4CNextBlock s275 r
        (reg_not_in_block openCap4CNextBlock [.x6, .x16] (by decide) r hr)
    have hN_x16 : sN.getReg .x16 = BitVec.ofNat 64 (j + 1) := by
      simp only [sN, openCap4CNextBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h275_16, o_se12_1, o_ofNat_add]
    have hN_x6 : sN.getReg .x6 = BitVec.ofNat 64 4 := by
      simp only [sN, openCap4CNextBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_4, BitVec.zero_add]
    have hB_reg : ∀ r, sB.getReg r = sN.getReg r := fun r =>
      getReg_execInstrBr_of_ne sN _ r (by simp [instrDestReg])
    have hB_mem : ∀ a, sB.getMem a = s275.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sN _ a rfl).trans (hN_mem a)
    have hB_pc : sB.pc = BitVec.ofNat 64 (0x1000 + 4 * (if j + 1 < 4 then 242 else 278)) := by
      by_cases hlt : j + 1 < 4
      · have hult : BitVec.ult (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 4) = true :=
          o_ult_of_lt (by omega) (by decide) hlt
        simp only [sB, execInstrBr, hN_x16, hN_x6, hN_pc, hult, hlt, ↓reduceIte, setPC_pc]
        rw [o_se13_neg 140 (by decide) (by decide),
            show (0x1000 + 4 * 277 : Nat) = (0x1000 + 4 * 242) + 140 by decide, o_add_neg _ 140 (by decide)]
      · have hult : BitVec.ult (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 4) = false :=
          o_ult_of_ge (by omega) (by decide) (by omega)
        simp only [sB, execInstrBr, hN_x16, hN_x6, hN_pc, hult, hlt, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
    rw [show 3 + b = openCap4CNextBlock.length + (1 + b) by change _ = 2 + (1 + b); omega]
    apply openReachLe_linear openCap4CNextBlock ob_cap4_cnext (by decide) (by decide) s275 h275_pc
      (fun i hi => by simp only [openCap4CNextBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply openReachLe_single (.BLTU .x16 .x6 0x1f74#13) (by decide) od_277 (by simp) sN hN_pc rfl
    refine openReachLe_mono (hcont pos' sB ?_) le_rfl ?_
    · dsimp only [slot4Consume] at hsc; rw [hsc]; dsimp only
      refine ⟨hle1, hle2, hrem, hB_pc,
        (hB_reg .x10).trans ((hN_reg .x10 (by decide)).trans h275_10),
        (hB_reg .x16).trans hN_x16,
        (hB_reg .x28).trans ((hN_reg .x28 (by decide)).trans h275_28),
        (hB_reg .x29).trans ((hN_reg .x29 (by decide)).trans h275_29),
        (hB_reg .x30).trans ((hN_reg .x30 (by decide)).trans h275_30),
        (hB_reg .x31).trans ((hN_reg .x31 (by decide)).trans h275_31),
        fun r hr => (hB_reg r).trans ((hN_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl <;> simp at hr)).trans
          (h275_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hr))),
        fun s hs => (read_digest_congr sB s275 _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hB_mem _)).trans (h275_low s hs),
        fun s hs => (read_digest_congr sB s275 _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hB_mem _)).trans (h275_cap s hs),
        fun a ha hrg => (hB_mem _).trans (h275_mem a ha hrg)⟩
    · intro e hp
      have hcy : blockCycles openCap4CNextBlock = 2 := rfl
      simp only [charge_charge, hcy, instructionCycles, Nat.zero_add]
      simpa only [show 1 + 2 + cyPre = cyPre + 1 + 2 by omega] using hp (cyPre + 1 + 2) (by omega)
  have hemitSib : ∀ (cyPre : Nat) (hcyPre : cyPre + 15 + 3 ≤ 24) (s250 : MachineState),
      slot4Consume (4 * g + j) (active.drop pos) = ([4 * g + j], active.drop pos) →
      s250.pc = BitVec.ofNat 64 (0x1000 + 4 * 250) →
      s250.getReg .x14 = BitVec.ofNat 64 (4 * g + j) →
      (∀ r, r ∉ [.x6, .x7, .x14] → s250.getReg r = state.getReg r) →
      (∀ a, s250.getMem a = state.getMem a) →
      OpenReachLe (15 + (3 + b)) s250 (fun e => P (e.charge cyPre 0)) := by
    intro cyPre hcyPre s250 hsc h250_pc h250_14 h250_reg h250_mem
    let sAddr := openCap4SibAddrBlock.foldl execInstrBr s250
    let sBne := execInstrBr sAddr (.BNE .x20 .x0 0x30#13)
    have hA_pc : sAddr.pc = BitVec.ofNat 64 (0x1000 + 4 * 253) := by
      rw [pc_foldl_linear openCap4SibAddrBlock s250 (by decide), h250_pc, ← BitVec.ofNat_add]; rfl
    have hA_mem : ∀ a, sAddr.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openCap4SibAddrBlock s250 a (by decide) (by simp)).trans (h250_mem a)
    have hA_reg : ∀ r, r ≠ .x13 → sAddr.getReg r = s250.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openCap4SibAddrBlock s250 r
        (reg_not_in_block openCap4SibAddrBlock [.x13] (by decide) r (by simp [hr]))
    have hA_x13 : sAddr.getReg .x13 = BitVec.ofNat 64 (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) (4 * g + j)) := by
      have hx9' : s250.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE := (h250_reg .x9 (by decide)).trans hx9
      have hx21' : s250.getReg .x21 = BitVec.ofNat 64 (2 ^ (8 - 2 * l)) := (h250_reg .x21 (by decide)).trans hx21
      simp only [sAddr, openCap4SibAddrBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx9', hx21', h250_14, o_sh5, o_ofNat_shl, o_ofNat_add]
      rw [← hslot_eq]; congr 1; omega
    have hBne_reg : ∀ r, sBne.getReg r = sAddr.getReg r := fun r =>
      getReg_execInstrBr_of_ne sAddr _ r (by simp [instrDestReg])
    have hBne_mem : ∀ a, sBne.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sAddr _ a rfl).trans (hA_mem a)
    have hBne_base_reg : ∀ r, r ∉ [.x6, .x7, .x13, .x14] → sBne.getReg r = state.getReg r := fun r hr => by
      rw [hBne_reg, hA_reg r (by intro h; subst h; simp at hr)]
      exact h250_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr)
    have hsrc_bd : OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) (4 * g + j) + 32 ≤ MEMORY_BYTES := by
      rw [← hslot_eq]; unfold OPEN_TRAP_BASE; omega
    have hsrc_read : readBuffer sBne (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) (4 * g + j)) 32 = capTree l (4 * g + j) := by
      rw [read_digest_congr sBne state _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => hBne_mem _)]
      exact htrap (4 * g + j) hchild_lt
    by_cases hl0 : l = 0
    · subst hl0
      have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 254) := by
        have hnz : (BitVec.ofNat 64 0 != 0#64) = false := by decide
        have hx20' : sAddr.getReg .x20 = BitVec.ofNat 64 0 := (hA_reg .x20 (by decide)).trans ((h250_reg .x20 (by decide)).trans hx20)
        simp only [sBne, execInstrBr, hx20', getReg_x0, hA_pc, hnz, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      have hcp := open_copy32_10_spec .x28 .x29 (Or.inl ⟨rfl, rfl⟩)
        (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * 0) (4 * g + j))
        (OPEN_SCRATCH_LOW + 32 * prevLow.length) prevLow.length (capTree 0 (4 * g + j)) sBne
        ((hBne_reg .x13).trans hA_x13) ((hBne_base_reg .x28 (by decide)).trans hx28)
        ((hBne_base_reg .x29 (by decide)).trans hx29)
        (by unfold OPEN_TRAP_BASE; omega) hsrc_bd
        (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_LOW; omega)
        (Or.inl (by rw [← hslot_eq]; unfold OPEN_TRAP_BASE OPEN_SCRATCH_LOW; omega)) hsrc_read
      let sCp := (openCopy32Block10 .x28 .x29).foldl execInstrBr sBne
      let sJ := execInstrBr sCp (.JAL .x0 0x2c#21)
      have hCp_pc : sCp.pc = BitVec.ofNat 64 (0x1000 + 4 * 264) := by
        rw [pc_foldl_linear (openCopy32Block10 .x28 .x29) sBne (by decide), hBne_pc, ← BitVec.ofNat_add]; rfl
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 275) := by
        simp only [sJ, execInstrBr, setPC_pc, hCp_pc]
        rw [show signExtend21 0x2c#21 = BitVec.ofNat 64 44 by decide, o_ofNat_add]
      have hJ_mem : ∀ a, sJ.getMem a = sCp.getMem a := fun a => getMem_execInstrBr_of_no_write sCp _ a rfl
      rw [show 15 + (3 + b) = openCap4SibAddrBlock.length + (1 + ((openCopy32Block10 .x28 .x29).length + (1 + (3 + b)))) by change _ = 3 + (1 + (10 + (1 + (3 + b)))); omega]
      apply openReachLe_linear openCap4SibAddrBlock ob_cap4_sibaddr (by decide) (by decide) s250 h250_pc
        (fun i hi => by simp only [openCap4SibAddrBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply openReachLe_single (.BNE .x20 .x0 0x30#13) (by decide) od_253 (by simp) sAddr hA_pc rfl
      apply openReachLe_linear (openCopy32Block10 .x28 .x29) ob_cap4_copy_low (by decide) (by decide) sBne hBne_pc hcp.1
      apply openReachLe_single (.JAL .x0 0x2c#21) (by decide) od_264 (by simp) sCp hCp_pc rfl
      refine openReachLe_mono (hfinish (cyPre + 15) (by omega) pos [4 * g + j] (active.drop pos) sJ hsc
        (le_refl _) hpos rfl hJ_pc
        (by rw [o_getReg_jal_x0, hcp.2.2.2.2.1 .x10 (by decide), hBne_base_reg .x10 (by decide), hx10])
        (by rw [o_getReg_jal_x0, hcp.2.2.2.2.1 .x16 (by decide), hBne_base_reg .x16 (by decide), hx16])
        (by simp only [↓reduceIte, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
            rw [o_getReg_jal_x0, hcp.2.2.1]; congr 1)
        (by simp only [↓reduceIte, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
            rw [o_getReg_jal_x0, hcp.2.2.2.1])
        (by simp only [↓reduceIte]; rw [o_getReg_jal_x0, hcp.2.2.2.2.1 .x30 (by decide), hBne_base_reg .x30 (by decide), hx30])
        (by simp only [↓reduceIte]; rw [o_getReg_jal_x0, hcp.2.2.2.2.1 .x31 (by decide), hBne_base_reg .x31 (by decide), hx31])
        (fun r hr => by
          rw [o_getReg_jal_x0, hcp.2.2.2.2.1 r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr)]
          exact hBne_base_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl <;> simp at hr))
        (fun s hs => by
          simp only [↓reduceIte, List.map_cons, List.map_nil] at hs ⊢
          by_cases hlt : s < prevLow.length
          · rw [List.getElem_append_left hlt]
            rw [read_digest_congr sJ state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun k hk =>
              (hJ_mem _).trans ((hcp.2.2.2.2.2 _ (fun j' hj' => o_bv64_ne (by unfold OPEN_SCRATCH_LOW; omega)
                (by unfold OPEN_SCRATCH_LOW; omega) (by omega))).trans (hBne_mem _)))]
            exact hlow s hlt
          · have hseq : s = prevLow.length := by simp only [List.length_append, List.length_singleton] at hs; omega
            subst hseq
            simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
            exact (read_digest_congr sJ sCp _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hJ_mem _)).trans hcp.2.1)
        (fun s hs => by
          simp only [↓reduceIte] at hs ⊢
          rw [read_digest_congr sJ state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun k hk =>
            (hJ_mem _).trans ((hcp.2.2.2.2.2 _ (fun j' hj' => o_bv64_ne (by unfold OPEN_SCRATCH_CAP; omega)
              (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_CAP; omega))).trans (hBne_mem _)))]
          exact hcap s hs)
        (fun a ha hrg => (hJ_mem _).trans ((hcp.2.2.2.2.2 _ (fun j' hj' => o_bv64_ne ha
          (by unfold OPEN_SCRATCH_LOW; omega)
          (by rcases hrg with h1 | ⟨h1, _⟩; omega; unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_5BIT at *; omega))).trans (hBne_mem _))))
        le_rfl ?_
      intro e hp
      have hc1 : blockCycles openCap4SibAddrBlock = 3 := rfl
      have hc2 : blockCycles (openCopy32Block10 .x28 .x29) = 10 := rfl
      simp only [charge_charge, hc1, hc2, instructionCycles, Nat.zero_add] at hp ⊢
      simpa only [show 1 + 10 + 1 + 3 + cyPre = cyPre + 15 by omega] using hp
    · have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 265) := by
        have hnz : (BitVec.ofNat 64 l != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]; exact o_bv64_ne (by omega) (by decide) hl0
        have hx20' : sAddr.getReg .x20 = BitVec.ofNat 64 l := (hA_reg .x20 (by decide)).trans ((h250_reg .x20 (by decide)).trans hx20)
        simp only [sBne, execInstrBr, hx20', getReg_x0, hA_pc, hnz, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x30#13 = BitVec.ofNat 64 48 by decide, o_ofNat_add]
      have hcp := open_copy32_10_spec .x30 .x31 (Or.inr ⟨rfl, rfl⟩)
        (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) (4 * g + j))
        (OPEN_SCRATCH_CAP + 32 * prevCap.length) prevCap.length (capTree l (4 * g + j)) sBne
        ((hBne_reg .x13).trans hA_x13) ((hBne_base_reg .x30 (by decide)).trans hx30)
        ((hBne_base_reg .x31 (by decide)).trans hx31)
        (by unfold OPEN_TRAP_BASE; omega) hsrc_bd
        (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_SCRATCH_CAP; omega)
        (Or.inl (by rw [← hslot_eq]; unfold OPEN_TRAP_BASE OPEN_SCRATCH_CAP; omega)) hsrc_read
      let sCp := (openCopy32Block10 .x30 .x31).foldl execInstrBr sBne
      have hCp_pc : sCp.pc = BitVec.ofNat 64 (0x1000 + 4 * 275) := by
        rw [pc_foldl_linear (openCopy32Block10 .x30 .x31) sBne (by decide), hBne_pc, ← BitVec.ofNat_add]; rfl
      refine openReachLe_mono (b1 := openCap4SibAddrBlock.length + (1 + ((openCopy32Block10 .x30 .x31).length + (3 + b)))) ?_ (by change 3 + (1 + (10 + _)) ≤ _; omega) (fun _ h => h)
      apply openReachLe_linear openCap4SibAddrBlock ob_cap4_sibaddr (by decide) (by decide) s250 h250_pc
        (fun i hi => by simp only [openCap4SibAddrBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply openReachLe_single (.BNE .x20 .x0 0x30#13) (by decide) od_253 (by simp) sAddr hA_pc rfl
      apply openReachLe_linear (openCopy32Block10 .x30 .x31) ob_cap4_copy_cap (by decide) (by decide) sBne hBne_pc hcp.1
      refine openReachLe_mono (hfinish (cyPre + 14) (by omega) pos [4 * g + j] (active.drop pos) sCp hsc
        (le_refl _) hpos rfl hCp_pc
        (by rw [hcp.2.2.2.2.1 .x10 (by decide), hBne_base_reg .x10 (by decide), hx10])
        (by rw [hcp.2.2.2.2.1 .x16 (by decide), hBne_base_reg .x16 (by decide), hx16])
        (by simp only [hl0, ↓reduceIte]; rw [hcp.2.2.2.2.1 .x28 (by decide), hBne_base_reg .x28 (by decide), hx28])
        (by simp only [hl0, ↓reduceIte]; rw [hcp.2.2.2.2.1 .x29 (by decide), hBne_base_reg .x29 (by decide), hx29])
        (by simp only [hl0, ↓reduceIte, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
            rw [hcp.2.2.1]; congr 1)
        (by simp only [hl0, ↓reduceIte, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
            rw [hcp.2.2.2.1])
        (fun r hr => by
          rw [hcp.2.2.2.2.1 r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr)]
          exact hBne_base_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl <;> simp at hr))
        (fun s hs => by
          simp only [hl0, ↓reduceIte] at hs ⊢
          rw [read_digest_congr sCp state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun k hk =>
            (hcp.2.2.2.2.2 _ (fun j' hj' => o_bv64_ne (by unfold OPEN_SCRATCH_LOW; omega)
              (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_CAP; omega))).trans (hBne_mem _))]
          exact hlow s hs)
        (fun s hs => by
          simp only [hl0, ↓reduceIte, List.map_cons, List.map_nil] at hs ⊢
          by_cases hlt : s < prevCap.length
          · rw [List.getElem_append_left hlt]
            rw [read_digest_congr sCp state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun k hk =>
              (hcp.2.2.2.2.2 _ (fun j' hj' => o_bv64_ne (by unfold OPEN_SCRATCH_CAP; omega)
                (by unfold OPEN_SCRATCH_CAP; omega) (by omega))).trans (hBne_mem _))]
            exact hcap s hlt
          · have hseq : s = prevCap.length := by simp only [List.length_append, List.length_singleton] at hs; omega
            subst hseq
            simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
            exact hcp.2.1)
        (fun a ha hrg => (hcp.2.2.2.2.2 _ (fun j' hj' => o_bv64_ne ha
          (by unfold OPEN_SCRATCH_CAP; omega)
          (by rcases hrg with h1 | ⟨_, h2⟩; unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_CAP at *; omega; omega))).trans (hBne_mem _)))
        le_rfl ?_
      intro e hp
      have hc1 : blockCycles openCap4SibAddrBlock = 3 := rfl
      have hc2 : blockCycles (openCopy32Block10 .x30 .x31) = 10 := rfl
      simp only [charge_charge, hc1, hc2, instructionCycles, Nat.zero_add] at hp ⊢
      simpa only [show 10 + 1 + 3 + cyPre = cyPre + 14 by omega] using hp
  let s0 := execInstrBr state (.ADD .x14 .x15 .x16)
  have hs0_pc : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 243) := by
    simp only [s0, execInstrBr, setPC_pc, hpc, pc_add_4]
  have hs0_mem : ∀ a, s0.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
  have hs0_reg : ∀ r, r ≠ .x14 → s0.getReg r = state.getReg r := fun r hr =>
    getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg, hr.symm])
  have hs0_x14 : s0.getReg .x14 = BitVec.ofNat 64 (4 * g + j) := by
    simp only [s0, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx15, hx16, o_ofNat_add]
  let s1 := execInstrBr s0 (.BGEU .x10 .x22 0x1c#13)
  have hs1_mem : ∀ a, s1.getMem a = state.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write s0 _ a rfl).trans (hs0_mem a)
  have hs1_reg : ∀ r, r ≠ .x14 → s1.getReg r = state.getReg r := fun r hr =>
    (getReg_execInstrBr_of_ne s0 _ r (by simp [instrDestReg])).trans (hs0_reg r hr)
  have hs1_x14 : s1.getReg .x14 = BitVec.ofNat 64 (4 * g + j) :=
    (getReg_execInstrBr_of_ne s0 _ .x14 (by simp [instrDestReg])).trans hs0_x14
  by_cases hlt : pos < active.length
  · have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 244) := by
      have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 active.length) = true :=
        o_ult_of_lt (by omega) (by omega) hlt
      simp only [s1, execInstrBr, hs0_reg .x10 (by decide), hs0_reg .x22 (by decide), hx10, hx22,
        hs0_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    let s2 := openCap4ChkBlock.foldl execInstrBr s1
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 247) := by
      rw [pc_foldl_linear openCap4ChkBlock s1 (by decide), hs1_pc, ← BitVec.ofNat_add]; rfl
    have hs2_mem : ∀ a, s2.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openCap4ChkBlock s1 a (by decide) (by simp)).trans (hs1_mem a)
    have hs2_reg : ∀ r, r ∉ [.x6, .x7] → s2.getReg r = s1.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openCap4ChkBlock s1 r
        (reg_not_in_block openCap4ChkBlock [.x6, .x7] (by decide) r hr)
    have hs2_val : ∀ (i : Nat) (hi : i < openCap4ChkBlock.length),
        memoryArgumentsValid ((openCap4ChkBlock.take i).foldl execInstrBr s1) openCap4ChkBlock[i] = true := by
      intro i hi
      simp only [openCap4ChkBlock, List.length_cons, List.length_nil] at hi
      interval_cases i
      · rfl
      · rfl
      · simp only [openCap4ChkBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hs1_reg .x10 (by decide), hs1_reg .x19 (by decide), hx10, hx19, o_sh3, o_ofNat_shl, o_ofNat_add,
          o_se12_0, o_bv64_add_zero]
        rw [show OPEN_SCRATCH_IDX + pos * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * pos by omega]
        exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega)
    have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (active[pos]'hlt) := by
      simp only [s2, openCap4ChkBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hs1_reg .x10 (by decide), hs1_reg .x19 (by decide), hx10, hx19, hs1_mem,
        o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
      rw [show OPEN_SCRATCH_IDX + pos * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * pos by omega]
      exact hidx pos hlt (le_refl _)
    have hs2_x14 : s2.getReg .x14 = BitVec.ofNat 64 (4 * g + j) := (hs2_reg .x14 (by decide)).trans hs1_x14
    let s3 := execInstrBr s2 (.BNE .x7 .x14 0xc#13)
    have hs3_mem : ∀ a, s3.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s2 _ a rfl).trans (hs2_mem a)
    have hs3_reg : ∀ r, r ∉ [.x6, .x7, .x14] → s3.getReg r = state.getReg r := fun r hr => by
      rw [getReg_execInstrBr_of_ne s2 _ r (by simp [instrDestReg])]
      rw [hs2_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl <;> simp at hr)]
      exact hs1_reg r (by intro h; subst h; simp at hr)
    by_cases heq : active[pos]'hlt = 4 * g + j
    · have hsc : slot4Consume (4 * g + j) (active.drop pos) = ([], active.drop (pos + 1)) := by
        rw [List.drop_eq_getElem_cons hlt]; simp [slot4Consume, heq]
      have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 248) := by
        have hnz : (BitVec.ofNat 64 (active[pos]'hlt) != BitVec.ofNat 64 (4 * g + j)) = false := by
          rw [heq]; simp
        simp only [s3, execInstrBr, hs2_x7, hs2_x14, hs2_pc, hnz, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      let s4 := execInstrBr s3 (.ADDI .x10 .x10 1#12)
      let s5 := execInstrBr s4 (.JAL .x0 0x68#21)
      have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 249) := by
        simp only [s4, execInstrBr, setPC_pc, hs3_pc, pc_add_4]
      have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 275) := by
        simp only [s5, execInstrBr, setPC_pc, hs4_pc]
        rw [show signExtend21 0x68#21 = BitVec.ofNat 64 104 by decide, o_ofNat_add]
      have hs5_mem : ∀ a, s5.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write s4 _ a rfl).trans ((getMem_execInstrBr_of_no_write s3 _ a rfl).trans (hs3_mem a))
      have hs5_x10 : s5.getReg .x10 = BitVec.ofNat 64 (pos + 1) := by
        rw [o_getReg_jal_x0]
        simp only [s4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hs3_reg .x10 (by decide), hx10, o_se12_1, o_ofNat_add]
      have hs5_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x13, .x14, .x28, .x29, .x30, .x31] → s5.getReg r = state.getReg r := fun r hr => by
        have hne10 : r ≠ .x10 := by intro h; subst h; simp at hr
        rw [o_getReg_jal_x0, getReg_execInstrBr_of_ne s3 _ r (by simp [instrDestReg, hne10.symm])]
        exact hs3_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr)
      refine openReachLe_mono (b1 := 1 + (1 + (openCap4ChkBlock.length + (1 + (1 + (1 + (3 + b))))))) ?_ (by change 1 + (1 + (3 + (1 + (1 + (1 + _))))) ≤ _; omega) (fun _ h => h)
      apply openReachLe_single (.ADD .x14 .x15 .x16) (by decide) od_242 (by simp) state hpc rfl
      apply openReachLe_single (.BGEU .x10 .x22 0x1c#13) (by decide) od_243 (by simp) s0 hs0_pc rfl
      apply openReachLe_linear openCap4ChkBlock ob_cap4_chk (by decide) (by decide) s1 hs1_pc hs2_val
      apply openReachLe_single (.BNE .x7 .x14 0xc#13) (by decide) od_247 (by simp) s2 hs2_pc rfl
      apply openReachLe_single (.ADDI .x10 .x10 1#12) (by decide) od_248 (by simp) s3 hs3_pc rfl
      apply openReachLe_single (.JAL .x0 0x68#21) (by decide) od_249 (by simp) s4 hs4_pc rfl
      refine openReachLe_mono (hfinish 8 (by decide) (pos + 1) [] (active.drop (pos + 1)) s5 hsc
        (by omega) (by omega) rfl hs5_pc hs5_x10
        ((hs5_reg .x16 (by decide)).trans hx16)
        (by simp only [List.map_nil, List.append_nil, ite_self]; rw [o_getReg_jal_x0, getReg_execInstrBr_of_ne s3 _ .x28 (by decide), hs3_reg .x28 (by decide), hx28])
        (by simp only [List.map_nil, List.append_nil, ite_self]; rw [o_getReg_jal_x0, getReg_execInstrBr_of_ne s3 _ .x29 (by decide), hs3_reg .x29 (by decide), hx29])
        (by simp only [List.map_nil, List.append_nil, ite_self]; rw [o_getReg_jal_x0, getReg_execInstrBr_of_ne s3 _ .x30 (by decide), hs3_reg .x30 (by decide), hx30])
        (by simp only [List.map_nil, List.append_nil, ite_self]; rw [o_getReg_jal_x0, getReg_execInstrBr_of_ne s3 _ .x31 (by decide), hs3_reg .x31 (by decide), hx31])
        hs5_reg
        (fun s hs => by simp only [List.map_nil, List.append_nil, ite_self] at hs ⊢; exact (read_digest_congr s5 state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hs5_mem _)).trans (hlow s hs))
        (fun s hs => by simp only [List.map_nil, List.append_nil, ite_self] at hs ⊢; exact (read_digest_congr s5 state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hs5_mem _)).trans (hcap s hs))
        (fun a _ _ => hs5_mem _)) le_rfl ?_
      intro e hp
      have hcy : blockCycles openCap4ChkBlock = 3 := rfl
      simp only [charge_charge, hcy, instructionCycles, Nat.zero_add] at hp ⊢
      exact hp
    · have hsc : slot4Consume (4 * g + j) (active.drop pos) = ([4 * g + j], active.drop pos) := by
        rw [List.drop_eq_getElem_cons hlt]; simp [slot4Consume, heq]
      have hact_pos_lt : active[pos]'hlt < 2 ^ (8 - 2 * l) := hact_lt _ (List.getElem_mem hlt)
      have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 250) := by
        have hnz : (BitVec.ofNat 64 (active[pos]'hlt) != BitVec.ofNat 64 (4 * g + j)) = true := by
          simp only [bne_iff_ne, ne_eq]; exact o_bv64_ne (by omega) (by omega) heq
        simp only [s3, execInstrBr, hs2_x7, hs2_x14, hs2_pc, hnz, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0xc#13 = BitVec.ofNat 64 12 by decide, o_ofNat_add]
      rw [show 24 + b = 1 + (1 + (openCap4ChkBlock.length + (1 + (15 + (3 + b))))) by change _ = 1 + (1 + (3 + (1 + (15 + (3 + b))))); omega]
      apply openReachLe_single (.ADD .x14 .x15 .x16) (by decide) od_242 (by simp) state hpc rfl
      apply openReachLe_single (.BGEU .x10 .x22 0x1c#13) (by decide) od_243 (by simp) s0 hs0_pc rfl
      apply openReachLe_linear openCap4ChkBlock ob_cap4_chk (by decide) (by decide) s1 hs1_pc hs2_val
      apply openReachLe_single (.BNE .x7 .x14 0xc#13) (by decide) od_247 (by simp) s2 hs2_pc rfl
      refine openReachLe_mono (hemitSib 6 (by decide) s3 hsc hs3_pc
        ((getReg_execInstrBr_of_ne s2 _ .x14 (by simp [instrDestReg])).trans hs2_x14) hs3_reg hs3_mem) le_rfl ?_
      intro e hp
      have hcy : blockCycles openCap4ChkBlock = 3 := rfl
      simp only [charge_charge, hcy, instructionCycles, Nat.zero_add] at hp ⊢
      exact hp
  · have hsc : slot4Consume (4 * g + j) (active.drop pos) = ([4 * g + j], active.drop pos) := by
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 250) := by
      have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 active.length) = false :=
        o_ult_of_ge (by omega) (by omega) (by omega)
      simp only [s1, execInstrBr, hs0_reg .x10 (by decide), hs0_reg .x22 (by decide), hx10, hx22,
        hs0_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x1c#13 = BitVec.ofNat 64 28 by decide, o_ofNat_add]
    refine openReachLe_mono (b1 := 1 + (1 + (15 + (3 + b)))) ?_ (by omega) (fun _ h => h)
    apply openReachLe_single (.ADD .x14 .x15 .x16) (by decide) od_242 (by simp) state hpc rfl
    apply openReachLe_single (.BGEU .x10 .x22 0x1c#13) (by decide) od_243 (by simp) s0 hs0_pc rfl
    refine openReachLe_mono (hemitSib 2 (by decide) s1 hsc hs1_pc hs1_x14
      (fun r hr => hs1_reg r (by intro h; subst h; simp at hr)) hs1_mem) le_rfl ?_
    intro e hp
    simp only [charge_charge, instructionCycles, Nat.zero_add] at hp ⊢
    exact hp

/-! ### 2. Four-Slot Group Split (`242..277` × 4 -> `278`, matching `group4Split`) -/

theorem open_cap4_four_slots {b : Nat} (capTree : Nat → Nat → Digest)
    (l : Nat) (hl : l < 4)
    (active : List Nat) (hact_len : active.length ≤ 2 ^ (8 - 2 * l))
    (g : Nat) (hg : g < 2 ^ (6 - 2 * l))
    (pos : Nat) (hpos : pos ≤ active.length)
    (prevLow prevCap : List Digest)
    (hlow_bd : prevLow.length + 4 < LENGTH) (hcap_bd : prevCap.length + 4 < 1000)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 242))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE)
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 pos)
    (hx15 : state.getReg .x15 = BitVec.ofNat 64 (4 * g))
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 0)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 l)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (2 ^ (8 - 2 * l)))
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 active.length)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * prevLow.length))
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 prevLow.length)
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * prevCap.length))
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 prevCap.length)
    (hidx : ∀ i (hi : i < active.length), pos ≤ i →
      state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active[i])
    (hact_lt : ∀ u ∈ active, u < 2 ^ (8 - 2 * l))
    (htrap : ∀ u < 2 ^ (8 - 2 * l),
      readBuffer state (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) u) 32 = capTree l u)
    (hlow : ∀ s (hs : s < prevLow.length), readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = prevLow[s])
    (hcap : ∀ s (hs : s < prevCap.length), readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = prevCap[s])
    {P : Execution → Prop}
    (hcont : ∀ (pos' : Nat) (s' : MachineState),
      let res := group4Split g (active.drop pos)
      let prevLow' := if l = 0 then prevLow ++ res.1.map (capTree 0) else prevLow
      let prevCap' := if l = 0 then prevCap else prevCap ++ res.1.map (capTree l)
      pos ≤ pos' ∧ pos' ≤ active.length ∧
      res.2 = active.drop pos' ∧
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 278) ∧
      s'.getReg .x10 = BitVec.ofNat 64 pos' ∧
      s'.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * prevLow'.length) ∧
      s'.getReg .x29 = BitVec.ofNat 64 prevLow'.length ∧
      s'.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * prevCap'.length) ∧
      s'.getReg .x31 = BitVec.ofNat 64 prevCap'.length ∧
      (∀ r, r ∉ [.x6, .x7, .x10, .x13, .x14, .x16, .x28, .x29, .x30, .x31] → s'.getReg r = state.getReg r) ∧
      (∀ s (hs : s < prevLow'.length), readBuffer s' (OPEN_SCRATCH_LOW + 32 * s) 32 = prevLow'[s]) ∧
      (∀ s (hs : s < prevCap'.length), readBuffer s' (OPEN_SCRATCH_CAP + 32 * s) 32 = prevCap'[s]) ∧
      (∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_LOW ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      OpenReachLe b s' (fun e => ∀ cy, cy ≤ 96 → P (e.charge cy 0))) :
    OpenReachLe (96 + b) state P := by
  have hM := o_mem_eq; have hL := o_len_eq
  have h256 : active.length ≤ 256 := hact_len.trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 8 - 2 * l ≤ 8))
  -- Helper: lift htrap across slot mem frame
  have htrap_lift : ∀ (st : MachineState),
      (∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_LOW ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) →
        st.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      ∀ u < 2 ^ (8 - 2 * l),
        readBuffer st (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) u) 32 = capTree l u := by
    intro st hmem u hu
    have hsl : heapSlot (CAP_START + 2 * l) u < 2 * LENGTH := by
      unfold heapSlot
      have hpe : DEPTH - (CAP_START + 2 * l) = 8 - 2 * l := by rw [o_depth_eq, o_cap_eq]; omega
      have hpow : 2 ^ (8 - 2 * l) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      rw [hpe]; omega
    rw [read_digest_congr st state _ (by unfold OPEN_TRAP_BASE; omega) (fun k hk =>
      hmem _ (by unfold OPEN_TRAP_BASE; omega) (Or.inl (by unfold OPEN_TRAP_BASE OPEN_SCRATCH_LOW; omega)))]
    exact htrap u hu
  rw [show 96 + b = 24 + (24 + (24 + (24 + b))) by omega]
  -- j = 0
  apply open_cap4_slot_step capTree l hl active hact_len g 0 hg (by decide) pos hpos prevLow prevCap
    (by omega) (by omega) state hpc hx9 hx10 hx15 hx16 hx19 hx20 hx21 hx22 hx28 hx29 hx30 hx31
    hidx hact_lt htrap hlow hcap
  intro p0 s0 ⟨hp0_1, hp0_2, hrem0, hs0_pc, hs0_10, hs0_16, hs0_28, hs0_29, hs0_30, hs0_31, hs0_reg, hs0_low, hs0_cap, hs0_mem⟩
  set sc0 := slot4Consume (4 * g + 0) (active.drop pos)
  set low0 := if l = 0 then prevLow ++ sc0.1.map (capTree 0) else prevLow
  set cap0 := if l = 0 then prevCap else prevCap ++ sc0.1.map (capTree l)
  have h0l : low0.length ≤ prevLow.length + 1 := by
    have := slot4Consume_sibs_le1 (4 * g + 0) (active.drop pos)
    dsimp only [low0, sc0]; split_ifs <;> (try simp only [List.length_append, List.length_map]) <;> omega
  have h0c : cap0.length ≤ prevCap.length + 1 := by
    have := slot4Consume_sibs_le1 (4 * g + 0) (active.drop pos)
    dsimp only [cap0, sc0]; split_ifs <;> (try simp only [List.length_append, List.length_map]) <;> omega
  -- j = 1
  apply open_cap4_slot_step capTree l hl active hact_len g 1 hg (by decide) p0 hp0_2 low0 cap0
    (by omega) (by omega) s0 hs0_pc ((hs0_reg .x9 (by decide)).trans hx9) hs0_10
    ((hs0_reg .x15 (by decide)).trans hx15) hs0_16
    ((hs0_reg .x19 (by decide)).trans hx19) ((hs0_reg .x20 (by decide)).trans hx20)
    ((hs0_reg .x21 (by decide)).trans hx21) ((hs0_reg .x22 (by decide)).trans hx22)
    hs0_28 hs0_29 hs0_30 hs0_31
    (fun i hi hpi => (hs0_mem _ (by unfold OPEN_SCRATCH_IDX; omega) (Or.inl (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_LOW; omega))).trans (hidx i hi (by omega)))
    hact_lt (htrap_lift s0 hs0_mem) hs0_low hs0_cap
  intro p1 s1 ⟨hp1_1, hp1_2, hrem1, hs1_pc, hs1_10, hs1_16, hs1_28, hs1_29, hs1_30, hs1_31, hs1_reg, hs1_low, hs1_cap, hs1_mem⟩
  set sc1 := slot4Consume (4 * g + 1) (active.drop p0)
  set low1 := if l = 0 then low0 ++ sc1.1.map (capTree 0) else low0
  set cap1 := if l = 0 then cap0 else cap0 ++ sc1.1.map (capTree l)
  have hs1_mem0 : ∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_LOW ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) →
      s1.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hrg =>
    (hs1_mem a ha hrg).trans (hs0_mem a ha hrg)
  have hs1_reg0 : ∀ r, r ∉ [.x6, .x7, .x10, .x13, .x14, .x16, .x28, .x29, .x30, .x31] → s1.getReg r = state.getReg r := fun r hr =>
    (hs1_reg r hr).trans (hs0_reg r hr)
  have h1l : low1.length ≤ prevLow.length + 2 := by
    have := slot4Consume_sibs_le1 (4 * g + 1) (active.drop p0)
    dsimp only [low1, sc1]; split_ifs <;> (try simp only [List.length_append, List.length_map]) <;> omega
  have h1c : cap1.length ≤ prevCap.length + 2 := by
    have := slot4Consume_sibs_le1 (4 * g + 1) (active.drop p0)
    dsimp only [cap1, sc1]; split_ifs <;> (try simp only [List.length_append, List.length_map]) <;> omega
  -- j = 2
  apply open_cap4_slot_step capTree l hl active hact_len g 2 hg (by decide) p1 hp1_2 low1 cap1
    (by omega) (by omega) s1 hs1_pc ((hs1_reg0 .x9 (by decide)).trans hx9) hs1_10
    ((hs1_reg0 .x15 (by decide)).trans hx15) hs1_16
    ((hs1_reg0 .x19 (by decide)).trans hx19) ((hs1_reg0 .x20 (by decide)).trans hx20)
    ((hs1_reg0 .x21 (by decide)).trans hx21) ((hs1_reg0 .x22 (by decide)).trans hx22)
    hs1_28 hs1_29 hs1_30 hs1_31
    (fun i hi hpi => (hs1_mem0 _ (by unfold OPEN_SCRATCH_IDX; omega) (Or.inl (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_LOW; omega))).trans (hidx i hi (by omega)))
    hact_lt (htrap_lift s1 hs1_mem0) hs1_low hs1_cap
  intro p2 s2 ⟨hp2_1, hp2_2, hrem2, hs2_pc, hs2_10, hs2_16, hs2_28, hs2_29, hs2_30, hs2_31, hs2_reg, hs2_low, hs2_cap, hs2_mem⟩
  set sc2 := slot4Consume (4 * g + 2) (active.drop p1)
  set low2 := if l = 0 then low1 ++ sc2.1.map (capTree 0) else low1
  set cap2 := if l = 0 then cap1 else cap1 ++ sc2.1.map (capTree l)
  have hs2_mem0 : ∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_LOW ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) →
      s2.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hrg =>
    (hs2_mem a ha hrg).trans (hs1_mem0 a ha hrg)
  have hs2_reg0 : ∀ r, r ∉ [.x6, .x7, .x10, .x13, .x14, .x16, .x28, .x29, .x30, .x31] → s2.getReg r = state.getReg r := fun r hr =>
    (hs2_reg r hr).trans (hs1_reg0 r hr)
  have h2l : low2.length ≤ prevLow.length + 3 := by
    have := slot4Consume_sibs_le1 (4 * g + 2) (active.drop p1)
    dsimp only [low2, sc2]; split_ifs <;> (try simp only [List.length_append, List.length_map]) <;> omega
  have h2c : cap2.length ≤ prevCap.length + 3 := by
    have := slot4Consume_sibs_le1 (4 * g + 2) (active.drop p1)
    dsimp only [cap2, sc2]; split_ifs <;> (try simp only [List.length_append, List.length_map]) <;> omega
  -- j = 3
  apply open_cap4_slot_step capTree l hl active hact_len g 3 hg (by decide) p2 hp2_2 low2 cap2
    (by omega) (by omega) s2 hs2_pc ((hs2_reg0 .x9 (by decide)).trans hx9) hs2_10
    ((hs2_reg0 .x15 (by decide)).trans hx15) hs2_16
    ((hs2_reg0 .x19 (by decide)).trans hx19) ((hs2_reg0 .x20 (by decide)).trans hx20)
    ((hs2_reg0 .x21 (by decide)).trans hx21) ((hs2_reg0 .x22 (by decide)).trans hx22)
    hs2_28 hs2_29 hs2_30 hs2_31
    (fun i hi hpi => (hs2_mem0 _ (by unfold OPEN_SCRATCH_IDX; omega) (Or.inl (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_LOW; omega))).trans (hidx i hi (by omega)))
    hact_lt (htrap_lift s2 hs2_mem0) hs2_low hs2_cap
  intro p3 s3 ⟨hp3_1, hp3_2, hrem3, hs3_pc, hs3_10, _hs3_16, hs3_28, hs3_29, hs3_30, hs3_31, hs3_reg, hs3_low, hs3_cap, hs3_mem⟩
  set sc3 := slot4Consume (4 * g + 3) (active.drop p2)
  have hgrp_eq : group4Split g (active.drop pos) = (sc0.1 ++ sc1.1 ++ sc2.1 ++ sc3.1, sc3.2) := by
    unfold group4Split; dsimp only
    have h0 : slot4Consume (4 * g) (active.drop pos) = sc0 := rfl
    change sc0.2 = active.drop p0 at hrem0
    change sc1.2 = active.drop p1 at hrem1
    change sc2.2 = active.drop p2 at hrem2
    change sc3.2 = active.drop p3 at hrem3
    rw [h0, hrem0]
    have h1 : slot4Consume (4 * g + 1) (active.drop p0) = sc1 := rfl
    rw [h1, hrem1]
    have h2 : slot4Consume (4 * g + 2) (active.drop p1) = sc2 := rfl
    rw [h2, hrem2]
  have hlow3_eq : (if l = 0 then low2 ++ sc3.1.map (capTree 0) else low2) =
      (if l = 0 then prevLow ++ (sc0.1 ++ sc1.1 ++ sc2.1 ++ sc3.1).map (capTree 0) else prevLow) := by
    dsimp only [low2, low1, low0]
    split_ifs <;> simp [List.map_append, List.append_assoc]
  have hcap3_eq : (if l = 0 then cap2 else cap2 ++ sc3.1.map (capTree l)) =
      (if l = 0 then prevCap else prevCap ++ (sc0.1 ++ sc1.1 ++ sc2.1 ++ sc3.1).map (capTree l)) := by
    dsimp only [cap2, cap1, cap0]
    split_ifs <;> simp [List.map_append, List.append_assoc]
  refine openReachLe_mono (hcont p3 s3 ?_) le_rfl ?_
  · rw [hgrp_eq]; dsimp only
    rw [← hlow3_eq, ← hcap3_eq]
    refine ⟨by omega, hp3_2, hrem3, hs3_pc, hs3_10, hs3_28, hs3_29, hs3_30, hs3_31,
      fun r hr => (hs3_reg r hr).trans (hs2_reg0 r hr), hs3_low, hs3_cap,
      fun a ha hrg => (hs3_mem a ha hrg).trans (hs2_mem0 a ha hrg)⟩
  · intro e hp c3 hc3 c2 hc2 c1 hc1 c0 hc0
    simp only [charge_charge, Nat.zero_add]
    exact hp (c3 + c2 + c1 + c0) (by omega)

/-! ### 3. Group Loop (`235..282`, executing `octopus4Step`) -/

theorem open_cap4_group_loop {b : Nat} (capTree : Nat → Nat → Digest)
    (l : Nat) (hl : l < 4)
    (active : List Nat) (hact_len : active.length ≤ 2 ^ (8 - 2 * l))
    (hact_lt : ∀ u ∈ active, u < 2 ^ (8 - 2 * l))
    (pos outCnt : Nat) (hpos : pos ≤ active.length) (hout_le : outCnt ≤ pos)
    (prevParents : List Nat) (hprevP : prevParents.length = outCnt)
    (prevLow prevCap : List Digest)
    (hlow_bd : prevLow.length + 3 * (octopus4Step (active.drop pos)).1.length + 4 < LENGTH)
    (hcap_bd : prevCap.length + 3 * (octopus4Step (active.drop pos)).1.length + 4 < 1000)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 235))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE)
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 pos)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 outCnt)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 l)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (2 ^ (8 - 2 * l)))
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 active.length)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * prevLow.length))
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 prevLow.length)
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * prevCap.length))
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 prevCap.length)
    (hdoneP : ∀ i (hi : i < outCnt),
      state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (prevParents[i]'(by omega)))
    (hidx : ∀ i (hi : i < active.length), pos ≤ i →
      state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active[i])
    (htrap : ∀ u < 2 ^ (8 - 2 * l),
      readBuffer state (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) u) 32 = capTree l u)
    (hlow : ∀ s (hs : s < prevLow.length), readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = prevLow[s])
    (hcap : ∀ s (hs : s < prevCap.length), readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = prevCap[s])
    {P : Execution → Prop}
    (hcont : ∀ s',
      let (ps, ss) := octopus4Step (active.drop pos)
      let allP := prevParents ++ ps
      let prevLow' := if l = 0 then prevLow ++ ss.map (capTree 0) else prevLow
      let prevCap' := if l = 0 then prevCap else prevCap ++ ss.map (capTree l)
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 283) ∧
      s'.getReg .x11 = BitVec.ofNat 64 allP.length ∧
      s'.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * prevLow'.length) ∧
      s'.getReg .x29 = BitVec.ofNat 64 prevLow'.length ∧
      s'.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * prevCap'.length) ∧
      s'.getReg .x31 = BitVec.ofNat 64 prevCap'.length ∧
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] → s'.getReg r = state.getReg r) ∧
      (∀ i (hi : i < allP.length), s'.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 allP[i]) ∧
      (∀ s (hs : s < prevLow'.length), readBuffer s' (OPEN_SCRATCH_LOW + 32 * s) 32 = prevLow'[s]) ∧
      (∀ s (hs : s < prevCap'.length), readBuffer s' (OPEN_SCRATCH_CAP + 32 * s) 32 = prevCap'[s]) ∧
      (∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_IDX ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      OpenReachLe b s' (fun e => ∀ cy, cy ≤ 108 * ps.length + 1 → P (e.charge cy 0))) :
    OpenReachLe (108 * (octopus4Step (active.drop pos)).1.length + 1 + b) state P := by
  have hM := o_mem_eq; have hL := o_len_eq
  have hpow_le : 2 ^ (8 - 2 * l) ≤ 256 := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  suffices hgen : ∀ n pos outCnt prevParents prevLow prevCap state,
      active.length - pos ≤ n → pos ≤ active.length → outCnt ≤ pos →
      (hprevP : prevParents.length = outCnt) →
      prevLow.length + 3 * (octopus4Step (active.drop pos)).1.length + 4 < LENGTH →
      prevCap.length + 3 * (octopus4Step (active.drop pos)).1.length + 4 < 1000 →
      state.pc = BitVec.ofNat 64 (0x1000 + 4 * 235) →
      state.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE →
      state.getReg .x10 = BitVec.ofNat 64 pos →
      state.getReg .x11 = BitVec.ofNat 64 outCnt →
      state.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX →
      state.getReg .x20 = BitVec.ofNat 64 l →
      state.getReg .x21 = BitVec.ofNat 64 (2 ^ (8 - 2 * l)) →
      state.getReg .x22 = BitVec.ofNat 64 active.length →
      state.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * prevLow.length) →
      state.getReg .x29 = BitVec.ofNat 64 prevLow.length →
      state.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * prevCap.length) →
      state.getReg .x31 = BitVec.ofNat 64 prevCap.length →
      (∀ i (hi : i < outCnt), state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (prevParents[i]'(by omega))) →
      (∀ i (hi : i < active.length), pos ≤ i → state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active[i]) →
      (∀ u < 2 ^ (8 - 2 * l), readBuffer state (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) u) 32 = capTree l u) →
      (∀ s (hs : s < prevLow.length), readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = prevLow[s]) →
      (∀ s (hs : s < prevCap.length), readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = prevCap[s]) →
      ∀ {P : Execution → Prop},
      (∀ s',
        let (ps, ss) := octopus4Step (active.drop pos)
        let allP := prevParents ++ ps
        let prevLow' := if l = 0 then prevLow ++ ss.map (capTree 0) else prevLow
        let prevCap' := if l = 0 then prevCap else prevCap ++ ss.map (capTree l)
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 283) ∧
        s'.getReg .x11 = BitVec.ofNat 64 allP.length ∧
        s'.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * prevLow'.length) ∧
        s'.getReg .x29 = BitVec.ofNat 64 prevLow'.length ∧
        s'.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * prevCap'.length) ∧
        s'.getReg .x31 = BitVec.ofNat 64 prevCap'.length ∧
        (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] → s'.getReg r = state.getReg r) ∧
        (∀ i (hi : i < allP.length), s'.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 allP[i]) ∧
        (∀ s (hs : s < prevLow'.length), readBuffer s' (OPEN_SCRATCH_LOW + 32 * s) 32 = prevLow'[s]) ∧
        (∀ s (hs : s < prevCap'.length), readBuffer s' (OPEN_SCRATCH_CAP + 32 * s) 32 = prevCap'[s]) ∧
        (∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_IDX ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) →
          s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
        OpenReachLe b s' (fun e => ∀ cy, cy ≤ 108 * ps.length + 1 → P (e.charge cy 0))) →
      OpenReachLe (108 * (octopus4Step (active.drop pos)).1.length + 1 + b) state P by
    exact hgen (active.length - pos) pos outCnt prevParents prevLow prevCap state (le_refl _) hpos hout_le
      hprevP hlow_bd hcap_bd hpc hx9 hx10 hx11 hx19 hx20 hx21 hx22 hx28 hx29 hx30 hx31
      hdoneP hidx htrap hlow hcap hcont
  intro n
  -- Helper for exiting when pos = active.length (reused in both zero and succ)
  have hexit : ∀ pos outCnt prevParents prevLow prevCap state,
      pos = active.length → (hprevP' : prevParents.length = outCnt) →
      state.pc = BitVec.ofNat 64 (0x1000 + 4 * 235) →
      state.getReg .x10 = BitVec.ofNat 64 pos →
      state.getReg .x11 = BitVec.ofNat 64 outCnt →
      state.getReg .x22 = BitVec.ofNat 64 active.length →
      state.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * prevLow.length) →
      state.getReg .x29 = BitVec.ofNat 64 prevLow.length →
      state.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * prevCap.length) →
      state.getReg .x31 = BitVec.ofNat 64 prevCap.length →
      (∀ i (hi : i < outCnt), state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (prevParents[i]'(by omega))) →
      (∀ s (hs : s < prevLow.length), readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = prevLow[s]) →
      (∀ s (hs : s < prevCap.length), readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = prevCap[s]) →
      ∀ {P : Execution → Prop},
      (∀ s',
        let (ps, ss) := octopus4Step (active.drop pos)
        let allP := prevParents ++ ps
        let prevLow' := if l = 0 then prevLow ++ ss.map (capTree 0) else prevLow
        let prevCap' := if l = 0 then prevCap else prevCap ++ ss.map (capTree l)
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 283) ∧
        s'.getReg .x11 = BitVec.ofNat 64 allP.length ∧
        s'.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * prevLow'.length) ∧
        s'.getReg .x29 = BitVec.ofNat 64 prevLow'.length ∧
        s'.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * prevCap'.length) ∧
        s'.getReg .x31 = BitVec.ofNat 64 prevCap'.length ∧
        (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] → s'.getReg r = state.getReg r) ∧
        (∀ i (hi : i < allP.length), s'.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 allP[i]) ∧
        (∀ s (hs : s < prevLow'.length), readBuffer s' (OPEN_SCRATCH_LOW + 32 * s) 32 = prevLow'[s]) ∧
        (∀ s (hs : s < prevCap'.length), readBuffer s' (OPEN_SCRATCH_CAP + 32 * s) 32 = prevCap'[s]) ∧
        (∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_IDX ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) →
          s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
        OpenReachLe b s' (fun e => ∀ cy, cy ≤ 108 * ps.length + 1 → P (e.charge cy 0))) →
      OpenReachLe (108 * (octopus4Step (active.drop pos)).1.length + 1 + b) state P := by
    intro pos outCnt prevParents prevLow prevCap state hpeq hprevP hpc hx10 hx11 hx22 hx28 hx29 hx30 hx31
      hdoneP hlow hcap P hcont
    have hnil : active.drop pos = [] := List.drop_eq_nil_of_le (by omega)
    let sBr := execInstrBr state (.BGEU .x10 .x22 0xc0#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 283) := by
      have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 active.length) = false :=
        o_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx10, hx22, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0xc0#13 = BitVec.ofNat 64 192 by decide, o_ofNat_add]
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r =>
      getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a =>
      getMem_execInstrBr_of_no_write state _ a rfl
    rw [hnil]; simp only [octopus4Step, List.length_nil, Nat.mul_zero, Nat.zero_add]
    apply openReachLe_single (.BGEU .x10 .x22 0xc0#13) (by decide) od_235 (by simp) state hpc rfl
    refine openReachLe_mono (hcont sBr ?_) le_rfl ?_
    · rw [hnil]; simp only [octopus4Step, List.map_nil, List.append_nil, ite_self]
      exact ⟨hBr_pc, by rw [hBr_reg, hx11, hprevP], (hBr_reg .x28).trans hx28, (hBr_reg .x29).trans hx29,
        (hBr_reg .x30).trans hx30, (hBr_reg .x31).trans hx31, fun r _ => hBr_reg r,
        fun i hi => (hBr_mem _).trans (hdoneP i (by omega)),
        fun s hs => (read_digest_congr sBr state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hBr_mem _)).trans (hlow s hs),
        fun s hs => (read_digest_congr sBr state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hBr_mem _)).trans (hcap s hs),
        fun a _ _ => hBr_mem _⟩
    · intro e hp
      simp only [hnil, octopus4Step, List.length_nil, Nat.mul_zero, Nat.zero_add, instructionCycles] at hp ⊢
      exact hp 1 (le_refl _)
  induction n with
  | zero =>
    intro pos outCnt prevParents prevLow prevCap state hrem hpos _ hprevP _ _ hpc _ hx10 hx11
      _ _ _ hx22 hx28 hx29 hx30 hx31 hdoneP _ _ hlow hcap P hcont
    exact hexit pos outCnt prevParents prevLow prevCap state (by omega) hprevP hpc hx10 hx11 hx22
      hx28 hx29 hx30 hx31 hdoneP hlow hcap hcont
  | succ n' ih =>
    intro pos outCnt prevParents prevLow prevCap state hrem hpos hout_le hprevP hlow_bd hcap_bd
      hpc hx9 hx10 hx11 hx19 hx20 hx21 hx22 hx28 hx29 hx30 hx31 hdoneP hidx htrap hlow hcap P hcont
    by_cases hlt : pos < active.length
    · let u := active[pos]'hlt
      let g := u / 4
      have hu_lt : u < 2 ^ (8 - 2 * l) := hact_lt _ (List.getElem_mem hlt)
      have hg_lt : g < 2 ^ (6 - 2 * l) := by
        have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> omega
      have hdrop_pos : active.drop pos = u :: active.drop (pos + 1) := List.drop_eq_getElem_cons hlt
      have hoct_eq : octopus4Step (active.drop pos) =
          (g :: (octopus4Step (group4Split g (active.drop pos)).2).1,
           (group4Split g (active.drop pos)).1 ++ (octopus4Step (group4Split g (active.drop pos)).2).2) := by
        rw [hdrop_pos]; exact octopus4Step_cons u (active.drop (pos + 1))
      have hps_len : (octopus4Step (active.drop pos)).1.length =
          (octopus4Step (group4Split g (active.drop pos)).2).1.length + 1 := by
        rw [hoct_eq]; simp
      have hrem_lt : (group4Split g (active.drop pos)).2.length < (active.drop pos).length := by
        rw [hdrop_pos]; exact group4Split_lt u (active.drop (pos + 1))
      have hgsibs_le3 : (group4Split g (active.drop pos)).1.length ≤ 3 := by
        have heu := group4Split_euler g (active.drop pos); omega
      let sBr := execInstrBr state (.BGEU .x10 .x22 0xc0#13)
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 236) := by
        have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 active.length) = true :=
          o_ult_of_lt (by omega) (by omega) hlt
        simp only [sBr, execInstrBr, hx10, hx22, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
      have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r =>
        getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
      have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a =>
        getMem_execInstrBr_of_no_write state _ a rfl
      let sG := openCap4GrpBlock.foldl execInstrBr sBr
      have hG_pc : sG.pc = BitVec.ofNat 64 (0x1000 + 4 * 242) := by
        rw [pc_foldl_linear openCap4GrpBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
      have hG_mem : ∀ a, sG.getMem a = state.getMem a := fun a =>
        (foldl_execInstrBr_getMem_outside_sd .x0 [] openCap4GrpBlock sBr a (by decide) (by simp)).trans (hBr_mem a)
      have hG_reg : ∀ r, r ∉ [.x6, .x12, .x15, .x16] → sG.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved openCap4GrpBlock sBr r
          (reg_not_in_block openCap4GrpBlock [.x6, .x12, .x15, .x16] (by decide) r hr)).trans (hBr_reg r)
      have hG_val : ∀ (i : Nat) (hi : i < openCap4GrpBlock.length),
          memoryArgumentsValid ((openCap4GrpBlock.take i).foldl execInstrBr sBr) openCap4GrpBlock[i] = true := by
        intro i hi
        simp only [openCap4GrpBlock, List.length_cons, List.length_nil] at hi
        interval_cases i
        · rfl
        · rfl
        · simp only [openCap4GrpBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hBr_reg, hx10, hx19, o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
          rw [show OPEN_SCRATCH_IDX + pos * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * pos by omega]
          exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega)
        · rfl
        · rfl
        · rfl
      have hG_x12 : sG.getReg .x12 = BitVec.ofNat 64 g := by
        simp only [sG, openCap4GrpBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBr_reg, hx10, hx19, hBr_mem, o_sh3, o_sh2, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
        rw [show OPEN_SCRATCH_IDX + pos * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * pos by omega,
            hidx pos hlt (le_refl _), o_ofNat_shr u 2 (by omega)]; rfl
      have hG_x15 : sG.getReg .x15 = BitVec.ofNat 64 (4 * g) := by
        simp only [sG, openCap4GrpBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBr_reg, hx10, hx19, hBr_mem, o_sh3, o_sh2, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
        rw [show OPEN_SCRATCH_IDX + pos * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * pos by omega,
            hidx pos hlt (le_refl _), o_ofNat_shr u 2 (by omega), o_ofNat_shl]
        congr 1; change (u / 4) * 4 = 4 * (u / 4); omega
      have hG_x16 : sG.getReg .x16 = BitVec.ofNat 64 0 := by
        simp only [sG, openCap4GrpBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
      rw [show 108 * (octopus4Step (active.drop pos)).1.length + 1 + b =
          1 + (openCap4GrpBlock.length + (96 + (openCap4PushBlock.length + (1 +
            (108 * (octopus4Step (group4Split g (active.drop pos)).2).1.length + 1 + b))))) by
        rw [hps_len]; change _ = 1 + (6 + (96 + (4 + (1 + _)))); omega]
      apply openReachLe_single (.BGEU .x10 .x22 0xc0#13) (by decide) od_235 (by simp) state hpc rfl
      apply openReachLe_linear openCap4GrpBlock ob_cap4_grp (by decide) (by decide) sBr hBr_pc hG_val
      apply open_cap4_four_slots capTree l hl active hact_len g hg_lt pos hpos prevLow prevCap
        (by rw [hps_len] at hlow_bd; omega) (by rw [hps_len] at hcap_bd; omega)
        sG hG_pc ((hG_reg .x9 (by decide)).trans hx9) ((hG_reg .x10 (by decide)).trans hx10)
        hG_x15 hG_x16 ((hG_reg .x19 (by decide)).trans hx19) ((hG_reg .x20 (by decide)).trans hx20)
        ((hG_reg .x21 (by decide)).trans hx21) ((hG_reg .x22 (by decide)).trans hx22)
        ((hG_reg .x28 (by decide)).trans hx28) ((hG_reg .x29 (by decide)).trans hx29)
        ((hG_reg .x30 (by decide)).trans hx30) ((hG_reg .x31 (by decide)).trans hx31)
        (fun i hi hpi => (hG_mem _).trans (hidx i hi hpi)) hact_lt
        (fun v hv => (read_digest_congr sG state _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => hG_mem _)).trans (htrap v hv))
        (fun s hs => (read_digest_congr sG state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hG_mem _)).trans (hlow s hs))
        (fun s hs => (read_digest_congr sG state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hG_mem _)).trans (hcap s hs))
      intro pos' sF; dsimp only; intro ⟨hpos_le', hpos'_len, hremF, hsF_pc, hsF_10, hsF_28, hsF_29, hsF_30, hsF_31, hsF_reg, hsF_low, hsF_cap, hsF_mem⟩
      change (group4Split g (active.drop pos)).2 = active.drop pos' at hremF
      -- Note pos < pos' (from hrem_lt + hremF)!
      have hpos_lt' : pos < pos' := by
        rw [hremF, List.length_drop, List.length_drop] at hrem_lt; omega
      have hsF_x11 : sF.getReg .x11 = BitVec.ofNat 64 outCnt := (hsF_reg .x11 (by decide)).trans ((hG_reg .x11 (by decide)).trans hx11)
      have hsF_x12 : sF.getReg .x12 = BitVec.ofNat 64 g := (hsF_reg .x12 (by decide)).trans hG_x12
      have hsF_x19 : sF.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX := (hsF_reg .x19 (by decide)).trans ((hG_reg .x19 (by decide)).trans hx19)
      -- Push parent g (`278..281`) + JAL back (`282 -> 235`)
      let sP := openCap4PushBlock.foldl execInstrBr sF
      let sJ := execInstrBr sP (.JAL .x0 0x1fff44#21)
      have hP_val : ∀ (i : Nat) (hi : i < openCap4PushBlock.length),
          memoryArgumentsValid ((openCap4PushBlock.take i).foldl execInstrBr sF) openCap4PushBlock[i] = true := by
        intro i hi
        simp only [openCap4PushBlock, List.length_cons, List.length_nil] at hi
        interval_cases i
        · rfl
        · rfl
        · simp only [openCap4PushBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hsF_x11, hsF_x19, o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
          rw [show OPEN_SCRATCH_IDX + outCnt * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * outCnt by omega]
          exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega)
        · rfl
      have hP_pc : sP.pc = BitVec.ofNat 64 (0x1000 + 4 * 282) := by
        rw [pc_foldl_linear openCap4PushBlock sF (by decide), hsF_pc, ← BitVec.ofNat_add]; rfl
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 235) := by
        simp only [sJ, execInstrBr, setPC_pc, hP_pc]
        rw [o_se21_neg 188 (by decide) (by decide),
            show (0x1000 + 4 * 282 : Nat) = (0x1000 + 4 * 235) + 188 by decide, o_add_neg _ 188 (by decide)]
      have hP_reg : ∀ r, r ∉ [.x6, .x11] → sP.getReg r = sF.getReg r := fun r hr =>
        foldl_execInstrBr_getReg_preserved openCap4PushBlock sF r
          (reg_not_in_block openCap4PushBlock [.x6, .x11] (by decide) r hr)
      have hJ_x11 : sJ.getReg .x11 = BitVec.ofNat 64 (outCnt + 1) := by
        rw [o_getReg_jal_x0]
        simp only [sP, openCap4PushBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hsF_x11, o_se12_1, o_ofNat_add]
      have hJ_mem : ∀ a, sJ.getMem a = (sF.setMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * outCnt)) (BitVec.ofNat 64 g)).getMem a := fun a => by
        rw [getMem_execInstrBr_of_no_write sP _ a rfl]
        simp only [sP, openCap4PushBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hsF_x11, hsF_x12, hsF_x19, o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
        rw [show OPEN_SCRATCH_IDX + outCnt * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * outCnt by omega]
        exact o_setMem_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem]) _ _ a
      have hJ_reg_pres : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] → sJ.getReg r = state.getReg r := fun r hr => by
        rw [o_getReg_jal_x0, hP_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl <;> simp at hr)]
        rw [hsF_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hr)]
        exact hG_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl <;> simp at hr)
      have hJ_mem_safe : ∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_IDX ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) →
          sJ.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hrg => by
        rw [hJ_mem, MachineState.getMem_setMem_ne (o_bv64_ne ha (by unfold OPEN_SCRATCH_IDX; omega)
          (by rcases hrg with h1 | ⟨h1, _⟩; omega; unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_5BIT at *; omega))]
        exact (hsF_mem a ha (by rcases hrg with h1 | h2; exact Or.inl (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_LOW at *; omega); exact Or.inr h2)).trans (hG_mem _)
      set lowF := if l = 0 then prevLow ++ (group4Split g (active.drop pos)).1.map (capTree 0) else prevLow
      set capF := if l = 0 then prevCap else prevCap ++ (group4Split g (active.drop pos)).1.map (capTree l)
      have hlowF_bd : lowF.length + 3 * (octopus4Step (active.drop pos')).1.length + 4 < LENGTH := by
        rw [← hremF]
        have hlen : lowF.length ≤ prevLow.length + 3 := by
          dsimp only [lowF]; split_ifs <;> (try simp only [List.length_append, List.length_map]) <;> omega
        rw [hps_len] at hlow_bd; omega
      have hcapF_bd : capF.length + 3 * (octopus4Step (active.drop pos')).1.length + 4 < 1000 := by
        rw [← hremF]
        have hlen : capF.length ≤ prevCap.length + 3 := by
          dsimp only [capF]; split_ifs <;> (try simp only [List.length_append, List.length_map]) <;> omega
        rw [hps_len] at hcap_bd; omega
      apply openReachLe_linear openCap4PushBlock ob_cap4_push (by decide) (by decide) sF hsF_pc hP_val
      apply openReachLe_single (.JAL .x0 0x1fff44#21) (by decide) od_282 (by simp) sP hP_pc rfl
      rw [hremF]
      refine openReachLe_mono (ih pos' (outCnt + 1) (prevParents ++ [g]) lowF capF sJ
        (by omega) hpos'_len (by omega) (by simp [hprevP]) hlowF_bd hcapF_bd
        hJ_pc ((hJ_reg_pres .x9 (by decide)).trans hx9)
        (by rw [o_getReg_jal_x0, hP_reg .x10 (by decide), hsF_10]) hJ_x11
        ((hJ_reg_pres .x19 (by decide)).trans hx19) ((hJ_reg_pres .x20 (by decide)).trans hx20)
        ((hJ_reg_pres .x21 (by decide)).trans hx21) ((hJ_reg_pres .x22 (by decide)).trans hx22)
        (by rw [o_getReg_jal_x0, hP_reg .x28 (by decide), hsF_28])
        (by rw [o_getReg_jal_x0, hP_reg .x29 (by decide), hsF_29])
        (by rw [o_getReg_jal_x0, hP_reg .x30 (by decide), hsF_30])
        (by rw [o_getReg_jal_x0, hP_reg .x31 (by decide), hsF_31])
        (fun i hi => by
          by_cases hie : i = outCnt
          · rcases hie with rfl
            rw [hJ_mem, MachineState.getMem_setMem_eq]
            have hge : (prevParents ++ [g])[prevParents.length]'(by simp) = g := by
              rw [List.getElem_append_right (le_refl _)]; simp
            have hge' : (prevParents ++ [g])[i]'(by simp [hprevP]) = g := by
              simp [hprevP]
            rw [hge']
          · rw [hJ_mem, MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega) (by omega))]
            rw [hsF_mem _ (by unfold OPEN_SCRATCH_IDX; omega) (Or.inl (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_LOW; omega)), hG_mem]
            rw [List.getElem_append_left (by omega)]
            exact hdoneP i (by omega))
        (fun i hi hpi => by
          rw [hJ_mem, MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega) (by omega))]
          rw [hsF_mem _ (by unfold OPEN_SCRATCH_IDX; omega) (Or.inl (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_LOW; omega)), hG_mem]
          exact hidx i hi (by omega))
        (fun v hv => by
          have hsl : heapSlot (CAP_START + 2 * l) v < 2 * LENGTH := by
            unfold heapSlot
            have : 2 ^ (DEPTH - (CAP_START + 2 * l)) ≤ 2 ^ 24 :=
              Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by rw [o_depth_eq, o_cap_eq]; omega)
            have hpe : DEPTH - (CAP_START + 2 * l) = 8 - 2 * l := by rw [o_depth_eq, o_cap_eq]; omega
            rw [hpe] at *; omega
          rw [read_digest_congr sJ state _ (by unfold OPEN_TRAP_BASE; omega) (fun k hk =>
            hJ_mem_safe _ (by unfold OPEN_TRAP_BASE; omega) (Or.inl (by unfold OPEN_TRAP_BASE OPEN_SCRATCH_IDX; omega)))]
          exact htrap v hv)
        (fun s hs => by
          rw [read_digest_congr sJ sF _ (by unfold OPEN_SCRATCH_LOW; omega) (fun k hk => by
            rw [hJ_mem, MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SCRATCH_LOW; omega)
              (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_LOW; omega))])]
          exact hsF_low s hs)
        (fun s hs => by
          rw [read_digest_congr sJ sF _ (by unfold OPEN_SCRATCH_CAP; omega) (fun k hk => by
            rw [hJ_mem, MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SCRATCH_CAP; omega)
              (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_CAP; omega))])]
          exact hsF_cap s hs)
        (fun s' => by
          dsimp only
          rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
          have hallP_eq : prevParents ++ [g] ++ (octopus4Step (active.drop pos')).1 =
              prevParents ++ (octopus4Step (active.drop pos)).1 := by
            rw [hoct_eq, hremF]; simp [List.append_assoc]
          have hlow_all : (if l = 0 then lowF ++ (octopus4Step (active.drop pos')).2.map (capTree 0) else lowF) =
              (if l = 0 then prevLow ++ (octopus4Step (active.drop pos)).2.map (capTree 0) else prevLow) := by
            rw [hoct_eq, hremF]; dsimp only [lowF]; split_ifs <;> simp [List.map_append, List.append_assoc]
          have hcap_all : (if l = 0 then capF else capF ++ (octopus4Step (active.drop pos')).2.map (capTree l)) =
              (if l = 0 then prevCap else prevCap ++ (octopus4Step (active.drop pos)).2.map (capTree l)) := by
            rw [hoct_eq, hremF]; dsimp only [capF]; split_ifs <;> simp [List.map_append, List.append_assoc]
          refine openReachLe_mono (hcont s' ?_) le_rfl ?_
          · rw [← hallP_eq, ← hlow_all, ← hcap_all]
            exact ⟨h1, h2, h3, h4, h5, h6,
              fun r hr => (h7 r hr).trans (hJ_reg_pres r hr), h8, h9, h10,
              fun a ha hrg => (h11 a ha hrg).trans (hJ_mem_safe a ha hrg)⟩
          · intro e hp cyR hcyR
            refine fun cyF hcyF => ?_
            have hc1 : blockCycles openCap4GrpBlock = 6 := rfl
            have hc2 : blockCycles openCap4PushBlock = 4 := rfl
            simp only [charge_charge, hc1, hc2, instructionCycles, Nat.zero_add]
            exact hp (cyR + 1 + 4 + cyF + 6 + 1) (by rw [hps_len, hremF]; omega)))
        le_rfl (fun e hp => hp)
    · exact hexit pos outCnt prevParents prevLow prevCap state (by omega) hprevP hpc hx10 hx11 hx22
        hx28 hx29 hx30 hx31 hdoneP hlow hcap hcont

/-! ### 4. Single Cap Level (`231..286`, `l < 4`) and Full Cap4 Phase (`230..286 → Phase 3`) -/

theorem open_cap4_level_step {b : Nat} (capTree : Nat → Nat → Digest)
    (active0 : List Nat) (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (l : Nat) (hl : l < 4)
    (prevLow prevCap : List Digest)
    (hlow_bd : prevLow.length + 3 * (active4At active0 (l + 1)).length + 4 < LENGTH)
    (hcap_bd : prevCap.length + 3 * (active4At active0 (l + 1)).length + 4 < 1000)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 231))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 l)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (2 ^ (8 - 2 * l)))
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 (active4At active0 l).length)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * prevLow.length))
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 prevLow.length)
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * prevCap.length))
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 prevCap.length)
    (hidx : ∀ i (hi : i < (active4At active0 l).length),
      state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (active4At active0 l)[i])
    (htrap : ∀ l' < 4, ∀ u < 2 ^ (8 - 2 * l'),
      readBuffer state (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l') u) 32 = capTree l' u)
    (hlow : ∀ s (hs : s < prevLow.length), readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = prevLow[s])
    (hcap : ∀ s (hs : s < prevCap.length), readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = prevCap[s])
    {P : Execution → Prop}
    (hcont : ∀ s',
      let prevLow' := if l = 0 then prevLow ++ (sibs4At active0 0).map (capTree 0) else prevLow
      let prevCap' := if l = 0 then prevCap else prevCap ++ (sibs4At active0 l).map (capTree l)
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 231) ∧
      s'.getReg .x20 = BitVec.ofNat 64 (l + 1) ∧
      s'.getReg .x21 = BitVec.ofNat 64 (2 ^ (8 - 2 * (l + 1))) ∧
      s'.getReg .x22 = BitVec.ofNat 64 (active4At active0 (l + 1)).length ∧
      s'.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * prevLow'.length) ∧
      s'.getReg .x29 = BitVec.ofNat 64 prevLow'.length ∧
      s'.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * prevCap'.length) ∧
      s'.getReg .x31 = BitVec.ofNat 64 prevCap'.length ∧
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20, .x21, .x22, .x28, .x29, .x30, .x31] → s'.getReg r = state.getReg r) ∧
      (∀ i (hi : i < (active4At active0 (l + 1)).length),
        s'.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (active4At active0 (l + 1))[i]) ∧
      (∀ s (hs : s < prevLow'.length), readBuffer s' (OPEN_SCRATCH_LOW + 32 * s) 32 = prevLow'[s]) ∧
      (∀ s (hs : s < prevCap'.length), readBuffer s' (OPEN_SCRATCH_CAP + 32 * s) 32 = prevCap'[s]) ∧
      (∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_IDX ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      OpenReachLe b s' (fun e => ∀ cy, cy ≤ 108 * (active4At active0 (l + 1)).length + 9 → P (e.charge cy 0))) :
    OpenReachLe (108 * (active4At active0 (l + 1)).length + 9 + b) state P := by
  have hM := o_mem_eq; have hL := o_len_eq
  have hact_len := active4At_length_le_pow hsort hlt l (by omega)
  have hact_lt := active4At_lt hlt l (by omega)
  let s1 := execInstrBr state (.ADDI .x6 .x0 4#12)
  let s2 := execInstrBr s1 (.BGEU .x20 .x6 0x1e3c#13)
  let s3 := openPhase2LevelStartBlock.foldl execInstrBr s2
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 232) := by
    simp only [s1, execInstrBr, setPC_pc, hpc, pc_add_4]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 4 := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_4, BitVec.zero_add]
  have hs1_reg : ∀ r, r ≠ .x6 → s1.getReg r = state.getReg r := fun r hr =>
    getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg, hr.symm])
  have hs1_mem : ∀ a, s1.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 233) := by
    have hult : BitVec.ult (BitVec.ofNat 64 l) (BitVec.ofNat 64 4) = true := o_ult_of_lt (by omega) (by decide) hl
    simp only [s2, execInstrBr, hs1_reg .x20 (by decide), hx20, hs1_x6, hs1_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
  have hs2_mem : ∀ a, s2.getMem a = state.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write s1 _ a rfl).trans (hs1_mem a)
  have hs2_reg : ∀ r, r ≠ .x6 → s2.getReg r = state.getReg r := fun r hr =>
    (getReg_execInstrBr_of_ne s1 _ r (by simp [instrDestReg])).trans (hs1_reg r hr)
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 235) := by
    rw [pc_foldl_linear openPhase2LevelStartBlock s2 (by decide), hs2_pc, ← BitVec.ofNat_add]; rfl
  have hs3_mem : ∀ a, s3.getMem a = state.getMem a := fun a =>
    (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase2LevelStartBlock s2 a (by decide) (by simp)).trans (hs2_mem a)
  have hs3_reg : ∀ r, r ∉ [.x6, .x10, .x11] → s3.getReg r = state.getReg r := fun r hr =>
    (foldl_execInstrBr_getReg_preserved openPhase2LevelStartBlock s2 r
      (reg_not_in_block openPhase2LevelStartBlock [.x10, .x11] (by decide) r
        (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl <;> simp at hr))).trans
      (hs2_reg r (by intro h; subst h; simp at hr))
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 0 := by
    simp only [s3, openPhase2LevelStartBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
  have hs3_x11 : s3.getReg .x11 = BitVec.ofNat 64 0 := by
    simp only [s3, openPhase2LevelStartBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
  rw [show 108 * (active4At active0 (l + 1)).length + 9 + b =
      1 + (1 + (openPhase2LevelStartBlock.length + (108 * (octopus4Step ((active4At active0 l).drop 0)).1.length + 1 +
        (openCap4EndLvlBlock.length + (1 + b))))) by
    change _ = 1 + (1 + (2 + (108 * (active4At active0 (l + 1)).length + 1 + (3 + (1 + b))))); omega]
  apply openReachLe_single (.ADDI .x6 .x0 4#12) (by decide) od_231 (by simp) state hpc rfl
  apply openReachLe_single (.BGEU .x20 .x6 0x1e3c#13) (by decide) od_232 (by simp) s1 hs1_pc rfl
  apply openReachLe_linear openPhase2LevelStartBlock ob_cap4_lvl (by decide) (by decide) s2 hs2_pc
    (fun i hi => by simp only [openPhase2LevelStartBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply open_cap4_group_loop capTree l hl (active4At active0 l) hact_len hact_lt 0 0 (Nat.zero_le _) (le_refl _)
    [] rfl prevLow prevCap hlow_bd hcap_bd
    s3 hs3_pc ((hs3_reg .x9 (by decide)).trans hx9) hs3_x10 hs3_x11
    ((hs3_reg .x19 (by decide)).trans hx19) ((hs3_reg .x20 (by decide)).trans hx20)
    ((hs3_reg .x21 (by decide)).trans hx21) ((hs3_reg .x22 (by decide)).trans hx22)
    ((hs3_reg .x28 (by decide)).trans hx28) ((hs3_reg .x29 (by decide)).trans hx29)
    ((hs3_reg .x30 (by decide)).trans hx30) ((hs3_reg .x31 (by decide)).trans hx31)
    (fun _ hi => by omega) (fun i hi _ => (hs3_mem _).trans (hidx i hi))
    (fun u hu => (read_digest_congr s3 state _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => hs3_mem _)).trans (htrap l hl u hu))
    (fun s hs => (read_digest_congr s3 state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hs3_mem _)).trans (hlow s hs))
    (fun s hs => (read_digest_congr s3 state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hs3_mem _)).trans (hcap s hs))
  intro s4; dsimp only; intro ⟨hs4_pc, hs4_11, hs4_28, hs4_29, hs4_30, hs4_31, hs4_reg, hs4_idx, hs4_low, hs4_cap, hs4_mem⟩
  let s5 := openCap4EndLvlBlock.foldl execInstrBr s4
  let s6 := execInstrBr s5 (.JAL .x0 0x1fff24#21)
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 286) := by
    rw [pc_foldl_linear openCap4EndLvlBlock s4 (by decide), hs4_pc, ← BitVec.ofNat_add]; rfl
  have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 231) := by
    simp only [s6, execInstrBr, setPC_pc, hs5_pc]
    rw [o_se21_neg 220 (by decide) (by decide),
        show (0x1000 + 4 * 286 : Nat) = (0x1000 + 4 * 231) + 220 by decide, o_add_neg _ 220 (by decide)]
  have hs6_mem : ∀ a, s6.getMem a = s4.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write s5 _ a rfl).trans
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openCap4EndLvlBlock s4 a (by decide) (by simp))
  have hs5_reg : ∀ r, r ∉ [.x22, .x21, .x20] → s5.getReg r = s4.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved openCap4EndLvlBlock s4 r
      (reg_not_in_block openCap4EndLvlBlock [.x22, .x21, .x20] (by decide) r hr)
  have hs6_x20 : s6.getReg .x20 = BitVec.ofNat 64 (l + 1) := by
    rw [o_getReg_jal_x0]
    simp only [s5, openCap4EndLvlBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hs4_reg .x20 (by decide), hs3_reg .x20 (by decide), hx20, o_se12_1, o_ofNat_add]
  have hs6_x21 : s6.getReg .x21 = BitVec.ofNat 64 (2 ^ (8 - 2 * (l + 1))) := by
    rw [o_getReg_jal_x0]
    have hpow_bd : 2 ^ (8 - 2 * l) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    simp only [s5, openCap4EndLvlBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hs4_reg .x21 (by decide), hs3_reg .x21 (by decide), hx21, o_sh2, o_ofNat_shr _ 2 hpow_bd]
    have hdiv : 2 ^ (8 - 2 * l) / 2 ^ 2 = 2 ^ (8 - 2 * (l + 1)) := by
      have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    rw [hdiv]
  have hs6_x22 : s6.getReg .x22 = BitVec.ofNat 64 (active4At active0 (l + 1)).length := by
    rw [o_getReg_jal_x0]
    simp only [s5, openCap4EndLvlBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hs4_11,
      o_se12_0, o_bv64_add_zero, List.drop_zero, List.nil_append]
    rfl
  apply openReachLe_linear openCap4EndLvlBlock ob_cap4_endlvl (by decide) (by decide) s4 hs4_pc
    (fun i hi => by simp only [openCap4EndLvlBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply openReachLe_single (.JAL .x0 0x1fff24#21) (by decide) od_286 (by simp) s5 hs5_pc rfl
  refine openReachLe_mono (hcont s6 ?_) le_rfl ?_
  · simp only [List.drop_zero, List.nil_append] at hs4_28 hs4_29 hs4_30 hs4_31 hs4_idx hs4_low hs4_cap
    have hlow_reg28 : s6.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * (if l = 0 then prevLow ++ (sibs4At active0 0).map (capTree 0) else prevLow).length) := by
      rw [o_getReg_jal_x0, hs5_reg .x28 (by decide), hs4_28]
      by_cases hl0 : l = 0
      · subst hl0; rfl
      · simp only [hl0, ↓reduceIte]
    have hlow_reg29 : s6.getReg .x29 = BitVec.ofNat 64 (if l = 0 then prevLow ++ (sibs4At active0 0).map (capTree 0) else prevLow).length := by
      rw [o_getReg_jal_x0, hs5_reg .x29 (by decide), hs4_29]
      by_cases hl0 : l = 0
      · subst hl0; rfl
      · simp only [hl0, ↓reduceIte]
    have hcap_reg30 : s6.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * (if l = 0 then prevCap else prevCap ++ (sibs4At active0 l).map (capTree l)).length) := by
      rw [o_getReg_jal_x0, hs5_reg .x30 (by decide), hs4_30]; rfl
    have hcap_reg31 : s6.getReg .x31 = BitVec.ofNat 64 (if l = 0 then prevCap else prevCap ++ (sibs4At active0 l).map (capTree l)).length := by
      rw [o_getReg_jal_x0, hs5_reg .x31 (by decide), hs4_31]; rfl
    have hlow_buf : ∀ s (hs : s < (if l = 0 then prevLow ++ (sibs4At active0 0).map (capTree 0) else prevLow).length),
        readBuffer s6 (OPEN_SCRATCH_LOW + 32 * s) 32 = (if l = 0 then prevLow ++ (sibs4At active0 0).map (capTree 0) else prevLow)[s] := by
      intro s hs
      by_cases hl0 : l = 0
      · subst hl0
        simp only [↓reduceIte] at hs hs4_low ⊢
        exact (read_digest_congr s6 s4 _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hs6_mem _)).trans (hs4_low s hs)
      · simp only [hl0, ↓reduceIte] at hs hs4_low ⊢
        exact (read_digest_congr s6 s4 _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hs6_mem _)).trans (hs4_low s hs)
    have hcap_buf : ∀ s (hs : s < (if l = 0 then prevCap else prevCap ++ (sibs4At active0 l).map (capTree l)).length),
        readBuffer s6 (OPEN_SCRATCH_CAP + 32 * s) 32 = (if l = 0 then prevCap else prevCap ++ (sibs4At active0 l).map (capTree l))[s] := by
      intro s hs
      exact (read_digest_congr s6 s4 _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hs6_mem _)).trans (hs4_cap s hs)
    refine ⟨hs6_pc, hs6_x20, hs6_x21, hs6_x22,
      hlow_reg28, hlow_reg29, hcap_reg30, hcap_reg31,
      fun r hr => by
        rw [o_getReg_jal_x0, hs5_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr)]
        rw [hs4_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hr)]
        exact hs3_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr),
      fun i hi => (hs6_mem _).trans (hs4_idx i hi),
      hlow_buf, hcap_buf,
      fun a ha hrg => (hs6_mem _).trans ((hs4_mem a ha hrg).trans (hs3_mem _))⟩
  · intro e hp cyG hcyG
    have hc1 : blockCycles openPhase2LevelStartBlock = 2 := rfl
    have hc2 : blockCycles openCap4EndLvlBlock = 3 := rfl
    simp only [charge_charge, hc1, hc2, instructionCycles, Nat.zero_add]
    change cyG ≤ 108 * (active4At active0 (l + 1)).length + 1 at hcyG
    exact hp (1 + 3 + cyG + 2 + 1 + 1) (by omega)

/-! ### 5. Full Cap4 Phase (`230..286` → `119..125` → `open_phase3_loop`) -/

private lemma open_cap4_proof_bd (binTree capTree : Nat → Nat → Digest)
    (active0 : List Nat) (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (saltBytes : List Byte) (hsalt_len : saltBytes.length = 14 * active0.length)
    (salt5 : List Nat) (hsalt5_len : salt5.length = active0.length) :
    let sibs := collectSiblings binTree capTree active0
    (codecFull (mLow0 active0) (mLow5 active0) saltBytes salt5 sibs.1 sibs.2).length ≤ 48 * LENGTH := by
  dsimp only
  obtain ⟨_, _, hexp_le⟩ := octopus_universal_bounds hsort hlt
  have hlow_len : (collectSiblings binTree capTree active0).1.length = mLow active0 :=
    collectSiblings_low_length binTree capTree active0
  have hcap_len : (collectSiblings binTree capTree active0).2.length = mHigh active0 :=
    collectSiblings_cap_length binTree capTree active0
  have hml_split : mLow active0 = mLow0 active0 + mLow5 active0 + mLow6 active0 := rfl
  have hml6_eq : (collectSiblings binTree capTree active0).1.length - mLow0 active0 - mLow5 active0 = mLow6 active0 := by omega
  rw [codecFull_length _ _ _ _ _ _ (by omega), hsalt_len, hsalt5_len, hml6_eq, hlow_len, hcap_len]
  by_cases hk0 : active0.length = 0
  · have hnil : active0 = [] := List.eq_nil_of_length_eq_zero hk0
    subst hnil
    have ha_nil : ∀ i, activeAt [] i = [] := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => simp [activeAt, ih, octopusStep]
    have ha4_nil : ∀ i, active4At [] i = [] := fun i => by
      induction i with
      | zero => exact ha_nil CAP_START
      | succ i ih => simp [active4At, ih, octopus4Step]
    have h0 : mLow [] = 0 ∧ mLow0 [] = 0 ∧ mLow5 [] = 0 ∧ mLow6 [] = 0 ∧ mHigh [] = 0 := by
      simp [mLow, mLow0, mLow5, mLow6, mHigh, sibsAt, sibs4At, ha_nil, ha4_nil, octopusStep, octopus4Step, CAP_START]
    simp only [List.length_nil, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2, LENGTH]
    decide
  · unfold expectedProofLen at hexp_le
    simp only [hk0, ↓reduceIte] at hexp_le
    rw [hml_split]
    simp only [← Nat.add_assoc] at hexp_le ⊢
    exact hexp_le

private theorem open_cap4_4levels {b : Nat} (binTree capTree : Nat → Nat → Digest)
    (active0 : List Nat) (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (s0 : MachineState)
    (hs0_pc : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 231))
    (hs0_x9 : s0.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE)
    (hs0_x19 : s0.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX)
    (hs0_x20 : s0.getReg .x20 = BitVec.ofNat 64 0)
    (hs0_x21 : s0.getReg .x21 = BitVec.ofNat 64 256)
    (hs0_x22 : s0.getReg .x22 = BitVec.ofNat 64 (active4At active0 0).length)
    (hs0_x28 : s0.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * ((List.range CAP_START).flatMap fun h => (sibsAt active0 h).map (binTree h)).length))
    (hs0_x29 : s0.getReg .x29 = BitVec.ofNat 64 ((List.range CAP_START).flatMap fun h => (sibsAt active0 h).map (binTree h)).length)
    (hs0_x30 : s0.getReg .x30 = BitVec.ofNat 64 OPEN_SCRATCH_CAP)
    (hs0_x31 : s0.getReg .x31 = BitVec.ofNat 64 0)
    (hs0_idx : ∀ i (hi : i < (active4At active0 0).length),
      s0.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (active4At active0 0)[i])
    (hs0_trap : ∀ l' < 4, ∀ u < 2 ^ (8 - 2 * l'),
      readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l') u) 32 = capTree l' u)
    (hs0_low : ∀ s (hs : s < ((List.range CAP_START).flatMap fun h => (sibsAt active0 h).map (binTree h)).length),
      readBuffer s0 (OPEN_SCRATCH_LOW + 32 * s) 32 = ((List.range CAP_START).flatMap fun h => (sibsAt active0 h).map (binTree h))[s])
    {P : Execution → Prop}
    (hcont : ∀ s4,
      let sibs := collectSiblings binTree capTree active0
      s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 231) ∧
      s4.getReg .x20 = BitVec.ofNat 64 4 ∧
      s4.getReg .x29 = BitVec.ofNat 64 sibs.1.length ∧
      s4.getReg .x31 = BitVec.ofNat 64 sibs.2.length ∧
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20, .x21, .x22, .x28, .x29, .x30, .x31] → s4.getReg r = s0.getReg r) ∧
      (∀ s (hs : s < sibs.1.length), readBuffer s4 (OPEN_SCRATCH_LOW + 32 * s) 32 = sibs.1[s]) ∧
      (∀ s (hs : s < sibs.2.length), readBuffer s4 (OPEN_SCRATCH_CAP + 32 * s) 32 = sibs.2[s]) ∧
      (∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_IDX ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) →
        s4.getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a)) →
      OpenReachLe b s4 (fun e => ∀ cy, cy ≤ 9216 → P (e.charge cy 0))) :
    OpenReachLe (9216 + b) s0 P := by
  have hM := o_mem_eq; have hL := o_len_eq
  let binLow := (List.range CAP_START).flatMap fun h => (sibsAt active0 h).map (binTree h)
  let lowSibs := (collectSiblings binTree capTree active0).1
  let capSibs := (collectSiblings binTree capTree active0).2
  have hlow_eq : lowSibs = binLow ++ (sibs4At active0 0).map (capTree 0) := rfl
  have hcap_eq : capSibs = (([] ++ (sibs4At active0 1).map (capTree 1)) ++ (sibs4At active0 2).map (capTree 2)) ++ (sibs4At active0 3).map (capTree 3) := by
    simp only [capSibs, collectSiblings, List.nil_append, show List.range 3 = [0, 1, 2] by decide,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have ha1 : (active4At active0 1).length ≤ 64 := by simpa using active4At_length_le_pow hsort hlt 1 (by decide)
  have ha2 : (active4At active0 2).length ≤ 16 := by simpa using active4At_length_le_pow hsort hlt 2 (by decide)
  have ha3 : (active4At active0 3).length ≤ 4 := by simpa using active4At_length_le_pow hsort hlt 3 (by decide)
  have ha4 : (active4At active0 4).length ≤ 1 := by simpa using active4At_length_le_pow hsort hlt 4 (by decide)
  have htrap_f : ∀ (s' : MachineState),
      (∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_IDX ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) →
        s'.getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a)) →
      ∀ l' < 4, ∀ u < 2 ^ (8 - 2 * l'),
        readBuffer s' (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l') u) 32 = capTree l' u := by
    intro s' hm l' hl' u hu
    have hsl : heapSlot (CAP_START + 2 * l') u < 2 * LENGTH := by
      unfold heapSlot
      have hpe : DEPTH - (CAP_START + 2 * l') = 8 - 2 * l' := by rw [o_depth_eq, o_cap_eq]; omega
      have hpow : 2 ^ (8 - 2 * l') ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      rw [hpe]; omega
    rw [read_digest_congr s' s0 _ (by unfold OPEN_TRAP_BASE; omega) (fun k hk =>
      hm _ (by unfold OPEN_TRAP_BASE; omega) (Or.inl (by unfold OPEN_TRAP_BASE OPEN_SCRATCH_IDX; omega)))]
    exact hs0_trap l' hl' u hu
  have hbin_cap : binLow.length ≤ LENGTH - 256 := by
    have hlen_sum : binLow.length = ∑ h ∈ Finset.range CAP_START, (sibsAt active0 h).length := by
      simp only [binLow, List.length_flatMap]
      have hm : ((List.range CAP_START).map fun h => ((sibsAt active0 h).map (binTree h)).length) =
          (List.range CAP_START).map fun h => (sibsAt active0 h).length := List.map_congr_left fun _ _ => by simp
      rw [hm]
      have hrg : ∀ n (f : Nat → Nat), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
        intro n f; induction n with
        | zero => simp
        | succ n ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ih, Finset.sum_range_succ]
      exact hrg CAP_START _
    rw [hlen_sum]
    have hle : ∑ h ∈ Finset.range CAP_START, (sibsAt active0 h).length ≤
        ∑ h ∈ Finset.range CAP_START, 2 ^ (DEPTH - h - 1) := by
      apply Finset.sum_le_sum; intro h hh
      have hh' : h < CAP_START := Finset.mem_range.mp hh
      have heu := octopusStep_euler (activeAt active0 h)
      have hn1 := activeAt_length_le_pow hsort hlt (h + 1) (by rw [o_depth_eq, o_cap_eq] at *; omega)
      have hmo := octopusStep_length_le (activeAt active0 h)
      change (sibsAt active0 h).length + (activeAt active0 h).length = 2 * (activeAt active0 (h + 1)).length at heu
      change (activeAt active0 (h + 1)).length ≤ (activeAt active0 h).length at hmo
      have : DEPTH - (h + 1) = DEPTH - h - 1 := by omega
      rw [← this]; omega
    have hval : ∑ h ∈ Finset.range CAP_START, 2 ^ (DEPTH - h - 1) ≤ LENGTH - 256 := by
      rw [o_cap_eq, o_depth_eq, o_len_eq]
      have hsum : ∀ n ≤ 16, ∑ h ∈ Finset.range n, 2 ^ (24 - h - 1) + 2 ^ (24 - n) = 2 ^ 24 := by
        intro n hn; induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have hpow : 2 ^ (24 - m) = 2 ^ (24 - m - 1) + 2 ^ (24 - (m + 1)) := by
            have he : 24 - m = (24 - (m + 1)) + 1 := by omega
            have he2 : 24 - m - 1 = 24 - (m + 1) := by omega
            rw [he2, he, Nat.pow_succ]; omega
          have := ih (by omega)
          omega
      have := hsum 16 (le_refl _)
      omega
    omega
  refine openReachLe_mono (b1 := 108 * (active4At active0 1).length + 9 +
    (108 * (active4At active0 2).length + 9 + (108 * (active4At active0 3).length + 9 +
      (108 * (active4At active0 4).length + 9 + b)))) ?_ (by omega) (fun _ h => h)
  -- l = 0
  apply open_cap4_level_step capTree active0 hsort hlt 0 (by decide) binLow []
    (by change binLow.length + 3 * (active4At active0 1).length + 4 < LENGTH; omega)
    (by change ([] : List Digest).length + 3 * (active4At active0 1).length + 4 < 1000; simp only [List.length_nil]; omega)
    s0 hs0_pc hs0_x9 hs0_x19 hs0_x20 hs0_x21 hs0_x22 hs0_x28 hs0_x29
    (by rw [hs0_x30]; simp) hs0_x31 hs0_idx hs0_trap hs0_low (fun _ hs => by simp at hs)
  intro s1; dsimp only; intro ⟨hs1_pc, hs1_20, hs1_21, hs1_22, hs1_28, hs1_29, hs1_30, hs1_31, hs1_reg, hs1_idx, hs1_low, hs1_cap, hs1_mem⟩
  simp only [↓reduceIte] at hs1_28 hs1_29 hs1_30 hs1_31 hs1_low hs1_cap
  have hlow_cap_le : lowSibs.length ≤ LENGTH - 64 := by
    have hsib0 : (sibs4At active0 0).length ≤ 192 := by
      have heu := octopus4Step_euler (active4At active0 0)
      have hmo := octopus4Step_length_le (active4At active0 0)
      change (sibs4At active0 0).length + (active4At active0 0).length = 4 * (active4At active0 1).length at heu
      change (active4At active0 1).length ≤ (active4At active0 0).length at hmo; omega
    rw [hlow_eq, List.length_append, List.length_map]; omega
  -- l = 1
  apply open_cap4_level_step capTree active0 hsort hlt 1 (by decide) lowSibs []
    (by change lowSibs.length + 3 * (active4At active0 2).length + 4 < LENGTH; omega)
    (by change ([] : List Digest).length + 3 * (active4At active0 2).length + 4 < 1000; simp only [List.length_nil]; omega)
    s1 hs1_pc ((hs1_reg .x9 (by decide)).trans hs0_x9) ((hs1_reg .x19 (by decide)).trans hs0_x19) hs1_20 hs1_21 hs1_22
    hs1_28 hs1_29 hs1_30 hs1_31 hs1_idx (htrap_f s1 hs1_mem) hs1_low hs1_cap
  intro s2; dsimp only; intro ⟨hs2_pc, hs2_20, hs2_21, hs2_22, hs2_28, hs2_29, hs2_30, hs2_31, hs2_reg, hs2_idx, hs2_low, hs2_cap, hs2_mem⟩
  simp only [Nat.one_ne_zero, ↓reduceIte] at hs2_28 hs2_29 hs2_30 hs2_31 hs2_low hs2_cap
  have hs2_mem0 : ∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_IDX ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) →
      s2.getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a) := fun a ha hrg => (hs2_mem a ha hrg).trans (hs1_mem a ha hrg)
  have hs2_reg0 : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20, .x21, .x22, .x28, .x29, .x30, .x31] → s2.getReg r = s0.getReg r := fun r hr =>
    (hs2_reg r hr).trans (hs1_reg r hr)
  -- l = 2
  set cap1 := ([] : List Digest) ++ (sibs4At active0 1).map (capTree 1)
  have hcap1_le : cap1.length ≤ 48 := by
    have heu := octopus4Step_euler (active4At active0 1)
    have hmo := octopus4Step_length_le (active4At active0 1)
    change (sibs4At active0 1).length + (active4At active0 1).length = 4 * (active4At active0 2).length at heu
    change (active4At active0 2).length ≤ (active4At active0 1).length at hmo
    simp only [cap1, List.nil_append, List.length_map]; omega
  apply open_cap4_level_step capTree active0 hsort hlt 2 (by decide) lowSibs cap1
    (by change lowSibs.length + 3 * (active4At active0 3).length + 4 < LENGTH; omega)
    (by change cap1.length + 3 * (active4At active0 3).length + 4 < 1000; omega)
    s2 hs2_pc ((hs2_reg0 .x9 (by decide)).trans hs0_x9) ((hs2_reg0 .x19 (by decide)).trans hs0_x19) hs2_20 hs2_21 hs2_22
    hs2_28 hs2_29 hs2_30 hs2_31 hs2_idx (htrap_f s2 hs2_mem0) hs2_low hs2_cap
  intro s3; dsimp only; intro ⟨hs3_pc, hs3_20, hs3_21, hs3_22, hs3_28, hs3_29, hs3_30, hs3_31, hs3_reg, hs3_idx, hs3_low, hs3_cap, hs3_mem⟩
  simp only [show ¬(2 = 0) by decide, ↓reduceIte] at hs3_28 hs3_29 hs3_30 hs3_31 hs3_low hs3_cap
  have hs3_mem0 : ∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_IDX ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) →
      s3.getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a) := fun a ha hrg => (hs3_mem a ha hrg).trans (hs2_mem0 a ha hrg)
  have hs3_reg0 : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20, .x21, .x22, .x28, .x29, .x30, .x31] → s3.getReg r = s0.getReg r := fun r hr =>
    (hs3_reg r hr).trans (hs2_reg0 r hr)
  -- l = 3
  set cap2 := cap1 ++ (sibs4At active0 2).map (capTree 2)
  have hcap2_le : cap2.length ≤ 60 := by
    have heu := octopus4Step_euler (active4At active0 2)
    have hmo := octopus4Step_length_le (active4At active0 2)
    change (sibs4At active0 2).length + (active4At active0 2).length = 4 * (active4At active0 3).length at heu
    change (active4At active0 3).length ≤ (active4At active0 2).length at hmo
    simp only [cap2, List.length_append, List.length_map]; omega
  apply open_cap4_level_step capTree active0 hsort hlt 3 (by decide) lowSibs cap2
    (by change lowSibs.length + 3 * (active4At active0 4).length + 4 < LENGTH; omega)
    (by change cap2.length + 3 * (active4At active0 4).length + 4 < 1000; omega)
    s3 hs3_pc ((hs3_reg0 .x9 (by decide)).trans hs0_x9) ((hs3_reg0 .x19 (by decide)).trans hs0_x19) hs3_20 hs3_21 hs3_22
    hs3_28 hs3_29 hs3_30 hs3_31 hs3_idx (htrap_f s3 hs3_mem0) hs3_low hs3_cap
  intro s4; dsimp only; intro ⟨hs4_pc, hs4_20, _hs4_21, _hs4_22, _hs4_28, hs4_29, _hs4_30, hs4_31, hs4_reg, _hs4_idx, hs4_low, hs4_cap, hs4_mem⟩
  simp only [show ¬(3 = 0) by decide, ↓reduceIte] at hs4_29 hs4_31 hs4_low hs4_cap
  have hcap_buf : ∀ (l1 l2 : List Digest), l1 = l2 →
      (∀ s (hs : s < l1.length), readBuffer s4 (OPEN_SCRATCH_CAP + 32 * s) 32 = l1[s]) →
      ∀ s (hs : s < l2.length), readBuffer s4 (OPEN_SCRATCH_CAP + 32 * s) 32 = l2[s] := by
    rintro _ _ rfl h; exact h
  have hcap_len_eq : (cap2 ++ (sibs4At active0 3).map (capTree 3)).length = (collectSiblings binTree capTree active0).2.length :=
    congrArg List.length hcap_eq.symm
  refine openReachLe_mono (hcont s4 ?_) le_rfl ?_
  · exact ⟨hs4_pc, hs4_20, hs4_29, by rw [hs4_31, hcap_len_eq],
      fun r hr => (hs4_reg r hr).trans (hs3_reg0 r hr),
      hs4_low,
      hcap_buf _ _ hcap_eq.symm hs4_cap,
      fun a ha hrg => (hs4_mem a ha hrg).trans (hs3_mem0 a ha hrg)⟩
  · intro e hp cy3 hcy3 cy2 hcy2 cy1 hcy1 cy0 hcy0
    simp only [charge_charge, Nat.zero_add]
    change cy0 ≤ 108 * (active4At active0 1).length + 9 at hcy0
    change cy1 ≤ 108 * (active4At active0 2).length + 9 at hcy1
    change cy2 ≤ 108 * (active4At active0 3).length + 9 at hcy2
    change cy3 ≤ 108 * (active4At active0 4).length + 9 at hcy3
    exact hp (cy3 + cy2 + cy1 + cy0) (by omega)

theorem open_cap4_phase (binTree capTree : Nat → Nat → Digest)
    (active0 : List Nat) (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (saltBytes : List Byte) (hsalt_len : saltBytes.length = 14 * active0.length)
    (salt5 : List Nat) (hsalt5_lt : ∀ v ∈ salt5, v < 32) (hsalt5_len : salt5.length = active0.length)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 230))
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 (mLow0 active0))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE)
    (hx17 : state.getReg .x17 = BitVec.ofNat 64 (mLow0 active0 + mLow5 active0))
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 256)
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 (active4At active0 0).length)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + saltBytes.length))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 active0.length)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * ((List.range CAP_START).flatMap fun h => (sibsAt active0 h).map (binTree h)).length))
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 ((List.range CAP_START).flatMap fun h => (sibsAt active0 h).map (binTree h)).length)
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 OPEN_SCRATCH_CAP)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 0)
    (hidx : ∀ i (hi : i < (active4At active0 0).length),
      state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (active4At active0 0)[i])
    (htrap : ∀ l' < 4, ∀ u < 2 ^ (8 - 2 * l'),
      readBuffer state (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l') u) 32 = capTree l' u)
    (hlow : ∀ s (hs : s < ((List.range CAP_START).flatMap fun h => (sibsAt active0 h).map (binTree h)).length),
      readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = ((List.range CAP_START).flatMap fun h => (sibsAt active0 h).map (binTree h))[s])
    (hsalt : ∀ j (hj : j < saltBytes.length),
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = saltBytes[j])
    (h5salt : ∀ i (hi : i < salt5.length),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 salt5[i]) :
    let sibs := collectSiblings binTree capTree active0
    OpenReachLe (9226 + (182 * sibs.1.length + 2 +
        codecSteps active0.length (mLow0 active0) (mLow5 active0) (mLow6 active0) sibs.2.length)) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧
      e.cycles ≤ 9226 + (182 * sibs.1.length + 2 +
        codecCycles active0.length (mLow0 active0) (mLow5 active0) (mLow6 active0) sibs.2.length) ∧
      (e.state.getReg .x11).toNat = (codecFull (mLow0 active0) (mLow5 active0) saltBytes salt5 sibs.1 sibs.2).length ∧
      (∀ j (hj : j < (codecFull (mLow0 active0) (mLow5 active0) saltBytes salt5 sibs.1 sibs.2).length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
          (codecFull (mLow0 active0) (mLow5 active0) saltBytes salt5 sibs.1 sibs.2)[j])) := by
  have hM := o_mem_eq; have hL := o_len_eq
  obtain ⟨hml_lt, hmh_lt, _⟩ := octopus_universal_bounds hsort hlt
  have hk_le : active0.length ≤ LENGTH := by
    simpa [LENGTH, DEPTH] using pairwise_lt_length_le hsort hlt
  let lowSibs := (collectSiblings binTree capTree active0).1
  let capSibs := (collectSiblings binTree capTree active0).2
  have hlow_len : lowSibs.length = mLow active0 := collectSiblings_low_length binTree capTree active0
  have hcap_len : capSibs.length = mHigh active0 := collectSiblings_cap_length binTree capTree active0
  have hml_split : mLow active0 = mLow0 active0 + mLow5 active0 + mLow6 active0 := rfl
  have hml6_eq : lowSibs.length - mLow0 active0 - mLow5 active0 = mLow6 active0 := by omega
  let s0 := execInstrBr state (.ADDI .x20 .x0 0#12)
  have hs0_pc : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 231) := by
    simp only [s0, execInstrBr, setPC_pc, hpc, pc_add_4]
  have hs0_x20 : s0.getReg .x20 = BitVec.ofNat 64 0 := by
    simp only [s0, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
  have hs0_reg : ∀ r, r ≠ .x20 → s0.getReg r = state.getReg r := fun r hr =>
    getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg, hr.symm])
  have hs0_mem : ∀ a, s0.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
  have hp3_len : openPhase3InitBlock.length = 7 := rfl
  refine openReachLe_mono (b1 := 1 + (9216 + (1 + (1 + (openPhase3InitBlock.length +
    (182 * lowSibs.length + 2 + codecSteps salt5.length (mLow0 active0) (mLow5 active0) (lowSibs.length - mLow0 active0 - mLow5 active0) capSibs.length))))))
    ?_ (by
      rw [hp3_len, hsalt5_len, hml6_eq]
      dsimp only [lowSibs, capSibs]
      generalize codecSteps active0.length (mLow0 active0) (mLow5 active0) (mLow6 active0) (collectSiblings binTree capTree active0).2.length = cs
      omega) (fun _ h => h)
  apply openReachLe_single (.ADDI .x20 .x0 0#12) (by decide) od_230 (by simp) state hpc rfl
  apply open_cap4_4levels binTree capTree active0 hsort hlt s0 hs0_pc
    ((hs0_reg .x9 (by decide)).trans hx9) ((hs0_reg .x19 (by decide)).trans hx19) hs0_x20
    ((hs0_reg .x21 (by decide)).trans hx21) ((hs0_reg .x22 (by decide)).trans hx22)
    ((hs0_reg .x28 (by decide)).trans hx28) ((hs0_reg .x29 (by decide)).trans hx29)
    ((hs0_reg .x30 (by decide)).trans hx30) ((hs0_reg .x31 (by decide)).trans hx31)
    (fun i hi => (hs0_mem _).trans (hidx i hi))
    (fun l' hl' u hu => (read_digest_congr s0 state _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => hs0_mem _)).trans (htrap l' hl' u hu))
    (fun s hs => (read_digest_congr s0 state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hs0_mem _)).trans (hlow s hs))
  intro s4; dsimp only; intro ⟨hs4_pc, hs4_20, hs4_29, hs4_31, hs4_reg, hs4_low, hs4_cap, hs4_mem⟩
  have hs4_mem0 : ∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_IDX ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) →
      s4.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hrg => (hs4_mem a ha hrg).trans (hs0_mem _)
  have hs4_reg0 : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20, .x21, .x22, .x28, .x29, .x30, .x31] → s4.getReg r = state.getReg r := fun r hr =>
    (hs4_reg r hr).trans (hs0_reg r (by intro h; subst h; simp at hr))
  -- Exit cap4 loop: 231 (`ADDI x6 x0 4`), 232 (`BGEU x20 x6 0x1e3c` -> `119`)
  let s5 := execInstrBr s4 (.ADDI .x6 .x0 4#12)
  let s6 := execInstrBr s5 (.BGEU .x20 .x6 0x1e3c#13)
  let sP3 := openPhase3InitBlock.foldl execInstrBr s6
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 232) := by
    simp only [s5, execInstrBr, setPC_pc, hs4_pc, pc_add_4]
  have hs5_x6 : s5.getReg .x6 = BitVec.ofNat 64 4 := by
    simp only [s5, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_4, BitVec.zero_add]
  have hs5_reg : ∀ r, r ≠ .x6 → s5.getReg r = s4.getReg r := fun r hr =>
    getReg_execInstrBr_of_ne s4 _ r (by simp [instrDestReg, hr.symm])
  have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 119) := by
    have hult : BitVec.ult (BitVec.ofNat 64 4) (BitVec.ofNat 64 4) = false := o_ult_of_ge (by decide) (by decide) (le_refl _)
    simp only [s6, execInstrBr, hs5_reg .x20 (by decide), hs4_20, hs5_x6, hs5_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
    rw [o_se13_neg 452 (by decide) (by decide),
        show (0x1000 + 4 * 232 : Nat) = (0x1000 + 4 * 119) + 452 by decide, o_add_neg _ 452 (by decide)]
  have hs6_reg : ∀ r, r ≠ .x6 → s6.getReg r = s4.getReg r := fun r hr =>
    (getReg_execInstrBr_of_ne s5 _ r (by simp [instrDestReg])).trans (hs5_reg r hr)
  have hs6_mem : ∀ a, s6.getMem a = s4.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write s5 _ a rfl).trans (getMem_execInstrBr_of_no_write s4 _ a rfl)
  have hsP3_pc : sP3.pc = BitVec.ofNat 64 (0x1000 + 4 * 126) := by
    rw [pc_foldl_linear openPhase3InitBlock s6 (by decide), hs6_pc, ← BitVec.ofNat_add]; rfl
  have hsP3_mem : ∀ a, sP3.getMem a = s4.getMem a := fun a =>
    (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase3InitBlock s6 a (by decide) (by simp)).trans (hs6_mem a)
  have hsP3_reg : ∀ r, r ∉ [.x6, .x20, .x24, .x28] → sP3.getReg r = s4.getReg r := fun r hr =>
    (foldl_execInstrBr_getReg_preserved openPhase3InitBlock s6 r
      (reg_not_in_block openPhase3InitBlock [.x20, .x24, .x28] (by decide) r
        (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr))).trans
      (hs6_reg r (by intro h; subst h; simp at hr))
  have hsP3_x20 : sP3.getReg .x20 = BitVec.ofNat 64 0 := by
    simp only [sP3, openPhase3InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
  have hsP3_x28 : sP3.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW := by
    simp only [sP3, openPhase3InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  have hsP3_x24 : sP3.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + 0) := by
    have h23 : s6.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT := (hs6_reg .x23 (by decide)).trans ((hs4_reg0 .x23 (by decide)).trans hx23)
    have h27 : s6.getReg .x27 = BitVec.ofNat 64 salt5.length := by
      rw [hs6_reg .x27 (by decide), hs4_reg0 .x27 (by decide), hx27, hsalt5_len]
    simp only [sP3, openPhase3InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h23, h27, o_ofNat_add, Nat.add_zero]
  apply openReachLe_single (.ADDI .x6 .x0 4#12) (by decide) od_231 (by simp) s4 hs4_pc rfl
  apply openReachLe_single (.BGEU .x20 .x6 0x1e3c#13) (by decide) od_232 (by simp) s5 hs5_pc rfl
  apply openReachLe_linear openPhase3InitBlock obm_p3_init (by decide) (by decide) s6 hs6_pc
    (fun i hi => by simp only [openPhase3InitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  refine openReachLe_mono
    (open_phase3_loop (mLow0 active0) (mLow5 active0) lowSibs capSibs (by omega) saltBytes salt5 hsalt5_lt
      (by omega) (by omega) (by omega)
      (open_cap4_proof_bd binTree capTree active0 hsort hlt saltBytes hsalt_len salt5 hsalt5_len)
      0 lowSibs.length (by omega) sP3 hsP3_pc
      ((hsP3_reg .x8 (by decide)).trans ((hs4_reg0 .x8 (by decide)).trans hx8))
      ((hsP3_reg .x17 (by decide)).trans ((hs4_reg0 .x17 (by decide)).trans hx17))
      hsP3_x20 ((hsP3_reg .x23 (by decide)).trans ((hs4_reg0 .x23 (by decide)).trans hx23))
      hsP3_x24
      (by rw [hsP3_reg .x25 (by decide), hs4_reg0 .x25 (by decide), hx25]; simp)
      ((hsP3_reg .x26 (by decide)).trans ((hs4_reg0 .x26 (by decide)).trans hx26))
      (by rw [hsP3_reg .x27 (by decide), hs4_reg0 .x27 (by decide), hx27, hsalt5_len])
      hsP3_x28 ((hsP3_reg .x29 (by decide)).trans hs4_29)
      ((hsP3_reg .x31 (by decide)).trans hs4_31)
      (fun j hj => by
        rw [o_getByte_of_getMem_eq sP3 state _ ((hsP3_mem _).trans (hs4_mem0 _ (by unfold OPEN_PROOF_BASE; omega)
          (Or.inl (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_IDX; omega))))]
        exact hsalt j hj)
      (fun i hi => by
        rw [o_getByte_of_getMem_eq sP3 state _ ((hsP3_mem _).trans (hs4_mem0 _ (by unfold OPEN_SCRATCH_5BIT; omega)
          (Or.inr ⟨by unfold OPEN_SCRATCH_5BIT; omega, by unfold OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP; omega⟩)))]
        exact h5salt i hi)
      (fun _ hs => by omega) (fun _ hs => by omega)
      (fun s hs => (read_digest_congr sP3 s4 _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hsP3_mem _)).trans (hs4_low s hs))
      (fun s hs => (read_digest_congr sP3 s4 _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hsP3_mem _)).trans (hs4_cap s hs)))
    le_rfl ?_
  intro e ⟨h1, h2, h3, h4, h5⟩ cy4 hcy4
  have hcyP3 : blockCycles openPhase3InitBlock = 7 := rfl
  simp only [hcyP3, instructionCycles, Execution.charge, Nat.zero_add] at h3 h4 h5 ⊢
  rw [hsalt5_len, hml6_eq] at h3
  dsimp only [lowSibs, capSibs] at h3 ⊢
  generalize codecCycles active0.length (mLow0 active0) (mLow5 active0) (mLow6 active0) (collectSiblings binTree capTree active0).2.length = cc at h3 ⊢
  exact ⟨h1, h2, by omega, h4, h5⟩

end CommitGolfCandidate
