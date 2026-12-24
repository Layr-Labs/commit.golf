import CommitGolfCandidate.CheckDecode

/-! Checker execution reachability combinators (`CheckReach`), shared subroutine
`CheckReach` bridges (`sub_leaf_hash`, `sub_pack_pair31`, `sub_harden4`), and complete
verification of `check` Phases 1–3 (`0..203`): empty-opening gate, index copy,
24-level Octopus sibling count, `expectedProofLen` check, `unpack5`, `low28`,
base-17 chunk decode, and `cap31`. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp

/-! ### Checker Address Constants -/

def CHECK_ROOT_BASE : Nat := 4294971392
def CHECK_IDX_BASE : Nat := 5637148704
def CHECK_VAL_BASE : Nat := 5771366432
def CHECK_PROOF_BASE : Nat := 10066333728

/-! ### Simultaneous Monadic Equivalence + Termination/Query-Bound Reachability (`CheckReach`) -/

def CheckReach (budget : Nat) (state : MachineState) (comp : OracleComp World Bool)
    (maxCalls : Nat) : Prop :=
  ∀ steps, budget ≤ steps →
    ((fun r => r.exit == .success) <$> execute (submission.image .check) steps state false) = comp ∧
    ∀ r ∈ support (execute (submission.image .check) steps state false),
      r.exit ≠ .unfinished ∧ r.oracleCalls ≤ maxCalls

theorem checkReach_mono {b1 b2 c1 c2 : Nat} {state : MachineState} {comp : OracleComp World Bool}
    (h : CheckReach b1 state comp c1) (hb : b1 ≤ b2) (hc : c1 ≤ c2) :
    CheckReach b2 state comp c2 := by
  intro steps hsteps
  obtain ⟨hmap, hsup⟩ := h steps (le_trans hb hsteps)
  exact ⟨hmap, fun r hr => let ⟨h1, h2⟩ := hsup r hr; ⟨h1, le_trans h2 hc⟩⟩

theorem check_img_eq : submission.image .check =
    ⟨decode 32 CommitGolf.Artifact.checkCode, decode 8 CommitGolf.Artifact.checkData⟩ := rfl

theorem checkReach_linear {base b c : Nat} (blk : List Instr)
    (hmatch : BlockMatches CommitGolf.Artifact.checkCode base blk)
    (hlin : blk.all isLinearInstr = true)
    (hbd : 0x1000 + 4 * (base + blk.length) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hval : ∀ (i : Nat) (hi : i < blk.length),
      memoryArgumentsValid ((blk.take i).foldl execInstrBr state) blk[i] = true)
    {comp : OracleComp World Bool}
    (hnext : CheckReach b (blk.foldl execInstrBr state) comp c) :
    CheckReach (blk.length + b) state comp c := by
  intro steps hsteps
  obtain ⟨hmap, hsup⟩ := hnext (steps - blk.length) (by omega)
  have hsp : steps = blk.length + (steps - blk.length) := by omega
  have hex : execute (submission.image .check) steps state false =
      ((fun r => r.charge (blockCycles blk) 0) <$>
        execute (submission.image .check) (steps - blk.length) (blk.foldl execInstrBr state) false) := by
    conv_lhs => rw [hsp]
    rw [check_img_eq, execute_linear_block CommitGolf.Artifact.checkCode _ base blk hmatch hlin hbd state hpc hval]
    rw [← check_img_eq, map_eq_bind_pure_comp]; rfl
  rw [hex]
  refine ⟨?_, ?_⟩
  · rw [Functor.map_map]
    simpa only [Function.comp_def, Execution.charge] using hmap
  · intro r hr
    rw [support_map] at hr
    obtain ⟨e, he, rfl⟩ := hr
    obtain ⟨h1, h2⟩ := hsup e he
    simpa only [Execution.charge, Nat.zero_add] using And.intro h1 h2

theorem checkReach_single {idx b c : Nat} (ins : Instr)
    (hi : idx < 570)
    (hdec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨idx, hi⟩) = some (.base ins))
    (hnoE : ins ≠ .ECALL ∧ ins ≠ .EBREAK ∧ (∀ csr r, ins ≠ .CSRS csr r) ∧
      (∀ r w, ins ≠ .LI r w) ∧ (∀ r s, ins ≠ .MV r s) ∧ ins ≠ .NOP)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hmem : memoryArgumentsValid state ins = true)
    {comp : OracleComp World Bool}
    (hnext : CheckReach b (execInstrBr state ins) comp c) :
    CheckReach (1 + b) state comp c := by
  intro steps hsteps
  obtain ⟨hmap, hsup⟩ := hnext (steps - 1) (by omega)
  have hsp : steps = (steps - 1) + 1 := by omega
  have hex : execute (submission.image .check) steps state false =
      ((fun r => r.charge (instructionCycles (.base ins)) 0) <$>
        execute (submission.image .check) (steps - 1) (execInstrBr state ins) false) := by
    conv_lhs => rw [hsp]
    rw [check_img_eq, execute_single_base CommitGolf.Artifact.checkCode _ idx ins hi hdec hnoE (by omega) state hpc hmem]
    rw [← check_img_eq, map_eq_bind_pure_comp]; rfl
  rw [hex]
  refine ⟨?_, ?_⟩
  · rw [Functor.map_map]
    simpa only [Function.comp_def, Execution.charge] using hmap
  · intro r hr
    rw [support_map] at hr
    obtain ⟨e, he, rfl⟩ := hr
    obtain ⟨h1, h2⟩ := hsup e he
    simpa only [Execution.charge, Nat.zero_add] using And.intro h1 h2

theorem checkReach_halt_accept {idx : Nat} (hi : idx < 570)
    (hdec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨idx, hi⟩) = some (.base .ECALL))
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hx5 : state.getReg .x5 = 1) (hx10 : state.getReg .x10 = 0) :
    CheckReach 1 state (pure true) 0 := by
  intro steps hsteps
  have hsp : steps = (steps - 1) + 1 := by omega
  have hf := check_fetch state idx (.base .ECALL) hi hpc (by rw [packed_get_eq_getDiv]; exact hdec)
  have hex : execute (submission.image .check) steps state false = pure ⟨.success, state, 1, 0⟩ := by
    rw [hsp, execute_halt_ecall _ state (steps - 1) false hf hx5]; simp only [hx10, ↓reduceIte]
  rw [hex, map_pure]
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [support_pure, Set.mem_singleton_iff] at hr
  subst hr
  exact ⟨Exit.noConfusion, le_rfl⟩

theorem checkReach_halt_reject {idx : Nat} (hi : idx < 570)
    (hdec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨idx, hi⟩) = some (.base .ECALL))
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hx5 : state.getReg .x5 = 1) (hx10 : state.getReg .x10 ≠ 0) :
    CheckReach 1 state (pure false) 0 := by
  intro steps hsteps
  have hsp : steps = (steps - 1) + 1 := by omega
  have hf := check_fetch state idx (.base .ECALL) hi hpc (by rw [packed_get_eq_getDiv]; exact hdec)
  have hex : execute (submission.image .check) steps state false = pure ⟨.failure, state, 1, 0⟩ := by
    rw [hsp, execute_halt_ecall _ state (steps - 1) false hf hx5]; simp only [hx10, ↓reduceIte]
  rw [hex, map_pure]
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [support_pure, Set.mem_singleton_iff] at hr
  subst hr
  exact ⟨Exit.noConfusion, le_rfl⟩

theorem checkReach_reject (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 370)) :
    CheckReach 3 state (pure false) 0 := by
  rw [show (3 : Nat) = checkBlk_358_359.length + 1 by rfl]
  apply checkReach_linear checkBlk_358_359 cbm_358_359 (by decide) (by decide) state hpc
    (fun i hi => by simp only [checkBlk_358_359, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply checkReach_halt_reject (by decide) cdm_360
  · rw [pc_foldl_linear checkBlk_358_359 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  · simp only [checkBlk_358_359, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  · simp only [checkBlk_358_359, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide

theorem checkReach_accept_empty (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 8)) :
    CheckReach 3 state (pure true) 0 := by
  rw [show (3 : Nat) = checkBlk_8_9.length + 1 by rfl]
  apply checkReach_linear checkBlk_8_9 cbm_8_9 (by decide) (by decide) state hpc
    (fun i hi => by simp only [checkBlk_8_9, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply checkReach_halt_accept (by decide) cdm_10
  · rw [pc_foldl_linear checkBlk_8_9 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  · simp only [checkBlk_8_9, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  · simp only [checkBlk_8_9, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide

theorem checkReach_accept_final (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 367)) :
    CheckReach 3 state (pure true) 0 := by
  rw [show (3 : Nat) = checkBlk_355_356.length + 1 by rfl]
  apply checkReach_linear checkBlk_355_356 cbm_355_356 (by decide) (by decide) state hpc
    (fun i hi => by simp only [checkBlk_355_356, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply checkReach_halt_accept (by decide) cdm_357
  · rw [pc_foldl_linear checkBlk_355_356 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  · simp only [checkBlk_355_356, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  · simp only [checkBlk_355_356, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide

/-! ### Shared Subroutine `CheckReach` Bridges (`sub_leaf_hash`, `sub_pack_pair31`, `sub_harden4`) -/

private theorem mem_support_compQ_bind {α : Type} (x : BitVec 768) (f : Digest → OracleComp World α)
    {r : α} (h : r ∈ support (compQ x >>= f)) : ∃ d, r ∈ support (f d) := by
  rw [mem_support_bind_iff] at h
  obtain ⟨d, _, hd⟩ := h
  exact ⟨d, hd⟩

set_option maxRecDepth 4096 in
theorem checkReach_sub_leaf_hash {b c : Nat} (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 373))
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hE_disj : ∀ w < 32, ∀ k < 8, BitVec.ofNat 64 (entryPtr + 8 * w) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (entry : Entry) (hE_w : ∀ w < 32, state.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w)
    (salt : Salt) (idx : Index)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx15 : state.getReg .x15 = salt.extractLsb' 0 64)
    (hx16 : state.getReg .x16 = (0#11) ++ salt.extractLsb' 64 53)
    (hx17 : state.getReg .x17 = BitVec.ofNat 64 idx.val)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 17#64)
    (hio_hi : ZeroIOHi state)
    (cont : Digest → OracleComp World Bool)
    (hcont : ∀ s' d, LeafHashPost state s' d → d.extractLsb' 248 8 = 0#8 → CheckReach b s' (cont d) c) :
    CheckReach (160 + b) state (leafDigestQ salt idx entry >>= cont) (12 + c) := by
  intro steps hsteps
  have hsp : steps = 160 + (steps - 160) := by omega
  rw [hsp, check_img_eq]
  obtain ⟨hpost, hex⟩ := sub_leaf_hash_spec CommitGolf.Artifact.checkCode _ 373 check_has_leaf_subroutine (by decide)
    state hpc entryPtr hE_al hE_rg hE_disj entry hE_w salt idx hx8 hx15 hx16 hx17 hx21 hx22 hio_hi
  refine ⟨?_, ?_⟩
  · rw [hex (steps - 160) false]
    unfold leafDigestQ harden4Q
    simp only [bind_assoc]
    rw [map_bind]; congr 1; funext y0; rw [map_bind]; congr 1; funext y1
    rw [map_bind]; congr 1; funext y2; rw [map_bind]; congr 1; funext y3
    rw [map_bind]; congr 1; funext y4; rw [map_bind]; congr 1; funext y5
    rw [map_bind]; congr 1; funext y6; rw [map_bind]; congr 1; funext y7
    rw [map_bind]; congr 1; funext h1; rw [map_bind]; congr 1; funext h2
    rw [map_bind]; congr 1; funext h3; rw [map_bind]; congr 1; funext h4
    rw [pure_bind, map_bind]
    simp only [map_pure, Execution.charge]
    have hm : (execute { code := decode 32 CommitGolf.Artifact.checkCode, data := decode 8 CommitGolf.Artifact.checkData }
        (steps - 160) (leafHashNext state y0 y1 y2 y3 y4 y5 y6 y7 h1 h2 h3 h4) false >>=
        fun a => pure (a.exit == Exit.success)) =
      ((fun a => a.exit == Exit.success) <$>
        execute (submission.image .check) (steps - 160) (leafHashNext state y0 y1 y2 y3 y4 y5 y6 y7 h1 h2 h3 h4) false) := by
      rw [← check_img_eq, map_eq_bind_pure_comp]; rfl
    rw [hm]
    exact (hcont _ _ (hpost y0 y1 y2 y3 y4 y5 y6 y7 h1 h2 h3 h4) (reduce17_clean248 h4) (steps - 160) (by omega)).1
  · rw [hex (steps - 160) false]
    intro r hr
    obtain ⟨y0, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y1, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y2, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y3, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y4, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y5, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y6, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y7, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨h1, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨h2, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨h3, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨h4, hr⟩ := mem_support_compQ_bind _ _ hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨e, he, hrp⟩ := hr
    simp only [support_pure, Set.mem_singleton_iff] at hrp
    subst hrp
    rw [← check_img_eq] at he
    obtain ⟨h1e, h2e⟩ := (hcont _ _ (hpost y0 y1 y2 y3 y4 y5 y6 y7 h1 h2 h3 h4) (reduce17_clean248 h4) (steps - 160) (by omega)).2 e he
    simp only [Execution.charge]
    exact ⟨h1e, by omega⟩

theorem checkReach_sub_pack_pair31 {b c : Nat} (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 533))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (Lptr Rptr tag : Nat)
    (hL_al : Lptr % 8 = 0) (hL_rg : Lptr + 32 ≤ MEMORY_BYTES)
    (hR_al : Rptr % 8 = 0) (hR_rg : Rptr + 32 ≤ MEMORY_BYTES)
    (hL_disj : ∀ j < 4, ∀ k < 8, BitVec.ofNat 64 (Lptr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (hR_disj : ∀ j < 4, ∀ k < 8, BitVec.ofNat 64 (Rptr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (hx15 : state.getReg .x15 = BitVec.ofNat 64 Lptr)
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 Rptr)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tag) (htag : tag < 256)
    (hL_clean : (readBuffer state Lptr 32).extractLsb' 248 8 = 0#8)
    (hR_clean : (readBuffer state Rptr 32).extractLsb' 248 8 = 0#8)
    (hio_hi : ZeroIOHi state)
    (cont : Digest → OracleComp World Bool)
    (hcont : ∀ s' d, PackPair31Post state s' d → CheckReach b s' (cont d) c) :
    CheckReach (37 + b) state
      (compQ (packPair31 (readBuffer state Lptr 32) (readBuffer state Rptr 32) (BitVec.ofNat 8 tag)) >>= cont)
      (1 + c) := by
  intro steps hsteps
  have hsp : steps = 37 + (steps - 37) := by omega
  rw [hsp, check_img_eq]
  refine ⟨?_, ?_⟩
  · exact sub_pack_pair31_map CommitGolf.Artifact.checkCode _ 373 check_has_core_subroutines (by decide)
      state hpc hx21 Lptr Rptr tag hL_al hL_rg hR_al hR_rg hL_disj hR_disj hx15 hx16 hx14 htag hL_clean hR_clean hio_hi
      (steps - 37) false (fun r => r.exit == .success) (fun _ _ _ => rfl) cont
      (fun s' d hp => by rw [← check_img_eq]; exact (hcont s' d hp (steps - 37) (by omega)).1)
  · obtain ⟨hpost, hex⟩ := sub_pack_pair31_spec CommitGolf.Artifact.checkCode _ 373 check_has_core_subroutines (by decide)
      state hpc hx21 Lptr Rptr tag hL_al hL_rg hR_al hR_rg hL_disj hR_disj hx15 hx16 hx14 htag hL_clean hR_clean hio_hi
    rw [hex (steps - 37) false]
    intro r hr
    obtain ⟨d, hr⟩ := mem_support_compQ_bind _ _ hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨e, he, hrp⟩ := hr
    simp only [support_pure, Set.mem_singleton_iff] at hrp
    subst hrp
    rw [← check_img_eq] at he
    obtain ⟨h1e, h2e⟩ := (hcont _ _ (hpost d) (steps - 37) (by omega)).2 e he
    simp only [Execution.charge]
    exact ⟨h1e, by omega⟩

theorem checkReach_sub_harden4 {b c : Nat} (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 506))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 17#64)
    (habi : CompressionABI state)
    (hio_hi : ZeroIOHi state)
    (tagBase : Nat) (htag : tagBase + 3 < 256)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tagBase)
    (cont : Digest → OracleComp World Bool)
    (hcont : ∀ s' d, Harden4Post state s' d → d.extractLsb' 248 8 = 0#8 → CheckReach b s' (cont d) c) :
    CheckReach (27 + b) state (harden4Q (readBuffer state SCRATCH_IO 32) tagBase >>= cont) (4 + c) := by
  intro steps hsteps
  have hsp : steps = 27 + (steps - 27) := by omega
  rw [hsp, check_img_eq]
  obtain ⟨hpost, hex⟩ := sub_harden4_spec CommitGolf.Artifact.checkCode _ 373 check_has_core_subroutines (by decide)
    state hpc hx21 hx22 habi hio_hi tagBase htag hx14
  refine ⟨?_, ?_⟩
  · rw [hex (steps - 27) false]
    unfold harden4Q
    simp only [bind_assoc]
    rw [map_bind]; congr 1; funext y1; rw [map_bind]; congr 1; funext y2
    rw [map_bind]; congr 1; funext y3; rw [map_bind]; congr 1; funext y4
    rw [pure_bind, map_bind]
    simp only [map_pure, Execution.charge]
    have hm : (execute { code := decode 32 CommitGolf.Artifact.checkCode, data := decode 8 CommitGolf.Artifact.checkData }
        (steps - 27) (harden4Next state y1 y2 y3 y4) false >>= fun a => pure (a.exit == Exit.success)) =
        ((fun r => r.exit == Exit.success) <$>
          execute (submission.image .check) (steps - 27) (harden4Next state y1 y2 y3 y4) false) := by
      rw [check_img_eq, map_eq_bind_pure_comp]; rfl
    rw [hm]
    exact (hcont _ _ (hpost y1 y2 y3 y4) (reduce17_clean248 y4) (steps - 27) (by omega)).1
  · rw [hex (steps - 27) false]
    intro r hr
    obtain ⟨y1, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y2, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y3, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y4, hr⟩ := mem_support_compQ_bind _ _ hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨e, he, hrp⟩ := hr
    simp only [support_pure, Set.mem_singleton_iff] at hrp
    subst hrp
    rw [← check_img_eq] at he
    obtain ⟨h1e, h2e⟩ := (hcont _ _ (hpost y1 y2 y3 y4) (reduce17_clean248 y4) (steps - 27) (by omega)).2 e he
    simp only [Execution.charge]
    exact ⟨h1e, by omega⟩

/-! ### Shared Arithmetic & Memory Helpers for `CheckParse` and `CheckProof` -/

theorem ck_len_eq : LENGTH = 16777216 := rfl
theorem ck_depth_eq : DEPTH = 24 := rfl
theorem ck_cap_eq : CAP_START = 17 := rfl
theorem ck_mem_eq : MEMORY_BYTES = 68719476736 := rfl

theorem ck_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add (n := 64) a b).symm

theorem ck_bv64_add_zero (x : Word) : x + 0 = x := BitVec.add_zero x

theorem ck_bv64_zero_add (x : Word) : 0 + x = x := BitVec.zero_add x

theorem ck_bv64_zero64_add (x : Word) : 0#64 + x = x := BitVec.zero_add x

theorem ck_ofNat_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) :=
  (BitVec.ofNat_mul (n := 64) a b).symm

theorem ck_ofNat_shl (a k : Nat) :
    (BitVec.ofNat 64 a) <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  exact Nat.mod_mul_mod a (2 ^ k) (2 ^ 64)

theorem ck_ofNat_shr (a k : Nat) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a) >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem ck_ofNat_and_pow2 (a k : Nat) (hk : k < 64) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (a % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem ck_ofNat_or (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : a ||| b < 2 ^ 64 := Nat.or_lt_two_pow ha hb
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hlt]

theorem ck_ofNat_udiv {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a / BitVec.ofNat 64 b = BitVec.ofNat 64 (a / b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem ck_ofNat_umod {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a % BitVec.ofNat 64 b = BitVec.ofNat 64 (a % b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]

theorem ck_bv64_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h; have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hn; omega

theorem ck_rv64_divu {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hb0 : b ≠ 0) :
    rv64_divu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
  unfold rv64_divu
  have hne : (BitVec.ofNat 64 b == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]; exact ck_bv64_ne hb (by decide) hb0
  simp only [hne, Bool.false_eq_true, ↓reduceIte, ck_ofNat_udiv ha hb]

theorem ck_rv64_remu {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hb0 : b ≠ 0) :
    rv64_remu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a % b) := by
  unfold rv64_remu
  have hne : (BitVec.ofNat 64 b == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]; exact ck_bv64_ne hb (by decide) hb0
  simp only [hne, Bool.false_eq_true, ↓reduceIte, ck_ofNat_umod ha hb]

theorem ck_bv_or_shift_add {x y k : Nat} (hx : x < 2 ^ k) (hxy : x + y * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 x ||| BitVec.ofNat 64 (y * 2 ^ k) = BitVec.ofNat 64 (x + y * 2 ^ k) := by
  rw [ck_ofNat_or _ _ (by omega) (by omega)]
  congr 1
  rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, Nat.add_comm]

theorem ck_ult_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a < b) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    decide_eq_true_eq]; exact h

theorem ck_ult_of_ge {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : b ≤ a) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    decide_eq_false_iff_not]; omega

theorem ck_mem_subset {α : Type} [DecidableEq α] (l1 l2 : List α)
    (hall : l1.all (fun x => decide (x ∈ l2)) = true) {x : α} (hx : x ∈ l1) : x ∈ l2 := by
  rw [List.all_eq_true] at hall; exact of_decide_eq_true (hall x hx)

theorem ck_getReg_jal_x0 (s : MachineState) (off : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 off)).getReg r = s.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_if]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem ck_setMem_getMem_congr {s1 s2 : MachineState} (h : ∀ a, s1.getMem a = s2.getMem a)
    (addr val a : Word) : (s1.setMem addr val).getMem a = (s2.setMem addr val).getMem a := by
  by_cases ha : a = addr
  · subst ha; simp [MachineState.getMem_setMem_eq]
  · simp [MachineState.getMem_setMem_ne ha, h a]

theorem ck_setByte_getMem_congr {s1 s2 : MachineState} (h : ∀ a, s1.getMem a = s2.getMem a)
    (addr : Word) (v : Byte) (a : Word) :
    (s1.setByte addr v).getMem a = (s2.setByte addr v).getMem a := by
  unfold MachineState.setByte
  dsimp only
  rw [h (alignToDword addr)]
  exact ck_setMem_getMem_congr h _ _ a

theorem ck_alignToDword_ofNat (a : Nat) :
    alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 (8 * (a / 8)) := by
  unfold alignToDword
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
  have hpow : 8 * (a / 8) = (a >>> 3) <<< 3 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [hpow, Nat.testBit_shiftLeft]
  by_cases h3 : k < 3
  · interval_cases k
    · simp [show Nat.testBit 7 0 = true by decide]
    · simp [show Nat.testBit 7 1 = true by decide]
    · simp [show Nat.testBit 7 2 = true by decide]
  · have h7k : Nat.testBit 7 k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [h7k, Bool.not_false, Bool.and_true, show 3 ≤ k by omega, decide_true, Bool.true_and,
      Nat.testBit_shiftRight]
    congr 1; omega

theorem ck_setByte_getMem_of_region_disj (state : MachineState) (a b rLo rHi : Nat)
    (v : Byte) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hrlo : rLo % 8 = 0)
    (hbin : rLo ≤ b ∧ b < rHi) (hdisj : a < rLo ∨ rHi ≤ a) :
    (state.setByte (BitVec.ofNat 64 b) v).getMem (BitVec.ofNat 64 a) =
      state.getMem (BitVec.ofNat 64 a) := by
  unfold MachineState.setByte
  dsimp only
  rw [ck_alignToDword_ofNat]
  exact MachineState.getMem_setMem_ne (ck_bv64_ne ha (by omega) (by omega))

theorem ck_setByte_getByte_of_ne (state : MachineState) (a b : Nat) (v : Byte)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    (state.setByte (BitVec.ofNat 64 b) v).getByte (BitVec.ofNat 64 a) =
      state.getByte (BitVec.ofNat 64 a) := by
  rw [set_byte_read, ite_eq_right (fun h => absurd h (ck_bv64_ne ha hb hne))]

theorem ck_setByte_getByte_eq (state : MachineState) (a : Nat) (v : Byte) :
    (state.setByte (BitVec.ofNat 64 a) v).getByte (BitVec.ofNat 64 a) = v := by
  simp only [set_byte_read, ↓reduceIte]

theorem ck_getByte_of_getMem_eq (s1 s2 : MachineState) (a : Nat)
    (h : s1.getMem (BitVec.ofNat 64 (8 * (a / 8))) = s2.getMem (BitVec.ofNat 64 (8 * (a / 8)))) :
    s1.getByte (BitVec.ofNat 64 a) = s2.getByte (BitVec.ofNat 64 a) := by
  simp only [MachineState.getByte, ck_alignToDword_ofNat, h]

theorem ck_setByte_getReg (s : MachineState) (a : Word) (b : Byte) (r : Reg) :
    (s.setByte a b).getReg r = s.getReg r := by
  unfold MachineState.setByte; exact setMem_getReg _ _ _ _

theorem ck_accessValid_1 (a : Nat) (hlt : a + 1 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) 1 = true := by
  unfold accessValid rangeValid
  have ha : a < 2 ^ 64 := by have := ck_mem_eq; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_one, decide_true, Bool.and_true,
    decide_eq_true_eq]
  exact hlt

theorem ck_accessValid_8 (a : Nat) (hal : a % 8 = 0) (hlt : a + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) 8 = true := by
  unfold accessValid rangeValid
  have ha : a < 2 ^ 64 := by have := ck_mem_eq; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, hal, decide_true, Bool.and_true,
    decide_eq_true_eq]
  exact hlt

theorem ck_truncate8_zeroExtend64 (b : Byte) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt b.isLt,
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 64))]

theorem ck_truncate8_ofNat (v : Nat) : (BitVec.ofNat 64 v).truncate 8 = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd v (by decide : 2 ^ 8 ∣ 2 ^ 64)]

theorem ck_zeroExtend64_ofNat (b : Byte) : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 64))]

theorem ck_bytesToNatLE_lt (bs : List Byte) : bytesToNatLE bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => exact Nat.zero_lt_one
  | cons b rest ih =>
    rw [bytesToNatLE, List.length_cons, Nat.mul_succ, Nat.pow_add]
    have hb := b.isLt
    have h258 : 2 ^ 8 = 256 := rfl
    omega

theorem ck_bytesToNatLE_eq_sum (bs : List Byte) :
    bytesToNatLE bs = ∑ j ∈ Finset.range bs.length, (bs[j]!).toNat * 2 ^ (8 * j) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rw [bytesToNatLE, List.length_cons, Finset.sum_range_succ', ih, Finset.mul_sum]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, List.getElem!_cons_zero, Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [List.getElem!_cons_succ, show 8 * (j + 1) = 8 * j + 8 by omega, Nat.pow_add, show 2 ^ 8 = 256 by rfl]
    ring

theorem ck_readBuffer_32_from_bytes (state : MachineState) (ptr : Nat) (bs : List Byte)
    (hlen : bs.length ≤ 32)
    (hlo : ∀ j (hj : j < bs.length), state.getByte (BitVec.ofNat 64 (ptr + j)) = bs[j])
    (hhi : ∀ j, bs.length ≤ j → j < 32 → state.getByte (BitVec.ofNat 64 (ptr + j)) = 0#8) :
    readBuffer state ptr 32 = BitVec.ofNat 256 (bytesToNatLE bs) := by
  unfold readBuffer
  rw [ck_bytesToNatLE_eq_sum]
  apply congrArg (BitVec.ofNat 256)
  have hsplit := (Finset.sum_range_add_sum_Ico (fun j => (state.getByte (BitVec.ofNat 64 (ptr + j))).toNat * 2 ^ (8 * j)) hlen).symm
  rw [hsplit]
  have hzero : ∑ j ∈ Finset.Ico bs.length 32, (state.getByte (BitVec.ofNat 64 (ptr + j))).toNat * 2 ^ (8 * j) = 0 := by
    apply Finset.sum_eq_zero; intro j hj
    have hjm := Finset.mem_Ico.mp hj
    rw [hhi j hjm.1 hjm.2]; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul]
  rw [hzero, Nat.add_zero]
  apply Finset.sum_congr rfl; intro j hj
  have hlt := Finset.mem_range.mp hj
  rw [hlo j hlt, getElem!_pos bs j hlt]

/-! ### Reusable Byte-Copy Loop (`127..132` with `srcReg = .x9`, `195..200` with `srcReg = .x22`) -/

private theorem ck_copy_bytes_loop {base b c : Nat} {srcReg : Reg} {blk : List Instr}
    (hsrc : (srcReg = .x9 ∧ blk = checkBlk_127_131 ∧ base = 130) ∨
            (srcReg = .x22 ∧ blk = checkBlk_195_199 ∧ base = 198))
    (hbm : BlockMatches CommitGolf.Artifact.checkCode base blk)
    (hbltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨base + 5, by rcases hsrc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide⟩) =
      some (.base (.BLTU .x11 .x12 0x1fec#13)))
    (srcBase dstBase n : Nat) (i rem : Nat)
    (hrem_pos : 1 ≤ rem) (hsum : i + rem = n)
    (hsrc_mem : srcBase + n ≤ MEMORY_BYTES) (hdst_mem : dstBase + n ≤ MEMORY_BYTES)
    (hdisj : srcBase + n ≤ dstBase ∨ dstBase + n ≤ srcBase)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hxsrc : state.getReg srcReg = BitVec.ofNat 64 (srcBase + i))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 (dstBase + i))
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 i)
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 n)
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 6)) →
      s'.getReg srcReg = BitVec.ofNat 64 (srcBase + n) →
      s'.getReg .x10 = BitVec.ofNat 64 (dstBase + n) →
      (∀ r, r ∉ [.x6, srcReg, .x10, .x11] → s'.getReg r = state.getReg r) →
      (∀ j < rem, s'.getByte (BitVec.ofNat 64 (dstBase + i + j)) = state.getByte (BitVec.ofNat 64 (srcBase + i + j))) →
      (∀ a, a < 2 ^ 64 → (a < dstBase + i ∨ dstBase + n ≤ a) →
        s'.getByte (BitVec.ofNat 64 a) = state.getByte (BitVec.ofNat 64 a)) →
      (∀ a rLo rHi, a < 2 ^ 64 → rLo % 8 = 0 → rLo ≤ dstBase + i → dstBase + n ≤ rHi →
        (a < rLo ∨ rHi ≤ a) → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' comp c) :
    CheckReach (6 * rem + b) state comp c := by
  have hM := ck_mem_eq
  have hn_lt : n < 2 ^ 64 := by omega
  have hsrc_lt : srcBase + n < 2 ^ 64 := by omega
  have hdst_lt : dstBase + n < 2 ^ 64 := by omega
  have hlin : blk.all isLinearInstr = true := by rcases hsrc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have hlen5 : blk.length = 5 := by rcases hsrc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
  have hbd_pc : 0x1000 + 4 * (base + blk.length) < 2 ^ 64 := by rw [hlen5]; rcases hsrc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
  have hbltu_lt : base + 5 < 570 := by rcases hsrc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
  induction rem generalizing i state with
  | zero => omega
  | succ rem' ih =>
    have hd_lt : dstBase + i < 2 ^ 64 := by omega
    let bVal := state.getByte (BitVec.ofNat 64 (srcBase + i))
    let sBody := blk.foldl execInstrBr state
    let sEnd := execInstrBr sBody (.BLTU .x11 .x12 0x1fec#13)
    have hval : ∀ (k : Nat) (hk : k < blk.length),
        memoryArgumentsValid ((blk.take k).foldl execInstrBr state) blk[k] = true := by
      intro k hk
      rcases hsrc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals
        simp only [checkBlk_127_131, checkBlk_195_199, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take_zero, List.foldl_nil, checkBlk_127_131, checkBlk_195_199, List.getElem_cons_zero,
            memoryArgumentsValid, memAccess, hxsrc, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
          exact ck_accessValid_1 _ (by omega)
        · simp only [checkBlk_127_131, checkBlk_195_199, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx10,
            show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
          exact ck_accessValid_1 _ (by omega)
        · rfl
        · rfl
        · rfl
    have hBody_pc : sBody.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 5)) := by
      rw [pc_foldl_linear blk state hlin, hpc, hlen5, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hBody_reg : ∀ r, r ∉ [.x6, srcReg, .x10, .x11] → sBody.getReg r = state.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved blk state r
        (reg_not_in_block blk [.x6, srcReg, .x10, .x11] (by rcases hsrc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) r hr)
    have hBody_xsrc : sBody.getReg srcReg = BitVec.ofNat 64 (srcBase + (i + 1)) := by
      rcases hsrc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals
        simp only [sBody, checkBlk_127_131, checkBlk_195_199, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hxsrc, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
    have hBody_x10 : sBody.getReg .x10 = BitVec.ofNat 64 (dstBase + (i + 1)) := by
      rcases hsrc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals
        simp only [sBody, checkBlk_127_131, checkBlk_195_199, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hx10, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
    have hBody_x11 : sBody.getReg .x11 = BitVec.ofNat 64 (i + 1) := by
      rcases hsrc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals
        simp only [sBody, checkBlk_127_131, checkBlk_195_199, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hx11, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
    have hBody_x12 : sBody.getReg .x12 = BitVec.ofNat 64 n :=
      (hBody_reg .x12 (by rcases hsrc with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> decide)).trans hx12
    have hEnd_mem : ∀ a, sEnd.getMem a = (state.setByte (BitVec.ofNat 64 (dstBase + i)) bVal).getMem a := by
      intro a
      rw [getMem_execInstrBr_of_no_write sBody _ a rfl]
      rcases hsrc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals
        simp only [sBody, checkBlk_127_131, checkBlk_195_199, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hxsrc, hx10, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero, ck_truncate8_zeroExtend64]
        exact ck_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem]) _ _ a
    have hEnd_byte : ∀ a, sEnd.getByte a = (state.setByte (BitVec.ofNat 64 (dstBase + i)) bVal).getByte a := fun a => by
      simp only [MachineState.getByte, hEnd_mem]
    have hEnd_reg : ∀ r, r ∉ [.x6, srcReg, .x10, .x11] → sEnd.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne sBody _ r (by simp [instrDestReg])).trans (hBody_reg r hr)
    have hEnd_xsrc : sEnd.getReg srcReg = BitVec.ofNat 64 (srcBase + (i + 1)) :=
      (getReg_execInstrBr_of_ne sBody _ srcReg (by rcases hsrc with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> decide)).trans hBody_xsrc
    have hEnd_x10 : sEnd.getReg .x10 = BitVec.ofNat 64 (dstBase + (i + 1)) :=
      (getReg_execInstrBr_of_ne sBody _ .x10 (by decide)).trans hBody_x10
    have hEnd_x11 : sEnd.getReg .x11 = BitVec.ofNat 64 (i + 1) :=
      (getReg_execInstrBr_of_ne sBody _ .x11 (by decide)).trans hBody_x11
    have hEnd_x12 : sEnd.getReg .x12 = BitVec.ofNat 64 n :=
      (getReg_execInstrBr_of_ne sBody _ .x12 (by decide)).trans hBody_x12
    rw [show 6 * (rem' + 1) + b = blk.length + (1 + (6 * rem' + b)) by rw [hlen5]; omega]
    apply checkReach_linear blk hbm hlin hbd_pc state hpc hval
    apply checkReach_single (.BLTU .x11 .x12 0x1fec#13) hbltu_lt hbltu (by simp) sBody hBody_pc rfl
    cases rem' with
    | zero =>
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 6)) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 n) = false :=
          ck_ult_of_ge (by omega) hn_lt (by omega)
        simp only [sEnd, execInstrBr, hBody_x11, hBody_x12, hBody_pc, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
        exact congrArg (BitVec.ofNat 64) (by omega)
      simp only [Nat.mul_zero, Nat.zero_add]
      exact hcont sEnd hEnd_pc (by rw [hEnd_xsrc]; exact congrArg (BitVec.ofNat 64) (by omega))
        (by rw [hEnd_x10]; exact congrArg (BitVec.ofNat 64) (by omega)) hEnd_reg
        (fun j hj => by
          have hj0 : j = 0 := by omega
          subst hj0
          rw [Nat.add_zero, Nat.add_zero, hEnd_byte, ck_setByte_getByte_eq])
        (fun a ha hout => by rw [hEnd_byte, ck_setByte_getByte_of_ne _ a (dstBase + i) bVal ha hd_lt (by omega)])
        (fun a rLo rHi ha hrlo hlo hhi hreg => by
          rw [hEnd_mem, ck_setByte_getMem_of_region_disj _ a (dstBase + i) rLo rHi bVal ha hd_lt hrlo (by omega) hreg])
    | succ rem'' =>
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * base) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 n) = true :=
          ck_ult_of_lt (by omega) hn_lt (by omega)
        simp only [sEnd, execInstrBr, hBody_x11, hBody_x12, hBody_pc, hult, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x1fec#13 = BitVec.ofNat 64 (2 ^ 64 - 20) by decide, ck_ofNat_add]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
        rw [show 0x1000 + 4 * (base + 5) + (2 ^ 64 - 20) = (0x1000 + 4 * base) + 2 ^ 64 by omega, Nat.add_mod_right]
      exact ih (i + 1) (by omega) (by omega) sEnd hEnd_pc hEnd_xsrc hEnd_x10 hEnd_x11 hEnd_x12
        (fun s' hpc' hxsrc' hx10' hreg' hbytes' hout' hmem' =>
          hcont s' hpc' hxsrc' hx10' (fun r hr => (hreg' r hr).trans (hEnd_reg r hr))
            (fun j hj => by
              cases j with
              | zero =>
                simp only [Nat.add_zero]
                rw [hout' (dstBase + i) hd_lt (Or.inl (by omega)), hEnd_byte, ck_setByte_getByte_eq]
              | succ j' =>
                have h1 := hbytes' j' (by omega)
                rw [show dstBase + (i + 1) + j' = dstBase + i + (j' + 1) by omega,
                    show srcBase + (i + 1) + j' = srcBase + i + (j' + 1) by omega] at h1
                rw [h1, hEnd_byte, ck_setByte_getByte_of_ne _ (srcBase + i + (j' + 1)) (dstBase + i) bVal
                  (by omega) hd_lt (by rcases hdisj with h | h <;> omega)])
            (fun a ha hout => (hout' a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr h])).trans
              (by rw [hEnd_byte, ck_setByte_getByte_of_ne _ a (dstBase + i) bVal ha hd_lt (by omega)]))
            (fun a rLo rHi ha hrlo hlo hhi hreg =>
              (hmem' a rLo rHi ha hrlo (by omega) hhi hreg).trans
                (by rw [hEnd_mem, ck_setByte_getMem_of_region_disj _ a (dstBase + i) rLo rHi bVal ha hd_lt hrlo (by omega) hreg])))

/-! ### Phase 1: Copy `k` Input Indices to `SCRATCH_IDX` (`17..23`) -/

private theorem ck_phase1_copy_loop {b c : Nat} (active0 : List Nat) (hact_len : active0.length ≤ LENGTH)
    (u rem : Nat) (hrem_pos : 1 ≤ rem) (hsum : u + rem = active0.length)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 17))
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 u)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 CHECK_IDX_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 active0.length)
    (hidx_in : ∀ i (hi : i < active0.length),
      state.getMem (BitVec.ofNat 64 (CHECK_IDX_BASE + 8 * i)) = BitVec.ofNat 64 active0[i])
    (hidx_done : ∀ i (hi : i < u),
      state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (active0[i]'(by omega)))
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 24) →
      (∀ r, r ∉ [.x6, .x7, .x10, .x20] → s'.getReg r = state.getReg r) →
      (∀ i (hi : i < active0.length),
        s'.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active0[i]) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_IDX ∨ SCRATCH_IDX + 8 * active0.length ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' comp c) :
    CheckReach (7 * rem + b) state comp c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  induction rem generalizing u state with
  | zero => omega
  | succ rem' ih =>
    have hu_lt : u < active0.length := by omega
    let sBody := checkBlk_17_22.foldl execInstrBr state
    let sEnd := execInstrBr sBody (.BLTU .x20 .x27 0x1fe8#13)
    have hval : ∀ (k : Nat) (hk : k < checkBlk_17_22.length),
        memoryArgumentsValid ((checkBlk_17_22.take k).foldl execInstrBr state) checkBlk_17_22[k] = true := by
      intro k hk
      simp only [checkBlk_17_22, List.length_cons, List.length_nil] at hk
      interval_cases k
      · rfl
      · rfl
      · simp only [checkBlk_17_22, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hx20, hx24, show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
          show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
        rw [show CHECK_IDX_BASE + u * 2 ^ 3 = CHECK_IDX_BASE + 8 * u by omega]
        exact ck_accessValid_8 _ (by unfold CHECK_IDX_BASE; omega) (by unfold CHECK_IDX_BASE; omega)
      · rfl
      · simp only [checkBlk_17_22, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hx20, hx19, show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
          show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
        rw [show SCRATCH_IDX + u * 2 ^ 3 = SCRATCH_IDX + 8 * u by omega]
        exact ck_accessValid_8 _ (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega)
      · rfl
    have hBody_pc : sBody.pc = BitVec.ofNat 64 (0x1000 + 4 * 23) := by
      rw [pc_foldl_linear checkBlk_17_22 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
    have hBody_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x20] → sBody.getReg r = state.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved checkBlk_17_22 state r
        (reg_not_in_block checkBlk_17_22 [.x6, .x7, .x10, .x20] (by decide) r hr)
    have hBody_x20 : sBody.getReg .x20 = BitVec.ofNat 64 (u + 1) := by
      simp only [sBody, checkBlk_17_22, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx20, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
    have hBody_x27 : sBody.getReg .x27 = BitVec.ofNat 64 active0.length := (hBody_reg .x27 (by decide)).trans hx27
    have hEnd_mem : ∀ a, sEnd.getMem a = (state.setMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * u)) (BitVec.ofNat 64 active0[u])).getMem a := by
      intro a
      rw [getMem_execInstrBr_of_no_write sBody _ a rfl]
      simp only [sBody, checkBlk_17_22, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx20, hx24, hx19, show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
        show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
      rw [show CHECK_IDX_BASE + u * 2 ^ 3 = CHECK_IDX_BASE + 8 * u by omega,
          show SCRATCH_IDX + u * 2 ^ 3 = SCRATCH_IDX + 8 * u by omega, hidx_in u hu_lt]
      exact ck_setMem_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem]) _ _ a
    have hEnd_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x20] → sEnd.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne sBody _ r (by simp [instrDestReg])).trans (hBody_reg r hr)
    rw [show 7 * (rem' + 1) + b = checkBlk_17_22.length + (1 + (7 * rem' + b)) by
      change 7 * (rem' + 1) + b = 6 + (1 + (7 * rem' + b)); omega]
    apply checkReach_linear checkBlk_17_22 cbm_17_22 (by decide) (by decide) state hpc hval
    apply checkReach_single (.BLTU .x20 .x27 0x1fe8#13) (by decide) cdm_23 (by simp) sBody hBody_pc rfl
    cases rem' with
    | zero =>
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * 24) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (u + 1)) (BitVec.ofNat 64 active0.length) = false :=
          ck_ult_of_ge (by omega) (by omega) (by omega)
        simp only [sEnd, execInstrBr, hBody_x20, hBody_x27, hBody_pc, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      simp only [Nat.mul_zero, Nat.zero_add]
      exact hcont sEnd hEnd_pc hEnd_reg
        (fun i hi => by
          rw [hEnd_mem]
          by_cases hiu : i = u
          · subst hiu; exact MachineState.getMem_setMem_eq
          · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega) (by omega))]
            exact hidx_done i (by omega))
        (fun a ha hout => by
          rw [hEnd_mem, MachineState.getMem_setMem_ne (ck_bv64_ne ha (by unfold SCRATCH_IDX; omega) (by omega))])
    | succ rem'' =>
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * 17) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (u + 1)) (BitVec.ofNat 64 active0.length) = true :=
          ck_ult_of_lt (by omega) (by omega) (by omega)
        simp only [sEnd, execInstrBr, hBody_x20, hBody_x27, hBody_pc, hult, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x1fe8#13 = BitVec.ofNat 64 (2 ^ 64 - 24) by decide, ck_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      exact ih (u + 1) (by omega) (by omega) sEnd hEnd_pc
        ((hEnd_reg .x19 (by decide)).trans hx19)
        ((getReg_execInstrBr_of_ne sBody _ .x20 (by decide)).trans hBody_x20)
        ((hEnd_reg .x24 (by decide)).trans hx24)
        ((hEnd_reg .x27 (by decide)).trans hx27)
        (fun i hi => by
          rw [hEnd_mem, MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold CHECK_IDX_BASE; omega)
            (by unfold SCRATCH_IDX; omega) (by unfold CHECK_IDX_BASE SCRATCH_IDX; omega))]
          exact hidx_in i hi)
        (fun i hi => by
          rw [hEnd_mem]
          by_cases hiu : i = u
          · subst hiu; exact MachineState.getMem_setMem_eq
          · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega) (by omega))]
            exact hidx_done i (by omega))
        (fun s' hpc' hreg' hdone' hout' =>
          hcont s' hpc' (fun r hr => (hreg' r hr).trans (hEnd_reg r hr)) hdone'
            (fun a ha hout => (hout' a ha hout).trans (by
              rw [hEnd_mem, MachineState.getMem_setMem_ne (ck_bv64_ne ha (by unfold SCRATCH_IDX; omega) (by omega))])))

/-! ### Phase 2: 24-Level Octopus Sibling Count (`24..60`) -/

private theorem ck_phase2_inner_count {b c : Nat} (h : Nat) (hh : h < DEPTH)
    (active : List Nat) (hact_lt : ∀ u ∈ active, u < 2 ^ (DEPTH - h)) (hact_len : active.length ≤ LENGTH)
    (mlPre mhPre : Nat)
    (hml_bd : mlPre + (if h < CAP_START then (octopusStep active).2.length else 0) < LENGTH)
    (hmh_bd : mhPre + (if h < CAP_START then 0 else (octopusStep active).2.length) < 128)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 32))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 0)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 0)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 h)
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 active.length)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 mlPre)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 mhPre)
    (hidx : ∀ i (hi : i < active.length),
      state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active[i])
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      let step := octopusStep active
      let mlOut := if h < CAP_START then mlPre + step.2.length else mlPre
      let mhOut := if h < CAP_START then mhPre else mhPre + step.2.length
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 58) →
      s'.getReg .x11 = BitVec.ofNat 64 step.1.length →
      s'.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX →
      s'.getReg .x20 = BitVec.ofNat 64 h →
      s'.getReg .x29 = BitVec.ofNat 64 mlOut →
      s'.getReg .x31 = BitVec.ofNat 64 mhOut →
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x29, .x31] → s'.getReg r = state.getReg r) →
      (∀ i (hi : i < step.1.length),
        s'.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 step.1[i]) →
      (∀ a, a < 2 ^ 64 → a < SCRATCH_IDX → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' comp c) :
    CheckReach (23 * active.length + 1 + b) state comp c := by
  have hM := ck_mem_eq; have hL := ck_len_eq; have hD := ck_depth_eq; have hC := ck_cap_eq
  suffices hgen : ∀ nRem pos nextLen mlCur mhCur nextPre state,
      active.length - pos = nRem → pos ≤ active.length → nextLen ≤ pos →
      mlCur + (if h < CAP_START then (octopusStep (active.drop pos)).2.length else 0) < LENGTH →
      mhCur + (if h < CAP_START then 0 else (octopusStep (active.drop pos)).2.length) < 128 →
      (hnp : nextPre.length = nextLen) →
      state.pc = BitVec.ofNat 64 (0x1000 + 4 * 32) →
      state.getReg .x10 = BitVec.ofNat 64 pos →
      state.getReg .x11 = BitVec.ofNat 64 nextLen →
      state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX →
      state.getReg .x20 = BitVec.ofNat 64 h →
      state.getReg .x22 = BitVec.ofNat 64 active.length →
      state.getReg .x29 = BitVec.ofNat 64 mlCur →
      state.getReg .x31 = BitVec.ofNat 64 mhCur →
      (∀ i, pos ≤ i → ∀ hi : i < active.length,
        state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active[i]) →
      (∀ i (hi : i < nextLen),
        state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (nextPre[i]'(hnp.symm ▸ hi))) →
      (∀ s',
        let step := octopusStep (active.drop pos)
        let mlOut := if h < CAP_START then mlCur + step.2.length else mlCur
        let mhOut := if h < CAP_START then mhCur else mhCur + step.2.length
        let nextOut := nextPre ++ step.1
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 58) →
        s'.getReg .x11 = BitVec.ofNat 64 nextOut.length →
        s'.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX →
        s'.getReg .x20 = BitVec.ofNat 64 h →
        s'.getReg .x29 = BitVec.ofNat 64 mlOut →
        s'.getReg .x31 = BitVec.ofNat 64 mhOut →
        (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x29, .x31] → s'.getReg r = state.getReg r) →
        (∀ i (hi : i < nextOut.length),
          s'.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 nextOut[i]) →
        (∀ a, a < 2 ^ 64 → a < SCRATCH_IDX → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
        CheckReach b s' comp c) →
      CheckReach (23 * nRem + 1 + b) state comp c by
    exact hgen active.length 0 0 mlPre mhPre [] state (Nat.sub_zero _) (Nat.zero_le _) le_rfl
      (by simpa using hml_bd) (by simpa using hmh_bd) rfl hpc hx10 hx11 hx19 hx20 hx22 hx29 hx31
      (fun i _ hi => hidx i hi) (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (fun s' h1 h2 h3 h4 h5 h6 h7 h8 h9 => by simpa only [List.drop_zero, List.nil_append] using hcont s' h1 h2 h3 h4 h5 h6 h7 h8 h9)
  intro nRem
  induction nRem using Nat.strong_induction_on with
  | h nRem ih =>
    intro pos nextLen mlCur mhCur nextPre state hrem_eq hpos_le hnext_le hml_bd hmh_bd hnp
      hpc hx10 hx11 hx19 hx20 hx22 hx29 hx31 hidx_rem hidx_out hcont
    cases nRem with
    | zero =>
      have hpos_eq : pos = active.length := by omega
      have hdrop : active.drop pos = [] := List.drop_eq_nil_of_le (by omega)
      let sBr := execInstrBr state (.BGEU .x10 .x22 0x0068#13)
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 58) := by
        have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 active.length) = false :=
          ck_ult_of_ge (by omega) (by omega) (by omega)
        simp only [sBr, execInstrBr, hx10, hx22, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x0068#13 = BitVec.ofNat 64 104 by decide, ck_ofNat_add]
      have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
      have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
      rw [show 23 * 0 + 1 + b = 1 + b by omega]
      apply checkReach_single (.BGEU .x10 .x22 0x0068#13) (by decide) cdm_32 (by simp) state hpc rfl
      exact hcont sBr hBr_pc
        (by rw [hBr_reg, hx11, hdrop]; simp [octopusStep, hnp])
        ((hBr_reg .x19).trans hx19) ((hBr_reg .x20).trans hx20)
        (by rw [hBr_reg, hx29, hdrop]; simp [octopusStep])
        (by rw [hBr_reg, hx31, hdrop]; simp [octopusStep])
        (fun r _ => hBr_reg r)
        (fun i hi => by
          simp only [hdrop, octopusStep, List.append_nil] at hi ⊢
          rw [hBr_mem]; exact hidx_out i (by omega))
        (fun a _ _ => hBr_mem _)
    | succ nRem' =>
      have hpos_lt : pos < active.length := by omega
      let u := active[pos]'hpos_lt
      have hu_lt : u < 2 ^ (DEPTH - h) := hact_lt u (List.getElem_mem hpos_lt)
      have hu_ltL : u < 2 ^ 24 := lt_of_lt_of_le hu_lt (Nat.pow_le_pow_right (by decide) (by omega))
      -- Push-parent suffix helper from pc = 52
      have hpush : ∀ (s52 : MachineState) (pos' ml' mh' : Nat),
          pos < pos' → pos' ≤ active.length → nextLen + 1 ≤ pos' →
          ml' + (if h < CAP_START then (octopusStep (active.drop pos')).2.length else 0) < LENGTH →
          mh' + (if h < CAP_START then 0 else (octopusStep (active.drop pos')).2.length) < 128 →
          s52.pc = BitVec.ofNat 64 (0x1000 + 4 * 52) →
          s52.getReg .x10 = BitVec.ofNat 64 pos' →
          s52.getReg .x11 = BitVec.ofNat 64 nextLen →
          s52.getReg .x12 = BitVec.ofNat 64 u →
          s52.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX →
          s52.getReg .x20 = BitVec.ofNat 64 h →
          s52.getReg .x22 = BitVec.ofNat 64 active.length →
          s52.getReg .x29 = BitVec.ofNat 64 ml' →
          s52.getReg .x31 = BitVec.ofNat 64 mh' →
          (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x29, .x31] → s52.getReg r = state.getReg r) →
          (∀ a, s52.getMem a = state.getMem a) →
          ((nextPre ++ [u / 2]) ++ (octopusStep (active.drop pos')).1 = nextPre ++ (octopusStep (active.drop pos)).1) →
          ((if h < CAP_START then ml' + (octopusStep (active.drop pos')).2.length else ml') =
            (if h < CAP_START then mlCur + (octopusStep (active.drop pos)).2.length else mlCur)) →
          ((if h < CAP_START then mh' else mh' + (octopusStep (active.drop pos')).2.length) =
            (if h < CAP_START then mhCur else mhCur + (octopusStep (active.drop pos)).2.length)) →
          CheckReach (6 + (23 * (active.length - pos') + 1 + b)) s52 comp c := by
        intro s52 pos' ml' mh' hgt hle hnle hlb hcb hpc52 hx10' hx11' hx12' hx19' hx20' hx22' hx29' hx31'
          hreg52 hmem52 hnext_eq hml_eq hmh_eq
        let sPu := checkBlk_52_56.foldl execInstrBr s52
        let sJ := execInstrBr sPu (.JAL .x0 0x1fff9c#21)
        have hPu_val : ∀ (k : Nat) (hk : k < checkBlk_52_56.length),
            memoryArgumentsValid ((checkBlk_52_56.take k).foldl execInstrBr s52) checkBlk_52_56[k] = true := by
          intro k hk
          simp only [checkBlk_52_56, List.length_cons, List.length_nil] at hk
          interval_cases k
          · rfl
          · rfl
          · rfl
          · simp only [checkBlk_52_56, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
              List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
              MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
              hx11', hx19', show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
              show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
            rw [show SCRATCH_IDX + nextLen * 2 ^ 3 = SCRATCH_IDX + 8 * nextLen by omega]
            exact ck_accessValid_8 _ (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega)
          · rfl
        have hPu_pc : sPu.pc = BitVec.ofNat 64 (0x1000 + 4 * 57) := by
          rw [pc_foldl_linear checkBlk_52_56 s52 (by decide), hpc52, ← BitVec.ofNat_add]; rfl
        have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 32) := by
          simp only [sJ, execInstrBr, setPC_pc, hPu_pc]
          rw [show signExtend21 0x1fff9c#21 = BitVec.ofNat 64 (2 ^ 64 - 100) by decide, ck_ofNat_add]
          apply BitVec.eq_of_toNat_eq; decide
        have hPu_reg : ∀ r, r ∉ [.x6, .x11, .x12] → sPu.getReg r = s52.getReg r := fun r hr =>
          foldl_execInstrBr_getReg_preserved checkBlk_52_56 s52 r
            (reg_not_in_block checkBlk_52_56 [.x6, .x11, .x12] (by decide) r hr)
        have hJ_x11 : sJ.getReg .x11 = BitVec.ofNat 64 (nextLen + 1) := by
          rw [ck_getReg_jal_x0]
          simp only [sPu, checkBlk_52_56, List.foldl_cons, List.foldl_nil, execInstrBr,
            MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hx11', show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
        have hJ_mem : ∀ a, sJ.getMem a = (state.setMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * nextLen)) (BitVec.ofNat 64 (u / 2))).getMem a := by
          intro a
          rw [getMem_execInstrBr_of_no_write sPu _ a rfl]
          simp only [sPu, checkBlk_52_56, List.foldl_cons, List.foldl_nil, execInstrBr,
            setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hx12', hx11', hx19', show (0x01#6).toNat = 1 from rfl, show (0x03#6).toNat = 3 from rfl,
            ck_ofNat_shr _ 1 (by omega : u < 2 ^ 64), ck_ofNat_shl, ck_ofNat_add,
            show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
          rw [show SCRATCH_IDX + nextLen * 2 ^ 3 = SCRATCH_IDX + 8 * nextLen by omega, show u / 2 ^ 1 = u / 2 by omega]
          exact ck_setMem_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hmem52]) _ _ a
        rw [show 6 + (23 * (active.length - pos') + 1 + b) = checkBlk_52_56.length + (1 + (23 * (active.length - pos') + 1 + b)) by
          change 6 + _ = 5 + (1 + _); omega]
        apply checkReach_linear checkBlk_52_56 cbm_52_56 (by decide) (by decide) s52 hpc52 hPu_val
        apply checkReach_single (.JAL .x0 0x1fff9c#21) (by decide) cdm_57 (by simp) sPu hPu_pc rfl
        exact ih (active.length - pos') (by omega) pos' (nextLen + 1) ml' mh' (nextPre ++ [u / 2]) sJ
          rfl hle hnle hlb hcb (by simp [hnp]) hJ_pc
          ((ck_getReg_jal_x0 sPu _ .x10).trans ((hPu_reg .x10 (by decide)).trans hx10'))
          hJ_x11
          ((ck_getReg_jal_x0 sPu _ .x19).trans ((hPu_reg .x19 (by decide)).trans hx19'))
          ((ck_getReg_jal_x0 sPu _ .x20).trans ((hPu_reg .x20 (by decide)).trans hx20'))
          ((ck_getReg_jal_x0 sPu _ .x22).trans ((hPu_reg .x22 (by decide)).trans hx22'))
          ((ck_getReg_jal_x0 sPu _ .x29).trans ((hPu_reg .x29 (by decide)).trans hx29'))
          ((ck_getReg_jal_x0 sPu _ .x31).trans ((hPu_reg .x31 (by decide)).trans hx31'))
          (fun i hi1 hi2 => by
            rw [hJ_mem, MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega) (by omega))]
            exact hidx_rem i (by omega) hi2)
          (fun i hi => by
            rw [hJ_mem]
            by_cases hie : i = nextLen
            · subst hie
              rw [MachineState.getMem_setMem_eq, List.getElem_append_right (by omega : nextPre.length ≤ i)]
              simp [hnp]
            · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega) (by omega)),
                  List.getElem_append_left (by omega)]
              exact hidx_out i (by omega))
          (fun s' hpc' hx11'' hx19'' hx20'' hx29'' hx31'' hreg' hidx' hmem' => by
            exact hcont s' hpc' (by rw [← hnext_eq]; exact hx11'') hx19'' hx20''
              (by rw [← hml_eq]; exact hx29'') (by rw [← hmh_eq]; exact hx31'')
              (fun r hr => (hreg' r hr).trans ((ck_getReg_jal_x0 sPu _ r).trans
                ((hPu_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans (hreg52 r hr))))
              (fun i hi => by
                have hget : ∀ (l1 l2 : List Nat) (hl : l1 = l2) (hi' : i < l2.length),
                    l1[i]'(hl ▸ hi') = l2[i]'hi' := by rintro l _ rfl _; rfl
                exact (hidx' i (hnext_eq ▸ hi)).trans (congrArg (BitVec.ofNat 64) (hget _ _ hnext_eq hi)))
              (fun a ha hlt => (hmem' a ha hlt).trans (by
                rw [hJ_mem, MachineState.getMem_setMem_ne (ck_bv64_ne ha (by unfold SCRATCH_IDX; omega) (by omega))])))
      -- Unpaired sibling-count helper from pc = 45
      have hunpaired : ∀ (s45 : MachineState),
          (octopusStep (active.drop pos) = (u / 2 :: (octopusStep (active.drop (pos + 1))).1, (u ^^^ 1) :: (octopusStep (active.drop (pos + 1))).2)) →
          s45.pc = BitVec.ofNat 64 (0x1000 + 4 * 45) →
          s45.getReg .x10 = BitVec.ofNat 64 pos →
          s45.getReg .x11 = BitVec.ofNat 64 nextLen →
          s45.getReg .x12 = BitVec.ofNat 64 u →
          s45.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX →
          s45.getReg .x20 = BitVec.ofNat 64 h →
          s45.getReg .x22 = BitVec.ofNat 64 active.length →
          s45.getReg .x29 = BitVec.ofNat 64 mlCur →
          s45.getReg .x31 = BitVec.ofNat 64 mhCur →
          (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x29, .x31] → s45.getReg r = state.getReg r) →
          (∀ a, s45.getMem a = state.getMem a) →
          CheckReach (5 + (6 + (23 * (active.length - (pos + 1)) + 1 + b))) s45 comp c := by
        intro s45 hstep_eq hpc45 hx10' hx11' hx12' hx19' hx20' hx22' hx29' hx31' hreg45 hmem45
        have hlen2 : (octopusStep (active.drop pos)).2.length = (octopusStep (active.drop (pos + 1))).2.length + 1 := by
          rw [hstep_eq]; rfl
        let s46 := execInstrBr s45 (.ADDI .x14 .x0 0x011#12)
        let sBh := execInstrBr s46 (.BGEU .x20 .x14 0x0010#13)
        have h46_pc : s46.pc = BitVec.ofNat 64 (0x1000 + 4 * 46) := by simp only [s46, execInstrBr, setPC_pc, hpc45, pc_add_4]
        have h46_x14 : s46.getReg .x14 = 17#64 := by
          simp only [s46, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
            show signExtend12 0x011#12 = 17#64 by decide, ck_bv64_zero64_add]
        have hBh_mem : ∀ a, sBh.getMem a = state.getMem a := fun a =>
          (getMem_execInstrBr_of_no_write s46 _ a rfl).trans ((getMem_execInstrBr_of_no_write s45 _ a rfl).trans (hmem45 a))
        have hBh_reg : ∀ r, r ≠ .x14 → sBh.getReg r = s45.getReg r := fun r hr =>
          (getReg_execInstrBr_of_ne s46 _ r (by simp [instrDestReg])).trans
            (getReg_execInstrBr_of_ne s45 _ r (by simp [instrDestReg, hr.symm]))
        by_cases hcap_flag : h < CAP_START
        · have hBh_pc : sBh.pc = BitVec.ofNat 64 (0x1000 + 4 * 47) := by
            have hult : BitVec.ult (BitVec.ofNat 64 h) 17#64 = true := ck_ult_of_lt (by omega) (by decide) (by omega)
            have hx20_46 : s46.getReg .x20 = BitVec.ofNat 64 h := (getReg_execInstrBr_of_ne s45 _ .x20 (by decide)).trans hx20'
            simp only [sBh, execInstrBr, hx20_46, h46_x14, h46_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
          let sInc := checkBlk_47_48.foldl execInstrBr sBh
          let sJ := execInstrBr sInc (.JAL .x0 0x00000c#21)
          have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 49) := by
            rw [pc_foldl_linear checkBlk_47_48 sBh (by decide), hBh_pc, ← BitVec.ofNat_add]; rfl
          have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 52) := by
            simp only [sJ, execInstrBr, setPC_pc, hInc_pc]
            rw [show signExtend21 0x00000c#21 = BitVec.ofNat 64 12 by decide, ck_ofNat_add]
          have hJ_reg' : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x29, .x31] → sJ.getReg r = state.getReg r := fun r hr =>
            (ck_getReg_jal_x0 sInc _ r).trans ((foldl_execInstrBr_getReg_preserved checkBlk_47_48 sBh r
              (reg_not_in_block checkBlk_47_48 [.x29, .x10] (by decide) r (fun hm => hr (ck_mem_subset _ _ (by decide) hm)))).trans
              ((hBh_reg r (by intro h'; subst h'; exact hr (by decide))).trans (hreg45 r hr)))
          have hJ_mem : ∀ a, sJ.getMem a = state.getMem a := fun a =>
            (getMem_execInstrBr_of_no_write sInc _ a rfl).trans
              ((foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_47_48 sBh a (by decide) (by simp)).trans (hBh_mem a))
          have hJ_x29 : sJ.getReg .x29 = BitVec.ofNat 64 (mlCur + 1) := by
            rw [ck_getReg_jal_x0]
            simp only [sInc, checkBlk_47_48, List.foldl_cons, List.foldl_nil, execInstrBr,
              MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
              hBh_reg .x29 (by decide), hx29', show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
          have hJ_x10 : sJ.getReg .x10 = BitVec.ofNat 64 (pos + 1) := by
            rw [ck_getReg_jal_x0]
            simp only [sInc, checkBlk_47_48, List.foldl_cons, List.foldl_nil, execInstrBr,
              MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
              hBh_reg .x10 (by decide), hx10', show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
          rw [show 5 + (6 + (23 * (active.length - (pos + 1)) + 1 + b)) =
            1 + (1 + (checkBlk_47_48.length + (1 + (6 + (23 * (active.length - (pos + 1)) + 1 + b))))) by
            change 5 + _ = 1 + (1 + (2 + (1 + _))); omega]
          apply checkReach_single (.ADDI .x14 .x0 0x011#12) (by decide) cdm_45 (by simp) s45 hpc45 rfl
          apply checkReach_single (.BGEU .x20 .x14 0x0010#13) (by decide) cdm_46 (by simp) s46 h46_pc rfl
          apply checkReach_linear checkBlk_47_48 cbm_47_48 (by decide) (by decide) sBh hBh_pc
            (fun i hi => by simp only [checkBlk_47_48, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
          apply checkReach_single (.JAL .x0 0x00000c#21) (by decide) cdm_49 (by simp) sInc hInc_pc rfl
          have hInc_pres : ∀ r, r ∉ [.x14, .x29, .x10] → sJ.getReg r = s45.getReg r := fun r hr =>
            (ck_getReg_jal_x0 sInc _ r).trans ((foldl_execInstrBr_getReg_preserved checkBlk_47_48 sBh r
              (reg_not_in_block checkBlk_47_48 [.x29, .x10] (by decide) r (fun hm => hr (ck_mem_subset _ _ (by decide) hm)))).trans
              (hBh_reg r (by intro h'; subst h'; exact hr (by decide))))
          exact hpush sJ (pos + 1) (mlCur + 1) mhCur (by omega) (by omega) (by omega)
            (by simp only [hcap_flag, ↓reduceIte, hlen2] at hml_bd ⊢; omega)
            (by simp only [hcap_flag, ↓reduceIte] at hmh_bd ⊢; exact hmh_bd)
            hJ_pc hJ_x10 ((hInc_pres .x11 (by decide)).trans hx11') ((hInc_pres .x12 (by decide)).trans hx12')
            ((hInc_pres .x19 (by decide)).trans hx19') ((hInc_pres .x20 (by decide)).trans hx20')
            ((hInc_pres .x22 (by decide)).trans hx22') hJ_x29 ((hInc_pres .x31 (by decide)).trans hx31')
            hJ_reg' hJ_mem
            (by rw [hstep_eq, List.append_assoc, List.singleton_append])
            (by simp only [hcap_flag, ↓reduceIte, hlen2]; omega)
            (by simp only [hcap_flag, ↓reduceIte])
        · have hBh_pc : sBh.pc = BitVec.ofNat 64 (0x1000 + 4 * 50) := by
            have hult : BitVec.ult (BitVec.ofNat 64 h) 17#64 = false := ck_ult_of_ge (by omega) (by decide) (by omega)
            have hx20_46 : s46.getReg .x20 = BitVec.ofNat 64 h := (getReg_execInstrBr_of_ne s45 _ .x20 (by decide)).trans hx20'
            simp only [sBh, execInstrBr, hx20_46, h46_x14, h46_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
            rw [show signExtend13 0x0010#13 = BitVec.ofNat 64 16 by decide, ck_ofNat_add]
          let sInc := checkBlk_50_51.foldl execInstrBr sBh
          have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 52) := by
            rw [pc_foldl_linear checkBlk_50_51 sBh (by decide), hBh_pc, ← BitVec.ofNat_add]; rfl
          have hInc_mem : ∀ a, sInc.getMem a = state.getMem a := fun a =>
            (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_50_51 sBh a (by decide) (by simp)).trans (hBh_mem a)
          have hInc_pres : ∀ r, r ∉ [.x14, .x31, .x10] → sInc.getReg r = s45.getReg r := fun r hr =>
            (foldl_execInstrBr_getReg_preserved checkBlk_50_51 sBh r
              (reg_not_in_block checkBlk_50_51 [.x31, .x10] (by decide) r (fun hm => hr (ck_mem_subset _ _ (by decide) hm)))).trans
              (hBh_reg r (by intro h'; subst h'; exact hr (by decide)))
          have hInc_reg' : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x29, .x31] → sInc.getReg r = state.getReg r := fun r hr =>
            (hInc_pres r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans (hreg45 r hr)
          have hInc_x31 : sInc.getReg .x31 = BitVec.ofNat 64 (mhCur + 1) := by
            simp only [sInc, checkBlk_50_51, List.foldl_cons, List.foldl_nil, execInstrBr,
              MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
              hBh_reg .x31 (by decide), hx31', show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
          have hInc_x10 : sInc.getReg .x10 = BitVec.ofNat 64 (pos + 1) := by
            simp only [sInc, checkBlk_50_51, List.foldl_cons, List.foldl_nil, execInstrBr,
              MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
              hBh_reg .x10 (by decide), hx10', show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
          refine checkReach_mono (b1 := 1 + (1 + (checkBlk_50_51.length + (6 + (23 * (active.length - (pos + 1)) + 1 + b))))) ?_
            (by change 1 + (1 + (2 + _)) ≤ 5 + _; omega) le_rfl
          apply checkReach_single (.ADDI .x14 .x0 0x011#12) (by decide) cdm_45 (by simp) s45 hpc45 rfl
          apply checkReach_single (.BGEU .x20 .x14 0x0010#13) (by decide) cdm_46 (by simp) s46 h46_pc rfl
          apply checkReach_linear checkBlk_50_51 cbm_50_51 (by decide) (by decide) sBh hBh_pc
            (fun i hi => by simp only [checkBlk_50_51, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
          exact hpush sInc (pos + 1) mlCur (mhCur + 1) (by omega) (by omega) (by omega)
            (by simp only [hcap_flag, ↓reduceIte] at hml_bd ⊢; exact hml_bd)
            (by simp only [hcap_flag, ↓reduceIte, hlen2] at hmh_bd ⊢; omega)
            hInc_pc hInc_x10 ((hInc_pres .x11 (by decide)).trans hx11') ((hInc_pres .x12 (by decide)).trans hx12')
            ((hInc_pres .x19 (by decide)).trans hx19') ((hInc_pres .x20 (by decide)).trans hx20')
            ((hInc_pres .x22 (by decide)).trans hx22') ((hInc_pres .x29 (by decide)).trans hx29') hInc_x31
            hInc_reg' hInc_mem
            (by rw [hstep_eq, List.append_assoc, List.singleton_append])
            (by simp only [hcap_flag, ↓reduceIte])
            (by simp only [hcap_flag, ↓reduceIte, hlen2]; omega)
      -- Start iteration at 32: BGEU x10 x22 (not taken) -> 33..36 -> 37
      let s33 := execInstrBr state (.BGEU .x10 .x22 0x0068#13)
      let sLd := checkBlk_33_36.foldl execInstrBr s33
      let sOdd := execInstrBr sLd (.BNE .x7 .x0 0x0020#13)
      have h33_pc : s33.pc = BitVec.ofNat 64 (0x1000 + 4 * 33) := by
        have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 active.length) = true := ck_ult_of_lt (by omega) (by omega) hpos_lt
        simp only [s33, execInstrBr, hx10, hx22, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
      have h33_mem : ∀ a, s33.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
      have h33_reg : ∀ r, s33.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
      have hLd_val : ∀ (k : Nat) (hk : k < checkBlk_33_36.length),
          memoryArgumentsValid ((checkBlk_33_36.take k).foldl execInstrBr s33) checkBlk_33_36[k] = true := by
        intro k hk
        simp only [checkBlk_33_36, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · rfl
        · simp only [checkBlk_33_36, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            h33_reg, hx10, hx19, show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
            show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
          rw [show SCRATCH_IDX + pos * 2 ^ 3 = SCRATCH_IDX + 8 * pos by omega]
          exact ck_accessValid_8 _ (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega)
        · rfl
      have hLd_pc : sLd.pc = BitVec.ofNat 64 (0x1000 + 4 * 37) := by
        rw [pc_foldl_linear checkBlk_33_36 s33 (by decide), h33_pc, ← BitVec.ofNat_add]; rfl
      have hLd_mem : ∀ a, sLd.getMem a = state.getMem a := fun a =>
        (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_33_36 s33 a (by decide) (by simp)).trans (h33_mem a)
      have hLd_reg : ∀ r, r ∉ [.x6, .x7, .x12] → sLd.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved checkBlk_33_36 s33 r
          (reg_not_in_block checkBlk_33_36 [.x6, .x7, .x12] (by decide) r hr)).trans (h33_reg r)
      have hLd_x6 : sLd.getReg .x6 = BitVec.ofNat 64 (SCRATCH_IDX + 8 * pos) := by
        simp only [sLd, checkBlk_33_36, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h33_reg, hx10, hx19, show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hLd_x12 : sLd.getReg .x12 = BitVec.ofNat 64 u := by
        simp only [sLd, checkBlk_33_36, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h33_reg, hx10, hx19, show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
          show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
        rw [show SCRATCH_IDX + pos * 2 ^ 3 = SCRATCH_IDX + 8 * pos by omega, h33_mem]
        exact hidx_rem pos le_rfl hpos_lt
      have hLd_x7 : sLd.getReg .x7 = BitVec.ofNat 64 (u % 2) := by
        simp only [sLd, checkBlk_33_36, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h33_reg, hx10, hx19, show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
          show signExtend12 0x000#12 = 0 by decide, show signExtend12 0x001#12 = BitVec.ofNat 64 (2 ^ 1 - 1) by decide,
          ck_bv64_add_zero]
        rw [show SCRATCH_IDX + pos * 2 ^ 3 = SCRATCH_IDX + 8 * pos by omega, h33_mem, hidx_rem pos le_rfl hpos_lt]
        exact ck_ofNat_and_pow2 u 1 (by decide)
      have hOdd_mem : ∀ a, sOdd.getMem a = state.getMem a := fun a => (getMem_execInstrBr_of_no_write sLd _ a rfl).trans (hLd_mem a)
      have hOdd_reg : ∀ r, r ∉ [.x6, .x7, .x12] → sOdd.getReg r = state.getReg r := fun r hr =>
        (getReg_execInstrBr_of_ne sLd _ r (by simp [instrDestReg])).trans (hLd_reg r hr)
      have hOdd_x12 : sOdd.getReg .x12 = BitVec.ofNat 64 u := (getReg_execInstrBr_of_ne sLd _ .x12 (by decide)).trans hLd_x12
      by_cases hev : u % 2 = 0
      · have hOdd_pc : sOdd.pc = BitVec.ofNat 64 (0x1000 + 4 * 38) := by
          have hneq : (BitVec.ofNat 64 (u % 2) != 0#64) = false := by rw [hev]; decide
          simp only [sOdd, execInstrBr, hLd_x7, getReg_x0, hLd_pc, hneq, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
        let s39 := execInstrBr sOdd (.ADDI .x13 .x10 0x001#12)
        let s40 := execInstrBr s39 (.BGEU .x13 .x22 0x0018#13)
        have h39_pc : s39.pc = BitVec.ofNat 64 (0x1000 + 4 * 39) := by simp only [s39, execInstrBr, setPC_pc, hOdd_pc, pc_add_4]
        have h39_x13 : s39.getReg .x13 = BitVec.ofNat 64 (pos + 1) := by
          simp only [s39, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hOdd_reg .x10 (by decide), hx10, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
        have h40_mem : ∀ a, s40.getMem a = state.getMem a := fun a =>
          (getMem_execInstrBr_of_no_write s39 _ a rfl).trans ((getMem_execInstrBr_of_no_write sOdd _ a rfl).trans (hOdd_mem a))
        have h40_reg : ∀ r, r ∉ [.x6, .x7, .x12, .x13] → s40.getReg r = state.getReg r := fun r hr =>
          (getReg_execInstrBr_of_ne s39 _ r (by simp [instrDestReg])).trans
            ((getReg_execInstrBr_of_ne sOdd _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))).trans
              (hOdd_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))
        have h40_x12 : s40.getReg .x12 = BitVec.ofNat 64 u :=
          (getReg_execInstrBr_of_ne s39 _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sOdd _ .x12 (by decide)).trans hOdd_x12)
        by_cases hnext_exists : pos + 1 < active.length
        · have h40_pc : s40.pc = BitVec.ofNat 64 (0x1000 + 4 * 40) := by
            have hx22_39 : s39.getReg .x22 = BitVec.ofNat 64 active.length :=
              (getReg_execInstrBr_of_ne sOdd _ .x22 (by decide)).trans ((hOdd_reg .x22 (by decide)).trans hx22)
            have hult : BitVec.ult (BitVec.ofNat 64 (pos + 1)) (BitVec.ofNat 64 active.length) = true :=
              ck_ult_of_lt (by omega) (by omega) hnext_exists
            simp only [s40, execInstrBr, h39_x13, hx22_39, h39_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
          let v := active[pos + 1]'hnext_exists
          have hv_lt : v < 2 ^ 24 := lt_of_lt_of_le (hact_lt v (List.getElem_mem hnext_exists)) (Nat.pow_le_pow_right (by decide) (by omega))
          have h40_x6 : s40.getReg .x6 = BitVec.ofNat 64 (SCRATCH_IDX + 8 * pos) :=
            (getReg_execInstrBr_of_ne s39 _ .x6 (by decide)).trans ((getReg_execInstrBr_of_ne sOdd _ .x6 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x6 (by decide)).trans hLd_x6))
          let sPc := checkBlk_40_41.foldl execInstrBr s40
          let sBne := execInstrBr sPc (.BNE .x14 .x15 0x000c#13)
          have hPc_val : ∀ (k : Nat) (hk : k < checkBlk_40_41.length),
              memoryArgumentsValid ((checkBlk_40_41.take k).foldl execInstrBr s40) checkBlk_40_41[k] = true := by
            intro k hk
            simp only [checkBlk_40_41, List.length_cons, List.length_nil] at hk
            interval_cases k
            · simp only [List.take_zero, List.foldl_nil, checkBlk_40_41, List.getElem_cons_zero,
                memoryArgumentsValid, memAccess, h40_x6, show signExtend12 0x008#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add]
              exact ck_accessValid_8 _ (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega)
            · rfl
          have hPc_pc : sPc.pc = BitVec.ofNat 64 (0x1000 + 4 * 42) := by
            rw [pc_foldl_linear checkBlk_40_41 s40 (by decide), h40_pc, ← BitVec.ofNat_add]; rfl
          have hPc_x14 : sPc.getReg .x14 = BitVec.ofNat 64 v := by
            simp only [sPc, checkBlk_40_41, List.foldl_cons, List.foldl_nil, execInstrBr,
              MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
              h40_x6, show signExtend12 0x008#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add, h40_mem]
            rw [show SCRATCH_IDX + 8 * pos + 8 = SCRATCH_IDX + 8 * (pos + 1) by omega]
            exact hidx_rem (pos + 1) (by omega) hnext_exists
          have hPc_x15 : sPc.getReg .x15 = BitVec.ofNat 64 (u + 1) := by
            simp only [sPc, checkBlk_40_41, List.foldl_cons, List.foldl_nil, execInstrBr,
              MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
              h40_x12, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
          have hBne_mem : ∀ a, sBne.getMem a = state.getMem a := fun a =>
            (getMem_execInstrBr_of_no_write sPc _ a rfl).trans
              ((foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_40_41 s40 a (by decide) (by simp)).trans (h40_mem a))
          have hBne_reg : ∀ r, r ∉ [.x6, .x7, .x12, .x13, .x14, .x15] → sBne.getReg r = state.getReg r := fun r hr =>
            (getReg_execInstrBr_of_ne sPc _ r (by simp [instrDestReg])).trans
              ((foldl_execInstrBr_getReg_preserved checkBlk_40_41 s40 r
                (reg_not_in_block checkBlk_40_41 [.x14, .x15] (by decide) r (fun hm => hr (ck_mem_subset _ _ (by decide) hm)))).trans
                (h40_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))
          have hBne_x12 : sBne.getReg .x12 = BitVec.ofNat 64 u :=
            (getReg_execInstrBr_of_ne sPc _ .x12 (by decide)).trans
              ((foldl_execInstrBr_getReg_preserved checkBlk_40_41 s40 .x12 (by decide)).trans h40_x12)
          have hdrop2 : active.drop pos = u :: v :: active.drop (pos + 2) := by
            rw [List.drop_eq_getElem_cons hpos_lt, List.drop_eq_getElem_cons hnext_exists]
          by_cases hpair : v = u + 1
          · have hstep_eq : octopusStep (active.drop pos) =
                (u / 2 :: (octopusStep (active.drop (pos + 2))).1, (octopusStep (active.drop (pos + 2))).2) := by
              rw [hdrop2, octopusStep]; dsimp only [u, v] at hev hpair ⊢; simp only [hev, hpair, and_self, ↓reduceIte]
            have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 43) := by
              have hneq : (BitVec.ofNat 64 v != BitVec.ofNat 64 (u + 1)) = false := by rw [hpair]; simp
              simp only [sBne, execInstrBr, hPc_x14, hPc_x15, hPc_pc, hneq, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
            let s43 := execInstrBr sBne (.ADDI .x10 .x10 0x002#12)
            let s44 := execInstrBr s43 (.JAL .x0 0x000020#21)
            have h43_pc : s43.pc = BitVec.ofNat 64 (0x1000 + 4 * 44) := by simp only [s43, execInstrBr, setPC_pc, hBne_pc, pc_add_4]
            have h44_pc : s44.pc = BitVec.ofNat 64 (0x1000 + 4 * 52) := by
              simp only [s44, execInstrBr, setPC_pc, h43_pc]
              rw [show signExtend21 0x000020#21 = BitVec.ofNat 64 32 by decide, ck_ofNat_add]
            have h44_mem : ∀ a, s44.getMem a = state.getMem a := fun a =>
              (getMem_execInstrBr_of_no_write s43 _ a rfl).trans ((getMem_execInstrBr_of_no_write sBne _ a rfl).trans (hBne_mem a))
            have h44_x10 : s44.getReg .x10 = BitVec.ofNat 64 (pos + 2) := by
              rw [ck_getReg_jal_x0]
              simp only [s43, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                hBne_reg .x10 (by decide), hx10, show signExtend12 0x002#12 = BitVec.ofNat 64 2 by decide, ck_ofNat_add]
            have h44_pres : ∀ r, r ∉ [.x6, .x7, .x10, .x12, .x13, .x14, .x15] → s44.getReg r = state.getReg r := fun r hr =>
              (ck_getReg_jal_x0 s43 _ r).trans
                ((getReg_execInstrBr_of_ne sBne _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))).trans
                  (hBne_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))
            refine checkReach_mono (b1 := 1 + (checkBlk_33_36.length + (1 + (1 + (1 + (checkBlk_40_41.length +
              (1 + (1 + (1 + (6 + (23 * (active.length - (pos + 2)) + 1 + b))))))))))) ?_
              (by change 1 + (4 + (1 + (1 + (1 + (2 + (1 + (1 + (1 + (6 + _))))))))) ≤ _; omega) le_rfl
            apply checkReach_single (.BGEU .x10 .x22 0x0068#13) (by decide) cdm_32 (by simp) state hpc rfl
            apply checkReach_linear checkBlk_33_36 cbm_33_36 (by decide) (by decide) s33 h33_pc hLd_val
            apply checkReach_single (.BNE .x7 .x0 0x0020#13) (by decide) cdm_37 (by simp) sLd hLd_pc rfl
            apply checkReach_single (.ADDI .x13 .x10 0x001#12) (by decide) cdm_38 (by simp) sOdd hOdd_pc rfl
            apply checkReach_single (.BGEU .x13 .x22 0x0018#13) (by decide) cdm_39 (by simp) s39 h39_pc rfl
            apply checkReach_linear checkBlk_40_41 cbm_40_41 (by decide) (by decide) s40 h40_pc hPc_val
            apply checkReach_single (.BNE .x14 .x15 0x000c#13) (by decide) cdm_42 (by simp) sPc hPc_pc rfl
            apply checkReach_single (.ADDI .x10 .x10 0x002#12) (by decide) cdm_43 (by simp) sBne hBne_pc rfl
            apply checkReach_single (.JAL .x0 0x000020#21) (by decide) cdm_44 (by simp) s43 h43_pc rfl
            exact hpush s44 (pos + 2) mlCur mhCur (by omega) (by omega) (by omega)
              (by rw [hstep_eq] at hml_bd; exact hml_bd) (by rw [hstep_eq] at hmh_bd; exact hmh_bd)
              h44_pc h44_x10 ((h44_pres .x11 (by decide)).trans hx11)
              ((ck_getReg_jal_x0 s43 _ .x12).trans ((getReg_execInstrBr_of_ne sBne _ .x12 (by decide)).trans hBne_x12))
              ((h44_pres .x19 (by decide)).trans hx19) ((h44_pres .x20 (by decide)).trans hx20)
              ((h44_pres .x22 (by decide)).trans hx22) ((h44_pres .x29 (by decide)).trans hx29)
              ((h44_pres .x31 (by decide)).trans hx31)
              (fun r hr => h44_pres r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))) h44_mem
              (by rw [hstep_eq, List.append_assoc, List.singleton_append])
              (by rw [hstep_eq]) (by rw [hstep_eq])
          · have hstep_eq : octopusStep (active.drop pos) =
                (u / 2 :: (octopusStep (active.drop (pos + 1))).1, (u ^^^ 1) :: (octopusStep (active.drop (pos + 1))).2) := by
              rw [hdrop2, octopusStep, List.drop_eq_getElem_cons hnext_exists]
              have hnot : ¬ (u % 2 = 0 ∧ v = u + 1) := fun h' => hpair h'.2
              dsimp only [u, v] at hnot ⊢; simp only [hnot, ↓reduceIte]
            have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 45) := by
              have hneq : (BitVec.ofNat 64 v != BitVec.ofNat 64 (u + 1)) = true := by
                simp only [bne_iff_ne]; exact ck_bv64_ne (by omega) (by omega) hpair
              simp only [sBne, execInstrBr, hPc_x14, hPc_x15, hPc_pc, hneq, ↓reduceIte, setPC_pc]
              rw [show signExtend13 0x000c#13 = BitVec.ofNat 64 12 by decide, ck_ofNat_add]
            refine checkReach_mono (b1 := 1 + (checkBlk_33_36.length + (1 + (1 + (1 + (checkBlk_40_41.length +
              (1 + (5 + (6 + (23 * (active.length - (pos + 1)) + 1 + b)))))))))) ?_
              (by change 1 + (4 + (1 + (1 + (1 + (2 + (1 + (5 + (6 + _)))))))) ≤ _; omega) le_rfl
            apply checkReach_single (.BGEU .x10 .x22 0x0068#13) (by decide) cdm_32 (by simp) state hpc rfl
            apply checkReach_linear checkBlk_33_36 cbm_33_36 (by decide) (by decide) s33 h33_pc hLd_val
            apply checkReach_single (.BNE .x7 .x0 0x0020#13) (by decide) cdm_37 (by simp) sLd hLd_pc rfl
            apply checkReach_single (.ADDI .x13 .x10 0x001#12) (by decide) cdm_38 (by simp) sOdd hOdd_pc rfl
            apply checkReach_single (.BGEU .x13 .x22 0x0018#13) (by decide) cdm_39 (by simp) s39 h39_pc rfl
            apply checkReach_linear checkBlk_40_41 cbm_40_41 (by decide) (by decide) s40 h40_pc hPc_val
            apply checkReach_single (.BNE .x14 .x15 0x000c#13) (by decide) cdm_42 (by simp) sPc hPc_pc rfl
            exact hunpaired sBne hstep_eq hBne_pc
              ((hBne_reg .x10 (by decide)).trans hx10) ((hBne_reg .x11 (by decide)).trans hx11) hBne_x12
              ((hBne_reg .x19 (by decide)).trans hx19) ((hBne_reg .x20 (by decide)).trans hx20)
              ((hBne_reg .x22 (by decide)).trans hx22) ((hBne_reg .x29 (by decide)).trans hx29)
              ((hBne_reg .x31 (by decide)).trans hx31)
              (fun r hr => hBne_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))) hBne_mem
        · have hdrop1 : active.drop pos = [u] := by
            rw [List.drop_eq_getElem_cons hpos_lt, List.drop_eq_nil_of_le (by omega)]
          have hstep_eq : octopusStep (active.drop pos) =
              (u / 2 :: (octopusStep (active.drop (pos + 1))).1, (u ^^^ 1) :: (octopusStep (active.drop (pos + 1))).2) := by
            rw [hdrop1, List.drop_eq_nil_of_le (by omega)]; dsimp only [u]; simp [octopusStep]
          have h40_pc : s40.pc = BitVec.ofNat 64 (0x1000 + 4 * 45) := by
            have hx22_39 : s39.getReg .x22 = BitVec.ofNat 64 active.length :=
              (getReg_execInstrBr_of_ne sOdd _ .x22 (by decide)).trans ((hOdd_reg .x22 (by decide)).trans hx22)
            have hult : BitVec.ult (BitVec.ofNat 64 (pos + 1)) (BitVec.ofNat 64 active.length) = false :=
              ck_ult_of_ge (by omega) (by omega) (by omega)
            simp only [s40, execInstrBr, h39_x13, hx22_39, h39_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
            rw [show signExtend13 0x0018#13 = BitVec.ofNat 64 24 by decide, ck_ofNat_add]
          refine checkReach_mono (b1 := 1 + (checkBlk_33_36.length + (1 + (1 + (1 + (5 + (6 + (23 * (active.length - (pos + 1)) + 1 + b)))))))) ?_
            (by change 1 + (4 + (1 + (1 + (1 + (5 + (6 + _)))))) ≤ _; omega) le_rfl
          apply checkReach_single (.BGEU .x10 .x22 0x0068#13) (by decide) cdm_32 (by simp) state hpc rfl
          apply checkReach_linear checkBlk_33_36 cbm_33_36 (by decide) (by decide) s33 h33_pc hLd_val
          apply checkReach_single (.BNE .x7 .x0 0x0020#13) (by decide) cdm_37 (by simp) sLd hLd_pc rfl
          apply checkReach_single (.ADDI .x13 .x10 0x001#12) (by decide) cdm_38 (by simp) sOdd hOdd_pc rfl
          apply checkReach_single (.BGEU .x13 .x22 0x0018#13) (by decide) cdm_39 (by simp) s39 h39_pc rfl
          exact hunpaired s40 hstep_eq h40_pc
            ((h40_reg .x10 (by decide)).trans hx10) ((h40_reg .x11 (by decide)).trans hx11) h40_x12
            ((h40_reg .x19 (by decide)).trans hx19) ((h40_reg .x20 (by decide)).trans hx20)
            ((h40_reg .x22 (by decide)).trans hx22) ((h40_reg .x29 (by decide)).trans hx29)
            ((h40_reg .x31 (by decide)).trans hx31)
            (fun r hr => h40_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))) h40_mem
      · have hstep_eq : octopusStep (active.drop pos) =
            (u / 2 :: (octopusStep (active.drop (pos + 1))).1, (u ^^^ 1) :: (octopusStep (active.drop (pos + 1))).2) := by
          rw [List.drop_eq_getElem_cons hpos_lt]
          cases htl : active.drop (pos + 1) with
          | nil => dsimp only [u]; simp [octopusStep]
          | cons v rest =>
            have hnot : ¬ (u % 2 = 0 ∧ v = u + 1) := fun h' => hev h'.1
            dsimp only [u] at hnot ⊢; simp only [octopusStep, hnot, ↓reduceIte]
        have hOdd_pc : sOdd.pc = BitVec.ofNat 64 (0x1000 + 4 * 45) := by
          have hu1 : u % 2 = 1 := by omega
          have hneq : (BitVec.ofNat 64 (u % 2) != 0#64) = true := by rw [hu1]; decide
          simp only [sOdd, execInstrBr, hLd_x7, getReg_x0, hLd_pc, hneq, ↓reduceIte, setPC_pc]
          rw [show signExtend13 0x0020#13 = BitVec.ofNat 64 32 by decide, ck_ofNat_add]
        refine checkReach_mono (b1 := 1 + (checkBlk_33_36.length + (1 + (5 + (6 + (23 * (active.length - (pos + 1)) + 1 + b)))))) ?_
          (by change 1 + (4 + (1 + (5 + (6 + _)))) ≤ _; omega) le_rfl
        apply checkReach_single (.BGEU .x10 .x22 0x0068#13) (by decide) cdm_32 (by simp) state hpc rfl
        apply checkReach_linear checkBlk_33_36 cbm_33_36 (by decide) (by decide) s33 h33_pc hLd_val
        apply checkReach_single (.BNE .x7 .x0 0x0020#13) (by decide) cdm_37 (by simp) sLd hLd_pc rfl
        exact hunpaired sOdd hstep_eq hOdd_pc
          ((hOdd_reg .x10 (by decide)).trans hx10) ((hOdd_reg .x11 (by decide)).trans hx11) hOdd_x12
          ((hOdd_reg .x19 (by decide)).trans hx19) ((hOdd_reg .x20 (by decide)).trans hx20)
          ((hOdd_reg .x22 (by decide)).trans hx22) ((hOdd_reg .x29 (by decide)).trans hx29)
          ((hOdd_reg .x31 (by decide)).trans hx31)
          (fun r hr => hOdd_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))) hOdd_mem

private theorem ck_phase2_outer_count {b c : Nat} (active0 : List Nat)
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (hrem h : Nat) (hsum : h + hrem = DEPTH)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 28))
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 h)
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 (activeAt active0 h).length)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 (∑ d ∈ Finset.range (min h CAP_START), (sibsAt active0 d).length))
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 (∑ d ∈ Finset.Ico CAP_START (max h CAP_START), (sibsAt active0 d).length))
    (hidx : ∀ i (hi : i < (activeAt active0 h).length),
      state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (activeAt active0 h)[i])
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 61) →
      s'.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX →
      s'.getReg .x29 = BitVec.ofNat 64 (mLow active0) →
      s'.getReg .x31 = BitVec.ofNat 64 (mHigh active0) →
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x20, .x22, .x29, .x31] → s'.getReg r = state.getReg r) →
      (∀ a, a < 2 ^ 64 → a < SCRATCH_IDX → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' comp c) :
    CheckReach (23 * (∑ d ∈ Finset.range hrem, 2 ^ (DEPTH - (h + d))) + 8 * hrem + 2 + b) state comp c := by
  have hM := ck_mem_eq; have hL := ck_len_eq; have hD := ck_depth_eq; have hC := ck_cap_eq
  have hbounds := octopus_universal_bounds hsort hlt
  induction hrem generalizing h state with
  | zero =>
    have hh_eq : h = DEPTH := by omega
    let s29 := execInstrBr state (.ADDI .x6 .x0 0x018#12)
    let sBr := execInstrBr s29 (.BGEU .x20 .x6 0x0080#13)
    have h29_pc : s29.pc = BitVec.ofNat 64 (0x1000 + 4 * 29) := by simp only [s29, execInstrBr, setPC_pc, hpc, pc_add_4]
    have h29_x6 : s29.getReg .x6 = 24#64 := by
      simp only [s29, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x018#12 = 24#64 by decide, ck_bv64_zero64_add]
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 61) := by
      have hx20' : s29.getReg .x20 = BitVec.ofNat 64 DEPTH := by rw [getReg_execInstrBr_of_ne state _ .x20 (by decide), hx20, hh_eq]
      have hult : BitVec.ult (BitVec.ofNat 64 DEPTH) 24#64 = false := by decide
      simp only [sBr, execInstrBr, hx20', h29_x6, h29_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0080#13 = BitVec.ofNat 64 128 by decide, ck_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s29 _ a rfl).trans (getMem_execInstrBr_of_no_write state _ a rfl)
    have hBr_reg : ∀ r, r ≠ .x6 → sBr.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne s29 _ r (by simp [instrDestReg])).trans
        (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg, hr.symm]))
    simp only [Finset.range_zero, Finset.sum_empty, Nat.mul_zero, Nat.zero_add]
    rw [show 2 + b = 1 + (1 + b) by omega]
    apply checkReach_single (.ADDI .x6 .x0 0x018#12) (by decide) cdm_28 (by simp) state hpc rfl
    apply checkReach_single (.BGEU .x20 .x6 0x0080#13) (by decide) cdm_29 (by simp) s29 h29_pc rfl
    exact hcont sBr hBr_pc ((hBr_reg .x19 (by decide)).trans hx19)
      (by rw [hBr_reg .x29 (by decide), hx29, hh_eq]; unfold mLow; simp [hD, hC])
      (by rw [hBr_reg .x31 (by decide), hx31, hh_eq]; unfold mHigh; simp [hD, hC])
      (fun r hr => hBr_reg r (by intro h'; subst h'; exact hr (by decide)))
      (fun a _ _ => hBr_mem _)
  | succ hrem' ih =>
    have hh_lt : h < DEPTH := by omega
    have hact_cur_lt : ∀ u ∈ activeAt active0 h, u < 2 ^ (DEPTH - h) := activeAt_lt hlt h (by omega)
    have hact_cur_len : (activeAt active0 h).length ≤ 2 ^ (DEPTH - h) := activeAt_length_le_pow hsort hlt h (by omega)
    have hact_leL : (activeAt active0 h).length ≤ LENGTH := by
      have : 2 ^ (DEPTH - h) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega); omega
    let s29 := execInstrBr state (.ADDI .x6 .x0 0x018#12)
    let sBr := execInstrBr s29 (.BGEU .x20 .x6 0x0080#13)
    let sSt := checkBlk_30_31.foldl execInstrBr sBr
    have h29_pc : s29.pc = BitVec.ofNat 64 (0x1000 + 4 * 29) := by simp only [s29, execInstrBr, setPC_pc, hpc, pc_add_4]
    have h29_x6 : s29.getReg .x6 = 24#64 := by
      simp only [s29, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x018#12 = 24#64 by decide, ck_bv64_zero64_add]
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 30) := by
      have hx20' : s29.getReg .x20 = BitVec.ofNat 64 h := (getReg_execInstrBr_of_ne state _ .x20 (by decide)).trans hx20
      have hult : BitVec.ult (BitVec.ofNat 64 h) 24#64 = true := ck_ult_of_lt (by omega) (by decide) (by omega)
      simp only [sBr, execInstrBr, hx20', h29_x6, h29_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hSt_pc : sSt.pc = BitVec.ofNat 64 (0x1000 + 4 * 32) := by
      rw [pc_foldl_linear checkBlk_30_31 sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hSt_mem : ∀ a, sSt.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_30_31 sBr a (by decide) (by simp)).trans
        ((getMem_execInstrBr_of_no_write s29 _ a rfl).trans (getMem_execInstrBr_of_no_write state _ a rfl))
    have hSt_reg : ∀ r, r ∉ [.x6, .x10, .x11] → sSt.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved checkBlk_30_31 sBr r
        (reg_not_in_block checkBlk_30_31 [.x10, .x11] (by decide) r (fun hm => hr (ck_mem_subset _ _ (by decide) hm)))).trans
        ((getReg_execInstrBr_of_ne s29 _ r (by simp [instrDestReg])).trans
          (getReg_execInstrBr_of_ne state _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))))
    have hSt_x10 : sSt.getReg .x10 = BitVec.ofNat 64 0 := by
      simp only [sSt, checkBlk_30_31, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide]; rfl
    have hSt_x11 : sSt.getReg .x11 = BitVec.ofNat 64 0 := by
      simp only [sSt, checkBlk_30_31, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide]; rfl
    have hml_step : (∑ d ∈ Finset.range (min h CAP_START), (sibsAt active0 d).length) +
        (if h < CAP_START then (sibsAt active0 h).length else 0) =
        ∑ d ∈ Finset.range (min (h + 1) CAP_START), (sibsAt active0 d).length := by
      by_cases hc : h < CAP_START
      · simp only [hc, ↓reduceIte, show min h CAP_START = h by omega, show min (h + 1) CAP_START = h + 1 by omega, Finset.sum_range_succ]
      · simp only [hc, ↓reduceIte, Nat.add_zero, show min h CAP_START = CAP_START by omega, show min (h + 1) CAP_START = CAP_START by omega]
    have hmh_step : (∑ d ∈ Finset.Ico CAP_START (max h CAP_START), (sibsAt active0 d).length) +
        (if h < CAP_START then 0 else (sibsAt active0 h).length) =
        ∑ d ∈ Finset.Ico CAP_START (max (h + 1) CAP_START), (sibsAt active0 d).length := by
      by_cases hc : h < CAP_START
      · simp only [hc, ↓reduceIte, Nat.add_zero, show max h CAP_START = CAP_START by omega, show max (h + 1) CAP_START = CAP_START by omega]
      · simp only [hc, ↓reduceIte, show max h CAP_START = h by omega, show max (h + 1) CAP_START = h + 1 by omega]
        rw [Finset.sum_Ico_succ_top (by omega)]
    have hml_le_total : (∑ d ∈ Finset.range (min (h + 1) CAP_START), (sibsAt active0 d).length) ≤ mLow active0 := by
      unfold mLow; exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.min_le_right _ _))
    have hmh_le_total : (∑ d ∈ Finset.Ico CAP_START (max (h + 1) CAP_START), (sibsAt active0 d).length) ≤ mHigh active0 := by
      unfold mHigh; exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))
    have hsum_split : ∑ d ∈ Finset.range (hrem' + 1), 2 ^ (DEPTH - (h + d)) =
        2 ^ (DEPTH - h) + ∑ d ∈ Finset.range hrem', 2 ^ (DEPTH - (h + 1 + d)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [Nat.add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro d _
      rw [show h + (d + 1) = h + 1 + d by omega]
    refine checkReach_mono (b1 := 1 + (1 + (checkBlk_30_31.length + (23 * (activeAt active0 h).length + 1 +
      (checkBlk_58_59.length + (1 + (23 * (∑ d ∈ Finset.range hrem', 2 ^ (DEPTH - (h + 1 + d))) + 8 * hrem' + 2 + b))))))) ?_
      (by rw [hsum_split]; change 1 + (1 + (2 + (23 * (activeAt active0 h).length + 1 + (2 + (1 + _))))) ≤ _; omega) le_rfl
    apply checkReach_single (.ADDI .x6 .x0 0x018#12) (by decide) cdm_28 (by simp) state hpc rfl
    apply checkReach_single (.BGEU .x20 .x6 0x0080#13) (by decide) cdm_29 (by simp) s29 h29_pc rfl
    apply checkReach_linear checkBlk_30_31 cbm_30_31 (by decide) (by decide) sBr hBr_pc
      (fun i hi => by simp only [checkBlk_30_31, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_phase2_inner_count h hh_lt (activeAt active0 h) hact_cur_lt hact_leL
      (∑ d ∈ Finset.range (min h CAP_START), (sibsAt active0 d).length)
      (∑ d ∈ Finset.Ico CAP_START (max h CAP_START), (sibsAt active0 d).length)
      (by change _ + (if h < CAP_START then (sibsAt active0 h).length else 0) < _; rw [hml_step]; exact lt_of_le_of_lt hml_le_total hbounds.1)
      (by change _ + (if h < CAP_START then 0 else (sibsAt active0 h).length) < _; rw [hmh_step]; exact lt_of_le_of_lt hmh_le_total hbounds.2.1)
      sSt hSt_pc hSt_x10 hSt_x11
      ((hSt_reg .x19 (by decide)).trans hx19) ((hSt_reg .x20 (by decide)).trans hx20)
      ((hSt_reg .x22 (by decide)).trans hx22) ((hSt_reg .x29 (by decide)).trans hx29)
      ((hSt_reg .x31 (by decide)).trans hx31)
      (fun i hi => (hSt_mem _).trans (hidx i hi))
    intro sIn step mlOut mhOut hIn_pc hIn_x11 hIn_x19 hIn_x20 hIn_x29 hIn_x31 hIn_reg hIn_idx hIn_mem
    dsimp only [step, mlOut, mhOut] at hIn_x11 hIn_x29 hIn_x31 hIn_idx
    let sEnd := checkBlk_58_59.foldl execInstrBr sIn
    let sJ := execInstrBr sEnd (.JAL .x0 0x1fff80#21)
    have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * 60) := by
      rw [pc_foldl_linear checkBlk_58_59 sIn (by decide), hIn_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 28) := by
      simp only [sJ, execInstrBr, setPC_pc, hEnd_pc]
      rw [show signExtend21 0x1fff80#21 = BitVec.ofNat 64 (2 ^ 64 - 128) by decide, ck_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    have hJ_mem : ∀ a, sJ.getMem a = sIn.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sEnd _ a rfl).trans
        (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_58_59 sIn a (by decide) (by simp))
    have hJ_reg : ∀ r, r ∉ [.x20, .x22] → sJ.getReg r = sIn.getReg r := fun r hr =>
      (ck_getReg_jal_x0 sEnd _ r).trans
        (foldl_execInstrBr_getReg_preserved checkBlk_58_59 sIn r
          (reg_not_in_block checkBlk_58_59 [.x20, .x22] (by decide) r hr))
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (h + 1) := by
      rw [ck_getReg_jal_x0]
      simp only [sEnd, checkBlk_58_59, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hIn_x20, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
    have hJ_x22 : sJ.getReg .x22 = BitVec.ofNat 64 (activeAt active0 (h + 1)).length := by
      rw [ck_getReg_jal_x0]
      simp only [sEnd, checkBlk_58_59, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hIn_x11, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]; rfl
    apply checkReach_linear checkBlk_58_59 cbm_58_59 (by decide) (by decide) sIn hIn_pc
      (fun i hi => by simp only [checkBlk_58_59, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply checkReach_single (.JAL .x0 0x1fff80#21) (by decide) cdm_60 (by simp) sEnd hEnd_pc rfl
    exact ih (h + 1) (by omega) sJ hJ_pc
      ((hJ_reg .x19 (by decide)).trans hIn_x19) hJ_x20 hJ_x22
      (by rw [hJ_reg .x29 (by decide), hIn_x29]; exact congrArg (BitVec.ofNat 64) (by by_cases hc : h < CAP_START <;> simp only [hc, ↓reduceIte, Nat.add_zero] at hml_step ⊢; exact hml_step; exact hml_step))
      (by rw [hJ_reg .x31 (by decide), hIn_x31]; exact congrArg (BitVec.ofNat 64) (by by_cases hc : h < CAP_START <;> simp only [hc, ↓reduceIte, Nat.add_zero] at hmh_step ⊢; exact hmh_step; exact hmh_step))
      (fun i hi => (hJ_mem _).trans (hIn_idx i hi))
      (fun s' hpc' hx19' hx29' hx31' hreg' hmem' =>
        hcont s' hpc' hx19' hx29' hx31'
          (fun r hr => (hreg' r hr).trans ((hJ_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
            ((hIn_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
              (hSt_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))))
          (fun a ha hlt => (hmem' a ha hlt).trans ((hJ_mem _).trans ((hIn_mem a ha hlt).trans (hSt_mem _)))))

/-! ### Phase 3a: Expected Proof Length Check (`61..83`) -/

private theorem ck_ofNat_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

private theorem ck_phase3_len_check {b c : Nat} (k ml mh proofLen : Nat)
    (hk_pos : 1 ≤ k) (_hk_le : k ≤ LENGTH) (hml : ml < LENGTH) (_hmh : mh < 128)
    (hplen_le : proofLen ≤ 48 * LENGTH)
    (hexp_le : expectedProofLen k ml mh ≤ 48 * LENGTH)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 61))
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 proofLen)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 k)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 ml)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 mh)
    {comp : OracleComp World Bool}
    (hcont : proofLen = expectedProofLen k ml mh → ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 85) →
      s'.getReg .x30 = BitVec.ofNat 64 ((ml + 10) / 11) →
      s'.getReg .x7 = BitVec.ofNat 64 (chunkByteCount ml) →
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x30] → s'.getReg r = state.getReg r) →
      (∀ a, s'.getMem a = state.getMem a) →
      CheckReach b s' comp c) :
    CheckReach (27 + b) state (if proofLen ≠ expectedProofLen k ml mh then pure false else comp) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  let sBlk := checkBlk_61_82.foldl execInstrBr state
  let sBr := execInstrBr sBlk (.BNE .x10 .x23 0x0478#13)
  have hBlk_pc : sBlk.pc = BitVec.ofNat 64 (0x1000 + 4 * 84) := by
    rw [pc_foldl_linear checkBlk_61_82 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have hBlk_mem : ∀ a, sBlk.getMem a = state.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_61_82 state a (by decide) (by simp)
  have hBlk_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x30] → sBlk.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved checkBlk_61_82 state r
      (reg_not_in_block checkBlk_61_82 [.x6, .x7, .x10, .x11, .x30] (by decide) r hr)
  have hBlk_x30 : sBlk.getReg .x30 = BitVec.ofNat 64 ((ml + 10) / 11) := by
    have hlt1 : ml + 10 < 2 ^ 64 := by omega
    simp only [sBlk, checkBlk_61_82, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hx29, show signExtend12 0x00a#12 = BitVec.ofNat 64 10 by decide,
      show signExtend12 0x00b#12 = BitVec.ofNat 64 11 by decide,
      ck_bv64_zero64_add, ck_ofNat_add, ck_rv64_divu hlt1 (by decide : 11 < 2 ^ 64) (by decide)]
  have hshort : (if BitVec.ult (BitVec.ofNat 64 ((ml + 10) % 11)) (BitVec.ofNat 64 9)
      then (1 : Word) else 0) = BitVec.ofNat 64 (if (ml + 10) % 11 < 9 then 1 else 0) := by
    by_cases h : (ml + 10) % 11 < 9
    · rw [ck_ult_of_lt (by omega) (by decide) h, if_pos h] <;> rfl
    · rw [ck_ult_of_ge (by omega) (by decide) (Nat.le_of_not_lt h), if_neg h] <;> rfl
  have hsub : BitVec.ofNat 64 ((ml + 10) / 11 * 5) -
      BitVec.ofNat 64 (if (ml + 10) % 11 < 9 then 1 else 0) = BitVec.ofNat 64 (chunkByteCount ml) := by
    rw [ck_ofNat_sub (by split <;> omega) (by omega)]
    unfold chunkByteCount; rw [Nat.mul_comm _ 5]
  have hBlk_x7 : sBlk.getReg .x7 = BitVec.ofNat 64 (chunkByteCount ml) := by
    have hlt1 : ml + 10 < 2 ^ 64 := by omega
    simp only [sBlk, checkBlk_61_82, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hx29, show signExtend12 10#12 = BitVec.ofNat 64 10 by decide,
      show signExtend12 11#12 = BitVec.ofNat 64 11 by decide,
      show signExtend12 5#12 = BitVec.ofNat 64 5 by decide,
      show signExtend12 9#12 = BitVec.ofNat 64 9 by decide,
      ck_bv64_zero64_add, ck_ofNat_add, ck_ofNat_mul,
      ck_rv64_divu hlt1 (by decide : 11 < 2 ^ 64) (by decide),
      ck_rv64_remu hlt1 (by decide : 11 < 2 ^ 64) (by decide), hshort, hsub]
  have hBlk_x10 : sBlk.getReg .x10 = BitVec.ofNat 64 (expectedProofLen k ml mh) := by
    have hlt1 : ml + 10 < 2 ^ 64 := by omega
    have hlt2 : (ml + (ml + 10) / 11 + k) * 5 + 7 < 2 ^ 64 := by omega
    simp only [sBlk, checkBlk_61_82, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hx27, hx29, hx31,
      show signExtend12 9#12 = BitVec.ofNat 64 9 by decide,
      ck_rv64_remu hlt1 (by decide : 11 < 2 ^ 64) (by decide), hshort, hsub,
      show signExtend12 0x00a#12 = BitVec.ofNat 64 10 by decide,
      show signExtend12 0x00b#12 = BitVec.ofNat 64 11 by decide,
      show signExtend12 0x00e#12 = BitVec.ofNat 64 14 by decide,
      show signExtend12 0x01c#12 = BitVec.ofNat 64 28 by decide,
      show signExtend12 0x005#12 = BitVec.ofNat 64 5 by decide,
      show signExtend12 0x007#12 = BitVec.ofNat 64 7 by decide,
      show signExtend12 0x01f#12 = BitVec.ofNat 64 31 by decide,
      show (0x03#6).toNat = 3 from rfl,
      ck_ofNat_add, ck_ofNat_mul,
      ck_rv64_divu hlt1 (by decide : 11 < 2 ^ 64) (by decide), ck_ofNat_shr _ 3 hlt2]
    unfold expectedProofLen
    simp only [show k ≠ 0 by omega, ↓reduceIte]
    exact congrArg (BitVec.ofNat 64) (by have : 2 ^ 3 = 8 := rfl; rw [this]; omega)
  have hBlk_x23 : sBlk.getReg .x23 = BitVec.ofNat 64 proofLen := (hBlk_reg .x23 (by decide)).trans hx23
  have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write sBlk _ a rfl).trans (hBlk_mem a)
  have hBr_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x30] → sBr.getReg r = state.getReg r := fun r hr =>
    (getReg_execInstrBr_of_ne sBlk _ r (by simp [instrDestReg])).trans (hBlk_reg r hr)
  rw [show 27 + b = checkBlk_61_82.length + (1 + (3 + b)) by
    change 27 + b = 23 + (1 + (3 + b)); omega]
  apply checkReach_linear checkBlk_61_82 cbm_61_82 (by decide) (by decide) state hpc
    (fun i hi => by simp only [checkBlk_61_82, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply checkReach_single (.BNE .x10 .x23 0x0478#13) (by decide) cdm_83 (by simp) sBlk hBlk_pc rfl
  split_ifs with hne
  · have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 370) := by
      have hneq : (BitVec.ofNat 64 (expectedProofLen k ml mh) != BitVec.ofNat 64 proofLen) = true := by
        simp only [bne_iff_ne]; exact ck_bv64_ne (by omega) (by omega) (Ne.symm hne)
      simp only [sBr, execInstrBr, hBlk_x10, hBlk_x23, hBlk_pc, hneq, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0478#13 = BitVec.ofNat 64 1144 by decide, ck_ofNat_add]
    exact checkReach_mono (checkReach_reject sBr hBr_pc) (by omega) (Nat.zero_le _)
  · push Not at hne
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 85) := by
      have heq : (BitVec.ofNat 64 (expectedProofLen k ml mh) != BitVec.ofNat 64 proofLen) = false := by
        rw [hne]; simp
      simp only [sBr, execInstrBr, hBlk_x10, hBlk_x23, hBlk_pc, heq, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
    exact checkReach_mono (hcont hne sBr hBr_pc
      ((getReg_execInstrBr_of_ne sBlk _ .x30 (by decide)).trans hBlk_x30)
      ((getReg_execInstrBr_of_ne sBlk _ .x7 (by decide)).trans hBlk_x7) hBr_reg hBr_mem)
      (by omega) le_rfl

/-! ### Phase 3b: `unpack5` Bit-Unpacker (`101..115`) -/

private theorem ck_unpack5_loop {b c : Nat}
    (bits5Base : Nat) (bits5Bytes : List Byte)
    (n : Nat) (hn_lt : n < 3 * LENGTH)
    (hsrc_mem : bits5Base + bits5Bytes.length ≤ MEMORY_BYTES)
    (hsrc_lt_5b : bits5Base + bits5Bytes.length ≤ SCRATCH_5BIT)
    (i rem : Nat) (hsum : i + rem = n)
    (prev : List Nat) (hprev_len : prev.length = i) (hprev_lt : ∀ v ∈ prev, v < 32)
    (buf bits pos : Nat) (hbits : bits < 8) (hbuf : buf < 2 ^ bits)
    (hpos_le : pos ≤ bits5Bytes.length) (hlen_rem : bits5Bytes.length - pos = (5 * rem + 7 - bits) / 8)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 103))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 buf)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 bits)
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 n)
    (hx13 : state.getReg .x13 = 5#64)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 i)
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 (bits5Base + pos))
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 SCRATCH_5BIT)
    (hsrc : ∀ j (hj : j < bits5Bytes.length),
      state.getByte (BitVec.ofNat 64 (bits5Base + j)) = bits5Bytes[j])
    (hprev : ∀ j (hj : j < i),
      state.getByte (BitVec.ofNat 64 (SCRATCH_5BIT + j)) = BitVec.ofNat 8 (prev[j]'(hprev_len.symm ▸ hj)))
    {f : List Nat → OracleComp World Bool}
    (hcont : ∀ ys, unpack5Loop rem (bits5Bytes.drop pos) buf bits = some ys →
      (∀ v ∈ prev ++ ys, v < 32) → (hpy : (prev ++ ys).length = n) →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 118) →
      s'.getReg .x22 = BitVec.ofNat 64 (bits5Base + bits5Bytes.length) →
      s'.getReg .x23 = BitVec.ofNat 64 SCRATCH_5BIT →
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x20, .x22] → s'.getReg r = state.getReg r) →
      (∀ j (hj : j < n),
        s'.getByte (BitVec.ofNat 64 (SCRATCH_5BIT + j)) = BitVec.ofNat 8 ((prev ++ ys)[j]'(hpy.symm ▸ hj))) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_5BIT ∨ SCRATCH_5BIT + 3 * LENGTH ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (f (prev ++ ys)) c) :
    CheckReach (14 * rem + 5 + b) state
      (match unpack5Loop rem (bits5Bytes.drop pos) buf bits with
       | none => pure false
       | some ys => f (prev ++ ys)) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have h5b_lt : SCRATCH_5BIT + 3 * LENGTH ≤ MEMORY_BYTES := by unfold SCRATCH_5BIT; omega
  induction rem generalizing i prev buf bits pos state with
  | zero =>
    have hi_eq : i = n := by omega
    have hpos_eq : pos = bits5Bytes.length := by omega
    have hdrop_nil : bits5Bytes.drop pos = [] := List.drop_eq_nil_of_le (by omega)
    let s115 := execInstrBr state (.BGEU .x20 .x12 0x0038#13)
    let sEnd := execInstrBr s115 (.BNE .x10 .x0 0x03f4#13)
    have h115_pc : s115.pc = BitVec.ofNat 64 (0x1000 + 4 * 117) := by
      have hult : BitVec.ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) = false := ck_ult_of_ge (by omega) (by omega) (by omega)
      simp only [s115, execInstrBr, hx20, hx12, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0038#13 = BitVec.ofNat 64 56 by decide, ck_ofNat_add]
    have h115_reg : ∀ r, s115.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have h115_mem : ∀ a, s115.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hEnd_reg : ∀ r, sEnd.getReg r = state.getReg r := fun r => (getReg_execInstrBr_of_ne s115 _ r (by simp [instrDestReg])).trans (h115_reg r)
    have hEnd_mem : ∀ a, sEnd.getMem a = state.getMem a := fun a => (getMem_execInstrBr_of_no_write s115 _ a rfl).trans (h115_mem a)
    have hbuf_lt64 : buf < 2 ^ 64 := lt_of_lt_of_le hbuf (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [Nat.mul_zero, Nat.zero_add, hdrop_nil, unpack5Loop, List.isEmpty_nil, true_and]
    rw [show 5 + b = 1 + (1 + (3 + b)) by omega]
    apply checkReach_single (.BGEU .x20 .x12 0x0038#13) (by decide) cdm_101 (by simp) state hpc rfl
    apply checkReach_single (.BNE .x10 .x0 0x03f4#13) (by decide) cdm_115 (by simp) s115 h115_pc rfl
    by_cases hbz : buf = 0
    · simp only [hbz, ↓reduceIte]
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * 118) := by
        have h10 : s115.getReg .x10 = 0#64 := by rw [h115_reg, hx10, hbz]
        simp only [sEnd, execInstrBr, h10, getReg_x0, h115_pc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      exact checkReach_mono (hcont [] (by simp [hdrop_nil, unpack5Loop, hbz])
        (by simpa using hprev_lt) (by simp [hprev_len, hi_eq]) sEnd hEnd_pc
        (by rw [hEnd_reg, hx22, hpos_eq]) ((hEnd_reg .x23).trans hx23)
        (fun r _ => hEnd_reg r)
        (fun j hj => by
          rw [ck_getByte_of_getMem_eq sEnd state _ (hEnd_mem _)]
          simp only [List.append_nil]
          exact hprev j (by omega))
        (fun a _ _ => hEnd_mem _)) (by omega) le_rfl
    · simp only [hbz, ↓reduceIte]
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * 370) := by
        have h10 : s115.getReg .x10 = BitVec.ofNat 64 buf := (h115_reg .x10).trans hx10
        have hneq : (BitVec.ofNat 64 buf != 0#64) = true := by
          simp only [bne_iff_ne]; exact ck_bv64_ne hbuf_lt64 (by decide) hbz
        simp only [sEnd, execInstrBr, h10, getReg_x0, h115_pc, hneq, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x03f4#13 = BitVec.ofNat 64 1012 by decide, ck_ofNat_add]
      exact checkReach_mono (checkReach_reject sEnd hEnd_pc) (by omega) (Nat.zero_le _)
  | succ rem' ih =>
    have hi_lt : i < n := by omega
    -- Helper: from pc = 110 with updated `(buf', bits', pos')` (`5 ≤ bits' < 13`, `buf' < 2 ^ bits'`)
    have htail : ∀ (s108 : MachineState) (buf' bits' pos' : Nat),
        5 ≤ bits' → bits' < 13 → buf' < 2 ^ bits' →
        pos' ≤ bits5Bytes.length → bits5Bytes.length - pos' = (5 * rem' + 7 - (bits' - 5)) / 8 →
        s108.pc = BitVec.ofNat 64 (0x1000 + 4 * 110) →
        s108.getReg .x10 = BitVec.ofNat 64 buf' →
        s108.getReg .x11 = BitVec.ofNat 64 bits' →
        s108.getReg .x12 = BitVec.ofNat 64 n →
        s108.getReg .x13 = 5#64 →
        s108.getReg .x20 = BitVec.ofNat 64 i →
        s108.getReg .x22 = BitVec.ofNat 64 (bits5Base + pos') →
        s108.getReg .x23 = BitVec.ofNat 64 SCRATCH_5BIT →
        (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x20, .x22] → s108.getReg r = state.getReg r) →
        (∀ a, s108.getMem a = state.getMem a) →
        (unpack5Loop (rem' + 1) (bits5Bytes.drop pos) buf bits =
          (unpack5Loop rem' (bits5Bytes.drop pos') (buf' >>> 5) (bits' - 5)).map ((buf' % 32) :: ·)) →
        CheckReach (7 + (14 * rem' + 5 + b)) s108
          (match unpack5Loop (rem' + 1) (bits5Bytes.drop pos) buf bits with
           | none => pure false
           | some ys => f (prev ++ ys)) c := by
      intro s108 buf' bits' pos' hbits'_ge hbits'_lt hbuf'_lt hpos'_le hlen'_rem
        hs107_pc hs107_10 hs107_11 hs107_12 hs107_13 hs107_20 hs107_22 hs107_23 hs107_reg hs107_mem hunp_eq
      let v := buf' % 32
      have hv_lt : v < 32 := Nat.mod_lt _ (by decide)
      have hbuf'_lt64 : buf' < 2 ^ 64 := lt_of_lt_of_le hbuf'_lt (Nat.pow_le_pow_right (by decide) (by omega))
      let s114 := checkBlk_108_113.foldl execInstrBr s108
      let sJ := execInstrBr s114 (.JAL .x0 0x1fffcc#21)
      have h108_val : ∀ (k : Nat) (hk : k < checkBlk_108_113.length),
          memoryArgumentsValid ((checkBlk_108_113.take k).foldl execInstrBr s108) checkBlk_108_113[k] = true := by
        intro k hk
        simp only [checkBlk_108_113, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · rfl
        · simp only [checkBlk_108_113, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hs107_23, hs107_20,
            ck_ofNat_add, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
          exact ck_accessValid_1 _ (by unfold SCRATCH_5BIT; omega)
        · rfl
        · rfl
        · rfl
      have h114_pc : s114.pc = BitVec.ofNat 64 (0x1000 + 4 * 116) := by
        rw [pc_foldl_linear checkBlk_108_113 s108 (by decide), hs107_pc, ← BitVec.ofNat_add]; rfl
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 103) := by
        simp only [sJ, execInstrBr, setPC_pc, h114_pc]
        rw [show signExtend21 0x1fffcc#21 = BitVec.ofNat 64 (2 ^ 64 - 52) by decide, ck_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      have hJ_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x20] → sJ.getReg r = s108.getReg r := fun r hr =>
        (ck_getReg_jal_x0 s114 _ r).trans
          (foldl_execInstrBr_getReg_preserved checkBlk_108_113 s108 r
            (reg_not_in_block checkBlk_108_113 [.x6, .x7, .x10, .x11, .x20] (by decide) r hr))
      have hJ_x10 : sJ.getReg .x10 = BitVec.ofNat 64 (buf' >>> 5) := by
        rw [ck_getReg_jal_x0]
        simp only [s114, checkBlk_108_113, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hs107_10, show (0x05#6).toNat = 5 from rfl, ck_ofNat_shr _ 5 hbuf'_lt64, Nat.shiftRight_eq_div_pow]
      have hJ_x11 : sJ.getReg .x11 = BitVec.ofNat 64 (bits' - 5) := by
        rw [ck_getReg_jal_x0]
        simp only [s114, checkBlk_108_113, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hs107_11, show signExtend12 0xffb#12 = BitVec.ofNat 64 (2 ^ 64 - 5) by decide, ck_ofNat_add]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [show bits' + (2 ^ 64 - 5) = (bits' - 5) + 2 ^ 64 by omega, Nat.add_mod_right]
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (i + 1) := by
        rw [ck_getReg_jal_x0]
        simp only [s114, checkBlk_108_113, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hs107_20, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      have hJ_mem : ∀ a, sJ.getMem a = (state.setByte (BitVec.ofNat 64 (SCRATCH_5BIT + i)) (BitVec.ofNat 8 v)).getMem a := by
        intro a
        have htrunc : (BitVec.ofNat 64 buf' &&& signExtend12 0x01f#12).truncate 8 = BitVec.ofNat 8 v := by
          rw [show signExtend12 0x01f#12 = BitVec.ofNat 64 (2 ^ 5 - 1) by decide,
            ck_ofNat_and_pow2 _ 5 (by decide), ck_truncate8_ofNat]; rfl
        rw [getMem_execInstrBr_of_no_write s114 _ a rfl]
        simp only [s114, checkBlk_108_113, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hs107_10, hs107_20, hs107_23, ck_ofNat_add, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero, htrunc]
        exact ck_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hs107_mem]) _ _ a
      have hJ_byte : ∀ a, sJ.getByte a = (state.setByte (BitVec.ofNat 64 (SCRATCH_5BIT + i)) (BitVec.ofNat 8 v)).getByte a := fun a => by
        simp only [MachineState.getByte, hJ_mem]
      have hmatch_eq : (match unpack5Loop (rem' + 1) (bits5Bytes.drop pos) buf bits with
            | none => pure false | some ys => f (prev ++ ys)) =
          (match unpack5Loop rem' (bits5Bytes.drop pos') (buf' >>> 5) (bits' - 5) with
            | none => pure false | some ys => f ((prev ++ [v]) ++ ys)) := by
        rw [hunp_eq]
        cases unpack5Loop rem' (bits5Bytes.drop pos') (buf' >>> 5) (bits' - 5) with
        | none => rfl
        | some ys => simp [v, List.append_assoc]
      rw [hmatch_eq, show 7 + (14 * rem' + 5 + b) = checkBlk_108_113.length + (1 + (14 * rem' + 5 + b)) by
        change 7 + _ = 6 + (1 + _); omega]
      apply checkReach_linear checkBlk_108_113 cbm_108_113 (by decide) (by decide) s108 hs107_pc h108_val
      apply checkReach_single (.JAL .x0 0x1fffcc#21) (by decide) cdm_114 (by simp) s114 h114_pc rfl
      have hbuf'_shr_lt : buf' >>> 5 < 2 ^ (bits' - 5) := by
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add, show 5 + (bits' - 5) = bits' by omega]; exact hbuf'_lt
      exact ih (i + 1) (by omega) (prev ++ [v]) (by simp [hprev_len])
        (fun w hw => by simp only [List.mem_append, List.mem_singleton] at hw; rcases hw with hw | rfl; exact hprev_lt w hw; exact hv_lt)
        (buf' >>> 5) (bits' - 5) pos' (by omega) hbuf'_shr_lt hpos'_le hlen'_rem sJ hJ_pc
        hJ_x10 hJ_x11 ((hJ_reg .x12 (by decide)).trans hs107_12) ((hJ_reg .x13 (by decide)).trans hs107_13)
        hJ_x20 ((hJ_reg .x22 (by decide)).trans hs107_22) ((hJ_reg .x23 (by decide)).trans hs107_23)
        (fun j hj => by
          rw [hJ_byte, ck_setByte_getByte_of_ne _ (bits5Base + j) (SCRATCH_5BIT + i) _
            (by omega) (by unfold SCRATCH_5BIT; omega) (by unfold SCRATCH_5BIT at *; omega)]
          exact hsrc j hj)
        (fun j hj => by
          rw [hJ_byte]
          by_cases hji : j = i
          · subst hji; rw [ck_setByte_getByte_eq]
            simp only [List.getElem_append_right (by omega : prev.length ≤ j), hprev_len, Nat.sub_self, List.getElem_singleton]
          · rw [ck_setByte_getByte_of_ne _ (SCRATCH_5BIT + j) (SCRATCH_5BIT + i) _
              (by unfold SCRATCH_5BIT; omega) (by unfold SCRATCH_5BIT; omega) (by omega),
              List.getElem_append_left (by omega : j < prev.length)]
            exact hprev j (by omega))
        (fun ys hys hall_lt hlen_ys s' hpc' hx22' hx23' hreg' hbytes' hmem' => by
          have hys_full : unpack5Loop (rem' + 1) (bits5Bytes.drop pos) buf bits = some (v :: ys) := by
            rw [hunp_eq, hys]; rfl
          have heq_l : (prev ++ [v]) ++ ys = prev ++ (v :: ys) := by simp
          have hall_lt' : ∀ w ∈ prev ++ (v :: ys), w < 32 := by rw [← heq_l]; exact hall_lt
          have hlen_ys' : (prev ++ (v :: ys)).length = n := by rw [← heq_l]; exact hlen_ys
          rw [heq_l]
          exact hcont (v :: ys) hys_full hall_lt' hlen_ys' s' hpc' hx22' hx23'
            (fun r hr => (hreg' r hr).trans ((hJ_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans (hs107_reg r hr)))
            (fun j hj => by
              have hget : ∀ (l1 l2 : List Nat) (hl : l1 = l2) (h1 : j < l1.length),
                  l1[j]'h1 = l2[j]'(hl ▸ h1) := by rintro l _ rfl _; rfl
              exact (hbytes' j hj).trans (congrArg (BitVec.ofNat 8) (hget _ _ heq_l _)))
            (fun a ha hout => (hmem' a ha hout).trans (by
              rw [hJ_mem, ck_setByte_getMem_of_region_disj _ a (SCRATCH_5BIT + i) SCRATCH_5BIT (SCRATCH_5BIT + 3 * LENGTH) _
                ha (by unfold SCRATCH_5BIT; omega) (by unfold SCRATCH_5BIT; omega) (by omega) hout])))
    let s102 := execInstrBr state (.BGEU .x20 .x12 0x0038#13)
    have h102_pc : s102.pc = BitVec.ofNat 64 (0x1000 + 4 * 104) := by
      have hult : BitVec.ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) = true := ck_ult_of_lt (by omega) (by omega) hi_lt
      simp only [s102, execInstrBr, hx20, hx12, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have h102_reg : ∀ r, s102.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have h102_mem : ∀ a, s102.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    let sBr := execInstrBr s102 (.BGEU .x11 .x13 0x0018#13)
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => (getReg_execInstrBr_of_ne s102 _ r (by simp [instrDestReg])).trans (h102_reg r)
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => (getMem_execInstrBr_of_no_write s102 _ a rfl).trans (h102_mem a)
    by_cases h5 : bits < 5
    · have hpos_lt : pos < bits5Bytes.length := by omega
      have hdrop_cons : bits5Bytes.drop pos = bits5Bytes[pos]'hpos_lt :: bits5Bytes.drop (pos + 1) :=
        List.drop_eq_getElem_cons hpos_lt
      let b0 := bits5Bytes[pos]'hpos_lt
      let buf' := buf ||| (b0.toNat <<< bits)
      have hb0_sh_lt : b0.toNat <<< bits < 2 ^ (bits + 8) := by
        rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm (2 ^ bits)]
        have hb0 : b0.toNat < 2 ^ 8 := b0.isLt
        exact Nat.mul_lt_mul_of_pos_right hb0 (by positivity)
      have hbuf'_lt : buf' < 2 ^ (bits + 8) :=
        Nat.or_lt_two_pow (lt_of_lt_of_le hbuf (Nat.pow_le_pow_right (by decide) (by omega))) hb0_sh_lt
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 105) := by
        have hult : BitVec.ult (BitVec.ofNat 64 bits) 5#64 = true := ck_ult_of_lt (by omega) (by decide) h5
        simp only [sBr, execInstrBr, h102_reg, hx11, hx13, h102_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
      let s108 := checkBlk_103_107.foldl execInstrBr sBr
      have h103_val : ∀ (k : Nat) (hk : k < checkBlk_103_107.length),
          memoryArgumentsValid ((checkBlk_103_107.take k).foldl execInstrBr sBr) checkBlk_103_107[k] = true := by
        intro k hk
        simp only [checkBlk_103_107, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take_zero, List.foldl_nil, checkBlk_103_107, List.getElem_cons_zero,
            memoryArgumentsValid, memAccess, hBr_reg, hx22, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
          exact ck_accessValid_1 _ (by omega)
        · rfl
        · rfl
        · rfl
        · rfl
      have h108_pc : s108.pc = BitVec.ofNat 64 (0x1000 + 4 * 110) := by
        rw [pc_foldl_linear checkBlk_103_107 sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
      have h108_mem : ∀ a, s108.getMem a = state.getMem a := fun a =>
        (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_103_107 sBr a (by decide) (by simp)).trans (hBr_mem a)
      have h108_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x22] → s108.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved checkBlk_103_107 sBr r
          (reg_not_in_block checkBlk_103_107 [.x6, .x10, .x11, .x22] (by decide) r hr)).trans (hBr_reg r)
      have h108_x10 : s108.getReg .x10 = BitVec.ofNat 64 buf' := by
        have hbuf_lt64 : buf < 2 ^ 64 := lt_of_lt_of_le hbuf (Nat.pow_le_pow_right (by decide) (by omega))
        have hb0_lt64 : b0.toNat <<< bits < 2 ^ 64 := lt_of_lt_of_le hb0_sh_lt (Nat.pow_le_pow_right (by decide) (by omega))
        have hgb : sBr.getByte (BitVec.ofNat 64 (bits5Base + pos)) = b0 :=
          (ck_getByte_of_getMem_eq sBr state _ (hBr_mem _)).trans (hsrc pos hpos_lt)
        simp only [s108, checkBlk_103_107, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBr_reg, hx10, hx11, hx22, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero,
          hgb, ck_zeroExtend64_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bits < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : bits < 64), ck_ofNat_shl, ← Nat.shiftLeft_eq,
          ck_ofNat_or buf (b0.toNat <<< bits) hbuf_lt64 hb0_lt64]; rfl
      have h108_x11 : s108.getReg .x11 = BitVec.ofNat 64 (bits + 8) := by
        simp only [s108, checkBlk_103_107, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBr_reg, hx11, show signExtend12 0x008#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add]
      have h108_x22 : s108.getReg .x22 = BitVec.ofNat 64 (bits5Base + (pos + 1)) := by
        simp only [s108, checkBlk_103_107, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBr_reg, hx22, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      rw [show 14 * (rem' + 1) + 5 + b = 1 + (1 + (checkBlk_103_107.length + (7 + (14 * rem' + 5 + b)))) by
        change 14 * (rem' + 1) + 5 + b = 1 + (1 + (5 + (7 + (14 * rem' + 5 + b)))); omega]
      apply checkReach_single (.BGEU .x20 .x12 0x0038#13) (by decide) cdm_101 (by simp) state hpc rfl
      apply checkReach_single (.BGEU .x11 .x13 0x0018#13) (by decide) cdm_102 (by simp) s102 h102_pc rfl
      apply checkReach_linear checkBlk_103_107 cbm_103_107 (by decide) (by decide) sBr hBr_pc h103_val
      exact htail s108 buf' (bits + 8) (pos + 1) (by omega) (by omega) hbuf'_lt (by omega) (by omega)
        h108_pc h108_x10 h108_x11 ((h108_reg .x12 (by decide)).trans hx12) ((h108_reg .x13 (by decide)).trans hx13)
        ((h108_reg .x20 (by decide)).trans hx20) h108_x22 ((h108_reg .x23 (by decide)).trans hx23)
        (fun r hr => h108_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))) h108_mem
        (by rw [hdrop_cons, unpack5Loop]; simp only [h5, ↓reduceIte]; rfl)
    · have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 110) := by
        have hult : BitVec.ult (BitVec.ofNat 64 bits) 5#64 = false := ck_ult_of_ge (by omega) (by decide) (by omega)
        simp only [sBr, execInstrBr, h102_reg, hx11, hx13, h102_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x0018#13 = BitVec.ofNat 64 24 by decide, ck_ofNat_add]
      refine checkReach_mono (b1 := 1 + (1 + (7 + (14 * rem' + 5 + b)))) ?_ (by omega) le_rfl
      apply checkReach_single (.BGEU .x20 .x12 0x0038#13) (by decide) cdm_101 (by simp) state hpc rfl
      apply checkReach_single (.BGEU .x11 .x13 0x0018#13) (by decide) cdm_102 (by simp) s102 h102_pc rfl
      exact htail sBr buf bits pos (by omega) (by omega) hbuf hpos_le (by omega)
        hBr_pc ((hBr_reg .x10).trans hx10) ((hBr_reg .x11).trans hx11) ((hBr_reg .x12).trans hx12)
        ((hBr_reg .x13).trans hx13) ((hBr_reg .x20).trans hx20) ((hBr_reg .x22).trans hx22) ((hBr_reg .x23).trans hx23)
        (fun r _ => hBr_reg r) hBr_mem (by dsimp only [unpack5Loop]; simp only [h5, ↓reduceIte])

/-! ### Phase 3c: Low-28 Sibling Copy + Low-5 Remainder Byte (`122..140`) -/

private theorem ck_low28_loop {b c : Nat}
    (low28Base : Nat) (low28Bytes : List Byte)
    (low5 : List Nat) (ml base5 : Nat) (hml_lt : ml < LENGTH)
    (hbase5_lo : SCRATCH_5BIT ≤ base5) (hbase5_hi : base5 + ml ≤ SCRATCH_5BIT + 3 * LENGTH)
    (hl28_len : low28Bytes.length = 28 * ml) (hl5_len : low5.length = ml) (hl5_lt : ∀ v ∈ low5, v < 32)
    (hsrc_lt : low28Base + 28 * ml ≤ SCRATCH_SIB_LOW)
    (t rem : Nat) (hsum : t + rem = ml)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 125))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 (low28Base + 28 * t))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 t)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 base5)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 ml)
    (hsrc : ∀ j (hj : j < low28Bytes.length), state.getByte (BitVec.ofNat 64 (low28Base + j)) = low28Bytes[j])
    (h5 : ∀ s (hs : s < ml), state.getByte (BitVec.ofNat 64 (base5 + s)) = BitVec.ofNat 8 (low5[s]'(hl5_len.symm ▸ hs)))
    (hdone : ∀ s (hs : s < t),
      readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low5[s]'(by omega) * 2 ^ 224))
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 144) →
      (∀ r, r ∉ [.x6, .x7, .x9, .x10, .x11, .x12, .x20] → s'.getReg r = state.getReg r) →
      (∀ s (hs : s < ml),
        readBuffer s' (SCRATCH_SIB_LOW + 32 * s) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low5[s]'(by omega) * 2 ^ 224)) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_LOW ∨ SCRATCH_SIB_LOW + 32 * LENGTH ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' comp c) :
    CheckReach (181 * rem + 1 + b) state comp c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hlow_rg : SCRATCH_SIB_LOW + 32 * LENGTH ≤ MEMORY_BYTES := by unfold SCRATCH_SIB_LOW; omega
  have hlow_lt_5b : SCRATCH_SIB_LOW + 32 * LENGTH ≤ SCRATCH_5BIT := by unfold SCRATCH_SIB_LOW SCRATCH_5BIT; omega
  induction rem generalizing t state with
  | zero =>
    have ht_eq : t = ml := by omega
    let sBr := execInstrBr state (.BGEU .x20 .x29 0x004c#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 144) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 ml) = false := ck_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx29, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x004c#13 = BitVec.ofNat 64 76 by decide, ck_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    simp only [Nat.mul_zero, Nat.zero_add]
    apply checkReach_single (.BGEU .x20 .x29 0x004c#13) (by decide) cdm_122 (by simp) state hpc rfl
    exact hcont sBr hBr_pc (fun r _ => hBr_reg r)
      (fun s hs => (read_digest_congr sBr state _ (by unfold SCRATCH_SIB_LOW; omega) (fun _ _ => hBr_mem _)).trans (hdone s (by omega)))
      (fun a _ _ => hBr_mem _)
  | succ rem' ih =>
    have ht_lt : t < ml := by omega
    let s123 := execInstrBr state (.BGEU .x20 .x29 0x004c#13)
    let s127 := checkBlk_123_126.foldl execInstrBr s123
    have h123_pc : s123.pc = BitVec.ofNat 64 (0x1000 + 4 * 126) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 ml) = true := ck_ult_of_lt (by omega) (by omega) ht_lt
      simp only [s123, execInstrBr, hx20, hx29, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have h123_reg : ∀ r, s123.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have h123_mem : ∀ a, s123.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have h127_pc : s127.pc = BitVec.ofNat 64 (0x1000 + 4 * 130) := by
      rw [pc_foldl_linear checkBlk_123_126 s123 (by decide), h123_pc, ← BitVec.ofNat_add]; rfl
    have h127_mem : ∀ a, s127.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_123_126 s123 a (by decide) (by simp)).trans (h123_mem a)
    have h127_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x12] → s127.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved checkBlk_123_126 s123 r
        (reg_not_in_block checkBlk_123_126 [.x6, .x10, .x11, .x12] (by decide) r hr)).trans (h123_reg r)
    have h127_x10 : s127.getReg .x10 = BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 0) := by
      simp only [s127, checkBlk_123_126, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h123_reg, hx20, hx28, show (0x05#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have h127_x11 : s127.getReg .x11 = BitVec.ofNat 64 0 := by
      simp only [s127, checkBlk_123_126, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide]; rfl
    have h127_x12 : s127.getReg .x12 = BitVec.ofNat 64 28 := by
      simp only [s127, checkBlk_123_126, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x01c#12 = BitVec.ofNat 64 28 by decide, ck_bv64_zero64_add]
    rw [show 181 * (rem' + 1) + 1 + b = 1 + (checkBlk_123_126.length + (6 * 28 + (checkBlk_133_139.length + (1 + (181 * rem' + 1 + b))))) by
      change 181 * (rem' + 1) + 1 + b = 1 + (4 + (168 + (7 + (1 + (181 * rem' + 1 + b))))); omega]
    apply checkReach_single (.BGEU .x20 .x29 0x004c#13) (by decide) cdm_122 (by simp) state hpc rfl
    apply checkReach_linear checkBlk_123_126 cbm_123_126 (by decide) (by decide) s123 h123_pc
      (fun i hi => by simp only [checkBlk_123_126, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_copy_bytes_loop (Or.inl ⟨rfl, rfl, rfl⟩) cbm_127_131 cdm_132
      (low28Base + 28 * t) (SCRATCH_SIB_LOW + 32 * t) 28 0 28 (by decide) rfl
      (by omega) (by unfold SCRATCH_SIB_LOW; omega) (Or.inl (by omega))
      s127 h127_pc (by simpa using (h127_reg .x9 (by decide)).trans hx9) h127_x10 h127_x11 h127_x12
    intro sCp hCp_pc hCp_x9 hCp_x10 hCp_reg hCp_bytes hCp_out hCp_mem
    have hCp_x20 : sCp.getReg .x20 = BitVec.ofNat 64 t := (hCp_reg .x20 (by decide)).trans ((h127_reg .x20 (by decide)).trans hx20)
    have hCp_x23 : sCp.getReg .x23 = BitVec.ofNat 64 base5 := (hCp_reg .x23 (by decide)).trans ((h127_reg .x23 (by decide)).trans hx23)
    let rem5Byte : Byte := BitVec.ofNat 8 (low5[t]'(hl5_len.symm ▸ ht_lt))
    have hCp_5b : sCp.getByte (BitVec.ofNat 64 (base5 + t)) = rem5Byte := by
      rw [ck_getByte_of_getMem_eq sCp s127 _ (hCp_mem (8 * ((base5 + t) / 8)) (SCRATCH_SIB_LOW + 32 * t) (SCRATCH_SIB_LOW + 32 * t + 32)
        (by unfold SCRATCH_5BIT at *; omega) (by unfold SCRATCH_SIB_LOW; omega) (by omega) (by omega)
        (Or.inr (by unfold SCRATCH_SIB_LOW SCRATCH_5BIT at *; omega))),
        ck_getByte_of_getMem_eq s127 state _ (h127_mem _)]
      exact h5 t ht_lt
    let s140 := checkBlk_133_139.foldl execInstrBr sCp
    let sJ := execInstrBr s140 (.JAL .x0 0x1fffb8#21)
    have h133_val : ∀ (k : Nat) (hk : k < checkBlk_133_139.length),
        memoryArgumentsValid ((checkBlk_133_139.take k).foldl execInstrBr sCp) checkBlk_133_139[k] = true := by
      intro k hk
      simp only [checkBlk_133_139, List.length_cons, List.length_nil] at hk
      interval_cases k
      · rfl
      · simp only [checkBlk_133_139, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hCp_x23, hCp_x20,
          ck_ofNat_add, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
        exact ck_accessValid_1 _ (by unfold SCRATCH_5BIT at *; omega)
      · simp only [checkBlk_133_139, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hCp_x10,
          show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
        exact ck_accessValid_1 _ (by unfold SCRATCH_SIB_LOW; omega)
      · simp only [checkBlk_133_139, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hCp_x10,
          show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
        exact ck_accessValid_1 _ (by unfold SCRATCH_SIB_LOW; omega)
      · simp only [checkBlk_133_139, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hCp_x10,
          show signExtend12 0x002#12 = BitVec.ofNat 64 2 by decide, ck_ofNat_add]
        exact ck_accessValid_1 _ (by unfold SCRATCH_SIB_LOW; omega)
      · simp only [checkBlk_133_139, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hCp_x10,
          show signExtend12 0x003#12 = BitVec.ofNat 64 3 by decide, ck_ofNat_add]
        exact ck_accessValid_1 _ (by unfold SCRATCH_SIB_LOW; omega)
      · rfl
    have h140_pc : s140.pc = BitVec.ofNat 64 (0x1000 + 4 * 143) := by
      rw [pc_foldl_linear checkBlk_133_139 sCp (by decide), hCp_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 125) := by
      simp only [sJ, execInstrBr, setPC_pc, h140_pc]
      rw [show signExtend21 0x1fffb8#21 = BitVec.ofNat 64 (2 ^ 64 - 72) by decide, ck_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    have hJ_reg : ∀ r, r ∉ [.x6, .x7, .x20] → sJ.getReg r = sCp.getReg r := fun r hr =>
      (ck_getReg_jal_x0 s140 _ r).trans
        (foldl_execInstrBr_getReg_preserved checkBlk_133_139 sCp r
          (reg_not_in_block checkBlk_133_139 [.x6, .x7, .x20] (by decide) r hr))
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (t + 1) := by
      rw [ck_getReg_jal_x0]
      simp only [s140, checkBlk_133_139, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hCp_x20, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
    have hJ_mem : ∀ a, sJ.getMem a =
        ((((sCp.setByte (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 28)) rem5Byte).setByte
          (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 29)) 0#8).setByte
          (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 30)) 0#8).setByte
          (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 31)) 0#8).getMem a := by
      intro a
      rw [getMem_execInstrBr_of_no_write s140 _ a rfl]
      simp only [s140, checkBlk_133_139, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, ck_setByte_getReg,
        getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        hCp_x10, hCp_x20, hCp_x23, ck_ofNat_add,
        show signExtend12 0x000#12 = 0 by decide,
        show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide,
        show signExtend12 0x002#12 = BitVec.ofNat 64 2 by decide,
        show signExtend12 0x003#12 = BitVec.ofNat 64 3 by decide,
        ck_bv64_add_zero, show (0#64).truncate 8 = 0#8 from rfl]
      have hgb : ∀ pc, ((sCp.setReg .x7 (BitVec.ofNat 64 (base5 + t))).setPC pc).getByte (BitVec.ofNat 64 (base5 + t)) = rem5Byte := fun pc => by
        rw [ck_getByte_of_getMem_eq _ sCp _ (by simp)]; exact hCp_5b
      rw [hgb, ck_truncate8_zeroExtend64,
        show SCRATCH_SIB_LOW + 32 * t + 28 + 1 = SCRATCH_SIB_LOW + 32 * t + 29 by omega,
        show SCRATCH_SIB_LOW + 32 * t + 28 + 2 = SCRATCH_SIB_LOW + 32 * t + 30 by omega,
        show SCRATCH_SIB_LOW + 32 * t + 28 + 3 = SCRATCH_SIB_LOW + 32 * t + 31 by omega]
      apply ck_setByte_getMem_congr; intro x1; simp only [setPC_getMem]
      apply ck_setByte_getMem_congr; intro x2; simp only [setPC_getMem]
      apply ck_setByte_getMem_congr; intro x3; simp only [setPC_getMem]
      apply ck_setByte_getMem_congr; intro x4; simp only [setPC_getMem, setReg_getMem]
    have hJ_byte : ∀ a, sJ.getByte a =
        ((((sCp.setByte (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 28)) rem5Byte).setByte
          (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 29)) 0#8).setByte
          (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 30)) 0#8).setByte
          (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 31)) 0#8).getByte a := fun a => by
      simp only [MachineState.getByte, hJ_mem]
    have hJ_out_slot : ∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_LOW + 32 * t ∨ SCRATCH_SIB_LOW + 32 * t + 32 ≤ a) →
        sJ.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hout => by
      rw [hJ_mem]
      repeat rw [ck_setByte_getMem_of_region_disj _ a _ (SCRATCH_SIB_LOW + 32 * t) (SCRATCH_SIB_LOW + 32 * t + 32) _
        ha (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega) (by omega) hout]
      exact (hCp_mem a (SCRATCH_SIB_LOW + 32 * t) (SCRATCH_SIB_LOW + 32 * t + 32)
        ha (by unfold SCRATCH_SIB_LOW; omega) (by omega) (by omega) hout).trans (h127_mem _)
    have hJ_cur_dig : readBuffer sJ (SCRATCH_SIB_LOW + 32 * t) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * t)).take 28) + low5[t]'(by omega) * 2 ^ 224) := by
      let bs := (low28Bytes.drop (28 * t)).take 28 ++ [rem5Byte]
      have hbs_len : bs.length = 29 := by simp [bs, hl28_len]; omega
      have hrb := ck_readBuffer_32_from_bytes sJ (SCRATCH_SIB_LOW + 32 * t) bs (by omega)
        (fun j hj => by
          rw [hJ_byte]
          by_cases hj28 : j < 28
          · repeat rw [ck_setByte_getByte_of_ne _ (SCRATCH_SIB_LOW + 32 * t + j) _ _
              (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega) (by omega)]
            have hc := hCp_bytes j hj28
            simp only [Nat.add_zero] at hc
            rw [hc, ck_getByte_of_getMem_eq s127 state _ (h127_mem _),
              show low28Base + 28 * t + j = low28Base + (28 * t + j) by omega, hsrc (28 * t + j) (by omega)]
            dsimp only [bs]
            rw [List.getElem_append_left (by simp only [List.length_take, List.length_drop, hl28_len]; omega)]
            simp only [List.getElem_take, List.getElem_drop]
          · have hj_eq : j = 28 := by omega
            subst hj_eq
            repeat rw [ck_setByte_getByte_of_ne _ (SCRATCH_SIB_LOW + 32 * t + 28) _ _
              (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega) (by omega)]
            rw [ck_setByte_getByte_eq]
            dsimp only [bs]
            rw [List.getElem_append_right (by simp only [List.length_take, List.length_drop, hl28_len]; omega)]
            simp only [List.length_take, List.length_drop, hl28_len, show min 28 (28 * ml - 28 * t) = 28 by omega, Nat.sub_self, List.getElem_singleton])
        (fun j hj1 hj2 => by
          rw [hJ_byte]
          have hj_cases : j = 29 ∨ j = 30 ∨ j = 31 := by omega
          rcases hj_cases with rfl | rfl | rfl
          · repeat rw [ck_setByte_getByte_of_ne _ (SCRATCH_SIB_LOW + 32 * t + 29) _ _
              (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega) (by omega)]
            rw [ck_setByte_getByte_eq]
          · rw [ck_setByte_getByte_of_ne _ (SCRATCH_SIB_LOW + 32 * t + 30) _ _
              (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega) (by omega),
              ck_setByte_getByte_eq]
          · rw [ck_setByte_getByte_eq])
      rw [hrb]
      have hbn_append : ∀ (xs : List Byte) (b : Byte),
          bytesToNatLE (xs ++ [b]) = bytesToNatLE xs + b.toNat * 2 ^ (8 * xs.length) := by
        intro xs b
        induction xs with
        | nil => simp [bytesToNatLE]
        | cons x rest ihx =>
          rw [List.cons_append, bytesToNatLE, bytesToNatLE, ihx, List.length_cons, Nat.mul_succ, Nat.pow_add]
          have h258 : 2 ^ 8 = 256 := rfl
          rw [h258]; ring
      have hlen28 : ((low28Bytes.drop (28 * t)).take 28).length = 28 := by simp [hl28_len]; omega
      have hrem5_lt : low5[t]'(hl5_len.symm ▸ ht_lt) < 256 := lt_trans (hl5_lt _ (List.getElem_mem _)) (by decide)
      dsimp only [bs]
      rw [hbn_append, hlen28]
      simp only [rem5Byte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem5_lt]
    apply checkReach_linear checkBlk_133_139 cbm_133_139 (by decide) (by decide) sCp hCp_pc h133_val
    apply checkReach_single (.JAL .x0 0x1fffb8#21) (by decide) cdm_140 (by simp) s140 h140_pc rfl
    exact ih (t + 1) (by omega) sJ hJ_pc
      (by rw [hJ_reg .x9 (by decide), hCp_x9]; exact congrArg (BitVec.ofNat 64) (by omega))
      hJ_x20
      ((hJ_reg .x23 (by decide)).trans hCp_x23)
      ((hJ_reg .x28 (by decide)).trans ((hCp_reg .x28 (by decide)).trans ((h127_reg .x28 (by decide)).trans hx28)))
      ((hJ_reg .x29 (by decide)).trans ((hCp_reg .x29 (by decide)).trans ((h127_reg .x29 (by decide)).trans hx29)))
      (fun j hj => by
        rw [ck_getByte_of_getMem_eq sJ state _ (hJ_out_slot _ (by omega) (Or.inl (by omega)))]
        exact hsrc j hj)
      (fun s hs => by
        rw [ck_getByte_of_getMem_eq sJ state _ (hJ_out_slot _ (by unfold SCRATCH_5BIT at *; omega)
          (Or.inr (by unfold SCRATCH_SIB_LOW SCRATCH_5BIT at *; omega)))]
        exact h5 s hs)
      (fun s hs => by
        by_cases hst : s = t
        · subst hst; exact hJ_cur_dig
        · exact (read_digest_congr sJ state _ (by unfold SCRATCH_SIB_LOW; omega)
            (fun j hj => hJ_out_slot _ (by unfold SCRATCH_SIB_LOW; omega) (Or.inl (by omega)))).trans (hdone s (by omega)))
      (fun s' hpc' hreg' hdig' hout' =>
        hcont s' hpc'
          (fun r hr => (hreg' r hr).trans ((hJ_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
            ((hCp_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
              (h127_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))))
          hdig'
          (fun a ha hout => (hout' a ha hout).trans (hJ_out_slot a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]))))

/-! ### Phase 3d: Base-17 Top-Digit Unpacker (`141..183`) -/

private theorem ck_or_word3_digest (state : MachineState) (ptr lo224 rem5 d : Nat)
    (hptr_al : ptr % 8 = 0) (hptr_lt : ptr + 32 < 2 ^ 64)
    (hlo : lo224 < 2 ^ 224) (hrem5 : rem5 < 32) (hd : d < 17)
    (hrb : readBuffer state ptr 32 = BitVec.ofNat 256 (lo224 + rem5 * 2 ^ 224)) :
    let w3 := state.getMem (BitVec.ofNat 64 (ptr + 24))
    let w3' := w3 ||| ((BitVec.ofNat 64 d) <<< 37)
    readBuffer (state.setMem (BitVec.ofNat 64 (ptr + 24)) w3') ptr 32 =
      BitVec.ofNat 256 (lo224 + rem5 * 2 ^ 224 + d * 2 ^ 229) := by
  intro w3 w3'
  have hval_lt : lo224 + rem5 * 2 ^ 224 < 2 ^ 229 := by
    have : (rem5 + 1) * 2 ^ 224 ≤ 32 * 2 ^ 224 := Nat.mul_le_mul_right _ (by omega)
    have hp : 32 * 2 ^ 224 = 2 ^ 229 := by decide
    omega
  have hval_lt256 : lo224 + rem5 * 2 ^ 224 < 2 ^ 256 := lt_trans hval_lt (by decide)
  have hnew_lt256 : lo224 + rem5 * 2 ^ 224 + d * 2 ^ 229 < 2 ^ 256 := by
    have : d * 2 ^ 229 ≤ 16 * 2 ^ 229 := Nat.mul_le_mul_right _ (by omega)
    have hp : 17 * 2 ^ 229 < 2 ^ 256 := by decide
    omega
  have hw3_val : w3 = BitVec.ofNat 64 ((lo224 + rem5 * 2 ^ 224) / 2 ^ 192) := by
    have h1 := readBuffer_32_eq_ofWords4 state ptr hptr_al
    have h2 : wordOf256 (readBuffer state ptr 32) 3 = w3 := by
      rw [h1]; exact (wordOf256_ofWords4 _ _ _ _).2.2.2
    rw [← h2, hrb]
    simp only [wordOf256, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt256,
      Nat.shiftRight_eq_div_pow]
  have hw3_lt : (lo224 + rem5 * 2 ^ 224) / 2 ^ 192 < 2 ^ 37 := by
    apply Nat.div_lt_of_lt_mul
    have hp : 2 ^ 37 * 2 ^ 192 = 2 ^ 229 := by decide
    omega
  have hw3'_eq : w3' = BitVec.ofNat 64 ((lo224 + rem5 * 2 ^ 224) / 2 ^ 192 + d * 2 ^ 37) := by
    dsimp only [w3']
    rw [hw3_val, ck_ofNat_shl]
    exact ck_bv_or_shift_add hw3_lt (by have : d * 2 ^ 37 < 17 * 2 ^ 37 := Nat.mul_lt_mul_of_pos_right hd (by positivity); exact lt_trans (Nat.add_lt_add hw3_lt this) (by decide))
  apply BitVec.eq_of_toNat_eq
  have hrb_words : ∀ (st : MachineState),
      (readBuffer st ptr 32).toNat =
        (st.getMem (BitVec.ofNat 64 (ptr + 0))).toNat +
        (st.getMem (BitVec.ofNat 64 (ptr + 8))).toNat * 2 ^ 64 +
        (st.getMem (BitVec.ofNat 64 (ptr + 16))).toNat * 2 ^ 128 +
        (st.getMem (BitVec.ofNat 64 (ptr + 24))).toNat * 2 ^ 192 := by
    intro st
    rw [readBuffer_32_eq_ofWords4 st ptr hptr_al]
    unfold ofWords4
    have hor : ∀ a b : Nat, b < 2 ^ 64 → (a * 2 ^ 64 ||| b) = a * 2 ^ 64 + b := fun a b hb => by
      rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.add_zero]
    have h0 := (st.getMem (BitVec.ofNat 64 ptr)).isLt
    have h1 := (st.getMem (BitVec.ofNat 64 (ptr + 8))).isLt
    have h2 := (st.getMem (BitVec.ofNat 64 (ptr + 16))).isLt
    rw [hor _ _ h2, hor _ _ h1, hor _ _ h0]
    ring
  have hsum_old := hrb_words state
  rw [hrb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt256] at hsum_old
  rw [hrb_words, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnew_lt256]
  rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_eq, hw3'_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : d * 2 ^ 37 < 17 * 2 ^ 37 := Nat.mul_lt_mul_of_pos_right hd (by positivity); exact lt_trans (Nat.add_lt_add hw3_lt this) (by decide))]
  have hw3_toNat : (state.getMem (BitVec.ofNat 64 (ptr + 24))).toNat = (lo224 + rem5 * 2 ^ 224) / 2 ^ 192 := by
    rw [show state.getMem (BitVec.ofNat 64 (ptr + 24)) = w3 from rfl, hw3_val, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans hw3_lt (by decide))]
  have hp : 2 ^ 37 * 2 ^ 192 = 2 ^ 229 := by decide
  linarith

private theorem decodeBase17_eq_ite (len acc : Nat) :
    decodeBase17 len acc =
      if acc / 17 ^ len = 0 then some ((List.range len).map fun k => (acc / 17 ^ k) % 17)
      else none := by
  induction len generalizing acc with
  | zero => simp [decodeBase17]
  | succ len ih =>
    rw [decodeBase17, ih (acc / 17), Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    split_ifs with h0
    · simp only [Option.map_some, Option.some.injEq]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.pow_zero, Nat.div_one, List.cons.injEq, true_and]
      apply List.map_congr_left; intro k _
      simp only [Function.comp_def, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    · rfl

private theorem ck_base17_inner_loop {b c : Nat}
    (low28Bytes : List Byte) (low5 : List Nat) (ml : Nat) (hml_lt : ml < LENGTH)
    (hl28_len : low28Bytes.length = 28 * ml) (hl5_len : low5.length = ml) (hl5_lt : ∀ v ∈ low5, v < 32)
    (ch : Nat) (hch_base : 11 * ch < ml)
    (j rem : Nat) (hsum : j + rem = min 11 (ml - 11 * ch))
    (acc : Nat) (hacc_lt : acc < 2 ^ 64)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 171))
    (hx9 : state.getReg .x9 = 17#64)
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 acc)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 (11 * ch))
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 j)
    (hx13 : state.getReg .x13 = 11#64)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 ml)
    (hlow_rem : ∀ s (hs : s < ml), 11 * ch + j ≤ s →
      readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low5[s]'(by omega) * 2 ^ 224))
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 184) →
      s'.getReg .x10 = BitVec.ofNat 64 (acc / 17 ^ rem) →
      (∀ r, r ∉ [.x6, .x7, .x10, .x12, .x14, .x15] → s'.getReg r = state.getReg r) →
      (∀ k (hk : k < rem),
        readBuffer s' (SCRATCH_SIB_LOW + 32 * (11 * ch + j + k)) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * (11 * ch + j + k))).take 28) +
            low5[11 * ch + j + k]'(by omega) * 2 ^ 224 + ((acc / 17 ^ k) % 17) * 2 ^ 229)) →
      (∀ a, a < 2 ^ 64 →
        (a < SCRATCH_SIB_LOW + 32 * (11 * ch + j) ∨ SCRATCH_SIB_LOW + 32 * (11 * ch + j + rem) ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' comp c) :
    CheckReach (13 * rem + 3 + b) state comp c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  induction rem generalizing j acc state with
  | zero =>
    by_cases hj11 : j = 11
    · let sBr := execInstrBr state (.BGEU .x12 .x13 0x0034#13)
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 184) := by
        have hult : BitVec.ult (BitVec.ofNat 64 j) 11#64 = false := ck_ult_of_ge (by omega) (by decide) (by omega)
        simp only [sBr, execInstrBr, hx12, hx13, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x0034#13 = BitVec.ofNat 64 52 by decide, ck_ofNat_add]
      have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
      have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
      refine checkReach_mono (b1 := 1 + b) ?_ (by omega) le_rfl
      apply checkReach_single (.BGEU .x12 .x13 0x0034#13) (by decide) cdm_168 (by simp) state hpc rfl
      exact hcont sBr hBr_pc (by rw [hBr_reg, hx10]; simp) (fun r _ => hBr_reg r)
        (fun _ hk => absurd hk (Nat.not_lt_zero _)) (fun a _ _ => hBr_mem _)
    · have hj_lt11 : j < 11 := by omega
      have hsum_eq : 11 * ch + j = ml := by omega
      let s169 := execInstrBr state (.BGEU .x12 .x13 0x0034#13)
      let s170 := execInstrBr s169 (.ADD .x14 .x11 .x12)
      let sBr := execInstrBr s170 (.BGEU .x14 .x29 0x002c#13)
      have h169_pc : s169.pc = BitVec.ofNat 64 (0x1000 + 4 * 172) := by
        have hult : BitVec.ult (BitVec.ofNat 64 j) 11#64 = true := ck_ult_of_lt (by omega) (by decide) hj_lt11
        simp only [s169, execInstrBr, hx12, hx13, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
      have h170_pc : s170.pc = BitVec.ofNat 64 (0x1000 + 4 * 173) := by
        simp only [s170, execInstrBr, setPC_pc, h169_pc, pc_add_4]
      have h170_x14 : s170.getReg .x14 = BitVec.ofNat 64 (11 * ch + j) := by
        have h11 : s169.getReg .x11 = BitVec.ofNat 64 (11 * ch) := (getReg_execInstrBr_of_ne state _ .x11 (by simp [instrDestReg])).trans hx11
        have h12 : s169.getReg .x12 = BitVec.ofNat 64 j := (getReg_execInstrBr_of_ne state _ .x12 (by simp [instrDestReg])).trans hx12
        simp only [s170, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h11, h12, ck_ofNat_add]
      have h170_x29 : s170.getReg .x29 = BitVec.ofNat 64 ml :=
        (getReg_execInstrBr_of_ne s169 _ .x29 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x29 (by simp [instrDestReg])).trans hx29)
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 184) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (11 * ch + j)) (BitVec.ofNat 64 ml) = false :=
          ck_ult_of_ge (by omega) (by omega) (by omega)
        simp only [sBr, execInstrBr, h170_x14, h170_x29, h170_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x002c#13 = BitVec.ofNat 64 44 by decide, ck_ofNat_add]
      have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write s170 _ a rfl).trans ((getMem_execInstrBr_of_no_write s169 _ a rfl).trans (getMem_execInstrBr_of_no_write state _ a rfl))
      have hBr_reg : ∀ r, r ≠ .x14 → sBr.getReg r = state.getReg r := fun r hr =>
        (getReg_execInstrBr_of_ne s170 _ r (by simp [instrDestReg])).trans
          ((getReg_execInstrBr_of_ne s169 _ r (by simp [instrDestReg, hr.symm])).trans
            (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])))
      simp only [Nat.mul_zero, Nat.zero_add]
      rw [show 3 + b = 1 + (1 + (1 + b)) by omega]
      apply checkReach_single (.BGEU .x12 .x13 0x0034#13) (by decide) cdm_168 (by simp) state hpc rfl
      apply checkReach_single (.ADD .x14 .x11 .x12) (by decide) cdm_169 (by simp) s169 h169_pc rfl
      apply checkReach_single (.BGEU .x14 .x29 0x002c#13) (by decide) cdm_170 (by simp) s170 h170_pc rfl
      exact hcont sBr hBr_pc (by rw [hBr_reg .x10 (by decide), hx10]; simp)
        (fun r hr => hBr_reg r (by intro h; subst h; exact hr (by decide)))
        (fun _ hk => absurd hk (Nat.not_lt_zero _)) (fun a _ _ => hBr_mem _)
  | succ rem' ih =>
    have hj_lt11 : j < 11 := by omega
    have ht_lt : 11 * ch + j < ml := by omega
    let t := 11 * ch + j
    let s169 := execInstrBr state (.BGEU .x12 .x13 0x0034#13)
    let s170 := execInstrBr s169 (.ADD .x14 .x11 .x12)
    let s171 := execInstrBr s170 (.BGEU .x14 .x29 0x002c#13)
    let s180 := checkBlk_171_179.foldl execInstrBr s171
    let sJ := execInstrBr s180 (.JAL .x0 0x1fffd0#21)
    have h169_pc : s169.pc = BitVec.ofNat 64 (0x1000 + 4 * 172) := by
      have hult : BitVec.ult (BitVec.ofNat 64 j) 11#64 = true := ck_ult_of_lt (by omega) (by decide) hj_lt11
      simp only [s169, execInstrBr, hx12, hx13, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have h170_pc : s170.pc = BitVec.ofNat 64 (0x1000 + 4 * 173) := by
      simp only [s170, execInstrBr, setPC_pc, h169_pc, pc_add_4]
    have h170_x14 : s170.getReg .x14 = BitVec.ofNat 64 t := by
      have h11 : s169.getReg .x11 = BitVec.ofNat 64 (11 * ch) := (getReg_execInstrBr_of_ne state _ .x11 (by simp [instrDestReg])).trans hx11
      have h12 : s169.getReg .x12 = BitVec.ofNat 64 j := (getReg_execInstrBr_of_ne state _ .x12 (by simp [instrDestReg])).trans hx12
      simp only [s170, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h11, h12, ck_ofNat_add]
      rfl
    have h170_x29 : s170.getReg .x29 = BitVec.ofNat 64 ml :=
      (getReg_execInstrBr_of_ne s169 _ .x29 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x29 (by simp [instrDestReg])).trans hx29)
    have h171_pc : s171.pc = BitVec.ofNat 64 (0x1000 + 4 * 174) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 ml) = true := ck_ult_of_lt (by omega) (by omega) ht_lt
      simp only [s171, execInstrBr, h170_x14, h170_x29, h170_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have h171_mem : ∀ a, s171.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s170 _ a rfl).trans ((getMem_execInstrBr_of_no_write s169 _ a rfl).trans (getMem_execInstrBr_of_no_write state _ a rfl))
    have h171_reg : ∀ r, r ≠ .x14 → s171.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne s170 _ r (by simp [instrDestReg])).trans
        ((getReg_execInstrBr_of_ne s169 _ r (by simp [instrDestReg, hr.symm])).trans
          (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])))
    have h171_x14 : s171.getReg .x14 = BitVec.ofNat 64 t := (getReg_execInstrBr_of_ne s170 _ .x14 (by simp [instrDestReg])).trans h170_x14
    have h171_x9 : s171.getReg .x9 = 17#64 := (h171_reg .x9 (by decide)).trans hx9
    have h171_x10 : s171.getReg .x10 = BitVec.ofNat 64 acc := (h171_reg .x10 (by decide)).trans hx10
    have h171_x12 : s171.getReg .x12 = BitVec.ofNat 64 j := (h171_reg .x12 (by decide)).trans hx12
    have h171_x28 : s171.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW := (h171_reg .x28 (by decide)).trans hx28
    have h171_val : ∀ (k : Nat) (hk : k < checkBlk_171_179.length),
        memoryArgumentsValid ((checkBlk_171_179.take k).foldl execInstrBr s171) checkBlk_171_179[k] = true := by
      intro k hk
      simp only [checkBlk_171_179, List.length_cons, List.length_nil] at hk
      interval_cases k
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · simp only [checkBlk_171_179, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h171_x14, h171_x28,
          show (0x05#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add,
          show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide]
        exact ck_accessValid_8 _ (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega)
      · rfl
      · simp only [checkBlk_171_179, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h171_x14, h171_x28,
          show (0x05#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add,
          show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide]
        exact ck_accessValid_8 _ (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega)
      · rfl
    have h180_pc : s180.pc = BitVec.ofNat 64 (0x1000 + 4 * 183) := by
      rw [pc_foldl_linear checkBlk_171_179 s171 (by decide), h171_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 171) := by
      simp only [sJ, execInstrBr, setPC_pc, h180_pc]
      rw [show signExtend21 0x1fffd0#21 = BitVec.ofNat 64 (2 ^ 64 - 48) by decide, ck_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    have hJ_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x12, .x14, .x15] → sJ.getReg r = state.getReg r := fun r hr =>
      (ck_getReg_jal_x0 s180 _ r).trans
        ((foldl_execInstrBr_getReg_preserved checkBlk_171_179 s171 r
          (reg_not_in_block checkBlk_171_179 [.x6, .x7, .x10, .x12, .x15] (by decide) r
            (fun hm => hr (ck_mem_subset _ _ (by decide) hm)))).trans
          (h171_reg r (by intro h; subst h; exact hr (by decide))))
    have hJ_x10 : sJ.getReg .x10 = BitVec.ofNat 64 (acc / 17) := by
      rw [ck_getReg_jal_x0]
      simp only [s180, checkBlk_171_179, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h171_x9, h171_x10,
        ck_rv64_divu hacc_lt (by decide : 17 < 2 ^ 64) (by decide)]
    have hJ_x12 : sJ.getReg .x12 = BitVec.ofNat 64 (j + 1) := by
      rw [ck_getReg_jal_x0]
      simp only [s180, checkBlk_171_179, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h171_x12, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
    let w3 := state.getMem (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 24))
    let w3' := w3 ||| ((BitVec.ofNat 64 (acc % 17)) <<< 37)
    have hJ_mem : ∀ a, sJ.getMem a = (state.setMem (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 24)) w3').getMem a := by
      intro a
      rw [getMem_execInstrBr_of_no_write s180 _ a rfl]
      simp only [s180, checkBlk_171_179, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h171_x9, h171_x10, h171_x14, h171_x28,
        ck_rv64_remu hacc_lt (by decide : 17 < 2 ^ 64) (by decide),
        show (0x25#6).toNat = 37 from rfl, show (0x05#6).toNat = 5 from rfl,
        ck_ofNat_shl, ck_ofNat_add, show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide]
      rw [show SCRATCH_SIB_LOW + t * 2 ^ 5 + 24 = SCRATCH_SIB_LOW + 32 * t + 24 by omega, h171_mem]
      dsimp only [w3, w3']
      rw [ck_ofNat_shl]
      exact ck_setMem_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, h171_mem]) _ _ a
    have hJ_cur_dig : readBuffer sJ (SCRATCH_SIB_LOW + 32 * t) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * t)).take 28) +
          low5[t]'(by omega) * 2 ^ 224 + (acc % 17) * 2 ^ 229) := by
      rw [read_digest_congr sJ (state.setMem (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 24)) w3') _
        (by unfold SCRATCH_SIB_LOW; omega) (fun _ _ => hJ_mem _)]
      have hlo_lt : bytesToNatLE ((low28Bytes.drop (28 * t)).take 28) < 2 ^ 224 := by
        have h1 := ck_bytesToNatLE_lt ((low28Bytes.drop (28 * t)).take 28)
        have h2 : ((low28Bytes.drop (28 * t)).take 28).length = 28 := by simp [hl28_len]; omega
        rw [h2] at h1; exact h1
      exact ck_or_word3_digest state (SCRATCH_SIB_LOW + 32 * t)
        (bytesToNatLE ((low28Bytes.drop (28 * t)).take 28)) (low5[t]'(by omega)) (acc % 17)
        (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega)
        hlo_lt (hl5_lt _ (List.getElem_mem _)) (Nat.mod_lt _ (by decide)) (hlow_rem t ht_lt le_rfl)
    rw [show 13 * (rem' + 1) + 3 + b = 1 + (1 + (1 + (checkBlk_171_179.length + (1 + (13 * rem' + 3 + b))))) by
      change 13 * (rem' + 1) + 3 + b = 1 + (1 + (1 + (9 + (1 + (13 * rem' + 3 + b))))); omega]
    apply checkReach_single (.BGEU .x12 .x13 0x0034#13) (by decide) cdm_168 (by simp) state hpc rfl
    apply checkReach_single (.ADD .x14 .x11 .x12) (by decide) cdm_169 (by simp) s169 h169_pc rfl
    apply checkReach_single (.BGEU .x14 .x29 0x002c#13) (by decide) cdm_170 (by simp) s170 h170_pc rfl
    apply checkReach_linear checkBlk_171_179 cbm_171_179 (by decide) (by decide) s171 h171_pc h171_val
    apply checkReach_single (.JAL .x0 0x1fffd0#21) (by decide) cdm_180 (by simp) s180 h180_pc rfl
    exact ih (j + 1) (by omega) (acc / 17) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hacc_lt) sJ hJ_pc
      ((hJ_reg .x9 (by decide)).trans hx9) hJ_x10 ((hJ_reg .x11 (by decide)).trans hx11) hJ_x12
      ((hJ_reg .x13 (by decide)).trans hx13) ((hJ_reg .x28 (by decide)).trans hx28) ((hJ_reg .x29 (by decide)).trans hx29)
      (fun s hs hsge => (read_digest_congr sJ state _ (by unfold SCRATCH_SIB_LOW; omega)
        (fun w hw => by rw [hJ_mem, MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_SIB_LOW; omega)
          (by unfold SCRATCH_SIB_LOW; omega) (by omega))])).trans (hlow_rem s hs (by omega)))
      (fun s' hpc' hx10' hreg' hdig' hout' =>
        hcont s' hpc'
          (by rw [hx10', Nat.div_div_eq_div_mul, ← Nat.pow_succ'])
          (fun r hr => (hreg' r hr).trans (hJ_reg r hr))
          (fun k hk => by
            cases k with
            | zero =>
              simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one]
              exact (read_digest_congr s' sJ _ (by unfold SCRATCH_SIB_LOW; omega)
                (fun w hw => hout' _ (by unfold SCRATCH_SIB_LOW; omega) (Or.inl (by omega)))).trans hJ_cur_dig
            | succ k' =>
              have h1 := hdig' k' (by omega)
              have hidx : 11 * ch + (j + 1) + k' = 11 * ch + j + (k' + 1) := by omega
              simpa only [hidx, Nat.div_div_eq_div_mul, ← Nat.pow_succ'] using h1)
          (fun a ha hout => (hout' a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
            (by rw [hJ_mem, MachineState.getMem_setMem_ne (ck_bv64_ne ha (by unfold SCRATCH_SIB_LOW; omega)
              (by rcases hout with h | h <;> omega))])))

/-- Skip the fifth load for short groups. In that case the packed high bits
already occupy the byte lane immediately above the four low bytes. -/
private theorem ck_optional_fifth {b c : Nat} {comp : OracleComp World Bool}
    (state : MachineState) (ml ch hi ptr : Nat) (fifth : Byte)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 163))
    (hml : ml < LENGTH) (hch : 11 * ch < ml) (hhi : hi < 32)
    (hx6 : state.getReg .x6 = BitVec.ofNat 64 hi)
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 (11 * ch + 10))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 ptr)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 ml)
    (hptr : ptr + 4 < MEMORY_BYTES)
    (hbyte : 11 * ch + 10 ≤ ml → state.getByte (BitVec.ofNat 64 (ptr + 4)) = fifth)
    (hcont : ∀ t : MachineState,
      t.pc = BitVec.ofNat 64 (0x1000 + 4 * 167) →
      t.getReg .x6 = BitVec.ofNat 64 (if ml < 11 * ch + 10 then hi else fifth.toNat + hi * 2 ^ 8) →
      (∀ r, r ∉ [.x6, .x7] → t.getReg r = state.getReg r) →
      (∀ a, t.getMem a = state.getMem a) → CheckReach b t comp c) :
    CheckReach (4 + b) state comp c := by
  have hL := ck_len_eq
  let br := execInstrBr state (.BLTU .x29 .x12 16#13)
  have hr : ∀ r, br.getReg r = state.getReg r :=
    fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
  have hm : ∀ a, br.getMem a = state.getMem a :=
    fun a => getMem_execInstrBr_of_no_write state _ a rfl
  rw [show 4 + b = 1 + (3 + b) by omega]
  apply checkReach_single (.BLTU .x29 .x12 16#13) (by decide) cdm_160 (by simp) state hpc rfl
  by_cases hs : ml < 11 * ch + 10
  · have hp : br.pc = BitVec.ofNat 64 (0x1000 + 4 * 167) := by
      simp only [br, execInstrBr, hx29, hx12, hpc, ck_ult_of_lt (by omega) (by omega) hs,
        ↓reduceIte, setPC_pc]
      decide
    exact checkReach_mono (hcont br hp (by rw [if_pos hs, hr, hx6]) (fun r _ => hr r) hm)
      (by omega) le_rfl
  · have hp : br.pc = BitVec.ofNat 64 (0x1000 + 4 * 164) := by
      simp only [br, execInstrBr, hx29, hx12, hpc, ck_ult_of_ge (by omega) (by omega) (Nat.le_of_not_lt hs),
        Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
    let t := checkBlk_161_163.foldl execInstrBr br
    have hv : ∀ i (hi : i < checkBlk_161_163.length),
        memoryArgumentsValid ((checkBlk_161_163.take i).foldl execInstrBr br) checkBlk_161_163[i] = true := by
      intro i hi
      change i < 3 at hi
      interval_cases i
      · simp only [List.take_zero, List.foldl_nil, checkBlk_161_163, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, hr, hx21, show signExtend12 4#12 = BitVec.ofNat 64 4 by decide, ck_ofNat_add]
        exact ck_accessValid_1 _ (by omega)
      · rfl
      · rfl
    change CheckReach (checkBlk_161_163.length + b) br comp c
    apply checkReach_linear checkBlk_161_163 cbm_161_163 (by decide) (by decide) br hp hv
    apply hcont t
    · rw [pc_foldl_linear checkBlk_161_163 br (by decide), hp, ← BitVec.ofNat_add]; rfl
    · have hb : br.getByte (BitVec.ofNat 64 (ptr + 4)) = fifth :=
        (ck_getByte_of_getMem_eq br state _ (hm _)).trans (hbyte (by omega))
      have hf := fifth.isLt
      simp only [t, checkBlk_161_163, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hr, hx6, hx21,
        show signExtend12 4#12 = BitVec.ofNat 64 4 by decide, ck_ofNat_add, hb,
        show (8#6).toNat = 8 from rfl, ck_zeroExtend64_ofNat, ck_ofNat_shl, hs]
      rw [BitVec.or_comm, ck_bv_or_shift_add (k := 8) hf (by omega)]
    · exact fun r h => (foldl_execInstrBr_getReg_preserved _ _ _
        (reg_not_in_block checkBlk_161_163 [.x6, .x7] (by decide) r h)).trans (hr r)
    · exact fun a => (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_161_163 br a
        (by decide) (by simp)).trans (hm a)

private theorem ck_base17_outer_loop {b c : Nat}
    (top5bBase : Nat) (top5bBytes low28Bytes : List Byte)
    (low5 top5 : List Nat) (ml base5 : Nat) (hml_lt : ml < LENGTH)
    (hbase5_lo : SCRATCH_5BIT ≤ base5) (hbase5_hi : base5 + ml + (ml + 10) / 11 ≤ SCRATCH_5BIT + 3 * LENGTH)
    (ht5b_len : top5bBytes.length = chunkByteCount ml)
    (hl28_len : low28Bytes.length = 28 * ml)
    (hl5_len : low5.length = ml) (hl5_lt : ∀ v ∈ low5, v < 32)
    (ht5_len : top5.length = (ml + 10) / 11) (ht5_lt : ∀ v ∈ top5, v < 32)
    (hsrc_lt : top5bBase + top5bBytes.length ≤ SCRATCH_SIB_LOW)
    (ch remCh : Nat) (hsum : ch + remCh = (ml + 10) / 11)
    (prevTops : List Nat) (hpt_len : prevTops.length = min (11 * ch) ml)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 146))
    (hx9 : state.getReg .x9 = 17#64)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 ch)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (top5bBase + 5 * ch))
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 base5)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 ml)
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 ((ml + 10) / 11))
    (hsrc : ∀ j (hj : j < top5bBytes.length), state.getByte (BitVec.ofNat 64 (top5bBase + j)) = top5bBytes[j])
    (h5top : ∀ c' (hc' : c' < (ml + 10) / 11),
      state.getByte (BitVec.ofNat 64 (base5 + ml + c')) = BitVec.ofNat 8 (top5[c']'(ht5_len.symm ▸ hc')))
    (hdone : ∀ s (hs : s < min (11 * ch) ml),
      readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) +
          low5[s]'(by omega) * 2 ^ 224 + prevTops[s]'(by omega) * 2 ^ 229))
    (hrem : ∀ s (hs : s < ml), 11 * ch ≤ s →
      readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low5[s]'(by omega) * 2 ^ 224))
    {f : List Nat → OracleComp World Bool}
    (hcont : ∀ dss,
      (((List.range ((ml + 10) / 11)).drop ch).mapM fun ch' =>
        decodeBase17 (min 11 (ml - 11 * ch'))
          (bytesToNatLE ((top5bBytes.drop (5 * ch')).take (chunkWidth (min 11 (ml - 11 * ch')))) + top5.getD ch' 0 * 2 ^ (8 * chunkWidth (min 11 (ml - 11 * ch'))))) = some dss →
      (prevTops ++ dss.flatten).length = ml →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 187) →
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x20, .x21] → s'.getReg r = state.getReg r) →
      (∀ s (hs : s < ml),
        readBuffer s' (SCRATCH_SIB_LOW + 32 * s) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) +
            low5[s]'(by omega) * 2 ^ 224 + (prevTops ++ dss.flatten).getD s 0 * 2 ^ 229)) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_LOW ∨ SCRATCH_SIB_LOW + 32 * LENGTH ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (f (prevTops ++ dss.flatten)) c) :
    CheckReach (175 * remCh + 1 + b) state
      (match ((List.range ((ml + 10) / 11)).drop ch).mapM fun ch' =>
          decodeBase17 (min 11 (ml - 11 * ch'))
            (bytesToNatLE ((top5bBytes.drop (5 * ch')).take (chunkWidth (min 11 (ml - 11 * ch')))) + top5.getD ch' 0 * 2 ^ (8 * chunkWidth (min 11 (ml - 11 * ch')))) with
       | none => pure false
       | some dss => f (prevTops ++ dss.flatten)) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  let g : Nat → Option (List Nat) := fun ch' =>
    decodeBase17 (min 11 (ml - 11 * ch'))
      (bytesToNatLE ((top5bBytes.drop (5 * ch')).take (chunkWidth (min 11 (ml - 11 * ch')))) + top5.getD ch' 0 * 2 ^ (8 * chunkWidth (min 11 (ml - 11 * ch'))))
  change CheckReach (175 * remCh + 1 + b) state
    (match ((List.range ((ml + 10) / 11)).drop ch).mapM g with | none => pure false | some dss => f (prevTops ++ dss.flatten)) c
  induction remCh generalizing ch prevTops state with
  | zero =>
    have hch_eq : ch = (ml + 10) / 11 := by omega
    have hmin_eq : min (11 * ch) ml = ml := by omega
    have hdrop_nil : (List.range ((ml + 10) / 11)).drop ch = [] := List.drop_eq_nil_of_le (by simp; omega)
    let sBr := execInstrBr state (.BGEU .x20 .x30 0x00a4#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 187) := by
      have hult : BitVec.ult (BitVec.ofNat 64 ch) (BitVec.ofNat 64 ((ml + 10) / 11)) = false :=
        ck_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx30, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x00a4#13 = BitVec.ofNat 64 164 by decide, ck_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    simp only [Nat.mul_zero, Nat.zero_add, hdrop_nil, List.mapM_nil, pure]
    apply checkReach_single (.BGEU .x20 .x30 0x00a4#13) (by decide) cdm_143 (by simp) state hpc rfl
    exact hcont [] (by simp [hdrop_nil]) (by simp [hpt_len, hmin_eq]) sBr hBr_pc
      (fun r _ => hBr_reg r)
      (fun s hs => by
        rw [read_digest_congr sBr state _ (by unfold SCRATCH_SIB_LOW; omega) (fun _ _ => hBr_mem _)]
        simp only [List.flatten_nil, List.append_nil, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : s < prevTops.length), Option.getD_some]
        exact hdone s (by omega))
      (fun a _ _ => hBr_mem _)
  | succ remCh' ih =>
    have hch_lt : ch < (ml + 10) / 11 := by omega
    have hbase_lt : 11 * ch < ml := by omega
    have hdrop_cons : (List.range ((ml + 10) / 11)).drop ch = ch :: (List.range ((ml + 10) / 11)).drop (ch + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    let len := min 11 (ml - 11 * ch)
    let lo32 := bytesToNatLE ((top5bBytes.drop (5 * ch)).take 4)
    let fifth := top5bBytes[5 * ch + 4]!
    have hfour : 5 * ch + 4 ≤ top5bBytes.length := by
      rw [ht5b_len]; unfold chunkByteCount; split <;> omega
    have hfive : 11 * ch + 10 ≤ ml → 5 * ch + 5 ≤ top5bBytes.length := by
      intro h
      rw [ht5b_len]; unfold chunkByteCount; split <;> omega
    let hi5 := top5[ch]'(ht5_len.symm ▸ hch_lt)
    have hhi5_eq : top5.getD ch 0 = hi5 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : ch < top5.length), hi5]
    have hhi5_lt : hi5 < 32 := ht5_lt _ (List.getElem_mem _)
    have hlo32_lt : lo32 < 2 ^ 32 := by
      have h1 := ck_bytesToNatLE_lt ((top5bBytes.drop (5 * ch)).take 4)
      rw [show ((top5bBytes.drop (5 * ch)).take 4).length = 4 by simp; omega] at h1
      exact h1
    let high := if ml < 11 * ch + 10 then hi5 else fifth.toNat + hi5 * 2 ^ 8
    let acc := lo32 + high * 2 ^ 32
    have hacc_lt64 : acc < 2 ^ 64 := by
      have := fifth.isLt
      unfold acc high; split <;> omega
    let s144 := execInstrBr state (.BGEU .x20 .x30 0x00a4#13)
    let s160 := checkBlk_144_159.foldl execInstrBr s144
    have h144_pc : s144.pc = BitVec.ofNat 64 (0x1000 + 4 * 147) := by
      have hult : BitVec.ult (BitVec.ofNat 64 ch) (BitVec.ofNat 64 ((ml + 10) / 11)) = true :=
        ck_ult_of_lt (by omega) (by omega) hch_lt
      simp only [s144, execInstrBr, hx20, hx30, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have h144_reg : ∀ r, s144.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have h144_mem : ∀ a, s144.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have h144_val : ∀ (k : Nat) (hk : k < checkBlk_144_159.length),
        memoryArgumentsValid ((checkBlk_144_159.take k).foldl execInstrBr s144) checkBlk_144_159[k] = true := by
      intro k hk
      simp only [checkBlk_144_159, List.length_cons, List.length_nil] at hk
      interval_cases k
      all_goals
        try rfl
      · simp only [List.take_zero, List.foldl_nil, checkBlk_144_159, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, h144_reg, hx21, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
        exact ck_accessValid_1 _ (by unfold SCRATCH_SIB_LOW at *; omega)
      · simp only [checkBlk_144_159, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h144_reg, hx21,
          show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
        exact ck_accessValid_1 _ (by unfold SCRATCH_SIB_LOW at *; omega)
      · simp only [checkBlk_144_159, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h144_reg, hx21,
          show signExtend12 0x002#12 = BitVec.ofNat 64 2 by decide, ck_ofNat_add]
        exact ck_accessValid_1 _ (by unfold SCRATCH_SIB_LOW at *; omega)
      · simp only [checkBlk_144_159, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h144_reg, hx21,
          show signExtend12 0x003#12 = BitVec.ofNat 64 3 by decide, ck_ofNat_add]
        exact ck_accessValid_1 _ (by unfold SCRATCH_SIB_LOW at *; omega)
      · simp only [checkBlk_144_159, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h144_reg, hx20, hx23, hx29,
          ck_ofNat_add, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
        exact ck_accessValid_1 _ (by unfold SCRATCH_5BIT at *; omega)
    have h160_pc : s160.pc = BitVec.ofNat 64 (0x1000 + 4 * 163) := by
      rw [pc_foldl_linear checkBlk_144_159 s144 (by decide), h144_pc, ← BitVec.ofNat_add]; rfl
    have h160_mem : ∀ a, s160.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_144_159 s144 a (by decide) (by simp)).trans (h144_mem a)
    have h160_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x21] → s160.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved checkBlk_144_159 s144 r
        (reg_not_in_block checkBlk_144_159 [.x6, .x7, .x10, .x11, .x12, .x13, .x21] (by decide) r hr)).trans (h144_reg r)
    have h160_x10 : s160.getReg .x10 = BitVec.ofNat 64 lo32 := by
      have hb : ∀ o (ho : o < 4), s144.getByte (BitVec.ofNat 64 (top5bBase + 5 * ch + o)) = top5bBytes[5 * ch + o]'(by omega) := fun o ho => by
        rw [ck_getByte_of_getMem_eq s144 state _ (h144_mem _),
            show top5bBase + 5 * ch + o = top5bBase + (5 * ch + o) by omega]
        exact hsrc (5 * ch + o) (by omega)
      have hb0 := (top5bBytes[5 * ch + 0]'(by omega)).isLt
      have hb1 := (top5bBytes[5 * ch + 1]'(by omega)).isLt
      have hb2 := (top5bBytes[5 * ch + 2]'(by omega)).isLt
      have hb3 := (top5bBytes[5 * ch + 3]'(by omega)).isLt
      have hgetByte_step : ∀ (st : MachineState) (r : Reg) (v w : Word) (a : Word),
          ((st.setReg r v).setPC w).getByte a = st.getByte a := fun _ _ _ _ _ => by
        simp [MachineState.getByte]
      simp only [s160, checkBlk_144_159, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hgetByte_step,
        h144_reg, hx20, hx21, hx23, hx29,
        show signExtend12 0x000#12 = 0 by decide,
        show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide,
        show signExtend12 0x002#12 = BitVec.ofNat 64 2 by decide,
        show signExtend12 0x003#12 = BitVec.ofNat 64 3 by decide,
        ck_bv64_add_zero, ck_ofNat_add,
        show (0x08#6).toNat = 8 from rfl, show (0x10#6).toNat = 16 from rfl,
        show (0x18#6).toNat = 24 from rfl,
        hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
        show s144.getByte (BitVec.ofNat 64 (top5bBase + 5 * ch)) = top5bBytes[5 * ch + 0]'(by omega) by simpa using hb 0 (by decide),
        ck_zeroExtend64_ofNat, ck_ofNat_shl]
      rw [ck_bv_or_shift_add (k := 8) (by omega) (by omega),
          ck_bv_or_shift_add (k := 16) (by omega) (by omega),
          ck_bv_or_shift_add (k := 24) (by omega) (by omega)]
      have hlo32_exp : lo32 = (top5bBytes[5 * ch + 0]'(by omega)).toNat +
          (top5bBytes[5 * ch + 1]'(by omega)).toNat * 2 ^ 8 +
          (top5bBytes[5 * ch + 2]'(by omega)).toNat * 2 ^ 16 +
          (top5bBytes[5 * ch + 3]'(by omega)).toNat * 2 ^ 24 := by
        dsimp only [lo32]
        rw [ck_bytesToNatLE_eq_sum]
        have hl4 : ((top5bBytes.drop (5 * ch)).take 4).length = 4 := by simp; omega
        rw [hl4]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
        repeat rw [getElem!_pos _ _ (by omega)]
        simp only [List.getElem_take, List.getElem_drop]
      rw [hlo32_exp]
    have h160_x11 : s160.getReg .x11 = BitVec.ofNat 64 (11 * ch) := by
      simp only [s160, checkBlk_144_159, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        h144_reg, hx20, show signExtend12 0x00b#12 = BitVec.ofNat 64 11 by decide,
        ck_bv64_zero64_add, ck_ofNat_mul]
      exact congrArg (BitVec.ofNat 64) (Nat.mul_comm _ _)
    have h160_x12 : s160.getReg .x12 = BitVec.ofNat 64 (11 * ch + 10) := by
      simp only [s160, checkBlk_144_159, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        h144_reg, hx20, show signExtend12 11#12 = BitVec.ofNat 64 11 by decide,
        show signExtend12 10#12 = BitVec.ofNat 64 10 by decide,
        ck_bv64_zero64_add, ck_ofNat_mul, ck_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have h160_x13 : s160.getReg .x13 = 11#64 := by
      simp only [s160, checkBlk_144_159, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x00b#12 = 11#64 by decide, ck_bv64_zero64_add]
    have h160_x6 : s160.getReg .x6 = BitVec.ofNat 64 hi5 := by
      have htop_b : s144.getByte (BitVec.ofNat 64 (base5 + (ml + ch))) = BitVec.ofNat 8 hi5 := by
        rw [ck_getByte_of_getMem_eq s144 state _ (h144_mem _), show base5 + (ml + ch) = base5 + ml + ch by omega]
        exact h5top ch hch_lt
      have hgetByte_step : ∀ (st : MachineState) (r : Reg) (v w : Word) (a : Word),
          ((st.setReg r v).setPC w).getByte a = st.getByte a := fun _ _ _ _ _ => by
        simp [MachineState.getByte]
      simp only [s160, checkBlk_144_159, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hgetByte_step,
        h144_reg, hx20, hx23, hx29, show signExtend12 0#12 = 0 by decide,
        ck_bv64_add_zero, ck_ofNat_add, htop_b, ck_zeroExtend64_ofNat]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hi5 < 256)]
    have h160_x21 : s160.getReg .x21 = BitVec.ofNat 64 (top5bBase + 5 * ch) :=
      (foldl_execInstrBr_getReg_preserved checkBlk_144_159 s144 .x21 (by decide)).trans
        ((h144_reg .x21).trans hx21)
    refine checkReach_mono (b1 := 1 + (checkBlk_144_159.length + (4 + (checkBlk_164_167.length +
      (13 * len + 3 + (1 + (3 + (175 * remCh' + 1 + b)))))))) ?_
      (by change 1 + (16 + (4 + (4 + (13 * len + 3 + (1 + (3 + _)))))) ≤ _; omega) le_rfl
    apply checkReach_single (.BGEU .x20 .x30 0x00a4#13) (by decide) cdm_143 (by simp) state hpc rfl
    apply checkReach_linear checkBlk_144_159 cbm_144_159 (by decide) (by decide) s144 h144_pc h144_val
    apply ck_optional_fifth s160 ml ch hi5 (top5bBase + 5 * ch) fifth h160_pc hml_lt hbase_lt hhi5_lt
      h160_x6 h160_x12 h160_x21 ((h160_reg .x29 (by decide)).trans hx29)
      (by unfold SCRATCH_SIB_LOW MEMORY_BYTES at *; omega)
      (by
        intro hlong
        have := hfive hlong
        rw [ck_getByte_of_getMem_eq s160 state _ (h160_mem _), Nat.add_assoc, hsrc _ (by omega)]
        unfold fifth; rw [getElem!_pos _ _ (by omega)])
    intro s164 h164_pc h164_x6 h164_reg h164_mem
    let s168 := checkBlk_164_167.foldl execInstrBr s164
    have h168_pc : s168.pc = BitVec.ofNat 64 (0x1000 + 4 * 171) := by
      rw [pc_foldl_linear checkBlk_164_167 _ (by decide), h164_pc, ← BitVec.ofNat_add]; rfl
    have h168_mem : ∀ a, s168.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_164_167 s164 a (by decide) (by simp)).trans
        ((h164_mem a).trans (h160_mem a))
    have h168_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x21] → s168.getReg r = state.getReg r := by
      intro r hr
      exact (foldl_execInstrBr_getReg_preserved checkBlk_164_167 s164 r
        (reg_not_in_block _ [.x6, .x7, .x10, .x11, .x12, .x13, .x21] (by decide) r hr)).trans
        ((h164_reg r (fun h => hr (ck_mem_subset _ _ (by decide) h))).trans (h160_reg r hr))
    have h168_x10 : s168.getReg .x10 = BitVec.ofNat 64 acc := by
      change s164.getReg .x6 = BitVec.ofNat 64 high at h164_x6
      simp only [s168, checkBlk_164_167, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h164_reg .x10 (by decide), h160_x10, h164_x6, show (32#6).toNat = 32 from rfl, ck_ofNat_shl]
      exact ck_bv_or_shift_add (x := lo32) (y := high) (k := 32) hlo32_lt hacc_lt64
    have h168_x11 : s168.getReg .x11 = BitVec.ofNat 64 (11 * ch) :=
      (foldl_execInstrBr_getReg_preserved checkBlk_164_167 s164 .x11 (by decide)).trans
        ((h164_reg .x11 (by decide)).trans h160_x11)
    have h168_x12 : s168.getReg .x12 = BitVec.ofNat 64 0 := by
      simp only [s168, checkBlk_164_167, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0#12 = 0 by decide]; rfl
    have h168_x13 : s168.getReg .x13 = 11#64 :=
      (foldl_execInstrBr_getReg_preserved checkBlk_164_167 s164 .x13 (by decide)).trans
        ((h164_reg .x13 (by decide)).trans h160_x13)
    have h168_x21 : s168.getReg .x21 = BitVec.ofNat 64 (top5bBase + 5 * (ch + 1)) := by
      simp only [s168, checkBlk_164_167, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h164_reg .x21 (by decide), h160_x21, show signExtend12 5#12 = BitVec.ofNat 64 5 by decide, ck_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    apply checkReach_linear checkBlk_164_167 cbm_164_167 (by decide) (by decide) s164 h164_pc
      (fun i hi => by change i < 4 at hi; interval_cases i <;> rfl)
    apply ck_base17_inner_loop low28Bytes low5 ml hml_lt hl28_len hl5_len hl5_lt ch hbase_lt
      0 len (Nat.zero_add _) acc hacc_lt64 s168 h168_pc
      ((h168_reg .x9 (by decide)).trans hx9) h168_x10 h168_x11 h168_x12 h168_x13
      ((h168_reg .x28 (by decide)).trans hx28) ((h168_reg .x29 (by decide)).trans hx29)
      (fun s hs hsge => (read_digest_congr s168 state _ (by unfold SCRATCH_SIB_LOW; omega) (fun _ _ => h168_mem _)).trans (hrem s hs (by omega)))
    intro s181 h181_pc h181_x10 h181_reg h181_dig h181_out
    let sBr := execInstrBr s181 (.BNE .x10 .x0 0x02e8#13)
    have hBr_reg : ∀ r, sBr.getReg r = s181.getReg r := fun r => getReg_execInstrBr_of_ne s181 _ r (by simp [instrDestReg])
    have hBr_mem : ∀ a, sBr.getMem a = s181.getMem a := fun a => getMem_execInstrBr_of_no_write s181 _ a rfl
    have hg_eq : g ch = decodeBase17 len acc := by
      simp only [g, hhi5_eq, len, chunkWidth, acc, high]
      by_cases hshort : ml < 11 * ch + 10
      · rw [if_pos (by omega : min 11 (ml - 11 * ch) < 10), if_pos hshort]
      · have h5 := hfive (by omega)
        rw [if_neg (by omega : ¬ min 11 (ml - 11 * ch) < 10), if_neg hshort]
        have hsplit : bytesToNatLE ((top5bBytes.drop (5 * ch)).take 5) = lo32 + fifth.toNat * 2 ^ 32 := by
          unfold lo32 fifth
          have hl5 : ((top5bBytes.drop (5 * ch)).take 5).length = 5 := by simp; omega
          have hl4 : ((top5bBytes.drop (5 * ch)).take 4).length = 4 := by simp; omega
          rw [ck_bytesToNatLE_eq_sum, ck_bytesToNatLE_eq_sum, hl5, hl4]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero]
          repeat rw [getElem!_pos _ _ (by omega)]
          simp only [List.getElem_take, List.getElem_drop]
        rw [hsplit]
        congr 1
        ring
    rw [hdrop_cons, List.mapM_cons, hg_eq, decodeBase17_eq_ite]
    apply checkReach_single (.BNE .x10 .x0 0x02e8#13) (by decide) cdm_181 (by simp) s181 h181_pc rfl
    by_cases hres : acc / 17 ^ len = 0
    · simp only [hres, ↓reduceIte]
      let ds := (List.range len).map fun k => (acc / 17 ^ k) % 17
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 185) := by
        have h10 : s181.getReg .x10 = 0#64 := by rw [h181_x10, hres]
        simp only [sBr, execInstrBr, h10, getReg_x0, h181_pc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      let s183 := execInstrBr sBr (.ADDI .x20 .x20 0x001#12)
      let sJ := execInstrBr s183 (.JAL .x0 0x1fff60#21)
      have h183_pc : s183.pc = BitVec.ofNat 64 (0x1000 + 4 * 186) := by simp only [s183, execInstrBr, setPC_pc, hBr_pc, pc_add_4]
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 146) := by
        simp only [sJ, execInstrBr, setPC_pc, h183_pc]
        rw [show signExtend21 0x1fff60#21 = BitVec.ofNat 64 (2 ^ 64 - 160) by decide, ck_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      have hJ_mem : ∀ a, sJ.getMem a = s181.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write s183 _ a rfl).trans ((getMem_execInstrBr_of_no_write sBr _ a rfl).trans (hBr_mem a))
      have hJ_reg : ∀ r, r ≠ .x20 → sJ.getReg r = s181.getReg r := fun r hr =>
        (ck_getReg_jal_x0 s183 _ r).trans ((getReg_execInstrBr_of_ne sBr _ r (by simp [instrDestReg, hr.symm])).trans (hBr_reg r))
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (ch + 1) := by
        rw [ck_getReg_jal_x0]
        have h20 : sBr.getReg .x20 = BitVec.ofNat 64 ch := (hBr_reg .x20).trans ((h181_reg .x20 (by decide)).trans ((h168_reg .x20 (by decide)).trans hx20))
        simp only [s183, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h20, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      have hmatch_eq : (match (do let a ← some ds; let rest ← ((List.range ((ml + 10) / 11)).drop (ch + 1)).mapM g; pure (a :: rest) : Option (List (List Nat))) with
            | none => pure false | some dss => f (prevTops ++ dss.flatten)) =
          (match ((List.range ((ml + 10) / 11)).drop (ch + 1)).mapM g with
            | none => pure false | some rest => f ((prevTops ++ ds) ++ rest.flatten)) := by
        cases ((List.range ((ml + 10) / 11)).drop (ch + 1)).mapM g with
        | none => rfl
        | some rest => simp [List.flatten_cons, List.append_assoc]
      rw [hmatch_eq]
      refine checkReach_mono (b1 := 1 + (1 + (175 * remCh' + 1 + b))) ?_ (by omega) le_rfl
      apply checkReach_single (.ADDI .x20 .x20 0x001#12) (by decide) cdm_182 (by simp) sBr hBr_pc rfl
      apply checkReach_single (.JAL .x0 0x1fff60#21) (by decide) cdm_183 (by simp) s183 h183_pc rfl
      exact ih (ch + 1) (by omega) (prevTops ++ ds) (by simp [ds, hpt_len, len]; omega) sJ hJ_pc
        ((hJ_reg .x9 (by decide)).trans ((h181_reg .x9 (by decide)).trans ((h168_reg .x9 (by decide)).trans hx9)))
        hJ_x20
        ((hJ_reg .x21 (by decide)).trans ((h181_reg .x21 (by decide)).trans h168_x21))
        ((hJ_reg .x23 (by decide)).trans ((h181_reg .x23 (by decide)).trans ((h168_reg .x23 (by decide)).trans hx23)))
        ((hJ_reg .x28 (by decide)).trans ((h181_reg .x28 (by decide)).trans ((h168_reg .x28 (by decide)).trans hx28)))
        ((hJ_reg .x29 (by decide)).trans ((h181_reg .x29 (by decide)).trans ((h168_reg .x29 (by decide)).trans hx29)))
        ((hJ_reg .x30 (by decide)).trans ((h181_reg .x30 (by decide)).trans ((h168_reg .x30 (by decide)).trans hx30)))
        (fun j hj => by
          rw [ck_getByte_of_getMem_eq sJ state _ ((hJ_mem _).trans ((h181_out _ (by unfold SCRATCH_SIB_LOW at *; omega)
            (Or.inl (by unfold SCRATCH_SIB_LOW at *; omega))).trans (h168_mem _)))]
          exact hsrc j hj)
        (fun c' hc' => by
          rw [ck_getByte_of_getMem_eq sJ state _ ((hJ_mem _).trans ((h181_out _ (by unfold SCRATCH_5BIT at *; omega)
            (Or.inr (by unfold SCRATCH_SIB_LOW SCRATCH_5BIT at *; omega))).trans (h168_mem _)))]
          exact h5top c' hc')
        (fun s hs => by
          rw [read_digest_congr sJ s181 _ (by unfold SCRATCH_SIB_LOW; omega) (fun _ _ => hJ_mem _)]
          by_cases hlt : s < 11 * ch
          · rw [List.getElem_append_left (by omega : s < prevTops.length)]
            exact (read_digest_congr s181 state _ (by unfold SCRATCH_SIB_LOW; omega)
              (fun w hw => (h181_out _ (by unfold SCRATCH_SIB_LOW; omega) (Or.inl (by omega))).trans (h168_mem _))).trans
              (hdone s (by omega))
          · have hk : s - 11 * ch < len := by omega
            have h1 := h181_dig (s - 11 * ch) hk
            simp only [Nat.add_zero, show 11 * ch + (s - 11 * ch) = s by omega] at h1
            rw [List.getElem_append_right (by omega : prevTops.length ≤ s)]
            have hidx : s - prevTops.length = s - 11 * ch := by omega
            simp only [ds, hidx, List.getElem_map, List.getElem_range]
            exact h1)
        (fun s hs hsge => (read_digest_congr sJ state _ (by unfold SCRATCH_SIB_LOW; omega)
          (fun w hw => (hJ_mem _).trans ((h181_out _ (by unfold SCRATCH_SIB_LOW; omega) (Or.inr (by omega))).trans (h168_mem _)))).trans
          (hrem s hs (by omega)))
        (fun rest hrest hlen_rest s' hpc' hreg' hdig' hout' => by
          have hfull : ((List.range ((ml + 10) / 11)).drop ch).mapM g = some (ds :: rest) := by
            rw [hdrop_cons, List.mapM_cons, hg_eq, decodeBase17_eq_ite]
            simp only [hres, ↓reduceIte]
            change (do let a ← some ds; let b ← ((List.range ((ml + 10) / 11)).drop (ch + 1)).mapM g; pure (a :: b)) = some (ds :: rest)
            rw [hrest]; rfl
          have heq_f : (prevTops ++ ds) ++ rest.flatten = prevTops ++ (ds :: rest).flatten := by simp [List.flatten_cons]
          rw [heq_f] at hlen_rest hdig' ⊢
          exact hcont (ds :: rest) hfull hlen_rest s' hpc'
            (fun r hr => (hreg' r hr).trans ((hJ_reg r (by intro h; subst h; exact hr (by decide))).trans
              ((h181_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
                (h168_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))))
            hdig'
            (fun a ha hout => (hout' a ha hout).trans ((hJ_mem _).trans ((h181_out a ha
              (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans (h168_mem _)))))
    · simp only [hres, ↓reduceIte]
      change CheckReach _ _ (match (none : Option (List (List Nat))) with | none => pure false | some dss => f (prevTops ++ dss.flatten)) c
      dsimp only
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 370) := by
        have hneq : (BitVec.ofNat 64 (acc / 17 ^ len) != 0#64) = true := by
          simp only [bne_iff_ne]; exact ck_bv64_ne (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hacc_lt64) (by decide) hres
        simp only [sBr, execInstrBr, h181_x10, getReg_x0, h181_pc, hneq, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x02e8#13 = BitVec.ofNat 64 744 by decide, ck_ofNat_add]
      exact checkReach_mono (checkReach_reject sBr hBr_pc) (by omega) (Nat.zero_le _)

/-! ### Phase 3e: Cap-31 Sibling Copy (`193..206`) -/

private theorem ck_cap31_loop {b c : Nat}
    (cap31Base : Nat) (cap31Bytes : List Byte) (mh : Nat) (hmh_lt : mh < 128)
    (hc31_len : cap31Bytes.length = 31 * mh)
    (hsrc_lt : cap31Base + 31 * mh ≤ SCRATCH_SIB_CAP)
    (t rem : Nat) (hsum : t + rem = mh)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 193))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 t)
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 (cap31Base + 31 * t))
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 SCRATCH_SIB_CAP)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 mh)
    (hsrc : ∀ j (hj : j < cap31Bytes.length), state.getByte (BitVec.ofNat 64 (cap31Base + j)) = cap31Bytes[j])
    (hdone : ∀ s, s < t →
      readBuffer state (SCRATCH_SIB_CAP + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((cap31Bytes.drop (31 * s)).take 31)))
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 207) →
      (∀ r, r ∉ [.x6, .x10, .x11, .x12, .x20, .x22] → s'.getReg r = state.getReg r) →
      (∀ s, s < mh →
        readBuffer s' (SCRATCH_SIB_CAP + 32 * s) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((cap31Bytes.drop (31 * s)).take 31))) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_CAP ∨ SCRATCH_SIB_CAP + 32 * 128 ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' comp c) :
    CheckReach (194 * rem + 1 + b) state comp c := by
  have hM := ck_mem_eq
  have hcap_rg : SCRATCH_SIB_CAP + 32 * 128 ≤ MEMORY_BYTES := by unfold SCRATCH_SIB_CAP; omega
  induction rem generalizing t state with
  | zero =>
    have ht_eq : t = mh := by omega
    let sBr := execInstrBr state (.BGEU .x20 .x31 0x0038#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 207) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 mh) = false := ck_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx31, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0038#13 = BitVec.ofNat 64 56 by decide, ck_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    simp only [Nat.mul_zero, Nat.zero_add]
    apply checkReach_single (.BGEU .x20 .x31 0x0038#13) (by decide) cdm_190 (by simp) state hpc rfl
    exact hcont sBr hBr_pc (fun r _ => hBr_reg r)
      (fun s hs => (read_digest_congr sBr state _ (by unfold SCRATCH_SIB_CAP; omega) (fun _ _ => hBr_mem _)).trans (hdone s (by omega)))
      (fun a _ _ => hBr_mem _)
  | succ rem' ih =>
    have ht_lt : t < mh := by omega
    let s191 := execInstrBr state (.BGEU .x20 .x31 0x0038#13)
    let s195 := checkBlk_191_194.foldl execInstrBr s191
    have h191_pc : s191.pc = BitVec.ofNat 64 (0x1000 + 4 * 194) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 mh) = true := ck_ult_of_lt (by omega) (by omega) ht_lt
      simp only [s191, execInstrBr, hx20, hx31, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have h191_reg : ∀ r, s191.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have h191_mem : ∀ a, s191.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have h195_pc : s195.pc = BitVec.ofNat 64 (0x1000 + 4 * 198) := by
      rw [pc_foldl_linear checkBlk_191_194 s191 (by decide), h191_pc, ← BitVec.ofNat_add]; rfl
    have h195_mem : ∀ a, s195.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_191_194 s191 a (by decide) (by simp)).trans (h191_mem a)
    have h195_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x12] → s195.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved checkBlk_191_194 s191 r
        (reg_not_in_block checkBlk_191_194 [.x6, .x10, .x11, .x12] (by decide) r hr)).trans (h191_reg r)
    have h195_x10 : s195.getReg .x10 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * t + 0) := by
      simp only [s195, checkBlk_191_194, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h191_reg, hx20, hx30, show (0x05#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have h195_x11 : s195.getReg .x11 = BitVec.ofNat 64 0 := by
      simp only [s195, checkBlk_191_194, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide]; rfl
    have h195_x12 : s195.getReg .x12 = BitVec.ofNat 64 31 := by
      simp only [s195, checkBlk_191_194, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x01f#12 = BitVec.ofNat 64 31 by decide, ck_bv64_zero64_add]
    rw [show 194 * (rem' + 1) + 1 + b = 1 + (checkBlk_191_194.length + (6 * 31 + (checkBlk_201_202.length + (1 + (194 * rem' + 1 + b))))) by
      change 194 * (rem' + 1) + 1 + b = 1 + (4 + (186 + (2 + (1 + (194 * rem' + 1 + b))))); omega]
    apply checkReach_single (.BGEU .x20 .x31 0x0038#13) (by decide) cdm_190 (by simp) state hpc rfl
    apply checkReach_linear checkBlk_191_194 cbm_191_194 (by decide) (by decide) s191 h191_pc
      (fun i hi => by simp only [checkBlk_191_194, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_copy_bytes_loop (Or.inr ⟨rfl, rfl, rfl⟩) cbm_195_199 cdm_200
      (cap31Base + 31 * t) (SCRATCH_SIB_CAP + 32 * t) 31 0 31 (by decide) rfl
      (by unfold SCRATCH_SIB_CAP at *; omega) (by unfold SCRATCH_SIB_CAP; omega) (Or.inl (by omega))
      s195 h195_pc (by simpa using (h195_reg .x22 (by decide)).trans hx22) h195_x10 h195_x11 h195_x12
    intro sCp hCp_pc hCp_x22 hCp_x10 hCp_reg hCp_bytes hCp_out hCp_mem
    have hCp_x20 : sCp.getReg .x20 = BitVec.ofNat 64 t := (hCp_reg .x20 (by decide)).trans ((h195_reg .x20 (by decide)).trans hx20)
    let s203 := checkBlk_201_202.foldl execInstrBr sCp
    let sJ := execInstrBr s203 (.JAL .x0 0x1fffcc#21)
    have h201_val : ∀ (k : Nat) (hk : k < checkBlk_201_202.length),
        memoryArgumentsValid ((checkBlk_201_202.take k).foldl execInstrBr sCp) checkBlk_201_202[k] = true := by
      intro k hk
      simp only [checkBlk_201_202, List.length_cons, List.length_nil] at hk
      interval_cases k
      · simp only [List.take_zero, List.foldl_nil, checkBlk_201_202, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, hCp_x10, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
        exact ck_accessValid_1 _ (by unfold SCRATCH_SIB_CAP; omega)
      · rfl
    have h203_pc : s203.pc = BitVec.ofNat 64 (0x1000 + 4 * 206) := by
      rw [pc_foldl_linear checkBlk_201_202 sCp (by decide), hCp_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 193) := by
      simp only [sJ, execInstrBr, setPC_pc, h203_pc]
      rw [show signExtend21 0x1fffcc#21 = BitVec.ofNat 64 (2 ^ 64 - 52) by decide, ck_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    have hJ_reg : ∀ r, r ≠ .x20 → sJ.getReg r = sCp.getReg r := fun r hr =>
      (ck_getReg_jal_x0 s203 _ r).trans
        (foldl_execInstrBr_getReg_preserved checkBlk_201_202 sCp r
          (reg_not_in_block checkBlk_201_202 [.x20] (by decide) r (by simp [hr])))
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (t + 1) := by
      rw [ck_getReg_jal_x0]
      simp only [s203, checkBlk_201_202, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hCp_x20, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
    have hJ_mem : ∀ a, sJ.getMem a = (sCp.setByte (BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * t + 31)) 0#8).getMem a := by
      intro a
      rw [getMem_execInstrBr_of_no_write s203 _ a rfl]
      simp only [s203, checkBlk_201_202, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, getReg_x0, hCp_x10,
        show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero, show (0#64).truncate 8 = 0#8 from rfl]
    have hJ_byte : ∀ a, sJ.getByte a = (sCp.setByte (BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * t + 31)) 0#8).getByte a := fun a => by
      simp only [MachineState.getByte, hJ_mem]
    have hJ_out_slot : ∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_CAP + 32 * t ∨ SCRATCH_SIB_CAP + 32 * t + 32 ≤ a) →
        sJ.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hout => by
      rw [hJ_mem, ck_setByte_getMem_of_region_disj _ a (SCRATCH_SIB_CAP + 32 * t + 31)
        (SCRATCH_SIB_CAP + 32 * t) (SCRATCH_SIB_CAP + 32 * t + 32) 0#8 ha (by unfold SCRATCH_SIB_CAP; omega)
        (by unfold SCRATCH_SIB_CAP; omega) (by omega) hout]
      exact (hCp_mem a (SCRATCH_SIB_CAP + 32 * t) (SCRATCH_SIB_CAP + 32 * t + 32)
        ha (by unfold SCRATCH_SIB_CAP; omega) (by omega) (by omega) hout).trans (h195_mem _)
    have hJ_cur_dig : readBuffer sJ (SCRATCH_SIB_CAP + 32 * t) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((cap31Bytes.drop (31 * t)).take 31)) := by
      have hlen31 : ((cap31Bytes.drop (31 * t)).take 31).length = 31 := by simp [hc31_len]; omega
      exact ck_readBuffer_32_from_bytes sJ (SCRATCH_SIB_CAP + 32 * t) ((cap31Bytes.drop (31 * t)).take 31) (by omega)
        (fun j hj => by
          rw [hJ_byte, ck_setByte_getByte_of_ne _ (SCRATCH_SIB_CAP + 32 * t + j) (SCRATCH_SIB_CAP + 32 * t + 31) 0#8
            (by unfold SCRATCH_SIB_CAP; omega) (by unfold SCRATCH_SIB_CAP; omega) (by omega)]
          have hc := hCp_bytes j (by omega)
          simp only [Nat.add_zero] at hc
          rw [hc, ck_getByte_of_getMem_eq s195 state _ (h195_mem _),
            show cap31Base + 31 * t + j = cap31Base + (31 * t + j) by omega, hsrc (31 * t + j) (by omega),
            List.getElem_take, List.getElem_drop])
        (fun j hj1 hj2 => by
          have hjeq : j = 31 := by omega
          subst hjeq; rw [hJ_byte, ck_setByte_getByte_eq])
    apply checkReach_linear checkBlk_201_202 cbm_201_202 (by decide) (by decide) sCp hCp_pc h201_val
    apply checkReach_single (.JAL .x0 0x1fffcc#21) (by decide) cdm_203 (by simp) s203 h203_pc rfl
    exact ih (t + 1) (by omega) sJ hJ_pc hJ_x20
      (by rw [hJ_reg .x22 (by decide), hCp_x22]; exact congrArg (BitVec.ofNat 64) (by omega))
      ((hJ_reg .x30 (by decide)).trans ((hCp_reg .x30 (by decide)).trans ((h195_reg .x30 (by decide)).trans hx30)))
      ((hJ_reg .x31 (by decide)).trans ((hCp_reg .x31 (by decide)).trans ((h195_reg .x31 (by decide)).trans hx31)))
      (fun j hj => by
        rw [ck_getByte_of_getMem_eq sJ state _ (hJ_out_slot _ (by unfold SCRATCH_SIB_CAP at *; omega)
          (Or.inl (by unfold SCRATCH_SIB_CAP at *; omega)))]
        exact hsrc j hj)
      (fun s hs => by
        by_cases hst : s = t
        · subst hst; exact hJ_cur_dig
        · exact (read_digest_congr sJ state _ (by unfold SCRATCH_SIB_CAP; omega)
            (fun w hw => hJ_out_slot _ (by unfold SCRATCH_SIB_CAP; omega) (Or.inl (by omega)))).trans (hdone s (by omega)))
      (fun s' hpc' hreg' hdig' hout' =>
        hcont s' hpc'
          (fun r hr => (hreg' r hr).trans ((hJ_reg r (by intro h; subst h; exact hr (by decide))).trans
            ((hCp_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
              (h195_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))))
          hdig'
          (fun a ha hout => (hout' a ha hout).trans (hJ_out_slot a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]))))

/-! ### Initial State Input Buffer Lemmas & Top-Level `check_parse_spec` (`0..204`) -/

theorem ck_attach_sort_map_val (positions : Positions) :
    (positions.attach.sort (fun i j => i.1 ≤ j.1)).map Subtype.val = positions.sort (· ≤ ·) := by
  have hnd1 : ((positions.attach.sort (fun i j => i.1 ≤ j.1)).map Subtype.val).Nodup :=
    (Finset.sort_nodup positions.attach _).map Subtype.val_injective
  have hnd2 : (positions.sort (· ≤ ·)).Nodup := Finset.sort_nodup positions _
  have hperm : ((positions.attach.sort (fun i j => i.1 ≤ j.1)).map Subtype.val).Perm (positions.sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    simp only [List.mem_map, Finset.mem_sort, Finset.mem_attach, true_and, Subtype.exists, exists_prop, exists_eq_right]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (List.pairwise_map.mpr (Finset.pairwise_sort positions.attach _))
    (Finset.pairwise_sort positions _)

theorem ck_sorted_active_pairwise_lt (positions : Positions) :
    ((positions.attach.sort (fun i j => i.1 ≤ j.1)).map fun i => i.1.val).Pairwise (· < ·) := by
  have hle : ((positions.attach.sort (fun i j => i.1 ≤ j.1)).map fun i => i.1.val).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (Finset.pairwise_sort positions.attach _)
  have hnd : ((positions.attach.sort (fun i j => i.1 ≤ j.1)).map fun i => i.1.val).Nodup :=
    (Finset.sort_nodup positions.attach _).map (fun a b h => Subtype.ext (Fin.ext h))
  exact List.Pairwise.imp (fun h => lt_of_le_of_ne h.1 h.2) (hle.and hnd)

theorem ck_initial_root (input : CheckInput) (_hplen : input.proof.length ≤ submission.sizes.proof) :
    readBuffer (submission.initialState .check input) CHECK_ROOT_BASE 32 = input.commitment := by
  have hM := ck_mem_eq
  have hbytes : ∀ j < 32, (submission.initialState .check input).getByte (BitVec.ofNat 64 (CHECK_ROOT_BASE + j)) =
      input.commitment.extractLsb' (8 * (0 + j)) 8 := by
    intro j hj
    rw [initial_input_byte submission .check input _ (by unfold CHECK_ROOT_BASE; omega)]
    unfold inputByte Submission.inputBuffers fixedBuffer
    have hcl : submission.layout.commitment = CHECK_ROOT_BASE := rfl
    have hdb : (DIGEST_BITS + 7) / 8 = 32 := rfl
    simp only [hcl, hdb, List.find?_cons, show (CHECK_ROOT_BASE ≤ CHECK_ROOT_BASE + j ∧ CHECK_ROOT_BASE + j < CHECK_ROOT_BASE + 32) by omega,
      and_self, decide_true, Nat.add_sub_cancel_left, Nat.zero_add]
  have hrb := read_serialized_slice (submission.initialState .check input) input.commitment CHECK_ROOT_BASE 0 32 hbytes
  rw [hrb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', Nat.mul_zero, Nat.shiftRight_zero, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt input.commitment.isLt

theorem ck_initial_index (input : CheckInput) (i : Nat)
    (hi : i < (input.positions.attach.sort (fun a b => a.1 ≤ b.1)).length) :
    (submission.initialState .check input).getMem (BitVec.ofNat 64 (CHECK_IDX_BASE + 8 * i)) =
      BitVec.ofNat 64 ((input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i].1.val) := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hlen : (input.positions.sort (· ≤ ·)).length = input.positions.card := Finset.length_sort _
  have hcard : input.positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ input.positions
  have hi_card : i < input.positions.card := by simpa using hi
  have hlen_a : (input.positions.attach.sort (fun a b => a.1 ≤ b.1)).length = input.positions.card := by simp
  have hmap := ck_attach_sort_map_val input.positions
  have hidx_eq : (input.positions.sort (· ≤ ·))[i]'(by omega) = (input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i].1 := by
    have h1 := congrArg (fun l => l[i]?) hmap
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, List.getElem?_eq_getElem (by omega)] at h1
    exact (Option.some.inj h1).symm
  rw [initial_input_word submission .check input _ (by unfold CHECK_IDX_BASE; omega)]
  have hbytes : ∀ j < 8, inputByte submission .check input (CHECK_IDX_BASE + 8 * i + j) =
      BitVec.ofNat 8 (((input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i].1.val) / 2 ^ (8 * j)) := by
    intro j hj
    unfold inputByte Submission.inputBuffers fixedBuffer positionsBuffer
    have hcl : submission.layout.commitment = CHECK_ROOT_BASE := rfl
    have hil : submission.layout.indices = CHECK_IDX_BASE := rfl
    have hdb : (DIGEST_BITS + 7) / 8 = 32 := rfl
    have hnot_c : ¬ (CHECK_ROOT_BASE ≤ CHECK_IDX_BASE + 8 * i + j ∧ CHECK_IDX_BASE + 8 * i + j < CHECK_ROOT_BASE + 32) := by
      unfold CHECK_ROOT_BASE CHECK_IDX_BASE; omega
    have hin_i : CHECK_IDX_BASE ≤ CHECK_IDX_BASE + 8 * i + j ∧ CHECK_IDX_BASE + 8 * i + j < CHECK_IDX_BASE + 8 * (input.positions.sort (· ≤ ·)).length := by
      unfold CHECK_IDX_BASE; omega
    simp only [hcl, hil, hdb, List.find?_cons, decide_eq_false hnot_c, decide_eq_true hin_i,
      show CHECK_IDX_BASE + 8 * i + j - CHECK_IDX_BASE = 8 * i + j by omega,
      show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega,
      List.getElem?_eq_getElem (by omega : i < (input.positions.sort (· ≤ ·)).length), hidx_eq]
  have hsum_eq : ∑ j ∈ Finset.range 8, (inputByte submission .check input (CHECK_IDX_BASE + 8 * i + j)).toNat * 2 ^ (8 * j) =
      (input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i].1.val := by
    have hv_lt : ((input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i].1.val) < 2 ^ 64 :=
      lt_trans (input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i].1.isLt (by omega)
    have h1 : ∑ j ∈ Finset.range 8, (inputByte submission .check input (CHECK_IDX_BASE + 8 * i + j)).toNat * 2 ^ (8 * j) =
        ∑ j ∈ Finset.range 8, (((input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i].1.val) / 2 ^ (8 * j) % 256) * 2 ^ (8 * j) := by
      apply Finset.sum_congr rfl; intro j hj
      rw [hbytes j (Finset.mem_range.mp hj), BitVec.toNat_ofNat]
    rw [h1]
    have hbase : ∀ (v n : Nat), (∑ j ∈ Finset.range n, (v / 2 ^ (8 * j) % 256) * 2 ^ (8 * j)) = v % 2 ^ (8 * n) := by
      intro v n
      induction n with
      | zero => simp [Nat.mod_one]
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn, Nat.mul_succ, Nat.pow_add, Nat.mod_mul]
        have h258 : 2 ^ 8 = 256 := rfl
        rw [h258]; ring
    rw [hbase, Nat.mod_eq_of_lt hv_lt]
  rw [hsum_eq]

theorem ck_initial_value_word (input : CheckInput) (i : Nat)
    (hi : i < (input.positions.attach.sort (fun a b => a.1 ≤ b.1)).length)
    (w : Nat) (hw : w < 32) :
    (submission.initialState .check input).getMem (BitVec.ofNat 64 (CHECK_VAL_BASE + 256 * i + 8 * w)) =
      wordOfEntry (input.values ((input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i])) w := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hcard : input.positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ input.positions
  have hi_card : i < input.positions.card := by simpa using hi
  have hlen_i : (input.positions.sort (· ≤ ·)).length = input.positions.card := Finset.length_sort _
  have hlen_a : (input.positions.attach.sort (fun a b => a.1 ≤ b.1)).length = input.positions.card := by simp
  have hbytes : ∀ j < 8, (submission.initialState .check input).getByte (BitVec.ofNat 64 (CHECK_VAL_BASE + 256 * i + 8 * w + j)) =
      (input.values ((input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i])).extractLsb' (8 * (8 * w + j)) 8 := by
    intro j hj
    rw [initial_input_byte submission .check input _ (by unfold CHECK_VAL_BASE; omega)]
    unfold inputByte Submission.inputBuffers fixedBuffer positionsBuffer valuesBuffer
    have hcl : submission.layout.commitment = CHECK_ROOT_BASE := rfl
    have hil : submission.layout.indices = CHECK_IDX_BASE := rfl
    have hvl : submission.layout.values = CHECK_VAL_BASE := rfl
    have hdb : (DIGEST_BITS + 7) / 8 = 32 := rfl
    have hls : LEAF_SIZE / 8 = 256 := rfl
    have hnot_c : ¬ (CHECK_ROOT_BASE ≤ CHECK_VAL_BASE + 256 * i + 8 * w + j ∧ CHECK_VAL_BASE + 256 * i + 8 * w + j < CHECK_ROOT_BASE + 32) := by
      unfold CHECK_ROOT_BASE CHECK_VAL_BASE; omega
    have hnot_i : ¬ (CHECK_IDX_BASE ≤ CHECK_VAL_BASE + 256 * i + 8 * w + j ∧ CHECK_VAL_BASE + 256 * i + 8 * w + j < CHECK_IDX_BASE + 8 * (input.positions.sort (· ≤ ·)).length) := by
      unfold CHECK_IDX_BASE CHECK_VAL_BASE; omega
    have hin_v : CHECK_VAL_BASE ≤ CHECK_VAL_BASE + 256 * i + 8 * w + j ∧ CHECK_VAL_BASE + 256 * i + 8 * w + j < CHECK_VAL_BASE + 256 * (input.positions.attach.sort (fun a b => a.1 ≤ b.1)).length := by
      unfold CHECK_VAL_BASE; omega
    simp only [hcl, hil, hvl, hdb, hls, List.find?_cons, decide_eq_false hnot_c, decide_eq_false hnot_i, decide_eq_true hin_v,
      show CHECK_VAL_BASE + 256 * i + 8 * w + j - CHECK_VAL_BASE = 256 * i + (8 * w + j) by omega,
      show (256 * i + (8 * w + j)) / 256 = i by omega,
      show (256 * i + (8 * w + j)) % 256 = 8 * w + j by omega,
      List.getElem?_eq_getElem hi]
  have hrb := read_serialized_slice (submission.initialState .check input)
    (input.values ((input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i])) (CHECK_VAL_BASE + 256 * i + 8 * w) (8 * w) 8 hbytes
  have hword_rb : readBuffer (submission.initialState .check input) (CHECK_VAL_BASE + 256 * i + 8 * w) 8 =
      (submission.initialState .check input).getMem (BitVec.ofNat 64 (CHECK_VAL_BASE + 256 * i + 8 * w)) := by
    unfold readBuffer
    rw [initial_input_word submission .check input _ (by unfold CHECK_VAL_BASE; omega)]
    congr 1; apply Finset.sum_congr rfl; intro j hj
    rw [initial_input_byte submission .check input _ (by have := Finset.mem_range.mp hj; unfold CHECK_VAL_BASE; omega)]
  rw [← hword_rb, hrb]
  unfold wordOfEntry
  rw [show 8 * (8 * w) = 64 * w by omega]

theorem ck_initial_proof_byte (input : CheckInput) (hplen : input.proof.length ≤ submission.sizes.proof)
    (j : Nat) (hj : j < input.proof.length) :
    (submission.initialState .check input).getByte (BitVec.ofNat 64 (CHECK_PROOF_BASE + j)) = input.proof[j] := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hps : submission.sizes.proof = 48 * LENGTH := rfl
  have hcard : input.positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ input.positions
  have hlen_i : (input.positions.sort (· ≤ ·)).length = input.positions.card := Finset.length_sort _
  have hlen_a : (input.positions.attach.sort (fun a b => a.1 ≤ b.1)).length = input.positions.card := by simp
  rw [initial_input_byte submission .check input _ (by unfold CHECK_PROOF_BASE; omega)]
  unfold inputByte Submission.inputBuffers fixedBuffer positionsBuffer valuesBuffer
  have hcl : submission.layout.commitment = CHECK_ROOT_BASE := rfl
  have hil : submission.layout.indices = CHECK_IDX_BASE := rfl
  have hvl : submission.layout.values = CHECK_VAL_BASE := rfl
  have hpl : submission.layout.proof = CHECK_PROOF_BASE := rfl
  have hdb : (DIGEST_BITS + 7) / 8 = 32 := rfl
  have hls : LEAF_SIZE / 8 = 256 := rfl
  have hnot_c : ¬ (CHECK_ROOT_BASE ≤ CHECK_PROOF_BASE + j ∧ CHECK_PROOF_BASE + j < CHECK_ROOT_BASE + 32) := by
    unfold CHECK_ROOT_BASE CHECK_PROOF_BASE; omega
  have hnot_i : ¬ (CHECK_IDX_BASE ≤ CHECK_PROOF_BASE + j ∧ CHECK_PROOF_BASE + j < CHECK_IDX_BASE + 8 * (input.positions.sort (· ≤ ·)).length) := by
    unfold CHECK_IDX_BASE CHECK_PROOF_BASE; omega
  have hnot_v : ¬ (CHECK_VAL_BASE ≤ CHECK_PROOF_BASE + j ∧ CHECK_PROOF_BASE + j < CHECK_VAL_BASE + 256 * (input.positions.attach.sort (fun a b => a.1 ≤ b.1)).length) := by
    unfold CHECK_VAL_BASE CHECK_PROOF_BASE; omega
  have hin_p : CHECK_PROOF_BASE ≤ CHECK_PROOF_BASE + j ∧ CHECK_PROOF_BASE + j < CHECK_PROOF_BASE + input.proof.length := by
    unfold CHECK_PROOF_BASE; omega
  simp only [hcl, hil, hvl, hpl, hdb, hls, List.find?_cons, decide_eq_false hnot_c, decide_eq_false hnot_i, decide_eq_false hnot_v, decide_eq_true hin_p,
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, Option.getD_some]

set_option maxHeartbeats 600000 in
/-- Complete Phases 1–3 parser specification for `check` (`0..204`).
From `submission.initialState .check input` (assuming `input.proof.length ≤ submission.sizes.proof`):
- If `specDecodeProof k ml mh input.proof = none`, halts with `pure false` (`0` oracle calls).
- If `k = 0` and `input.proof = []`, halts with `pure true` (`0` oracle calls).
- If `k > 0` and `specDecodeProof k ml mh input.proof = some (salts, lowSibs, capSibs)`, reaches `pc = 202`
  with all live registers, all input buffers intact, and `SCRATCH_SIB_LOW` / `SCRATCH_SIB_CAP` populated
  with exact `lowSibs` / `capSibs` in `< 5_000_000_000` steps (`0` oracle calls). -/
theorem check_parse_spec {b c : Nat} (input : CheckInput)
    (hplen : input.proof.length ≤ submission.sizes.proof)
    {contComp : List Salt → List Digest → List Digest → OracleComp World Bool}
    (hcont : ∀ salts lowSibs capSibs,
      let sorted := input.positions.attach.sort (fun i j => i.1 ≤ j.1)
      let active0 := sorted.map fun i => i.1.val
      input.positions.card ≠ 0 →
      specDecodeProof input.positions.card (mLow active0) (mHigh active0) input.proof = some (salts, lowSibs, capSibs) →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 207) →
      s'.getReg .x18 = BitVec.ofNat 64 CHECK_VAL_BASE →
      s'.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX →
      s'.getReg .x24 = BitVec.ofNat 64 CHECK_IDX_BASE →
      s'.getReg .x25 = BitVec.ofNat 64 CHECK_PROOF_BASE →
      s'.getReg .x26 = BitVec.ofNat 64 CHECK_ROOT_BASE →
      s'.getReg .x27 = BitVec.ofNat 64 input.positions.card →
      s'.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW →
      s'.getReg .x29 = BitVec.ofNat 64 (mLow active0) →
      s'.getReg .x30 = BitVec.ofNat 64 SCRATCH_SIB_CAP →
      s'.getReg .x31 = BitVec.ofNat 64 (mHigh active0) →
      (readBuffer s' CHECK_ROOT_BASE 32 = input.commitment) →
      (∀ i (hi : i < sorted.length), s'.getMem (BitVec.ofNat 64 (CHECK_IDX_BASE + 8 * i)) = BitVec.ofNat 64 sorted[i].1.val) →
      (∀ i (hi : i < sorted.length), ∀ w < 32,
        s'.getMem (BitVec.ofNat 64 (CHECK_VAL_BASE + 256 * i + 8 * w)) = wordOfEntry (input.values sorted[i]) w) →
      (∀ j (hj : j < input.proof.length), s'.getByte (BitVec.ofNat 64 (CHECK_PROOF_BASE + j)) = input.proof[j]) →
      (∀ i (hi : i < salts.length), s'.getByte (BitVec.ofNat 64 (SCRATCH_5BIT + i)) = BitVec.ofNat 8 (salts[i].toNat / 2 ^ 112)) →
      (∀ s (hs : s < lowSibs.length), readBuffer s' (SCRATCH_SIB_LOW + 32 * s) 32 = lowSibs[s]) →
      (∀ s (hs : s < capSibs.length), readBuffer s' (SCRATCH_SIB_CAP + 32 * s) 32 = capSibs[s]) →
      ZeroIOHi s' →
      CheckReach b s' (contComp salts lowSibs capSibs) c) :
    let sorted := input.positions.attach.sort (fun i j => i.1 ≤ j.1)
    let active0 := sorted.map fun i => i.1.val
    CheckReach (5000000000 + b) (submission.initialState .check input)
      (if input.positions.card = 0 then pure input.proof.isEmpty
       else match specDecodeProof input.positions.card (mLow active0) (mHigh active0) input.proof with
            | none => pure false
            | some (salts, lowSibs, capSibs) => contComp salts lowSibs capSibs) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq; have hD := ck_depth_eq; have hC := ck_cap_eq
  have hps : submission.sizes.proof = 48 * LENGTH := rfl
  dsimp only
  let sorted := input.positions.attach.sort (fun i j => i.1 ≤ j.1)
  let active0 := sorted.map fun i => i.1.val
  let s0 := submission.initialState .check input
  have hsort : active0.Pairwise (· < ·) := ck_sorted_active_pairwise_lt input.positions
  have hact_lt : ∀ u ∈ active0, u < 2 ^ DEPTH := by
    intro u hu; simp only [active0, List.mem_map] at hu; obtain ⟨i, _, rfl⟩ := hu
    have hp : 2 ^ DEPTH = LENGTH := rfl; rw [hp]; exact i.1.isLt
  have hlen_s : sorted.length = input.positions.card := by simp [sorted]
  have hlen_a : active0.length = input.positions.card := by simp [active0, hlen_s]
  have hcard_le : input.positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ input.positions
  have hbounds := octopus_universal_bounds hsort hact_lt
  have hpc0 : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 0) := rfl
  have hinit_regs :
      s0.getReg .x11 = BitVec.ofNat 64 CHECK_ROOT_BASE ∧
      s0.getReg .x13 = BitVec.ofNat 64 CHECK_IDX_BASE ∧
      s0.getReg .x14 = BitVec.ofNat 64 CHECK_VAL_BASE ∧
      s0.getReg .x15 = BitVec.ofNat 64 CHECK_PROOF_BASE ∧
      s0.getReg .x16 = BitVec.ofNat 64 input.positions.card ∧
      s0.getReg .x17 = BitVec.ofNat 64 input.proof.length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [s0, Submission.initialState, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        inputCount, inputProofLength]
      try rfl
  let s6 := checkBlk_0_5.foldl execInstrBr s0
  have h6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 6) := by
    rw [pc_foldl_linear checkBlk_0_5 s0 (by decide), hpc0, ← BitVec.ofNat_add]; rfl
  have h6_mem : ∀ a, s6.getMem a = s0.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_0_5 s0 a (by decide) (by simp)
  have h6_regs :
      s6.getReg .x26 = BitVec.ofNat 64 CHECK_ROOT_BASE ∧
      s6.getReg .x24 = BitVec.ofNat 64 CHECK_IDX_BASE ∧
      s6.getReg .x18 = BitVec.ofNat 64 CHECK_VAL_BASE ∧
      s6.getReg .x25 = BitVec.ofNat 64 CHECK_PROOF_BASE ∧
      s6.getReg .x27 = BitVec.ofNat 64 input.positions.card ∧
      s6.getReg .x23 = BitVec.ofNat 64 input.proof.length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [s6, checkBlk_0_5, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hinit_regs, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
  let sBr6 := execInstrBr s6 (.BNE .x27 .x0 0x0014#13)
  have hBr6_reg : ∀ r, sBr6.getReg r = s6.getReg r := fun r => getReg_execInstrBr_of_ne s6 _ r (by simp [instrDestReg])
  have hBr6_mem : ∀ a, sBr6.getMem a = s0.getMem a := fun a => (getMem_execInstrBr_of_no_write s6 _ a rfl).trans (h6_mem a)
  by_cases hk0 : input.positions.card = 0
  · simp only [hk0, ↓reduceIte]
    have hBr6_pc : sBr6.pc = BitVec.ofNat 64 (0x1000 + 4 * 7) := by
      have h27 : s6.getReg .x27 = 0#64 := by rw [h6_regs.2.2.2.2.1, hk0]
      simp only [sBr6, execInstrBr, h27, getReg_x0, h6_pc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
    let sBr7 := execInstrBr sBr6 (.BNE .x23 .x0 0x05ac#13)
    refine checkReach_mono (b1 := checkBlk_0_5.length + (1 + (1 + 3))) ?_ (by change 6 + (1 + (1 + 3)) ≤ _; omega) (Nat.zero_le _)
    apply checkReach_linear checkBlk_0_5 cbm_0_5 (by decide) (by decide) s0 hpc0
      (fun i hi => by simp only [checkBlk_0_5, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply checkReach_single (.BNE .x27 .x0 0x0014#13) (by decide) cdm_6 (by simp) s6 h6_pc rfl
    apply checkReach_single (.BNE .x23 .x0 0x05ac#13) (by decide) cdm_7 (by simp) sBr6 hBr6_pc rfl
    cases hp : input.proof with
    | nil =>
      simp only [List.isEmpty_nil]
      have hBr7_pc : sBr7.pc = BitVec.ofNat 64 (0x1000 + 4 * 8) := by
        have h23 : sBr6.getReg .x23 = 0#64 := by rw [hBr6_reg, h6_regs.2.2.2.2.2, hp]; rfl
        simp only [sBr7, execInstrBr, h23, getReg_x0, hBr6_pc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      exact checkReach_accept_empty sBr7 hBr7_pc
    | cons b0 rest =>
      simp only [List.isEmpty_cons]
      have hBr7_pc : sBr7.pc = BitVec.ofNat 64 (0x1000 + 4 * 370) := by
        have h23 : sBr6.getReg .x23 = BitVec.ofNat 64 input.proof.length := (hBr6_reg .x23).trans h6_regs.2.2.2.2.2
        have hneq : (BitVec.ofNat 64 input.proof.length != 0#64) = true := by
          simp only [bne_iff_ne]; exact ck_bv64_ne (by omega) (by decide) (by rw [hp]; simp)
        simp only [sBr7, execInstrBr, h23, getReg_x0, hBr6_pc, hneq, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x05ac#13 = BitVec.ofNat 64 1452 by decide, ck_ofNat_add]
      exact checkReach_reject sBr7 hBr7_pc
  · simp only [hk0, ↓reduceIte]
    have hk_pos : 1 ≤ input.positions.card := by omega
    have hBr6_pc : sBr6.pc = BitVec.ofNat 64 (0x1000 + 4 * 11) := by
      have hneq : (BitVec.ofNat 64 input.positions.card != 0#64) = true := by
        simp only [bne_iff_ne]; exact ck_bv64_ne (by omega) (by decide) hk0
      simp only [sBr6, execInstrBr, h6_regs.2.2.2.2.1, getReg_x0, h6_pc, hneq, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0014#13 = BitVec.ofNat 64 20 by decide, ck_ofNat_add]
    let s17 := checkBlk_11_16.foldl execInstrBr sBr6
    have h17_pc : s17.pc = BitVec.ofNat 64 (0x1000 + 4 * 17) := by
      rw [pc_foldl_linear checkBlk_11_16 sBr6 (by decide), hBr6_pc, ← BitVec.ofNat_add]; rfl
    have h17_mem : ∀ a, s17.getMem a = s0.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_11_16 sBr6 a (by decide) (by simp)).trans (hBr6_mem a)
    have h17_reg : ∀ r, r ∉ [.x19, .x20] → s17.getReg r = s6.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved checkBlk_11_16 sBr6 r
        (reg_not_in_block checkBlk_11_16 [.x19, .x20] (by decide) r hr)).trans (hBr6_reg r)
    have h17_x19 : s17.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX := by
      simp only [s17, checkBlk_11_16, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have h17_x20 : s17.getReg .x20 = BitVec.ofNat 64 0 := by
      simp only [s17, checkBlk_11_16, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide]; rfl
    let ml := mLow active0
    let mh := mHigh active0
    let chCnt := (ml + 10) / 11
    have hml_lt : ml < LENGTH := hbounds.1
    have hmh_lt : mh < 128 := hbounds.2.1
    have hexp_le : expectedProofLen input.positions.card ml mh ≤ 48 * LENGTH := by
      simpa [ml, mh, hlen_a] using hbounds.2.2
    have hsum_pow : ∑ d ∈ Finset.range DEPTH, 2 ^ (DEPTH - (0 + d)) ≤ 2 * LENGTH := by
      have h24 : ∑ d ∈ Finset.range 24, 2 ^ (24 - (0 + d)) ≤ 2 * 16777216 := by decide
      simpa only [hD, hL] using h24
    have hstep_bd : checkBlk_0_5.length + (1 + (checkBlk_11_16.length + (7 * active0.length +
        (checkBlk_24_27.length + (23 * (∑ d ∈ Finset.range DEPTH, 2 ^ (DEPTH - (0 + d))) + 8 * DEPTH + 2 +
          (27 + (checkBlk_84_100.length + (14 * (input.positions.card + ml + chCnt) + 5 + (checkBlk_116_121.length +
            (181 * ml + 1 + (checkBlk_141_142.length + (175 * chCnt + 1 + (checkBlk_184_189.length +
              (194 * mh + 1 + b)))))))))))))) ≤ 5000000000 + b := by
      have hl1 : checkBlk_0_5.length = 6 := rfl
      have hl2 : checkBlk_11_16.length = 6 := rfl
      have hl3 : checkBlk_24_27.length = 4 := rfl
      have hl4 : checkBlk_84_100.length = 18 := rfl
      have hl5 : checkBlk_116_121.length = 7 := rfl
      have hl6 : checkBlk_141_142.length = 2 := rfl
      have hl7 : checkBlk_184_189.length = 6 := rfl
      rw [hl1, hl2, hl3, hl4, hl5, hl6, hl7]
      omega
    refine checkReach_mono ?_ hstep_bd le_rfl
    apply checkReach_linear checkBlk_0_5 cbm_0_5 (by decide) (by decide) s0 hpc0
      (fun i hi => by simp only [checkBlk_0_5, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply checkReach_single (.BNE .x27 .x0 0x0014#13) (by decide) cdm_6 (by simp) s6 h6_pc rfl
    apply checkReach_linear checkBlk_11_16 cbm_11_16 (by decide) (by decide) sBr6 hBr6_pc
      (fun i hi => by simp only [checkBlk_11_16, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_phase1_copy_loop active0 (by omega) 0 active0.length (by omega) (Nat.zero_add _)
      s17 h17_pc h17_x19 h17_x20 ((h17_reg .x24 (by decide)).trans h6_regs.2.1)
      (by rw [h17_reg .x27 (by decide), h6_regs.2.2.2.2.1, hlen_a])
      (fun i hi => by
        rw [h17_mem]
        simp only [active0, List.getElem_map]
        exact ck_initial_index input i (by simpa only [active0, List.length_map] using hi))
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
    intro s24 h24_pc h24_reg h24_idx h24_mem
    let s28 := checkBlk_24_27.foldl execInstrBr s24
    have h28_pc : s28.pc = BitVec.ofNat 64 (0x1000 + 4 * 28) := by
      rw [pc_foldl_linear checkBlk_24_27 s24 (by decide), h24_pc, ← BitVec.ofNat_add]; rfl
    have h28_mem : ∀ a, s28.getMem a = s24.getMem a := fun a =>
      foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_24_27 s24 a (by decide) (by simp)
    have h28_reg : ∀ r, r ∉ [.x20, .x22, .x29, .x31] → s28.getReg r = s24.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved checkBlk_24_27 s24 r
        (reg_not_in_block checkBlk_24_27 [.x20, .x22, .x29, .x31] (by decide) r hr)
    have h28_init : s28.getReg .x20 = BitVec.ofNat 64 0 ∧ s28.getReg .x22 = BitVec.ofNat 64 (activeAt active0 0).length ∧
        s28.getReg .x29 = BitVec.ofNat 64 0 ∧ s28.getReg .x31 = BitVec.ofNat 64 0 := by
      have hx27 : s24.getReg .x27 = BitVec.ofNat 64 input.positions.card :=
        (h24_reg .x27 (by decide)).trans ((h17_reg .x27 (by decide)).trans h6_regs.2.2.2.2.1)
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals
        simp only [s28, checkBlk_24_27, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
          hx27, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
      simp [activeAt, hlen_a]
    apply checkReach_linear checkBlk_24_27 cbm_24_27 (by decide) (by decide) s24 h24_pc
      (fun i hi => by simp only [checkBlk_24_27, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_phase2_outer_count active0 hsort hact_lt DEPTH 0 (Nat.zero_add _) s28 h28_pc
      ((h28_reg .x19 (by decide)).trans ((h24_reg .x19 (by decide)).trans h17_x19))
      h28_init.1 h28_init.2.1 (by simpa using h28_init.2.2.1) (by simpa using h28_init.2.2.2)
      (fun i hi => (h28_mem _).trans (h24_idx i hi))
    intro s61 h61_pc h61_x19 h61_x29 h61_x31 h61_reg h61_mem
    have h61_in_mem : ∀ a, a < 2 ^ 64 → a < SCRATCH_IDX → s61.getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a) :=
      fun a ha hlt => (h61_mem a ha hlt).trans ((h28_mem _).trans ((h24_mem a ha (Or.inl hlt)).trans (h17_mem _)))
    have h61_live :
        s61.getReg .x18 = BitVec.ofNat 64 CHECK_VAL_BASE ∧
        s61.getReg .x23 = BitVec.ofNat 64 input.proof.length ∧
        s61.getReg .x24 = BitVec.ofNat 64 CHECK_IDX_BASE ∧
        s61.getReg .x25 = BitVec.ofNat 64 CHECK_PROOF_BASE ∧
        s61.getReg .x26 = BitVec.ofNat 64 CHECK_ROOT_BASE ∧
        s61.getReg .x27 = BitVec.ofNat 64 input.positions.card :=
      ⟨(h61_reg .x18 (by decide)).trans ((h28_reg .x18 (by decide)).trans ((h24_reg .x18 (by decide)).trans ((h17_reg .x18 (by decide)).trans h6_regs.2.2.1))),
       (h61_reg .x23 (by decide)).trans ((h28_reg .x23 (by decide)).trans ((h24_reg .x23 (by decide)).trans ((h17_reg .x23 (by decide)).trans h6_regs.2.2.2.2.2))),
       (h61_reg .x24 (by decide)).trans ((h28_reg .x24 (by decide)).trans ((h24_reg .x24 (by decide)).trans ((h17_reg .x24 (by decide)).trans h6_regs.2.1))),
       (h61_reg .x25 (by decide)).trans ((h28_reg .x25 (by decide)).trans ((h24_reg .x25 (by decide)).trans ((h17_reg .x25 (by decide)).trans h6_regs.2.2.2.1))),
       (h61_reg .x26 (by decide)).trans ((h28_reg .x26 (by decide)).trans ((h24_reg .x26 (by decide)).trans ((h17_reg .x26 (by decide)).trans h6_regs.1))),
       (h61_reg .x27 (by decide)).trans ((h28_reg .x27 (by decide)).trans ((h24_reg .x27 (by decide)).trans ((h17_reg .x27 (by decide)).trans h6_regs.2.2.2.2.1)))⟩
    -- Unfold `specDecodeProof` on `k ≠ 0`
    have hdec_unfold : (match specDecodeProof input.positions.card ml mh input.proof with
          | none => pure false | some (salts, lowSibs, capSibs) => contComp salts lowSibs capSibs) =
        if input.proof.length ≠ expectedProofLen input.positions.card ml mh then pure false
        else
          let saltRaw := input.proof.take (14 * input.positions.card)
          let rest1 := input.proof.drop (14 * input.positions.card)
          let low28Raw := rest1.take (28 * ml)
          let rest2 := rest1.drop (28 * ml)
          let top5bRaw := rest2.take (chunkByteCount ml)
          let rest3 := rest2.drop (chunkByteCount ml)
          let bits5Len := (5 * (input.positions.card + ml + chCnt) + 7) / 8
          let bits5Raw := rest3.take bits5Len
          let cap31Raw := rest3.drop bits5Len
          match unpack5 bits5Raw (input.positions.card + ml + chCnt) with
          | none => pure false
          | some bits5 =>
              let salt5 := bits5.take input.positions.card
              let rest5 := bits5.drop input.positions.card
              let low5 := rest5.take ml
              let top5 := rest5.drop ml
              let salts : List Salt := (List.range input.positions.card).map fun j =>
                BitVec.ofNat 117 (bytesToNatLE ((saltRaw.drop (14 * j)).take 14) + salt5.getD j 0 * 2 ^ 112)
              let decChunks : Option (List (List Nat)) :=
                (List.range chCnt).mapM fun ch =>
                  decodeBase17 (min 11 (ml - 11 * ch))
                    (bytesToNatLE ((top5bRaw.drop (5 * ch)).take (chunkWidth (min 11 (ml - 11 * ch)))) + top5.getD ch 0 * 2 ^ (8 * chunkWidth (min 11 (ml - 11 * ch))))
              match decChunks with
              | none => pure false
              | some dss =>
                  let tops := dss.flatten
                  let lowSibs : List Digest := (List.range ml).map fun t =>
                    BitVec.ofNat 256 (bytesToNatLE ((low28Raw.drop (28 * t)).take 28) +
                      low5.getD t 0 * 2 ^ 224 + tops.getD t 0 * 2 ^ 229)
                  let capSibs : List Digest := (List.range mh).map fun t =>
                    BitVec.ofNat 256 (bytesToNatLE ((cap31Raw.drop (31 * t)).take 31))
                  contComp salts lowSibs capSibs := by
      unfold specDecodeProof
      simp only [hk0, ↓reduceIte]
      split_ifs with hne
      · rfl
      · dsimp only [chCnt]
        cases unpack5 _ _ with
        | none => rfl
        | some bits5 =>
          dsimp only
          cases (List.range ((ml + 10) / 11)).mapM (m := Option) _ with
          | none => rfl
          | some dss => rfl
    change CheckReach _ s61 (match specDecodeProof input.positions.card ml mh input.proof with
      | none => pure false | some (salts, lowSibs, capSibs) => contComp salts lowSibs capSibs) c
    rw [hdec_unfold]
    apply ck_phase3_len_check input.positions.card ml mh input.proof.length hk_pos hcard_le hml_lt hmh_lt (by omega) hexp_le
      s61 h61_pc h61_live.2.1 h61_live.2.2.2.2.2 h61_x29 h61_x31
    intro hlen_eq s84 h84_pc h84_x30 h84_x7 h84_reg h84_mem
    have hlen_exact : input.proof.length = 14 * input.positions.card + 28 * ml + chunkByteCount ml + (5 * (input.positions.card + ml + chCnt) + 7) / 8 + 31 * mh := by
      rw [hlen_eq]; unfold expectedProofLen; simp [hk0, chCnt]
    let saltRaw := input.proof.take (14 * input.positions.card)
    let rest1 := input.proof.drop (14 * input.positions.card)
    let low28Raw := rest1.take (28 * ml)
    let rest2 := rest1.drop (28 * ml)
    let top5bRaw := rest2.take (chunkByteCount ml)
    let rest3 := rest2.drop (chunkByteCount ml)
    let bits5Len := (5 * (input.positions.card + ml + chCnt) + 7) / 8
    let bits5Raw := rest3.take bits5Len
    let cap31Raw := rest3.drop bits5Len
    have hl28_len : low28Raw.length = 28 * ml := by simp [low28Raw, rest1, hlen_exact]; omega
    have ht5b_len : top5bRaw.length = chunkByteCount ml := by simp [top5bRaw, rest2, rest1, hlen_exact]; omega
    have hb5_len : bits5Raw.length = bits5Len := by simp [bits5Raw, rest3, rest2, rest1, hlen_exact]; omega
    have hc31_len : cap31Raw.length = 31 * mh := by simp [cap31Raw, rest3, rest2, rest1, hlen_exact]; omega
    let low28Base := CHECK_PROOF_BASE + 14 * input.positions.card
    let top5bBase := low28Base + 28 * ml
    let bits5Base := top5bBase + chunkByteCount ml
    let cap31Base := bits5Base + bits5Len
    let s101 := checkBlk_84_100.foldl execInstrBr s84
    have h101_pc : s101.pc = BitVec.ofNat 64 (0x1000 + 4 * 103) := by
      rw [pc_foldl_linear checkBlk_84_100 s84 (by decide), h84_pc, ← BitVec.ofNat_add]; rfl
    have h101_mem : ∀ a, s101.getMem a = s61.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_84_100 s84 a (by decide) (by simp)).trans (h84_mem a)
    have h101_reg : ∀ r, r ∉ [.x6, .x9, .x10, .x11, .x12, .x13, .x20, .x21, .x22, .x23] → s101.getReg r = s84.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved checkBlk_84_100 s84 r
        (reg_not_in_block checkBlk_84_100 [.x6, .x9, .x10, .x11, .x12, .x13, .x20, .x21, .x22, .x23] (by decide) r hr)
    have h84_x25 : s84.getReg .x25 = BitVec.ofNat 64 CHECK_PROOF_BASE := (h84_reg .x25 (by decide)).trans h61_live.2.2.2.1
    have h84_x27 : s84.getReg .x27 = BitVec.ofNat 64 input.positions.card := (h84_reg .x27 (by decide)).trans h61_live.2.2.2.2.2
    have h84_x29 : s84.getReg .x29 = BitVec.ofNat 64 ml := (h84_reg .x29 (by decide)).trans h61_x29
    have h101_init :
        s101.getReg .x9 = BitVec.ofNat 64 low28Base ∧
        s101.getReg .x21 = BitVec.ofNat 64 top5bBase ∧
        s101.getReg .x22 = BitVec.ofNat 64 bits5Base ∧
        s101.getReg .x23 = BitVec.ofNat 64 SCRATCH_5BIT ∧
        s101.getReg .x12 = BitVec.ofNat 64 (input.positions.card + ml + chCnt) ∧
        s101.getReg .x10 = BitVec.ofNat 64 0 ∧
        s101.getReg .x11 = BitVec.ofNat 64 0 ∧
        s101.getReg .x20 = BitVec.ofNat 64 0 ∧
        s101.getReg .x13 = 5#64 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        simp only [s101, checkBlk_84_100, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
          h84_x25, h84_x27, h84_x29, h84_x30, h84_x7,
          show signExtend12 0x000#12 = 0 by decide,
          show signExtend12 0x005#12 = BitVec.ofNat 64 5 by decide,
          show signExtend12 0x00e#12 = BitVec.ofNat 64 14 by decide,
          show signExtend12 0x01c#12 = BitVec.ofNat 64 28 by decide,
          ck_ofNat_mul, ck_ofNat_add]
      · exact congrArg (BitVec.ofNat 64) (by dsimp only [low28Base]; omega)
      · exact congrArg (BitVec.ofNat 64) (by dsimp only [top5bBase, low28Base]; omega)
      · exact congrArg (BitVec.ofNat 64) (by dsimp only [bits5Base, top5bBase, low28Base]; omega)
      · decide
      · exact congrArg (BitVec.ofNat 64) (by dsimp only [chCnt]; omega)
      · rfl
      · rfl
      · rfl
    apply checkReach_linear checkBlk_84_100 cbm_84_100 (by decide) (by decide) s84 h84_pc
      (fun i hi => by simp only [checkBlk_84_100, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    -- Step 3b: `unpack5`
    refine checkReach_mono (b1 := 14 * (input.positions.card + ml + chCnt) + 5 + (checkBlk_116_121.length +
      (181 * ml + 1 + (checkBlk_141_142.length + (175 * chCnt + 1 + (checkBlk_184_189.length + (194 * mh + 1 + b))))))) ?_ le_rfl le_rfl
    have h5b_bytes : ∀ j (hj : j < bits5Raw.length), s101.getByte (BitVec.ofNat 64 (bits5Base + j)) = bits5Raw[j] := by
      intro j hj
      have haddr_lt : 8 * ((bits5Base + j) / 8) < SCRATCH_IDX := by
        dsimp only [bits5Base, top5bBase, low28Base] at *; unfold CHECK_PROOF_BASE SCRATCH_IDX; omega
      rw [ck_getByte_of_getMem_eq s101 s0 _ ((h101_mem _).trans (h61_in_mem _ (by unfold SCRATCH_IDX at *; omega) haddr_lt)),
          show bits5Base + j = CHECK_PROOF_BASE + (14 * input.positions.card + 28 * ml + chunkByteCount ml + j) by
            dsimp only [bits5Base, top5bBase, low28Base]; omega,
          ck_initial_proof_byte input hplen _ (by omega)]
      simp only [bits5Raw, rest3, rest2, rest1, List.getElem_take, List.getElem_drop]
      have hidx : 14 * input.positions.card + 28 * ml + chunkByteCount ml + j = 14 * input.positions.card + (28 * ml + (chunkByteCount ml + j)) := by omega
      simp only [hidx]
    dsimp only
    let fUnp : List Nat → OracleComp World Bool := fun bits5 =>
      let salt5 := bits5.take input.positions.card
      let rest5 := bits5.drop input.positions.card
      let low5 := rest5.take ml
      let top5 := rest5.drop ml
      match (List.range chCnt).mapM (m := Option) (fun ch =>
          decodeBase17 (min 11 (ml - 11 * ch))
            (bytesToNatLE ((top5bRaw.drop (5 * ch)).take (chunkWidth (min 11 (ml - 11 * ch)))) + top5.getD ch 0 * 2 ^ (8 * chunkWidth (min 11 (ml - 11 * ch))))) with
      | none => pure false
      | some dss =>
        contComp
          ((List.range input.positions.card).map fun j => BitVec.ofNat 117 (bytesToNatLE ((saltRaw.drop (14 * j)).take 14) + salt5.getD j 0 * 2 ^ 112))
          ((List.range ml).map fun t => BitVec.ofNat 256 (bytesToNatLE ((low28Raw.drop (28 * t)).take 28) +
            low5.getD t 0 * 2 ^ 224 + dss.flatten.getD t 0 * 2 ^ 229))
          ((List.range mh).map fun t => BitVec.ofNat 256 (bytesToNatLE ((cap31Raw.drop (31 * t)).take 31)))
    change CheckReach _ s101 (match unpack5Loop (input.positions.card + ml + chCnt) (bits5Raw.drop 0) 0 0 with
      | none => pure false | some ys => fUnp ([] ++ ys)) c
    apply ck_unpack5_loop (f := fUnp) bits5Base bits5Raw (input.positions.card + ml + chCnt) (by omega)
      (by dsimp only [bits5Base, top5bBase, low28Base]; unfold CHECK_PROOF_BASE; omega)
      (by dsimp only [bits5Base, top5bBase, low28Base]; unfold CHECK_PROOF_BASE SCRATCH_5BIT; omega)
      0 (input.positions.card + ml + chCnt) (Nat.zero_add _) [] rfl (fun _ h => by simp at h) 0 0 0 (by decide) (by decide) (Nat.zero_le _)
      (by simp [hb5_len, bits5Len]) s101 h101_pc h101_init.2.2.2.2.2.1 h101_init.2.2.2.2.2.2.1 h101_init.2.2.2.2.1
      h101_init.2.2.2.2.2.2.2.2 h101_init.2.2.2.2.2.2.2.1 (by simpa using h101_init.2.2.1) h101_init.2.2.2.1
      h5b_bytes (fun _ hj => absurd hj (Nat.not_lt_zero _))
    intro bits5 hunp_some hbits5_lt hbits5_len s116 h116_pc h116_x22 h116_x23 h116_reg h116_5b h116_mem
    simp only [List.nil_append] at hbits5_lt hbits5_len h116_5b ⊢
    dsimp only [fUnp]
    let salt5 := bits5.take input.positions.card
    let rest5 := bits5.drop input.positions.card
    let low5 := rest5.take ml
    let top5 := rest5.drop ml
    have hsalt5_len : salt5.length = input.positions.card := by simp [salt5, hbits5_len]; omega
    have hlow5_len : low5.length = ml := by simp [low5, rest5, hbits5_len]; omega
    have htop5_len : top5.length = chCnt := by simp [top5, rest5, hbits5_len]
    have hsalt5_lt : ∀ v ∈ salt5, v < 32 := fun v hv => hbits5_lt v (List.mem_of_mem_take hv)
    have hlow5_lt : ∀ v ∈ low5, v < 32 := fun v hv => hbits5_lt v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
    have htop5_lt : ∀ v ∈ top5, v < 32 := fun v hv => hbits5_lt v (List.mem_of_mem_drop (List.mem_of_mem_drop hv))
    -- Step 3c: `low28`
    let base5 := SCRATCH_5BIT + input.positions.card
    let s122 := checkBlk_116_121.foldl execInstrBr s116
    have h122_pc : s122.pc = BitVec.ofNat 64 (0x1000 + 4 * 125) := by
      rw [pc_foldl_linear checkBlk_116_121 s116 (by decide), h116_pc, ← BitVec.ofNat_add]; rfl
    have h122_mem : ∀ a, s122.getMem a = s116.getMem a := fun a =>
      foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_116_121 s116 a (by decide) (by simp)
    have h122_reg : ∀ r, r ∉ [.x20, .x23, .x28] → s122.getReg r = s116.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved checkBlk_116_121 s116 r
        (reg_not_in_block checkBlk_116_121 [.x20, .x23, .x28] (by decide) r hr)
    have h122_x23 : s122.getReg .x23 = BitVec.ofNat 64 base5 := by
      have h116_x27 : s116.getReg .x27 = BitVec.ofNat 64 input.positions.card :=
        (h116_reg .x27 (by decide)).trans ((h101_reg .x27 (by decide)).trans h84_x27)
      simp only [s122, checkBlk_116_121, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        h116_x23, h116_x27, ck_ofNat_add]; rfl
    have h122_x28 : s122.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW := by
      simp only [s122, checkBlk_116_121, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have h122_x20 : s122.getReg .x20 = BitVec.ofNat 64 0 := by
      simp only [s122, checkBlk_116_121, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide]; rfl
    apply checkReach_linear checkBlk_116_121 cbm_116_121 (by decide) (by decide) s116 h116_pc
      (fun i hi => by simp only [checkBlk_116_121, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_low28_loop low28Base low28Raw low5 ml base5 hml_lt (by dsimp only [base5]; omega) (by dsimp only [base5]; omega)
      hl28_len hlow5_len hlow5_lt
      (by dsimp only [low28Base]; unfold CHECK_PROOF_BASE SCRATCH_SIB_LOW; omega)
      0 ml (Nat.zero_add _) s122 h122_pc
      (by simpa using (h122_reg .x9 (by decide)).trans ((h116_reg .x9 (by decide)).trans h101_init.1))
      h122_x20 h122_x23 h122_x28
      ((h122_reg .x29 (by decide)).trans ((h116_reg .x29 (by decide)).trans ((h101_reg .x29 (by decide)).trans h84_x29)))
      (fun j hj => by
        have haddr_lt : 8 * ((low28Base + j) / 8) < SCRATCH_IDX := by
          dsimp only [low28Base]; unfold CHECK_PROOF_BASE SCRATCH_IDX; omega
        rw [ck_getByte_of_getMem_eq s122 s0 _ ((h122_mem _).trans ((h116_mem _ (by unfold SCRATCH_IDX at *; omega)
          (Or.inl (by unfold SCRATCH_IDX SCRATCH_5BIT at *; omega))).trans ((h101_mem _).trans (h61_in_mem _ (by unfold SCRATCH_IDX at *; omega) haddr_lt)))),
          show low28Base + j = CHECK_PROOF_BASE + (14 * input.positions.card + j) by dsimp only [low28Base]; omega,
          ck_initial_proof_byte input hplen _ (by omega)]
        simp only [low28Raw, rest1, List.getElem_take, List.getElem_drop])
      (fun s hs => by
        rw [ck_getByte_of_getMem_eq s122 s116 _ (h122_mem _)]
        have h1 := h116_5b (input.positions.card + s) (by omega)
        rw [show base5 + s = SCRATCH_5BIT + (input.positions.card + s) by dsimp only [base5]; omega, h1]
        simp only [low5, rest5, List.getElem_take, List.getElem_drop])
      (fun _ hs => absurd hs (Nat.not_lt_zero _))
    intro s141 h141_pc h141_reg h141_low h141_mem
    -- Step 3d: `base17`
    let s143 := checkBlk_141_142.foldl execInstrBr s141
    have h143_pc : s143.pc = BitVec.ofNat 64 (0x1000 + 4 * 146) := by
      rw [pc_foldl_linear checkBlk_141_142 s141 (by decide), h141_pc, ← BitVec.ofNat_add]; rfl
    have h143_mem : ∀ a, s143.getMem a = s141.getMem a := fun a =>
      foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_141_142 s141 a (by decide) (by simp)
    have h143_reg : ∀ r, r ∉ [.x9, .x20] → s143.getReg r = s141.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved checkBlk_141_142 s141 r
        (reg_not_in_block checkBlk_141_142 [.x9, .x20] (by decide) r hr)
    have h143_x9 : s143.getReg .x9 = 17#64 := by
      simp only [s143, checkBlk_141_142, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x011#12 = 17#64 by decide, ck_bv64_zero64_add]
    have h143_x20 : s143.getReg .x20 = BitVec.ofNat 64 0 := by
      simp only [s143, checkBlk_141_142, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide]; rfl
    apply checkReach_linear checkBlk_141_142 cbm_141_142 (by decide) (by decide) s141 h141_pc
      (fun i hi => by simp only [checkBlk_141_142, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    have h143_x21 : s143.getReg .x21 = BitVec.ofNat 64 (top5bBase + 5 * 0) := by
      simpa using (h143_reg .x21 (by decide)).trans ((h141_reg .x21 (by decide)).trans ((h122_reg .x21 (by decide)).trans
        ((h116_reg .x21 (by decide)).trans h101_init.2.1)))
    have h143_x23 : s143.getReg .x23 = BitVec.ofNat 64 base5 :=
      (h143_reg .x23 (by decide)).trans ((h141_reg .x23 (by decide)).trans h122_x23)
    have h143_x28 : s143.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW :=
      (h143_reg .x28 (by decide)).trans ((h141_reg .x28 (by decide)).trans h122_x28)
    have h143_x29 : s143.getReg .x29 = BitVec.ofNat 64 ml :=
      (h143_reg .x29 (by decide)).trans ((h141_reg .x29 (by decide)).trans ((h122_reg .x29 (by decide)).trans
        ((h116_reg .x29 (by decide)).trans ((h101_reg .x29 (by decide)).trans h84_x29))))
    have h143_x30 : s143.getReg .x30 = BitVec.ofNat 64 ((ml + 10) / 11) :=
      (h143_reg .x30 (by decide)).trans ((h141_reg .x30 (by decide)).trans ((h122_reg .x30 (by decide)).trans
        ((h116_reg .x30 (by decide)).trans ((h101_reg .x30 (by decide)).trans h84_x30))))
    let fB17 : List Nat → OracleComp World Bool := fun tops =>
      contComp
        ((List.range input.positions.card).map fun j => BitVec.ofNat 117 (bytesToNatLE ((saltRaw.drop (14 * j)).take 14) + salt5.getD j 0 * 2 ^ 112))
        ((List.range ml).map fun t => BitVec.ofNat 256 (bytesToNatLE ((low28Raw.drop (28 * t)).take 28) +
          low5.getD t 0 * 2 ^ 224 + tops.getD t 0 * 2 ^ 229))
        ((List.range mh).map fun t => BitVec.ofNat 256 (bytesToNatLE ((cap31Raw.drop (31 * t)).take 31)))
    change CheckReach _ s143 (match ((List.range ((ml + 10) / 11)).drop 0).mapM (m := Option) (fun ch' =>
        decodeBase17 (min 11 (ml - 11 * ch'))
          (bytesToNatLE ((top5bRaw.drop (5 * ch')).take (chunkWidth (min 11 (ml - 11 * ch')))) + top5.getD ch' 0 * 2 ^ (8 * chunkWidth (min 11 (ml - 11 * ch'))))) with
      | none => pure false | some dss => fB17 ([] ++ dss.flatten)) c
    apply ck_base17_outer_loop (f := fB17) top5bBase top5bRaw low28Raw low5 top5 ml base5 hml_lt
      (by dsimp only [base5]; omega) (by dsimp only [base5]; omega) ht5b_len hl28_len hlow5_len hlow5_lt htop5_len htop5_lt
      (by dsimp only [top5bBase, low28Base]; unfold CHECK_PROOF_BASE SCRATCH_SIB_LOW; omega)
      0 chCnt (Nat.zero_add _) [] (by simp) s143 h143_pc h143_x9 h143_x20 h143_x21 h143_x23 h143_x28 h143_x29 h143_x30
      (fun j hj => by
        have haddr_lt : 8 * ((top5bBase + j) / 8) < SCRATCH_IDX := by
          dsimp only [top5bBase, low28Base]; unfold CHECK_PROOF_BASE SCRATCH_IDX; omega
        rw [ck_getByte_of_getMem_eq s143 s0 _ ((h143_mem _).trans ((h141_mem _ (by unfold SCRATCH_IDX at *; omega)
          (Or.inl (by unfold SCRATCH_IDX SCRATCH_SIB_LOW at *; omega))).trans ((h122_mem _).trans ((h116_mem _ (by unfold SCRATCH_IDX at *; omega)
            (Or.inl (by unfold SCRATCH_IDX SCRATCH_5BIT at *; omega))).trans ((h101_mem _).trans (h61_in_mem _ (by unfold SCRATCH_IDX at *; omega) haddr_lt)))))),
          show top5bBase + j = CHECK_PROOF_BASE + (14 * input.positions.card + 28 * ml + j) by dsimp only [top5bBase, low28Base]; omega,
          ck_initial_proof_byte input hplen _ (by omega)]
        simp only [top5bRaw, rest2, rest1, List.getElem_take, List.getElem_drop]
        have hidx : 14 * input.positions.card + 28 * ml + j = 14 * input.positions.card + (28 * ml + j) := by omega
        simp only [hidx])
      (fun c' hc' => by
        rw [ck_getByte_of_getMem_eq s143 s116 _ ((h143_mem _).trans ((h141_mem _ (by dsimp only [base5]; unfold SCRATCH_5BIT; omega)
          (Or.inr (by dsimp only [base5]; unfold SCRATCH_SIB_LOW SCRATCH_5BIT; omega))).trans (h122_mem _)))]
        have h1 := h116_5b (input.positions.card + (ml + c')) (by omega)
        rw [show base5 + ml + c' = SCRATCH_5BIT + (input.positions.card + (ml + c')) by dsimp only [base5]; omega, h1]
        simp only [top5, rest5, List.getElem_drop])
      (fun _ hs => by simp at hs)
      (fun s hs _ => (read_digest_congr s143 s141 _ (by unfold SCRATCH_SIB_LOW; omega) (fun _ _ => h143_mem _)).trans (h141_low s hs))
    intro dss hdss_some htops_len s184 h184_pc h184_reg h184_low h184_mem
    simp only [List.nil_append] at htops_len h184_low ⊢
    dsimp only [fB17]
    -- Step 3e: `cap31`
    let s190 := checkBlk_184_189.foldl execInstrBr s184
    have h190_pc : s190.pc = BitVec.ofNat 64 (0x1000 + 4 * 193) := by
      rw [pc_foldl_linear checkBlk_184_189 s184 (by decide), h184_pc, ← BitVec.ofNat_add]; rfl
    have h190_mem : ∀ a, s190.getMem a = s184.getMem a := fun a =>
      foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_184_189 s184 a (by decide) (by simp)
    have h190_reg : ∀ r, r ∉ [.x20, .x30] → s190.getReg r = s184.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved checkBlk_184_189 s184 r
        (reg_not_in_block checkBlk_184_189 [.x20, .x30] (by decide) r hr)
    have h190_x30 : s190.getReg .x30 = BitVec.ofNat 64 SCRATCH_SIB_CAP := by
      simp only [s190, checkBlk_184_189, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have h190_x20 : s190.getReg .x20 = BitVec.ofNat 64 0 := by
      simp only [s190, checkBlk_184_189, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide]; rfl
    have h190_x22 : s190.getReg .x22 = BitVec.ofNat 64 (cap31Base + 31 * 0) := by
      have h1 := (h190_reg .x22 (by decide)).trans ((h184_reg .x22 (by decide)).trans ((h143_reg .x22 (by decide)).trans
        ((h141_reg .x22 (by decide)).trans ((h122_reg .x22 (by decide)).trans h116_x22))))
      rw [h1, hb5_len]; exact congrArg (BitVec.ofNat 64) (by dsimp only [cap31Base]; omega)
    have h190_x31 : s190.getReg .x31 = BitVec.ofNat 64 mh :=
      (h190_reg .x31 (by decide)).trans ((h184_reg .x31 (by decide)).trans ((h143_reg .x31 (by decide)).trans
        ((h141_reg .x31 (by decide)).trans ((h122_reg .x31 (by decide)).trans ((h116_reg .x31 (by decide)).trans
          ((h101_reg .x31 (by decide)).trans ((h84_reg .x31 (by decide)).trans h61_x31)))))))
    apply checkReach_linear checkBlk_184_189 cbm_184_189 (by decide) (by decide) s184 h184_pc
      (fun i hi => by simp only [checkBlk_184_189, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_cap31_loop cap31Base cap31Raw mh hmh_lt hc31_len
      (by dsimp only [cap31Base, bits5Base, top5bBase, low28Base]; unfold CHECK_PROOF_BASE SCRATCH_SIB_CAP; omega)
      0 mh (Nat.zero_add _) s190 h190_pc h190_x20 h190_x22 h190_x30 h190_x31
      (fun j hj => by
        have haddr_lt : 8 * ((cap31Base + j) / 8) < SCRATCH_IDX := by
          dsimp only [cap31Base, bits5Base, top5bBase, low28Base]; unfold CHECK_PROOF_BASE SCRATCH_IDX; omega
        rw [ck_getByte_of_getMem_eq s190 s0 _ ((h190_mem _).trans ((h184_mem _ (by unfold SCRATCH_IDX at *; omega)
          (Or.inl (by unfold SCRATCH_IDX SCRATCH_SIB_LOW at *; omega))).trans ((h143_mem _).trans ((h141_mem _ (by unfold SCRATCH_IDX at *; omega)
            (Or.inl (by unfold SCRATCH_IDX SCRATCH_SIB_LOW at *; omega))).trans ((h122_mem _).trans ((h116_mem _ (by unfold SCRATCH_IDX at *; omega)
              (Or.inl (by unfold SCRATCH_IDX SCRATCH_5BIT at *; omega))).trans ((h101_mem _).trans (h61_in_mem _ (by unfold SCRATCH_IDX at *; omega) haddr_lt)))))))),
          show cap31Base + j = CHECK_PROOF_BASE + (14 * input.positions.card + 28 * ml + chunkByteCount ml + bits5Len + j) by
            dsimp only [cap31Base, bits5Base, top5bBase, low28Base]; omega,
          ck_initial_proof_byte input hplen _ (by omega)]
        simp only [cap31Raw, rest3, rest2, rest1, List.getElem_drop]
        have hidx : 14 * input.positions.card + 28 * ml + chunkByteCount ml + bits5Len + j = 14 * input.positions.card + (28 * ml + (chunkByteCount ml + (bits5Len + j))) := by omega
        simp only [hidx])
      (fun _ hs => absurd hs (Nat.not_lt_zero _))
    intro s204 h204_pc h204_reg h204_cap h204_mem
    -- Reconstruct `specDecodeProof = some (salts, lowSibs, capSibs)`
    let salts : List Salt := (List.range input.positions.card).map fun j =>
      BitVec.ofNat 117 (bytesToNatLE ((saltRaw.drop (14 * j)).take 14) + salt5.getD j 0 * 2 ^ 112)
    let lowSibs : List Digest := (List.range ml).map fun t =>
      BitVec.ofNat 256 (bytesToNatLE ((low28Raw.drop (28 * t)).take 28) +
        low5.getD t 0 * 2 ^ 224 + dss.flatten.getD t 0 * 2 ^ 229)
    let capSibs : List Digest := (List.range mh).map fun t =>
      BitVec.ofNat 256 (bytesToNatLE ((cap31Raw.drop (31 * t)).take 31))
    have hdec_some : specDecodeProof input.positions.card (mLow active0) (mHigh active0) input.proof = some (salts, lowSibs, capSibs) := by
      unfold specDecodeProof
      have hnot_ne : ¬ input.proof.length ≠ expectedProofLen input.positions.card (mLow active0) (mHigh active0) :=
        not_not.mpr hlen_eq
      simp only [hk0, ↓reduceIte, hnot_ne]
      change (match unpack5 bits5Raw (input.positions.card + ml + chCnt) with | none => none | some b5 => _) = some (salts, lowSibs, capSibs)
      have hunp' : unpack5 bits5Raw (input.positions.card + ml + chCnt) = some bits5 := by simpa [unpack5] using hunp_some
      rw [hunp']
      dsimp only
      have hdss' : ((List.range chCnt).mapM fun ch' =>
          decodeBase17 (min 11 (ml - 11 * ch'))
            (bytesToNatLE ((top5bRaw.drop (5 * ch')).take (chunkWidth (min 11 (ml - 11 * ch')))) + ((bits5.drop input.positions.card).drop ml).getD ch' 0 * 2 ^ (8 * chunkWidth (min 11 (ml - 11 * ch'))))) = some dss := by
        simpa [chCnt, top5, rest5] using hdss_some
      rw [hdss']
    have h204_in_mem : ∀ a, a < 2 ^ 64 → a < SCRATCH_IDX → s204.getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a) := fun a ha hlt =>
      (h204_mem a ha (Or.inl (by unfold SCRATCH_IDX SCRATCH_SIB_CAP at *; omega))).trans
        ((h190_mem _).trans ((h184_mem a ha (Or.inl (by unfold SCRATCH_IDX SCRATCH_SIB_LOW at *; omega))).trans
          ((h143_mem _).trans ((h141_mem a ha (Or.inl (by unfold SCRATCH_IDX SCRATCH_SIB_LOW at *; omega))).trans
            ((h122_mem _).trans ((h116_mem a ha (Or.inl (by unfold SCRATCH_IDX SCRATCH_5BIT at *; omega))).trans
              ((h101_mem _).trans (h61_in_mem a ha hlt))))))))
    have hreg_chain : ∀ r, r ∈ [.x18, .x19, .x24, .x25, .x26, .x27] → s204.getReg r = s61.getReg r := fun r hr => by
      have h1 : r ∉ [.x6, .x10, .x11, .x12, .x20, .x22] := by rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]
      have h2 : r ∉ [.x20, .x30] := by rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]
      have h3 : r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x20, .x21] := by rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]
      have h4 : r ∉ [.x9, .x20] := by rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]
      have h5 : r ∉ [.x6, .x7, .x9, .x10, .x11, .x12, .x20] := by rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]
      have h6 : r ∉ [.x20, .x23, .x28] := by rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]
      have h7 : r ∉ [.x6, .x7, .x10, .x11, .x20, .x22] := by rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]
      have h8 : r ∉ [.x6, .x9, .x10, .x11, .x12, .x13, .x20, .x21, .x22, .x23] := by rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]
      have h9 : r ∉ [.x6, .x7, .x10, .x11, .x30] := by rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]
      rw [h204_reg r h1, h190_reg r h2, h184_reg r h3, h143_reg r h4, h141_reg r h5, h122_reg r h6, h116_reg r h7, h101_reg r h8, h84_reg r h9]
    exact hcont salts lowSibs capSibs hk0 hdec_some s204 h204_pc
      ((hreg_chain .x18 (by decide)).trans h61_live.1)
      ((hreg_chain .x19 (by decide)).trans h61_x19)
      ((hreg_chain .x24 (by decide)).trans h61_live.2.2.1)
      ((hreg_chain .x25 (by decide)).trans h61_live.2.2.2.1)
      ((hreg_chain .x26 (by decide)).trans h61_live.2.2.2.2.1)
      ((hreg_chain .x27 (by decide)).trans h61_live.2.2.2.2.2)
      ((h204_reg .x28 (by decide)).trans ((h190_reg .x28 (by decide)).trans ((h184_reg .x28 (by decide)).trans h143_x28)))
      ((h204_reg .x29 (by decide)).trans ((h190_reg .x29 (by decide)).trans ((h184_reg .x29 (by decide)).trans h143_x29)))
      ((h204_reg .x30 (by decide)).trans h190_x30)
      ((h204_reg .x31 (by decide)).trans h190_x31)
      ((read_digest_congr s204 s0 _ (by unfold CHECK_ROOT_BASE; omega)
        (fun w hw => h204_in_mem _ (by unfold CHECK_ROOT_BASE; omega) (by unfold CHECK_ROOT_BASE SCRATCH_IDX; omega))).trans (ck_initial_root input hplen))
      (fun i hi => by
        have hiL : i < LENGTH := by rw [Finset.length_sort, Finset.card_attach] at hi; omega
        exact (h204_in_mem _ (by unfold CHECK_IDX_BASE; omega) (by unfold CHECK_IDX_BASE SCRATCH_IDX; omega)).trans (ck_initial_index input i hi))
      (fun i hi w hw => by
        have hiL : i < LENGTH := by rw [Finset.length_sort, Finset.card_attach] at hi; omega
        exact (h204_in_mem _ (by unfold CHECK_VAL_BASE; omega) (by unfold CHECK_VAL_BASE SCRATCH_IDX; omega)).trans (ck_initial_value_word input i hi w hw))
      (fun j hj => (ck_getByte_of_getMem_eq s204 s0 _ (h204_in_mem _ (by unfold CHECK_PROOF_BASE; omega) (by unfold CHECK_PROOF_BASE SCRATCH_IDX; omega))).trans
        (ck_initial_proof_byte input hplen j hj))
      (fun i hi => by
        have hi_lt : i < input.positions.card := by simpa [salts] using hi
        have hmem5 : s204.getMem (BitVec.ofNat 64 (8 * ((SCRATCH_5BIT + i) / 8))) =
            s116.getMem (BitVec.ofNat 64 (8 * ((SCRATCH_5BIT + i) / 8))) :=
          (h204_mem _ (by unfold SCRATCH_5BIT; omega) (Or.inl (by unfold SCRATCH_5BIT SCRATCH_SIB_CAP; omega))).trans
            ((h190_mem _).trans ((h184_mem _ (by unfold SCRATCH_5BIT; omega) (Or.inr (by unfold SCRATCH_SIB_LOW SCRATCH_5BIT; omega))).trans
              ((h143_mem _).trans ((h141_mem _ (by unfold SCRATCH_5BIT; omega) (Or.inr (by unfold SCRATCH_SIB_LOW SCRATCH_5BIT; omega))).trans
                (h122_mem _)))))
        rw [ck_getByte_of_getMem_eq s204 s116 _ hmem5, h116_5b i (by omega)]
        have hs5_eq : salt5.getD i 0 = bits5[i]'(by omega) := by
          simp only [salt5, List.getD_eq_getElem?_getD, List.getElem?_take,
            if_pos hi_lt, List.getElem?_eq_getElem (by omega : i < bits5.length), Option.getD_some]
        have hs5_lt : bits5[i]'(by omega) < 32 := hbits5_lt _ (List.getElem_mem _)
        have h14_lt : bytesToNatLE ((saltRaw.drop (14 * i)).take 14) < 2 ^ 112 := by
          have h1 := ck_bytesToNatLE_lt ((saltRaw.drop (14 * i)).take 14)
          have h2 : ((saltRaw.drop (14 * i)).take 14).length = 14 := by simp [saltRaw]; omega
          rw [h2] at h1; exact h1
        have htot_lt : bytesToNatLE ((saltRaw.drop (14 * i)).take 14) + bits5[i]'(by omega) * 2 ^ 112 < 2 ^ 117 := by
          have : (bits5[i]'(by omega) + 1) * 2 ^ 112 ≤ 32 * 2 ^ 112 := Nat.mul_le_mul_right _ (by omega)
          have hp : 32 * 2 ^ 112 = 2 ^ 117 := by decide
          omega
        simp only [salts, List.getElem_map, List.getElem_range, BitVec.toNat_ofNat, hs5_eq,
          Nat.mod_eq_of_lt htot_lt]
        rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 112), Nat.div_eq_of_lt h14_lt, Nat.zero_add])
      (fun s hs => by
        have hs_lt : s < ml := by simpa [lowSibs] using hs
        rw [read_digest_congr s204 s184 _ (by unfold SCRATCH_SIB_LOW; omega)
          (fun w hw => (h204_mem _ (by unfold SCRATCH_SIB_LOW; omega) (Or.inl (by unfold SCRATCH_SIB_LOW SCRATCH_SIB_CAP; omega))).trans (h190_mem _)),
          h184_low s hs_lt]
        simp only [lowSibs, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : s < low5.length), Option.getD_some])
      (fun s hs => by
        have hs_lt : s < mh := by simpa [capSibs] using hs
        rw [h204_cap s hs_lt]
        simp only [capSibs, List.getElem_map, List.getElem_range])
      (fun k hk1 hk2 => by
        rw [h204_in_mem _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO SCRATCH_IDX; omega)]
        have hzero_bytes : ∀ b < 8, s0.getByte (BitVec.ofNat 64 (SCRATCH_IO + 8 * k + b)) = 0#8 := by
          intro b hb
          have hps : submission.sizes.proof = 48 * LENGTH := rfl
          have hcard : input.positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ input.positions
          have hlen_i : (input.positions.sort (· ≤ ·)).length = input.positions.card := Finset.length_sort _
          have hlen_a : (input.positions.attach.sort (fun a b => a.1 ≤ b.1)).length = input.positions.card := by simp
          rw [initial_input_byte submission .check input _ (by unfold SCRATCH_IO; omega)]
          unfold inputByte Submission.inputBuffers fixedBuffer positionsBuffer valuesBuffer
          have hcl : submission.layout.commitment = CHECK_ROOT_BASE := rfl
          have hil : submission.layout.indices = CHECK_IDX_BASE := rfl
          have hvl : submission.layout.values = CHECK_VAL_BASE := rfl
          have hpl : submission.layout.proof = CHECK_PROOF_BASE := rfl
          have hdb : (DIGEST_BITS + 7) / 8 = 32 := rfl
          have hls : LEAF_SIZE / 8 = 256 := rfl
          have hnot_c : ¬ (CHECK_ROOT_BASE ≤ SCRATCH_IO + 8 * k + b ∧ SCRATCH_IO + 8 * k + b < CHECK_ROOT_BASE + 32) := by
            unfold CHECK_ROOT_BASE SCRATCH_IO; omega
          have hnot_i : ¬ (CHECK_IDX_BASE ≤ SCRATCH_IO + 8 * k + b ∧ SCRATCH_IO + 8 * k + b < CHECK_IDX_BASE + 8 * (input.positions.sort (· ≤ ·)).length) := by
            unfold CHECK_IDX_BASE SCRATCH_IO; omega
          have hnot_v : ¬ (CHECK_VAL_BASE ≤ SCRATCH_IO + 8 * k + b ∧ SCRATCH_IO + 8 * k + b < CHECK_VAL_BASE + 256 * (input.positions.attach.sort (fun a b => a.1 ≤ b.1)).length) := by
            unfold CHECK_VAL_BASE SCRATCH_IO; omega
          have hnot_p : ¬ (CHECK_PROOF_BASE ≤ SCRATCH_IO + 8 * k + b ∧ SCRATCH_IO + 8 * k + b < CHECK_PROOF_BASE + input.proof.length) := by
            unfold CHECK_PROOF_BASE SCRATCH_IO; omega
          have hdata : (submission.image .check).data = [] := rfl
          simp only [hcl, hil, hvl, hpl, hdb, hls, List.find?_cons, List.find?_nil,
            decide_eq_false hnot_c, decide_eq_false hnot_i, decide_eq_false hnot_v, decide_eq_false hnot_p,
            hdata, List.getElem?_nil, Option.getD_none, ite_self]
          rfl
        have hbase : SCRATCH_IO + 8 * k = 8 * ((SCRATCH_IO + 8 * k) / 8) := by unfold SCRATCH_IO; omega
        apply BitVec.eq_of_getLsbD_eq; intro bit hbit
        have ha := aligned_byte s0 ((SCRATCH_IO + 8 * k) / 8) (bit / 8) (by omega)
        rw [← hbase, Nat.div_eq_of_lt (by omega : bit / 8 < 8), Nat.mul_zero, Nat.add_zero,
            Nat.mod_eq_of_lt (by omega : bit / 8 < 8), hzero_bytes (bit / 8) (by omega)] at ha
        have hb := congrArg (fun x : Byte => x.getLsbD (bit % 8)) ha.symm
        simp only [extractByte, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
          show bit % 8 < 8 by omega, decide_true, Bool.true_and,
          show bit / 8 * 8 + bit % 8 = bit by omega] at hb
        simpa using hb)

end CommitGolfCandidate
