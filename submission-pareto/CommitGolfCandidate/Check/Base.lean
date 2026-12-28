import CommitGolfCandidate.CheckDecode
import CommitGolfCandidate.LeafSubroutineProof

/-! Checker execution reachability combinators (`CheckReach`), shared subroutine
`CheckReach` bridges (`sub_leaf_hash`, `sub_pack_pair31`, `sub_harden4`, `sub_harden5`),
arithmetic/memory helpers, and Phase 1–2 (index copy, binary count `h = 0..15` with `h`-hook,
and 4-ary cap count `l = 0..3`). -/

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
    (hi : idx < 1099)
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

theorem checkReach_halt_accept {idx : Nat} (hi : idx < 1099)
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

theorem checkReach_halt_reject {idx : Nat} (hi : idx < 1099)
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

/-! ### Shared Subroutine `CheckReach` Bridges (`sub_leaf_hash`, `sub_pack_pair31`, `sub_harden4`, `sub_harden5`) -/

private theorem mem_support_compQ_bind {α : Type} (x : BitVec 512) (f : Digest → OracleComp World α)
    {r : α} (h : r ∈ support (compQ x >>= f)) : ∃ d, r ∈ support (f d) := by
  rw [mem_support_bind_iff] at h
  obtain ⟨d, _, hd⟩ := h
  exact ⟨d, hd⟩

private theorem mem_support_permQ_bind {α : Type} (x : PermState) (f : PermState → OracleComp World α)
    {r : α} (h : r ∈ support (permQ x >>= f)) : ∃ s, r ∈ support (f s) := by
  rw [mem_support_bind_iff] at h
  obtain ⟨s, _, hs⟩ := h
  exact ⟨s, hs⟩

set_option maxRecDepth 4096 in
theorem checkReach_sub_leaf_hash {b c : Nat} (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 929))
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hE_disj : ∀ w < 32, ∀ k < 25, BitVec.ofNat 64 (entryPtr + 8 * w) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (entry : Entry) (hE_w : ∀ w < 32, state.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w)
    (salt : Salt) (idx : Index)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx15 : state.getReg .x15 = salt.extractLsb' 0 64)
    (hx16 : state.getReg .x16 = (0#11) ++ salt.extractLsb' 64 53)
    (hx17 : state.getReg .x17 = BitVec.ofNat 64 idx.val)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 21#64)
    (cont : Digest → OracleComp World Bool)
    (hcont : ∀ s' d, LeafHashPost state s' d → d.extractLsb' 248 8 = 0#8 → CheckReach b s' (cont d) c) :
    CheckReach (281 + b) state (leafDigestQ salt idx entry >>= cont) (11 + c) := by
  intro steps hsteps
  have hsp : steps = 281 + (steps - 281) := by omega
  rw [hsp, check_img_eq]
  obtain ⟨nextFn, hpost, hex⟩ := sub_leaf_hash_spec CommitGolf.Artifact.checkCode _ 929 check_has_leaf_subroutine (by decide)
    state hpc entryPtr hE_al hE_rg hE_disj entry hE_w salt idx hx8 hx15 hx16 hx17 hx21 hx22
  refine ⟨?_, ?_⟩
  · rw [hex (steps - 281) false]
    unfold leafDigestQ leafDigestWithEH leafEHashQ harden8Q
    simp only [map_bind, bind_assoc, pure_bind, map_pure, Execution.charge]
    apply bind_congr; intro s1; apply bind_congr; intro s2; apply bind_congr; intro y0
    apply bind_congr; intro y1; apply bind_congr; intro y2; apply bind_congr; intro y3; apply bind_congr; intro y4
    apply bind_congr; intro y5; apply bind_congr; intro y6; apply bind_congr; intro y7; apply bind_congr; intro y8
    simpa only [← check_img_eq, map_eq_bind_pure_comp, Function.comp_def] using
      (hcont _ _ (hpost s1 s2 y0 y1 y2 y3 y4 y5 y6 y7 y8) (reduce21_clean248 y8) (steps - 281) (by omega)).1
  · rw [hex (steps - 281) false]
    intro r hr
    obtain ⟨s1, hr⟩ := mem_support_permQ_bind _ _ hr
    obtain ⟨s2, hr⟩ := mem_support_permQ_bind _ _ hr
    obtain ⟨y0, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y1, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y2, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y3, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y4, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y5, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y6, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y7, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y8, hr⟩ := mem_support_compQ_bind _ _ hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨e, he, hrp⟩ := hr
    simp only [support_pure, Set.mem_singleton_iff] at hrp
    subst hrp
    rw [← check_img_eq] at he
    obtain ⟨h1e, h2e⟩ := (hcont _ _ (hpost s1 s2 y0 y1 y2 y3 y4 y5 y6 y7 y8) (reduce21_clean248 y8) (steps - 281) (by omega)).2 e he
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
      state hpc hx21 Lptr Rptr tag hL_al hL_rg hR_al hR_rg hL_disj hR_disj hx15 hx16 hx14 htag hL_clean hR_clean
      (steps - 37) false (fun r => r.exit == .success) (fun _ _ _ => rfl) cont
      (fun s' d hp => by rw [← check_img_eq]; exact (hcont s' d hp (steps - 37) (by omega)).1)
  · obtain ⟨hpost, hex⟩ := sub_pack_pair31_spec CommitGolf.Artifact.checkCode _ 373 check_has_core_subroutines (by decide)
      state hpc hx21 Lptr Rptr tag hL_al hL_rg hR_al hR_rg hL_disj hR_disj hx15 hx16 hx14 htag hL_clean hR_clean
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
    (hx22 : state.getReg .x22 = 67#64)
    (habi : CompressionABI state)
    (tagBase : Nat) (htag : tagBase + 3 < 256)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tagBase)
    (cont : Digest → OracleComp World Bool)
    (hcont : ∀ s' d, Harden4Post state s' d → d.extractLsb' 248 8 = 0#8 → CheckReach b s' (cont d) c) :
    CheckReach (27 + b) state (harden4Q (readBuffer state SCRATCH_IO 32) tagBase >>= cont) (4 + c) := by
  intro steps hsteps
  have hsp : steps = 27 + (steps - 27) := by omega
  rw [hsp, check_img_eq]
  obtain ⟨hpost, hex⟩ := sub_harden4_spec CommitGolf.Artifact.checkCode _ 373 check_has_core_subroutines (by decide)
    state hpc hx21 hx22 habi tagBase htag hx14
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

theorem checkReach_sub_harden5 {b c : Nat} (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 1000))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (tagBase : Nat) (htag : tagBase + 5 < 256)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tagBase)
    (cont : Digest → OracleComp World Bool)
    (hcont : ∀ s' d, Harden4Post state s' d → d.extractLsb' 248 8 = 0#8 → CheckReach b s' (cont d) c) :
    CheckReach (44 + b) state (harden5Q (readBuffer state SCRATCH_IO 32) tagBase >>= cont) (5 + c) := by
  intro steps hsteps
  have hsp : steps = 44 + (steps - 44) := by omega
  rw [hsp, check_img_eq]
  obtain ⟨hpost, hex⟩ := sub_harden5_spec CommitGolf.Artifact.checkCode _ 1000 check_has_harden5_subroutine (by decide)
    state hpc hx21 tagBase htag hx14
  refine ⟨?_, ?_⟩
  · rw [hex (steps - 44) false]
    unfold harden5Q
    simp only [bind_assoc]
    rw [map_bind]; congr 1; funext y1; rw [map_bind]; congr 1; funext y2
    rw [map_bind]; congr 1; funext y3; rw [map_bind]; congr 1; funext y4
    rw [map_bind]; congr 1; funext y5
    rw [pure_bind, map_bind]
    simp only [map_pure, Execution.charge]
    have hm : (execute { code := decode 32 CommitGolf.Artifact.checkCode, data := decode 8 CommitGolf.Artifact.checkData }
        (steps - 44) (harden5Next state y1 y2 y3 y4 y5) false >>= fun a => pure (a.exit == Exit.success)) =
        ((fun r => r.exit == Exit.success) <$>
          execute (submission.image .check) (steps - 44) (harden5Next state y1 y2 y3 y4 y5) false) := by
      rw [check_img_eq, map_eq_bind_pure_comp]; rfl
    rw [hm]
    exact (hcont _ _ (hpost y1 y2 y3 y4 y5) (reduce47_clean248 y5) (steps - 44) (by omega)).1
  · rw [hex (steps - 44) false]
    intro r hr
    obtain ⟨y1, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y2, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y3, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y4, hr⟩ := mem_support_compQ_bind _ _ hr
    obtain ⟨y5, hr⟩ := mem_support_compQ_bind _ _ hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨e, he, hrp⟩ := hr
    simp only [support_pure, Set.mem_singleton_iff] at hrp
    subst hrp
    rw [← check_img_eq] at he
    obtain ⟨h1e, h2e⟩ := (hcont _ _ (hpost y1 y2 y3 y4 y5) (reduce47_clean248 y5) (steps - 44) (by omega)).2 e he
    simp only [Execution.charge]
    exact ⟨h1e, by omega⟩

/-! ### Shared Arithmetic & Memory Helpers for `CheckParse` and `CheckProof` -/

theorem ck_len_eq : LENGTH = 16777216 := rfl
theorem ck_depth_eq : DEPTH = 24 := rfl
theorem ck_cap_eq : CAP_START = 16 := rfl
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

theorem ck_copy_bytes_loop {base b c : Nat} {srcReg : Reg} {blk : List Instr}
    (hsrc : (srcReg = .x9 ∧ blk = checkBlk_127_131 ∧ base = 130) ∨
            (srcReg = .x22 ∧ blk = checkBlk_195_199 ∧ base = 198) ∨
            (srcReg = .x9 ∧ blk = checkBlk_127_131 ∧ base = 724))
    (hbm : BlockMatches CommitGolf.Artifact.checkCode base blk)
    (hbltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨base + 5, by rcases hsrc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide⟩) =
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
  have hlin : blk.all isLinearInstr = true := by rcases hsrc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have hlen5 : blk.length = 5 := by rcases hsrc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
  have hbd_pc : 0x1000 + 4 * (base + blk.length) < 2 ^ 64 := by rw [hlen5]; rcases hsrc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
  have hbltu_lt : base + 5 < 1099 := by rcases hsrc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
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
      rcases hsrc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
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
        (reg_not_in_block blk [.x6, srcReg, .x10, .x11] (by rcases hsrc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) r hr)
    have hBody_xsrc : sBody.getReg srcReg = BitVec.ofNat 64 (srcBase + (i + 1)) := by
      rcases hsrc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals
        simp only [sBody, checkBlk_127_131, checkBlk_195_199, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hxsrc, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
    have hBody_x10 : sBody.getReg .x10 = BitVec.ofNat 64 (dstBase + (i + 1)) := by
      rcases hsrc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals
        simp only [sBody, checkBlk_127_131, checkBlk_195_199, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hx10, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
    have hBody_x11 : sBody.getReg .x11 = BitVec.ofNat 64 (i + 1) := by
      rcases hsrc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals
        simp only [sBody, checkBlk_127_131, checkBlk_195_199, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hx11, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
    have hBody_x12 : sBody.getReg .x12 = BitVec.ofNat 64 n :=
      (hBody_reg .x12 (by rcases hsrc with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> decide)).trans hx12
    have hEnd_mem : ∀ a, sEnd.getMem a = (state.setByte (BitVec.ofNat 64 (dstBase + i)) bVal).getMem a := by
      intro a
      rw [getMem_execInstrBr_of_no_write sBody _ a rfl]
      rcases hsrc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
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
      (getReg_execInstrBr_of_ne sBody _ srcReg (by rcases hsrc with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> decide)).trans hBody_xsrc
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

theorem ck_phase1_copy_loop {b c : Nat} (active0 : List Nat) (hact_len : active0.length ≤ LENGTH)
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


theorem ck_ofNat_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

theorem ck_se13_neg (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 4096) :
    signExtend13 (BitVec.ofNat 13 (8192 - k)) = BitVec.ofNat 64 (2 ^ 64 - k) := by
  apply BitVec.eq_of_toInt_eq
  unfold signExtend13
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8192 - k < 2 ^ 13),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - k < 2 ^ 64)]
  split_ifs <;> omega

theorem ck_se21_neg (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 1048576) :
    signExtend21 (BitVec.ofNat 21 (2097152 - k)) = BitVec.ofNat 64 (2 ^ 64 - k) := by
  apply BitVec.eq_of_toInt_eq
  unfold signExtend21
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2097152 - k < 2 ^ 21),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - k < 2 ^ 64)]
  split_ifs <;> omega

theorem ck_add_neg (a c : Nat) (hc : c ≤ 2 ^ 64) :
    BitVec.ofNat 64 (a + c) + BitVec.ofNat 64 (2 ^ 64 - c) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ### Phase 2: 24-Level Octopus Sibling Count (`24..60`) -/

theorem ck_phase2_inner_count {b c : Nat} (h : Nat) (hh : h < CAP_START)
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
        have hcap_flag : h < CAP_START := hh
        have hBh_pc : sBh.pc = BitVec.ofNat 64 (0x1000 + 4 * 47) := by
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

/-! ### Phase 2b: `h`-Hook (`570..577` → `28`) -/

theorem ck_h_hook {b c : Nat} (h1 mlVal : Nat) (hh1 : h1 ≤ CAP_START)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 570))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 h1)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 mlVal)
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 28) →
      (h1 = 1 → s'.getReg .x8 = BitVec.ofNat 64 mlVal) →
      (h1 ≠ 1 → s'.getReg .x8 = state.getReg .x8) →
      (h1 = 12 → s'.getReg .x28 = BitVec.ofNat 64 mlVal) →
      (h1 ≠ 12 → s'.getReg .x28 = state.getReg .x28) →
      (∀ r, r ∉ [.x6, .x8, .x28] → s'.getReg r = state.getReg r) →
      (∀ a, s'.getMem a = state.getMem a) →
      CheckReach b s' comp c) :
    CheckReach (6 + b) state comp c := by
  have hC := ck_cap_eq
  let s1 := execInstrBr state (.ADDI .x6 .x0 0x1#12)
  let s2 := execInstrBr s1 (.BNE .x20 .x6 0xc#13)
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 571) := by
    simp only [s1, execInstrBr, setPC_pc, hpc, pc_add_4]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 1 := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0,
      reduceCtorEq, ↓reduceIte, show signExtend12 0x1#12 = BitVec.ofNat 64 1 by decide, BitVec.zero_add]
  have hs1_reg : ∀ r, r ≠ .x6 → s1.getReg r = state.getReg r := fun r hr =>
    getReg_execInstrBr_of_ne state _ r (by simpa [instrDestReg] using hr.symm)
  have hs1_mem : ∀ a, s1.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
  have hs2_reg : ∀ r, r ≠ .x6 → s2.getReg r = state.getReg r := fun r hr =>
    (getReg_execInstrBr_of_ne s1 _ r (by simp [instrDestReg])).trans (hs1_reg r hr)
  have hs2_mem : ∀ a, s2.getMem a = state.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write s1 _ a rfl).trans (hs1_mem a)
  have h570_dec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨570, by decide⟩) = some (.base (.ADDI .x6 .x0 0x1#12)) :=
    ckbm_570_570.2 ⟨0, by decide⟩
  have h572_dec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨572, by decide⟩) = some (.base (.ADDI .x8 .x29 0x0#12)) :=
    ckbm_572_572.2 ⟨0, by decide⟩
  have h574_dec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨574, by decide⟩) = some (.base (.ADDI .x6 .x0 0xc#12)) :=
    ckbm_574_574.2 ⟨0, by decide⟩
  have h576_dec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨576, by decide⟩) = some (.base (.ADDI .x28 .x29 0x0#12)) :=
    ckbm_576_576.2 ⟨0, by decide⟩
  by_cases hh1_eq : h1 = 1
  · have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 572) := by
      have heq : s1.getReg .x20 = s1.getReg .x6 := by rw [hs1_reg .x20 (by decide), hx20, hs1_x6, hh1_eq]
      simp only [s2, execInstrBr, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, hs1_pc, pc_add_4]
    let s3 := execInstrBr s2 (.ADDI .x8 .x29 0x0#12)
    let s4 := execInstrBr s3 (.JAL .x0 0x1ff77c#21)
    have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 573) := by
      simp only [s3, execInstrBr, setPC_pc, hs2_pc, pc_add_4]
    have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 28) := by
      simp only [s4, execInstrBr, setPC_pc, hs3_pc]
      rw [ck_se21_neg 2180 (by decide) (by decide),
          show (0x1000 + 4 * 573 : Nat) = (0x1000 + 4 * 28) + 2180 by decide, ck_add_neg _ 2180 (by decide)]
    have hs4_x8 : s4.getReg .x8 = BitVec.ofNat 64 mlVal := by
      rw [ck_getReg_jal_x0]
      simp only [s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hs2_reg .x29 (by decide), hx29, show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
    have hs4_x28 : s4.getReg .x28 = state.getReg .x28 :=
      (ck_getReg_jal_x0 s3 _ .x28).trans ((getReg_execInstrBr_of_ne s2 _ .x28 (by decide)).trans (hs2_reg .x28 (by decide)))
    have hs4_reg : ∀ r, r ∉ [.x6, .x8, .x28] → s4.getReg r = state.getReg r := fun r hr => by
      have h6 : r ≠ .x6 := fun h => hr (by simp [h])
      have h8 : r ≠ .x8 := fun h => hr (by simp [h])
      exact (ck_getReg_jal_x0 s3 _ r).trans ((getReg_execInstrBr_of_ne s2 _ r (by simpa [instrDestReg] using h8.symm)).trans (hs2_reg r h6))
    have hs4_mem : ∀ a, s4.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s3 _ a rfl).trans ((getMem_execInstrBr_of_no_write s2 _ a rfl).trans (hs2_mem a))
    refine checkReach_mono (b1 := 1 + (1 + (1 + (1 + b)))) ?_ (by omega) le_rfl
    apply checkReach_single (.ADDI .x6 .x0 0x1#12) (by decide) h570_dec (by simp) state hpc rfl
    apply checkReach_single (.BNE .x20 .x6 0xc#13) (by decide) ckd_571 (by simp) s1 hs1_pc rfl
    apply checkReach_single (.ADDI .x8 .x29 0x0#12) (by decide) h572_dec (by simp) s2 hs2_pc rfl
    apply checkReach_single (.JAL .x0 0x1ff77c#21) (by decide) ckd_573 (by simp) s3 hs3_pc rfl
    exact hcont s4 hs4_pc (fun _ => hs4_x8) (fun h => absurd hh1_eq h) (fun h => by omega) (fun _ => hs4_x28) hs4_reg hs4_mem
  · have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 574) := by
      have hne : (s1.getReg .x20 != s1.getReg .x6) = true := bne_iff_ne.mpr (by
        rw [hs1_reg .x20 (by decide), hx20, hs1_x6]; exact ck_bv64_ne (by omega) (by decide) hh1_eq)
      simp only [s2, execInstrBr, hne, ↓reduceIte, setPC_pc, hs1_pc]
      rw [show signExtend13 0xc#13 = BitVec.ofNat 64 12 by decide, ck_ofNat_add]
    let s3 := execInstrBr s2 (.ADDI .x6 .x0 0xc#12)
    let s4 := execInstrBr s3 (.BNE .x20 .x6 0x1774#13)
    have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 575) := by
      simp only [s3, execInstrBr, setPC_pc, hs2_pc, pc_add_4]
    have hs3_x6 : s3.getReg .x6 = BitVec.ofNat 64 12 := by
      simp only [s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0,
        reduceCtorEq, ↓reduceIte, show signExtend12 0xc#12 = BitVec.ofNat 64 12 by decide, BitVec.zero_add]
    have hs3_reg : ∀ r, r ≠ .x6 → s3.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne s2 _ r (by simpa [instrDestReg] using hr.symm)).trans (hs2_reg r hr)
    have hs3_mem : ∀ a, s3.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s2 _ a rfl).trans (hs2_mem a)
    have hs4_reg : ∀ r, r ≠ .x6 → s4.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne s3 _ r (by simp [instrDestReg])).trans (hs3_reg r hr)
    have hs4_mem : ∀ a, s4.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s3 _ a rfl).trans (hs3_mem a)
    by_cases hh1_12 : h1 = 12
    · have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 576) := by
        have heq : s3.getReg .x20 = s3.getReg .x6 := by rw [hs3_reg .x20 (by decide), hx20, hs3_x6, hh1_12]
        simp only [s4, execInstrBr, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, hs3_pc, pc_add_4]
      let s5 := execInstrBr s4 (.ADDI .x28 .x29 0x0#12)
      let s6 := execInstrBr s5 (.JAL .x0 0x1ff76c#21)
      have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 577) := by
        simp only [s5, execInstrBr, setPC_pc, hs4_pc, pc_add_4]
      have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 28) := by
        simp only [s6, execInstrBr, setPC_pc, hs5_pc]
        rw [ck_se21_neg 2196 (by decide) (by decide),
            show (0x1000 + 4 * 577 : Nat) = (0x1000 + 4 * 28) + 2196 by decide, ck_add_neg _ 2196 (by decide)]
      have hs6_x28 : s6.getReg .x28 = BitVec.ofNat 64 mlVal := by
        rw [ck_getReg_jal_x0]
        simp only [s5, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hs4_reg .x29 (by decide), hx29, show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
      have hs6_x8 : s6.getReg .x8 = state.getReg .x8 :=
        (ck_getReg_jal_x0 s5 _ .x8).trans ((getReg_execInstrBr_of_ne s4 _ .x8 (by decide)).trans (hs4_reg .x8 (by decide)))
      have hs6_reg : ∀ r, r ∉ [.x6, .x8, .x28] → s6.getReg r = state.getReg r := fun r hr => by
        have h6 : r ≠ .x6 := fun h => hr (by simp [h])
        have h28 : r ≠ .x28 := fun h => hr (by simp [h])
        exact (ck_getReg_jal_x0 s5 _ r).trans ((getReg_execInstrBr_of_ne s4 _ r (by simpa [instrDestReg] using h28.symm)).trans (hs4_reg r h6))
      have hs6_mem : ∀ a, s6.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write s5 _ a rfl).trans ((getMem_execInstrBr_of_no_write s4 _ a rfl).trans (hs4_mem a))
      refine checkReach_mono (b1 := 1 + (1 + (1 + (1 + (1 + (1 + b)))))) ?_ (by omega) le_rfl
      apply checkReach_single (.ADDI .x6 .x0 0x1#12) (by decide) h570_dec (by simp) state hpc rfl
      apply checkReach_single (.BNE .x20 .x6 0xc#13) (by decide) ckd_571 (by simp) s1 hs1_pc rfl
      apply checkReach_single (.ADDI .x6 .x0 0xc#12) (by decide) h574_dec (by simp) s2 hs2_pc rfl
      apply checkReach_single (.BNE .x20 .x6 0x1774#13) (by decide) ckd_575 (by simp) s3 hs3_pc rfl
      apply checkReach_single (.ADDI .x28 .x29 0x0#12) (by decide) h576_dec (by simp) s4 hs4_pc rfl
      apply checkReach_single (.JAL .x0 0x1ff76c#21) (by decide) ckd_577 (by simp) s5 hs5_pc rfl
      exact hcont s6 hs6_pc (fun h => absurd h hh1_eq) (fun _ => hs6_x8) (fun _ => hs6_x28) (fun h => absurd hh1_12 h) hs6_reg hs6_mem
    · have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 28) := by
        have hne : (s3.getReg .x20 != s3.getReg .x6) = true := bne_iff_ne.mpr (by
          rw [hs3_reg .x20 (by decide), hx20, hs3_x6]; exact ck_bv64_ne (by omega) (by decide) hh1_12)
        simp only [s4, execInstrBr, hne, ↓reduceIte, setPC_pc, hs3_pc]
        rw [ck_se13_neg 2188 (by decide) (by decide),
            show (0x1000 + 4 * 575 : Nat) = (0x1000 + 4 * 28) + 2188 by decide, ck_add_neg _ 2188 (by decide)]
      refine checkReach_mono (b1 := 1 + (1 + (1 + (1 + b)))) ?_ (by omega) le_rfl
      apply checkReach_single (.ADDI .x6 .x0 0x1#12) (by decide) h570_dec (by simp) state hpc rfl
      apply checkReach_single (.BNE .x20 .x6 0xc#13) (by decide) ckd_571 (by simp) s1 hs1_pc rfl
      apply checkReach_single (.ADDI .x6 .x0 0xc#12) (by decide) h574_dec (by simp) s2 hs2_pc rfl
      apply checkReach_single (.BNE .x20 .x6 0x1774#13) (by decide) ckd_575 (by simp) s3 hs3_pc rfl
      exact hcont s4 hs4_pc (fun h => absurd h hh1_eq) (fun _ => hs4_reg .x8 (by decide))
        (fun h => absurd h hh1_12) (fun _ => hs4_reg .x28 (by decide))
        (fun r hr => hs4_reg r (fun h => hr (by simp [h]))) hs4_mem

/-! ### Phase 2c: 4-Ary Cap Sibling Count (`578..612` → `613`) -/

private theorem ck_c4_slot_step {b c : Nat} (l : Nat) (hl : l < 4)
    (active : List Nat) (hact_len : active.length ≤ 2 ^ (8 - 2 * l))
    (hact_lt : ∀ u ∈ active, u < 2 ^ (8 - 2 * l))
    (g j : Nat) (hg : g < 2 ^ (6 - 2 * l)) (hj : j < 4)
    (pos : Nat) (hpos : pos ≤ active.length)
    (mlCur mhCur : Nat) (hml_bd : mlCur + 4 < LENGTH) (hmh_bd : mhCur + 4 < 1000)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 590))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 pos)
    (hx15 : state.getReg .x15 = BitVec.ofNat 64 (4 * g))
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 j)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 l)
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 active.length)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 mlCur)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 mhCur)
    (hidx : ∀ i (hi : i < active.length), pos ≤ i →
      state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active[i])
    {comp : OracleComp World Bool}
    (hcont : ∀ (pos' : Nat) (s' : MachineState),
      let sc := slot4Consume (4 * g + j) (active.drop pos)
      let ml' := if l = 0 then mlCur + sc.1.length else mlCur
      let mh' := if l = 0 then mhCur else mhCur + sc.1.length
      pos ≤ pos' ∧ pos' ≤ active.length ∧
      sc.2 = active.drop pos' ∧
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if j + 1 < 4 then 590 else 605)) ∧
      s'.getReg .x10 = BitVec.ofNat 64 pos' ∧
      s'.getReg .x16 = BitVec.ofNat 64 (j + 1) ∧
      s'.getReg .x29 = BitVec.ofNat 64 ml' ∧
      s'.getReg .x31 = BitVec.ofNat 64 mh' ∧
      (∀ r, r ∉ [.x6, .x7, .x10, .x14, .x16, .x29, .x31] → s'.getReg r = state.getReg r) ∧
      (∀ a, s'.getMem a = state.getMem a) →
      CheckReach b s' comp c) :
    CheckReach (12 + b) state comp c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hpow256 : 2 ^ (8 - 2 * l) ≤ 256 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 8 - 2 * l ≤ 8)
  have hpow64 : 2 ^ (6 - 2 * l) ≤ 64 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 6 - 2 * l ≤ 6)
  have h590_dec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨590, by decide⟩) = some (.base (.ADD .x14 .x15 .x16)) :=
    ckbm_590_590.2 ⟨0, by decide⟩
  have h596_dec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨596, by decide⟩) = some (.base (.ADDI .x10 .x10 0x1#12)) :=
    ckbm_596_596.2 ⟨0, by decide⟩
  have h599_dec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨599, by decide⟩) = some (.base (.ADDI .x29 .x29 0x1#12)) :=
    ckbm_599_599.2 ⟨0, by decide⟩
  have h601_dec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨601, by decide⟩) = some (.base (.ADDI .x31 .x31 0x1#12)) :=
    ckbm_601_601.2 ⟨0, by decide⟩
  -- Helper for finishing from 602 (`ck_c4_c_next`)
  have hnext : ∀ (pos' ml' mh' : Nat) (s602 : MachineState),
      pos ≤ pos' → pos' ≤ active.length →
      (slot4Consume (4 * g + j) (active.drop pos)).2 = active.drop pos' →
      ml' = (if l = 0 then mlCur + (slot4Consume (4 * g + j) (active.drop pos)).1.length else mlCur) →
      mh' = (if l = 0 then mhCur else mhCur + (slot4Consume (4 * g + j) (active.drop pos)).1.length) →
      s602.pc = BitVec.ofNat 64 (0x1000 + 4 * 602) →
      s602.getReg .x10 = BitVec.ofNat 64 pos' →
      s602.getReg .x16 = BitVec.ofNat 64 j →
      s602.getReg .x29 = BitVec.ofNat 64 ml' →
      s602.getReg .x31 = BitVec.ofNat 64 mh' →
      (∀ r, r ∉ [.x6, .x7, .x10, .x14, .x16, .x29, .x31] → s602.getReg r = state.getReg r) →
      (∀ a, s602.getMem a = state.getMem a) →
      CheckReach (3 + b) s602 comp c := by
    intro pos' ml' mh' s602 hp1 hp2 hrem hml' hmh' hpc602 h10 h16 h29 h31 hreg hmem
    let s604 := ckb_602_603.foldl execInstrBr s602
    let sBr := execInstrBr s604 (.BLTU .x16 .x6 0x1fc8#13)
    have h604_pc : s604.pc = BitVec.ofNat 64 (0x1000 + 4 * 604) := by
      rw [pc_foldl_linear ckb_602_603 s602 (by decide), hpc602, ← BitVec.ofNat_add]; rfl
    have h604_x16 : s604.getReg .x16 = BitVec.ofNat 64 (j + 1) := by
      simp only [s604, ckb_602_603, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h16, show signExtend12 0x1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
    have h604_x6 : s604.getReg .x6 = BitVec.ofNat 64 4 := by
      simp only [s604, ckb_602_603, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x4#12 = BitVec.ofNat 64 4 by decide, BitVec.zero_add]
    have h604_reg : ∀ r, r ∉ [.x6, .x16] → s604.getReg r = s602.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved ckb_602_603 s602 r
        (reg_not_in_block ckb_602_603 [.x6, .x16] (by decide) r hr)
    have h604_mem : ∀ a, s604.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_602_603 s602 a (by decide) (by simp)).trans (hmem a)
    have hBr_reg : ∀ r, sBr.getReg r = s604.getReg r := fun r => getReg_execInstrBr_of_ne s604 _ r (by simp [instrDestReg])
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => (getMem_execInstrBr_of_no_write s604 _ a rfl).trans (h604_mem a)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * (if j + 1 < 4 then 590 else 605)) := by
      by_cases hj1 : j + 1 < 4
      · have hult : BitVec.ult (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 4) = true := ck_ult_of_lt (by omega) (by decide) hj1
        simp only [sBr, execInstrBr, h604_x16, h604_x6, h604_pc, hult, hj1, ↓reduceIte, setPC_pc]
        rw [ck_se13_neg 56 (by decide) (by decide),
            show (0x1000 + 4 * 604 : Nat) = (0x1000 + 4 * 590) + 56 by decide, ck_add_neg _ 56 (by decide)]
      · have hult : BitVec.ult (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 4) = false := ck_ult_of_ge (by omega) (by decide) (by omega)
        simp only [sBr, execInstrBr, h604_x16, h604_x6, h604_pc, hult, hj1, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
    rw [show 3 + b = ckb_602_603.length + (1 + b) by change _ = 2 + (1 + b); omega]
    apply checkReach_linear ckb_602_603 ckbm_602_603 (by decide) (by decide) s602 hpc602
      (fun i hi => by simp only [ckb_602_603, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply checkReach_single (.BLTU .x16 .x6 0x1fc8#13) (by decide) ckd_604 (by simp) s604 h604_pc rfl
    exact hcont pos' sBr ⟨hp1, hp2, hrem, hBr_pc,
      (hBr_reg .x10).trans ((h604_reg .x10 (by decide)).trans h10),
      (hBr_reg .x16).trans h604_x16,
      (hBr_reg .x29).trans ((h604_reg .x29 (by decide)).trans (by rw [h29, hml'])),
      (hBr_reg .x31).trans ((h604_reg .x31 (by decide)).trans (by rw [h31, hmh'])),
      fun r hr => (hBr_reg r).trans ((h604_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl <;> simp at hr)).trans (hreg r hr)),
      hBr_mem⟩
  -- Helper for absent sibling from 598 (`ck_c4_sib`)
  have hsib : ∀ (s598 : MachineState),
      slot4Consume (4 * g + j) (active.drop pos) = ([4 * g + j], active.drop pos) →
      s598.pc = BitVec.ofNat 64 (0x1000 + 4 * 598) →
      s598.getReg .x10 = BitVec.ofNat 64 pos →
      s598.getReg .x16 = BitVec.ofNat 64 j →
      s598.getReg .x20 = BitVec.ofNat 64 l →
      s598.getReg .x29 = BitVec.ofNat 64 mlCur →
      s598.getReg .x31 = BitVec.ofNat 64 mhCur →
      (∀ r, r ∉ [.x6, .x7, .x10, .x14, .x16, .x29, .x31] → s598.getReg r = state.getReg r) →
      (∀ a, s598.getMem a = state.getMem a) →
      CheckReach (3 + (3 + b)) s598 comp c := by
    intro s598 hsc hpc598 h10 h16 h20 h29 h31 hreg hmem
    let sBne := execInstrBr s598 (.BNE .x20 .x0 0xc#13)
    have hBne_reg : ∀ r, sBne.getReg r = s598.getReg r := fun r => getReg_execInstrBr_of_ne s598 _ r (by simp [instrDestReg])
    have hBne_mem : ∀ a, sBne.getMem a = state.getMem a := fun a => (getMem_execInstrBr_of_no_write s598 _ a rfl).trans (hmem a)
    by_cases hl0 : l = 0
    · have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 599) := by
        have hnz : (BitVec.ofNat 64 0 != 0#64) = false := by decide
        simp only [sBne, execInstrBr, h20, hl0, getReg_x0, hpc598, hnz, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      let sInc := execInstrBr sBne (.ADDI .x29 .x29 0x1#12)
      let sJ := execInstrBr sInc (.JAL .x0 0x8#21)
      have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 600) := by
        simp only [sInc, execInstrBr, setPC_pc, hBne_pc, pc_add_4]
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 602) := by
        simp only [sJ, execInstrBr, setPC_pc, hInc_pc]
        rw [show signExtend21 0x8#21 = BitVec.ofNat 64 8 by decide, ck_ofNat_add]
      have hJ_x29 : sJ.getReg .x29 = BitVec.ofNat 64 (mlCur + 1) := by
        rw [ck_getReg_jal_x0]
        simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBne_reg .x29, h29, show signExtend12 0x1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      have hJ_reg : ∀ r, r ≠ .x29 → sJ.getReg r = s598.getReg r := fun r hr =>
        (ck_getReg_jal_x0 sInc _ r).trans ((getReg_execInstrBr_of_ne sBne _ r (by simpa [instrDestReg] using hr.symm)).trans (hBne_reg r))
      have hJ_mem : ∀ a, sJ.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sInc _ a rfl).trans ((getMem_execInstrBr_of_no_write sBne _ a rfl).trans (hBne_mem a))
      rw [show 3 + (3 + b) = 1 + (1 + (1 + (3 + b))) by omega]
      apply checkReach_single (.BNE .x20 .x0 0xc#13) (by decide) ckd_598 (by simp) s598 hpc598 rfl
      apply checkReach_single (.ADDI .x29 .x29 0x1#12) (by decide) h599_dec (by simp) sBne hBne_pc rfl
      apply checkReach_single (.JAL .x0 0x8#21) (by decide) ckd_600 (by simp) sInc hInc_pc rfl
      exact hnext pos (mlCur + 1) mhCur sJ le_rfl hpos (by rw [hsc])
        (by rw [hsc]; simp [hl0]) (by rw [hsc]; simp [hl0])
        hJ_pc ((hJ_reg .x10 (by decide)).trans h10) ((hJ_reg .x16 (by decide)).trans h16) hJ_x29
        ((hJ_reg .x31 (by decide)).trans h31)
        (fun r hr => (hJ_reg r (fun h => hr (by simp [h]))).trans (hreg r hr)) hJ_mem
    · have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 601) := by
        have hnz : (BitVec.ofNat 64 l != 0#64) = true := bne_iff_ne.mpr (ck_bv64_ne (by omega) (by decide) hl0)
        simp only [sBne, execInstrBr, h20, getReg_x0, hpc598, hnz, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0xc#13 = BitVec.ofNat 64 12 by decide, ck_ofNat_add]
      let sInc := execInstrBr sBne (.ADDI .x31 .x31 0x1#12)
      have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 602) := by
        simp only [sInc, execInstrBr, setPC_pc, hBne_pc, pc_add_4]
      have hInc_x31 : sInc.getReg .x31 = BitVec.ofNat 64 (mhCur + 1) := by
        simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBne_reg .x31, h31, show signExtend12 0x1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      have hInc_reg : ∀ r, r ≠ .x31 → sInc.getReg r = s598.getReg r := fun r hr =>
        (getReg_execInstrBr_of_ne sBne _ r (by simpa [instrDestReg] using hr.symm)).trans (hBne_reg r)
      have hInc_mem : ∀ a, sInc.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sBne _ a rfl).trans (hBne_mem a)
      refine checkReach_mono (b1 := 1 + (1 + (3 + b))) ?_ (by omega) le_rfl
      apply checkReach_single (.BNE .x20 .x0 0xc#13) (by decide) ckd_598 (by simp) s598 hpc598 rfl
      apply checkReach_single (.ADDI .x31 .x31 0x1#12) (by decide) h601_dec (by simp) sBne hBne_pc rfl
      exact hnext pos mlCur (mhCur + 1) sInc le_rfl hpos (by rw [hsc])
        (by rw [hsc]; simp [hl0]) (by rw [hsc]; simp [hl0])
        hInc_pc ((hInc_reg .x10 (by decide)).trans h10) ((hInc_reg .x16 (by decide)).trans h16)
        ((hInc_reg .x29 (by decide)).trans h29) hInc_x31
        (fun r hr => (hInc_reg r (fun h => hr (by simp [h]))).trans (hreg r hr)) hInc_mem
  -- Start at 590: ADD x14 x15 x16; 591: BGEU x10 x22 +28 (598)
  let s591 := execInstrBr state (.ADD .x14 .x15 .x16)
  let s592 := execInstrBr s591 (.BGEU .x10 .x22 0x1c#13)
  have h591_pc : s591.pc = BitVec.ofNat 64 (0x1000 + 4 * 591) := by
    simp only [s591, execInstrBr, setPC_pc, hpc, pc_add_4]
  have h591_x14 : s591.getReg .x14 = BitVec.ofNat 64 (4 * g + j) := by
    simp only [s591, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx15, hx16, ck_ofNat_add]
  have h591_reg : ∀ r, r ≠ .x14 → s591.getReg r = state.getReg r := fun r hr =>
    getReg_execInstrBr_of_ne state _ r (by simpa [instrDestReg] using hr.symm)
  have h591_mem : ∀ a, s591.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
  have h592_reg : ∀ r, r ≠ .x14 → s592.getReg r = state.getReg r := fun r hr =>
    (getReg_execInstrBr_of_ne s591 _ r (by simp [instrDestReg])).trans (h591_reg r hr)
  have h592_mem : ∀ a, s592.getMem a = state.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write s591 _ a rfl).trans (h591_mem a)
  by_cases hlt_pos : pos < active.length
  · have h592_pc : s592.pc = BitVec.ofNat 64 (0x1000 + 4 * 592) := by
      have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 active.length) = true := ck_ult_of_lt (by omega) (by omega) hlt_pos
      simp only [s592, execInstrBr, h591_reg .x10 (by decide), hx10, h591_reg .x22 (by decide), hx22,
        h591_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    let sLd := ckb_592_594.foldl execInstrBr s592
    let sBne := execInstrBr sLd (.BNE .x7 .x14 0xc#13)
    have hLd_val : ∀ (k : Nat) (hk : k < ckb_592_594.length),
        memoryArgumentsValid ((ckb_592_594.take k).foldl execInstrBr s592) ckb_592_594[k] = true := by
      intro k hk; simp only [ckb_592_594, List.length_cons, List.length_nil] at hk
      interval_cases k
      · rfl
      · rfl
      · simp only [ckb_592_594, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h592_reg .x10 (by decide), hx10, h592_reg .x19 (by decide), hx19,
          show (0x3#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
          show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
        rw [show SCRATCH_IDX + pos * 2 ^ 3 = SCRATCH_IDX + 8 * pos by omega]
        exact ck_accessValid_8 _ (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega)
    have hLd_pc : sLd.pc = BitVec.ofNat 64 (0x1000 + 4 * 595) := by
      rw [pc_foldl_linear ckb_592_594 s592 (by decide), h592_pc, ← BitVec.ofNat_add]; rfl
    have hLd_x7 : sLd.getReg .x7 = BitVec.ofNat 64 (active[pos]'hlt_pos) := by
      simp only [sLd, ckb_592_594, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h592_reg .x10 (by decide), hx10, h592_reg .x19 (by decide), hx19,
        show (0x3#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
        show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
      rw [show SCRATCH_IDX + pos * 2 ^ 3 = SCRATCH_IDX + 8 * pos by omega, h592_mem]
      exact hidx pos hlt_pos le_rfl
    have hLd_reg : ∀ r, r ∉ [.x6, .x7] → sLd.getReg r = s592.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved ckb_592_594 s592 r
        (reg_not_in_block ckb_592_594 [.x6, .x7] (by decide) r hr)
    have hLd_x14 : sLd.getReg .x14 = BitVec.ofNat 64 (4 * g + j) :=
      (hLd_reg .x14 (by decide)).trans ((getReg_execInstrBr_of_ne s591 _ .x14 (by simp [instrDestReg])).trans h591_x14)
    have hLd_mem : ∀ a, sLd.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_592_594 s592 a (by decide) (by simp)).trans (h592_mem a)
    have hBne_reg : ∀ r, r ∉ [.x6, .x7, .x14] → sBne.getReg r = state.getReg r := fun r hr => by
      have h67 : r ∉ [.x6, .x7] := fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl|rfl <;> simp)
      have h14 : r ≠ .x14 := fun h => hr (by simp [h])
      exact (getReg_execInstrBr_of_ne sLd _ r (by simp [instrDestReg])).trans ((hLd_reg r h67).trans (h592_reg r h14))
    have hBne_mem : ∀ a, sBne.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sLd _ a rfl).trans (hLd_mem a)
    have hdrop : active.drop pos = active[pos]'hlt_pos :: active.drop (pos + 1) := List.drop_eq_getElem_cons hlt_pos
    have hu_lt : active[pos]'hlt_pos < 2 ^ (8 - 2 * l) := hact_lt _ (List.getElem_mem hlt_pos)
    by_cases hhit : active[pos]'hlt_pos = 4 * g + j
    · have hsc : slot4Consume (4 * g + j) (active.drop pos) = ([], active.drop (pos + 1)) := by
        rw [hdrop]; simp [slot4Consume, hhit]
      have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 596) := by
        have heq : sLd.getReg .x7 = sLd.getReg .x14 := by rw [hLd_x7, hLd_x14, hhit]
        simp only [sBne, execInstrBr, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, hLd_pc, pc_add_4]
      let sInc := execInstrBr sBne (.ADDI .x10 .x10 0x1#12)
      let sJ := execInstrBr sInc (.JAL .x0 0x14#21)
      have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 597) := by
        simp only [sInc, execInstrBr, setPC_pc, hBne_pc, pc_add_4]
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 602) := by
        simp only [sJ, execInstrBr, setPC_pc, hInc_pc]
        rw [show signExtend21 0x14#21 = BitVec.ofNat 64 20 by decide, ck_ofNat_add]
      have hJ_x10 : sJ.getReg .x10 = BitVec.ofNat 64 (pos + 1) := by
        rw [ck_getReg_jal_x0]
        simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBne_reg .x10 (by decide), hx10, show signExtend12 0x1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      have hJ_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x14] → sJ.getReg r = state.getReg r := fun r hr => by
        have h10 : r ≠ .x10 := fun h => hr (by simp [h])
        have hrest : r ∉ [.x6, .x7, .x14] := fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl|rfl|rfl <;> simp)
        exact (ck_getReg_jal_x0 sInc _ r).trans ((getReg_execInstrBr_of_ne sBne _ r (by simpa [instrDestReg] using h10.symm)).trans (hBne_reg r hrest))
      have hJ_mem : ∀ a, sJ.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sInc _ a rfl).trans ((getMem_execInstrBr_of_no_write sBne _ a rfl).trans (hBne_mem a))
      refine checkReach_mono (b1 := 1 + (1 + (ckb_592_594.length + (1 + (1 + (1 + (3 + b))))))) ?_ (by change 1 + (1 + (3 + _)) ≤ _; omega) le_rfl
      apply checkReach_single (.ADD .x14 .x15 .x16) (by decide) h590_dec (by simp) state hpc rfl
      apply checkReach_single (.BGEU .x10 .x22 0x1c#13) (by decide) ckd_591 (by simp) s591 h591_pc rfl
      apply checkReach_linear ckb_592_594 ckbm_592_594 (by decide) (by decide) s592 h592_pc hLd_val
      apply checkReach_single (.BNE .x7 .x14 0xc#13) (by decide) ckd_595 (by simp) sLd hLd_pc rfl
      apply checkReach_single (.ADDI .x10 .x10 0x1#12) (by decide) h596_dec (by simp) sBne hBne_pc rfl
      apply checkReach_single (.JAL .x0 0x14#21) (by decide) ckd_597 (by simp) sInc hInc_pc rfl
      exact hnext (pos + 1) mlCur mhCur sJ (by omega) (by omega) (by rw [hsc])
        (by rw [hsc]; simp) (by rw [hsc]; simp) hJ_pc hJ_x10
        ((hJ_reg .x16 (by decide)).trans hx16) ((hJ_reg .x29 (by decide)).trans hx29)
        ((hJ_reg .x31 (by decide)).trans hx31)
        (fun r hr => hJ_reg r (fun h => hr (ck_mem_subset _ _ (by decide) h))) hJ_mem
    · have hsc : slot4Consume (4 * g + j) (active.drop pos) = ([4 * g + j], active.drop pos) := by
        rw [hdrop]; simp [slot4Consume, hhit]
      have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 598) := by
        have hne : (sLd.getReg .x7 != sLd.getReg .x14) = true := bne_iff_ne.mpr (by
          rw [hLd_x7, hLd_x14]; exact ck_bv64_ne (by omega) (by omega) hhit)
        simp only [sBne, execInstrBr, hne, ↓reduceIte, setPC_pc, hLd_pc]
        rw [show signExtend13 0xc#13 = BitVec.ofNat 64 12 by decide, ck_ofNat_add]
      refine checkReach_mono (b1 := 1 + (1 + (ckb_592_594.length + (1 + (3 + (3 + b)))))) ?_ (by change 1 + (1 + (3 + _)) ≤ _; omega) le_rfl
      apply checkReach_single (.ADD .x14 .x15 .x16) (by decide) h590_dec (by simp) state hpc rfl
      apply checkReach_single (.BGEU .x10 .x22 0x1c#13) (by decide) ckd_591 (by simp) s591 h591_pc rfl
      apply checkReach_linear ckb_592_594 ckbm_592_594 (by decide) (by decide) s592 h592_pc hLd_val
      apply checkReach_single (.BNE .x7 .x14 0xc#13) (by decide) ckd_595 (by simp) sLd hLd_pc rfl
      exact hsib sBne hsc hBne_pc ((hBne_reg .x10 (by decide)).trans hx10) ((hBne_reg .x16 (by decide)).trans hx16)
        ((hBne_reg .x20 (by decide)).trans hx20) ((hBne_reg .x29 (by decide)).trans hx29)
        ((hBne_reg .x31 (by decide)).trans hx31)
        (fun r hr => hBne_reg r (fun h => hr (ck_mem_subset _ _ (by decide) h))) hBne_mem
  · have hdrop : active.drop pos = [] := List.drop_eq_nil_of_le (by omega)
    have hsc : slot4Consume (4 * g + j) (active.drop pos) = ([4 * g + j], active.drop pos) := by
      rw [hdrop]; rfl
    have h592_pc : s592.pc = BitVec.ofNat 64 (0x1000 + 4 * 598) := by
      have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 active.length) = false := ck_ult_of_ge (by omega) (by omega) (by omega)
      simp only [s592, execInstrBr, h591_reg .x10 (by decide), hx10, h591_reg .x22 (by decide), hx22,
        h591_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x1c#13 = BitVec.ofNat 64 28 by decide, ck_ofNat_add]
    refine checkReach_mono (b1 := 1 + (1 + (3 + (3 + b)))) ?_ (by omega) le_rfl
    apply checkReach_single (.ADD .x14 .x15 .x16) (by decide) h590_dec (by simp) state hpc rfl
    apply checkReach_single (.BGEU .x10 .x22 0x1c#13) (by decide) ckd_591 (by simp) s591 h591_pc rfl
    exact hsib s592 hsc h592_pc ((h592_reg .x10 (by decide)).trans hx10) ((h592_reg .x16 (by decide)).trans hx16)
      ((h592_reg .x20 (by decide)).trans hx20) ((h592_reg .x29 (by decide)).trans hx29)
      ((h592_reg .x31 (by decide)).trans hx31)
      (fun r hr => h592_reg r (fun h => hr (by simp [h]))) h592_mem

private theorem ck_c4_four_slots {b c : Nat} (l : Nat) (hl : l < 4)
    (active : List Nat) (hact_len : active.length ≤ 2 ^ (8 - 2 * l))
    (hact_lt : ∀ u ∈ active, u < 2 ^ (8 - 2 * l))
    (g : Nat) (hg : g < 2 ^ (6 - 2 * l)) (pos : Nat) (hpos : pos ≤ active.length)
    (mlCur mhCur : Nat) (hml_bd : mlCur + 8 < LENGTH) (hmh_bd : mhCur + 8 < 1000)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 590))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 pos)
    (hx15 : state.getReg .x15 = BitVec.ofNat 64 (4 * g))
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 0)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 l)
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 active.length)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 mlCur)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 mhCur)
    (hidx : ∀ i (hi : i < active.length), pos ≤ i →
      state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active[i])
    {comp : OracleComp World Bool}
    (hcont : ∀ (pos' : Nat) (s' : MachineState),
      let res := group4Split g (active.drop pos)
      let ml' := if l = 0 then mlCur + res.1.length else mlCur
      let mh' := if l = 0 then mhCur else mhCur + res.1.length
      pos ≤ pos' ∧ pos' ≤ active.length ∧
      res.2 = active.drop pos' ∧
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 605) ∧
      s'.getReg .x10 = BitVec.ofNat 64 pos' ∧
      s'.getReg .x29 = BitVec.ofNat 64 ml' ∧
      s'.getReg .x31 = BitVec.ofNat 64 mh' ∧
      (∀ r, r ∉ [.x6, .x7, .x10, .x14, .x16, .x29, .x31] → s'.getReg r = state.getReg r) ∧
      (∀ a, s'.getMem a = state.getMem a) →
      CheckReach b s' comp c) :
    CheckReach (48 + b) state comp c := by
  have hsle1 : ∀ t (xs : List Nat), (slot4Consume t xs).1.length ≤ 1 := fun t xs => by
    cases xs with | nil => simp [slot4Consume] | cons a rest => simp only [slot4Consume]; split_ifs <;> simp
  rw [show 48 + b = 12 + (12 + (12 + (12 + b))) by omega]
  -- j = 0
  apply ck_c4_slot_step l hl active hact_len hact_lt g 0 hg (by decide) pos hpos mlCur mhCur (by omega) (by omega)
    state hpc hx10 hx15 hx16 hx19 hx20 hx22 hx29 hx31 hidx
  intro p0 s0; dsimp only; intro ⟨hp0_1, hp0_2, hrem0, hs0_pc, hs0_10, hs0_16, hs0_29, hs0_31, hs0_reg, hs0_mem⟩
  set sc0 := slot4Consume (4 * g + 0) (active.drop pos)
  set ml0 := if l = 0 then mlCur + sc0.1.length else mlCur
  set mh0 := if l = 0 then mhCur else mhCur + sc0.1.length
  have h0l : ml0 ≤ mlCur + 1 := by have := hsle1 (4 * g + 0) (active.drop pos); dsimp only [ml0, sc0]; split_ifs <;> omega
  have h0h : mh0 ≤ mhCur + 1 := by have := hsle1 (4 * g + 0) (active.drop pos); dsimp only [mh0, sc0]; split_ifs <;> omega
  -- j = 1
  apply ck_c4_slot_step l hl active hact_len hact_lt g 1 hg (by decide) p0 hp0_2 ml0 mh0 (by omega) (by omega)
    s0 hs0_pc hs0_10 ((hs0_reg .x15 (by decide)).trans hx15) hs0_16
    ((hs0_reg .x19 (by decide)).trans hx19) ((hs0_reg .x20 (by decide)).trans hx20)
    ((hs0_reg .x22 (by decide)).trans hx22) hs0_29 hs0_31
    (fun i hi hpi => (hs0_mem _).trans (hidx i hi (by omega)))
  intro p1 s1; dsimp only; intro ⟨hp1_1, hp1_2, hrem1, hs1_pc, hs1_10, hs1_16, hs1_29, hs1_31, hs1_reg, hs1_mem⟩
  set sc1 := slot4Consume (4 * g + 1) (active.drop p0)
  set ml1 := if l = 0 then ml0 + sc1.1.length else ml0
  set mh1 := if l = 0 then mh0 else mh0 + sc1.1.length
  have h1l : ml1 ≤ mlCur + 2 := by have := hsle1 (4 * g + 1) (active.drop p0); dsimp only [ml1, sc1]; split_ifs <;> omega
  have h1h : mh1 ≤ mhCur + 2 := by have := hsle1 (4 * g + 1) (active.drop p0); dsimp only [mh1, sc1]; split_ifs <;> omega
  have hs1_reg0 : ∀ r, r ∉ [.x6, .x7, .x10, .x14, .x16, .x29, .x31] → s1.getReg r = state.getReg r := fun r hr => (hs1_reg r hr).trans (hs0_reg r hr)
  have hs1_mem0 : ∀ a, s1.getMem a = state.getMem a := fun a => (hs1_mem a).trans (hs0_mem a)
  -- j = 2
  apply ck_c4_slot_step l hl active hact_len hact_lt g 2 hg (by decide) p1 hp1_2 ml1 mh1 (by omega) (by omega)
    s1 hs1_pc hs1_10 ((hs1_reg0 .x15 (by decide)).trans hx15) hs1_16
    ((hs1_reg0 .x19 (by decide)).trans hx19) ((hs1_reg0 .x20 (by decide)).trans hx20)
    ((hs1_reg0 .x22 (by decide)).trans hx22) hs1_29 hs1_31
    (fun i hi hpi => (hs1_mem0 _).trans (hidx i hi (by omega)))
  intro p2 s2; dsimp only; intro ⟨hp2_1, hp2_2, hrem2, hs2_pc, hs2_10, hs2_16, hs2_29, hs2_31, hs2_reg, hs2_mem⟩
  set sc2 := slot4Consume (4 * g + 2) (active.drop p1)
  set ml2 := if l = 0 then ml1 + sc2.1.length else ml1
  set mh2 := if l = 0 then mh1 else mh1 + sc2.1.length
  have h2l : ml2 ≤ mlCur + 3 := by have := hsle1 (4 * g + 2) (active.drop p1); dsimp only [ml2, sc2]; split_ifs <;> omega
  have h2h : mh2 ≤ mhCur + 3 := by have := hsle1 (4 * g + 2) (active.drop p1); dsimp only [mh2, sc2]; split_ifs <;> omega
  have hs2_reg0 : ∀ r, r ∉ [.x6, .x7, .x10, .x14, .x16, .x29, .x31] → s2.getReg r = state.getReg r := fun r hr => (hs2_reg r hr).trans (hs1_reg0 r hr)
  have hs2_mem0 : ∀ a, s2.getMem a = state.getMem a := fun a => (hs2_mem a).trans (hs1_mem0 a)
  -- j = 3
  apply ck_c4_slot_step l hl active hact_len hact_lt g 3 hg (by decide) p2 hp2_2 ml2 mh2 (by omega) (by omega)
    s2 hs2_pc hs2_10 ((hs2_reg0 .x15 (by decide)).trans hx15) hs2_16
    ((hs2_reg0 .x19 (by decide)).trans hx19) ((hs2_reg0 .x20 (by decide)).trans hx20)
    ((hs2_reg0 .x22 (by decide)).trans hx22) hs2_29 hs2_31
    (fun i hi hpi => (hs2_mem0 _).trans (hidx i hi (by omega)))
  intro p3 s3; dsimp only; intro ⟨hp3_1, hp3_2, hrem3, hs3_pc, hs3_10, _hs3_16, hs3_29, hs3_31, hs3_reg, hs3_mem⟩
  set sc3 := slot4Consume (4 * g + 3) (active.drop p2)
  have hgrp_eq : group4Split g (active.drop pos) = (sc0.1 ++ sc1.1 ++ sc2.1 ++ sc3.1, sc3.2) := by
    unfold group4Split; dsimp only
    have h0 : slot4Consume (4 * g) (active.drop pos) = sc0 := rfl
    change sc0.2 = active.drop p0 at hrem0; change sc1.2 = active.drop p1 at hrem1
    change sc2.2 = active.drop p2 at hrem2; change sc3.2 = active.drop p3 at hrem3
    rw [h0, hrem0]
    have h1 : slot4Consume (4 * g + 1) (active.drop p0) = sc1 := rfl
    rw [h1, hrem1]
    have h2 : slot4Consume (4 * g + 2) (active.drop p1) = sc2 := rfl
    rw [h2, hrem2]
  have hml3 : (if l = 0 then ml2 + sc3.1.length else ml2) =
      (if l = 0 then mlCur + (sc0.1 ++ sc1.1 ++ sc2.1 ++ sc3.1).length else mlCur) := by
    dsimp only [ml2, ml1, ml0]; split_ifs <;> simp [List.length_append] <;> omega
  have hmh3 : (if l = 0 then mh2 else mh2 + sc3.1.length) =
      (if l = 0 then mhCur else mhCur + (sc0.1 ++ sc1.1 ++ sc2.1 ++ sc3.1).length) := by
    dsimp only [mh2, mh1, mh0]; split_ifs <;> simp [List.length_append] <;> omega
  apply hcont p3 s3
  rw [hgrp_eq]; dsimp only
  rw [← hml3, ← hmh3]
  exact ⟨by omega, hp3_2, hrem3, hs3_pc, hs3_10, hs3_29, hs3_31,
    fun r hr => (hs3_reg r hr).trans (hs2_reg0 r hr), fun a => (hs3_mem a).trans (hs2_mem0 a)⟩

private theorem ck_c4_group_loop {b c : Nat} (l : Nat) (hl : l < 4)
    (active : List Nat) (hact_len : active.length ≤ 2 ^ (8 - 2 * l))
    (hact_lt : ∀ u ∈ active, u < 2 ^ (8 - 2 * l))
    (mlPre mhPre : Nat)
    (hml_bd : mlPre + 3 * (octopus4Step active).1.length + 8 < LENGTH)
    (hmh_bd : mhPre + 3 * (octopus4Step active).1.length + 8 < 1000)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 583))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 0)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 0)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 l)
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 active.length)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 mlPre)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 mhPre)
    (hidx : ∀ i (hi : i < active.length),
      state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active[i])
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      let step := octopus4Step active
      let mlOut := if l = 0 then mlPre + step.2.length else mlPre
      let mhOut := if l = 0 then mhPre else mhPre + step.2.length
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 610) ∧
      s'.getReg .x11 = BitVec.ofNat 64 step.1.length ∧
      s'.getReg .x29 = BitVec.ofNat 64 mlOut ∧
      s'.getReg .x31 = BitVec.ofNat 64 mhOut ∧
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x29, .x31] → s'.getReg r = state.getReg r) ∧
      (∀ i (hi : i < step.1.length),
        s'.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 step.1[i]) ∧
      (∀ a, a < 2 ^ 64 → a < SCRATCH_IDX → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' comp c) :
    CheckReach (60 * (octopus4Step active).1.length + 1 + b) state comp c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hpow256 : 2 ^ (8 - 2 * l) ≤ 256 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 8 - 2 * l ≤ 8)
  suffices hgen : ∀ n pos outCnt prevP mlCur mhCur state,
      active.length - pos ≤ n → pos ≤ active.length → outCnt ≤ pos →
      (hprevP : prevP.length = outCnt) →
      mlCur + 3 * (octopus4Step (active.drop pos)).1.length + 8 < LENGTH →
      mhCur + 3 * (octopus4Step (active.drop pos)).1.length + 8 < 1000 →
      state.pc = BitVec.ofNat 64 (0x1000 + 4 * 583) →
      state.getReg .x10 = BitVec.ofNat 64 pos →
      state.getReg .x11 = BitVec.ofNat 64 outCnt →
      state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX →
      state.getReg .x20 = BitVec.ofNat 64 l →
      state.getReg .x22 = BitVec.ofNat 64 active.length →
      state.getReg .x29 = BitVec.ofNat 64 mlCur →
      state.getReg .x31 = BitVec.ofNat 64 mhCur →
      (∀ i (hi : i < outCnt), state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (prevP[i]'(by omega))) →
      (∀ i (hi : i < active.length), pos ≤ i → state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active[i]) →
      (∀ s',
        let step := octopus4Step (active.drop pos)
        let allP := prevP ++ step.1
        let mlOut := if l = 0 then mlCur + step.2.length else mlCur
        let mhOut := if l = 0 then mhCur else mhCur + step.2.length
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 610) ∧
        s'.getReg .x11 = BitVec.ofNat 64 allP.length ∧
        s'.getReg .x29 = BitVec.ofNat 64 mlOut ∧
        s'.getReg .x31 = BitVec.ofNat 64 mhOut ∧
        (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x29, .x31] → s'.getReg r = state.getReg r) ∧
        (∀ i (hi : i < allP.length), s'.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 allP[i]) ∧
        (∀ a, a < 2 ^ 64 → a < SCRATCH_IDX → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
        CheckReach b s' comp c) →
      CheckReach (60 * (octopus4Step (active.drop pos)).1.length + 1 + b) state comp c by
    have h0 := hgen active.length 0 0 [] mlPre mhPre state (by omega) (Nat.zero_le _) le_rfl rfl
      (by simpa using hml_bd) (by simpa using hmh_bd) hpc hx10 hx11 hx19 hx20 hx22 hx29 hx31
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun i hi _ => hidx i hi)
      (fun s' => by simp only [List.drop_zero, List.nil_append]; exact hcont s')
    simpa only [List.drop_zero] using h0
  intro n
  have hexit : ∀ pos outCnt prevP mlCur mhCur state,
      pos = active.length → (hprevP' : prevP.length = outCnt) →
      state.pc = BitVec.ofNat 64 (0x1000 + 4 * 583) →
      state.getReg .x10 = BitVec.ofNat 64 pos →
      state.getReg .x11 = BitVec.ofNat 64 outCnt →
      state.getReg .x22 = BitVec.ofNat 64 active.length →
      state.getReg .x29 = BitVec.ofNat 64 mlCur →
      state.getReg .x31 = BitVec.ofNat 64 mhCur →
      (∀ i (hi : i < outCnt), state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (prevP[i]'(by omega))) →
      (∀ s',
        let step := octopus4Step (active.drop pos)
        let allP := prevP ++ step.1
        let mlOut := if l = 0 then mlCur + step.2.length else mlCur
        let mhOut := if l = 0 then mhCur else mhCur + step.2.length
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 610) ∧
        s'.getReg .x11 = BitVec.ofNat 64 allP.length ∧
        s'.getReg .x29 = BitVec.ofNat 64 mlOut ∧
        s'.getReg .x31 = BitVec.ofNat 64 mhOut ∧
        (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x29, .x31] → s'.getReg r = state.getReg r) ∧
        (∀ i (hi : i < allP.length), s'.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 allP[i]) ∧
        (∀ a, a < 2 ^ 64 → a < SCRATCH_IDX → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
        CheckReach b s' comp c) →
      CheckReach (60 * (octopus4Step (active.drop pos)).1.length + 1 + b) state comp c := by
    intro pos outCnt prevP mlCur mhCur state hpeq hprevP' hpc hx10 hx11 hx22 hx29 hx31 hdoneP hcont
    have hnil : active.drop pos = [] := List.drop_eq_nil_of_le (by omega)
    let sBr := execInstrBr state (.BGEU .x10 .x22 0x6c#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 610) := by
      have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 active.length) = false := ck_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx10, hx22, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x6c#13 = BitVec.ofNat 64 108 by decide, ck_ofNat_add]
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    rw [hnil]; simp only [octopus4Step, List.length_nil, Nat.mul_zero, Nat.zero_add]
    apply checkReach_single (.BGEU .x10 .x22 0x6c#13) (by decide) ckd_583 (by simp) state hpc rfl
    apply hcont sBr
    rw [hnil]; simp only [octopus4Step, List.length_nil, List.append_nil, Nat.add_zero, ite_self]
    exact ⟨hBr_pc, by rw [hBr_reg, hx11, hprevP'], (hBr_reg .x29).trans hx29, (hBr_reg .x31).trans hx31,
      fun r _ => hBr_reg r, fun i hi => (hBr_mem _).trans (hdoneP i (by omega)), fun a _ _ => hBr_mem _⟩
  induction n with
  | zero =>
    intro pos outCnt prevP mlCur mhCur state hrem hpos _ hprevP _ _ hpc hx10 hx11 _ _ hx22 hx29 hx31 hdoneP _ hcont
    exact hexit pos outCnt prevP mlCur mhCur state (by omega) hprevP hpc hx10 hx11 hx22 hx29 hx31 hdoneP hcont
  | succ n' ih =>
    intro pos outCnt prevP mlCur mhCur state hrem hpos hout_le hprevP hml_bd hmh_bd
      hpc hx10 hx11 hx19 hx20 hx22 hx29 hx31 hdoneP hidx hcont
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
        rw [hdrop_pos]; conv_lhs => rw [octopus4Step]
      have hps_len : (octopus4Step (active.drop pos)).1.length =
          (octopus4Step (group4Split g (active.drop pos)).2).1.length + 1 := by
        rw [hoct_eq]; simp
      have hrem_lt : (group4Split g (active.drop pos)).2.length < (active.drop pos).length := by
        rw [hdrop_pos]; exact group4Split_lt u (active.drop (pos + 1))
      have hgsibs_le3 : (group4Split g (active.drop pos)).1.length ≤ 3 := by
        have heu := group4Split_euler g (active.drop pos)
        omega
      let sBr := execInstrBr state (.BGEU .x10 .x22 0x6c#13)
      let sG := ckb_584_589.foldl execInstrBr sBr
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 584) := by
        have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 active.length) = true := ck_ult_of_lt (by omega) (by omega) hlt
        simp only [sBr, execInstrBr, hx10, hx22, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
      have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
      have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
      have hG_val : ∀ (k : Nat) (hk : k < ckb_584_589.length),
          memoryArgumentsValid ((ckb_584_589.take k).foldl execInstrBr sBr) ckb_584_589[k] = true := by
        intro k hk; simp only [ckb_584_589, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · rfl
        · simp only [ckb_584_589, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hBr_reg, hx10, hx19, show (0x3#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
            show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
          rw [show SCRATCH_IDX + pos * 2 ^ 3 = SCRATCH_IDX + 8 * pos by omega]
          exact ck_accessValid_8 _ (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega)
        · rfl
        · rfl
        · rfl
      have hG_pc : sG.pc = BitVec.ofNat 64 (0x1000 + 4 * 590) := by
        rw [pc_foldl_linear ckb_584_589 sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
      have hG_mem : ∀ a, sG.getMem a = state.getMem a := fun a =>
        (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_584_589 sBr a (by decide) (by simp)).trans (hBr_mem a)
      have hG_reg : ∀ r, r ∉ [.x6, .x12, .x15, .x16] → sG.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved ckb_584_589 sBr r
          (reg_not_in_block ckb_584_589 [.x6, .x12, .x15, .x16] (by decide) r hr)).trans (hBr_reg r)
      have hG_x12 : sG.getReg .x12 = BitVec.ofNat 64 g := by
        simp only [sG, ckb_584_589, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBr_reg, hx10, hx19, show (0x3#6).toNat = 3 from rfl, show (0x2#6).toNat = 2 from rfl,
          ck_ofNat_shl, ck_ofNat_add, show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero, hBr_mem]
        rw [show SCRATCH_IDX + pos * 2 ^ 3 = SCRATCH_IDX + 8 * pos by omega, hidx pos hlt le_rfl,
            ck_ofNat_shr u 2 (by omega)]; rfl
      have hG_x15 : sG.getReg .x15 = BitVec.ofNat 64 (4 * g) := by
        simp only [sG, ckb_584_589, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBr_reg, hx10, hx19, show (0x3#6).toNat = 3 from rfl, show (0x2#6).toNat = 2 from rfl,
          ck_ofNat_shl, ck_ofNat_add, show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero, hBr_mem]
        rw [show SCRATCH_IDX + pos * 2 ^ 3 = SCRATCH_IDX + 8 * pos by omega, hidx pos hlt le_rfl,
            ck_ofNat_shr u 2 (by omega), ck_ofNat_shl]
        congr 1; change (u / 4) * 4 = 4 * (u / 4); omega
      have hG_x16 : sG.getReg .x16 = BitVec.ofNat 64 0 := by
        simp only [sG, ckb_584_589, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
          show signExtend12 0x0#12 = 0 by decide, BitVec.zero_add]; rfl
      rw [show 60 * (octopus4Step (active.drop pos)).1.length + 1 + b =
          1 + (ckb_584_589.length + (48 + (ckb_605_608.length + (1 +
            (60 * (octopus4Step (group4Split g (active.drop pos)).2).1.length + 1 + b))))) by
        rw [hps_len]; change _ = 1 + (6 + (48 + (4 + (1 + _)))); omega]
      apply checkReach_single (.BGEU .x10 .x22 0x6c#13) (by decide) ckd_583 (by simp) state hpc rfl
      apply checkReach_linear ckb_584_589 ckbm_584_589 (by decide) (by decide) sBr hBr_pc hG_val
      apply ck_c4_four_slots l hl active hact_len hact_lt g hg_lt pos hpos mlCur mhCur
        (by rw [hps_len] at hml_bd; omega) (by rw [hps_len] at hmh_bd; omega)
        sG hG_pc ((hG_reg .x10 (by decide)).trans hx10) hG_x15 hG_x16
        ((hG_reg .x19 (by decide)).trans hx19) ((hG_reg .x20 (by decide)).trans hx20)
        ((hG_reg .x22 (by decide)).trans hx22) ((hG_reg .x29 (by decide)).trans hx29)
        ((hG_reg .x31 (by decide)).trans hx31)
        (fun i hi hpi => (hG_mem _).trans (hidx i hi hpi))
      intro pos' sF; dsimp only; intro ⟨hpos_le', hpos'_len, hremF, hsF_pc, hsF_10, hsF_29, hsF_31, hsF_reg, hsF_mem⟩
      change (group4Split g (active.drop pos)).2 = active.drop pos' at hremF
      have hpos_lt' : pos < pos' := by rw [hremF, List.length_drop, List.length_drop] at hrem_lt; omega
      have hsF_x11 : sF.getReg .x11 = BitVec.ofNat 64 outCnt := (hsF_reg .x11 (by decide)).trans ((hG_reg .x11 (by decide)).trans hx11)
      have hsF_x12 : sF.getReg .x12 = BitVec.ofNat 64 g := (hsF_reg .x12 (by decide)).trans hG_x12
      have hsF_x19 : sF.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX := (hsF_reg .x19 (by decide)).trans ((hG_reg .x19 (by decide)).trans hx19)
      let sP := ckb_605_608.foldl execInstrBr sF
      let sJ := execInstrBr sP (.JAL .x0 0x1fff98#21)
      have hP_val : ∀ (k : Nat) (hk : k < ckb_605_608.length),
          memoryArgumentsValid ((ckb_605_608.take k).foldl execInstrBr sF) ckb_605_608[k] = true := by
        intro k hk; simp only [ckb_605_608, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · rfl
        · simp only [ckb_605_608, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hsF_x11, hsF_x19, show (0x3#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
            show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
          rw [show SCRATCH_IDX + outCnt * 2 ^ 3 = SCRATCH_IDX + 8 * outCnt by omega]
          exact ck_accessValid_8 _ (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega)
        · rfl
      have hP_pc : sP.pc = BitVec.ofNat 64 (0x1000 + 4 * 609) := by
        rw [pc_foldl_linear ckb_605_608 sF (by decide), hsF_pc, ← BitVec.ofNat_add]; rfl
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 583) := by
        simp only [sJ, execInstrBr, setPC_pc, hP_pc]
        rw [ck_se21_neg 104 (by decide) (by decide),
            show (0x1000 + 4 * 609 : Nat) = (0x1000 + 4 * 583) + 104 by decide, ck_add_neg _ 104 (by decide)]
      have hP_reg : ∀ r, r ∉ [.x6, .x11] → sP.getReg r = sF.getReg r := fun r hr =>
        foldl_execInstrBr_getReg_preserved ckb_605_608 sF r
          (reg_not_in_block ckb_605_608 [.x6, .x11] (by decide) r hr)
      have hJ_x11 : sJ.getReg .x11 = BitVec.ofNat 64 (outCnt + 1) := by
        rw [ck_getReg_jal_x0]
        simp only [sP, ckb_605_608, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hsF_x11, show signExtend12 0x1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      have hJ_mem : ∀ a, sJ.getMem a = (sF.setMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * outCnt)) (BitVec.ofNat 64 g)).getMem a := fun a => by
        rw [getMem_execInstrBr_of_no_write sP _ a rfl]
        simp only [sP, ckb_605_608, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hsF_x11, hsF_x12, hsF_x19, show (0x3#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
          show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
        rw [show SCRATCH_IDX + outCnt * 2 ^ 3 = SCRATCH_IDX + 8 * outCnt by omega]
        exact ck_setMem_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem]) _ _ a
      have hJ_reg_pres : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x29, .x31] → sJ.getReg r = state.getReg r := fun r hr =>
        (ck_getReg_jal_x0 sP _ r).trans ((hP_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
          ((hsF_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
            (hG_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm)))))
      have hJ_mem_safe : ∀ a, a < 2 ^ 64 → a < SCRATCH_IDX → sJ.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hlt_a => by
        rw [hJ_mem, MachineState.getMem_setMem_ne (ck_bv64_ne ha (by unfold SCRATCH_IDX; omega) (by omega)), hsF_mem, hG_mem]
      set mlF := if l = 0 then mlCur + (group4Split g (active.drop pos)).1.length else mlCur
      set mhF := if l = 0 then mhCur else mhCur + (group4Split g (active.drop pos)).1.length
      apply checkReach_linear ckb_605_608 ckbm_605_608 (by decide) (by decide) sF hsF_pc hP_val
      apply checkReach_single (.JAL .x0 0x1fff98#21) (by decide) ckd_609 (by simp) sP hP_pc rfl
      rw [hremF]
      exact ih pos' (outCnt + 1) (prevP ++ [g]) mlF mhF sJ
        (by omega) hpos'_len (by omega) (by simp [hprevP])
        (by rw [← hremF]; rw [hps_len] at hml_bd; dsimp only [mlF]; split_ifs <;> omega)
        (by rw [← hremF]; rw [hps_len] at hmh_bd; dsimp only [mhF]; split_ifs <;> omega)
        hJ_pc ((ck_getReg_jal_x0 sP _ .x10).trans ((hP_reg .x10 (by decide)).trans hsF_10)) hJ_x11
        ((hJ_reg_pres .x19 (by decide)).trans hx19) ((hJ_reg_pres .x20 (by decide)).trans hx20)
        ((hJ_reg_pres .x22 (by decide)).trans hx22)
        ((ck_getReg_jal_x0 sP _ .x29).trans ((hP_reg .x29 (by decide)).trans hsF_29))
        ((ck_getReg_jal_x0 sP _ .x31).trans ((hP_reg .x31 (by decide)).trans hsF_31))
        (fun i hi => by
          by_cases hie : i = outCnt
          · rcases hie with rfl
            rw [hJ_mem, MachineState.getMem_setMem_eq]
            have hge : (prevP ++ [g])[i]'(by simp [hprevP]) = g := by simp [hprevP]
            rw [hge]
          · rw [hJ_mem, MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega) (by omega))]
            rw [hsF_mem, hG_mem, List.getElem_append_left (by omega)]
            exact hdoneP i (by omega))
        (fun i hi hpi => by
          rw [hJ_mem, MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega) (by omega))]
          rw [hsF_mem, hG_mem]
          exact hidx i hi (by omega))
        (fun s' => by
          dsimp only
          rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
          have hallP : prevP ++ [g] ++ (octopus4Step (active.drop pos')).1 = prevP ++ (octopus4Step (active.drop pos)).1 := by
            rw [hoct_eq, hremF]; simp [List.append_assoc]
          have hml_all : (if l = 0 then mlF + (octopus4Step (active.drop pos')).2.length else mlF) =
              (if l = 0 then mlCur + (octopus4Step (active.drop pos)).2.length else mlCur) := by
            rw [hoct_eq, hremF]; dsimp only [mlF]; split_ifs <;> simp [List.length_append] <;> omega
          have hmh_all : (if l = 0 then mhF else mhF + (octopus4Step (active.drop pos')).2.length) =
              (if l = 0 then mhCur else mhCur + (octopus4Step (active.drop pos)).2.length) := by
            rw [hoct_eq, hremF]; dsimp only [mhF]; split_ifs <;> simp [List.length_append] <;> omega
          apply hcont s'
          rw [← hallP, ← hml_all, ← hmh_all]
          exact ⟨h1, h2, h3, h4, fun r hr => (h5 r hr).trans (hJ_reg_pres r hr), h6,
            fun a ha hlt_a => (h7 a ha hlt_a).trans (hJ_mem_safe a ha hlt_a)⟩)
    · exact hexit pos outCnt prevP mlCur mhCur state (by omega) hprevP hpc hx10 hx11 hx22 hx29 hx31 hdoneP hcont

private theorem ck_c4_level_step {b c : Nat} (active0 : List Nat)
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (l : Nat) (hl : l < 4) (mlPre mhPre : Nat)
    (hml_bd : mlPre + 3 * (active4At active0 (l + 1)).length + 8 < LENGTH)
    (hmh_bd : mhPre + 3 * (active4At active0 (l + 1)).length + 8 < 1000)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 579))
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 l)
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 (active4At active0 l).length)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 mlPre)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 mhPre)
    (hidx : ∀ i (hi : i < (active4At active0 l).length),
      state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (active4At active0 l)[i])
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      let mlOut := if l = 0 then mlPre + (sibs4At active0 0).length else mlPre
      let mhOut := if l = 0 then mhPre else mhPre + (sibs4At active0 l).length
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 579) ∧
      s'.getReg .x20 = BitVec.ofNat 64 (l + 1) ∧
      s'.getReg .x22 = BitVec.ofNat 64 (active4At active0 (l + 1)).length ∧
      s'.getReg .x29 = BitVec.ofNat 64 mlOut ∧
      s'.getReg .x31 = BitVec.ofNat 64 mhOut ∧
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x20, .x22, .x29, .x31] → s'.getReg r = state.getReg r) ∧
      (∀ i (hi : i < (active4At active0 (l + 1)).length),
        s'.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (active4At active0 (l + 1))[i]) ∧
      (∀ a, a < 2 ^ 64 → a < SCRATCH_IDX → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' comp c) :
    CheckReach (60 * (active4At active0 (l + 1)).length + 8 + b) state comp c := by
  have h579_dec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨579, by decide⟩) = some (.base (.ADDI .x6 .x0 0x4#12)) :=
    ckbm_579_579.2 ⟨0, by decide⟩
  have hact_lt : ∀ u ∈ active4At active0 l, u < 2 ^ (8 - 2 * l) := active4At_lt hlt l (by omega)
  have hact_len : (active4At active0 l).length ≤ 2 ^ (8 - 2 * l) := active4At_length_le_pow hsort hlt l (by omega)
  let s1 := execInstrBr state (.ADDI .x6 .x0 0x4#12)
  let s2 := execInstrBr s1 (.BGEU .x20 .x6 0x84#13)
  let s3 := ckb_581_582.foldl execInstrBr s2
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 580) := by simp only [s1, execInstrBr, setPC_pc, hpc, pc_add_4]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 4 := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0,
      reduceCtorEq, ↓reduceIte, show signExtend12 0x4#12 = BitVec.ofNat 64 4 by decide, BitVec.zero_add]
  have hs1_reg : ∀ r, r ≠ .x6 → s1.getReg r = state.getReg r := fun r hr =>
    getReg_execInstrBr_of_ne state _ r (by simpa [instrDestReg] using hr.symm)
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 581) := by
    have hult : BitVec.ult (BitVec.ofNat 64 l) (BitVec.ofNat 64 4) = true := ck_ult_of_lt (by omega) (by decide) hl
    simp only [s2, execInstrBr, hs1_reg .x20 (by decide), hx20, hs1_x6, hs1_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
  have hs2_reg : ∀ r, r ≠ .x6 → s2.getReg r = state.getReg r := fun r hr =>
    (getReg_execInstrBr_of_ne s1 _ r (by simp [instrDestReg])).trans (hs1_reg r hr)
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 583) := by
    rw [pc_foldl_linear ckb_581_582 s2 (by decide), hs2_pc, ← BitVec.ofNat_add]; rfl
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 0 := by
    simp only [s3, ckb_581_582, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x0#12 = 0 by decide, BitVec.zero_add]; rfl
  have hs3_x11 : s3.getReg .x11 = BitVec.ofNat 64 0 := by
    simp only [s3, ckb_581_582, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x0#12 = 0 by decide, BitVec.zero_add]; rfl
  have hs3_reg : ∀ r, r ∉ [.x6, .x10, .x11] → s3.getReg r = state.getReg r := fun r hr =>
    (foldl_execInstrBr_getReg_preserved ckb_581_582 s2 r
      (reg_not_in_block ckb_581_582 [.x10, .x11] (by decide) r (fun hm => hr (by simp [hm])))).trans
      (hs2_reg r (fun hm => hr (by simp [hm])))
  have hs3_mem : ∀ a, s3.getMem a = state.getMem a := fun a =>
    (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_581_582 s2 a (by decide) (by simp)).trans
      ((getMem_execInstrBr_of_no_write s1 _ a rfl).trans (getMem_execInstrBr_of_no_write state _ a rfl))
  rw [show 60 * (active4At active0 (l + 1)).length + 8 + b =
      1 + (1 + (ckb_581_582.length + (60 * (octopus4Step (active4At active0 l)).1.length + 1 + (ckb_610_611.length + (1 + b))))) by
    change _ = 1 + (1 + (2 + (60 * (active4At active0 (l + 1)).length + 1 + (2 + (1 + b))))); omega]
  apply checkReach_single (.ADDI .x6 .x0 0x4#12) (by decide) h579_dec (by simp) state hpc rfl
  apply checkReach_single (.BGEU .x20 .x6 0x84#13) (by decide) ckd_580 (by simp) s1 hs1_pc rfl
  apply checkReach_linear ckb_581_582 ckbm_581_582 (by decide) (by decide) s2 hs2_pc
    (fun i hi => by simp only [ckb_581_582, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply ck_c4_group_loop l hl (active4At active0 l) hact_len hact_lt mlPre mhPre hml_bd hmh_bd
    s3 hs3_pc hs3_x10 hs3_x11 ((hs3_reg .x19 (by decide)).trans hx19) ((hs3_reg .x20 (by decide)).trans hx20)
    ((hs3_reg .x22 (by decide)).trans hx22) ((hs3_reg .x29 (by decide)).trans hx29)
    ((hs3_reg .x31 (by decide)).trans hx31) (fun i hi => (hs3_mem _).trans (hidx i hi))
  intro s4; dsimp only; intro ⟨hs4_pc, hs4_11, hs4_29, hs4_31, hs4_reg, hs4_idx, hs4_mem⟩
  let s5 := ckb_610_611.foldl execInstrBr s4
  let s6 := execInstrBr s5 (.JAL .x0 0x1fff7c#21)
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 612) := by
    rw [pc_foldl_linear ckb_610_611 s4 (by decide), hs4_pc, ← BitVec.ofNat_add]; rfl
  have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 579) := by
    simp only [s6, execInstrBr, setPC_pc, hs5_pc]
    rw [ck_se21_neg 132 (by decide) (by decide),
        show (0x1000 + 4 * 612 : Nat) = (0x1000 + 4 * 579) + 132 by decide, ck_add_neg _ 132 (by decide)]
  have hs5_reg : ∀ r, r ∉ [.x20, .x22] → s5.getReg r = s4.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_610_611 s4 r
      (reg_not_in_block ckb_610_611 [.x20, .x22] (by decide) r hr)
  have hs6_mem : ∀ a, s6.getMem a = s4.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write s5 _ a rfl).trans
      (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_610_611 s4 a (by decide) (by simp))
  have hs6_x20 : s6.getReg .x20 = BitVec.ofNat 64 (l + 1) := by
    rw [ck_getReg_jal_x0]
    simp only [s5, ckb_610_611, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hs4_reg .x20 (by decide), hs3_reg .x20 (by decide), hx20,
      show signExtend12 0x1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
  have hs6_x22 : s6.getReg .x22 = BitVec.ofNat 64 (active4At active0 (l + 1)).length := by
    rw [ck_getReg_jal_x0]
    simp only [s5, ckb_610_611, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hs4_11,
      show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]; rfl
  apply checkReach_linear ckb_610_611 ckbm_610_611 (by decide) (by decide) s4 hs4_pc
    (fun i hi => by simp only [ckb_610_611, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply checkReach_single (.JAL .x0 0x1fff7c#21) (by decide) ckd_612 (by simp) s5 hs5_pc rfl
  apply hcont s6
  have h29 : s6.getReg .x29 = BitVec.ofNat 64 (if l = 0 then mlPre + (sibs4At active0 0).length else mlPre) := by
    rw [ck_getReg_jal_x0, hs5_reg .x29 (by decide), hs4_29]
    by_cases hl0 : l = 0
    · subst hl0; rfl
    · simp only [hl0, ↓reduceIte]
  have h31 : s6.getReg .x31 = BitVec.ofNat 64 (if l = 0 then mhPre else mhPre + (sibs4At active0 l).length) := by
    rw [ck_getReg_jal_x0, hs5_reg .x31 (by decide), hs4_31]; rfl
  exact ⟨hs6_pc, hs6_x20, hs6_x22, h29, h31,
    fun r hr => (ck_getReg_jal_x0 s5 _ r).trans ((hs5_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
      ((hs4_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
        (hs3_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))),
    fun i hi => (hs6_mem _).trans (hs4_idx i hi),
    fun a ha hlt_a => (hs6_mem _).trans ((hs4_mem a ha hlt_a).trans (hs3_mem _))⟩

theorem ck_cap4_cnt {b c : Nat} (active0 : List Nat)
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (mlBin : Nat) (hml_cap : mlBin ≤ LENGTH - 256)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 578))
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 (active4At active0 0).length)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 mlBin)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 0)
    (hidx : ∀ i (hi : i < (active4At active0 0).length),
      state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (active4At active0 0)[i])
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 613) →
      s'.getReg .x29 = BitVec.ofNat 64 (mlBin + (sibs4At active0 0).length) →
      s'.getReg .x31 = BitVec.ofNat 64 (mHigh active0) →
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x20, .x22, .x29, .x31] → s'.getReg r = state.getReg r) →
      (∀ a, a < 2 ^ 64 → a < SCRATCH_IDX → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' comp c) :
    CheckReach (5135 + b) state comp c := by
  have hL := ck_len_eq
  have h578_dec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨578, by decide⟩) = some (.base (.ADDI .x20 .x0 0x0#12)) :=
    ckbm_578_578.2 ⟨0, by decide⟩
  have h579_dec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨579, by decide⟩) = some (.base (.ADDI .x6 .x0 0x4#12)) :=
    ckbm_579_579.2 ⟨0, by decide⟩
  have ha1 : (active4At active0 1).length ≤ 64 := by simpa using active4At_length_le_pow hsort hlt 1 (by decide)
  have ha2 : (active4At active0 2).length ≤ 16 := by simpa using active4At_length_le_pow hsort hlt 2 (by decide)
  have ha3 : (active4At active0 3).length ≤ 4 := by simpa using active4At_length_le_pow hsort hlt 3 (by decide)
  have ha4 : (active4At active0 4).length ≤ 1 := by simpa using active4At_length_le_pow hsort hlt 4 (by decide)
  have hs0_le : (sibs4At active0 0).length ≤ 192 := by
    have heu := octopus4Step_euler (active4At active0 0); have hmo := octopus4Step_length_le (active4At active0 0)
    change (sibs4At active0 0).length + (active4At active0 0).length = 4 * (active4At active0 1).length at heu
    change (active4At active0 1).length ≤ (active4At active0 0).length at hmo; omega
  have hs1_le : (sibs4At active0 1).length ≤ 48 := by
    have heu := octopus4Step_euler (active4At active0 1); have hmo := octopus4Step_length_le (active4At active0 1)
    change (sibs4At active0 1).length + (active4At active0 1).length = 4 * (active4At active0 2).length at heu
    change (active4At active0 2).length ≤ (active4At active0 1).length at hmo; omega
  have hs2_le : (sibs4At active0 2).length ≤ 12 := by
    have heu := octopus4Step_euler (active4At active0 2); have hmo := octopus4Step_length_le (active4At active0 2)
    change (sibs4At active0 2).length + (active4At active0 2).length = 4 * (active4At active0 3).length at heu
    change (active4At active0 3).length ≤ (active4At active0 2).length at hmo; omega
  let s0 := execInstrBr state (.ADDI .x20 .x0 0x0#12)
  have hs0_pc : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 579) := by simp only [s0, execInstrBr, setPC_pc, hpc, pc_add_4]
  have hs0_x20 : s0.getReg .x20 = BitVec.ofNat 64 0 := by
    simp only [s0, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0,
      reduceCtorEq, ↓reduceIte, show signExtend12 0x0#12 = 0 by decide, BitVec.zero_add]; rfl
  have hs0_reg : ∀ r, r ≠ .x20 → s0.getReg r = state.getReg r := fun r hr =>
    getReg_execInstrBr_of_ne state _ r (by simpa [instrDestReg] using hr.symm)
  have hs0_mem : ∀ a, s0.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
  refine checkReach_mono (b1 := 1 + (60 * (active4At active0 1).length + 8 +
    (60 * (active4At active0 2).length + 8 + (60 * (active4At active0 3).length + 8 +
      (60 * (active4At active0 4).length + 8 + (1 + (1 + b))))))) ?_ (by omega) le_rfl
  apply checkReach_single (.ADDI .x20 .x0 0x0#12) (by decide) h578_dec (by simp) state hpc rfl
  -- l = 0
  apply ck_c4_level_step active0 hsort hlt 0 (by decide) mlBin 0
    (by change mlBin + 3 * (active4At active0 1).length + 8 < LENGTH; omega)
    (by change 0 + 3 * (active4At active0 1).length + 8 < 1000; omega)
    s0 hs0_pc ((hs0_reg .x19 (by decide)).trans hx19) hs0_x20
    ((hs0_reg .x22 (by decide)).trans hx22) ((hs0_reg .x29 (by decide)).trans hx29)
    ((hs0_reg .x31 (by decide)).trans hx31) (fun i hi => (hs0_mem _).trans (hidx i hi))
  intro s1; dsimp only; intro ⟨hs1_pc, hs1_20, hs1_22, hs1_29, hs1_31, hs1_reg, hs1_idx, hs1_mem⟩
  simp only [↓reduceIte] at hs1_29 hs1_31
  have hs1_reg0 : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x20, .x22, .x29, .x31] → s1.getReg r = state.getReg r := fun r hr =>
    (hs1_reg r hr).trans (hs0_reg r (fun h => hr (by simp [h])))
  have hs1_mem0 : ∀ a, a < 2 ^ 64 → a < SCRATCH_IDX → s1.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hlt_a =>
    (hs1_mem a ha hlt_a).trans (hs0_mem _)
  -- l = 1
  set ml1 := mlBin + (sibs4At active0 0).length
  apply ck_c4_level_step active0 hsort hlt 1 (by decide) ml1 0
    (by change ml1 + 3 * (active4At active0 2).length + 8 < LENGTH; dsimp only [ml1]; omega)
    (by change 0 + 3 * (active4At active0 2).length + 8 < 1000; omega)
    s1 hs1_pc ((hs1_reg0 .x19 (by decide)).trans hx19) hs1_20 hs1_22 hs1_29 hs1_31 hs1_idx
  intro s2; dsimp only; intro ⟨hs2_pc, hs2_20, hs2_22, hs2_29, hs2_31, hs2_reg, hs2_idx, hs2_mem⟩
  simp only [Nat.one_ne_zero, ↓reduceIte] at hs2_29 hs2_31
  have hs2_reg0 : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x20, .x22, .x29, .x31] → s2.getReg r = state.getReg r := fun r hr => (hs2_reg r hr).trans (hs1_reg0 r hr)
  have hs2_mem0 : ∀ a, a < 2 ^ 64 → a < SCRATCH_IDX → s2.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hlt_a => (hs2_mem a ha hlt_a).trans (hs1_mem0 a ha hlt_a)
  -- l = 2
  set mh1 := 0 + (sibs4At active0 1).length
  apply ck_c4_level_step active0 hsort hlt 2 (by decide) ml1 mh1
    (by change ml1 + 3 * (active4At active0 3).length + 8 < LENGTH; dsimp only [ml1]; omega)
    (by change mh1 + 3 * (active4At active0 3).length + 8 < 1000; dsimp only [mh1]; omega)
    s2 hs2_pc ((hs2_reg0 .x19 (by decide)).trans hx19) hs2_20 hs2_22 hs2_29 hs2_31 hs2_idx
  intro s3; dsimp only; intro ⟨hs3_pc, hs3_20, hs3_22, hs3_29, hs3_31, hs3_reg, hs3_idx, hs3_mem⟩
  simp only [show ¬(2 = 0) by decide, ↓reduceIte] at hs3_29 hs3_31
  have hs3_reg0 : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x20, .x22, .x29, .x31] → s3.getReg r = state.getReg r := fun r hr => (hs3_reg r hr).trans (hs2_reg0 r hr)
  have hs3_mem0 : ∀ a, a < 2 ^ 64 → a < SCRATCH_IDX → s3.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hlt_a => (hs3_mem a ha hlt_a).trans (hs2_mem0 a ha hlt_a)
  -- l = 3
  set mh2 := mh1 + (sibs4At active0 2).length
  apply ck_c4_level_step active0 hsort hlt 3 (by decide) ml1 mh2
    (by change ml1 + 3 * (active4At active0 4).length + 8 < LENGTH; dsimp only [ml1]; omega)
    (by change mh2 + 3 * (active4At active0 4).length + 8 < 1000; dsimp only [mh2, mh1]; omega)
    s3 hs3_pc ((hs3_reg0 .x19 (by decide)).trans hx19) hs3_20 hs3_22 hs3_29 hs3_31 hs3_idx
  intro s4; dsimp only; intro ⟨hs4_pc, hs4_20, _hs4_22, hs4_29, hs4_31, hs4_reg, _hs4_idx, hs4_mem⟩
  simp only [show ¬(3 = 0) by decide, ↓reduceIte] at hs4_29 hs4_31
  -- Exit loop: 579 (ADDI x6 x0 4), 580 (BGEU x20 x6 +132 -> 613)
  let s5 := execInstrBr s4 (.ADDI .x6 .x0 0x4#12)
  let s6 := execInstrBr s5 (.BGEU .x20 .x6 0x84#13)
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 580) := by simp only [s5, execInstrBr, setPC_pc, hs4_pc, pc_add_4]
  have hs5_x6 : s5.getReg .x6 = BitVec.ofNat 64 4 := by
    simp only [s5, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0,
      reduceCtorEq, ↓reduceIte, show signExtend12 0x4#12 = BitVec.ofNat 64 4 by decide, BitVec.zero_add]
  have hs5_reg : ∀ r, r ≠ .x6 → s5.getReg r = s4.getReg r := fun r hr =>
    getReg_execInstrBr_of_ne s4 _ r (by simpa [instrDestReg] using hr.symm)
  have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 613) := by
    have hult : BitVec.ult (BitVec.ofNat 64 4) (BitVec.ofNat 64 4) = false := ck_ult_of_ge (by decide) (by decide) le_rfl
    simp only [s6, execInstrBr, hs5_reg .x20 (by decide), hs4_20, hs5_x6, hs5_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
    rw [show signExtend13 0x84#13 = BitVec.ofNat 64 132 by decide, ck_ofNat_add]
  have hs6_reg : ∀ r, r ≠ .x6 → s6.getReg r = s4.getReg r := fun r hr =>
    (getReg_execInstrBr_of_ne s5 _ r (by simp [instrDestReg])).trans (hs5_reg r hr)
  have hs6_mem : ∀ a, s6.getMem a = s4.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write s5 _ a rfl).trans (getMem_execInstrBr_of_no_write s4 _ a rfl)
  have hmh_eq : mh2 + (sibs4At active0 3).length = mHigh active0 := by
    dsimp only [mh2, mh1, mHigh]
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [show (4 - 1 : Nat) = 3 by decide, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.zero_add]
  apply checkReach_single (.ADDI .x6 .x0 0x4#12) (by decide) h579_dec (by simp) s4 hs4_pc rfl
  apply checkReach_single (.BGEU .x20 .x6 0x84#13) (by decide) ckd_580 (by simp) s5 hs5_pc rfl
  exact hcont s6 hs6_pc ((hs6_reg .x29 (by decide)).trans hs4_29)
    (by rw [hs6_reg .x31 (by decide), hs4_31, hmh_eq])
    (fun r hr => (hs6_reg r (fun h => hr (by simp [h]))).trans ((hs4_reg r hr).trans (hs3_reg0 r hr)))
    (fun a ha hlt_a => (hs6_mem _).trans ((hs4_mem a ha hlt_a).trans (hs3_mem0 a ha hlt_a)))

/-! ### Phase 2d: Outer 16-Level Binary Count + `h`-Hook + 4-Ary Cap Count (`28..60` + `570..612` → `613`) -/

private theorem ck_sum_range_1 (active0 : List Nat) :
    ∑ d ∈ Finset.range 1, (sibsAt active0 d).length = mLow0 active0 := by
  simp [mLow0]

private theorem ck_sum_range_12 (active0 : List Nat) :
    ∑ d ∈ Finset.range 12, (sibsAt active0 d).length = mLow0 active0 + mLow5 active0 := by
  simp only [mLow0, mLow5, Finset.sum_Ico_eq_sum_range]
  simp only [show (12 - 1 : Nat) = 11 by decide, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd]
  omega

private theorem ck_sum_range_16_add_s0 (active0 : List Nat) :
    (∑ d ∈ Finset.range CAP_START, (sibsAt active0 d).length) + (sibs4At active0 0).length = mLow active0 := by
  have hC : CAP_START = 16 := rfl
  unfold mLow mLow0 mLow5 mLow6
  rw [hC, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  simp only [show (12 - 1 : Nat) = 11 by decide, show (16 - 12 : Nat) = 4 by decide,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd]
  omega

theorem ck_phase2_outer_count {b c : Nat} (active0 : List Nat)
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (hrem h : Nat) (hsum : h + hrem = CAP_START)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 28))
    (hx8 : 1 ≤ h → state.getReg .x8 = BitVec.ofNat 64 (mLow0 active0))
    (hx28 : 12 ≤ h → state.getReg .x28 = BitVec.ofNat 64 (mLow0 active0 + mLow5 active0))
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 h)
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 (activeAt active0 h).length)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 (∑ d ∈ Finset.range h, (sibsAt active0 d).length))
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 0)
    (hidx : ∀ i (hi : i < (activeAt active0 h).length),
      state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (activeAt active0 h)[i])
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 613) →
      s'.getReg .x8 = BitVec.ofNat 64 (mLow0 active0) →
      s'.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX →
      s'.getReg .x28 = BitVec.ofNat 64 (mLow0 active0 + mLow5 active0) →
      s'.getReg .x29 = BitVec.ofNat 64 (mLow active0) →
      s'.getReg .x31 = BitVec.ofNat 64 (mHigh active0) →
      (∀ r, r ∉ [.x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20, .x22, .x28, .x29, .x31] →
        s'.getReg r = state.getReg r) →
      (∀ a, a < 2 ^ 64 → a < SCRATCH_IDX → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' comp c) :
    CheckReach (23 * (∑ d ∈ Finset.range hrem, 2 ^ (DEPTH - (h + d))) + 14 * hrem + 5137 + b) state comp c := by
  have hL := ck_len_eq; have hD := ck_depth_eq; have hC := ck_cap_eq
  have hbounds := octopus_universal_bounds hsort hlt
  induction hrem generalizing h state with
  | zero =>
    have hh_eq : h = CAP_START := by omega
    subst hh_eq
    have hbin_cap : ∑ d ∈ Finset.range CAP_START, (sibsAt active0 d).length ≤ LENGTH - 256 := by
      have hle : ∑ d ∈ Finset.range CAP_START, (sibsAt active0 d).length ≤
          ∑ d ∈ Finset.range CAP_START, 2 ^ (DEPTH - d - 1) := by
        apply Finset.sum_le_sum; intro d hd
        have hd' : d < CAP_START := Finset.mem_range.mp hd
        have heu := octopusStep_euler (activeAt active0 d)
        have hn1 := activeAt_length_le_pow hsort hlt (d + 1) (by omega)
        have hmo := octopusStep_length_le (activeAt active0 d)
        change (sibsAt active0 d).length + (activeAt active0 d).length = 2 * (activeAt active0 (d + 1)).length at heu
        change (activeAt active0 (d + 1)).length ≤ (activeAt active0 d).length at hmo
        have : DEPTH - (d + 1) = DEPTH - d - 1 := by omega
        rw [← this]; omega
      have hval : ∑ d ∈ Finset.range CAP_START, 2 ^ (DEPTH - d - 1) ≤ LENGTH - 256 := by
        rw [hC, hD, hL]
        have hsum_pow : ∀ n ≤ 16, ∑ d ∈ Finset.range n, 2 ^ (24 - d - 1) + 2 ^ (24 - n) = 2 ^ 24 := by
          intro n hn; induction n with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ]
            have hpow : 2 ^ (24 - m) = 2 ^ (24 - m - 1) + 2 ^ (24 - (m + 1)) := by
              have he2 : 24 - m - 1 = 24 - (m + 1) := by omega
              have he : 24 - m = (24 - (m + 1)) + 1 := by omega
              rw [he2, he, Nat.pow_succ]; omega
            have := ih (by omega); omega
        have := hsum_pow 16 le_rfl; omega
      omega
    let s29 := execInstrBr state (.ADDI .x6 .x0 0x10#12)
    let sBr := execInstrBr s29 (.BGEU .x20 .x6 0x894#13)
    have h29_pc : s29.pc = BitVec.ofNat 64 (0x1000 + 4 * 29) := by simp only [s29, execInstrBr, setPC_pc, hpc, pc_add_4]
    have h29_x6 : s29.getReg .x6 = BitVec.ofNat 64 CAP_START := by
      simp only [s29, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0,
        reduceCtorEq, ↓reduceIte, show signExtend12 0x10#12 = BitVec.ofNat 64 CAP_START by decide, BitVec.zero_add]
    have h29_reg : ∀ r, r ≠ .x6 → s29.getReg r = state.getReg r := fun r hr =>
      getReg_execInstrBr_of_ne state _ r (by simpa [instrDestReg] using hr.symm)
    have h29_mem : ∀ a, s29.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 578) := by
      have hult : BitVec.ult (BitVec.ofNat 64 CAP_START) (BitVec.ofNat 64 CAP_START) = false := ck_ult_of_ge (by omega) (by omega) le_rfl
      simp only [sBr, execInstrBr, h29_reg .x20 (by decide), hx20, h29_x6, h29_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x894#13 = BitVec.ofNat 64 2196 by decide, ck_ofNat_add]
    have hBr_reg : ∀ r, r ≠ .x6 → sBr.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne s29 _ r (by simp [instrDestReg])).trans (h29_reg r hr)
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s29 _ a rfl).trans (h29_mem a)
    simp only [Finset.range_zero, Finset.sum_empty, Nat.mul_zero, Nat.zero_add]
    rw [show 5137 + b = 1 + (1 + (5135 + b)) by omega]
    apply checkReach_single (.ADDI .x6 .x0 0x10#12) (by decide) cdm_28 (by simp) state hpc rfl
    apply checkReach_single (.BGEU .x20 .x6 0x894#13) (by decide) cdm_29 (by simp) s29 h29_pc rfl
    apply ck_cap4_cnt active0 hsort hlt (∑ d ∈ Finset.range CAP_START, (sibsAt active0 d).length) hbin_cap
      sBr hBr_pc ((hBr_reg .x19 (by decide)).trans hx19) ((hBr_reg .x22 (by decide)).trans hx22)
      ((hBr_reg .x29 (by decide)).trans hx29) ((hBr_reg .x31 (by decide)).trans hx31)
      (fun i hi => (hBr_mem _).trans (hidx i hi))
    intro s' hpc' h29' h31' hreg' hmem'
    exact hcont s' hpc'
      ((hreg' .x8 (by decide)).trans ((hBr_reg .x8 (by decide)).trans (hx8 (by omega))))
      ((hreg' .x19 (by decide)).trans ((hBr_reg .x19 (by decide)).trans hx19))
      ((hreg' .x28 (by decide)).trans ((hBr_reg .x28 (by decide)).trans (hx28 (by omega))))
      (by rw [h29', ck_sum_range_16_add_s0]) h31'
      (fun r hr => (hreg' r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
        (hBr_reg r (fun hm => hr (by simp [hm]))))
      (fun a ha hlt_a => (hmem' a ha hlt_a).trans (hBr_mem _))
  | succ hrem' ih =>
    have hh_lt : h < CAP_START := by omega
    have hact_le_pow : (activeAt active0 h).length ≤ 2 ^ (DEPTH - h) := activeAt_length_le_pow hsort hlt h (by omega)
    have hact_cur_lt : ∀ u ∈ activeAt active0 h, u < 2 ^ (DEPTH - h) := activeAt_lt hlt h (by omega)
    have hact_leL : (activeAt active0 h).length ≤ LENGTH := by
      have : 2 ^ (DEPTH - h) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
    have hsum_split : ∑ d ∈ Finset.range (hrem' + 1), 2 ^ (DEPTH - (h + d)) =
        2 ^ (DEPTH - h) + ∑ d ∈ Finset.range hrem', 2 ^ (DEPTH - (h + 1 + d)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [Nat.add_comm]
      congr 1; apply Finset.sum_congr rfl; intro d _
      rw [show h + (d + 1) = h + 1 + d by omega]
    have hml_le_total : (∑ d ∈ Finset.range h, (sibsAt active0 d).length) + (sibsAt active0 h).length ≤ mLow active0 := by
      rw [← Finset.sum_range_succ]
      have hsub : Finset.range (h + 1) ⊆ Finset.range CAP_START := Finset.range_mono (by omega)
      have hle1 := Finset.sum_le_sum_of_subset (f := fun d => (sibsAt active0 d).length) hsub
      have h16 := ck_sum_range_16_add_s0 active0
      omega
    let s29 := execInstrBr state (.ADDI .x6 .x0 0x10#12)
    let sBr := execInstrBr s29 (.BGEU .x20 .x6 0x894#13)
    let sSt := checkBlk_30_31.foldl execInstrBr sBr
    have h29_pc : s29.pc = BitVec.ofNat 64 (0x1000 + 4 * 29) := by simp only [s29, execInstrBr, setPC_pc, hpc, pc_add_4]
    have h29_x6 : s29.getReg .x6 = BitVec.ofNat 64 CAP_START := by
      simp only [s29, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0,
        reduceCtorEq, ↓reduceIte, show signExtend12 0x10#12 = BitVec.ofNat 64 CAP_START by decide, BitVec.zero_add]
    have h29_reg : ∀ r, r ≠ .x6 → s29.getReg r = state.getReg r := fun r hr =>
      getReg_execInstrBr_of_ne state _ r (by simpa [instrDestReg] using hr.symm)
    have h29_mem : ∀ a, s29.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 30) := by
      have hult : BitVec.ult (BitVec.ofNat 64 h) (BitVec.ofNat 64 CAP_START) = true := ck_ult_of_lt (by omega) (by omega) hh_lt
      simp only [sBr, execInstrBr, h29_reg .x20 (by decide), hx20, h29_x6, h29_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hBr_reg : ∀ r, r ≠ .x6 → sBr.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne s29 _ r (by simp [instrDestReg])).trans (h29_reg r hr)
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s29 _ a rfl).trans (h29_mem a)
    have hSt_pc : sSt.pc = BitVec.ofNat 64 (0x1000 + 4 * 32) := by
      rw [pc_foldl_linear checkBlk_30_31 sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hSt_mem : ∀ a, sSt.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_30_31 sBr a (by decide) (by simp)).trans (hBr_mem a)
    have hSt_reg : ∀ r, r ∉ [.x6, .x10, .x11] → sSt.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved checkBlk_30_31 sBr r
        (reg_not_in_block checkBlk_30_31 [.x10, .x11] (by decide) r (fun hm => hr (by simp [hm])))).trans
        (hBr_reg r (fun hm => hr (by simp [hm])))
    have hSt_x10 : sSt.getReg .x10 = BitVec.ofNat 64 0 := by
      simp only [sSt, checkBlk_30_31, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide, BitVec.zero_add]; rfl
    have hSt_x11 : sSt.getReg .x11 = BitVec.ofNat 64 0 := by
      simp only [sSt, checkBlk_30_31, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide, BitVec.zero_add]; rfl
    refine checkReach_mono (b1 := 1 + (1 + (checkBlk_30_31.length + (23 * (activeAt active0 h).length + 1 +
      (checkBlk_58_59.length + (1 + (6 + (23 * (∑ d ∈ Finset.range hrem', 2 ^ (DEPTH - (h + 1 + d))) + 14 * hrem' + 5137 + b)))))))) ?_
      (by rw [hsum_split]; change 1 + (1 + (2 + (23 * (activeAt active0 h).length + 1 + (2 + (1 + (6 + _)))))) ≤ _; omega) le_rfl
    apply checkReach_single (.ADDI .x6 .x0 0x10#12) (by decide) cdm_28 (by simp) state hpc rfl
    apply checkReach_single (.BGEU .x20 .x6 0x894#13) (by decide) cdm_29 (by simp) s29 h29_pc rfl
    apply checkReach_linear checkBlk_30_31 cbm_30_31 (by decide) (by decide) sBr hBr_pc
      (fun i hi => by simp only [checkBlk_30_31, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_phase2_inner_count h hh_lt (activeAt active0 h) hact_cur_lt hact_leL
      (∑ d ∈ Finset.range h, (sibsAt active0 d).length) 0
      (by simp only [hh_lt, ↓reduceIte]; change _ + (sibsAt active0 h).length < _; exact lt_of_le_of_lt hml_le_total hbounds.1)
      (by simp only [hh_lt, ↓reduceIte]; decide)
      sSt hSt_pc hSt_x10 hSt_x11
      ((hSt_reg .x19 (by decide)).trans hx19) ((hSt_reg .x20 (by decide)).trans hx20)
      ((hSt_reg .x22 (by decide)).trans hx22) ((hSt_reg .x29 (by decide)).trans hx29)
      ((hSt_reg .x31 (by decide)).trans hx31)
      (fun i hi => (hSt_mem _).trans (hidx i hi))
    intro sIn; dsimp only; intro hIn_pc hIn_x11 hIn_x19 hIn_x20 hIn_x29 hIn_x31 hIn_reg hIn_idx hIn_mem
    simp only [hh_lt, ↓reduceIte] at hIn_x29 hIn_x31
    let sEnd := checkBlk_58_59.foldl execInstrBr sIn
    let sJ := execInstrBr sEnd (.JAL .x0 0x7f8#21)
    have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * 60) := by
      rw [pc_foldl_linear checkBlk_58_59 sIn (by decide), hIn_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 570) := by
      simp only [sJ, execInstrBr, setPC_pc, hEnd_pc]
      rw [show signExtend21 0x7f8#21 = BitVec.ofNat 64 2040 by decide, ck_ofNat_add]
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
    have hJ_x29 : sJ.getReg .x29 = BitVec.ofNat 64 (∑ d ∈ Finset.range (h + 1), (sibsAt active0 d).length) := by
      rw [hJ_reg .x29 (by decide), hIn_x29, Finset.sum_range_succ]; rfl
    apply checkReach_linear checkBlk_58_59 cbm_58_59 (by decide) (by decide) sIn hIn_pc
      (fun i hi => by simp only [checkBlk_58_59, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply checkReach_single (.JAL .x0 0x7f8#21) (by decide) cdm_60 (by simp) sEnd hEnd_pc rfl
    apply ck_h_hook (h + 1) (∑ d ∈ Finset.range (h + 1), (sibsAt active0 d).length) (by omega)
      sJ hJ_pc hJ_x20 hJ_x29
    intro sH hH_pc hH_x8_eq hH_x8_ne hH_x28_eq hH_x28_ne hH_reg hH_mem
    exact ih (h + 1) (by omega) sH hH_pc
      (fun h1 => by
        by_cases he : h + 1 = 1
        · rw [hH_x8_eq he, he, ck_sum_range_1]
        · rw [hH_x8_ne he, hJ_reg .x8 (by decide), hIn_reg .x8 (by decide), hSt_reg .x8 (by decide)]
          exact hx8 (by omega))
      (fun h12 => by
        by_cases he : h + 1 = 12
        · rw [hH_x28_eq he, he, ck_sum_range_12]
        · rw [hH_x28_ne he, hJ_reg .x28 (by decide), hIn_reg .x28 (by decide), hSt_reg .x28 (by decide)]
          exact hx28 (by omega))
      ((hH_reg .x19 (by decide)).trans ((hJ_reg .x19 (by decide)).trans hIn_x19))
      ((hH_reg .x20 (by decide)).trans hJ_x20)
      ((hH_reg .x22 (by decide)).trans hJ_x22)
      ((hH_reg .x29 (by decide)).trans hJ_x29)
      ((hH_reg .x31 (by decide)).trans ((hJ_reg .x31 (by decide)).trans hIn_x31))
      (fun i hi => (hH_mem _).trans ((hJ_mem _).trans (hIn_idx i hi)))
      (fun s' hpc' hx8' hx19' hx28' hx29' hx31' hreg' hmem' =>
        hcont s' hpc' hx8' hx19' hx28' hx29' hx31'
          (fun r hr => (hreg' r hr).trans ((hH_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
            ((hJ_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
              ((hIn_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
                (hSt_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm)))))))
          (fun a ha hlt_a => (hmem' a ha hlt_a).trans ((hH_mem _).trans ((hJ_mem _).trans ((hIn_mem a ha hlt_a).trans (hSt_mem _))))))

end CommitGolfCandidate
