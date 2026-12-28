import CommitGolfCandidate.FastCommit.Helpers

/-! Design Beta-Clean 298-word commit: single 73-word leaf loop body (`45..117`).
One iteration takes exactly `73` steps, `153` cycles, and `11` oracle calls (`2` perm + `9` comp),
computing `honestLeafFn oracle.compression oracle.permutation message salts u` into
`COMMIT_LEAF_BASE + 32 * u` while leaving all future message entries `v > u`, all previous leaf
slots `v < u`, all internal heap slots `t < LENGTH`, all salts, and `SCRATCH_IO` untouched. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp OracleSpec

attribute [local irreducible] CommitGolf.Artifact.commitCode CommitGolf.Artifact.commitData

/-! ### Negative-Offset Arithmetic & Reusable Store/Copy Fold Lemmas -/

private theorem fcL_se12_neg (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ 72) :
    signExtend12 (BitVec.ofNat 12 (4096 - k)) = BitVec.ofNat 64 (2 ^ 64 - k) := by
  have hneg : BitVec.ofNat 12 (4096 - k) = -(BitVec.ofNat 12 k) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_neg]; omega
  have hneg64 : BitVec.ofNat 64 (2 ^ 64 - k) = -(BitVec.ofNat 64 k) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_neg]; omega
  rw [hneg, hneg64, unfold_se12]
where
  unfold_se12 : signExtend12 (-(BitVec.ofNat 12 k)) = -(BitVec.ofNat 64 k) := by
    apply BitVec.eq_of_toInt_eq
    unfold signExtend12
    rw [BitVec.toInt_signExtend_of_le (by decide)]
    have h12 : (-(BitVec.ofNat 12 k)).toInt = -(k : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      simp only [show ¬ (2 * (2 ^ 12 - k) < 2 ^ 12) by omega, ↓reduceIte]; omega
    have h64 : (-(BitVec.ofNat 64 k)).toInt = -(k : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      simp only [show ¬ (2 * (2 ^ 64 - k) < 2 ^ 64) by omega, ↓reduceIte]; omega
    rw [h12, h64]

private theorem fcL_add_neg (base k : Nat) (hk : k ≤ base) (hlt : base < 2 ^ 64)
    (hk1 : 0 < k) (hk2 : k ≤ 72) :
    BitVec.ofNat 64 base + signExtend12 (BitVec.ofNat 12 (4096 - k)) = BitVec.ofNat 64 (base - k) := by
  rw [fcL_se12_neg k hk1 hk2, c_ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have hwrap : base + (2 ^ 64 - k) = 2 ^ 64 + (base - k) := by omega
  rw [hwrap, Nat.add_mod_left]

private theorem fcL_add_neg_imm (base : Nat) (imm : BitVec 12) (k : Nat)
    (himm : imm = BitVec.ofNat 12 (4096 - k))
    (hk : k ≤ base) (hlt : base < 2 ^ 64) (hk1 : 0 < k) (hk2 : k ≤ 72) :
    BitVec.ofNat 64 base + signExtend12 imm = BitVec.ofNat 64 (base - k) := by
  rw [himm]; exact fcL_add_neg base k hk hlt hk1 hk2

private theorem fcL_add_zero (x : Word) : x + 0 = x := BitVec.add_zero x
private theorem fcL_se13_neg288 : signExtend13 0x1ee0#13 = BitVec.ofNat 64 (2 ^ 64 - 288) := by
  apply BitVec.eq_of_toInt_eq; unfold signExtend13
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 7904 < 2 ^ 13),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 288 < 2 ^ 64),
    show ¬ (2 * 7904 < 2 ^ 13) by omega, show ¬ (2 * (2 ^ 64 - 288) < 2 ^ 64) by omega, ↓reduceIte]
  omega
private theorem fcL_pc_loopback : BitVec.ofNat 64 (0x1000 + 4 * 117) + BitVec.ofNat 64 (2 ^ 64 - 288) = fcPC 45 := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, fcPC]; omega
private theorem fcL_next_ne_end (u : Nat) (hlt : u + 1 < LENGTH) :
    BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * (u + 1)) ≠ BitVec.ofNat 64 FC_END :=
  bv64_ne_of_lt (by unfold COMMIT_MSG_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold FC_END COMMIT_MSG_BASE; omega) (by unfold FC_END COMMIT_MSG_BASE LENGTH LOG_LENGTH at *; omega)
private theorem fcL_next_eq_end (u : Nat) (hu : u < LENGTH) (hnlt : ¬ (u + 1 < LENGTH)) :
    COMMIT_MSG_BASE + 256 * (u + 1) = FC_END := by
  unfold FC_END COMMIT_MSG_BASE LENGTH LOG_LENGTH at *; omega
private theorem fcL_se12_56 : signExtend12 0x38#12 = BitVec.ofNat 64 56 := by decide
private theorem fcL_se12_88 : signExtend12 0x58#12 = BitVec.ofNat 64 88 := by decide
private theorem fcL_se12_96 : signExtend12 0x60#12 = BitVec.ofNat 64 96 := by decide
private theorem fcL_se12_104 : signExtend12 0x68#12 = BitVec.ofNat 64 104 := by decide
private theorem fcL_se12_112 : signExtend12 0x70#12 = BitVec.ofNat 64 112 := by decide
private theorem fcL_getReg_setMem (s : MachineState) (a v : Word) (r : Reg) : (s.setMem a v).getReg r = s.getReg r := rfl
private theorem fcL_add_pos (base k : Nat) (hk : k < 2048) :
    BitVec.ofNat 64 base + signExtend12 (BitVec.ofNat 12 k) = BitVec.ofNat 64 (base + k) := by
  rw [signExtend12_of_lt_2048 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c_ofNat_add]

/-- Generic fold over a list of `SD .x8 .x0 imm` zero-stores. -/
private theorem fcL_zero_stores (E : Nat) (entries : List (BitVec 12 × Nat)) (s : MachineState)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 E)
    (haddr : ∀ p ∈ entries, BitVec.ofNat 64 E + signExtend12 p.1 = BitVec.ofNat 64 p.2) :
    let s' := (entries.map fun p => Instr.SD .x8 .x0 p.1).foldl execInstrBr s
    (∀ r, s'.getReg r = s.getReg r) ∧
    (∀ p ∈ entries, s'.getMem (BitVec.ofNat 64 p.2) = 0#64) ∧
    (∀ a, (∀ p ∈ entries, a ≠ BitVec.ofNat 64 p.2) → s'.getMem a = s.getMem a) := by
  induction entries generalizing s with
  | nil => exact ⟨fun _ => rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
  | cons p rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    let s1 := execInstrBr s (.SD .x8 .x0 p.1)
    have h1_reg : ∀ r, s1.getReg r = s.getReg r := fun r => by
      simp [s1, execInstrBr, MachineState.getReg_setPC, fcL_getReg_setMem]
    have h1_eq : s1.getMem (BitVec.ofNat 64 p.2) = 0#64 := by
      simp only [s1, execInstrBr, MachineState.getMem_setPC, getReg_x0, hx8, haddr p (by simp),
        MachineState.getMem_setMem_eq]
    have h1_ne : ∀ a, a ≠ BitVec.ofNat 64 p.2 → s1.getMem a = s.getMem a := fun a ha => by
      simp only [s1, execInstrBr, MachineState.getMem_setPC, hx8, haddr p (by simp)]
      exact MachineState.getMem_setMem_ne ha
    obtain ⟨hr, hmem, hout⟩ := ih s1 ((h1_reg .x8).trans hx8) (fun q hq => haddr q (by simp [hq]))
    refine ⟨fun r => (hr r).trans (h1_reg r), ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hrest
      · by_cases hdup : ∃ q' ∈ rest, BitVec.ofNat 64 q.2 = BitVec.ofNat 64 q'.2
        · obtain ⟨q', hq', heq⟩ := hdup
          rw [heq]; exact hmem q' hq'
        · push_neg at hdup
          rw [hout _ hdup]; exact h1_eq
      · exact hmem q hrest
    · intro a ha
      rw [hout a (fun q hq => ha q (by simp [hq]))]
      exact h1_ne a (ha p (by simp))

/-- Generic fold over a list of `LD .x6 .x8 immR; SD .x8 .x6 immW` word copies. -/
private theorem fcL_copy_pairs (E : Nat) (pairs : List (BitVec 12 × BitVec 12 × Nat × Nat)) (s : MachineState)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 E)
    (hR : ∀ p ∈ pairs, BitVec.ofNat 64 E + signExtend12 p.1 = BitVec.ofNat 64 p.2.2.1)
    (hW : ∀ p ∈ pairs, BitVec.ofNat 64 E + signExtend12 p.2.1 = BitVec.ofNat 64 p.2.2.2)
    (hdisj : ∀ p ∈ pairs, ∀ q ∈ pairs, BitVec.ofNat 64 p.2.2.2 ≠ BitVec.ofNat 64 q.2.2.1)
    (hnodup : pairs.Pairwise (fun p q => BitVec.ofNat 64 p.2.2.2 ≠ BitVec.ofNat 64 q.2.2.2)) :
    let s' := (pairs.flatMap fun p => [Instr.LD .x6 .x8 p.1, .SD .x8 .x6 p.2.1]).foldl execInstrBr s
    (∀ r, r ≠ .x6 → s'.getReg r = s.getReg r) ∧
    (∀ p ∈ pairs, s'.getMem (BitVec.ofNat 64 p.2.2.2) = s.getMem (BitVec.ofNat 64 p.2.2.1)) ∧
    (∀ a, (∀ p ∈ pairs, a ≠ BitVec.ofNat 64 p.2.2.2) → s'.getMem a = s.getMem a) := by
  induction pairs generalizing s with
  | nil => exact ⟨fun _ _ => rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hp_rest, hrest_nd⟩ := List.pairwise_cons.mp hnodup
    let s1 := execInstrBr (execInstrBr s (.LD .x6 .x8 p.1)) (.SD .x8 .x6 p.2.1)
    have h1_reg : ∀ r, r ≠ .x6 → s1.getReg r = s.getReg r := fun r hr => by
      simp only [s1, execInstrBr, MachineState.getReg_setPC, fcL_getReg_setMem, getReg_setReg_if, hr, ↓reduceIte]
    have h1_eq : s1.getMem (BitVec.ofNat 64 p.2.2.2) = s.getMem (BitVec.ofNat 64 p.2.2.1) := by
      simp only [s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getReg_setPC,
        getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx8, hR p (by simp), hW p (by simp),
        MachineState.getMem_setMem_eq]
    have h1_ne : ∀ a, a ≠ BitVec.ofNat 64 p.2.2.2 → s1.getMem a = s.getMem a := fun a ha => by
      simp only [s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getReg_setPC,
        getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx8, hW p (by simp)]
      exact MachineState.getMem_setMem_ne ha
    obtain ⟨hr, hmem, hout⟩ := ih s1 ((h1_reg .x8 (by decide)).trans hx8)
      (fun q hq => hR q (by simp [hq])) (fun q hq => hW q (by simp [hq]))
      (fun q1 hq1 q2 hq2 => hdisj q1 (by simp [hq1]) q2 (by simp [hq2])) hrest_nd
    refine ⟨fun r hr6 => (hr r hr6).trans (h1_reg r hr6), ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hrest
      · rw [hout _ (fun q' hq' => hp_rest q' hq'), h1_eq]
      · rw [hmem q hrest, h1_ne _ (Ne.symm (hdisj p (by simp) q (by simp [hrest])))]
    · intro a ha
      rw [hout a (fun q hq => ha q (by simp [hq]))]
      exact h1_ne a (ha p (by simp))

/-! ### Phase Steps of One Leaf Iteration (`45..117`) -/

private theorem fcL_p1_spec (oracle : Oracle) (entry : Entry) (u : Nat) (hu : u < LENGTH)
    (s : MachineState) (hpc : s.pc = fcPC 45) (hregs : LeafRegs s u)
    (hmsg : ∀ w < 32, s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w)) = wordOfEntry entry w) :
    let E := COMMIT_MSG_BASE + 256 * u
    ∃ s1, CommitSeg oracle 13 13 0 s s1 ∧ s1.pc = fcPC 58 ∧
      PermABI s1 ∧
      s1.getReg .x10 = BitVec.ofNat 64 (E - 72) ∧
      s1.getReg .x12 = BitVec.ofNat 64 (E - 72) ∧
      (∀ r, r ∉ [.x10, .x11, .x12, .x13] → s1.getReg r = s.getReg r) ∧
      readBuffer s1 (E - 72) 200 = leafPermIn0 entry ∧
      (∀ addr, (∀ k < 9, addr ≠ BitVec.ofNat 64 (E - 72 + 8 * k)) → s1.getMem addr = s.getMem addr) := by
  set E := COMMIT_MSG_BASE + 256 * u
  have hE_lo : 72 ≤ E := by unfold E COMMIT_MSG_BASE; omega
  have hE_hi : E + 256 ≤ MEMORY_BYTES := by unfold E COMMIT_MSG_BASE LENGTH LOG_LENGTH MEMORY_BYTES at *; omega
  have hE_lt : E + 256 < 2 ^ 64 := by unfold MEMORY_BYTES at hE_hi; omega
  have hE_al : E % 8 = 0 := by unfold E COMMIT_MSG_BASE; omega
  obtain ⟨hconst, hx8, _, _, _⟩ := hregs
  have hneg : ∀ (imm : BitVec 12) (k : Nat), imm = BitVec.ofNat 12 (4096 - k) → 0 < k → k ≤ 72 →
      BitVec.ofNat 64 E + signExtend12 imm = BitVec.ofNat 64 (E - k) :=
    fun imm k hi hk1 hk2 => fcL_add_neg_imm E imm k hi (by omega) (by omega) hk1 hk2
  have hval : ∀ (i : Nat) (hi : i < fcB_leaf_p1.length),
      memoryArgumentsValid ((fcB_leaf_p1.take i).foldl execInstrBr s) fcB_leaf_p1[i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [fcB_leaf_p1, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by rw [hx8, hneg _ 72 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hneg _ 64 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hneg _ 56 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hneg _ 48 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hneg _ 40 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hneg _ 32 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hneg _ 24 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hneg _ 16 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hneg 0xff8#12 8 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    all_goals (intro st; rfl)
  obtain ⟨s1, seg1, hs1, hpc1⟩ := CommitSeg.linear' oracle fcB_leaf_p1 fc_bm_leaf_p1 (by decide) (by decide) s hpc hval
  have hs1_reg : ∀ r, r ∉ [Reg.x10, .x11, .x12, .x13] → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1]; exact foldl_execInstrBr_getReg_preserved fcB_leaf_p1 s r (reg_not_in_block fcB_leaf_p1 _ (by decide) r hr)
  -- Split fcB_leaf_p1 = 8 zero-stores ++ [SD x8 x1 -8] ++ 4 ADDIs
  let zList : List (BitVec 12 × Nat) :=
    [(0xfb8#12, E - 72), (0xfc0#12, E - 64), (0xfc8#12, E - 56), (0xfd0#12, E - 48),
     (0xfd8#12, E - 40), (0xfe0#12, E - 32), (0xfe8#12, E - 24), (0xff0#12, E - 16)]
  let bTail : List Instr := [.ADDI .x10 .x8 0xfb8#12, .ADDI .x12 .x8 0xfb8#12, .ADDI .x11 .x2 0#12, .ADDI .x13 .x1 0#12]
  have hsplit : fcB_leaf_p1 = (zList.map fun p => Instr.SD .x8 .x0 p.1) ++ (Instr.SD .x8 .x1 0xff8#12 :: bTail) := rfl
  let sZ := (zList.map fun p => Instr.SD .x8 .x0 p.1).foldl execInstrBr s
  let sT := execInstrBr sZ (.SD .x8 .x1 0xff8#12)
  have hs1_eq : s1 = bTail.foldl execInstrBr sT := by
    rw [hs1, hsplit, List.foldl_append, List.foldl_cons]
  obtain ⟨hz_reg, hz_mem, hz_out⟩ := fcL_zero_stores E zList s hx8 (by
    intro p hp; simp only [zList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hneg _ 72 rfl (by decide) (by decide)
    · exact hneg _ 64 rfl (by decide) (by decide)
    · exact hneg _ 56 rfl (by decide) (by decide)
    · exact hneg _ 48 rfl (by decide) (by decide)
    · exact hneg _ 40 rfl (by decide) (by decide)
    · exact hneg _ 32 rfl (by decide) (by decide)
    · exact hneg _ 24 rfl (by decide) (by decide)
    · exact hneg _ 16 rfl (by decide) (by decide))
  have hsT_reg : ∀ r, sT.getReg r = s.getReg r := fun r => by
    dsimp only [sT, execInstrBr]; rw [MachineState.getReg_setPC, fcL_getReg_setMem]; exact hz_reg r
  have hsT_eq : sT.getMem (BitVec.ofNat 64 (E - 8)) = 1#64 := by
    dsimp only [sT, execInstrBr]; rw [MachineState.getMem_setPC, hz_reg .x8, hz_reg .x1, hx8, hconst.2.2.2.2.2.1,
      hneg 0xff8#12 8 rfl (by decide) (by decide), MachineState.getMem_setMem_eq]
  have hsT_ne : ∀ a, a ≠ BitVec.ofNat 64 (E - 8) → sT.getMem a = sZ.getMem a := fun a ha => by
    dsimp only [sT, execInstrBr]; rw [MachineState.getMem_setPC, hz_reg .x8, hx8, hneg 0xff8#12 8 rfl (by decide) (by decide)]
    exact MachineState.getMem_setMem_ne ha
  have hs1_mem_eq : ∀ a, s1.getMem a = sT.getMem a := fun a => by
    rw [hs1_eq]
    exact foldl_execInstrBr_getMem_outside_sd .x0 [] bTail sT a (by decide) (by simp)
  have hs1_out : ∀ addr, (∀ k < 9, addr ≠ BitVec.ofNat 64 (E - 72 + 8 * k)) → s1.getMem addr = s.getMem addr := by
    intro addr hout
    rw [hs1_mem_eq, hsT_ne addr (by simpa only [show E - 72 + 8 * 8 = E - 8 by omega] using hout 8 (by decide))]
    apply hz_out
    intro p hp
    simp only [zList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [show E - 72 + 8 * 0 = E - 72 by omega] using hout 0 (by decide)
    · simpa only [show E - 72 + 8 * 1 = E - 64 by omega] using hout 1 (by decide)
    · simpa only [show E - 72 + 8 * 2 = E - 56 by omega] using hout 2 (by decide)
    · simpa only [show E - 72 + 8 * 3 = E - 48 by omega] using hout 3 (by decide)
    · simpa only [show E - 72 + 8 * 4 = E - 40 by omega] using hout 4 (by decide)
    · simpa only [show E - 72 + 8 * 5 = E - 32 by omega] using hout 5 (by decide)
    · simpa only [show E - 72 + 8 * 6 = E - 24 by omega] using hout 6 (by decide)
    · simpa only [show E - 72 + 8 * 7 = E - 16 by omega] using hout 7 (by decide)
  have hs1_rb : readBuffer s1 (E - 72) 200 = leafPermIn0 entry := by
    apply readBuffer_200_eq_of_words s1 (E - 72) (by omega) (leafPermIn0 entry)
    intro j hj
    rw [wordOf1600_leafPermIn0 entry j hj]
    by_cases h8 : j < 8
    · simp only [h8, ↓reduceIte]
      rw [hs1_mem_eq, hsT_ne _ (bv64_ne_of_lt (by omega) (by omega) (by omega))]
      interval_cases j
      · exact hz_mem (0xfb8#12, E - 72) (by simp [zList])
      · simpa only [show E - 72 + 8 * 1 = E - 64 by omega] using hz_mem (0xfc0#12, E - 64) (by simp [zList])
      · simpa only [show E - 72 + 8 * 2 = E - 56 by omega] using hz_mem (0xfc8#12, E - 56) (by simp [zList])
      · simpa only [show E - 72 + 8 * 3 = E - 48 by omega] using hz_mem (0xfd0#12, E - 48) (by simp [zList])
      · simpa only [show E - 72 + 8 * 4 = E - 40 by omega] using hz_mem (0xfd8#12, E - 40) (by simp [zList])
      · simpa only [show E - 72 + 8 * 5 = E - 32 by omega] using hz_mem (0xfe0#12, E - 32) (by simp [zList])
      · simpa only [show E - 72 + 8 * 6 = E - 24 by omega] using hz_mem (0xfe8#12, E - 24) (by simp [zList])
      · simpa only [show E - 72 + 8 * 7 = E - 16 by omega] using hz_mem (0xff0#12, E - 16) (by simp [zList])
    · by_cases heq8 : j = 8
      · subst heq8
        simp only [show ¬ (8 < 8) by decide, ↓reduceIte]
        rw [hs1_mem_eq, show E - 72 + 8 * 8 = E - 8 by omega, hsT_eq]
      · simp only [h8, heq8, ↓reduceIte]
        rw [hs1_out _ (fun k hk => bv64_ne_of_lt (by omega) (by omega) (by omega))]
        rw [show E - 72 + 8 * j = E + 8 * (j - 9) by omega]
        exact hmsg (j - 9) (by omega)
  refine ⟨s1, seg1.cast rfl rfl rfl, by rw [hpc1]; rfl, ?_, ?_, ?_, hs1_reg, hs1_rb, hs1_out⟩
  · refine ⟨(hs1_reg .x5 (by decide)).trans hconst.1, ?_, ?_⟩
    · rw [hs1_eq]; simp only [bTail, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hsT_reg .x2, hconst.2.2.2.2.2.2.1, c_se12_0, fcL_add_zero]; rfl
    · rw [hs1_eq]; simp only [bTail, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hsT_reg .x1, hconst.2.2.2.2.2.1, c_se12_0, fcL_add_zero]; rfl
  · rw [hs1_eq]; simp only [bTail, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hsT_reg .x8, hx8]
    exact hneg 0xfb8#12 72 rfl (by decide) (by decide)
  · rw [hs1_eq]; simp only [bTail, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hsT_reg .x8, hx8]
    exact hneg 0xfb8#12 72 rfl (by decide) (by decide)

private theorem fcL_cp_spec (oracle : Oracle) (entry : Entry) (p1 : PermState) (u : Nat) (hu : u < LENGTH)
    (s2 : MachineState) (hpc : s2.pc = fcPC 59)
    (hx8 : s2.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u))
    (hp1 : ∀ k < 9, s2.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u - 72 + 8 * k)) = wordOf1600 p1 k)
    (hhi : ∀ w, 16 ≤ w → w < 32 →
      s2.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w)) = wordOfEntry entry w) :
    let E := COMMIT_MSG_BASE + 256 * u
    ∃ s3, CommitSeg oracle 20 20 0 s2 s3 ∧ s3.pc = fcPC 79 ∧
      s3.getReg .x10 = BitVec.ofNat 64 (E + 56) ∧
      s3.getReg .x12 = BitVec.ofNat 64 (E + 56) ∧
      (∀ r, r ∉ [.x6, .x10, .x12] → s3.getReg r = s2.getReg r) ∧
      readBuffer s3 (E + 56) 200 = leafPermIn1 p1 entry ∧
      (∀ addr, (∀ k < 9, addr ≠ BitVec.ofNat 64 (E + 56 + 8 * k)) → s3.getMem addr = s2.getMem addr) := by
  set E := COMMIT_MSG_BASE + 256 * u
  have hE_lo : 72 ≤ E := by unfold E COMMIT_MSG_BASE; omega
  have hE_hi : E + 256 ≤ MEMORY_BYTES := by unfold E COMMIT_MSG_BASE LENGTH LOG_LENGTH MEMORY_BYTES at *; omega
  have hE_lt : E + 256 < 2 ^ 64 := by unfold MEMORY_BYTES at hE_hi; omega
  have hE_al : E % 8 = 0 := by unfold E COMMIT_MSG_BASE; omega
  have hneg : ∀ (imm : BitVec 12) (k : Nat), imm = BitVec.ofNat 12 (4096 - k) → 0 < k → k ≤ 72 →
      BitVec.ofNat 64 E + signExtend12 imm = BitVec.ofNat 64 (E - k) :=
    fun imm k hi hk1 hk2 => fcL_add_neg_imm E imm k hi (by omega) (by omega) hk1 hk2
  have hpos : ∀ (k : Nat), k < 2048 → BitVec.ofNat 64 E + signExtend12 (BitVec.ofNat 12 k) = BitVec.ofNat 64 (E + k) :=
    fun k hk => fcL_add_pos E k hk
  have hval : ∀ (i : Nat) (hi : i < fcB_leaf_cp.length),
      memoryArgumentsValid ((fcB_leaf_cp.take i).foldl execInstrBr s2) fcB_leaf_cp[i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [fcB_leaf_cp, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by rw [hx8, hneg _ 72 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hpos 56 (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hneg _ 64 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hpos 64 (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hneg _ 56 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hpos 72 (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hneg _ 48 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hpos 80 (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hneg _ 40 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hpos 88 (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hneg _ 32 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hpos 96 (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hneg _ 24 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hpos 104 (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hneg _ 16 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hpos 112 (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hneg 0xff8#12 8 rfl (by decide) (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [hx8, hpos 120 (by decide)]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    all_goals (intro st; rfl)
  obtain ⟨s3, seg3, hs3, hpc3⟩ := CommitSeg.linear' oracle fcB_leaf_cp fc_bm_leaf_cp (by decide) (by decide) s2 hpc hval
  let pairs : List (BitVec 12 × BitVec 12 × Nat × Nat) :=
    [(0xfb8#12, 0x38#12, E - 72, E + 56), (0xfc0#12, 0x40#12, E - 64, E + 64),
     (0xfc8#12, 0x48#12, E - 56, E + 72), (0xfd0#12, 0x50#12, E - 48, E + 80),
     (0xfd8#12, 0x58#12, E - 40, E + 88), (0xfe0#12, 0x60#12, E - 32, E + 96),
     (0xfe8#12, 0x68#12, E - 24, E + 104), (0xff0#12, 0x70#12, E - 16, E + 112),
     (0xff8#12, 0x78#12, E - 8, E + 120)]
  let bTail : List Instr := [.ADDI .x10 .x8 0x38#12, .ADDI .x12 .x8 0x38#12]
  have hsplit : fcB_leaf_cp = (pairs.flatMap fun p => [Instr.LD .x6 .x8 p.1, .SD .x8 .x6 p.2.1]) ++ bTail := rfl
  let sC := (pairs.flatMap fun p => [Instr.LD .x6 .x8 p.1, .SD .x8 .x6 p.2.1]).foldl execInstrBr s2
  have hs3_eq : s3 = bTail.foldl execInstrBr sC := by rw [hs3, hsplit, List.foldl_append]
  have hp_in_r : ∀ p ∈ pairs, E - 72 ≤ p.2.2.1 ∧ p.2.2.1 < E := by
    intro p hp; simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  have hp_in_w : ∀ p ∈ pairs, E + 56 ≤ p.2.2.2 ∧ p.2.2.2 ≤ E + 120 := by
    intro p hp; simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  obtain ⟨hc_reg, hc_mem, hc_out⟩ := fcL_copy_pairs E pairs s2 hx8
    (by intro p hp; simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hneg _ 72 rfl (by decide) (by decide)
        · exact hneg _ 64 rfl (by decide) (by decide)
        · exact hneg _ 56 rfl (by decide) (by decide)
        · exact hneg _ 48 rfl (by decide) (by decide)
        · exact hneg _ 40 rfl (by decide) (by decide)
        · exact hneg _ 32 rfl (by decide) (by decide)
        · exact hneg _ 24 rfl (by decide) (by decide)
        · exact hneg _ 16 rfl (by decide) (by decide)
        · exact hneg 0xff8#12 8 rfl (by decide) (by decide))
    (by intro p hp; simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hpos 56 (by decide)
        · exact hpos 64 (by decide)
        · exact hpos 72 (by decide)
        · exact hpos 80 (by decide)
        · exact hpos 88 (by decide)
        · exact hpos 96 (by decide)
        · exact hpos 104 (by decide)
        · exact hpos 112 (by decide)
        · exact hpos 120 (by decide))
    (fun p hp q hq => by
      have h1 := hp_in_w p hp; have h2 := hp_in_r q hq
      exact bv64_ne_of_lt (by omega) (by omega) (by omega))
    (by simp only [pairs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
        repeat (first | constructor | (intro _ h; exact False.elim h) | exact bv64_ne_of_lt (by omega) (by omega) (by omega)))
  have hs3_mem : ∀ a, s3.getMem a = sC.getMem a := fun a => by
    rw [hs3_eq]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] bTail sC a (by decide) (by simp)
  have hs3_reg : ∀ r, r ∉ [Reg.x6, .x10, .x12] → s3.getReg r = s2.getReg r := fun r hr => by
    rw [hs3]; exact foldl_execInstrBr_getReg_preserved fcB_leaf_cp s2 r (reg_not_in_block fcB_leaf_cp _ (by decide) r hr)
  have hs3_out : ∀ addr, (∀ k < 9, addr ≠ BitVec.ofNat 64 (E + 56 + 8 * k)) → s3.getMem addr = s2.getMem addr := by
    intro addr hout
    rw [hs3_mem]; apply hc_out
    intro p hp; simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [show E + 56 + 8 * 0 = E + 56 by omega] using hout 0 (by decide)
    · simpa only [show E + 56 + 8 * 1 = E + 64 by omega] using hout 1 (by decide)
    · simpa only [show E + 56 + 8 * 2 = E + 72 by omega] using hout 2 (by decide)
    · simpa only [show E + 56 + 8 * 3 = E + 80 by omega] using hout 3 (by decide)
    · simpa only [show E + 56 + 8 * 4 = E + 88 by omega] using hout 4 (by decide)
    · simpa only [show E + 56 + 8 * 5 = E + 96 by omega] using hout 5 (by decide)
    · simpa only [show E + 56 + 8 * 6 = E + 104 by omega] using hout 6 (by decide)
    · simpa only [show E + 56 + 8 * 7 = E + 112 by omega] using hout 7 (by decide)
    · simpa only [show E + 56 + 8 * 8 = E + 120 by omega] using hout 8 (by decide)
  have hs3_rb : readBuffer s3 (E + 56) 200 = leafPermIn1 p1 entry := by
    apply readBuffer_200_eq_of_words s3 (E + 56) (by omega) (leafPermIn1 p1 entry)
    intro j hj
    rw [wordOf1600_leafPermIn1 p1 entry j hj]
    by_cases h9 : j < 9
    · simp only [h9, ↓reduceIte]
      rw [hs3_mem]
      interval_cases j
      · rw [show E + 56 + 8 * 0 = E + 56 by omega]; exact (hc_mem (0xfb8#12, 0x38#12, E - 72, E + 56) (by simp [pairs])).trans (by simpa only [show E - 72 + 8 * 0 = E - 72 by omega] using hp1 0 (by decide))
      · rw [show E + 56 + 8 * 1 = E + 64 by omega]; exact (hc_mem (0xfc0#12, 0x40#12, E - 64, E + 64) (by simp [pairs])).trans (by simpa only [show E - 72 + 8 * 1 = E - 64 by omega] using hp1 1 (by decide))
      · rw [show E + 56 + 8 * 2 = E + 72 by omega]; exact (hc_mem (0xfc8#12, 0x48#12, E - 56, E + 72) (by simp [pairs])).trans (by simpa only [show E - 72 + 8 * 2 = E - 56 by omega] using hp1 2 (by decide))
      · rw [show E + 56 + 8 * 3 = E + 80 by omega]; exact (hc_mem (0xfd0#12, 0x50#12, E - 48, E + 80) (by simp [pairs])).trans (by simpa only [show E - 72 + 8 * 3 = E - 48 by omega] using hp1 3 (by decide))
      · rw [show E + 56 + 8 * 4 = E + 88 by omega]; exact (hc_mem (0xfd8#12, 0x58#12, E - 40, E + 88) (by simp [pairs])).trans (by simpa only [show E - 72 + 8 * 4 = E - 40 by omega] using hp1 4 (by decide))
      · rw [show E + 56 + 8 * 5 = E + 96 by omega]; exact (hc_mem (0xfe0#12, 0x60#12, E - 32, E + 96) (by simp [pairs])).trans (by simpa only [show E - 72 + 8 * 5 = E - 32 by omega] using hp1 5 (by decide))
      · rw [show E + 56 + 8 * 6 = E + 104 by omega]; exact (hc_mem (0xfe8#12, 0x68#12, E - 24, E + 104) (by simp [pairs])).trans (by simpa only [show E - 72 + 8 * 6 = E - 24 by omega] using hp1 6 (by decide))
      · rw [show E + 56 + 8 * 7 = E + 112 by omega]; exact (hc_mem (0xff0#12, 0x70#12, E - 16, E + 112) (by simp [pairs])).trans (by simpa only [show E - 72 + 8 * 7 = E - 16 by omega] using hp1 7 (by decide))
      · rw [show E + 56 + 8 * 8 = E + 120 by omega]; exact (hc_mem (0xff8#12, 0x78#12, E - 8, E + 120) (by simp [pairs])).trans (by simpa only [show E - 72 + 8 * 8 = E - 8 by omega] using hp1 8 (by decide))
    · simp only [h9, ↓reduceIte]
      rw [hs3_out _ (fun k hk => bv64_ne_of_lt (by omega) (by omega) (by omega))]
      rw [show E + 56 + 8 * j = E + 8 * (16 + (j - 9)) by omega]
      exact hhi (16 + (j - 9)) (by omega) (by omega)
  refine ⟨s3, seg3.cast rfl rfl rfl, by rw [hpc3]; rfl, ?_, ?_, hs3_reg, hs3_rb, hs3_out⟩
  · have hsC8 : sC.getReg .x8 = BitVec.ofNat 64 E := (hc_reg .x8 (by decide)).trans hx8
    rw [hs3_eq]; simp only [bTail, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hsC8, fcL_se12_56, c_ofNat_add]
  · have hsC8 : sC.getReg .x8 = BitVec.ofNat 64 E := (hc_reg .x8 (by decide)).trans hx8
    rw [hs3_eq]; simp only [bTail, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hsC8, fcL_se12_56, c_ofNat_add]

/-! ### Complete Single Leaf Iteration (`45..117`: `73` steps, `153` cycles, `11` calls) -/

/-- One in-place leaf hardening step (`SB x8 tagReg 119` + `ECALL` compress `(E+56) → (E+56)`). -/
private theorem fcL_hstep (oracle : Oracle) (idx : Nat) (hi : idx + 2 ≤ 298) (tagReg : Reg)
    (htag_ne : tagReg ≠ .x0)
    (hbm : BlockMatches CommitGolf.Artifact.commitCode idx [.SB .x8 tagReg 0x77#12])
    (hec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨idx + 1, by omega⟩) = some (.base .ECALL))
    (s : MachineState) (hpc : s.pc = fcPC idx) (habi : FastABI s)
    (E : Nat) (hE : E % 8 = 0 ∧ E + 256 ≤ MEMORY_BYTES)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 E)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (E + 56))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (E + 56))
    (tag : Nat) (htag : tag < 256) (htr : s.getReg tagReg = BitVec.ofNat 64 tag)
    (y : Digest) (hy : ∀ j < 4, s.getMem (BitVec.ofNat 64 (E + 56 + 8 * j)) = wordOf256 y j)
    (hZ : ZeroUpper s (E + 56)) :
    ∃ s', CommitSeg oracle 2 9 1 s s' ∧ s'.pc = fcPC (idx + 2) ∧
      (∀ r, s'.getReg r = s.getReg r) ∧
      (∀ j < 4, s'.getMem (BitVec.ofNat 64 (E + 56 + 8 * j)) = wordOf256 (oracle.compression (hardenInput y (BitVec.ofNat 8 tag))) j) ∧
      ZeroUpper s' (E + 56) ∧
      (∀ a, (∀ j < 4, a ≠ BitVec.ofNat 64 (E + 56 + 8 * j)) → a ≠ BitVec.ofNat 64 (E + 112) → s'.getMem a = s.getMem a) := by
  have hElt : E + 256 < 2 ^ 64 := by unfold MEMORY_BYTES at hE; omega
  have hval : ∀ (i : Nat) (hi' : i < [Instr.SB .x8 tagReg 0x77#12].length),
      memoryArgumentsValid (([Instr.SB .x8 tagReg 0x77#12].take i).foldl execInstrBr s) [Instr.SB .x8 tagReg 0x77#12][i] = true := by
    intro i hi'; simp at hi'; subst hi'
    simp only [List.take, List.foldl_nil, List.getElem_cons_zero, memoryArgumentsValid, memAccess, hx8,
      show signExtend12 0x77#12 = BitVec.ofNat 64 119 by decide, c_ofNat_add]
    exact accessValid_1_of_lt (E + 119) (by omega)
  obtain ⟨s1, seg1, hs1, hpc1⟩ := CommitSeg.linear' oracle [.SB .x8 tagReg 0x77#12] hbm rfl (by simp; omega) s hpc hval
  have hsb := fc_execSB s .x8 tagReg 0x77#12 E 119 hx8 (by decide) (by omega)
  rw [show execInstrBr s (.SB .x8 tagReg 0x77#12) = s1 by rw [hs1]; rfl,
      show 8 * ((E + 119) / 8) = E + 112 by omega, show (E + 119) % 8 = 7 by omega, htr] at hsb
  obtain ⟨h1_112, h1_out, h1_reg, _⟩ := hsb
  have h1_tag : s1.getMem (BitVec.ofNat 64 (E + 56 + 56)) = BitVec.ofNat 64 tag <<< 56 := by
    rw [show E + 56 + 56 = E + 112 by omega, h1_112]
    exact fc_replaceByte7_tag _ tag htag (by simpa only [show E + 56 + 56 = E + 112 by omega] using hZ.2.2.2)
  have h1_rb : readBuffer s1 (E + 56) 64 = hardenInput y (BitVec.ofNat 8 tag) :=
    fc_readBuffer64_harden s1 (E + 56) (by omega) y tag htag
      (fun j hj => (h1_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega))).trans (hy j hj))
      ((h1_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega))).trans hZ.1)
      ((h1_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega))).trans hZ.2.1)
      ((h1_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega))).trans hZ.2.2.1)
      h1_tag
  have habi1 : FastABI s1 := ⟨(h1_reg .x5).trans habi.1, (h1_reg .x11).trans habi.2.1, (h1_reg .x13).trans habi.2.2⟩
  obtain ⟨s2, seg2, hpc2, h2_reg, h2_mem, h2_out⟩ := CommitSeg.compress oracle (by omega) hec s1 (by rw [hpc1]; rfl)
    habi1 (E + 56) (E + 56) ((h1_reg .x10).trans hx10) ((h1_reg .x12).trans hx12)
    (by omega) (by omega) (by omega) (by omega)
  rw [h1_rb] at h2_mem
  have hne4 : ∀ a, 32 ≤ a → a < 64 → ∀ j < 4, BitVec.ofNat 64 (E + 56 + a) ≠ BitVec.ofNat 64 (E + 56 + 8 * j) :=
    fun a _ _ j _ => bv64_ne_of_lt (by omega) (by omega) (by omega)
  refine ⟨s2, (seg1.trans seg2).cast (by simp) (by simp [blockCycles, instructionCycles]) (by decide),
    hpc2, fun r => (h2_reg r).trans (h1_reg r), h2_mem, ?_,
    fun a ha h112 => (h2_out a ha).trans (h1_out a h112)⟩
  refine ⟨(h2_out _ (hne4 32 (by decide) (by decide))).trans ((h1_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega))).trans hZ.1),
    (h2_out _ (hne4 40 (by decide) (by decide))).trans ((h1_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega))).trans hZ.2.1),
    (h2_out _ (hne4 48 (by decide) (by decide))).trans ((h1_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega))).trans hZ.2.2.1),
    ?_⟩
  rw [h2_out _ (hne4 56 (by decide) (by decide)), h1_tag]
  unfold Low56Zero; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]

theorem fc_leaf_iter_spec (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (u : Nat) (hu : u < LENGTH)
    (s : MachineState) (hpc : s.pc = fcPC 45) (hregs : LeafRegs s u)
    (hmsg : ∀ w < 32, s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w)) =
      wordOfEntry (message ⟨u, hu⟩) w)
    (hsalts : SaltsOK s salts) :
    let E := COMMIT_MSG_BASE + 256 * u
    let L := COMMIT_LEAF_BASE + 32 * u
    ∃ s', CommitSeg oracle 73 153 11 s s' ∧
      s'.pc = (if u + 1 < LENGTH then fcPC 45 else fcPC 118) ∧
      LeafRegs s' (u + 1) ∧ FastABI s' ∧
      readBuffer s' L 32 = honestLeafFn oracle.compression oracle.permutation message salts u ∧
      (∀ addr,
        (∀ k < 41, addr ≠ BitVec.ofNat 64 (E - 72 + 8 * k)) →
        (∀ j < 4, addr ≠ BitVec.ofNat 64 (L + 8 * j)) →
        s'.getMem addr = s.getMem addr) := by
  set E := COMMIT_MSG_BASE + 256 * u
  set S := COMMIT_SALT_BASE + 16 * u
  set L := COMMIT_LEAF_BASE + 32 * u
  set entry := message ⟨u, hu⟩
  set salt := salts ⟨u, hu⟩
  have hE_lo : 72 ≤ E := by unfold E COMMIT_MSG_BASE; omega
  have hE_hi : E + 256 ≤ MEMORY_BYTES := by unfold E COMMIT_MSG_BASE LENGTH LOG_LENGTH MEMORY_BYTES at *; omega
  have hE_lt : E + 256 < 2 ^ 64 := by unfold MEMORY_BYTES at hE_hi; omega
  have hE_al : E % 8 = 0 := by unfold E COMMIT_MSG_BASE; omega
  have hS_al : S % 8 = 0 := by unfold S COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH; omega
  have hS_lt : S + 16 < 2 ^ 64 := by unfold S COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega
  have hS_hi : S + 16 ≤ MEMORY_BYTES := by unfold S COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH MEMORY_BYTES at *; omega
  have hL_al : L % 8 = 0 := by unfold L COMMIT_LEAF_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH; omega
  have hL_hi : L + 32 ≤ MEMORY_BYTES := by unfold L COMMIT_LEAF_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH MEMORY_BYTES at *; omega
  have hL_lt : L + 32 < 2 ^ 64 := by unfold MEMORY_BYTES at hL_hi; omega
  have hE_lt_L : E + 256 ≤ L := by unfold E L COMMIT_MSG_BASE COMMIT_LEAF_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega
  have hL_lt_S : L + 32 ≤ S := by unfold L S COMMIT_LEAF_BASE COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega
  have hpos : ∀ (k : Nat), k < 2048 → BitVec.ofNat 64 E + signExtend12 (BitVec.ofNat 12 k) = BitVec.ofNat 64 (E + k) :=
    fun k hk => fcL_add_pos E k hk
  obtain ⟨hconst, hx8, hx18, hx23, hx20⟩ := hregs
  -- 1. fcB_leaf_p1 (45..57) + perm #1 (58)
  obtain ⟨s1, seg1, hpc1, habi1, h1_10, h1_12, h1_reg, h1_rb, h1_out⟩ :=
    fcL_p1_spec oracle entry u hu s hpc ⟨hconst, hx8, hx18, hx23, hx20⟩ hmsg
  obtain ⟨s2, seg2, hpc2, h2_reg, h2_mem, h2_out⟩ := CommitSeg.permute oracle (by decide) fc_dec_58 s1 hpc1
    habi1 (E - 72) (E - 72) h1_10 h1_12 (by omega) (by omega) (by omega) (by omega)
  rw [h1_rb] at h2_mem
  set p1 := oracle.permutation (leafPermIn0 entry)
  have hr2 : ∀ r, r ∉ [Reg.x10, .x11, .x12, .x13] → s2.getReg r = s.getReg r :=
    fun r hr => (h2_reg r).trans (h1_reg r hr)
  have h2_hi : ∀ w, 16 ≤ w → w < 32 → s2.getMem (BitVec.ofNat 64 (E + 8 * w)) = wordOfEntry entry w := by
    intro w hw1 hw2
    rw [h2_out _ (fun j hj => bv64_ne_of_lt (by omega) (by omega) (by omega)),
        h1_out _ (fun k hk => bv64_ne_of_lt (by omega) (by omega) (by omega))]
    exact hmsg w hw2
  -- 2. fcB_leaf_cp (59..78) + perm #2 (79)
  obtain ⟨s3, seg3, hpc3, h3_10, h3_12, h3_reg, h3_rb, h3_out⟩ :=
    fcL_cp_spec oracle entry p1 u hu s2 hpc2 ((hr2 .x8 (by decide)).trans hx8) (fun k hk => h2_mem k (by omega)) h2_hi
  have habi3 : PermABI s3 :=
    ⟨(h3_reg .x5 (by decide)).trans ((h2_reg .x5).trans habi1.1),
     (h3_reg .x11 (by decide)).trans ((h2_reg .x11).trans habi1.2.1),
     (h3_reg .x13 (by decide)).trans ((h2_reg .x13).trans habi1.2.2)⟩
  obtain ⟨s4, seg4, hpc4, h4_reg, h4_mem, h4_out⟩ := CommitSeg.permute oracle (by decide) fc_dec_79 s3 hpc3
    habi3 (E + 56) (E + 56) h3_10 h3_12 (by omega) (by omega) (by omega) (by omega)
  rw [h3_rb] at h4_mem
  set p2 := oracle.permutation (leafPermIn1 p1 entry)
  set eh := leafEHash oracle.permutation entry
  have hr4 : ∀ r, r ∉ [Reg.x6, .x10, .x11, .x12, .x13] → s4.getReg r = s.getReg r :=
    fun r hr => (h4_reg r).trans ((h3_reg r (by intro h; exact hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> decide))).trans
      (hr2 r (by intro h; exact hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> decide))))
  have h4_out_all : ∀ addr, (∀ k < 41, addr ≠ BitVec.ofNat 64 (E - 72 + 8 * k)) → s4.getMem addr = s.getMem addr := by
    intro addr hout
    rw [h4_out addr (fun j hj => by simpa only [show E - 72 + 8 * (16 + j) = E + 56 + 8 * j by omega] using hout (16 + j) (by omega)),
        h3_out addr (fun k hk => by simpa only [show E - 72 + 8 * (16 + k) = E + 56 + 8 * k by omega] using hout (16 + k) (by omega)),
        h2_out addr (fun j hj => hout j (by omega)),
        h1_out addr (fun k hk => hout k (by omega))]
  -- 3. fcB_leaf_c0 (80..88) + comp #0 (89)
  have h4_x8 : s4.getReg .x8 = BitVec.ofNat 64 E := (hr4 .x8 (by decide)).trans hx8
  have h4_x18 : s4.getReg .x18 = BitVec.ofNat 64 S := (hr4 .x18 (by decide)).trans hx18
  have h4_x19 : s4.getReg .x19 = BitVec.ofNat 64 FC_MASK53 := (hr4 .x19 (by decide)).trans hconst.2.2.2.1
  have h4_x20 : s4.getReg .x20 = BitVec.ofNat 64 u := (hr4 .x20 (by decide)).trans hx20
  have h4_x3 : s4.getReg .x3 = 64#64 := (hr4 .x3 (by decide)).trans hconst.2.2.2.2.2.2.2.1
  have h5_val : ∀ (i : Nat) (hi : i < fcB_leaf_c0.length),
      memoryArgumentsValid ((fcB_leaf_c0.take i).foldl execInstrBr s4) fcB_leaf_c0[i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [fcB_leaf_c0, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by rw [h4_x18, c_se12_0, fcL_add_zero]; exact accessValid_8_of_aligned S hS_al (by omega)⟩
    · exact ⟨by decide, by rw [h4_x18, c_se12_8, c_ofNat_add]; exact accessValid_8_of_aligned (S + 8) (by omega) (by omega)⟩
    · intro _; rfl
    · exact ⟨by decide, by rw [h4_x8, hpos 88 (by decide)]; exact accessValid_8_of_aligned (E + 88) (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [h4_x8, hpos 96 (by decide)]; exact accessValid_8_of_aligned (E + 96) (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [h4_x8, hpos 104 (by decide)]; exact accessValid_8_of_aligned (E + 104) (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [h4_x8, hpos 112 (by decide)]; exact accessValid_8_of_aligned (E + 112) (by omega) (by omega)⟩
    all_goals (intro _; rfl)
  obtain ⟨s5, seg5, hs5, hpc5⟩ := CommitSeg.linear' oracle fcB_leaf_c0 fc_bm_leaf_c0 (by decide) (by decide) s4 hpc4 h5_val
  have h5_reg : ∀ r, r ∉ [Reg.x6, .x7, .x11, .x13] → s5.getReg r = s4.getReg r := fun r hr => by
    rw [hs5]; exact foldl_execInstrBr_getReg_preserved fcB_leaf_c0 s4 r (reg_not_in_block fcB_leaf_c0 _ (by decide) r hr)
  have h5_mem_out : ∀ addr, (∀ off ∈ [88, 96, 104, 112], addr ≠ BitVec.ofNat 64 (E + off)) → s5.getMem addr = s4.getMem addr := fun addr hout => by
    rw [hs5]; exact foldl_execInstrBr_getMem_outside_sd .x8 [88, 96, 104, 112] fcB_leaf_c0 s4 addr (by decide) (fun off hoff => by
      rw [h4_x8, c_ofNat_add]; exact hout off hoff)
  have h4_s0 : s4.getMem (BitVec.ofNat 64 S) = salt.extractLsb' 0 64 := by
    rw [h4_out_all _ (fun k hk => bv64_ne_of_lt (by omega) (by omega) (by omega))]
    exact salt_word0_eq s ⟨u, hu⟩ salt (hsalts ⟨u, hu⟩)
  have h4_s1 : s4.getMem (BitVec.ofNat 64 (S + 8)) &&& BitVec.ofNat 64 FC_MASK53 = (0#11) ++ salt.extractLsb' 64 53 := by
    rw [h4_out_all _ (fun k hk => bv64_ne_of_lt (by omega) (by omega) (by omega))]
    exact fc_salt_word1_mask_eq s ⟨u, hu⟩ salt (hsalts ⟨u, hu⟩)
  have h5_w : s5.getMem (BitVec.ofNat 64 (E + 88)) = salt.extractLsb' 0 64 ∧
      s5.getMem (BitVec.ofNat 64 (E + 96)) = (0#11) ++ salt.extractLsb' 64 53 ∧
      s5.getMem (BitVec.ofNat 64 (E + 104)) = BitVec.ofNat 64 u ∧
      s5.getMem (BitVec.ofNat 64 (E + 112)) = 0#64 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs5]; simp only [fcB_leaf_c0, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getReg_setPC, fcL_getReg_setMem, getReg_setReg_if,
        getReg_x0, reduceCtorEq, ↓reduceIte, h4_x8, h4_x18, c_se12_0, fcL_add_zero,
        fcL_se12_88, fcL_se12_96, fcL_se12_104, fcL_se12_112, c_ofNat_add]
      rw [MachineState.getMem_setMem_ne (bv64_ne_of_lt (by omega) (by omega) (by omega)), MachineState.getMem_setPC,
          MachineState.getMem_setMem_ne (bv64_ne_of_lt (by omega) (by omega) (by omega)), MachineState.getMem_setPC,
          MachineState.getMem_setMem_ne (bv64_ne_of_lt (by omega) (by omega) (by omega)), MachineState.getMem_setPC,
          MachineState.getMem_setMem_eq, h4_s0]
    · rw [hs5]; simp only [fcB_leaf_c0, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getReg_setPC, fcL_getReg_setMem, getReg_setReg_if,
        getReg_x0, reduceCtorEq, ↓reduceIte, h4_x8, h4_x18, h4_x19, c_se12_8,
        fcL_se12_88, fcL_se12_96, fcL_se12_104, fcL_se12_112, c_ofNat_add]
      rw [MachineState.getMem_setMem_ne (bv64_ne_of_lt (by omega) (by omega) (by omega)), MachineState.getMem_setPC,
          MachineState.getMem_setMem_ne (bv64_ne_of_lt (by omega) (by omega) (by omega)), MachineState.getMem_setPC,
          MachineState.getMem_setMem_eq, h4_s1]
    · rw [hs5]; simp only [fcB_leaf_c0, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getReg_setPC, fcL_getReg_setMem, getReg_setReg_if,
        getReg_x0, reduceCtorEq, ↓reduceIte, h4_x8, h4_x20,
        fcL_se12_88, fcL_se12_96, fcL_se12_104, fcL_se12_112, c_ofNat_add]
      rw [MachineState.getMem_setMem_ne (bv64_ne_of_lt (by omega) (by omega) (by omega)), MachineState.getMem_setPC,
          MachineState.getMem_setMem_eq]
    · rw [hs5]; simp only [fcB_leaf_c0, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getReg_setPC, fcL_getReg_setMem, getReg_setReg_if,
        getReg_x0, reduceCtorEq, ↓reduceIte, h4_x8, fcL_se12_88, fcL_se12_96, fcL_se12_104, fcL_se12_112, c_ofNat_add, MachineState.getMem_setMem_eq]
  have h5_rb : readBuffer s5 (E + 56) 64 = leafCall0Input eh salt ⟨u, hu⟩ := by
    rw [readBuffer_64_eq_ofWords8 s5 (E + 56) (by omega)]
    have hlo : ∀ j < 4, s5.getMem (BitVec.ofNat 64 (E + 56 + 8 * j)) = wordOf256 eh j := fun j hj => by
      rw [h5_mem_out _ (fun off hoff => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl <;> exact bv64_ne_of_lt (by omega) (by omega) (by omega))]
      rw [h4_mem j (by omega), ← wordOf256_out256 p2 j hj]; rfl
    have e0 := hlo 0 (by decide); simp only [Nat.mul_zero, Nat.add_zero] at e0
    have e1 := hlo 1 (by decide); have e2 := hlo 2 (by decide); have e3 := hlo 3 (by decide)
    rw [e0, e1, e2, e3,
      show E + 56 + 32 = E + 88 by omega, h5_w.1,
      show E + 56 + 40 = E + 96 by omega, h5_w.2.1,
      show E + 56 + 48 = E + 104 by omega, h5_w.2.2.1,
      show E + 56 + 56 = E + 112 by omega, h5_w.2.2.2]
    exact leafCall0Input_ofWords8 eh salt ⟨u, hu⟩
  have habi5 : FastABI s5 := by
    refine ⟨(h5_reg .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hconst.1), ?_, ?_⟩
    · rw [hs5]; simp only [fcB_leaf_c0, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, fcL_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h4_x3, c_se12_0, fcL_add_zero]; rfl
    · rw [hs5]; simp only [fcB_leaf_c0, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, fcL_getReg_setMem, getReg_setReg_if, getReg_x0, reduceCtorEq,
        ↓reduceIte, c_se12_0, fcL_add_zero]; rfl
  obtain ⟨s6, seg6, hpc6, h6_reg, h6_mem, h6_out⟩ := CommitSeg.compress oracle (by decide) fc_dec_89 s5 hpc5
    habi5 (E + 56) (E + 56) ((h5_reg .x10 (by decide)).trans ((h4_reg .x10).trans h3_10))
    ((h5_reg .x12 (by decide)).trans ((h4_reg .x12).trans h3_12)) (by omega) (by omega) (by omega) (by omega)
  rw [h5_rb] at h6_mem
  set y0 := oracle.compression (leafCall0Input eh salt ⟨u, hu⟩)
  have hr6 : ∀ r, r ∉ [Reg.x6, .x7, .x10, .x11, .x12, .x13] → s6.getReg r = s.getReg r := fun r hr =>
    (h6_reg r).trans ((h5_reg r (by intro h; exact hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> decide))).trans
      (hr4 r (by intro h; exact hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide))))
  have habi6 : FastABI s6 := ⟨(h6_reg .x5).trans habi5.1, (h6_reg .x11).trans habi5.2.1, (h6_reg .x13).trans habi5.2.2⟩
  have h6_10 : s6.getReg .x10 = BitVec.ofNat 64 (E + 56) := (h6_reg .x10).trans ((h5_reg .x10 (by decide)).trans ((h4_reg .x10).trans h3_10))
  have h6_12 : s6.getReg .x12 = BitVec.ofNat 64 (E + 56) := (h6_reg .x12).trans ((h5_reg .x12 (by decide)).trans ((h4_reg .x12).trans h3_12))
  have h6_x8 : s6.getReg .x8 = BitVec.ofNat 64 E := (hr6 .x8 (by decide)).trans hx8
  -- 4. Harden 0 (`fcB_leaf_h0` 90..93 + ECALL 94)
  have h7_val : ∀ (i : Nat) (hi : i < fcB_leaf_h0.length),
      memoryArgumentsValid ((fcB_leaf_h0.take i).foldl execInstrBr s6) fcB_leaf_h0[i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [fcB_leaf_h0, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl
    · exact ⟨by decide, by rw [h6_x8, hpos 88 (by decide)]; exact accessValid_8_of_aligned (E + 88) (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [h6_x8, hpos 96 (by decide)]; exact accessValid_8_of_aligned (E + 96) (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [h6_x8, hpos 104 (by decide)]; exact accessValid_8_of_aligned (E + 104) (by omega) (by omega)⟩
    · exact ⟨by decide, by rw [h6_x8, show signExtend12 0x77#12 = BitVec.ofNat 64 119 by decide, c_ofNat_add]; exact accessValid_1_of_lt _ (by omega)⟩
  obtain ⟨s7a, seg7a, hs7a, hpc7a⟩ := CommitSeg.linear' oracle fcB_leaf_h0 fc_bm_leaf_h0 (by decide) (by decide) s6 hpc6 h7_val
  let s7z := ([Instr.SD .x8 .x0 0x58#12, .SD .x8 .x0 0x60#12, .SD .x8 .x0 0x68#12] : List Instr).foldl execInstrBr s6
  have hs7a_eq : s7a = execInstrBr s7z (.SB .x8 .x14 0x77#12) := by
    rw [hs7a]; rfl
  have h7z_reg : ∀ r, s7z.getReg r = s6.getReg r := fun r => by
    simp [s7z, execInstrBr, MachineState.getReg_setPC, fcL_getReg_setMem]
  have h7z_out : ∀ a, a ≠ BitVec.ofNat 64 (E + 88) → a ≠ BitVec.ofNat 64 (E + 96) →
      a ≠ BitVec.ofNat 64 (E + 104) → s7z.getMem a = s6.getMem a := fun a h88 h96 h104 => by
    simp only [s7z, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC,
      MachineState.getReg_setPC, fcL_getReg_setMem, h6_x8, fcL_se12_88, fcL_se12_96, fcL_se12_104, c_ofNat_add]
    rw [MachineState.getMem_setMem_ne h104, MachineState.getMem_setPC, MachineState.getMem_setMem_ne h96, MachineState.getMem_setPC, MachineState.getMem_setMem_ne h88]
  have h7z_z : s7z.getMem (BitVec.ofNat 64 (E + 88)) = 0#64 ∧
      s7z.getMem (BitVec.ofNat 64 (E + 96)) = 0#64 ∧
      s7z.getMem (BitVec.ofNat 64 (E + 104)) = 0#64 := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [s7z, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC,
        MachineState.getReg_setPC, fcL_getReg_setMem, getReg_x0, h6_x8,
        fcL_se12_88, fcL_se12_96, fcL_se12_104, c_ofNat_add]
      first
      | exact MachineState.getMem_setMem_eq
      | (rw [MachineState.getMem_setMem_ne (bv64_ne_of_lt (by omega) (by omega) (by omega)), MachineState.getMem_setPC]; exact MachineState.getMem_setMem_eq)
      | (rw [MachineState.getMem_setMem_ne (bv64_ne_of_lt (by omega) (by omega) (by omega)), MachineState.getMem_setPC,
             MachineState.getMem_setMem_ne (bv64_ne_of_lt (by omega) (by omega) (by omega)), MachineState.getMem_setPC];
         exact MachineState.getMem_setMem_eq)
  have hsb0 := fc_execSB s7z .x8 .x14 0x77#12 E 119 ((h7z_reg .x8).trans h6_x8) (by decide) (by omega)
  rw [← hs7a_eq, show 8 * ((E + 119) / 8) = E + 112 by omega, show (E + 119) % 8 = 7 by omega,
      (h7z_reg .x14).trans ((hr6 .x14 (by decide)).trans hconst.2.2.2.2.2.2.2.2.1)] at hsb0
  obtain ⟨h7a_112, h7a_out, h7a_reg, _⟩ := hsb0
  have h6_112 : s6.getMem (BitVec.ofNat 64 (E + 112)) = 0#64 := by
    rw [h6_out _ (fun j hj => bv64_ne_of_lt (by omega) (by omega) (by omega))]; exact h5_w.2.2.2
  have h7z_112 : s7z.getMem (BitVec.ofNat 64 (E + 112)) = 0#64 := by
    rw [h7z_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega))
        (bv64_ne_of_lt (by omega) (by omega) (by omega))
        (bv64_ne_of_lt (by omega) (by omega) (by omega)), h6_112]
  have h7a_tag : s7a.getMem (BitVec.ofNat 64 (E + 56 + 56)) = BitVec.ofNat 64 0x20 <<< 56 := by
    rw [show E + 56 + 56 = E + 112 by omega, h7a_112, h7z_112]
    exact fc_replaceByte7_tag 0#64 0x20 (by decide) rfl
  have h7a_rb : readBuffer s7a (E + 56) 64 = hardenInput y0 (BitVec.ofNat 8 0x20) := by
    have hne : ∀ a < 56, BitVec.ofNat 64 (E + 56 + a) ≠ BitVec.ofNat 64 (E + 112) := fun a ha =>
      bv64_ne_of_lt (by omega) (by omega) (by omega)
    exact fc_readBuffer64_harden s7a (E + 56) (by omega) y0 0x20 (by decide)
      (fun j hj => by
        rw [h7a_out _ (hne (8 * j) (by omega)),
            h7z_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega))
              (bv64_ne_of_lt (by omega) (by omega) (by omega))
              (bv64_ne_of_lt (by omega) (by omega) (by omega))]
        exact h6_mem j hj)
      (by rw [show E + 56 + 32 = E + 88 by omega, h7a_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega))]; exact h7z_z.1)
      (by rw [show E + 56 + 40 = E + 96 by omega, h7a_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega))]; exact h7z_z.2.1)
      (by rw [show E + 56 + 48 = E + 104 by omega, h7a_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega))]; exact h7z_z.2.2)
      h7a_tag
  have h7a_reg6 : ∀ r, s7a.getReg r = s6.getReg r := fun r => (h7a_reg r).trans (h7z_reg r)
  have habi7a : FastABI s7a := ⟨(h7a_reg6 .x5).trans habi6.1, (h7a_reg6 .x11).trans habi6.2.1, (h7a_reg6 .x13).trans habi6.2.2⟩
  obtain ⟨sH1, segH1, hpcH1, hH1_reg, hH1_mem, hH1_out⟩ := CommitSeg.compress oracle (by decide) fc_dec_94 s7a hpc7a
    habi7a (E + 56) (E + 56) ((h7a_reg6 .x10).trans h6_10) ((h7a_reg6 .x12).trans h6_12)
    (by omega) (by omega) (by omega) (by omega)
  rw [h7a_rb] at hH1_mem
  have hH1_reg6 : ∀ r, sH1.getReg r = s6.getReg r := fun r => (hH1_reg r).trans (h7a_reg6 r)
  have hH1_Z : ZeroUpper sH1 (E + 56) := by
    have hne4 : ∀ a, 32 ≤ a → a < 64 → ∀ j < 4, BitVec.ofNat 64 (E + 56 + a) ≠ BitVec.ofNat 64 (E + 56 + 8 * j) :=
      fun a ha1 ha2 j hj => bv64_ne_of_lt (by omega) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hH1_out _ (hne4 32 (by decide) (by decide)), show E + 56 + 32 = E + 88 by omega,
          h7a_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega))]; exact h7z_z.1
    · rw [hH1_out _ (hne4 40 (by decide) (by decide)), show E + 56 + 40 = E + 96 by omega,
          h7a_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega))]; exact h7z_z.2.1
    · rw [hH1_out _ (hne4 48 (by decide) (by decide)), show E + 56 + 48 = E + 104 by omega,
          h7a_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega))]; exact h7z_z.2.2
    · rw [hH1_out _ (hne4 56 (by decide) (by decide)), h7a_tag]
      unfold Low56Zero; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
  -- 5. Harden steps 1..6 (95..106) via fcL_hstep
  have hH1_abi : FastABI sH1 := ⟨(hH1_reg6 .x5).trans habi6.1, (hH1_reg6 .x11).trans habi6.2.1, (hH1_reg6 .x13).trans habi6.2.2⟩
  obtain ⟨sH2, segH2, hpcH2, hH2_reg, hH2_mem, hH2_Z, hH2_out⟩ := fcL_hstep oracle 95 (by decide) .x15 (by decide)
    fc_bm_leaf_h1 fc_dec_96 sH1 hpcH1 hH1_abi E ⟨hE_al, hE_hi⟩ ((hH1_reg6 .x8).trans h6_x8)
    ((hH1_reg6 .x10).trans h6_10) ((hH1_reg6 .x12).trans h6_12) 0x21 (by decide)
    ((hH1_reg6 .x15).trans ((hr6 .x15 (by decide)).trans hconst.2.2.2.2.2.2.2.2.2.1)) _ hH1_mem hH1_Z
  have hH2_r : ∀ r, sH2.getReg r = s6.getReg r := fun r => (hH2_reg r).trans (hH1_reg6 r)
  obtain ⟨sH3, segH3, hpcH3, hH3_reg, hH3_mem, hH3_Z, hH3_out⟩ := fcL_hstep oracle 97 (by decide) .x16 (by decide)
    fc_bm_leaf_h2 fc_dec_98 sH2 hpcH2 ⟨(hH2_r .x5).trans habi6.1, (hH2_r .x11).trans habi6.2.1, (hH2_r .x13).trans habi6.2.2⟩
    E ⟨hE_al, hE_hi⟩ ((hH2_r .x8).trans h6_x8) ((hH2_r .x10).trans h6_10) ((hH2_r .x12).trans h6_12) 0x22 (by decide)
    ((hH2_r .x16).trans ((hr6 .x16 (by decide)).trans hconst.2.2.2.2.2.2.2.2.2.2.1)) _ hH2_mem hH2_Z
  have hH3_r : ∀ r, sH3.getReg r = s6.getReg r := fun r => (hH3_reg r).trans (hH2_r r)
  obtain ⟨sH4, segH4, hpcH4, hH4_reg, hH4_mem, hH4_Z, hH4_out⟩ := fcL_hstep oracle 99 (by decide) .x17 (by decide)
    fc_bm_leaf_h3 fc_dec_100 sH3 hpcH3 ⟨(hH3_r .x5).trans habi6.1, (hH3_r .x11).trans habi6.2.1, (hH3_r .x13).trans habi6.2.2⟩
    E ⟨hE_al, hE_hi⟩ ((hH3_r .x8).trans h6_x8) ((hH3_r .x10).trans h6_10) ((hH3_r .x12).trans h6_12) 0x23 (by decide)
    ((hH3_r .x17).trans ((hr6 .x17 (by decide)).trans hconst.2.2.2.2.2.2.2.2.2.2.2.1)) _ hH3_mem hH3_Z
  have hH4_r : ∀ r, sH4.getReg r = s6.getReg r := fun r => (hH4_reg r).trans (hH3_r r)
  obtain ⟨sH5, segH5, hpcH5, hH5_reg, hH5_mem, hH5_Z, hH5_out⟩ := fcL_hstep oracle 101 (by decide) .x25 (by decide)
    fc_bm_leaf_h4 fc_dec_102 sH4 hpcH4 ⟨(hH4_r .x5).trans habi6.1, (hH4_r .x11).trans habi6.2.1, (hH4_r .x13).trans habi6.2.2⟩
    E ⟨hE_al, hE_hi⟩ ((hH4_r .x8).trans h6_x8) ((hH4_r .x10).trans h6_10) ((hH4_r .x12).trans h6_12) 0x24 (by decide)
    ((hH4_r .x25).trans ((hr6 .x25 (by decide)).trans hconst.2.2.2.2.2.2.2.2.2.2.2.2.1)) _ hH4_mem hH4_Z
  have hH5_r : ∀ r, sH5.getReg r = s6.getReg r := fun r => (hH5_reg r).trans (hH4_r r)
  obtain ⟨sH6, segH6, hpcH6, hH6_reg, hH6_mem, hH6_Z, hH6_out⟩ := fcL_hstep oracle 103 (by decide) .x26 (by decide)
    fc_bm_leaf_h5 fc_dec_104 sH5 hpcH5 ⟨(hH5_r .x5).trans habi6.1, (hH5_r .x11).trans habi6.2.1, (hH5_r .x13).trans habi6.2.2⟩
    E ⟨hE_al, hE_hi⟩ ((hH5_r .x8).trans h6_x8) ((hH5_r .x10).trans h6_10) ((hH5_r .x12).trans h6_12) 0x25 (by decide)
    ((hH5_r .x26).trans ((hr6 .x26 (by decide)).trans hconst.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) _ hH5_mem hH5_Z
  have hH6_r : ∀ r, sH6.getReg r = s6.getReg r := fun r => (hH6_reg r).trans (hH5_r r)
  obtain ⟨sH7, segH7, hpcH7, hH7_reg, hH7_mem, hH7_Z, hH7_out⟩ := fcL_hstep oracle 105 (by decide) .x27 (by decide)
    fc_bm_leaf_h6 fc_dec_106 sH6 hpcH6 ⟨(hH6_r .x5).trans habi6.1, (hH6_r .x11).trans habi6.2.1, (hH6_r .x13).trans habi6.2.2⟩
    E ⟨hE_al, hE_hi⟩ ((hH6_r .x8).trans h6_x8) ((hH6_r .x10).trans h6_10) ((hH6_r .x12).trans h6_12) 0x26 (by decide)
    ((hH6_r .x27).trans ((hr6 .x27 (by decide)).trans hconst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) _ hH6_mem hH6_Z
  have hH7_r : ∀ r, sH7.getReg r = s6.getReg r := fun r => (hH7_reg r).trans (hH6_r r)
  -- 6. Harden 7 (`fcB_leaf_h7` 107..108 + ECALL 109 writing to L)
  have hH8_val : ∀ (i : Nat) (hi : i < fcB_leaf_h7.length),
      memoryArgumentsValid ((fcB_leaf_h7.take i).foldl execInstrBr sH7) fcB_leaf_h7[i] = true := by
    intro i hi; simp only [fcB_leaf_h7, List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp only [List.take, List.foldl_nil, fcB_leaf_h7, List.getElem_cons_zero, memoryArgumentsValid, memAccess,
        (hH7_r .x8).trans h6_x8, show signExtend12 0x77#12 = BitVec.ofNat 64 119 by decide, c_ofNat_add]
      exact accessValid_1_of_lt (E + 119) (by omega)
    · rfl
  obtain ⟨sH8a, segH8a, hsH8a, hpcH8a⟩ := CommitSeg.linear' oracle fcB_leaf_h7 fc_bm_leaf_h7 (by decide) (by decide) sH7 hpcH7 hH8_val
  let sH8sb := execInstrBr sH7 (.SB .x8 .x28 0x77#12)
  have hsH8a_eq : sH8a = execInstrBr sH8sb (.ADDI .x12 .x23 0#12) := by rw [hsH8a]; rfl
  have hsb7 := fc_execSB sH7 .x8 .x28 0x77#12 E 119 ((hH7_r .x8).trans h6_x8) (by decide) (by omega)
  rw [show 8 * ((E + 119) / 8) = E + 112 by omega, show (E + 119) % 8 = 7 by omega,
      (hH7_r .x28).trans ((hr6 .x28 (by decide)).trans hconst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)] at hsb7
  obtain ⟨h8sb_112, h8sb_out, h8sb_reg, _⟩ := hsb7
  have h8a_mem : ∀ a, sH8a.getMem a = sH8sb.getMem a := fun a => by
    rw [hsH8a_eq]; simp [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have h8a_reg : ∀ r, r ≠ .x12 → sH8a.getReg r = s6.getReg r := fun r hr => by
    rw [hsH8a_eq]; simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, if_neg hr]
    exact (h8sb_reg r).trans (hH7_r r)
  have h8a_12 : sH8a.getReg .x12 = BitVec.ofNat 64 L := by
    rw [hsH8a_eq]; simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      c_se12_0, fcL_add_zero]
    exact (h8sb_reg .x23).trans ((hH7_r .x23).trans ((hr6 .x23 (by decide)).trans hx23))
  have h8a_rb :=
    have hne : ∀ a < 56, BitVec.ofNat 64 (E + 56 + a) ≠ BitVec.ofNat 64 (E + 112) := fun a ha =>
      bv64_ne_of_lt (by omega) (by omega) (by omega)
    fc_readBuffer64_harden sH8a (E + 56) (by omega) _ 0x27 (by decide)
      (fun j hj => by rw [h8a_mem, h8sb_out _ (hne (8 * j) (by omega))]; exact hH7_mem j hj)
      (by rw [h8a_mem, h8sb_out _ (hne 32 (by decide))]; exact hH7_Z.1)
      (by rw [h8a_mem, h8sb_out _ (hne 40 (by decide))]; exact hH7_Z.2.1)
      (by rw [h8a_mem, h8sb_out _ (hne 48 (by decide))]; exact hH7_Z.2.2.1)
      (by rw [h8a_mem, show E + 56 + 56 = E + 112 by omega, h8sb_112]; exact fc_replaceByte7_tag _ 0x27 (by decide) hH7_Z.2.2.2)
  have habi8a : FastABI sH8a := ⟨(h8a_reg .x5 (by decide)).trans habi6.1, (h8a_reg .x11 (by decide)).trans habi6.2.1, (h8a_reg .x13 (by decide)).trans habi6.2.2⟩
  obtain ⟨sH8, segH8, hpcH8, hH8_reg, hH8_mem, hH8_out⟩ := CommitSeg.compress oracle (by decide) fc_dec_109 sH8a hpcH8a
    habi8a (E + 56) L ((h8a_reg .x10 (by decide)).trans h6_10) h8a_12 (by omega) (by omega) hL_al hL_hi
  rw [h8a_rb] at hH8_mem
  set y8 := harden8Raw oracle.compression y0 32
  have hH8_mem_y8 : ∀ j < 4, sH8.getMem (BitVec.ofNat 64 (L + 8 * j)) = wordOf256 y8 j := hH8_mem
  have hH8_r : ∀ r, r ≠ .x12 → sH8.getReg r = s6.getReg r := fun r hr => (hH8_reg r).trans (h8a_reg r hr)
  -- 7. fcB_leaf_tail (110..116) + BNE (117)
  have hH8_x23 : sH8.getReg .x23 = BitVec.ofNat 64 L := (hH8_r .x23 (by decide)).trans ((hr6 .x23 (by decide)).trans hx23)
  have hH8_x22 : sH8.getReg .x22 = BitVec.ofNat 64 FC_K21 := (hH8_r .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans hconst.2.2.1)
  let bTRed : List Instr := [.LD .x6 .x23 0x18#12, .REMU .x6 .x6 .x22, .SD .x23 .x6 0x18#12]
  let bTAdv : List Instr := [.ADDI .x8 .x8 0x100#12, .ADDI .x18 .x18 0x10#12, .ADDI .x23 .x23 0x20#12, .ADDI .x20 .x20 0x1#12]
  have hT_split : fcB_leaf_tail = bTRed ++ bTAdv := rfl
  have hT_val : ∀ (i : Nat) (hi : i < fcB_leaf_tail.length),
      memoryArgumentsValid ((fcB_leaf_tail.take i).foldl execInstrBr sH8) fcB_leaf_tail[i] = true := by
    intro i hi; simp only [fcB_leaf_tail, List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp only [List.take, List.foldl_nil, fcB_leaf_tail, List.getElem_cons_zero, memoryArgumentsValid,
        memAccess, hH8_x23, c_se12_24, c_ofNat_add]
      exact accessValid_8_of_aligned (L + 24) (by omega) (by omega)
    · rfl
    · simp only [List.take, List.foldl_cons, List.foldl_nil, fcB_leaf_tail, List.getElem_cons_succ,
        List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_if, reduceCtorEq, ↓reduceIte, hH8_x23, c_se12_24, c_ofNat_add]
      exact accessValid_8_of_aligned (L + 24) (by omega) (by omega)
    all_goals rfl
  obtain ⟨sT, segT, hsT, hpcT⟩ := CommitSeg.linear' oracle fcB_leaf_tail fc_bm_leaf_tail (by decide) (by decide) sH8 hpcH8 hT_val
  let sTR := bTRed.foldl execInstrBr sH8
  have hsT_eq : sT = bTAdv.foldl execInstrBr sTR := by rw [hsT, hT_split, List.foldl_append]
  have hT_reg : ∀ r, r ∉ [Reg.x6, .x8, .x18, .x23, .x20] → sT.getReg r = sH8.getReg r := fun r hr => by
    rw [hsT]; exact foldl_execInstrBr_getReg_preserved fcB_leaf_tail sH8 r (reg_not_in_block fcB_leaf_tail _ (by decide) r hr)
  have hT_mem_adv : ∀ a, sT.getMem a = sTR.getMem a := fun a => by
    rw [hsT_eq]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] bTAdv sTR a (by decide) (by simp)
  have hT_mem_out : ∀ a, a ≠ BitVec.ofNat 64 (L + 24) → sT.getMem a = sH8.getMem a := fun a ha => by
    rw [hT_mem_adv]; exact foldl_execInstrBr_getMem_outside_sd .x23 [24] bTRed sH8 a (by decide) (fun off hoff => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; subst hoff; rw [hH8_x23, c_ofNat_add]; exact ha)
  have hT_L24 : sT.getMem (BitVec.ofNat 64 (L + 24)) = rv64_remu (wordOf256 y8 3) (BitVec.ofNat 64 FC_K21) := by
    rw [hT_mem_adv]; simp only [sTR, bTRed, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq,
      ↓reduceIte, hH8_x23, hH8_x22, c_se12_24, c_ofNat_add, MachineState.getMem_setMem_eq]
    rw [hH8_mem_y8 3 (by decide)]
  have hT_x8 : sT.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * (u + 1)) := by
    rw [hsT]; simp only [fcB_leaf_tail, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, fcL_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      (hH8_r .x8 (by decide)).trans h6_x8, c_se12_256, c_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by change COMMIT_MSG_BASE + 256 * u + 256 = COMMIT_MSG_BASE + 256 * (u + 1); omega)
  have hT_x18 : sT.getReg .x18 = BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * (u + 1)) := by
    rw [hsT]; simp only [fcB_leaf_tail, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, fcL_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      (hH8_r .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans hx18), c_se12_16, c_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hT_x23 : sT.getReg .x23 = BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * (u + 1)) := by
    rw [hsT]; simp only [fcB_leaf_tail, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, fcL_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hH8_x23, c_se12_32, c_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by change COMMIT_LEAF_BASE + 32 * u + 32 = COMMIT_LEAF_BASE + 32 * (u + 1); omega)
  have hT_x20 : sT.getReg .x20 = BitVec.ofNat 64 (u + 1) := by
    rw [hsT]; simp only [fcB_leaf_tail, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, fcL_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      (hH8_r .x20 (by decide)).trans ((hr6 .x20 (by decide)).trans hx20), c_se12_1, c_ofNat_add]
  have hT_x24 : sT.getReg .x24 = BitVec.ofNat 64 FC_END :=
    (hT_reg .x24 (by decide)).trans ((hH8_r .x24 (by decide)).trans ((hr6 .x24 (by decide)).trans hconst.2.2.2.2.1))
  -- BNE 117
  have segBr := CommitSeg.single oracle (.BNE .x8 .x24 0x1ee0#13) (by decide) fc_dec_117 (by simp) sT hpcT rfl
  let sFin := execInstrBr sT (.BNE .x8 .x24 0x1ee0#13)
  have hFin_reg : ∀ r, sFin.getReg r = sT.getReg r := fun r => getReg_execInstrBr_of_ne sT _ r (by simp [instrDestReg])
  have hFin_mem : ∀ a, sFin.getMem a = sT.getMem a := fun a => getMem_execInstrBr_of_no_write sT _ a rfl
  have hFin_pc : sFin.pc = (if u + 1 < LENGTH then fcPC 45 else fcPC 118) := by
    dsimp only [sFin, execInstrBr]
    rw [hT_x8, hT_x24, hpcT, fcL_se13_neg288]
    by_cases hlt : u + 1 < LENGTH
    · have hne := fcL_next_ne_end u hlt
      simp only [hlt, hne, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, setPC_pc,
        fcB_leaf_tail, List.length_cons, List.length_nil]
      exact fcL_pc_loopback
    · have heq := fcL_next_eq_end u hu hlt
      simp only [hlt, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4,
        fcB_leaf_tail, List.length_cons, List.length_nil]
  have hconst_fin : LeafConstRegs sFin := by
    have hr : ∀ r, r ∉ [Reg.x6, .x7, .x8, .x10, .x11, .x12, .x13, .x18, .x20, .x23] → sFin.getReg r = s.getReg r :=
      fun r h => by
        rw [hFin_reg, hT_reg r (by intro h1; exact h (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; rcases h1 with rfl | rfl | rfl | rfl | rfl <;> decide)),
            hH8_r r (by intro h1; exact h (by simp [h1])),
            hr6 r (by intro h1; exact h (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))]
    exact ⟨(hr .x5 (by decide)).trans hconst.1, (hr .x21 (by decide)).trans hconst.2.1,
      (hr .x22 (by decide)).trans hconst.2.2.1, (hr .x19 (by decide)).trans hconst.2.2.2.1,
      (hr .x24 (by decide)).trans hconst.2.2.2.2.1, (hr .x1 (by decide)).trans hconst.2.2.2.2.2.1,
      (hr .x2 (by decide)).trans hconst.2.2.2.2.2.2.1, (hr .x3 (by decide)).trans hconst.2.2.2.2.2.2.2.1,
      (hr .x14 (by decide)).trans hconst.2.2.2.2.2.2.2.2.1, (hr .x15 (by decide)).trans hconst.2.2.2.2.2.2.2.2.2.1,
      (hr .x16 (by decide)).trans hconst.2.2.2.2.2.2.2.2.2.2.1, (hr .x17 (by decide)).trans hconst.2.2.2.2.2.2.2.2.2.2.2.1,
      (hr .x25 (by decide)).trans hconst.2.2.2.2.2.2.2.2.2.2.2.2.1, (hr .x26 (by decide)).trans hconst.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hr .x27 (by decide)).trans hconst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hr .x28 (by decide)).trans hconst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hSegAll := (((((((((((((((seg1.trans seg2).trans seg3).trans seg4).trans seg5).trans seg6).trans
    seg7a).trans segH1).trans segH2).trans segH3).trans segH4).trans segH5).trans segH6).trans
    segH7).trans segH8a).trans segH8).trans (segT.trans segBr)
  refine ⟨sFin, hSegAll.cast (by decide) (by decide) (by decide),
    hFin_pc, ⟨hconst_fin, (hFin_reg .x8).trans hT_x8, (hFin_reg .x18).trans hT_x18,
      (hFin_reg .x23).trans hT_x23, (hFin_reg .x20).trans hT_x20⟩,
    ⟨(hFin_reg .x5).trans ((hT_reg .x5 (by decide)).trans ((hH8_r .x5 (by decide)).trans habi6.1)),
     (hFin_reg .x11).trans ((hT_reg .x11 (by decide)).trans ((hH8_r .x11 (by decide)).trans habi6.2.1)),
     (hFin_reg .x13).trans ((hT_reg .x13 (by decide)).trans ((hH8_r .x13 (by decide)).trans habi6.2.2))⟩,
    ?_, ?_⟩
  · unfold honestLeafFn
    simp only [hu, ↓reduceDIte, leafDigest, harden8]
    rw [readBuffer_32_eq_ofWords4 sFin L hL_al, hFin_mem, hFin_mem, hFin_mem, hFin_mem, hT_L24,
        hT_mem_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega)),
        hT_mem_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega)),
        hT_mem_out _ (bv64_ne_of_lt (by omega) (by omega) (by omega))]
    have e0 := hH8_mem_y8 0 (by decide); simp only [Nat.mul_zero, Nat.add_zero] at e0
    rw [e0, hH8_mem_y8 1 (by decide), hH8_mem_y8 2 (by decide)]
    exact fc_reduce21_of_remu y8
  · intro addr houtE houtL
    have houtE4 : ∀ j < 4, addr ≠ BitVec.ofNat 64 (E + 56 + 8 * j) := fun j hj => by
      simpa only [show E - 72 + 8 * (16 + j) = E + 56 + 8 * j by omega] using houtE (16 + j) (by omega)
    have houtE112 : addr ≠ BitVec.ofNat 64 (E + 112) := by
      simpa only [show E - 72 + 8 * 23 = E + 112 by omega] using houtE 23 (by decide)
    rw [hFin_mem, hT_mem_out addr (houtL 3 (by decide)), hH8_out addr houtL, h8a_mem, h8sb_out addr houtE112,
        hH7_out addr houtE4 houtE112, hH6_out addr houtE4 houtE112, hH5_out addr houtE4 houtE112,
        hH4_out addr houtE4 houtE112, hH3_out addr houtE4 houtE112, hH2_out addr houtE4 houtE112,
        hH1_out addr houtE4, h7a_out addr houtE112,
        h7z_out addr (by simpa only [show E - 72 + 8 * 20 = E + 88 by omega] using houtE 20 (by decide))
                     (by simpa only [show E - 72 + 8 * 21 = E + 96 by omega] using houtE 21 (by decide))
                     (by simpa only [show E - 72 + 8 * 22 = E + 104 by omega] using houtE 22 (by decide)),
        h6_out addr houtE4,
        h5_mem_out addr (fun off hoff => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
          rcases hoff with rfl | rfl | rfl | rfl
          · simpa only [show E - 72 + 8 * 20 = E + 88 by omega] using houtE 20 (by decide)
          · simpa only [show E - 72 + 8 * 21 = E + 96 by omega] using houtE 21 (by decide)
          · simpa only [show E - 72 + 8 * 22 = E + 104 by omega] using houtE 22 (by decide)
          · exact houtE112),
        h4_out_all addr houtE]

end CommitGolfCandidate
