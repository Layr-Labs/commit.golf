import CommitGolfCandidate.FastCommit.Helpers

/-! Lane A, fast S1U1 commit: hardened node body (levels `h = 1..16`).
Owner: A4. Consumed by `Loops.lean` (A5).

Node body = words 166..183 (`fcB_npack` 2, E168, `fcB_npost` 3, E172, `fcB_nh1`, E174, `fcB_nh2`, E176,
`fcB_nh3`, E178, `fcB_nred` 5); 18 steps, 56 cycles, 5 calls. With children at `P` (`x8`, 64 bytes:
`L` at `P`, `R` at `P+32`) and output `O` (`x12`):
  * in-place word-aligned `packPair31`: `sb x20, 63(P)` puts the pack tag `x20 = 15+h` into the
    (zero) top byte of `R`, call `P -> O` (input = `packPair31 L R (0x10 + h - 1)`, see
    `packPair31_ofWords8`), then `sb x0, 63(P)` clears it again;
  * in-place harden at `O`: `sb tag_i, 63(O)` then call `O -> O`, tags `x14..x17 = 32+4h+i`; bytes
    `O+32 .. O+62` must be zero (`ZeroUpper s O`): heap slot `j+1` (not computed yet) or `H`;
  * `ld/remu K/sd` on `O+24` (`fc_reduce17_of_remu`), `O += 32` (`x12`), `P += 64` (`x8`).
The body is entered with `O = slot j` (nodes `j < 2n-1`) and once per level with `O = H` (last node).
Models: a008ce36 `SubroutineProofs.sub_pack_pair31_spec`, `sub_harden4_spec`.

Shared with `Cap.lean`: the in-place pack (`fcN_pack_spec`), the restore block (`fcN_restore_spec`)
and the combined pack + call + restore segment (`fcN_packCall`). -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp OracleSpec

attribute [local irreducible] CommitGolf.Artifact.commitCode CommitGolf.Artifact.commitData

/-! ### Small generic facts -/

theorem fcN_se12_31 : signExtend12 31#12 = BitVec.ofNat 64 31 := by decide
theorem fcN_se12_40 : signExtend12 40#12 = BitVec.ofNat 64 40 := by decide
theorem fcN_se12_48 : signExtend12 48#12 = BitVec.ofNat 64 48 := by decide
theorem fcN_se12_56 : signExtend12 56#12 = BitVec.ofNat 64 56 := by decide
theorem fcN_se12_63 : signExtend12 63#12 = BitVec.ofNat 64 63 := by decide
theorem fcN_sh56 : (56#6).toNat = 56 := rfl

theorem fcN_getMem_setMem_if (s : MachineState) (a a' v : Word) :
    (s.setMem a v).getMem a' = if a' = a then v else s.getMem a' := by
  by_cases h : a' = a
  · subst h; simp
  · simp [h]

/-- Split a matched block into a prefix and a suffix. -/
theorem fcN_bm_split {count : Nat} {packed : Packed count} {b : Nat} {l1 l2 : List Instr}
    (h : BlockMatches packed b (l1 ++ l2)) :
    BlockMatches packed b l1 ∧ BlockMatches packed (b + l1.length) l2 := by
  obtain ⟨hlen, hall⟩ := h
  simp only [List.length_append] at hlen
  refine ⟨⟨by omega, fun i => ?_⟩, ⟨by omega, fun i => ?_⟩⟩
  · have h1 := hall ⟨i.val, by simp only [List.length_append]; omega⟩
    simp only [List.getElem_append_left i.isLt] at h1
    exact h1
  · have h1 := hall ⟨l1.length + i.val, by simp only [List.length_append]; omega⟩
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
    refine Eq.trans ?_ h1
    congr 2
    exact Fin.ext (by dsimp; omega)

theorem FastABI.of_regs {s t : MachineState} (h : FastABI s)
    (h5 : t.getReg .x5 = s.getReg .x5) (h11 : t.getReg .x11 = s.getReg .x11)
    (h13 : t.getReg .x13 = s.getReg .x13) : FastABI t := by
  obtain ⟨a, b, c⟩ := h
  exact ⟨h5.trans a, h11.trans b, h13.trans c⟩

theorem fcN_low56_shl (t : Nat) : Low56Zero (BitVec.ofNat 64 t <<< 56) := by
  unfold Low56Zero
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
    Nat.zero_add, BitVec.getLsbD_zero]
  simp

theorem fcN_mem_lt (n : Nat) (h : n ≤ MEMORY_BYTES) : n < 2 ^ 64 := by
  unfold MEMORY_BYTES at h; omega

/-! ### Word facts for the word-aligned pack -/

/-- The top word of a 248-bit-clean digest is below `2^56`. -/
theorem fcN_word3_lt (R : Digest) (hR : R.extractLsb' 248 8 = 0#8) :
    (wordOf256 R 3).toNat < 2 ^ 56 := by
  have hd : R.toNat < 2 ^ 256 := R.isLt
  have hw3 : (wordOf256 R 3).toNat = R.toNat / 2 ^ 192 := by
    simp only [wordOf256, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    apply Nat.mod_eq_of_lt
    have : R.toNat < 2 ^ 64 * 2 ^ 192 := by
      have hpow : 2 ^ 64 * 2 ^ 192 = 2 ^ 256 := by norm_num
      rw [hpow]; exact hd
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have h0 := congrArg BitVec.toNat hR
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at h0
  have hdiv_lt : R.toNat / 2 ^ 248 < 256 := by
    have : R.toNat < 2 ^ 248 * 256 := by
      have hpow : 2 ^ 248 * 256 = 2 ^ 256 := by norm_num
      rw [hpow]; exact hd
    exact Nat.div_lt_of_lt_mul this
  rw [Nat.mod_eq_of_lt hdiv_lt] at h0
  have h248 : R.toNat < 2 ^ 248 := by
    have h1 := Nat.div_add_mod R.toNat (2 ^ 248)
    have h2 := Nat.mod_lt R.toNat (by positivity : 0 < 2 ^ 248)
    have h0' : R.toNat / 2 ^ 248 = 0 := h0
    rw [h0', Nat.mul_zero, Nat.zero_add] at h1
    linarith
  rw [hw3]
  apply Nat.div_lt_of_lt_mul
  have hpow : 2 ^ 192 * 2 ^ 56 = 2 ^ 248 := by norm_num
  rw [hpow]; exact h248

/-- Clearing the top byte of a word below `2^56` changes nothing. -/
theorem fcN_shl8_shr8 (w : Word64) (hw : w.toNat < 2 ^ 56) : (w <<< 8) >>> 8 = w := by
  apply BitVec.eq_of_toNat_eq
  have hlt : w.toNat * 2 ^ 8 < 2 ^ 64 := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 56 * 2 ^ 8 by norm_num]
    exact Nat.mul_lt_mul_of_pos_right hw (by positivity)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hlt]
  exact Nat.mul_div_cancel _ (by positivity)

/-- Clearing the top byte forgets a tag placed there. -/
theorem fcN_or_tag_shl_shr (w : Word64) (t : Nat) :
    ((w ||| (BitVec.ofNat 64 t <<< 56)) <<< 8) >>> 8 = (w <<< 8) >>> 8 := by
  generalize BitVec.ofNat 64 t = x
  ext i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_or]
  by_cases h : i < 56
  · have h8 : 8 + i < 64 := by omega
    have h56 : ¬ 56 ≤ i := by omega
    simp [h8, h56, BitVec.getLsbD_eq_getElem h8]
  · have h8 : ¬ 8 + i < 64 := by omega
    simp [h8]

/-! ### In-place word-aligned pack (`sb x20, 63(x8)`; `addi x10, x8, 0`; words 166..167, 206..207, 223..224) -/

abbrev fcB_npack : List Instr := fcB_h5_pack
theorem fcB_npack_facts : fcB_npack.length = 2 ∧ fcB_npack.all isLinearInstr = true ∧
    blockCycles fcB_npack = 2 := by decide

theorem fcN_pack_spec (s : MachineState) (P tag : Nat) (htag : tag < 256)
    (hP : P % 8 = 0 ∧ P + 64 ≤ MEMORY_BYTES)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 P) (hx20 : s.getReg .x20 = BitVec.ofNat 64 tag)
    (hLc : (readBuffer s P 32).extractLsb' 248 8 = 0#8)
    (hRc : (readBuffer s (P + 32) 32).extractLsb' 248 8 = 0#8) :
    (∀ (i : Nat) (hi : i < fcB_npack.length),
      memoryArgumentsValid ((fcB_npack.take i).foldl execInstrBr s) fcB_npack[i] = true) ∧
    readBuffer (fcB_npack.foldl execInstrBr s) P 64 =
      packPair31 (readBuffer s P 32) (readBuffer s (P + 32) 32) (BitVec.ofNat 8 tag) ∧
    (fcB_npack.foldl execInstrBr s).getReg .x10 = BitVec.ofNat 64 P ∧
    (∀ r, r ≠ .x10 → (fcB_npack.foldl execInstrBr s).getReg r = s.getReg r) ∧
    (fcB_npack.foldl execInstrBr s).getMem (BitVec.ofNat 64 (P + 56)) =
      s.getMem (BitVec.ofNat 64 (P + 56)) ||| (BitVec.ofNat 64 tag <<< 56) ∧
    (∀ addr, addr ≠ BitVec.ofNat 64 (P + 56) →
      (fcB_npack.foldl execInstrBr s).getMem addr = s.getMem addr) := by
  have hlt : P + 64 < 2 ^ 64 := fcN_mem_lt _ hP.2
  have hsb := fc_execSB s .x8 .x20 0x3f#12 P 63 hx8 fcN_se12_63 (by omega)
  rw [show 8 * ((P + 63) / 8) = P + 56 by omega, show (P + 63) % 8 = 7 by omega] at hsb
  obtain ⟨hsb56, hsbmem, hsbreg, -⟩ := hsb
  have hfold : fcB_npack.foldl execInstrBr s =
      execInstrBr (execInstrBr s (.SB .x8 .x20 0x3f#12)) (.ADDI .x10 .x8 0x0#12) := rfl
  set s1 := execInstrBr s (.SB .x8 .x20 0x3f#12) with hs1
  have hmem2 : ∀ a, (execInstrBr s1 (.ADDI .x10 .x8 0x0#12)).getMem a = s1.getMem a := fun a => by
    simp only [execInstrBr, MachineState.getMem_setPC, setReg_getMem]
  have hreg2 : ∀ r, r ≠ .x10 → (execInstrBr s1 (.ADDI .x10 .x8 0x0#12)).getReg r = s1.getReg r :=
    fun r hr => by
      simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_if]
      simp [hr]
  have hx10 : (execInstrBr s1 (.ADDI .x10 .x8 0x0#12)).getReg .x10 = BitVec.ofNat 64 P := by
    simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, ↓reduceIte, reduceCtorEq]
    rw [hsbreg, hx8, c_se12_0, bv64_add_zero]
  have hR3 : s.getMem (BitVec.ofNat 64 (P + 56)) = wordOf256 (readBuffer s (P + 32) 32) 3 := by
    have := read_digest_word s (P + 32) 3 (by omega) (by decide)
    rw [show P + 32 + 8 * 3 = P + 56 by omega] at this
    exact this.symm
  have h56 : s1.getMem (BitVec.ofNat 64 (P + 56)) =
      s.getMem (BitVec.ofNat 64 (P + 56)) ||| (BitVec.ofNat 64 tag <<< 56) := by
    rw [hsb56, hx20, fc_replaceByte7_ofNat, hR3,
      fcN_shl8_shr8 _ (fcN_word3_lt _ hRc)]
  have hval : ∀ (i : Nat) (hi : i < fcB_npack.length),
      memoryArgumentsValid ((fcB_npack.take i).foldl execInstrBr s) fcB_npack[i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [fcB_npack, fcB_h5_pack, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl
    · refine ⟨by decide, ?_⟩
      rw [hx8, fcN_se12_63, c_ofNat_add]
      exact accessValid_1_of_lt _ (by omega)
    · intro st; rfl
  have ne56 : ∀ a, a < 56 → BitVec.ofNat 64 (P + a) ≠ BitVec.ofNat 64 (P + 56) := fun a ha =>
    bv64_ne_of_lt (by omega) (by omega) (by omega)
  refine ⟨hval, ?_, by rw [hfold]; exact hx10, fun r hr => by rw [hfold, hreg2 r hr, hsbreg],
    by rw [hfold, hmem2]; exact h56, fun addr ha => by rw [hfold, hmem2, hsbmem _ ha]⟩
  have hl : ∀ j < 4, wordOf256 (readBuffer s P 32) j = s.getMem (BitVec.ofNat 64 (P + 8 * j)) :=
    fun j hj => read_digest_word s P j hP.1 hj
  have hr : ∀ j < 4, wordOf256 (readBuffer s (P + 32) 32) j =
      s.getMem (BitVec.ofNat 64 (P + 32 + 8 * j)) :=
    fun j hj => read_digest_word s (P + 32) j (by omega) hj
  rw [← packPair31_ofWords8 _ _ tag hLc hRc htag, hfold, readBuffer_64_eq_ofWords8 _ P hP.1,
    hmem2, hmem2, hmem2, hmem2, hmem2, hmem2, hmem2, hmem2, h56,
    hsbmem _ (by simpa using ne56 0 (by omega)), hsbmem _ (ne56 8 (by omega)),
    hsbmem _ (ne56 16 (by omega)), hsbmem _ (ne56 24 (by omega)), hsbmem _ (ne56 32 (by omega)),
    hsbmem _ (ne56 40 (by omega)), hsbmem _ (ne56 48 (by omega)), hR3]
  simp only [hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide),
    hr 0 (by decide), hr 1 (by decide), hr 2 (by decide)]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd]

/-! ### Restore block (`sb x0, 63(x8)`: clear the tag byte again) -/

def fcN_restore : List Instr :=
  [.SB .x8 .x0 0x3f#12]

theorem fcN_restore_facts : fcN_restore.length = 1 ∧ fcN_restore.all isLinearInstr = true ∧
    blockCycles fcN_restore = 1 := by decide

theorem fcN_restore_spec (t : MachineState) (P : Nat) (hP : P % 8 = 0 ∧ P + 64 ≤ MEMORY_BYTES)
    (hx8 : t.getReg .x8 = BitVec.ofNat 64 P) :
    (∀ (i : Nat) (hi : i < fcN_restore.length),
      memoryArgumentsValid ((fcN_restore.take i).foldl execInstrBr t) fcN_restore[i] = true) ∧
    (fcN_restore.foldl execInstrBr t).getMem (BitVec.ofNat 64 (P + 56)) =
      (t.getMem (BitVec.ofNat 64 (P + 56)) <<< 8) >>> 8 ∧
    (∀ addr, addr ≠ BitVec.ofNat 64 (P + 56) →
      (fcN_restore.foldl execInstrBr t).getMem addr = t.getMem addr) ∧
    (∀ r, (fcN_restore.foldl execInstrBr t).getReg r = t.getReg r) := by
  have hlt : P + 64 < 2 ^ 64 := fcN_mem_lt _ hP.2
  have hsb := fc_execSB t .x8 .x0 0x3f#12 P 63 hx8 fcN_se12_63 (by omega)
  rw [show 8 * ((P + 63) / 8) = P + 56 by omega, show (P + 63) % 8 = 7 by omega] at hsb
  obtain ⟨hsb56, hsbmem, hsbreg, -⟩ := hsb
  have hfold : fcN_restore.foldl execInstrBr t = execInstrBr t (.SB .x8 .x0 0x3f#12) := rfl
  have hval : ∀ (i : Nat) (hi : i < fcN_restore.length),
      memoryArgumentsValid ((fcN_restore.take i).foldl execInstrBr t) fcN_restore[i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [fcN_restore, List.mem_cons, List.not_mem_nil, or_false] at hins
    subst hins
    refine ⟨by decide, ?_⟩
    rw [hx8, fcN_se12_63, c_ofNat_add]
    exact accessValid_1_of_lt _ (by omega)
  refine ⟨hval, ?_, fun addr ha => by rw [hfold]; exact hsbmem _ ha, fun r => by rw [hfold]; exact hsbreg r⟩
  rw [hfold, hsb56, getReg_x0, show (0#64) = BitVec.ofNat 64 0 from rfl, fc_replaceByte7_ofNat]
  simp

/-! ### Pack + call + restore (4 steps, 11 cycles, 1 call) -/

theorem fcN_packCall (oracle : Oracle) (base : Nat) (hi : base + 2 < 298) (hb : base + 4 ≤ 298)
    (hm1 : BlockMatches CommitGolf.Artifact.commitCode base fcB_npack)
    (hdec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨base + 2, hi⟩) =
      some (.base .ECALL))
    (hm2 : BlockMatches CommitGolf.Artifact.commitCode (base + 3) fcN_restore)
    (P O tag : Nat) (htag : tag < 256) (L R : Digest)
    (s : MachineState) (hpc : s.pc = fcPC base) (habi : FastABI s)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 P) (hx12 : s.getReg .x12 = BitVec.ofNat 64 O)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 tag)
    (hP : P % 8 = 0 ∧ P + 64 ≤ MEMORY_BYTES) (hO : O % 8 = 0 ∧ O + 32 ≤ MEMORY_BYTES)
    (hdisj : P + 64 ≤ O ∨ O + 32 ≤ P)
    (hL : readBuffer s P 32 = L) (hR : readBuffer s (P + 32) 32 = R)
    (hLc : L.extractLsb' 248 8 = 0#8) (hRc : R.extractLsb' 248 8 = 0#8) :
    ∃ s', CommitSeg oracle 4 11 1 s s' ∧ s'.pc = fcPC (base + 4) ∧
      (∀ j < 4, s'.getMem (BitVec.ofNat 64 (O + 8 * j)) =
        wordOf256 (oracle.compression (packPair31 L R (BitVec.ofNat 8 tag))) j) ∧
      (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (O + 8 * j)) → s'.getMem addr = s.getMem addr) ∧
      s'.getReg .x10 = BitVec.ofNat 64 P ∧
      (∀ r, r ≠ .x10 → s'.getReg r = s.getReg r) := by
  subst hL hR
  have hR3 : (s.getMem (BitVec.ofNat 64 (P + 56)) <<< 8) >>> 8 = s.getMem (BitVec.ofNat 64 (P + 56)) := by
    have := read_digest_word s (P + 32) 3 (by omega) (by decide)
    rw [show P + 32 + 8 * 3 = P + 56 by omega] at this
    rw [← this]
    exact fcN_shl8_shr8 _ (fcN_word3_lt _ hRc)
  obtain ⟨hval1, hbuf1, h10, hregs1, h56_1, hframe1⟩ :=
    fcN_pack_spec s P tag htag hP hx8 hx20 hLc hRc
  obtain ⟨len1, lin1, cy1⟩ := fcB_npack_facts
  obtain ⟨s1, seg1, hs1, hpc1⟩ := CommitSeg.linear' oracle fcB_npack hm1 lin1
    (by rw [len1]; omega) s hpc hval1
  subst hs1
  rw [len1, cy1] at seg1
  rw [len1] at hpc1
  have habi1 : FastABI (fcB_npack.foldl execInstrBr s) :=
    habi.of_regs (hregs1 _ (by decide)) (hregs1 _ (by decide)) (hregs1 _ (by decide))
  have hx12_1 : (fcB_npack.foldl execInstrBr s).getReg .x12 = BitVec.ofNat 64 O :=
    (hregs1 _ (by decide)).trans hx12
  obtain ⟨s2, seg2, hpc2, hregs2, hout2, hframe2⟩ := CommitSeg.compress oracle hi hdec _ hpc1 habi1
    P O h10 hx12_1 hP.1 hP.2 hO.1 hO.2
  rw [hbuf1] at hout2
  have hx8_2 : s2.getReg .x8 = BitVec.ofNat 64 P := (hregs2 _).trans ((hregs1 _ (by decide)).trans hx8)
  obtain ⟨hval3, r56, hframe3, hregs3⟩ := fcN_restore_spec s2 P hP hx8_2
  obtain ⟨len3, lin3, cy3⟩ := fcN_restore_facts
  obtain ⟨s3, seg3, hs3, hpc3⟩ := CommitSeg.linear' oracle fcN_restore hm2 lin3
    (by rw [len3]; omega) s2 (by rw [hpc2]) hval3
  subst hs3
  rw [len3, cy3] at seg3
  rw [len3] at hpc3
  have hOlt : O + 32 < 2 ^ 64 := fcN_mem_lt _ hO.2
  have hPlt : P + 64 < 2 ^ 64 := fcN_mem_lt _ hP.2
  have hPO : ∀ j < 4, BitVec.ofNat 64 (P + 56) ≠ BitVec.ofNat 64 (O + 8 * j) :=
    fun j hj => bv64_ne_of_lt (by omega) (by omega) (by omega)
  refine ⟨_, (seg1.trans seg2).trans seg3, by rw [hpc3], ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hframe3 _ (fun h => hPO j hj h.symm)]
    exact hout2 j hj
  · intro addr hout
    by_cases hin : addr = BitVec.ofNat 64 (P + 56)
    · subst hin
      rw [r56, hframe2 _ hout, h56_1, fcN_or_tag_shl_shr, hR3]
    · rw [hframe3 _ hin, hframe2 _ hout, hframe1 _ hin]
  · rw [hregs3, hregs2, h10]
  · intro r hr
    rw [hregs3, hregs2, hregs1 r hr]

/-! ### One in-place harden step: `sb tag, 63(O)` then call `O -> O` (2 steps, 9 cycles, 1 call) -/

theorem fcN_hstep (oracle : Oracle) (w : Nat) (hw : w + 1 < 298) (xr : Reg)
    (hm : BlockMatches CommitGolf.Artifact.commitCode w [.SB .x12 xr 0x3f#12])
    (hdec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨w + 1, hw⟩) =
      some (.base .ECALL))
    (t : MachineState) (hpc : t.pc = fcPC w) (habi : FastABI t) (O tag : Nat) (htag : tag < 256)
    (hO : O % 8 = 0 ∧ O + 64 ≤ MEMORY_BYTES)
    (hx10 : t.getReg .x10 = BitVec.ofNat 64 O) (hx12 : t.getReg .x12 = BitVec.ofNat 64 O)
    (hxr : t.getReg xr = BitVec.ofNat 64 tag)
    (y : Digest) (hy : ∀ j < 4, t.getMem (BitVec.ofNat 64 (O + 8 * j)) = wordOf256 y j)
    (hZ : ZeroUpper t O) :
    ∃ t', CommitSeg oracle 2 9 1 t t' ∧ t'.pc = fcPC (w + 2) ∧
      (∀ r, t'.getReg r = t.getReg r) ∧
      (∀ j < 4, t'.getMem (BitVec.ofNat 64 (O + 8 * j)) =
        wordOf256 (oracle.compression (hardenInput y (BitVec.ofNat 8 tag))) j) ∧
      ZeroUpper t' O ∧
      (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (O + 8 * j)) → addr ≠ BitVec.ofNat 64 (O + 56) →
        t'.getMem addr = t.getMem addr) := by
  have hlt : O + 64 < 2 ^ 64 := fcN_mem_lt _ hO.2
  have hval : ∀ (i : Nat) (hi : i < [Instr.SB .x12 xr 0x3f#12].length),
      memoryArgumentsValid (([Instr.SB .x12 xr 0x3f#12].take i).foldl execInstrBr t)
        [Instr.SB .x12 xr 0x3f#12][i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
    subst hins
    refine ⟨by simp [instrDestReg], ?_⟩
    rw [hx12, fcN_se12_63, c_ofNat_add]
    exact accessValid_1_of_lt _ (by omega)
  obtain ⟨t1, seg1, ht1, hpc1⟩ := CommitSeg.linear' oracle [Instr.SB .x12 xr 0x3f#12] hm rfl
    (by simp; omega) t hpc hval
  have ht1' : t1 = execInstrBr t (.SB .x12 xr 0x3f#12) := ht1
  subst ht1'
  have hsb := fc_execSB t .x12 xr 0x3f#12 O 63 hx12 fcN_se12_63 (by omega)
  rw [show 8 * ((O + 63) / 8) = O + 56 by omega, show (O + 63) % 8 = 7 by omega] at hsb
  obtain ⟨hsb56, hsbmem, hsbreg, -⟩ := hsb
  have hneO : ∀ a b, a < 64 → b < 64 → a ≠ b →
      BitVec.ofNat 64 (O + a) ≠ BitVec.ofNat 64 (O + b) := fun a b ha hb hab =>
    bv64_ne_of_lt (by omega) (by omega) (by omega)
  have hOw56 : ∀ j < 4, BitVec.ofNat 64 (O + 8 * j) ≠ BitVec.ofNat 64 (O + 56) :=
    fun j hj => hneO _ _ (by omega) (by omega) (by omega)
  have hy1 : ∀ j < 4, (execInstrBr t (.SB .x12 xr 0x3f#12)).getMem (BitVec.ofNat 64 (O + 8 * j)) =
      wordOf256 y j := fun j hj => by
    rw [hsbmem _ (hOw56 j hj)]; exact hy j hj
  obtain ⟨z32, z40, z48, z56⟩ := hZ
  have h56' : (execInstrBr t (.SB .x12 xr 0x3f#12)).getMem (BitVec.ofNat 64 (O + 56)) =
      BitVec.ofNat 64 tag <<< 56 := by
    rw [hsb56, hxr]; exact fc_replaceByte7_tag _ tag htag z56
  have hin : readBuffer (execInstrBr t (.SB .x12 xr 0x3f#12)) O 64 =
      hardenInput y (BitVec.ofNat 8 tag) :=
    fc_readBuffer64_harden _ O hO.1 y tag htag hy1
      (by rw [hsbmem _ (hneO 32 56 (by omega) (by omega) (by omega))]; exact z32)
      (by rw [hsbmem _ (hneO 40 56 (by omega) (by omega) (by omega))]; exact z40)
      (by rw [hsbmem _ (hneO 48 56 (by omega) (by omega) (by omega))]; exact z48) h56'
  have habi1 : FastABI (execInstrBr t (.SB .x12 xr 0x3f#12)) :=
    habi.of_regs (hsbreg _) (hsbreg _) (hsbreg _)
  obtain ⟨t2, seg2, hpc2, hregs2, hout2, hframe2⟩ := CommitSeg.compress oracle hw hdec _
    (by rw [hpc1]; rfl) habi1 O O
    ((hsbreg _).trans hx10) ((hsbreg _).trans hx12) hO.1 hO.2 hO.1 (by omega)
  rw [hin] at hout2
  have hup : ∀ c, c < 4 → ∀ j < 4, BitVec.ofNat 64 (O + (32 + 8 * c)) ≠ BitVec.ofNat 64 (O + 8 * j) :=
    fun c hc j hj => hneO _ _ (by omega) (by omega) (by omega)
  refine ⟨t2, (seg1.trans seg2).cast rfl (by simp [blockCycles, instructionCycles]) rfl,
    by rw [hpc2], fun r => (hregs2 r).trans (hsbreg r), hout2, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hframe2 _ (fun j hj => by simpa using hup 0 (by decide) j hj),
        hsbmem _ (hneO 32 56 (by omega) (by omega) (by omega))]; exact z32
    · rw [hframe2 _ (fun j hj => by simpa using hup 1 (by decide) j hj),
        hsbmem _ (hneO 40 56 (by omega) (by omega) (by omega))]; exact z40
    · rw [hframe2 _ (fun j hj => by simpa using hup 2 (by decide) j hj),
        hsbmem _ (hneO 48 56 (by omega) (by omega) (by omega))]; exact z48
    · rw [hframe2 _ (fun j hj => by simpa using hup 3 (by decide) j hj), h56']
      exact fcN_low56_shl tag
  · intro addr hout h56
    rw [hframe2 _ hout, hsbmem _ h56]

/-! ### Hardened Phase A Node Body (`h = 1..11`, `140..157`: `18` steps, `56` cy, `5` calls) -/

theorem fc_h5Body_spec (oracle : Oracle) (h : Nat) (hh : 1 ≤ h ∧ h < 12)
    (P O : Nat) (L R : Digest)
    (s : MachineState) (hpc : s.pc = fcPC 140) (habi : FastABI s)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 P) (hx12 : s.getReg .x12 = BitVec.ofNat 64 O)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 FC_K67)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (15 + h))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (32 + 8 * h))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (33 + 8 * h))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (34 + 8 * h))
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 (35 + 8 * h))
    (hP : P % 8 = 0 ∧ P + 64 ≤ MEMORY_BYTES) (hO : O % 8 = 0 ∧ O + 64 ≤ MEMORY_BYTES)
    (hdisj : P + 64 ≤ O ∨ O + 64 ≤ P)
    (hL : readBuffer s P 32 = L) (hR : readBuffer s (P + 32) 32 = R)
    (hLc : L.extractLsb' 248 8 = 0#8) (hRc : R.extractLsb' 248 8 = 0#8)
    (hZ : ZeroUpper s O) :
    ∃ s', CommitSeg oracle 18 56 5 s s' ∧ s'.pc = fcPC 158 ∧
      readBuffer s' O 32 = parentDigest oracle.compression h L R ∧
      ZeroUpper s' O ∧
      s'.getReg .x8 = BitVec.ofNat 64 (P + 64) ∧ s'.getReg .x12 = BitVec.ofNat 64 (O + 32) ∧
      (∀ r, r ∉ [.x6, .x8, .x10, .x12] → s'.getReg r = s.getReg r) ∧
      (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (O + 8 * j)) → addr ≠ BitVec.ofNat 64 (O + 56) →
        s'.getMem addr = s.getMem addr) := by
  have hOlt : O + 64 < 2 ^ 64 := fcN_mem_lt _ hO.2
  have hOne : ∀ a b, a < 64 → b < 64 → a ≠ b →
      BitVec.ofNat 64 (O + a) ≠ BitVec.ofNat 64 (O + b) := fun a b ha hb hab =>
    bv64_ne_of_lt (by omega) (by omega) (by omega)
  have hnpost : fcB_h5_post = fcN_restore ++ ([.ADDI .x10 .x12 0#12] ++ [.SB .x12 .x14 0x3f#12]) := rfl
  have bm_post := fc_bm_h5_post
  rw [hnpost] at bm_post
  obtain ⟨bm_rest, bm_post2⟩ := fcN_bm_split bm_post
  obtain ⟨bm_addi, bm_sb0⟩ := fcN_bm_split bm_post2
  change BlockMatches _ 144 _ at bm_addi
  change BlockMatches _ 145 _ at bm_sb0
  have hnred : fcB_h5_red = [.LD .x6 .x12 0x18#12, .REMU .x6 .x6 .x22, .SD .x12 .x6 0x18#12] ++
      [.ADDI .x12 .x12 0x20#12, .ADDI .x8 .x8 0x40#12] := rfl
  have bm_red := fc_bm_h5_red
  rw [hnred] at bm_red
  obtain ⟨bm_red1, bm_red2⟩ := fcN_bm_split bm_red
  change BlockMatches _ 156 _ at bm_red2
  obtain ⟨s3, seg3, hpc3, hout3, hframe3, _, hregs3⟩ := fcN_packCall oracle 140 (by decide)
    (by decide) fc_bm_h5_pack fc_dec_142 bm_rest P O (15 + h) (by omega) L R s hpc habi hx8 hx12 hx20
    hP ⟨hO.1, by omega⟩ (by omega) hL hR hLc hRc
  obtain ⟨s4, seg4, hs4, hpc4⟩ := CommitSeg.linear' oracle [.ADDI .x10 .x12 0#12] bm_addi rfl
    (by decide) s3 (by rw [hpc3]) (by intro i hi; simp at hi; subst hi; rfl)
  have hs4reg : ∀ r, r ≠ .x10 → s4.getReg r = s3.getReg r := fun r hr => by
    rw [hs4]; exact foldl_execInstrBr_getReg_preserved _ s3 r (reg_not_in_block _ [.x10] (by decide) r (by simpa using hr))
  have hs4mem : ∀ a, s4.getMem a = s3.getMem a := fun a => by rw [hs4]; rfl
  have r4 : ∀ r, r ≠ .x10 → s4.getReg r = s.getReg r := fun r hr => (hs4reg r hr).trans (hregs3 r hr)
  have hx12_4 : s4.getReg .x12 = BitVec.ofNat 64 O := (r4 _ (by decide)).trans hx12
  have hx10_4 : s4.getReg .x10 = BitVec.ofNat 64 O := by
    rw [hs4]; simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, hregs3 .x12 (by decide), hx12, c_se12_0, bv64_add_zero]
  have habi4 : FastABI s4 := habi.of_regs (r4 _ (by decide)) (r4 _ (by decide)) (r4 _ (by decide))
  have hZ4 : ZeroUpper s4 O := by
    obtain ⟨z32, z40, z48, z56⟩ := hZ
    have hup : ∀ c, c < 4 → ∀ j < 4, BitVec.ofNat 64 (O + (32 + 8 * c)) ≠ BitVec.ofNat 64 (O + 8 * j) :=
      fun c hc j hj => hOne _ _ (by omega) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs4mem, hframe3 _ (fun j hj => by simpa using hup 0 (by decide) j hj)]; exact z32
    · rw [hs4mem, hframe3 _ (fun j hj => by simpa using hup 1 (by decide) j hj)]; exact z40
    · rw [hs4mem, hframe3 _ (fun j hj => by simpa using hup 2 (by decide) j hj)]; exact z48
    · rw [hs4mem, hframe3 _ (fun j hj => by simpa using hup 3 (by decide) j hj)]; exact z56
  have hy4 : ∀ j < 4, s4.getMem (BitVec.ofNat 64 (O + 8 * j)) =
      wordOf256 (oracle.compression (packPair31 L R (BitVec.ofNat 8 (15 + h)))) j := fun j hj => by
    rw [hs4mem]; exact hout3 j hj
  obtain ⟨s5, seg5, hpc5, hregs5, hout5, hZ5, hframe5⟩ := fcN_hstep oracle 145 (by decide) .x14
    bm_sb0 fc_dec_146 s4 (by rw [hpc4]; rfl) habi4 O (32 + 8 * h) (by omega) hO hx10_4 hx12_4
    ((r4 _ (by decide)).trans hx14) _ hy4 hZ4
  obtain ⟨s6, seg6, hpc6, hregs6, hout6, hZ6, hframe6⟩ := fcN_hstep oracle 147 (by decide) .x15
    fc_bm_h5_h1 fc_dec_148 s5 hpc5 (habi4.of_regs (hregs5 _) (hregs5 _) (hregs5 _)) O (33 + 8 * h)
    (by omega) hO ((hregs5 _).trans hx10_4) ((hregs5 _).trans hx12_4)
    ((hregs5 _).trans ((r4 _ (by decide)).trans hx15)) _ hout5 hZ5
  have hr6 : ∀ r, s6.getReg r = s4.getReg r := fun r => (hregs6 r).trans (hregs5 r)
  obtain ⟨s7, seg7, hpc7, hregs7, hout7, hZ7, hframe7⟩ := fcN_hstep oracle 149 (by decide) .x16
    fc_bm_h5_h2 fc_dec_150 s6 hpc6 (habi4.of_regs (hr6 _) (hr6 _) (hr6 _)) O (34 + 8 * h)
    (by omega) hO ((hr6 _).trans hx10_4) ((hr6 _).trans hx12_4)
    ((hr6 _).trans ((r4 _ (by decide)).trans hx16)) _ hout6 hZ6
  have hr7 : ∀ r, s7.getReg r = s4.getReg r := fun r => (hregs7 r).trans (hr6 r)
  obtain ⟨s8, seg8, hpc8, hregs8, hout8, hZ8, hframe8⟩ := fcN_hstep oracle 151 (by decide) .x17
    fc_bm_h5_h3 fc_dec_152 s7 hpc7 (habi4.of_regs (hr7 _) (hr7 _) (hr7 _)) O (35 + 8 * h)
    (by omega) hO ((hr7 _).trans hx10_4) ((hr7 _).trans hx12_4)
    ((hr7 _).trans ((r4 _ (by decide)).trans hx17)) _ hout7 hZ7
  have hr8 : ∀ r, s8.getReg r = s4.getReg r := fun r => (hregs8 r).trans (hr7 r)
  have hx12_8 : s8.getReg .x12 = BitVec.ofNat 64 O := (hr8 _).trans hx12_4
  have hx22_8 : s8.getReg .x22 = BitVec.ofNat 64 FC_K67 := (hr8 _).trans ((r4 _ (by decide)).trans hx22)
  set d4 := oracle.compression (hardenInput (oracle.compression (hardenInput (oracle.compression
    (hardenInput (oracle.compression (hardenInput (oracle.compression
      (packPair31 L R (BitVec.ofNat 8 (15 + h)))) (BitVec.ofNat 8 (32 + 8 * h))))
      (BitVec.ofNat 8 (33 + 8 * h)))) (BitVec.ofNat 8 (34 + 8 * h)))) (BitVec.ofNat 8 (35 + 8 * h)))
  have hpd : parentDigest oracle.compression h L R = reduce17 d4 := by
    unfold parentDigest
    rw [if_pos hh.2]
    unfold harden4 harden4Raw
    dsimp only [hardenNRaw]
    rw [show 0x10 + (h - 1) = 15 + h by omega,
        show 0x20 + 8 * h = 32 + 8 * h by omega,
        show 32 + 8 * h + 1 = 33 + 8 * h by omega,
        show 32 + 8 * h + 2 = 34 + 8 * h by omega,
        show 32 + 8 * h + 3 = 35 + 8 * h by omega]
  have hval9 : ∀ (i : Nat) (hi : i < [Instr.LD .x6 .x12 0x18#12, .REMU .x6 .x6 .x22, .SD .x12 .x6 0x18#12].length),
      memoryArgumentsValid (([Instr.LD .x6 .x12 0x18#12, .REMU .x6 .x6 .x22, .SD .x12 .x6 0x18#12].take i).foldl execInstrBr s8)
        [Instr.LD .x6 .x12 0x18#12, .REMU .x6 .x6 .x22, .SD .x12 .x6 0x18#12][i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      rw [hx12_8, c_se12_24, c_ofNat_add]; exact accessValid_8_of_aligned _ (by omega) (by omega)
    · intro _; rfl
    · refine ⟨by decide, ?_⟩
      rw [hx12_8, c_se12_24, c_ofNat_add]; exact accessValid_8_of_aligned _ (by omega) (by omega)
  obtain ⟨s9, seg9, hs9, hpc9⟩ := CommitSeg.linear' oracle _ bm_red1 rfl (by decide) s8 (by rw [hpc8]) hval9
  have h9_24 : s9.getMem (BitVec.ofNat 64 (O + 24)) = rv64_remu (wordOf256 d4 3) (BitVec.ofNat 64 FC_K67) := by
    have := hout8 3 (by decide)
    rw [hs9]; simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, MachineState.getMem_setPC,
      hx12_8, hx22_8, c_se12_24, c_ofNat_add, MachineState.getMem_setMem_eq]
    rw [← this]
  have h9mem : ∀ a, a ≠ BitVec.ofNat 64 (O + 24) → s9.getMem a = s8.getMem a := fun a ha => by
    rw [hs9]; apply foldl_execInstrBr_getMem_outside_sd .x12 [24] _ s8 a (by decide)
    intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; subst hoff
    rw [hx12_8, c_ofNat_add]; exact ha
  have h9reg : ∀ r, r ≠ .x6 → s9.getReg r = s8.getReg r := fun r hr => by
    rw [hs9]; exact foldl_execInstrBr_getReg_preserved _ s8 r (reg_not_in_block _ [.x6] (by decide) r (by simpa using hr))
  obtain ⟨s10, seg10, hs10, hpc10⟩ := CommitSeg.linear' oracle _ bm_red2 rfl (by decide) s9
    (by rw [hpc9]; rfl) (by intro i hi; simp at hi; interval_cases i <;> rfl)
  have h10mem : ∀ a, s10.getMem a = s9.getMem a := fun a => by rw [hs10]; rfl
  have h10reg : ∀ r, r ≠ .x8 → r ≠ .x12 → s10.getReg r = s9.getReg r := fun r h8 h12 => by
    rw [hs10]; exact foldl_execInstrBr_getReg_preserved _ s9 r (reg_not_in_block _ [.x12, .x8] (by decide) r (by simp [h8, h12]))
  have hr10 : ∀ r, r ∉ [.x6, .x8, .x10, .x12] → s10.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [h10reg r hr.2.1 hr.2.2.2, h9reg r hr.1, hr8, r4 r hr.2.2.1]
  have hframe10 : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (O + 8 * j)) →
      addr ≠ BitVec.ofNat 64 (O + 56) → s10.getMem addr = s.getMem addr := fun addr hout h56 => by
    rw [h10mem, h9mem _ (by simpa using hout 3 (by decide)), hframe8 _ hout h56, hframe7 _ hout h56,
      hframe6 _ hout h56, hframe5 _ hout h56, hs4mem, hframe3 _ hout]
  refine ⟨s10, ((((((((seg3.trans seg4).trans seg5).trans seg6).trans seg7).trans seg8).trans
    seg9).trans seg10).cast rfl (by simp [blockCycles, instructionCycles]) rfl), ?_, ?_, ?_, ?_, ?_,
    hr10, hframe10⟩
  · rw [hpc10]; rfl
  · have e0 := hout8 0 (by decide); have e1 := hout8 1 (by decide); have e2 := hout8 2 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at e0 e1 e2
    rw [hpd, readBuffer_32_eq_ofWords4 _ O hO.1, h10mem, h10mem, h10mem, h10mem, h9_24,
      h9mem _ (by simpa using hOne 0 24 (by omega) (by omega) (by omega)),
      h9mem _ (hOne 8 24 (by omega) (by omega) (by omega)),
      h9mem _ (hOne 16 24 (by omega) (by omega) (by omega)), e0, e1, e2, fc_reduce67_of_remu d4]
  · obtain ⟨z32, z40, z48, z56⟩ := hZ8
    have hne24 : ∀ c, c < 4 → BitVec.ofNat 64 (O + (32 + 8 * c)) ≠ BitVec.ofNat 64 (O + 24) :=
      fun c hc => hOne _ _ (by omega) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h10mem, h9mem _ (by simpa using hne24 0 (by decide))]; exact z32
    · rw [h10mem, h9mem _ (by simpa using hne24 1 (by decide))]; exact z40
    · rw [h10mem, h9mem _ (by simpa using hne24 2 (by decide))]; exact z48
    · rw [h10mem, h9mem _ (by simpa using hne24 3 (by decide))]; exact z56
  · rw [hs10]; simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte]
    rw [h9reg _ (by decide), hr8, r4 _ (by decide), hx8, c_se12_64, c_ofNat_add]
  · rw [hs10]; simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte]
    rw [h9reg _ (by decide), hx12_8, c_se12_32, c_ofNat_add]

/-! ### Hardened Phase B Node Body (`h = 12..16`, `188..207`: `20` steps, `65` cy, `6` calls) -/

theorem fc_h6Body_spec (oracle : Oracle) (h : Nat) (hh : 12 ≤ h ∧ h ≤ CAP_START)
    (P O : Nat) (L R : Digest)
    (s : MachineState) (hpc : s.pc = fcPC 188) (habi : FastABI s)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 P) (hx12 : s.getReg .x12 = BitVec.ofNat 64 O)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 FC_K47)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (15 + h))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (32 + 8 * h))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (33 + 8 * h))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (34 + 8 * h))
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 (35 + 8 * h))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (36 + 8 * h))
    (hP : P % 8 = 0 ∧ P + 64 ≤ MEMORY_BYTES) (hO : O % 8 = 0 ∧ O + 64 ≤ MEMORY_BYTES)
    (hdisj : P + 64 ≤ O ∨ O + 64 ≤ P)
    (hL : readBuffer s P 32 = L) (hR : readBuffer s (P + 32) 32 = R)
    (hLc : L.extractLsb' 248 8 = 0#8) (hRc : R.extractLsb' 248 8 = 0#8)
    (hZ : ZeroUpper s O) :
    ∃ s', CommitSeg oracle 20 65 6 s s' ∧ s'.pc = fcPC 208 ∧
      readBuffer s' O 32 = parentDigest oracle.compression h L R ∧
      ZeroUpper s' O ∧
      s'.getReg .x8 = BitVec.ofNat 64 (P + 64) ∧ s'.getReg .x12 = BitVec.ofNat 64 (O + 32) ∧
      (∀ r, r ∉ [.x6, .x8, .x10, .x12] → s'.getReg r = s.getReg r) ∧
      (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (O + 8 * j)) → addr ≠ BitVec.ofNat 64 (O + 56) →
        s'.getMem addr = s.getMem addr) := by
  have hcap : CAP_START = 16 := rfl
  have hOlt : O + 64 < 2 ^ 64 := fcN_mem_lt _ hO.2
  have hOne : ∀ a b, a < 64 → b < 64 → a ≠ b →
      BitVec.ofNat 64 (O + a) ≠ BitVec.ofNat 64 (O + b) := fun a b ha hb hab =>
    bv64_ne_of_lt (by omega) (by omega) (by omega)
  have hpack_eq : fcB_h6_pack = fcB_npack := rfl
  have bm_pack := fc_bm_h6_pack; rw [hpack_eq] at bm_pack
  have hnpost : fcB_h6_post = fcN_restore ++ ([.ADDI .x10 .x12 0#12] ++ [.SB .x12 .x14 0x3f#12]) := rfl
  have bm_post := fc_bm_h6_post; rw [hnpost] at bm_post
  obtain ⟨bm_rest, bm_post2⟩ := fcN_bm_split bm_post
  obtain ⟨bm_addi, bm_sb0⟩ := fcN_bm_split bm_post2
  change BlockMatches _ 192 _ at bm_addi
  change BlockMatches _ 193 _ at bm_sb0
  have hnred : fcB_h6_red = [.LD .x6 .x12 0x18#12, .REMU .x6 .x6 .x22, .SD .x12 .x6 0x18#12] ++
      [.ADDI .x12 .x12 0x20#12, .ADDI .x8 .x8 0x40#12] := rfl
  have bm_red := fc_bm_h6_red; rw [hnred] at bm_red
  obtain ⟨bm_red1, bm_red2⟩ := fcN_bm_split bm_red
  change BlockMatches _ 206 _ at bm_red2
  obtain ⟨s3, seg3, hpc3, hout3, hframe3, _, hregs3⟩ := fcN_packCall oracle 188 (by decide)
    (by decide) bm_pack fc_dec_190 bm_rest P O (15 + h) (by omega) L R s hpc habi hx8 hx12 hx20
    hP ⟨hO.1, by omega⟩ (by omega) hL hR hLc hRc
  obtain ⟨s4, seg4, hs4, hpc4⟩ := CommitSeg.linear' oracle [.ADDI .x10 .x12 0#12] bm_addi rfl
    (by decide) s3 (by rw [hpc3]) (by intro i hi; simp at hi; subst hi; rfl)
  have hs4reg : ∀ r, r ≠ .x10 → s4.getReg r = s3.getReg r := fun r hr => by
    rw [hs4]; exact foldl_execInstrBr_getReg_preserved _ s3 r (reg_not_in_block _ [.x10] (by decide) r (by simpa using hr))
  have hs4mem : ∀ a, s4.getMem a = s3.getMem a := fun a => by rw [hs4]; rfl
  have r4 : ∀ r, r ≠ .x10 → s4.getReg r = s.getReg r := fun r hr => (hs4reg r hr).trans (hregs3 r hr)
  have hx12_4 : s4.getReg .x12 = BitVec.ofNat 64 O := (r4 _ (by decide)).trans hx12
  have hx10_4 : s4.getReg .x10 = BitVec.ofNat 64 O := by
    rw [hs4]; simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, hregs3 .x12 (by decide), hx12, c_se12_0, bv64_add_zero]
  have habi4 : FastABI s4 := habi.of_regs (r4 _ (by decide)) (r4 _ (by decide)) (r4 _ (by decide))
  have hZ4 : ZeroUpper s4 O := by
    obtain ⟨z32, z40, z48, z56⟩ := hZ
    have hup : ∀ c, c < 4 → ∀ j < 4, BitVec.ofNat 64 (O + (32 + 8 * c)) ≠ BitVec.ofNat 64 (O + 8 * j) :=
      fun c hc j hj => hOne _ _ (by omega) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs4mem, hframe3 _ (fun j hj => by simpa using hup 0 (by decide) j hj)]; exact z32
    · rw [hs4mem, hframe3 _ (fun j hj => by simpa using hup 1 (by decide) j hj)]; exact z40
    · rw [hs4mem, hframe3 _ (fun j hj => by simpa using hup 2 (by decide) j hj)]; exact z48
    · rw [hs4mem, hframe3 _ (fun j hj => by simpa using hup 3 (by decide) j hj)]; exact z56
  have hy4 : ∀ j < 4, s4.getMem (BitVec.ofNat 64 (O + 8 * j)) =
      wordOf256 (oracle.compression (packPair31 L R (BitVec.ofNat 8 (15 + h)))) j := fun j hj => by
    rw [hs4mem]; exact hout3 j hj
  obtain ⟨s5, seg5, hpc5, hregs5, hout5, hZ5, hframe5⟩ := fcN_hstep oracle 193 (by decide) .x14
    bm_sb0 fc_dec_194 s4 (by rw [hpc4]; rfl) habi4 O (32 + 8 * h) (by omega) hO hx10_4 hx12_4
    ((r4 _ (by decide)).trans hx14) _ hy4 hZ4
  obtain ⟨s6, seg6, hpc6, hregs6, hout6, hZ6, hframe6⟩ := fcN_hstep oracle 195 (by decide) .x15
    fc_bm_h6_h1 fc_dec_196 s5 hpc5 (habi4.of_regs (hregs5 _) (hregs5 _) (hregs5 _)) O (33 + 8 * h)
    (by omega) hO ((hregs5 _).trans hx10_4) ((hregs5 _).trans hx12_4)
    ((hregs5 _).trans ((r4 _ (by decide)).trans hx15)) _ hout5 hZ5
  have hr6 : ∀ r, s6.getReg r = s4.getReg r := fun r => (hregs6 r).trans (hregs5 r)
  obtain ⟨s7, seg7, hpc7, hregs7, hout7, hZ7, hframe7⟩ := fcN_hstep oracle 197 (by decide) .x16
    fc_bm_h6_h2 fc_dec_198 s6 hpc6 (habi4.of_regs (hr6 _) (hr6 _) (hr6 _)) O (34 + 8 * h)
    (by omega) hO ((hr6 _).trans hx10_4) ((hr6 _).trans hx12_4)
    ((hr6 _).trans ((r4 _ (by decide)).trans hx16)) _ hout6 hZ6
  have hr7 : ∀ r, s7.getReg r = s4.getReg r := fun r => (hregs7 r).trans (hr6 r)
  obtain ⟨s8, seg8, hpc8, hregs8, hout8, hZ8, hframe8⟩ := fcN_hstep oracle 199 (by decide) .x17
    fc_bm_h6_h3 fc_dec_200 s7 hpc7 (habi4.of_regs (hr7 _) (hr7 _) (hr7 _)) O (35 + 8 * h)
    (by omega) hO ((hr7 _).trans hx10_4) ((hr7 _).trans hx12_4)
    ((hr7 _).trans ((r4 _ (by decide)).trans hx17)) _ hout7 hZ7
  have hr8 : ∀ r, s8.getReg r = s4.getReg r := fun r => (hregs8 r).trans (hr7 r)
  obtain ⟨s8b, seg8b, hpc8b, hregs8b, hout8b, hZ8b, hframe8b⟩ := fcN_hstep oracle 201 (by decide) .x28
    fc_bm_h6_h4 fc_dec_202 s8 hpc8 (habi4.of_regs (hr8 _) (hr8 _) (hr8 _)) O (36 + 8 * h)
    (by omega) hO ((hr8 _).trans hx10_4) ((hr8 _).trans hx12_4)
    ((hr8 _).trans ((r4 _ (by decide)).trans hx28)) _ hout8 hZ8
  have hr8b : ∀ r, s8b.getReg r = s4.getReg r := fun r => (hregs8b r).trans (hr8 r)
  have hx12_8 : s8b.getReg .x12 = BitVec.ofNat 64 O := (hr8b _).trans hx12_4
  have hx22_8 : s8b.getReg .x22 = BitVec.ofNat 64 FC_K47 := (hr8b _).trans ((r4 _ (by decide)).trans hx22)
  set d5 := oracle.compression (hardenInput (oracle.compression (hardenInput (oracle.compression
    (hardenInput (oracle.compression (hardenInput (oracle.compression (hardenInput
      (oracle.compression (packPair31 L R (BitVec.ofNat 8 (15 + h)))) (BitVec.ofNat 8 (32 + 8 * h))))
      (BitVec.ofNat 8 (33 + 8 * h)))) (BitVec.ofNat 8 (34 + 8 * h))))
      (BitVec.ofNat 8 (35 + 8 * h)))) (BitVec.ofNat 8 (36 + 8 * h)))
  have hpd : parentDigest oracle.compression h L R = reduce47 d5 := by
    unfold parentDigest
    simp only [show ¬ (h < 12) by omega, ↓reduceIte, harden5]
    apply congrArg reduce47
    simp only [d5, harden5Raw, harden4Raw,
      show 32 + 8 * h + 1 = 33 + 8 * h by omega,
      show 32 + 8 * h + 2 = 34 + 8 * h by omega, show 32 + 8 * h + 3 = 35 + 8 * h by omega,
      show 32 + 8 * h + 4 = 36 + 8 * h by omega]
    rw [show 16 + (h - 1) = 15 + h by omega]
  have hval9 : ∀ (i : Nat) (hi : i < [Instr.LD .x6 .x12 0x18#12, .REMU .x6 .x6 .x22, .SD .x12 .x6 0x18#12].length),
      memoryArgumentsValid (([Instr.LD .x6 .x12 0x18#12, .REMU .x6 .x6 .x22, .SD .x12 .x6 0x18#12].take i).foldl execInstrBr s8b)
        [Instr.LD .x6 .x12 0x18#12, .REMU .x6 .x6 .x22, .SD .x12 .x6 0x18#12][i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      rw [hx12_8, c_se12_24, c_ofNat_add]; exact accessValid_8_of_aligned _ (by omega) (by omega)
    · intro _; rfl
    · refine ⟨by decide, ?_⟩
      rw [hx12_8, c_se12_24, c_ofNat_add]; exact accessValid_8_of_aligned _ (by omega) (by omega)
  obtain ⟨s9, seg9, hs9, hpc9⟩ := CommitSeg.linear' oracle _ bm_red1 rfl (by decide) s8b (by rw [hpc8b]) hval9
  have h9_24 : s9.getMem (BitVec.ofNat 64 (O + 24)) = rv64_remu (wordOf256 d5 3) (BitVec.ofNat 64 FC_K47) := by
    have := hout8b 3 (by decide)
    rw [hs9]; simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, MachineState.getMem_setPC,
      hx12_8, hx22_8, c_se12_24, c_ofNat_add, MachineState.getMem_setMem_eq]
    rw [← this]
  have h9mem : ∀ a, a ≠ BitVec.ofNat 64 (O + 24) → s9.getMem a = s8b.getMem a := fun a ha => by
    rw [hs9]; apply foldl_execInstrBr_getMem_outside_sd .x12 [24] _ s8b a (by decide)
    intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; subst hoff
    rw [hx12_8, c_ofNat_add]; exact ha
  have h9reg : ∀ r, r ≠ .x6 → s9.getReg r = s8b.getReg r := fun r hr => by
    rw [hs9]; exact foldl_execInstrBr_getReg_preserved _ s8b r (reg_not_in_block _ [.x6] (by decide) r (by simpa using hr))
  obtain ⟨s10, seg10, hs10, hpc10⟩ := CommitSeg.linear' oracle _ bm_red2 rfl (by decide) s9
    (by rw [hpc9]; rfl) (by intro i hi; simp at hi; interval_cases i <;> rfl)
  have h10mem : ∀ a, s10.getMem a = s9.getMem a := fun a => by rw [hs10]; rfl
  have h10reg : ∀ r, r ≠ .x8 → r ≠ .x12 → s10.getReg r = s9.getReg r := fun r h8 h12 => by
    rw [hs10]; exact foldl_execInstrBr_getReg_preserved _ s9 r (reg_not_in_block _ [.x12, .x8] (by decide) r (by simp [h8, h12]))
  have hr10 : ∀ r, r ∉ [.x6, .x8, .x10, .x12] → s10.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [h10reg r hr.2.1 hr.2.2.2, h9reg r hr.1, hr8b, r4 r hr.2.2.1]
  have hframe10 : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (O + 8 * j)) →
      addr ≠ BitVec.ofNat 64 (O + 56) → s10.getMem addr = s.getMem addr := fun addr hout h56 => by
    rw [h10mem, h9mem _ (by simpa using hout 3 (by decide)), hframe8b _ hout h56, hframe8 _ hout h56,
      hframe7 _ hout h56, hframe6 _ hout h56, hframe5 _ hout h56, hs4mem, hframe3 _ hout]
  refine ⟨s10, (((((((((seg3.trans seg4).trans seg5).trans seg6).trans seg7).trans seg8).trans
    seg8b).trans seg9).trans seg10).cast rfl (by simp [blockCycles, instructionCycles]) rfl), ?_, ?_, ?_, ?_, ?_,
    hr10, hframe10⟩
  · rw [hpc10]; rfl
  · have e0 := hout8b 0 (by decide); have e1 := hout8b 1 (by decide); have e2 := hout8b 2 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at e0 e1 e2
    rw [hpd, readBuffer_32_eq_ofWords4 _ O hO.1, h10mem, h10mem, h10mem, h10mem, h9_24,
      h9mem _ (by simpa using hOne 0 24 (by omega) (by omega) (by omega)),
      h9mem _ (hOne 8 24 (by omega) (by omega) (by omega)),
      h9mem _ (hOne 16 24 (by omega) (by omega) (by omega)), e0, e1, e2, fc_reduce47_of_remu d5]
  · obtain ⟨z32, z40, z48, z56⟩ := hZ8b
    have hne24 : ∀ c, c < 4 → BitVec.ofNat 64 (O + (32 + 8 * c)) ≠ BitVec.ofNat 64 (O + 24) :=
      fun c hc => hOne _ _ (by omega) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h10mem, h9mem _ (by simpa using hne24 0 (by decide))]; exact z32
    · rw [h10mem, h9mem _ (by simpa using hne24 1 (by decide))]; exact z40
    · rw [h10mem, h9mem _ (by simpa using hne24 2 (by decide))]; exact z48
    · rw [h10mem, h9mem _ (by simpa using hne24 3 (by decide))]; exact z56
  · rw [hs10]; simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte]
    rw [h9reg _ (by decide), hr8b, r4 _ (by decide), hx8, c_se12_64, c_ofNat_add]
  · rw [hs10]; simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte]
    rw [h9reg _ (by decide), hx12_8, c_se12_32, c_ofNat_add]

end CommitGolfCandidate
