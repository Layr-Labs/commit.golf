import CommitGolfCandidate.Opening.CodecHelpers

/-! Full 3-radix codec (`287..473 -> halt`) and Phase 3 (`126..146`) for Beta-Clean `opening`. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp

attribute [local irreducible] CommitGolf.Artifact.openingCode CommitGolf.Artifact.openingData

/-! ### Byte-Slice Concatenation & Chunk-Byte Indexing Helpers -/

theorem o_bytes_append {s1 s2 : MachineState} {base : Nat} {xs ys : List Byte}
    (h1 : ∀ j (hj : j < xs.length), s1.getByte (BitVec.ofNat 64 (base + j)) = xs[j])
    (h2 : ∀ k (hk : k < ys.length), s2.getByte (BitVec.ofNat 64 (base + xs.length + k)) = ys[k])
    (hout : ∀ j, j < xs.length → s2.getByte (BitVec.ofNat 64 (base + j)) = s1.getByte (BitVec.ofNat 64 (base + j))) :
    ∀ j (hj : j < (xs ++ ys).length), s2.getByte (BitVec.ofNat 64 (base + j)) = (xs ++ ys)[j] := by
  intro j hj
  by_cases hlt : j < xs.length
  · rw [List.getElem_append_left hlt, hout j hlt]
    exact h1 j hlt
  · rw [List.getElem_append_right (by omega)]
    have hk : j - xs.length < ys.length := by rw [List.length_append] at hj; omega
    rw [show base + j = base + xs.length + (j - xs.length) by omega]
    exact h2 (j - xs.length) hk

theorem o_flatMap_const_len {α : Type} (l : List α) (f : α → List Byte) (w : Nat)
    (hlen : ∀ a ∈ l, (f a).length = w) :
    (l.flatMap f).length = w * l.length := by
  rw [List.length_flatMap]
  have hm : (l.map fun a => (f a).length) = l.map (fun _ => w) := List.map_congr_left hlen
  rw [hm, o_list_sum_const, Nat.mul_comm]

theorem o_flatMap_const_get {α : Type} (l : List α) (f : α → List Byte) (w : Nat)
    (hw : 0 < w) (hlen : ∀ a ∈ l, (f a).length = w)
    (k : Nat) (hk : k < (l.flatMap f).length) :
    (l.flatMap f)[k]'hk =
      (f (l[k / w]'(by
        have htot := o_flatMap_const_len l f w hlen
        rw [htot] at hk; exact Nat.div_lt_of_lt_mul hk)))[k % w]'(by
          rw [hlen _ (List.getElem_mem _)]; exact Nat.mod_lt _ hw) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    have ha : (f a).length = w := hlen a (by simp)
    by_cases hlt : k < w
    · rw [List.getElem_append_left (by omega)]
      simp only [Nat.div_eq_of_lt hlt, List.getElem_cons_zero, Nat.mod_eq_of_lt hlt]
    · rw [List.getElem_append_right (by omega)]
      have hk' : k - w < (rest.flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append, ha] at hk; omega
      simp only [ha]
      rw [ih (fun x hx => hlen x (by simp [hx])) (k - w) hk']
      have hdiv : k / w = (k - w) / w + 1 := by
        have h1 : k = (k - w) + w := by omega
        conv_lhs => rw [h1, Nat.add_div_right _ hw]
      have hmod : k % w = (k - w) % w := by
        have h1 : k = (k - w) + w := by omega
        conv_lhs => rw [h1, Nat.add_mod_right]
      simp only [hdiv, hmod, List.getElem_cons_succ]

/-! ### Exact Beta-Clean Codec Output, Steps, and Cycles -/

def codecFull (ml0 ml5 : Nat) (saltBytes : List Byte) (salt5 : List Nat)
    (lowSibs capSibs : List Digest) : List Byte :=
  let topDigits := lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128
  let top0 := topDigits.take ml0
  let top5 := (topDigits.drop ml0).take ml5
  let top6 := topDigits.drop (ml0 + ml5)
  let c21 := fullChunks21 top0
  let c67 := fullChunks67 top5
  let c47 := fullChunks47 top6
  saltBytes ++ (lowSibs.flatMap fun d => digestToBytes 28 d) ++
    c21.flatMap chunk21 ++
    ((top0.drop (9 * (top0.length / 9))).map fun d => BitVec.ofNat 8 d) ++
    c67.flatMap chunkLow ++
    ((top5.drop (15 * (top5.length / 15))).map fun d => BitVec.ofNat 8 d) ++
    c47.flatMap chunk47 ++
    ((top6.drop (10 * (top6.length / 10))).map fun d => BitVec.ofNat 8 d) ++
    pack5 salt5 ++
    pack3 ((lowSibs.map fun d => (d.toNat / 2 ^ 224) % 8) ++ c67.map chunkHigh) ++
    (capSibs.flatMap fun d => digestToBytes 32 d)

theorem codecFull_eq_specEncodeProof (ml0 ml5 : Nat) (salts : List Salt) (hne : salts ≠ [])
    (lowSibs capSibs : List Digest) :
    codecFull ml0 ml5
      (salts.flatMap fun s => natToBytesLE 14 (s.toNat % 2 ^ 112))
      (salts.map fun s => s.toNat / 2 ^ 112)
      lowSibs capSibs =
    specEncodeProof ml0 ml5 salts lowSibs capSibs := by
  cases salts with
  | nil => exact absurd rfl hne
  | cons s rest =>
    unfold codecFull specEncodeProof
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.append_assoc]

def codecSteps (k ml0 ml5 ml6 mh : Nat) : Nat :=
  5 + (112 * (ml0 / 9) + 1) + (10 * (ml0 % 9) + 1) +
  11 + (239 * (ml5 / 15) + 1) + (10 * (ml5 % 15) + 1) +
  6 + (132 * (ml6 / 10) + 1) + (10 * (ml6 % 10) + 1) +
  5 + (13 * k + 7) + (13 * (ml0 + ml5 + ml6 + ml5 / 15) + 12) + (199 * mh + 5)

def codecCycles (k ml0 ml5 ml6 mh : Nat) : Nat :=
  8 + (139 * (ml0 / 9) + 1) + (10 * (ml0 % 9) + 1) +
  14 + (290 * (ml5 / 15) + 1) + (10 * (ml5 % 15) + 1) +
  9 + (162 * (ml6 / 10) + 1) + (10 * (ml6 % 10) + 1) +
  5 + (8 * k + 5 * ((5 * k + 7) / 8) + 7) +
  (8 * (ml0 + ml5 + ml6 + ml5 / 15) + 5 * ((3 * (ml0 + ml5 + ml6 + ml5 / 15) + 7) / 8) + 12) +
  (199 * mh + 5)

theorem codecFull_length (ml0 ml5 : Nat) (saltBytes : List Byte) (salt5 : List Nat)
    (lowSibs capSibs : List Digest) (hsplit : ml0 + ml5 ≤ lowSibs.length) :
    (codecFull ml0 ml5 saltBytes salt5 lowSibs capSibs).length =
      saltBytes.length + 28 * lowSibs.length +
        5 * (ml0 / 9) + ml0 % 9 +
        11 * (ml5 / 15) + ml5 % 15 +
        7 * ((lowSibs.length - ml0 - ml5) / 10) + (lowSibs.length - ml0 - ml5) % 10 +
        (5 * salt5.length + 7) / 8 +
        (3 * (lowSibs.length + ml5 / 15) + 7) / 8 +
        32 * capSibs.length := by
  unfold codecFull
  set topDigits := lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128
  have htd : topDigits.length = lowSibs.length := List.length_map _
  have ht0 : (topDigits.take ml0).length = ml0 := by rw [List.length_take, htd]; omega
  have ht5 : ((topDigits.drop ml0).take ml5).length = ml5 := by rw [List.length_take, List.length_drop, htd]; omega
  have ht6 : (topDigits.drop (ml0 + ml5)).length = lowSibs.length - ml0 - ml5 := by rw [List.length_drop, htd]; omega
  have hl28 : (lowSibs.flatMap (digestToBytes 28)).length = 28 * lowSibs.length :=
    o_flatMap_const_len lowSibs _ 28 (fun _ _ => by simp [digestToBytes])
  have hc21 : ((fullChunks21 (topDigits.take ml0)).flatMap chunk21).length = 5 * (ml0 / 9) := by
    rw [o_flatMap_const_len _ _ 5 (fun _ _ => chunk21_length _), fullChunks21, fullChunksOf_length, ht0]
  have htl21 : (((topDigits.take ml0).drop (9 * ((topDigits.take ml0).length / 9))).map fun d => BitVec.ofNat 8 d).length = ml0 % 9 := by
    rw [List.length_map, List.length_drop, ht0]; omega
  have hc67_len : (fullChunks67 ((topDigits.drop ml0).take ml5)).length = ml5 / 15 := by
    rw [fullChunks67, fullChunksOf_length, ht5]
  have hc67 : ((fullChunks67 ((topDigits.drop ml0).take ml5)).flatMap chunkLow).length = 11 * (ml5 / 15) := by
    rw [o_flatMap_const_len _ _ 11 (fun _ _ => chunkLow_length _), hc67_len]
  have htl67 : ((((topDigits.drop ml0).take ml5).drop (15 * (((topDigits.drop ml0).take ml5).length / 15))).map fun d => BitVec.ofNat 8 d).length = ml5 % 15 := by
    rw [List.length_map, List.length_drop, ht5]; omega
  have hc47 : ((fullChunks47 (topDigits.drop (ml0 + ml5))).flatMap chunk47).length = 7 * ((lowSibs.length - ml0 - ml5) / 10) := by
    rw [o_flatMap_const_len _ _ 7 (fun _ _ => chunk47_length _), fullChunks47, fullChunksOf_length, ht6]
  have htl47 : (((topDigits.drop (ml0 + ml5)).drop (10 * ((topDigits.drop (ml0 + ml5)).length / 10))).map fun d => BitVec.ofNat 8 d).length = (lowSibs.length - ml0 - ml5) % 10 := by
    rw [List.length_map, List.length_drop, ht6]; omega
  have hb5 : (pack5 salt5).length = (5 * salt5.length + 7) / 8 := pack5_length salt5
  have hb3 : (pack3 ((lowSibs.map fun d => (d.toNat / 2 ^ 224) % 8) ++ (fullChunks67 ((topDigits.drop ml0).take ml5)).map chunkHigh)).length =
      (3 * (lowSibs.length + ml5 / 15) + 7) / 8 := by
    rw [pack3_length, List.length_append, List.length_map, List.length_map, hc67_len]
  have hc32 : (capSibs.flatMap (digestToBytes 32)).length = 32 * capSibs.length :=
    o_flatMap_const_len capSibs _ 32 (fun _ _ => by simp [digestToBytes])
  simp only [List.length_append, hl28, hc21, htl21, hc67, htl67, hc47, htl47, hb5, hb3, hc32]

/-! ### Modular Stage Lemmas for `open_codec_spec` (`287..473 -> halt`) -/

private theorem open_stage_o21_cps {b : Nat} (ml0 : Nat) (lowSibs : List Digest)
    (hml0 : ml0 ≤ lowSibs.length) (hlow_len : lowSibs.length < LENGTH)
    (pre0 : List Byte) (hbd : pre0.length + 5 * (ml0 / 9) + ml0 % 9 ≤ 48 * LENGTH)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 287))
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 ml0)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + pre0.length))
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW)
    (hpre : ∀ j (hj : j < pre0.length), state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = pre0[j])
    (hlow : ∀ s (hs : s < lowSibs.length), readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s])
    {P : Execution → Prop}
    (hcont : ∀ s3,
      let topDigits := lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128
      let top0 := topDigits.take ml0
      let pre2 := (pre0 ++ (fullChunks21 top0).flatMap chunk21) ++
        (top0.drop (9 * (top0.length / 9))).map fun d => BitVec.ofNat 8 d
      s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 326) →
      s3.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + pre2.length) →
      (∀ r, r ∉ [.x6, .x7, .x10, .x12, .x13, .x14, .x20, .x21, .x22, .x25] → s3.getReg r = state.getReg r) →
      (∀ j (hj : j < pre2.length), s3.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = pre2[j]) →
      (∀ a < 2 ^ 64, OPEN_SCRATCH_LOW ≤ a → s3.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      (∀ a < 2 ^ 64, OPEN_SCRATCH_LOW ≤ a → s3.getByte (BitVec.ofNat 64 a) = state.getByte (BitVec.ofNat 64 a)) →
      OpenReachLe b s3 (fun e => P (e.charge (8 + (139 * (ml0 / 9) + 1) + (10 * (ml0 % 9) + 1)) 0))) :
    OpenReachLe (5 + (112 * (ml0 / 9) + 1) + (10 * (ml0 % 9) + 1) + b) state P := by
  have hM := o_mem_eq; have hL := o_len_eq
  let topDigits := lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128
  let top0 := topDigits.take ml0
  let c21 := fullChunks21 top0
  let b1 := c21.flatMap chunk21
  let b2 := (top0.drop (9 * (top0.length / 9))).map fun d => BitVec.ofNat 8 d
  let pre1 := pre0 ++ b1
  let pre2 := pre1 ++ b2
  have htd : topDigits.length = lowSibs.length := List.length_map _
  have ht0 : top0.length = ml0 := by rw [List.length_take, htd]; omega
  have hc21_len : c21.length = ml0 / 9 := by dsimp only [c21, fullChunks21]; rw [fullChunksOf_length, ht0]
  have hb1_len : b1.length = 5 * (ml0 / 9) := by
    rw [o_flatMap_const_len _ _ 5 (fun _ _ => chunk21_length _), hc21_len]
  have hb2_len : b2.length = ml0 % 9 := by rw [List.length_map, List.length_drop, ht0]; omega
  have hst_eq : 5 + (112 * (ml0 / 9) + 1) + (10 * (ml0 % 9) + 1) + b =
      openO21InitBlock.length + ((10 + 8 * 9 + 6 * 5) * (ml0 / 9) + 1 + ((10 * (ml0 % 9) + 1) + b)) := by
    have : openO21InitBlock.length = 5 := rfl; omega
  rw [hst_eq]
  let s1 := openO21InitBlock.foldl execInstrBr state
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 292) := by
    rw [pc_foldl_linear openO21InitBlock state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have hs1_mem : ∀ a, s1.getMem a = state.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] openO21InitBlock state a (by decide) (by simp)
  have hs1_reg : ∀ r, r ∉ [.x22, .x20, .x6, .x7, .x21] → s1.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved openO21InitBlock state r
      (reg_not_in_block openO21InitBlock [.x22, .x20, .x6, .x7, .x21] (by decide) r hr)
  have hs1_x22 : s1.getReg .x22 = BitVec.ofNat 64 21 := by
    simp only [s1, openO21InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_21, BitVec.zero_add]
  have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 0 := by
    simp only [s1, openO21InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
  have hs1_x21 : s1.getReg .x21 = BitVec.ofNat 64 (0 + 9 * (ml0 / 9)) := by
    simp only [s1, openO21InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hx8, o_se12_9, BitVec.zero_add, Nat.zero_add]
    exact o_sub_rem ml0 9 (by decide) (by decide) (by omega)
  apply openReachLe_linear openO21InitBlock ob_o21_init (by decide) (by decide) state hpc
    (fun i hi => by simp only [openO21InitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply open_chunk_simple_cps 21 9 5 (by decide) (by decide) (by decide) (by decide)
    0x120#12 9#12 5#12 o_se12_288 o_se12_9 o_se12_5 (by decide) od_292 ob_o21_pre ob_o21_horner od_305
    ob_o21_einit ob_o21_emit od_313 od_314 od_315 lowSibs hlow_len (OPEN_PROOF_BASE + pre0.length) 0 (ml0 / 9)
    (by omega) (by unfold OPEN_PROOF_BASE; omega) (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; omega)
    s1 hs1_pc hs1_x20 hs1_x21 hs1_x22 ((hs1_reg .x25 (by decide)).trans hx25) ((hs1_reg .x28 (by decide)).trans hx28)
    (fun s hs => (read_digest_congr s1 state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hs1_mem _)).trans (hlow s hs))
  intro s2 hs2_pc hs2_x20 hs2_x25 hs2_reg hs2_b1 hs2_out hs2_mem
  have hs2_bytes : ∀ j (hj : j < pre1.length), s2.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = pre1[j] :=
    o_bytes_append
      (fun j hj => (o_getByte_of_getMem_eq s1 state _ (hs1_mem _)).trans (hpre j hj))
      (fun k hk => by
        rw [o_flatMap_const_get c21 chunk21 5 (by decide) (fun _ _ => chunk21_length _) k hk]
        have hch : k / 5 < ml0 / 9 := by rw [hb1_len] at hk; omega
        have hget : c21[k / 5]'(by rw [hc21_len]; exact hch) = (topDigits.drop (0 + 9 * (k / 5))).take 9 :=
          (o_fullChunksOf_get 9 (by decide) top0 (k / 5) (by rw [ht0]; exact hch)).trans (by
            simp only [top0, Nat.zero_add]; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)])
        rw [hget]
        simp only [chunk21, natToBytesLE, List.getElem_map, List.getElem_range]
        rw [← encodeBaseM_21, show OPEN_PROOF_BASE + pre0.length + k = OPEN_PROOF_BASE + pre0.length + 5 * (k / 5) + k % 5 by omega]
        exact hs2_b1 (k / 5) hch (k % 5) (Nat.mod_lt _ (by decide)))
      (fun j hj => hs2_out (OPEN_PROOF_BASE + j) (by unfold OPEN_PROOF_BASE; omega) (Or.inl (by omega)))
  have hs2_pre1_x25 : s2.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + pre1.length) := by
    rw [hs2_x25]; congr 1; simp only [pre1, List.length_append, hb1_len]; omega
  have hs2_low : ∀ s (hs : s < lowSibs.length), readBuffer s2 (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s] := fun s hs => by
    rw [read_digest_congr s2 state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun j hj =>
      (hs2_mem _ 0 OPEN_SCRATCH_LOW (by unfold OPEN_SCRATCH_LOW; omega) (by decide) (by omega)
        (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; omega)
        (Or.inr (by unfold OPEN_SCRATCH_LOW; omega))).trans (hs1_mem _))]
    exact hlow s hs
  apply open_tail_cps .x8 (Or.inl rfl) (by decide) od_316 ob_o21_tail od_325
    lowSibs hlow_len (OPEN_PROOF_BASE + pre1.length) (9 * (ml0 / 9)) (ml0 % 9) (by omega)
    (by unfold OPEN_PROOF_BASE; simp only [pre1, List.length_append] at *; omega)
    (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; simp only [pre1, List.length_append] at *; omega)
    s2 hs2_pc (by simpa using hs2_x20)
    (by rw [hs2_reg .x8 (by decide), hs1_reg .x8 (by decide), hx8]; congr 1; omega)
    hs2_pre1_x25 ((hs2_reg .x28 (by decide)).trans ((hs1_reg .x28 (by decide)).trans hx28)) hs2_low
  intro s3 hs3_pc _hs3_x20 hs3_x25 hs3_reg hs3_b2 hs3_out hs3_mem
  have hs3_bytes : ∀ j (hj : j < pre2.length), s3.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = pre2[j] :=
    o_bytes_append hs2_bytes (fun k hk => by
      have hkm : k < ml0 % 9 := by rw [hb2_len] at hk; exact hk
      have h1 := hs3_b2 k hkm
      rw [h1]; simp only [b2, top0, List.getElem_map, List.getElem_drop, List.getElem_take, topDigits, ht0])
      (fun j hj => hs3_out (OPEN_PROOF_BASE + j) (by unfold OPEN_PROOF_BASE; simp only [pre1, List.length_append] at *; omega) (Or.inl (by omega)))
  have hs3_pre2_x25 : s3.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + pre2.length) := by
    rw [hs3_x25]; congr 1; simp only [pre2, List.length_append, hb2_len]; omega
  have hs3_st_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x12, .x13, .x14, .x20, .x21, .x22, .x25] → s3.getReg r = state.getReg r := fun r hr => by
    rw [hs3_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr)]
    rw [hs2_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hr)]
    exact hs1_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl|rfl <;> simp at hr)
  have hs3_st_mem : ∀ a < 2 ^ 64, OPEN_SCRATCH_LOW ≤ a → s3.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hlo' => by
    have h1 := hs3_mem a 0 OPEN_SCRATCH_LOW ha (by decide) (by omega)
      (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; simp only [pre1, List.length_append] at *; omega) (Or.inr hlo')
    have h2 := hs2_mem a 0 OPEN_SCRATCH_LOW ha (by decide) (by omega)
      (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; omega) (Or.inr hlo')
    exact h1.trans (h2.trans (hs1_mem _))
  have hs3_st_byte : ∀ a < 2 ^ 64, OPEN_SCRATCH_LOW ≤ a → s3.getByte (BitVec.ofNat 64 a) = state.getByte (BitVec.ofNat 64 a) := fun a ha hlo' => by
    rw [hs3_out a ha (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW at *; simp only [pre1, List.length_append] at *; omega))]
    rw [hs2_out a ha (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW at *; omega))]
    exact o_getByte_of_getMem_eq s1 state _ (hs1_mem _)
  refine openReachLe_mono (hcont s3 hs3_pc hs3_pre2_x25 hs3_st_reg hs3_bytes hs3_st_mem hs3_st_byte) le_rfl ?_
  intro e hp
  have hc1 : blockCycles openO21InitBlock = 8 := rfl
  have h139 : 10 + 11 * 9 + 6 * 5 = 139 := rfl
  simpa only [charge_charge, hc1, h139, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hp

private theorem open_stage_o67_cps {b : Nat} (ml0 ml5 : Nat) (lowSibs : List Digest)
    (hsplit : ml0 + ml5 ≤ lowSibs.length) (hlow_len : lowSibs.length < LENGTH)
    (salt5Len : Nat) (hsalt5_len : salt5Len ≤ LENGTH)
    (pre2 : List Byte) (hbd : pre2.length + 11 * (ml5 / 15) + ml5 % 15 ≤ 48 * LENGTH)
    (s3 : MachineState)
    (hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 326))
    (hs3_x8 : s3.getReg .x8 = BitVec.ofNat 64 ml0)
    (hs3_x17 : s3.getReg .x17 = BitVec.ofNat 64 (ml0 + ml5))
    (hs3_x24 : s3.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5Len + lowSibs.length))
    (hs3_x25 : s3.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + pre2.length))
    (hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW)
    (hpre2 : ∀ j (hj : j < pre2.length), s3.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = pre2[j])
    (hlow : ∀ s (hs : s < lowSibs.length), readBuffer s3 (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s])
    {P : Execution → Prop}
    (hcont : ∀ s6,
      let topDigits := lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128
      let top5 := (topDigits.drop ml0).take ml5
      let c67 := fullChunks67 top5
      let pre4 := (pre2 ++ c67.flatMap chunkLow) ++
        (top5.drop (15 * (top5.length / 15))).map fun d => BitVec.ofNat 8 d
      s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 392) →
      s6.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + (salt5Len + lowSibs.length + ml5 / 15)) →
      s6.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + pre4.length) →
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20, .x21, .x22, .x24, .x25] → s6.getReg r = s3.getReg r) →
      (∀ j (hj : j < pre4.length), s6.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = pre4[j]) →
      (∀ ch (hch : ch < ml5 / 15),
        s6.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5Len + lowSibs.length + ch)) =
          BitVec.ofNat 8 (chunkHigh (c67[ch]'(by dsimp only [c67, fullChunks67]; rw [fullChunksOf_length, List.length_take, List.length_drop, List.length_map]; omega)))) →
      (∀ a < 2 ^ 64, OPEN_SCRATCH_5BIT ≤ a → a < OPEN_SCRATCH_5BIT + salt5Len + lowSibs.length →
        s6.getByte (BitVec.ofNat 64 a) = s3.getByte (BitVec.ofNat 64 a)) →
      (∀ a < 2 ^ 64, (OPEN_SCRATCH_LOW ≤ a ∧ a < OPEN_SCRATCH_5BIT) ∨ OPEN_SCRATCH_CAP ≤ a →
        s6.getMem (BitVec.ofNat 64 a) = s3.getMem (BitVec.ofNat 64 a)) →
      OpenReachLe b s6 (fun e => P (e.charge (14 + (290 * (ml5 / 15) + 1) + (10 * (ml5 % 15) + 1)) 0))) :
    OpenReachLe (11 + (239 * (ml5 / 15) + 1) + (10 * (ml5 % 15) + 1) + b) s3 P := by
  have hM := o_mem_eq; have hL := o_len_eq
  let topDigits := lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128
  let top5 := (topDigits.drop ml0).take ml5
  let c67 := fullChunks67 top5
  let b3 := c67.flatMap chunkLow
  let b4 := (top5.drop (15 * (top5.length / 15))).map fun d => BitVec.ofNat 8 d
  let pre3 := pre2 ++ b3
  let pre4 := pre3 ++ b4
  have htd : topDigits.length = lowSibs.length := List.length_map _
  have ht5 : top5.length = ml5 := by rw [List.length_take, List.length_drop, htd]; omega
  have hc67_len : c67.length = ml5 / 15 := by dsimp only [c67, fullChunks67]; rw [fullChunksOf_length, ht5]
  have hb3_len : b3.length = 11 * (ml5 / 15) := by
    rw [o_flatMap_const_len _ _ 11 (fun _ _ => chunkLow_length _), hc67_len]
  have hb4_len : b4.length = ml5 % 15 := by rw [List.length_map, List.length_drop, ht5]; omega
  have hst_eq : 11 + (239 * (ml5 / 15) + 1) + (10 * (ml5 % 15) + 1) + b =
      openO67InitBlock.length + (239 * (ml5 / 15) + 1 + ((10 * (ml5 % 15) + 1) + b)) := by
    have : openO67InitBlock.length = 11 := rfl; omega
  rw [hst_eq]
  let s4 := openO67InitBlock.foldl execInstrBr s3
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 337) := by
    rw [pc_foldl_linear openO67InitBlock s3 (by decide), hs3_pc, ← BitVec.ofNat_add]; rfl
  have hs4_mem : ∀ a, s4.getMem a = s3.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] openO67InitBlock s3 a (by decide) (by simp)
  have hs4_reg : ∀ r, r ∉ [.x22, .x16, .x20, .x7, .x6, .x21] → s4.getReg r = s3.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved openO67InitBlock s3 r
      (reg_not_in_block openO67InitBlock [.x22, .x16, .x20, .x7, .x6, .x21] (by decide) r hr)
  have hs4_x16 : s4.getReg .x16 = BitVec.ofNat 64 1350125107 := by
    simp only [s4, openO67InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
  have hs4_x22 : s4.getReg .x22 = BitVec.ofNat 64 67 := by
    simp only [s4, openO67InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_67, BitVec.zero_add]
  have hs4_x20 : s4.getReg .x20 = BitVec.ofNat 64 ml0 := by
    simp only [s4, openO67InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hs3_x8, o_se12_0, o_bv64_add_zero]
  have hs4_x21 : s4.getReg .x21 = BitVec.ofNat 64 (ml0 + 15 * (ml5 / 15)) := by
    simp only [s4, openO67InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hs3_x8, hs3_x17, o_se12_15, BitVec.zero_add]
    exact o_sub_rem_off ml0 ml5 15 (by decide) (by decide) (by omega)
  apply openReachLe_linear openO67InitBlock ob_o67_init (by decide) (by decide) s3 hs3_pc
    (fun i hi => by simp only [openO67InitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply open_o67_chunk_cps lowSibs hlow_len (OPEN_PROOF_BASE + pre2.length)
    (OPEN_SCRATCH_5BIT + salt5Len + lowSibs.length) ml0 (ml5 / 15) (by omega)
    (by unfold OPEN_PROOF_BASE; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
    (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; omega)
    (by omega) (by unfold OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP; omega)
    s4 hs4_pc hs4_x16 hs4_x20 hs4_x21 hs4_x22
    ((hs4_reg .x24 (by decide)).trans hs3_x24)
    ((hs4_reg .x25 (by decide)).trans hs3_x25)
    ((hs4_reg .x28 (by decide)).trans hs3_x28)
    (fun s hs => (read_digest_congr s4 s3 _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hs4_mem _)).trans (hlow s hs))
  intro s5 hs5_pc hs5_x20 hs5_x24 hs5_x25 hs5_reg hs5_b3 hs5_tops hs5_out hs5_mem
  have hs5_bytes : ∀ j (hj : j < pre3.length), s5.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = pre3[j] :=
    o_bytes_append
      (fun j hj => (o_getByte_of_getMem_eq s4 s3 _ (hs4_mem _)).trans (hpre2 j hj))
      (fun k hk => by
        rw [o_flatMap_const_get c67 chunkLow 11 (by decide) (fun _ _ => chunkLow_length _) k hk]
        have hch : k / 11 < ml5 / 15 := by rw [hb3_len] at hk; omega
        have hget : c67[k / 11]'(by rw [hc67_len]; exact hch) = (topDigits.drop (ml0 + 15 * (k / 11))).take 15 :=
          (o_fullChunksOf_get 15 (by decide) top5 (k / 11) (by rw [ht5]; exact hch)).trans
            (o_slice_drop_take topDigits ml0 ml5 15 (k / 11) (by omega))
        rw [hget]
        simp only [chunkLow, natToBytesLE, List.getElem_map, List.getElem_range]
        rw [show OPEN_PROOF_BASE + pre2.length + k = OPEN_PROOF_BASE + pre2.length + 11 * (k / 11) + k % 11 by omega]
        exact hs5_b3 (k / 11) hch (k % 11) (Nat.mod_lt _ (by decide)))
      (fun j hj => hs5_out (OPEN_PROOF_BASE + j) (by unfold OPEN_PROOF_BASE; omega)
        (Or.inl (by omega)) (Or.inl (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)))
  have hs5_pre3_x25 : s5.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + pre3.length) := by
    rw [hs5_x25]; congr 1; simp only [pre3, List.length_append, hb3_len]; omega
  have hs5_low : ∀ s (hs : s < lowSibs.length), readBuffer s5 (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s] := fun s hs => by
    rw [read_digest_congr s5 s3 _ (by unfold OPEN_SCRATCH_LOW; omega) (fun j hj =>
      (hs5_mem _ (by unfold OPEN_SCRATCH_LOW; omega)
        (Or.inl ⟨by unfold OPEN_SCRATCH_LOW; omega, by unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_5BIT; omega⟩)).trans (hs4_mem _))]
    exact hlow s hs
  apply open_tail_cps .x17 (Or.inr (Or.inl rfl)) (by decide) od_382 ob_o67_tail od_391
    lowSibs hlow_len (OPEN_PROOF_BASE + pre3.length) (ml0 + 15 * (ml5 / 15)) (ml5 % 15) (by omega)
    (by unfold OPEN_PROOF_BASE; simp only [pre3, List.length_append] at *; omega)
    (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; simp only [pre3, List.length_append] at *; omega)
    s5 hs5_pc hs5_x20
    (by rw [hs5_reg .x17 (by decide), hs4_reg .x17 (by decide), hs3_x17]; congr 1; omega)
    hs5_pre3_x25 ((hs5_reg .x28 (by decide)).trans ((hs4_reg .x28 (by decide)).trans hs3_x28)) hs5_low
  intro s6 hs6_pc _hs6_x20 hs6_x25 hs6_reg hs6_b4 hs6_out hs6_mem
  have hs6_bytes : ∀ j (hj : j < pre4.length), s6.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = pre4[j] :=
    o_bytes_append hs5_bytes (fun k hk => by
      have hkm : k < ml5 % 15 := by rw [hb4_len] at hk; exact hk
      have h1 := hs6_b4 k hkm
      rw [h1]; simp only [b4, top5, List.getElem_map, List.getElem_drop, List.getElem_take, topDigits, ht5, Nat.add_assoc])
      (fun j hj => hs6_out (OPEN_PROOF_BASE + j) (by unfold OPEN_PROOF_BASE; simp only [pre3, List.length_append] at *; omega) (Or.inl (by omega)))
  have hs6_pre4_x25 : s6.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + pre4.length) := by
    rw [hs6_x25]; congr 1; simp only [pre4, List.length_append, hb4_len]; omega
  have hs6_st_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20, .x21, .x22, .x24, .x25] → s6.getReg r = s3.getReg r := fun r hr => by
    rw [hs6_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr)]
    rw [hs5_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hr)]
    exact hs4_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hr)
  have hs6_x24 : s6.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + (salt5Len + lowSibs.length + ml5 / 15)) := by
    rw [hs6_reg .x24 (by decide), hs5_x24]; congr 1; omega
  have hs6_tops : ∀ ch (hch : ch < ml5 / 15),
      s6.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5Len + lowSibs.length + ch)) =
        BitVec.ofNat 8 (chunkHigh (c67[ch]'(by rw [hc67_len]; exact hch))) := fun ch hch => by
    have hbd_a : OPEN_SCRATCH_5BIT + salt5Len + lowSibs.length + ch < 2 ^ 64 := by unfold OPEN_SCRATCH_5BIT; omega
    rw [hs6_out _ hbd_a (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; simp only [pre3, List.length_append] at *; omega)),
        hs5_tops ch hch]
    have hget : c67[ch]'(by rw [hc67_len]; exact hch) = (topDigits.drop (ml0 + 15 * ch)).take 15 :=
      (o_fullChunksOf_get 15 (by decide) top5 ch (by rw [ht5]; exact hch)).trans
        (o_slice_drop_take topDigits ml0 ml5 15 ch (by omega))
    rw [hget]
  have hs6_5bit_pre : ∀ a < 2 ^ 64, OPEN_SCRATCH_5BIT ≤ a → a < OPEN_SCRATCH_5BIT + salt5Len + lowSibs.length →
      s6.getByte (BitVec.ofNat 64 a) = s3.getByte (BitVec.ofNat 64 a) := fun a ha hlo1 hhi1 => by
    rw [hs6_out a ha (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT at *; simp only [pre3, List.length_append] at *; omega)),
        hs5_out a ha (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT at *; omega)) (Or.inl (by omega))]
    exact o_getByte_of_getMem_eq s4 s3 _ (hs4_mem _)
  have hs6_mem_safe : ∀ a < 2 ^ 64, (OPEN_SCRATCH_LOW ≤ a ∧ a < OPEN_SCRATCH_5BIT) ∨ OPEN_SCRATCH_CAP ≤ a →
      s6.getMem (BitVec.ofNat 64 a) = s3.getMem (BitVec.ofNat 64 a) := fun a ha hrg => by
    have h1 := hs6_mem a 0 OPEN_SCRATCH_LOW ha (by decide) (by omega)
      (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; simp only [pre3, List.length_append] at *; omega)
      (Or.inr (by unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_CAP at *; omega))
    exact h1.trans ((hs5_mem a ha hrg).trans (hs4_mem _))
  refine openReachLe_mono (hcont s6 hs6_pc hs6_x24 hs6_pre4_x25 hs6_st_reg hs6_bytes hs6_tops hs6_5bit_pre hs6_mem_safe) le_rfl ?_
  intro e hp
  have hc2 : blockCycles openO67InitBlock = 14 := rfl
  simpa only [charge_charge, hc2, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hp

private theorem open_stage_o47_cps {b : Nat} (ml0 ml5 : Nat) (lowSibs : List Digest)
    (hsplit : ml0 + ml5 ≤ lowSibs.length) (hlow_len : lowSibs.length < LENGTH)
    (pre4 : List Byte)
    (hbd : pre4.length + 7 * ((lowSibs.length - ml0 - ml5) / 10) + (lowSibs.length - ml0 - ml5) % 10 ≤ 48 * LENGTH)
    (s6 : MachineState)
    (hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 392))
    (hs6_x17 : s6.getReg .x17 = BitVec.ofNat 64 (ml0 + ml5))
    (hs6_x25 : s6.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + pre4.length))
    (hs6_x28 : s6.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW)
    (hs6_x29 : s6.getReg .x29 = BitVec.ofNat 64 lowSibs.length)
    (hpre4 : ∀ j (hj : j < pre4.length), s6.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = pre4[j])
    (hlow : ∀ s (hs : s < lowSibs.length), readBuffer s6 (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s])
    {P : Execution → Prop}
    (hcont : ∀ s9,
      let ml6 := lowSibs.length - ml0 - ml5
      let topDigits := lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128
      let top6 := topDigits.drop (ml0 + ml5)
      let pre6 := (pre4 ++ (fullChunks47 top6).flatMap chunk47) ++
        (top6.drop (10 * (top6.length / 10))).map fun d => BitVec.ofNat 8 d
      s9.pc = BitVec.ofNat 64 (0x1000 + 4 * 432) →
      s9.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + pre6.length) →
      (∀ r, r ∉ [.x6, .x7, .x10, .x12, .x13, .x14, .x20, .x21, .x22, .x25] → s9.getReg r = s6.getReg r) →
      (∀ j (hj : j < pre6.length), s9.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = pre6[j]) →
      (∀ a < 2 ^ 64, OPEN_SCRATCH_LOW ≤ a → s9.getMem (BitVec.ofNat 64 a) = s6.getMem (BitVec.ofNat 64 a)) →
      (∀ a < 2 ^ 64, OPEN_SCRATCH_LOW ≤ a → s9.getByte (BitVec.ofNat 64 a) = s6.getByte (BitVec.ofNat 64 a)) →
      OpenReachLe b s9 (fun e => P (e.charge (9 + (162 * (ml6 / 10) + 1) + (10 * (ml6 % 10) + 1)) 0))) :
    let ml6 := lowSibs.length - ml0 - ml5
    OpenReachLe (6 + (132 * (ml6 / 10) + 1) + (10 * (ml6 % 10) + 1) + b) s6 P := by
  dsimp only
  have hM := o_mem_eq; have hL := o_len_eq
  let ml6 := lowSibs.length - ml0 - ml5
  let topDigits := lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128
  let top6 := topDigits.drop (ml0 + ml5)
  let c47 := fullChunks47 top6
  let b5 := c47.flatMap chunk47
  let b6 := (top6.drop (10 * (top6.length / 10))).map fun d => BitVec.ofNat 8 d
  let pre5 := pre4 ++ b5
  let pre6 := pre5 ++ b6
  have htd : topDigits.length = lowSibs.length := List.length_map _
  have ht6 : top6.length = ml6 := by rw [List.length_drop, htd]; omega
  have hc47_len : c47.length = ml6 / 10 := by dsimp only [c47, fullChunks47]; rw [fullChunksOf_length, ht6]
  have hb5_len : b5.length = 7 * (ml6 / 10) := by
    rw [o_flatMap_const_len _ _ 7 (fun _ _ => chunk47_length _), hc47_len]
  have hb6_len : b6.length = ml6 % 10 := by rw [List.length_map, List.length_drop, ht6]; omega
  have hst_eq : 6 + (132 * (ml6 / 10) + 1) + (10 * (ml6 % 10) + 1) + b =
      openO47InitBlock.length + ((10 + 8 * 10 + 6 * 7) * (ml6 / 10) + 1 + ((10 * (ml6 % 10) + 1) + b)) := by
    have : openO47InitBlock.length = 6 := rfl; omega
  rw [hst_eq]
  let s7 := openO47InitBlock.foldl execInstrBr s6
  have hs7_pc : s7.pc = BitVec.ofNat 64 (0x1000 + 4 * 398) := by
    rw [pc_foldl_linear openO47InitBlock s6 (by decide), hs6_pc, ← BitVec.ofNat_add]; rfl
  have hs7_mem : ∀ a, s7.getMem a = s6.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] openO47InitBlock s6 a (by decide) (by simp)
  have hs7_reg : ∀ r, r ∉ [.x22, .x20, .x7, .x6, .x21] → s7.getReg r = s6.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved openO47InitBlock s6 r
      (reg_not_in_block openO47InitBlock [.x22, .x20, .x7, .x6, .x21] (by decide) r hr)
  have hs7_x22 : s7.getReg .x22 = BitVec.ofNat 64 47 := by
    simp only [s7, openO47InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_47, BitVec.zero_add]
  have hs7_x20 : s7.getReg .x20 = BitVec.ofNat 64 (ml0 + ml5) := by
    simp only [s7, openO47InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hs6_x17, o_se12_0, o_bv64_add_zero]
  have hs7_x21 : s7.getReg .x21 = BitVec.ofNat 64 (ml0 + ml5 + 10 * (ml6 / 10)) := by
    simp only [s7, openO47InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hs6_x17, hs6_x29, o_se12_10, BitVec.zero_add]
    have hlow_eq : lowSibs.length = (ml0 + ml5) + ml6 := by omega
    rw [hlow_eq]; exact o_sub_rem_off (ml0 + ml5) ml6 10 (by decide) (by decide) (by omega)
  apply openReachLe_linear openO47InitBlock ob_o47_init (by decide) (by decide) s6 hs6_pc
    (fun i hi => by simp only [openO47InitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply open_chunk_simple_cps 47 10 7 (by decide) (by decide) (by decide) (by decide)
    0x140#12 10#12 7#12 o_se12_320 o_se12_10 o_se12_7 (by decide) od_398 ob_o47_pre ob_o47_horner od_411
    ob_o47_einit ob_o47_emit od_419 od_420 od_421 lowSibs hlow_len (OPEN_PROOF_BASE + pre4.length) (ml0 + ml5) (ml6 / 10)
    (by omega) (by unfold OPEN_PROOF_BASE; omega) (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; omega)
    s7 hs7_pc hs7_x20 hs7_x21 hs7_x22 ((hs7_reg .x25 (by decide)).trans hs6_x25) ((hs7_reg .x28 (by decide)).trans hs6_x28)
    (fun s hs => (read_digest_congr s7 s6 _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hs7_mem _)).trans (hlow s hs))
  intro s8 hs8_pc hs8_x20 hs8_x25 hs8_reg hs8_b5 hs8_out hs8_mem
  have hs8_bytes : ∀ j (hj : j < pre5.length), s8.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = pre5[j] :=
    o_bytes_append
      (fun j hj => (o_getByte_of_getMem_eq s7 s6 _ (hs7_mem _)).trans (hpre4 j hj))
      (fun k hk => by
        rw [o_flatMap_const_get c47 chunk47 7 (by decide) (fun _ _ => chunk47_length _) k hk]
        have hch : k / 7 < ml6 / 10 := by rw [hb5_len] at hk; omega
        have hget : c47[k / 7]'(by rw [hc47_len]; exact hch) = (topDigits.drop (ml0 + ml5 + 10 * (k / 7))).take 10 :=
          (o_fullChunksOf_get 10 (by decide) top6 (k / 7) (by rw [ht6]; exact hch)).trans (by simp only [top6, List.drop_drop])
        rw [hget]
        simp only [chunk47, natToBytesLE, List.getElem_map, List.getElem_range]
        rw [← encodeBaseM_47, show OPEN_PROOF_BASE + pre4.length + k = OPEN_PROOF_BASE + pre4.length + 7 * (k / 7) + k % 7 by omega]
        exact hs8_b5 (k / 7) hch (k % 7) (Nat.mod_lt _ (by decide)))
      (fun j hj => hs8_out (OPEN_PROOF_BASE + j) (by unfold OPEN_PROOF_BASE; omega) (Or.inl (by omega)))
  have hs8_pre5_x25 : s8.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + pre5.length) := by
    rw [hs8_x25]; congr 1; simp only [pre5, List.length_append, hb5_len]; omega
  have hs8_low : ∀ s (hs : s < lowSibs.length), readBuffer s8 (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s] := fun s hs => by
    rw [read_digest_congr s8 s6 _ (by unfold OPEN_SCRATCH_LOW; omega) (fun j hj =>
      (hs8_mem _ 0 OPEN_SCRATCH_LOW (by unfold OPEN_SCRATCH_LOW; omega) (by decide) (by omega)
        (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; omega)
        (Or.inr (by unfold OPEN_SCRATCH_LOW; omega))).trans (hs7_mem _))]
    exact hlow s hs
  apply open_tail_cps .x29 (Or.inr (Or.inr rfl)) (by decide) od_422 ob_o47_tail od_431
    lowSibs hlow_len (OPEN_PROOF_BASE + pre5.length) (ml0 + ml5 + 10 * (ml6 / 10)) (ml6 % 10) (by omega)
    (by unfold OPEN_PROOF_BASE; simp only [pre5, List.length_append] at *; omega)
    (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; simp only [pre5, List.length_append] at *; omega)
    s8 hs8_pc hs8_x20
    (by rw [hs8_reg .x29 (by decide), hs7_reg .x29 (by decide), hs6_x29]; congr 1; omega)
    hs8_pre5_x25 ((hs8_reg .x28 (by decide)).trans ((hs7_reg .x28 (by decide)).trans hs6_x28)) hs8_low
  intro s9 hs9_pc _hs9_x20 hs9_x25 hs9_reg hs9_b6 hs9_out hs9_mem
  have hs9_bytes : ∀ j (hj : j < pre6.length), s9.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = pre6[j] :=
    o_bytes_append hs8_bytes (fun k hk => by
      have hkm : k < ml6 % 10 := by rw [hb6_len] at hk; exact hk
      have h1 := hs9_b6 k hkm
      rw [h1]; simp only [b6, top6, List.getElem_map, List.getElem_drop, topDigits, ht6, Nat.add_assoc])
      (fun j hj => hs9_out (OPEN_PROOF_BASE + j) (by unfold OPEN_PROOF_BASE; simp only [pre5, List.length_append] at *; omega) (Or.inl (by omega)))
  have hs9_pre6_x25 : s9.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + pre6.length) := by
    rw [hs9_x25]; congr 1; simp only [pre6, List.length_append, hb6_len]; omega
  have hs9_st_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x12, .x13, .x14, .x20, .x21, .x22, .x25] → s9.getReg r = s6.getReg r := fun r hr => by
    rw [hs9_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr)]
    rw [hs8_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hr)]
    exact hs7_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl|rfl <;> simp at hr)
  have hs9_st_mem : ∀ a < 2 ^ 64, OPEN_SCRATCH_LOW ≤ a → s9.getMem (BitVec.ofNat 64 a) = s6.getMem (BitVec.ofNat 64 a) := fun a ha hlo' => by
    have h1 := hs9_mem a 0 OPEN_SCRATCH_LOW ha (by decide) (by omega)
      (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; simp only [pre5, List.length_append] at *; omega) (Or.inr hlo')
    have h2 := hs8_mem a 0 OPEN_SCRATCH_LOW ha (by decide) (by omega)
      (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; omega) (Or.inr hlo')
    exact h1.trans (h2.trans (hs7_mem _))
  have hs9_st_byte : ∀ a < 2 ^ 64, OPEN_SCRATCH_LOW ≤ a → s9.getByte (BitVec.ofNat 64 a) = s6.getByte (BitVec.ofNat 64 a) := fun a ha hlo' => by
    rw [hs9_out a ha (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW at *; simp only [pre5, List.length_append] at *; omega))]
    rw [hs8_out a ha (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW at *; omega))]
    exact o_getByte_of_getMem_eq s7 s6 _ (hs7_mem _)
  refine openReachLe_mono (hcont s9 hs9_pc hs9_pre6_x25 hs9_st_reg hs9_bytes hs9_st_mem hs9_st_byte) le_rfl ?_
  intro e hp
  have hc3 : blockCycles openO47InitBlock = 9 := rfl
  have h162 : 10 + 11 * 10 + 6 * 7 = 162 := rfl
  simpa only [charge_charge, hc3, h162, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hp

private theorem open_stage_stream (vals : List Nat) (hvals_lt256 : ∀ v ∈ vals, v < 256)
    (k : Nat) (hk_le : k ≤ vals.length) (hvals_bd : vals.length ≤ 3 * LENGTH)
    (capSibs : List Digest) (pre6 : List Byte) (hcap_len : capSibs.length < 128)
    (hpre6_bd : pre6.length + (pack5Loop ((vals.take k).drop 0) 0 0).length +
      (pack3Loop (vals.drop k) 0 0).length + 32 * capSibs.length ≤ 48 * LENGTH)
    (s9 : MachineState)
    (hs9_pc : s9.pc = BitVec.ofNat 64 (0x1000 + 4 * 432))
    (hs9_x23 : s9.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT)
    (hs9_x24 : s9.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length))
    (hs9_x25 : s9.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + pre6.length))
    (hs9_x26 : s9.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hs9_x27 : s9.getReg .x27 = BitVec.ofNat 64 k)
    (hs9_x31 : s9.getReg .x31 = BitVec.ofNat 64 capSibs.length)
    (hpre6 : ∀ j (hj : j < pre6.length), s9.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = pre6[j])
    (hvals : ∀ i (hi : i < vals.length), s9.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 vals[i])
    (hcap : ∀ s (hs : s < capSibs.length), readBuffer s9 (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) :
    let out := ((pre6 ++ pack5Loop ((vals.take k).drop 0) 0 0) ++ pack3Loop (vals.drop k) 0 0) ++
      capSibs.flatMap (digestToBytes 32)
    OpenReachLe (5 + (13 * k + 7) + (13 * (vals.length - k) + 12) + (199 * capSibs.length + 5)) s9 (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧
      e.cycles ≤ 5 + (8 * k + 5 * (pack5Loop ((vals.take k).drop 0) 0 0).length + 7) +
        (8 * (vals.length - k) + 5 * (pack3Loop (vals.drop k) 0 0).length + 12) + (199 * capSibs.length + 5) ∧
      (e.state.getReg .x11).toNat = out.length ∧
      (∀ j (hj : j < out.length), e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = out[j])) := by
  dsimp only
  have hM := o_mem_eq; have hL := o_len_eq
  have hst_eq : 5 + (13 * k + 7) + (13 * (vals.length - k) + 12) + (199 * capSibs.length + 5) =
      openD1StreamInitBlock.length + (13 * (k - 0) + 7 + (13 * (vals.length - k) + 12 + (199 * capSibs.length + 5))) := by
    have : openD1StreamInitBlock.length = 5 := rfl; omega
  rw [hst_eq]
  let sI := openD1StreamInitBlock.foldl execInstrBr s9
  have hsI_pc : sI.pc = BitVec.ofNat 64 (0x1000 + 4 * 437) := by
    rw [pc_foldl_linear openD1StreamInitBlock s9 (by decide), hs9_pc, ← BitVec.ofNat_add]; rfl
  have hsI_mem : ∀ a, sI.getMem a = s9.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] openD1StreamInitBlock s9 a (by decide) (by simp)
  have hsI_reg : ∀ r, r ∉ [.x20, .x21, .x10, .x11, .x12] → sI.getReg r = s9.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved openD1StreamInitBlock s9 r
      (reg_not_in_block openD1StreamInitBlock [.x20, .x21, .x10, .x11, .x12] (by decide) r hr)
  have hsI_x10 : sI.getReg .x10 = BitVec.ofNat 64 0 := by
    simp only [sI, openD1StreamInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
  have hsI_x11 : sI.getReg .x11 = BitVec.ofNat 64 0 := by
    simp only [sI, openD1StreamInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
  have hsI_x12 : sI.getReg .x12 = 8#64 := by
    simp only [sI, openD1StreamInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_8, BitVec.zero_add]
  have hsI_x20 : sI.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + 0) := by
    simp only [sI, openD1StreamInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hs9_x23, o_se12_0, o_bv64_add_zero, Nat.add_zero]
  have hsI_x21 : sI.getReg .x21 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + k) := by
    simp only [sI, openD1StreamInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hs9_x23, hs9_x27, o_ofNat_add]
  apply openReachLe_linear openD1StreamInitBlock obt_init (by decide) (by decide) s9 hs9_pc
    (fun i hi => by simp only [openD1StreamInitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  refine openReachLe_mono
    (open_phase5a5_loop vals hvals_lt256 capSibs pre6 hcap_len hvals_bd k hk_le 0 0 0 (by decide) (by decide) (by omega)
      hpre6_bd sI hsI_pc hsI_x10 hsI_x11 hsI_x12 hsI_x20 hsI_x21
      ((hsI_reg .x24 (by decide)).trans hs9_x24)
      ((hsI_reg .x25 (by decide)).trans hs9_x25)
      ((hsI_reg .x26 (by decide)).trans hs9_x26)
      ((hsI_reg .x31 (by decide)).trans hs9_x31)
      (fun j hj => (o_getByte_of_getMem_eq sI s9 _ (hsI_mem _)).trans (hpre6 j hj))
      (fun i hi => (o_getByte_of_getMem_eq sI s9 _ (hsI_mem _)).trans (hvals i hi))
      (fun s hs => (read_digest_congr sI s9 _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hsI_mem _)).trans (hcap s hs)))
    le_rfl ?_
  intro e ⟨h1, h2, h3, h4, h5⟩
  have hc4 : blockCycles openD1StreamInitBlock = 5 := rfl
  simp only [hc4, Execution.charge, Nat.zero_add] at h3 h4 h5 ⊢
  refine ⟨h1, h2, by omega, ?_, h5⟩
  rw [List.length_append, List.length_append, List.length_append,
      o_flatMap_const_len capSibs (digestToBytes 32) 32 (fun _ _ => by simp [digestToBytes])]
  omega

/-! ### Top-Level Codec Spec (`287..473 -> halt`) -/

private theorem nat_sub_mul_div (n k : Nat) : n - k * (n / k) = n % k := by
  have := Nat.div_add_mod n k; omega

private theorem codec_steps_split (k ml0 ml5 ml6 mh m q5 : Nat)
    (hml : ml0 + ml5 + ml6 = m) (hq5 : q5 = ml5 / 15) :
    codecSteps k ml0 ml5 ml6 mh =
      5 + (112 * (ml0 / 9) + 1) + (10 * (ml0 % 9) + 1) +
      (11 + (239 * (ml5 / 15) + 1) + (10 * (ml5 % 15) + 1) +
      (6 + (132 * (ml6 / 10) + 1) + (10 * (ml6 % 10) + 1) +
      (5 + (13 * k + 7) + (13 * (k + m + q5 - k) + 12) + (199 * mh + 5)))) := by
  unfold codecSteps
  rw [hml, hq5, Nat.add_assoc k m _, Nat.add_sub_cancel_left]
  generalize ml0 / 9 = a0; generalize ml0 % 9 = b0
  generalize ml5 / 15 = a5; generalize ml5 % 15 = b5
  generalize ml6 / 10 = a6; generalize ml6 % 10 = b6
  omega

private theorem codec_cycles_le (k ml0 ml5 ml6 mh m q5 cy : Nat)
    (hml : ml0 + ml5 + ml6 = m) (hq5 : q5 = ml5 / 15)
    (hcy : cy ≤ 5 + (8 * k + 5 * ((5 * k + 7) / 8) + 7) +
        (8 * (k + m + q5 - k) + 5 * ((3 * (m + q5) + 7) / 8) + 12) + (199 * mh + 5)) :
    8 + (139 * (ml0 / 9) + 1) + (10 * (ml0 % 9) + 1) +
      (14 + (290 * (ml5 / 15) + 1) + (10 * (ml5 % 15) + 1) +
        (9 + (162 * (ml6 / 10) + 1) + (10 * (ml6 % 10) + 1) + cy)) ≤
      codecCycles k ml0 ml5 ml6 mh := by
  unfold codecCycles
  rw [hml]
  rw [hq5, Nat.add_assoc k m _, Nat.add_sub_cancel_left] at hcy
  generalize ml0 / 9 = a0; generalize ml0 % 9 = b0
  generalize ml5 / 15 = a5 at hcy ⊢; generalize ml5 % 15 = b5
  generalize ml6 / 10 = a6; generalize ml6 % 10 = b6
  generalize (5 * k + 7) / 8 = p5 at hcy ⊢
  generalize (3 * (m + a5) + 7) / 8 = p3 at hcy ⊢
  omega

private theorem o_low_addr_lt (s : Nat) (hs : s < LENGTH) : OPEN_SCRATCH_LOW + 32 * s < 2 ^ 64 := by
  have hL := o_len_eq; unfold OPEN_SCRATCH_LOW; omega

private theorem o_low_addr_al (s : Nat) : (OPEN_SCRATCH_LOW + 32 * s) % 8 = 0 := by
  unfold OPEN_SCRATCH_LOW; omega

private theorem o_low_word_lt (s j : Nat) (hs : s < LENGTH) (hj : j < 4) : OPEN_SCRATCH_LOW + 32 * s + 8 * j < 2 ^ 64 := by
  have hL := o_len_eq; unfold OPEN_SCRATCH_LOW; omega

private theorem o_low_word_ge (s j : Nat) : OPEN_SCRATCH_LOW ≤ OPEN_SCRATCH_LOW + 32 * s + 8 * j := by omega

private theorem o_low_word_lt5 (s j : Nat) (hs : s < LENGTH) (hj : j < 4) : OPEN_SCRATCH_LOW + 32 * s + 8 * j < OPEN_SCRATCH_5BIT := by
  have hL := o_len_eq; unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_5BIT; omega

private theorem o_cap_addr_al (s : Nat) : (OPEN_SCRATCH_CAP + 32 * s) % 8 = 0 := by
  unfold OPEN_SCRATCH_CAP; omega

private theorem o_cap_word_lt (s j : Nat) (hs : s < 128) (hj : j < 4) : OPEN_SCRATCH_CAP + 32 * s + 8 * j < 2 ^ 64 := by
  unfold OPEN_SCRATCH_CAP; omega

private theorem o_cap_word_ge_low (s j : Nat) : OPEN_SCRATCH_LOW ≤ OPEN_SCRATCH_CAP + 32 * s + 8 * j := by
  unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_CAP; omega

private theorem o_cap_word_ge_cap (s j : Nat) : OPEN_SCRATCH_CAP ≤ OPEN_SCRATCH_CAP + 32 * s + 8 * j := by omega

private theorem o_5bit_lt (i : Nat) (hi : i < 3 * LENGTH) : OPEN_SCRATCH_5BIT + i < 2 ^ 64 := by
  have hL := o_len_eq; unfold OPEN_SCRATCH_5BIT; omega

private theorem o_5bit_ge_low (i : Nat) : OPEN_SCRATCH_LOW ≤ OPEN_SCRATCH_5BIT + i := by
  unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_5BIT; omega

theorem open_codec_spec (ml0 ml5 : Nat) (lowSibs capSibs : List Digest)
    (hsplit : ml0 + ml5 ≤ lowSibs.length)
    (saltBytes : List Byte) (salt5 : List Nat)
    (hsalt5_lt : ∀ v ∈ salt5, v < 32) (hsalt5_len : salt5.length ≤ LENGTH)
    (hlow_len : lowSibs.length < LENGTH) (hcap_len : capSibs.length < 128)
    (hproof_bd : (codecFull ml0 ml5 saltBytes salt5 lowSibs capSibs).length ≤ 48 * LENGTH)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 287))
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 ml0)
    (hx17 : state.getReg .x17 = BitVec.ofNat 64 (ml0 + ml5))
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + (saltBytes ++ lowSibs.flatMap (digestToBytes 28)).length))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 salt5.length)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 lowSibs.length)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 capSibs.length)
    (hpre : ∀ j (hj : j < (saltBytes ++ lowSibs.flatMap (digestToBytes 28)).length),
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = (saltBytes ++ lowSibs.flatMap (digestToBytes 28))[j])
    (hlow : ∀ s (hs : s < lowSibs.length), readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s])
    (hcap : ∀ s (hs : s < capSibs.length), readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s])
    (h5salt : ∀ i (hi : i < salt5.length), state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 salt5[i])
    (h5low : ∀ s (hs : s < lowSibs.length),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + s)) =
        BitVec.ofNat 8 (((lowSibs[s]'hs).toNat / 2 ^ 224) % 8)) :
    let ml6 := lowSibs.length - ml0 - ml5
    OpenReachLe (codecSteps salt5.length ml0 ml5 ml6 capSibs.length) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧
      e.cycles ≤ codecCycles salt5.length ml0 ml5 ml6 capSibs.length ∧
      (e.state.getReg .x11).toNat = (codecFull ml0 ml5 saltBytes salt5 lowSibs capSibs).length ∧
      (∀ j (hj : j < (codecFull ml0 ml5 saltBytes salt5 lowSibs capSibs).length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
          (codecFull ml0 ml5 saltBytes salt5 lowSibs capSibs)[j])) := by
  dsimp only
  let ml6 := lowSibs.length - ml0 - ml5
  let topDigits := lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128
  let top0 := topDigits.take ml0
  let top5 := (topDigits.drop ml0).take ml5
  let top6 := topDigits.drop (ml0 + ml5)
  let c21 := fullChunks21 top0
  let c67 := fullChunks67 top5
  let c47 := fullChunks47 top6
  let pre0 := saltBytes ++ lowSibs.flatMap (digestToBytes 28)
  let pre2 := (pre0 ++ c21.flatMap chunk21) ++ (top0.drop (9 * (top0.length / 9))).map fun d => BitVec.ofNat 8 d
  let pre4 := (pre2 ++ c67.flatMap chunkLow) ++ (top5.drop (15 * (top5.length / 15))).map fun d => BitVec.ofNat 8 d
  let pre6 := (pre4 ++ c47.flatMap chunk47) ++ (top6.drop (10 * (top6.length / 10))).map fun d => BitVec.ofNat 8 d
  let vals := salt5 ++ (lowSibs.map fun d => (d.toNat / 2 ^ 224) % 8) ++ c67.map chunkHigh
  have hml_sum : ml0 + ml5 + ml6 = lowSibs.length := by
    dsimp only [ml6]; rw [Nat.sub_sub]; exact Nat.add_sub_of_le hsplit
  have htd : topDigits.length = lowSibs.length := List.length_map _
  have ht0 : top0.length = ml0 := by rw [List.length_take, htd]; exact Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ _) hsplit)
  have ht5 : top5.length = ml5 := by
    rw [List.length_take, List.length_drop, htd]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hsplit))
  have ht6 : top6.length = ml6 := by rw [List.length_drop, htd, ← Nat.sub_sub]
  have hc67_len : c67.length = ml5 / 15 := by dsimp only [c67, fullChunks67]; rw [fullChunksOf_length, ht5]
  have hvals_len : vals.length = salt5.length + lowSibs.length + ml5 / 15 := by
    simp only [vals, List.length_append, List.length_map, hc67_len]
  have hvals_lt256 : ∀ v ∈ vals, v < 256 := by
    intro v hv; simp only [vals, List.mem_append, List.mem_map] at hv
    rcases hv with (hs | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
    · exact Nat.lt_trans (hsalt5_lt v hs) (by decide)
    · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    · unfold chunkHigh; exact Nat.mod_lt _ (by decide)
  have hp5_len : (pack5Loop ((vals.take salt5.length).drop 0) 0 0).length = (5 * salt5.length + 7) / 8 := by
    have ht : vals.take salt5.length = salt5 := by simp only [vals, List.append_assoc, List.take_left']
    rw [ht, List.drop_zero]; exact pack5_length salt5
  have hp3_len : (pack3Loop (vals.drop salt5.length) 0 0).length = (3 * (lowSibs.length + ml5 / 15) + 7) / 8 := by
    have hd : vals.drop salt5.length = (lowSibs.map fun d => (d.toNat / 2 ^ 224) % 8) ++ c67.map chunkHigh := by
      simp only [vals, List.append_assoc, List.drop_left']
    rw [hd]; change (pack3 _).length = _; rw [pack3_length, List.length_append, List.length_map, List.length_map, hc67_len]
  have hfull_eq : codecFull ml0 ml5 saltBytes salt5 lowSibs capSibs =
      ((pre6 ++ pack5Loop ((vals.take salt5.length).drop 0) 0 0) ++ pack3Loop (vals.drop salt5.length) 0 0) ++
        capSibs.flatMap (digestToBytes 32) := by
    have ht : vals.take salt5.length = salt5 := by simp only [vals, List.append_assoc, List.take_left']
    have hd : vals.drop salt5.length = (lowSibs.map fun d => (d.toNat / 2 ^ 224) % 8) ++ c67.map chunkHigh := by
      simp only [vals, List.append_assoc, List.drop_left']
    rw [ht, hd, List.drop_zero]
    unfold codecFull pack5 pack3
    simp only [pre6, pre4, pre2, pre0, top0, top5, top6, c21, c67, c47, topDigits, List.append_assoc]
  have hbounds_all :
      (pre0.length + 5 * (ml0 / 9) + ml0 % 9 ≤ 48 * LENGTH) ∧
      (pre2.length + 11 * (ml5 / 15) + ml5 % 15 ≤ 48 * LENGTH) ∧
      (pre4.length + 7 * ((lowSibs.length - ml0 - ml5) / 10) + (lowSibs.length - ml0 - ml5) % 10 ≤ 48 * LENGTH) ∧
      (pre6.length + (pack5Loop ((vals.take salt5.length).drop 0) 0 0).length +
        (pack3Loop (vals.drop salt5.length) 0 0).length + 32 * capSibs.length ≤ 48 * LENGTH) ∧
      (salt5.length ≤ vals.length) ∧
      (vals.length ≤ 3 * LENGTH) := by
    have hc21_len : c21.length = ml0 / 9 := by dsimp only [c21, fullChunks21]; rw [fullChunksOf_length, ht0]
    have hc47_len : c47.length = ml6 / 10 := by dsimp only [c47, fullChunks47]; rw [fullChunksOf_length, ht6]
    have hpre0_len : pre0.length = saltBytes.length + 28 * lowSibs.length := by
      dsimp only [pre0]; rw [List.length_append, o_flatMap_const_len lowSibs _ 28 (fun _ _ => by simp [digestToBytes])]
    have hpre2_len : pre2.length = pre0.length + 5 * (ml0 / 9) + ml0 % 9 := by
      simp only [pre2, List.length_append, o_flatMap_const_len _ _ 5 (fun _ _ => chunk21_length _), hc21_len,
        List.length_map, List.length_drop, ht0]
      rw [nat_sub_mul_div ml0 9]
    have hpre4_len : pre4.length = pre2.length + 11 * (ml5 / 15) + ml5 % 15 := by
      simp only [pre4, List.length_append, o_flatMap_const_len _ _ 11 (fun _ _ => chunkLow_length _), hc67_len,
        List.length_map, List.length_drop, ht5]
      rw [nat_sub_mul_div ml5 15]
    have hpre6_len : pre6.length = pre4.length + 7 * (ml6 / 10) + ml6 % 10 := by
      simp only [pre6, List.length_append, o_flatMap_const_len _ _ 7 (fun _ _ => chunk47_length _), hc47_len,
        List.length_map, List.length_drop, ht6]
      rw [nat_sub_mul_div ml6 10]
    have hbd6 : pre6.length + (5 * salt5.length + 7) / 8 +
        (3 * (lowSibs.length + ml5 / 15) + 7) / 8 + 32 * capSibs.length ≤ 48 * LENGTH := by
      rw [codecFull_length ml0 ml5 saltBytes salt5 lowSibs capSibs hsplit] at hproof_bd
      rw [hpre6_len, hpre4_len, hpre2_len, hpre0_len]
      exact hproof_bd
    have hle26 : pre2.length ≤ pre6.length := by
      rw [hpre6_len, hpre4_len]
      exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hle46 : pre4.length ≤ pre6.length := by
      rw [hpre6_len]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hle6B : pre6.length ≤ 48 * LENGTH :=
      Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hbd6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hpre2_len]; exact Nat.le_trans hle26 hle6B
    · rw [← hpre4_len]; exact Nat.le_trans hle46 hle6B
    · change pre4.length + 7 * (ml6 / 10) + ml6 % 10 ≤ 48 * LENGTH; rw [← hpre6_len]; exact hle6B
    · rw [hp5_len, hp3_len]; exact hbd6
    · rw [hvals_len]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    · rw [hvals_len]
      have h1 : ml5 / 15 ≤ lowSibs.length := Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (Nat.le_add_left _ _) hsplit)
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hsalt5_len (Nat.le_of_lt hlow_len)) (Nat.le_trans h1 (Nat.le_of_lt hlow_len))) (by rw [show 3 * LENGTH = LENGTH + LENGTH + LENGTH by decide])
  clear hproof_bd
  obtain ⟨hbd_o21, hbd_o67, hbd_o47, hbd_stream, hk_vals, hvals_bd⟩ := hbounds_all
  have hstep_split := codec_steps_split salt5.length ml0 ml5 ml6 capSibs.length lowSibs.length (ml5 / 15) hml_sum rfl
  rw [← hvals_len] at hstep_split
  rw [hstep_split]
  clear hstep_split
  apply open_stage_o21_cps ml0 lowSibs (Nat.le_trans (Nat.le_add_right _ _) hsplit) hlow_len pre0 hbd_o21
    state hpc hx8 hx25 hx28 hpre hlow
  clear hbd_o21
  intro s3; dsimp only; intro hs3_pc hs3_x25 hs3_reg hs3_bytes hs3_mem hs3_byte
  apply open_stage_o67_cps ml0 ml5 lowSibs hsplit hlow_len salt5.length hsalt5_len pre2 hbd_o67
    s3 hs3_pc ((hs3_reg .x8 (by decide)).trans hx8) ((hs3_reg .x17 (by decide)).trans hx17)
    ((hs3_reg .x24 (by decide)).trans hx24) hs3_x25 ((hs3_reg .x28 (by decide)).trans hx28)
    hs3_bytes (fun s hs => (read_digest_congr s3 state _ (o_low_addr_al s)
      (fun j hj => hs3_mem _ (o_low_word_lt s j (Nat.lt_trans hs hlow_len) hj) (o_low_word_ge s j))).trans (hlow s hs))
  clear hbd_o67
  intro s6; dsimp only; intro hs6_pc hs6_x24 hs6_x25 hs6_reg hs6_bytes hs6_tops hs6_5bit_pre hs6_mem_safe
  apply open_stage_o47_cps ml0 ml5 lowSibs hsplit hlow_len pre4 hbd_o47
    s6 hs6_pc ((hs6_reg .x17 (by decide)).trans ((hs3_reg .x17 (by decide)).trans hx17))
    hs6_x25 ((hs6_reg .x28 (by decide)).trans ((hs3_reg .x28 (by decide)).trans hx28))
    ((hs6_reg .x29 (by decide)).trans ((hs3_reg .x29 (by decide)).trans hx29))
    hs6_bytes (fun s hs => (read_digest_congr s6 state _ (o_low_addr_al s)
      (fun j hj => (hs6_mem_safe _ (o_low_word_lt s j (Nat.lt_trans hs hlow_len) hj)
        (Or.inl ⟨o_low_word_ge s j, o_low_word_lt5 s j (Nat.lt_trans hs hlow_len) hj⟩)).trans
        (hs3_mem _ (o_low_word_lt s j (Nat.lt_trans hs hlow_len) hj) (o_low_word_ge s j)))).trans (hlow s hs))
  clear hbd_o47
  intro s9; dsimp only; intro hs9_pc hs9_x25 hs9_reg hs9_bytes hs9_mem hs9_byte
  refine openReachLe_mono
    (open_stage_stream vals hvals_lt256 salt5.length hk_vals hvals_bd capSibs pre6 hcap_len hbd_stream
      s9 hs9_pc
      ((hs9_reg .x23 (by decide)).trans ((hs6_reg .x23 (by decide)).trans ((hs3_reg .x23 (by decide)).trans hx23)))
      (by rw [hs9_reg .x24 (by decide), hs6_x24, hvals_len])
      hs9_x25
      ((hs9_reg .x26 (by decide)).trans ((hs6_reg .x26 (by decide)).trans ((hs3_reg .x26 (by decide)).trans hx26)))
      ((hs9_reg .x27 (by decide)).trans ((hs6_reg .x27 (by decide)).trans ((hs3_reg .x27 (by decide)).trans hx27)))
      ((hs9_reg .x31 (by decide)).trans ((hs6_reg .x31 (by decide)).trans ((hs3_reg .x31 (by decide)).trans hx31)))
      hs9_bytes
      (fun i hi => by
        have hi_lt : i < 3 * LENGTH := Nat.lt_of_lt_of_le hi hvals_bd
        rw [hs9_byte _ (o_5bit_lt i hi_lt) (o_5bit_ge_low i)]
        by_cases h1 : i < salt5.length
        · have hi_sl : OPEN_SCRATCH_5BIT + i < OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 _) (Nat.le_add_right _ _)
          rw [hs6_5bit_pre _ (o_5bit_lt i hi_lt) (Nat.le_add_right _ _) hi_sl,
              hs3_byte _ (o_5bit_lt i hi_lt) (o_5bit_ge_low i),
              h5salt i h1]
          simp only [vals, List.append_assoc, List.getElem_append_left h1]
        · by_cases h2 : i < salt5.length + lowSibs.length
          · have hi_sl : OPEN_SCRATCH_5BIT + i < OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length := by
              rw [Nat.add_assoc]; exact Nat.add_lt_add_left h2 _
            have hge1 : salt5.length ≤ i := Nat.le_of_not_lt h1
            have hsub_lt : i - salt5.length < lowSibs.length := Nat.sub_lt_left_of_lt_add hge1 h2
            have haddr_eq : OPEN_SCRATCH_5BIT + i = OPEN_SCRATCH_5BIT + salt5.length + (i - salt5.length) := by
              rw [Nat.add_assoc, Nat.add_sub_of_le hge1]
            rw [hs6_5bit_pre _ (o_5bit_lt i hi_lt) (Nat.le_add_right _ _) hi_sl,
                hs3_byte _ (o_5bit_lt i hi_lt) (o_5bit_ge_low i),
                haddr_eq, h5low (i - salt5.length) hsub_lt]
            simp only [vals, List.append_assoc, List.getElem_append_right hge1,
              List.getElem_append_left (by simp only [List.length_map]; exact hsub_lt : i - salt5.length < (lowSibs.map _).length),
              List.getElem_map]
          · have hge2 : salt5.length + lowSibs.length ≤ i := Nat.le_of_not_lt h2
            have hch : i - (salt5.length + lowSibs.length) < ml5 / 15 := by
              rw [hvals_len] at hi; exact Nat.sub_lt_left_of_lt_add hge2 hi
            have haddr_eq : OPEN_SCRATCH_5BIT + i = OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length + (i - (salt5.length + lowSibs.length)) := by
              rw [Nat.add_assoc OPEN_SCRATCH_5BIT, Nat.add_assoc OPEN_SCRATCH_5BIT, Nat.add_sub_of_le hge2]
            rw [haddr_eq, hs6_tops (i - (salt5.length + lowSibs.length)) hch]
            dsimp only [vals]
            rw [List.getElem_append_right (by simp only [List.length_append, List.length_map]; exact hge2)]
            simp only [List.getElem_map, List.length_append, List.length_map]; rfl)
      (fun s hs => (read_digest_congr s9 state _ (o_cap_addr_al s)
        (fun j hj => (hs9_mem _ (o_cap_word_lt s j (Nat.lt_trans hs hcap_len) hj) (o_cap_word_ge_low s j)).trans
          ((hs6_mem_safe _ (o_cap_word_lt s j (Nat.lt_trans hs hcap_len) hj) (Or.inr (o_cap_word_ge_cap s j))).trans
            (hs3_mem _ (o_cap_word_lt s j (Nat.lt_trans hs hcap_len) hj) (o_cap_word_ge_low s j))))).trans (hcap s hs)))
    le_rfl ?_
  intro e ⟨h1, h2, h3, h4, h5⟩
  simp only [charge_charge, Execution.charge, Nat.zero_add] at h3 h4 h5 ⊢
  rw [hfull_eq]
  refine ⟨h1, h2, ?_, h4, h5⟩
  rw [hp5_len, hp3_len, hvals_len] at h3
  exact codec_cycles_le salt5.length ml0 ml5 ml6 capSibs.length lowSibs.length (ml5 / 15) e.cycles hml_sum rfl h3

/-! ### Phase 3: Emit `28 * mLow` Low Sibling Bytes + 3-Bit Remainders (`126..146`) -/

theorem open_phase3_loop (ml0 ml5 : Nat) (lowSibs capSibs : List Digest)
    (hsplit : ml0 + ml5 ≤ lowSibs.length)
    (saltBytes : List Byte) (salt5 : List Nat)
    (hsalt5_lt : ∀ v ∈ salt5, v < 32) (hsalt5_len : salt5.length ≤ LENGTH)
    (hlow_len : lowSibs.length < LENGTH) (hcap_len : capSibs.length < 128)
    (hproof_bd : (codecFull ml0 ml5 saltBytes salt5 lowSibs capSibs).length ≤ 48 * LENGTH)
    (t rem : Nat) (hsum : t + rem = lowSibs.length)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 126))
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 ml0)
    (hx17 : state.getReg .x17 = BitVec.ofNat 64 (ml0 + ml5))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 t)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + t))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + saltBytes.length + 28 * t))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 salt5.length)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 lowSibs.length)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 capSibs.length)
    (hsalt : ∀ j (hj : j < saltBytes.length),
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = saltBytes[j])
    (h5salt : ∀ i (hi : i < salt5.length),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 salt5[i])
    (hdone28 : ∀ s (hs : s < t), ∀ b < 28,
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + saltBytes.length + 28 * s + b)) =
        (lowSibs[s]'(by omega)).extractLsb' (8 * b) 8)
    (hdone5 : ∀ s (hs : s < t),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + s)) =
        BitVec.ofNat 8 (((lowSibs[s]'(by omega)).toNat / 2 ^ 224) % 8))
    (hlow : ∀ s (hs : s < lowSibs.length),
      readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s])
    (hcap : ∀ s (hs : s < capSibs.length),
      readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) :
    let ml6 := lowSibs.length - ml0 - ml5
    OpenReachLe (182 * rem + 2 + codecSteps salt5.length ml0 ml5 ml6 capSibs.length) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧
      e.cycles ≤ 182 * rem + 2 + codecCycles salt5.length ml0 ml5 ml6 capSibs.length ∧
      (e.state.getReg .x11).toNat = (codecFull ml0 ml5 saltBytes salt5 lowSibs capSibs).length ∧
      (∀ j (hj : j < (codecFull ml0 ml5 saltBytes salt5 lowSibs capSibs).length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
          (codecFull ml0 ml5 saltBytes salt5 lowSibs capSibs)[j])) := by
  dsimp only
  have hM := o_mem_eq; have hL := o_len_eq
  set ml6 := lowSibs.length - ml0 - ml5
  let low28Bytes := lowSibs.flatMap (digestToBytes 28)
  have hlow28_len : low28Bytes.length = 28 * lowSibs.length :=
    o_flatMap_const_len lowSibs _ 28 (fun _ _ => by simp [digestToBytes])
  have hsb28_bd : saltBytes.length + 28 * lowSibs.length ≤ 48 * LENGTH := by
    have hcl := codecFull_length ml0 ml5 saltBytes salt5 lowSibs capSibs hsplit
    omega
  induction rem generalizing t state with
  | zero =>
    have ht_eq : t = lowSibs.length := by omega
    let sBr := execInstrBr state (.BGEU .x20 .x29 0x0050#13)
    let sJ0 := execInstrBr sBr (.JAL .x0 0x000234#21)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 146) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 lowSibs.length) = false :=
        o_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx29, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0050#13 = BitVec.ofNat 64 80 by decide, o_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hJ0_pc : sJ0.pc = BitVec.ofNat 64 (0x1000 + 4 * 287) := by
      simp only [sJ0, execInstrBr, setPC_pc, hBr_pc]
      rw [show signExtend21 0x000234#21 = BitVec.ofNat 64 564 by decide, o_ofNat_add]
    have hJ0_reg : ∀ r, sJ0.getReg r = state.getReg r := fun r =>
      (o_getReg_jal_x0 sBr _ r).trans (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg]))
    have hJ0_mem : ∀ a, sJ0.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sBr _ a rfl).trans (hBr_mem a)
    rw [show 182 * 0 + 2 + codecSteps salt5.length ml0 ml5 ml6 capSibs.length =
        1 + (1 + codecSteps salt5.length ml0 ml5 ml6 capSibs.length) by omega]
    apply openReachLe_single (.BGEU .x20 .x29 0x0050#13) (by decide) odm_122_bgeu (by simp) state hpc rfl
    apply openReachLe_single (.JAL .x0 0x000234#21) (by decide) odm_146_jal (by simp) sBr hBr_pc rfl
    refine openReachLe_mono
      (open_codec_spec ml0 ml5 lowSibs capSibs hsplit saltBytes salt5 hsalt5_lt hsalt5_len hlow_len hcap_len hproof_bd
        sJ0 hJ0_pc ((hJ0_reg .x8).trans hx8) ((hJ0_reg .x17).trans hx17)
        ((hJ0_reg .x23).trans hx23) (by rw [hJ0_reg, hx24, ht_eq])
        (by rw [hJ0_reg, hx25, ht_eq, List.length_append, hlow28_len]; congr 1; omega)
        ((hJ0_reg .x26).trans hx26) ((hJ0_reg .x27).trans hx27) ((hJ0_reg .x28).trans hx28)
        ((hJ0_reg .x29).trans hx29) ((hJ0_reg .x31).trans hx31)
        (fun j hj => by
          rw [o_getByte_of_getMem_eq sJ0 state _ (hJ0_mem _)]
          by_cases hlt : j < saltBytes.length
          · rw [List.getElem_append_left hlt]; exact hsalt j hlt
          · rw [List.getElem_append_right (by omega)]
            have hj2 : j - saltBytes.length < (lowSibs.flatMap (digestToBytes 28)).length := by rw [List.length_append] at hj; omega
            rw [o_flatMap_const_get lowSibs (digestToBytes 28) 28 (by decide) (fun _ _ => by simp [digestToBytes]) (j - saltBytes.length) hj2]
            simp only [digestToBytes, List.getElem_map, List.getElem_range]
            have haddr : OPEN_PROOF_BASE + j = OPEN_PROOF_BASE + saltBytes.length + 28 * ((j - saltBytes.length) / 28) + ((j - saltBytes.length) % 28) := by omega
            rw [haddr]
            exact hdone28 ((j - saltBytes.length) / 28) (by rw [hlow28_len] at hj2; omega) ((j - saltBytes.length) % 28) (Nat.mod_lt _ (by decide)))
        (fun s hs => (read_digest_congr sJ0 state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hJ0_mem _)).trans (hlow s hs))
        (fun s hs => (read_digest_congr sJ0 state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hJ0_mem _)).trans (hcap s hs))
        (fun i hi => (o_getByte_of_getMem_eq sJ0 state _ (hJ0_mem _)).trans (h5salt i hi))
        (fun s hs => (o_getByte_of_getMem_eq sJ0 state _ (hJ0_mem _)).trans (hdone5 s (by omega))))
      le_rfl ?_
    intro e ⟨h1, h2, h3, h4, h5⟩
    simp only [instructionCycles, Execution.charge, Nat.zero_add]
    change e.cycles ≤ codecCycles salt5.length ml0 ml5 ml6 capSibs.length at h3
    exact ⟨h1, h2, by omega, h4, h5⟩
  | succ rem' ih =>
    have ht_lt : t < lowSibs.length := by omega
    let sBr := execInstrBr state (.BGEU .x20 .x29 0x0050#13)
    let sPre := openPhase3PreCopyBlock.foldl execInstrBr sBr
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 127) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 lowSibs.length) = true := o_ult_of_lt (by omega) (by omega) ht_lt
      simp only [sBr, execInstrBr, hx20, hx29, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hPre_pc : sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * 131) := by
      rw [pc_foldl_linear openPhase3PreCopyBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hPre_mem : ∀ a, sPre.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase3PreCopyBlock sBr a (by decide) (by simp)).trans (hBr_mem a)
    have hPre_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x12] → sPre.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openPhase3PreCopyBlock sBr r
        (reg_not_in_block openPhase3PreCopyBlock [.x6, .x10, .x11, .x12] (by decide) r hr)).trans
        (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg]))
    have hPre_x10 : sPre.getReg .x10 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * t) := by
      have hx20' : sBr.getReg .x20 = BitVec.ofNat 64 t := (getReg_execInstrBr_of_ne state _ .x20 (by decide)).trans hx20
      have hx28' : sBr.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW := (getReg_execInstrBr_of_ne state _ .x28 (by decide)).trans hx28
      simp only [sPre, openPhase3PreCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx20', hx28',
        o_sh5, o_ofNat_shl, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hPre_x11 : sPre.getReg .x11 = BitVec.ofNat 64 0 := by
      simp only [sPre, openPhase3PreCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hPre_x12 : sPre.getReg .x12 = BitVec.ofNat 64 28 := by
      simp only [sPre, openPhase3PreCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_28, BitVec.zero_add]
    refine openReachLe_mono (b1 := 1 + (openPhase3PreCopyBlock.length + (6 * 28 + (openPhase3PostCopyBlock.length + (1 +
        (182 * rem' + 2 + codecSteps salt5.length ml0 ml5 ml6 capSibs.length)))))) ?_
      (by change 1 + (4 + (168 + (8 + (1 + _)))) ≤ _; omega) (fun e hp => hp)
    apply openReachLe_single (.BGEU .x20 .x29 0x0050#13) (by decide) odm_122_bgeu (by simp) state hpc rfl
    apply openReachLe_linear openPhase3PreCopyBlock obm_p3_pre (by decide) (by decide) sBr hBr_pc
      (fun i hi => by simp only [openPhase3PreCopyBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply open_copy_bytes_loop obm_p3_copy (by decide) odm_132_bltu
      (OPEN_SCRATCH_LOW + 32 * t) (OPEN_PROOF_BASE + saltBytes.length + 28 * t) 28 0 28
      (by decide) (by decide)
      (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_PROOF_BASE; omega)
      (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; omega))
      sPre hPre_pc (by simpa using hPre_x10)
      (by simpa using (hPre_reg .x25 (by decide)).trans hx25) hPre_x11 hPre_x12
    intro sCp hCp_pc _hCp_x10 hCp_x25 hCp_reg hCp_bytes hCp_out hCp_mem
    let sPost := openPhase3PostCopyBlock.foldl execInstrBr sCp
    let sJ := execInstrBr sPost (.JAL .x0 0x1fffb4#21)
    have hCp_x20 : sCp.getReg .x20 = BitVec.ofNat 64 t := (hCp_reg .x20 (by decide)).trans ((hPre_reg .x20 (by decide)).trans hx20)
    have hCp_x24 : sCp.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + t) := (hCp_reg .x24 (by decide)).trans ((hPre_reg .x24 (by decide)).trans hx24)
    have hCp_x28 : sCp.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW := (hCp_reg .x28 (by decide)).trans ((hPre_reg .x28 (by decide)).trans hx28)
    have hPost_val : ∀ (i : Nat) (hi : i < openPhase3PostCopyBlock.length),
        memoryArgumentsValid ((openPhase3PostCopyBlock.take i).foldl execInstrBr sCp) openPhase3PostCopyBlock[i] = true := by
      intro i hi
      simp only [openPhase3PostCopyBlock, List.length_cons, List.length_nil] at hi
      interval_cases i
      · rfl
      · rfl
      · simp only [openPhase3PostCopyBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hCp_x20, hCp_x28, o_sh5, o_ofNat_shl, o_ofNat_add, o_se12_24]
        rw [show OPEN_SCRATCH_LOW + t * 2 ^ 5 + 24 = OPEN_SCRATCH_LOW + 32 * t + 24 by omega]
        exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_LOW; omega)
      · rfl
      · rfl
      · simp only [openPhase3PostCopyBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hCp_x24, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by unfold OPEN_SCRATCH_5BIT; omega)
      · rfl
      · rfl
    have hPost_pc : sPost.pc = BitVec.ofNat 64 (0x1000 + 4 * 145) := by
      rw [pc_foldl_linear openPhase3PostCopyBlock sCp (by decide), hCp_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 126) := by
      simp only [sJ, execInstrBr, setPC_pc, hPost_pc]
      rw [o_se21_neg 76 (by decide) (by decide), show (0x1000 + 4 * 145 : Nat) = (0x1000 + 4 * 126) + 76 by decide, o_add_neg _ 76 (by decide)]
    have hCp_low : ∀ s (hs : s < lowSibs.length), readBuffer sCp (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s] := fun s hs =>
      (read_digest_congr sCp state (OPEN_SCRATCH_LOW + 32 * s) (by unfold OPEN_SCRATCH_LOW; omega)
        (fun j hj => (hCp_mem (OPEN_SCRATCH_LOW + 32 * s + 8 * j) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH)
          (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_PROOF_BASE; omega)
          (by omega) (by omega) (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; omega))).trans (hPre_mem _))).trans (hlow s hs)
    have hword3 : sCp.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * t + 24)) =
        (lowSibs[t]'ht_lt).extractLsb' 192 64 := by
      have hrb := read_digest_word sCp (OPEN_SCRATCH_LOW + 32 * t) 3 (by unfold OPEN_SCRATCH_LOW; omega) (by decide)
      rw [hCp_low t ht_lt] at hrb; exact hrb.symm
    let b5Val : Byte := BitVec.ofNat 8 (((lowSibs[t]'ht_lt).toNat / 2 ^ 224) % 8)
    have hJ_mem : ∀ a, sJ.getMem a = (sCp.setByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + t)) b5Val).getMem a := by
      intro a
      rw [getMem_execInstrBr_of_no_write sPost _ a rfl]
      simp only [sPost, openPhase3PostCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hCp_x20, hCp_x28, hCp_x24, o_sh5, o_sh32, o_ofNat_shl, o_ofNat_add, o_se12_0, o_se12_24, o_se12_7, o_bv64_add_zero]
      rw [show OPEN_SCRATCH_LOW + t * 2 ^ 5 + 24 = OPEN_SCRATCH_LOW + 32 * t + 24 by omega,
          hword3, o_word3_bits_224_w3, o_truncate8_ofNat]
      exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem]) _ _ a
    have hJ_byte : ∀ a, sJ.getByte a = (sCp.setByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + t)) b5Val).getByte a := fun a => by
      simp only [MachineState.getByte, hJ_mem]
    have hPost_reg : ∀ r, r ∉ [.x6, .x10, .x20, .x24] → sPost.getReg r = sCp.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openPhase3PostCopyBlock sCp r
        (reg_not_in_block openPhase3PostCopyBlock [.x6, .x10, .x20, .x24] (by decide) r hr)
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (t + 1) := by
      rw [getReg_execInstrBr_of_ne sPost _ .x20 (by decide)]
      simp only [sPost, openPhase3PostCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hCp_x20, o_se12_1, o_ofNat_add]
    have hJ_x24 : sJ.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + (t + 1)) := by
      rw [getReg_execInstrBr_of_ne sPost _ .x24 (by decide)]
      simp only [sPost, openPhase3PostCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hCp_x24, o_se12_1, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hJ_x25 : sJ.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + saltBytes.length + 28 * (t + 1)) := by
      rw [getReg_execInstrBr_of_ne sPost _ .x25 (by decide), hPost_reg .x25 (by decide), hCp_x25]
      exact congrArg (BitVec.ofNat 64) (by omega)
    apply openReachLe_linear openPhase3PostCopyBlock obm_p3_post (by decide) (by decide) sCp hCp_pc hPost_val
    apply openReachLe_single (.JAL .x0 0x1fffb4#21) (by decide) odm_141_jal (by simp) sPost hPost_pc rfl
    refine openReachLe_mono (ih (t + 1) (by omega) sJ hJ_pc
      ((getReg_execInstrBr_of_ne sPost _ .x8 (by decide)).trans ((hPost_reg .x8 (by decide)).trans ((hCp_reg .x8 (by decide)).trans ((hPre_reg .x8 (by decide)).trans hx8))))
      ((getReg_execInstrBr_of_ne sPost _ .x17 (by decide)).trans ((hPost_reg .x17 (by decide)).trans ((hCp_reg .x17 (by decide)).trans ((hPre_reg .x17 (by decide)).trans hx17))))
      hJ_x20
      ((getReg_execInstrBr_of_ne sPost _ .x23 (by decide)).trans ((hPost_reg .x23 (by decide)).trans ((hCp_reg .x23 (by decide)).trans ((hPre_reg .x23 (by decide)).trans hx23))))
      hJ_x24 hJ_x25
      ((getReg_execInstrBr_of_ne sPost _ .x26 (by decide)).trans ((hPost_reg .x26 (by decide)).trans ((hCp_reg .x26 (by decide)).trans ((hPre_reg .x26 (by decide)).trans hx26))))
      ((getReg_execInstrBr_of_ne sPost _ .x27 (by decide)).trans ((hPost_reg .x27 (by decide)).trans ((hCp_reg .x27 (by decide)).trans ((hPre_reg .x27 (by decide)).trans hx27))))
      ((getReg_execInstrBr_of_ne sPost _ .x28 (by decide)).trans ((hPost_reg .x28 (by decide)).trans hCp_x28))
      ((getReg_execInstrBr_of_ne sPost _ .x29 (by decide)).trans ((hPost_reg .x29 (by decide)).trans ((hCp_reg .x29 (by decide)).trans ((hPre_reg .x29 (by decide)).trans hx29))))
      ((getReg_execInstrBr_of_ne sPost _ .x31 (by decide)).trans ((hPost_reg .x31 (by decide)).trans ((hCp_reg .x31 (by decide)).trans ((hPre_reg .x31 (by decide)).trans hx31))))
      (fun j hj => by
        rw [hJ_byte, o_setByte_getByte_of_ne _ (OPEN_PROOF_BASE + j) (OPEN_SCRATCH_5BIT + salt5.length + t) _
          (by unfold OPEN_PROOF_BASE; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
          (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega),
          hCp_out (OPEN_PROOF_BASE + j) (by unfold OPEN_PROOF_BASE; omega) (Or.inl (by omega)),
          o_getByte_of_getMem_eq sPre state _ (hPre_mem _)]
        exact hsalt j hj)
      (fun i hi => by
        rw [hJ_byte, o_setByte_getByte_of_ne _ (OPEN_SCRATCH_5BIT + i) (OPEN_SCRATCH_5BIT + salt5.length + t) _
          (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega),
          hCp_out (OPEN_SCRATCH_5BIT + i) (by unfold OPEN_SCRATCH_5BIT; omega)
            (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)),
          o_getByte_of_getMem_eq sPre state _ (hPre_mem _)]
        exact h5salt i hi)
      (fun s hs b hb => by
        rw [hJ_byte, o_setByte_getByte_of_ne _ (OPEN_PROOF_BASE + saltBytes.length + 28 * s + b) (OPEN_SCRATCH_5BIT + salt5.length + t) _
          (by unfold OPEN_PROOF_BASE; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
          (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)]
        by_cases hst : s = t
        · subst hst
          have hcb := hCp_bytes b hb
          simp only [Nat.add_zero] at hcb
          rw [hcb, o_getByte_of_getMem_eq sPre state _ (hPre_mem _),
              o_readBuffer_32_byte state (OPEN_SCRATCH_LOW + 32 * s) b (by omega), hlow s ht_lt]
        · rw [hCp_out (OPEN_PROOF_BASE + saltBytes.length + 28 * s + b) (by unfold OPEN_PROOF_BASE; omega) (Or.inl (by omega)),
              o_getByte_of_getMem_eq sPre state _ (hPre_mem _)]
          exact hdone28 s (by omega) b hb)
      (fun s hs => by
        rw [hJ_byte]
        by_cases hst : s = t
        · subst hst; rw [o_setByte_getByte_eq]
        · rw [o_setByte_getByte_of_ne _ (OPEN_SCRATCH_5BIT + salt5.length + s) (OPEN_SCRATCH_5BIT + salt5.length + t) _
            (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega),
            hCp_out (OPEN_SCRATCH_5BIT + salt5.length + s) (by unfold OPEN_SCRATCH_5BIT; omega)
              (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)),
            o_getByte_of_getMem_eq sPre state _ (hPre_mem _)]
          exact hdone5 s (by omega))
      (fun s hs => by
        rw [read_digest_congr sJ sCp (OPEN_SCRATCH_LOW + 32 * s) (by unfold OPEN_SCRATCH_LOW; omega)
          (fun j hj => (hJ_mem _).trans (o_setByte_getMem_of_region_disj sCp (OPEN_SCRATCH_LOW + 32 * s + 8 * j)
            (OPEN_SCRATCH_5BIT + salt5.length + t) OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP _
            (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
            (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP; omega)
            (Or.inl (by unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_5BIT; omega))))]
        exact hCp_low s hs)
      (fun s hs => by
        rw [read_digest_congr sJ state (OPEN_SCRATCH_CAP + 32 * s) (by unfold OPEN_SCRATCH_CAP; omega)
          (fun j hj => (hJ_mem _).trans
            ((o_setByte_getMem_of_region_disj sCp (OPEN_SCRATCH_CAP + 32 * s + 8 * j) (OPEN_SCRATCH_5BIT + salt5.length + t)
              OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP _ (by unfold OPEN_SCRATCH_CAP; omega)
              (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
              (by unfold OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP; omega)
              (Or.inr (by unfold OPEN_SCRATCH_CAP; omega))).trans
              ((hCp_mem (OPEN_SCRATCH_CAP + 32 * s + 8 * j) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH)
                (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_PROOF_BASE; omega)
                (by omega) (by omega) (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))).trans (hPre_mem _))))]
        exact hcap s hs)) le_rfl ?_
    intro e ⟨h1, h2, h3, h4, h5⟩
    have hcy1 : blockCycles openPhase3PreCopyBlock = 4 := rfl
    have hcy2 : blockCycles openPhase3PostCopyBlock = 8 := rfl
    simp only [hcy1, hcy2, instructionCycles, Execution.charge, Nat.zero_add]
    exact ⟨h1, h2, by omega, h4, h5⟩


end CommitGolfCandidate
