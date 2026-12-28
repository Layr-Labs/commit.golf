import CommitGolfCandidate.Check.DecodeBase

/-! Phase 3d: The three mixed-radix top-digit decoder stages (`738..928` → `187`):
- Stage 1 (`ck_stage_top21`, `738..784` → `785`): base-21 (`21^9 → 5B`, slots `0 .. ml0 - 1`)
- Stage 2 (`ck_stage_top67`, `785..878` → `879`): base-67 (`67^15 → 11B + 3b`, slots `ml0 .. ml0 + ml5 - 1`)
- Stage 3 (`ck_stage_top47`, `879..928` → `187`): base-47 (`47^10 → 7B`, slots `ml0 + ml5 .. ml - 1`) -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp

/-! ### `decodeBase{21,67,47}` closed-form `if-then-else` lemmas -/

theorem decodeBase21_eq_ite (len acc : Nat) :
    decodeBase21 len acc =
      if acc / 21 ^ len = 0 then some ((List.range len).map fun k => (acc / 21 ^ k) % 21)
      else none := by
  induction len generalizing acc with
  | zero => simp [decodeBase21]
  | succ len ih =>
    rw [decodeBase21, ih (acc / 21), Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    split_ifs with h0
    · simp only [Option.map_some, Option.some.injEq]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.pow_zero, Nat.div_one, List.cons.injEq, true_and]
      apply List.map_congr_left; intro k _
      simp only [Function.comp_def, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    · rfl

theorem decodeBase67_eq_ite (len acc : Nat) :
    decodeBase67 len acc =
      if acc / 67 ^ len = 0 then some ((List.range len).map fun k => (acc / 67 ^ k) % 67)
      else none := by
  induction len generalizing acc with
  | zero => simp [decodeBase67]
  | succ len ih =>
    rw [decodeBase67, ih (acc / 67), Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    split_ifs with h0
    · simp only [Option.map_some, Option.some.injEq]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.pow_zero, Nat.div_one, List.cons.injEq, true_and]
      apply List.map_congr_left; intro k _
      simp only [Function.comp_def, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    · rfl

theorem decodeBase47_eq_ite (len acc : Nat) :
    decodeBase47 len acc =
      if acc / 47 ^ len = 0 then some ((List.range len).map fun k => (acc / 47 ^ k) % 47)
      else none := by
  induction len generalizing acc with
  | zero => simp [decodeBase47]
  | succ len ih =>
    rw [decodeBase47, ih (acc / 47), Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    split_ifs with h0
    · simp only [Option.map_some, Option.some.injEq]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.pow_zero, Nat.div_one, List.cons.injEq, true_and]
      apply List.map_congr_left; intro k _
      simp only [Function.comp_def, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    · rfl

/-! ### Stage 1: Base-21 (`21^9 → 5B`, words `738..784` → `785`) -/

private theorem ck_t21_chunk_loop {b c : Nat}
    (c21Base : Nat) (c21Bytes low28Bytes : List Byte) (low3 : List Nat)
    (ml0 ml : Nat) (hml0_le : ml0 ≤ ml) (hml_lt : ml < LENGTH)
    (hc21_len : c21Bytes.length = 5 * (ml0 / 9))
    (hl28_len : low28Bytes.length = 28 * ml) (hl3_len : low3.length = ml) (hl3_lt : ∀ v ∈ low3, v < 8)
    (hsrc_lt : c21Base + c21Bytes.length ≤ SCRATCH_SIB_LOW)
    (ch remCh : Nat) (hsum : ch + remCh = ml0 / 9)
    (prevTops : List Nat) (hpt_len : prevTops.length = 9 * ch)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 743))
    (hx9 : state.getReg .x9 = 21#64)
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 (ml0 / 9))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 ch)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (c21Base + 5 * ch))
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW)
    (hsrc : ∀ j (hj : j < c21Bytes.length), state.getByte (BitVec.ofNat 64 (c21Base + j)) = c21Bytes[j])
    (hdone : ∀ s (hs : s < 9 * ch),
      readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) +
          low3[s]'(by omega) * 2 ^ 224 + prevTops[s]'(by omega) * 2 ^ 227))
    (hrem : ∀ s (hs : s < ml), 9 * ch ≤ s →
      readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low3[s]'(by omega) * 2 ^ 224))
    {f : List Nat → OracleComp World Bool}
    (hcont : ∀ dss,
      (((List.range (ml0 / 9)).drop ch).mapM fun ch' =>
        decodeBase21 9 (bytesToNatLE ((c21Bytes.drop (5 * ch')).take 5))) = some dss →
      (prevTops ++ dss.flatten).length = 9 * (ml0 / 9) →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 771) →
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x17, .x20, .x21] → s'.getReg r = state.getReg r) →
      s'.getReg .x20 = BitVec.ofNat 64 (ml0 / 9) →
      s'.getReg .x21 = BitVec.ofNat 64 (c21Base + 5 * (ml0 / 9)) →
      (∀ s (hs : s < 9 * (ml0 / 9)),
        readBuffer s' (SCRATCH_SIB_LOW + 32 * s) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) +
            low3[s]'(by omega) * 2 ^ 224 + (prevTops ++ dss.flatten).getD s 0 * 2 ^ 227)) →
      (∀ s (hs : s < ml), 9 * (ml0 / 9) ≤ s →
        readBuffer s' (SCRATCH_SIB_LOW + 32 * s) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low3[s]'(by omega) * 2 ^ 224)) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_LOW ∨ SCRATCH_SIB_LOW + 32 * (9 * (ml0 / 9)) ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (f (prevTops ++ dss.flatten)) c) :
    CheckReach (144 * remCh + 5 + b) state
      (match ((List.range (ml0 / 9)).drop ch).mapM fun ch' =>
          decodeBase21 9 (bytesToNatLE ((c21Bytes.drop (5 * ch')).take 5)) with
       | none => pure false
       | some dss => f (prevTops ++ dss.flatten)) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hSL : SCRATCH_SIB_LOW = 0x440000000 := rfl
  let g : Nat → Option (List Nat) := fun ch' =>
    decodeBase21 9 (bytesToNatLE ((c21Bytes.drop (5 * ch')).take 5))
  change CheckReach (144 * remCh + 5 + b) state
    (match ((List.range (ml0 / 9)).drop ch).mapM g with | none => pure false | some dss => f (prevTops ++ dss.flatten)) c
  induction remCh generalizing ch prevTops state with
  | zero =>
    have hch_eq : ch = ml0 / 9 := by omega
    have hdrop_nil : (List.range (ml0 / 9)).drop ch = [] := List.drop_eq_nil_of_le (by simp; omega)
    let sBr := execInstrBr state (.BGEU .x20 .x16 0x70#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 771) := by
      have hult : BitVec.ult (BitVec.ofNat 64 ch) (BitVec.ofNat 64 (ml0 / 9)) = false :=
        ck_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx16, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x70#13 = BitVec.ofNat 64 112 by decide, ck_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    simp only [Nat.mul_zero, Nat.zero_add, hdrop_nil, List.mapM_nil, pure]
    refine checkReach_mono (b1 := 1 + b) ?_ (by omega) le_rfl
    apply checkReach_single (.BGEU .x20 .x16 0x70#13) (by decide) ckd_743 (by simp) state hpc rfl
    exact hcont [] (by simp [hdrop_nil]) (by simp [hpt_len, hch_eq]) sBr hBr_pc
      (fun r _ => hBr_reg r) (by rw [hBr_reg, hx20, hch_eq]) (by rw [hBr_reg, hx21, hch_eq])
      (fun s hs => by
        rw [read_digest_congr sBr state _ (by omega) (fun _ _ => hBr_mem _)]
        simp only [List.flatten_nil, List.append_nil, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : s < prevTops.length), Option.getD_some]
        exact hdone s (by omega))
      (fun s hs hge => (read_digest_congr sBr state _ (by omega) (fun _ _ => hBr_mem _)).trans (hrem s hs (by omega)))
      (fun a _ _ => hBr_mem _)
  | succ remCh' ih =>
    have hch_lt : ch < ml0 / 9 := by omega
    have hdrop_cons : (List.range (ml0 / 9)).drop ch = ch :: (List.range (ml0 / 9)).drop (ch + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    let cb := (c21Bytes.drop (5 * ch)).take 5
    have hcbl : cb.length = 5 := by simp only [cb, List.length_take, List.length_drop, hc21_len]; omega
    let acc := bytesToNatLE cb
    have hacc_lt : acc < 2 ^ 40 := by
      have h1 := ck_bytesToNatLE_lt cb; rw [hcbl] at h1; exact h1
    have hacc_lt64 : acc < 2 ^ 64 := lt_trans hacc_lt (by decide)
    have hg_eq : g ch = decodeBase21 9 acc := rfl
    let s1 := execInstrBr state (.BGEU .x20 .x16 0x70#13)
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 744) := by
      have hult : BitVec.ult (BitVec.ofNat 64 ch) (BitVec.ofNat 64 (ml0 / 9)) = true :=
        ck_ult_of_lt (by omega) (by omega) hch_lt
      simp only [s1, execInstrBr, hx20, hx16, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hs1_reg : ∀ r, s1.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hs1_mem : ∀ a, s1.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    let s2 := ckb_744_746.foldl execInstrBr s1
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 747) := by
      rw [pc_foldl_linear ckb_744_746 s1 (by decide), hs1_pc, ← BitVec.ofNat_add]; rfl
    have hs2_mem : ∀ a, s2.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_744_746 s1 a (by decide) (by simp)).trans (hs1_mem a)
    have hs2_reg : ∀ r, r ∉ [.x10, .x12, .x13] → s2.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved ckb_744_746 s1 r
        (reg_not_in_block ckb_744_746 [.x10, .x12, .x13] (by decide) r hr)).trans (hs1_reg r)
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 (bytesToNatLE (cb.take 0)) := by
      simp only [s2, ckb_744_746, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x0#12 = 0 by decide]; rfl
    have hs2_x12 : s2.getReg .x12 = BitVec.ofNat 64 0 := by
      simp only [s2, ckb_744_746, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x0#12 = 0 by decide]; rfl
    have hs2_x13 : s2.getReg .x13 = BitVec.ofNat 64 5 := by
      simp only [s2, ckb_744_746, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x5#12 = BitVec.ofNat 64 5 by decide, BitVec.zero_add]
    rw [hdrop_cons, List.mapM_cons, hg_eq, decodeBase21_eq_ite,
      show 144 * (remCh' + 1) + 5 + b = 1 + (ckb_744_746.length + (7 * 5 + (ckb_754_756.length +
        (11 * 9 + (1 + (ckb_769_769.length + (1 + (144 * remCh' + 5 + b)))))))) by
        change _ = 1 + (3 + (35 + (3 + (99 + (1 + (1 + (1 + _))))))); omega]
    apply checkReach_single (.BGEU .x20 .x16 0x70#13) (by decide) ckd_743 (by simp) state hpc rfl
    apply checkReach_linear ckb_744_746 ckbm_744_746 (by decide) (by decide) s1 hs1_pc
      (fun i hi => by simp only [ckb_744_746, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_d1_read_loop10 747 (by decide) ckbm_747_752 ckd_753
      (c21Base + 5 * ch) cb 5 (by decide) hcbl (by omega) 0 5 (by decide) rfl
      s2 hs2_pc hs2_x10 hs2_x12 hs2_x13 (by rw [hs2_reg .x21 (by decide), hx21, Nat.add_zero])
      (fun j hj => by
        rw [ck_getByte_of_getMem_eq s2 state _ (hs2_mem _), show c21Base + 5 * ch + j = c21Base + (5 * ch + j) by omega,
          hsrc (5 * ch + j) (by omega)]
        simp only [cb, List.getElem_take, List.getElem_drop])
    intro s3 hs3_pc hs3_x10 hs3_x21 hs3_reg hs3_mem
    let s4 := ckb_754_756.foldl execInstrBr s3
    have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 757) := by
      rw [pc_foldl_linear ckb_754_756 s3 (by decide), hs3_pc, ← BitVec.ofNat_add]; rfl
    have hs4_mem : ∀ a, s4.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_754_756 s3 a (by decide) (by simp)).trans ((hs3_mem a).trans (hs2_mem a))
    have hs4_reg : ∀ r, r ∉ [.x11, .x12, .x13] → s4.getReg r = s3.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved ckb_754_756 s3 r
        (reg_not_in_block ckb_754_756 [.x11, .x12, .x13] (by decide) r hr)
    have hs3_x20 : s3.getReg .x20 = BitVec.ofNat 64 ch := (hs3_reg .x20 (by decide)).trans ((hs2_reg .x20 (by decide)).trans hx20)
    have hs4_x11 : s4.getReg .x11 = BitVec.ofNat 64 (9 * ch) := by
      simp only [s4, ckb_754_756, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        hs3_x20, show signExtend12 0x9#12 = BitVec.ofNat 64 9 by decide, BitVec.zero_add, ck_ofNat_mul]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs4_x12 : s4.getReg .x12 = BitVec.ofNat 64 0 := by
      simp only [s4, ckb_754_756, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x0#12 = 0 by decide]; rfl
    have hs4_x13 : s4.getReg .x13 = BitVec.ofNat 64 9 := by
      simp only [s4, ckb_754_756, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x9#12 = BitVec.ofNat 64 9 by decide, BitVec.zero_add]
    apply checkReach_linear ckb_754_756 ckbm_754_756 (by decide) (by decide) s3 hs3_pc
      (fun i hi => by simp only [ckb_754_756, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_d1_digit_loop 757 21 (by decide) (by decide) (by decide) ckbm_757_766 ckd_767
      low28Bytes low3 ml hml_lt hl28_len hl3_len hl3_lt (9 * ch) 9 0 9 (by decide) rfl (by omega) acc hacc_lt64
      s4 hs4_pc ((hs4_reg .x9 (by decide)).trans ((hs3_reg .x9 (by decide)).trans ((hs2_reg .x9 (by decide)).trans hx9)))
      ((hs4_reg .x10 (by decide)).trans hs3_x10) hs4_x11 hs4_x12 hs4_x13
      ((hs4_reg .x28 (by decide)).trans ((hs3_reg .x28 (by decide)).trans ((hs2_reg .x28 (by decide)).trans hx28)))
      (fun s hs hge => (read_digest_congr s4 state _ (by omega) (fun _ _ => hs4_mem _)).trans (hrem s hs (by omega)))
    intro s5 hs5_pc hs5_x10 _hs5_x12 hs5_reg hs5_dig hs5_out
    let sBr := execInstrBr s5 (.BNE .x10 .x0 0x19c8#13)
    have hBr_reg : ∀ r, sBr.getReg r = s5.getReg r := fun r => getReg_execInstrBr_of_ne s5 _ r (by simp [instrDestReg])
    have hBr_mem : ∀ a, sBr.getMem a = s5.getMem a := fun a => getMem_execInstrBr_of_no_write s5 _ a rfl
    apply checkReach_single (.BNE .x10 .x0 0x19c8#13) (by decide) ckd_768 (by simp) s5 hs5_pc rfl
    by_cases hres : acc / 21 ^ 9 = 0
    · simp only [hres, ↓reduceIte]
      let ds := (List.range 9).map fun k => (acc / 21 ^ k) % 21
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 769) := by
        have h10 : s5.getReg .x10 = 0#64 := by rw [hs5_x10, hres]
        simp only [sBr, execInstrBr, h10, getReg_x0, hs5_pc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      let s6 := ckb_769_769.foldl execInstrBr sBr
      let sJ := execInstrBr s6 (.JAL .x0 0x1fff94#21)
      have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 770) := by
        rw [pc_foldl_linear ckb_769_769 sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 743) := by
        simp only [sJ, execInstrBr, setPC_pc, hs6_pc]
        rw [ck_se21_neg 108 (by decide) (by decide), show (0x1000 + 4 * 770 : Nat) = (0x1000 + 4 * 743) + 108 by decide, ck_add_neg _ 108 (by decide)]
      have hJ_mem : ∀ a, sJ.getMem a = s5.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write s6 _ a rfl).trans
          ((foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_769_769 sBr a (by decide) (by simp)).trans (hBr_mem a))
      have hJ_reg : ∀ r, r ∉ [.x20] → sJ.getReg r = s5.getReg r := fun r hr =>
        (ck_getReg_jal_x0 s6 _ r).trans
          ((foldl_execInstrBr_getReg_preserved ckb_769_769 sBr r
            (reg_not_in_block ckb_769_769 [.x20] (by decide) r hr)).trans (hBr_reg r))
      have hst : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x17, .x20, .x21] → sJ.getReg r = state.getReg r := fun r hr =>
        (hJ_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
          ((hs5_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
            ((hs4_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
              ((hs3_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
                (hs2_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))))
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (ch + 1) := by
        rw [ck_getReg_jal_x0]
        have h20 : sBr.getReg .x20 = BitVec.ofNat 64 ch :=
          (hBr_reg .x20).trans ((hs5_reg .x20 (by decide)).trans ((hs4_reg .x20 (by decide)).trans hs3_x20))
        simp only [s6, ckb_769_769, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
          getReg_setReg_if, reduceCtorEq, ↓reduceIte, h20, show signExtend12 0x1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      have hJ_x21 : sJ.getReg .x21 = BitVec.ofNat 64 (c21Base + 5 * (ch + 1)) := by
        rw [hJ_reg .x21 (by decide), hs5_reg .x21 (by decide), hs4_reg .x21 (by decide), hs3_x21]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hmatch_eq : (match (do let a ← some ds; let rest ← ((List.range (ml0 / 9)).drop (ch + 1)).mapM g; pure (a :: rest) : Option (List (List Nat))) with
            | none => pure false | some dss => f (prevTops ++ dss.flatten)) =
          (match ((List.range (ml0 / 9)).drop (ch + 1)).mapM g with
            | none => pure false | some rest => f ((prevTops ++ ds) ++ rest.flatten)) := by
        cases ((List.range (ml0 / 9)).drop (ch + 1)).mapM g with
        | none => rfl
        | some rest => simp [List.flatten_cons, List.append_assoc]
      rw [hmatch_eq]
      apply checkReach_linear ckb_769_769 ckbm_769_769 (by decide) (by decide) sBr hBr_pc
        (fun i hi => by simp only [ckb_769_769, List.length_cons, List.length_nil] at hi; interval_cases i; rfl)
      apply checkReach_single (.JAL .x0 0x1fff94#21) (by decide) ckd_770 (by simp) s6 hs6_pc rfl
      exact ih (ch + 1) (by omega) (prevTops ++ ds) (by simp [ds, hpt_len]; omega) sJ hJ_pc
        ((hst .x9 (by decide)).trans hx9) ((hst .x16 (by decide)).trans hx16) hJ_x20 hJ_x21
        ((hst .x28 (by decide)).trans hx28)
        (fun j hj => by
          rw [ck_getByte_of_getMem_eq sJ state _ ((hJ_mem _).trans ((hs5_out _ (by omega)
            (Or.inl (by omega))).trans (hs4_mem _)))]
          exact hsrc j hj)
        (fun s hs => by
          rw [read_digest_congr sJ s5 _ (by omega) (fun _ _ => hJ_mem _)]
          by_cases hlt : s < 9 * ch
          · rw [List.getElem_append_left (by omega : s < prevTops.length)]
            exact (read_digest_congr s5 state _ (by omega)
              (fun w hw => (hs5_out _ (by omega) (Or.inl (by omega))).trans (hs4_mem _))).trans
              (hdone s (by omega))
          · have hk : s - 9 * ch < 9 := by omega
            have h1 := hs5_dig (s - 9 * ch) hk
            have heq : 9 * ch + 0 + (s - 9 * ch) = s := by omega
            have h1' : readBuffer s5 (SCRATCH_SIB_LOW + 32 * s) 32 =
                BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) +
                  low3[s]'(by omega) * 2 ^ 224 + (acc / 21 ^ (s - 9 * ch) % 21) * 2 ^ 227) := by
              simpa only [heq] using h1
            rw [List.getElem_append_right (by omega : prevTops.length ≤ s)]
            have hidx : s - prevTops.length = s - 9 * ch := by omega
            simp only [ds, hidx, List.getElem_map, List.getElem_range]
            exact h1')
        (fun s hs hge => (read_digest_congr sJ state _ (by omega)
          (fun w hw => (hJ_mem _).trans ((hs5_out _ (by omega) (Or.inr (by omega))).trans (hs4_mem _)))).trans
          (hrem s hs (by omega)))
        (fun rest hrest hlen_rest s' hpc' hreg' hx20' hx21' hdig' hrem' hout' => by
          have hfull : ((List.range (ml0 / 9)).drop ch).mapM g = some (ds :: rest) := by
            rw [hdrop_cons, List.mapM_cons, hg_eq, decodeBase21_eq_ite]
            simp only [hres, ↓reduceIte]
            change (do let a ← some ds; let b ← ((List.range (ml0 / 9)).drop (ch + 1)).mapM g; pure (a :: b)) = some (ds :: rest)
            rw [hrest]; rfl
          have heq_f : (prevTops ++ ds) ++ rest.flatten = prevTops ++ (ds :: rest).flatten := by simp [List.flatten_cons]
          rw [heq_f] at hlen_rest hdig' ⊢
          exact hcont (ds :: rest) hfull hlen_rest s' hpc'
            (fun r hr => (hreg' r hr).trans (hst r hr))
            hx20' hx21' hdig' hrem'
            (fun a ha hout => (hout' a ha hout).trans ((hJ_mem _).trans ((hs5_out a ha
              (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans (hs4_mem _)))))
    · simp only [hres, ↓reduceIte]
      change CheckReach _ _ (match (none : Option (List (List Nat))) with | none => pure false | some dss => f (prevTops ++ dss.flatten)) c
      dsimp only
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 370) := by
        have hneq : (BitVec.ofNat 64 (acc / 21 ^ 9) != 0#64) = true := by
          simp only [bne_iff_ne]
          exact ck_bv64_ne (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hacc_lt64) (by decide) hres
        simp only [sBr, execInstrBr, hs5_x10, getReg_x0, hs5_pc, hneq, ↓reduceIte, setPC_pc]
        rw [ck_se13_neg 1592 (by decide) (by decide), show (0x1000 + 4 * 768 : Nat) = (0x1000 + 4 * 370) + 1592 by decide, ck_add_neg _ 1592 (by decide)]
      exact checkReach_mono (checkReach_reject sBr hBr_pc) (by omega) (Nat.zero_le _)

theorem ck_stage_top21 {b c : Nat}
    (c21Base : Nat) (c21Bytes t21Bytes low28Bytes : List Byte) (low3 : List Nat)
    (ml0 ml : Nat) (hml0_le : ml0 ≤ ml) (hml_lt : ml < LENGTH)
    (hc21_len : c21Bytes.length = 5 * (ml0 / 9)) (ht21_len : t21Bytes.length = ml0 % 9)
    (hl28_len : low28Bytes.length = 28 * ml) (hl3_len : low3.length = ml) (hl3_lt : ∀ v ∈ low3, v < 8)
    (hsrc_lt : c21Base + 5 * (ml0 / 9) + ml0 % 9 ≤ SCRATCH_SIB_LOW)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 738))
    (hx1 : state.getReg .x1 = BitVec.ofNat 64 SCRATCH_IO)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 c21Base)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW)
    (hio0 : state.getMem (BitVec.ofNat 64 SCRATCH_IO) = BitVec.ofNat 64 ml0)
    (hc21_src : ∀ j (hj : j < c21Bytes.length), state.getByte (BitVec.ofNat 64 (c21Base + j)) = c21Bytes[j])
    (ht21_src : ∀ j (hj : j < t21Bytes.length), state.getByte (BitVec.ofNat 64 (c21Base + 5 * (ml0 / 9) + j)) = t21Bytes[j])
    (hlow_init : ∀ s (hs : s < ml),
      readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low3[s]'(by omega) * 2 ^ 224))
    {f : List Nat → OracleComp World Bool}
    (hcont : ∀ d21 tl21,
      ((List.range (ml0 / 9)).mapM fun ch => decodeBase21 9 (bytesToNatLE ((c21Bytes.drop (5 * ch)).take 5))) = some d21 →
      t21Bytes.mapM (decodeTailDigit 21) = some tl21 →
      (d21.flatten ++ tl21).length = ml0 →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 785) →
      s'.getReg .x8 = BitVec.ofNat 64 ml0 →
      s'.getReg .x21 = BitVec.ofNat 64 (c21Base + 5 * (ml0 / 9) + ml0 % 9) →
      (∀ r, r ∉ [.x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x16, .x17, .x20, .x21] → s'.getReg r = state.getReg r) →
      (∀ s (hs : s < ml0),
        readBuffer s' (SCRATCH_SIB_LOW + 32 * s) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) +
            low3[s]'(by omega) * 2 ^ 224 + (d21.flatten ++ tl21).getD s 0 * 2 ^ 227)) →
      (∀ s (hs : s < ml), ml0 ≤ s →
        readBuffer s' (SCRATCH_SIB_LOW + 32 * s) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low3[s]'(by omega) * 2 ^ 224)) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_LOW ∨ SCRATCH_SIB_LOW + 32 * ml0 ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (f (d21.flatten ++ tl21)) c) :
    CheckReach (144 * (ml0 / 9) + 12 * (ml0 % 9) + 19 + b) state
      (match (List.range (ml0 / 9)).mapM fun ch => decodeBase21 9 (bytesToNatLE ((c21Bytes.drop (5 * ch)).take 5)) with
       | none => pure false
       | some d21 =>
         match t21Bytes.mapM (decodeTailDigit 21) with
         | none => pure false
         | some tl21 => f (d21.flatten ++ tl21)) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hSL : SCRATCH_SIB_LOW = 0x440000000 := rfl
  let s1 := ckb_738_742.foldl execInstrBr state
  have hs1_val : ∀ (k : Nat) (hk : k < ckb_738_742.length),
      memoryArgumentsValid ((ckb_738_742.take k).foldl execInstrBr state) ckb_738_742[k] = true := by
    intro k hk; simp only [ckb_738_742, List.length_cons, List.length_nil] at hk
    interval_cases k
    · simp only [List.take_zero, List.foldl_nil, ckb_738_742, List.getElem_cons_zero, memoryArgumentsValid, memAccess,
        hx1, show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
      exact ck_accessValid_8 _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega)
    all_goals rfl
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 743) := by
    rw [pc_foldl_linear ckb_738_742 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have hs1_mem : ∀ a, s1.getMem a = state.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_738_742 state a (by decide) (by simp)
  have hs1_reg : ∀ r, r ∉ [.x6, .x8, .x9, .x16, .x20] → s1.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_738_742 state r
      (reg_not_in_block ckb_738_742 [.x6, .x8, .x9, .x16, .x20] (by decide) r hr)
  have hs1_x8 : s1.getReg .x8 = BitVec.ofNat 64 ml0 := by
    simp only [s1, ckb_738_742, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hx1, show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero, hio0]
  have hs1_x9 : s1.getReg .x9 = 21#64 := by
    simp only [s1, ckb_738_742, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x15#12 = 21#64 by decide, BitVec.zero_add]
  have hs1_x16 : s1.getReg .x16 = BitVec.ofNat 64 (ml0 / 9) := by
    simp only [s1, ckb_738_742, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hx1, show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero, hio0,
      show signExtend12 0x9#12 = BitVec.ofNat 64 9 by decide, BitVec.zero_add,
      ck_rv64_divu (by omega : ml0 < 2 ^ 64) (by decide : 9 < 2 ^ 64) (by decide)]
  have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 0 := by
    simp only [s1, ckb_738_742, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x0#12 = 0 by decide]; rfl
  rw [show 144 * (ml0 / 9) + 12 * (ml0 % 9) + 19 + b =
      ckb_738_742.length + (144 * (ml0 / 9) + 5 + (ckb_771_772.length + (12 * (ml0 % 9) + 7 + b))) by
      change _ = 5 + (_ + (2 + _)); omega]
  apply checkReach_linear ckb_738_742 ckbm_738_742 (by decide) (by decide) state hpc hs1_val
  let fMid : List Nat → OracleComp World Bool := fun d21f =>
    match t21Bytes.mapM (decodeTailDigit 21) with
    | none => pure false
    | some tl21 => f (d21f ++ tl21)
  have hconv1 : (match (List.range (ml0 / 9)).mapM fun ch => decodeBase21 9 (bytesToNatLE ((c21Bytes.drop (5 * ch)).take 5)) with
      | none => pure false | some d21 => match t21Bytes.mapM (decodeTailDigit 21) with | none => pure false | some tl21 => f (d21.flatten ++ tl21)) =
      (match ((List.range (ml0 / 9)).drop 0).mapM fun ch => decodeBase21 9 (bytesToNatLE ((c21Bytes.drop (5 * ch)).take 5)) with
      | none => pure false | some d21 => fMid ([] ++ d21.flatten)) := by
    simp only [List.drop_zero, List.nil_append, fMid]
  rw [hconv1]
  apply ck_t21_chunk_loop (f := fMid) c21Base c21Bytes low28Bytes low3 ml0 ml hml0_le hml_lt hc21_len hl28_len hl3_len hl3_lt
    (by omega) 0 (ml0 / 9) (Nat.zero_add _) [] rfl s1 hs1_pc hs1_x9 hs1_x16 hs1_x20
    (by rw [hs1_reg .x21 (by decide), hx21, Nat.mul_zero, Nat.add_zero])
    ((hs1_reg .x28 (by decide)).trans hx28)
    (fun j hj => (ck_getByte_of_getMem_eq s1 state _ (hs1_mem _)).trans (hc21_src j hj))
    (fun _ hs => absurd hs (Nat.not_lt_zero _))
    (fun s hs _ => (read_digest_congr s1 state _ (by omega) (fun _ _ => hs1_mem _)).trans (hlow_init s hs))
  intro d21 hd21 hd21_len s2 hs2_pc hs2_reg hs2_x20 hs2_x21 hs2_dig hs2_rem hs2_out
  simp only [List.drop_zero, List.nil_append] at hd21 hd21_len hs2_dig ⊢
  dsimp only [fMid]
  let s3 := ckb_771_772.foldl execInstrBr s2
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 773) := by
    rw [pc_foldl_linear ckb_771_772 s2 (by decide), hs2_pc, ← BitVec.ofNat_add]; rfl
  have hs3_mem : ∀ a, s3.getMem a = s2.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_771_772 s2 a (by decide) (by simp)
  have hs3_reg : ∀ r, r ∉ [.x13, .x14] → s3.getReg r = s2.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_771_772 s2 r
      (reg_not_in_block ckb_771_772 [.x13, .x14] (by decide) r hr)
  have hs3_x14 : s3.getReg .x14 = BitVec.ofNat 64 (9 * (ml0 / 9) + 0) := by
    simp only [s3, ckb_771_772, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hs2_x20, show signExtend12 0x9#12 = BitVec.ofNat 64 9 by decide, BitVec.zero_add, ck_ofNat_mul]
    exact congrArg (BitVec.ofNat 64) (by omega)
  apply checkReach_linear ckb_771_772 ckbm_771_772 (by decide) (by decide) s2 hs2_pc
    (fun i hi => by simp only [ckb_771_772, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  have hconv2 : (match t21Bytes.mapM (decodeTailDigit 21) with | none => pure false | some tl => f (d21.flatten ++ tl)) =
      (match (t21Bytes.drop 0).mapM (decodeTailDigit 21) with | none => pure false | some tl => f (d21.flatten ++ tl)) := by
    simp only [List.drop_zero]
  rw [hconv2]
  apply ck_d1_tail_loop 773 21 785 1624 .x8 0x30#13 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ckd_773 ckbm_774_775 ckd_776 ckbm_777_783 ckd_784
    (c21Base + 5 * (ml0 / 9)) t21Bytes low28Bytes low3 ml hml_lt hl28_len hl3_len hl3_lt
    (9 * (ml0 / 9)) ml0 (by omega) (Nat.mul_div_le _ _) hml0_le (by omega)
    0 (ml0 % 9) (by omega) s3 hs3_pc
    ((hs3_reg .x9 (by decide)).trans ((hs2_reg .x9 (by decide)).trans hs1_x9))
    hs3_x14 (by rw [hs3_reg .x21 (by decide), hs2_x21, Nat.add_zero])
    ((hs3_reg .x28 (by decide)).trans ((hs2_reg .x28 (by decide)).trans ((hs1_reg .x28 (by decide)).trans hx28)))
    ((hs3_reg .x8 (by decide)).trans ((hs2_reg .x8 (by decide)).trans hs1_x8))
    (fun j hj => by
      rw [ck_getByte_of_getMem_eq s3 state _ ((hs3_mem _).trans ((hs2_out _ (by omega) (Or.inl (by omega))).trans (hs1_mem _)))]
      exact ht21_src j hj)
    (fun s hs hge => (read_digest_congr s3 s2 _ (by omega) (fun _ _ => hs3_mem _)).trans (hs2_rem s (by omega) hge))
    (f := fun tl => f (d21.flatten ++ tl))
  intro tl21 htl21 htl21_len s4 hs4_pc hs4_x21 hs4_reg hs4_dig hs4_out
  simp only [List.drop_zero] at htl21
  have hlen_all : (d21.flatten ++ tl21).length = ml0 := by simp [hd21_len, htl21_len]; omega
  exact hcont d21 tl21 hd21 htl21 hlen_all s4 hs4_pc
    ((hs4_reg .x8 (by decide)).trans ((hs3_reg .x8 (by decide)).trans ((hs2_reg .x8 (by decide)).trans hs1_x8)))
    (by rw [hs4_x21, ht21_len])
    (fun r hr => (hs4_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
      ((hs3_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
        ((hs2_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
          (hs1_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))))
    (fun s hs => by
      by_cases hlt : s < 9 * (ml0 / 9)
      · rw [read_digest_congr s4 s2 _ (by omega) (fun w hw => (hs4_out _ (by omega) (Or.inl (by omega))).trans (hs3_mem _))]
        have h1 := hs2_dig s hlt
        have hgd : (d21.flatten ++ tl21).getD s 0 = d21.flatten.getD s 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : s < d21.flatten.length)]
        rw [hgd]; exact h1
      · have hk : s - 9 * (ml0 / 9) < ml0 % 9 := by omega
        have h1 := hs4_dig (s - 9 * (ml0 / 9)) hk
        have heq : 9 * (ml0 / 9) + 0 + (s - 9 * (ml0 / 9)) = s := by omega
        have hgd : (d21.flatten ++ tl21).getD s 0 = tl21.getD (s - 9 * (ml0 / 9)) 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : d21.flatten.length ≤ s), hd21_len]
        rw [hgd]; simpa only [heq] using h1)
    (fun s hs hge => by
      rw [read_digest_congr s4 s2 _ (by omega) (fun w hw => (hs4_out _ (by omega) (Or.inr (by omega))).trans (hs3_mem _))]
      exact hs2_rem s hs (by omega))
    (fun a ha hout =>
      (hs4_out a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
        ((hs3_mem _).trans ((hs2_out a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
          (hs1_mem _))))

/-! ### Stage 2: Base-67 (`67^15 → 11B + 3b`, words `785..878` → `879`) -/

private theorem ck_t67_chunk_body {b c : Nat}
    (c67Base : Nat) (c67Bytes low28Bytes : List Byte) (low3 top3 : List Nat)
    (ml0 ml5 ml base3 : Nat) (hsplit : ml0 + ml5 ≤ ml) (hml_lt : ml < LENGTH)
    (hbase3_lo : SCRATCH_5BIT ≤ base3) (hbase3_hi : base3 + ml + ml5 / 15 ≤ SCRATCH_5BIT + 3 * LENGTH)
    (hcb_len : c67Bytes.length = 11 * (ml5 / 15))
    (hl28_len : low28Bytes.length = 28 * ml) (hl3_len : low3.length = ml) (hl3_lt : ∀ v ∈ low3, v < 8)
    (ht3_len : top3.length = ml5 / 15) (ht3_lt : ∀ v ∈ top3, v < 8)
    (hsrc_lt : c67Base + c67Bytes.length ≤ SCRATCH_SIB_LOW)
    (ch : Nat) (hch : ch < ml5 / 15)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 793))
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 ml0)
    (hx9 : state.getReg .x9 = 67#64)
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 1350125107)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 ch)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (c67Base + 11 * ch))
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 base3)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 ml)
    (hsrc : ∀ j (hj : j < c67Bytes.length), state.getByte (BitVec.ofNat 64 (c67Base + j)) = c67Bytes[j])
    (h3top : ∀ c' (hc' : c' < ml5 / 15),
      state.getByte (BitVec.ofNat 64 (base3 + ml + c')) = BitVec.ofNat 8 (top3[c']'(ht3_len.symm ▸ hc')))
    (hrem : ∀ s (hs : s < ml), ml0 + 15 * ch ≤ s →
      readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low3[s]'(by omega) * 2 ^ 224))
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 860) →
      s'.getReg .x10 = BitVec.ofNat 64
        ((bytesToNatLE ((c67Bytes.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88) / 67 ^ 15) →
      s'.getReg .x21 = BitVec.ofNat 64 (c67Base + 11 * (ch + 1)) →
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x17, .x21] → s'.getReg r = state.getReg r) →
      (∀ k (hk : k < 15),
        readBuffer s' (SCRATCH_SIB_LOW + 32 * (ml0 + 15 * ch + k)) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * (ml0 + 15 * ch + k))).take 28) +
            low3[ml0 + 15 * ch + k]'(by omega) * 2 ^ 224 +
            (((bytesToNatLE ((c67Bytes.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88) / 67 ^ k) % 67) * 2 ^ 227)) →
      (∀ a, a < 2 ^ 64 →
        (a < SCRATCH_SIB_LOW + 32 * (ml0 + 15 * ch) ∨ SCRATCH_SIB_LOW + 32 * (ml0 + 15 * ch + 15) ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' comp c) :
    CheckReach (273 + b) state comp c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hSL : SCRATCH_SIB_LOW = 0x440000000 := rfl
  have hS5 : SCRATCH_5BIT = 0x460000000 := rfl
  let cb := (c67Bytes.drop (11 * ch)).take 11
  let bytes8 := cb.take 8
  let bytes3 := cb.drop 8
  have hcbl : cb.length = 11 := by simp only [cb, List.length_take, List.length_drop, hcb_len]; omega
  have hb8_len : bytes8.length = 8 := by simp only [bytes8, List.length_take, hcbl]; omega
  have hb3_len : bytes3.length = 3 := by simp only [bytes3, List.length_drop, hcbl]
  let t3 := top3[ch]'(by omega)
  have ht3 : t3 < 8 := ht3_lt _ (List.getElem_mem _)
  have hgetD : top3.getD ch 0 = t3 := by
    simp only [t3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show ch < top3.length by omega), Option.getD_some]
  let lo := bytesToNatLE bytes8
  let b3 := bytesToNatLE bytes3
  have hlo_lt : lo < 2 ^ 64 := by
    have h1 := ck_bytesToNatLE_lt bytes8; rw [hb8_len] at h1; exact h1
  have hb3_lt : b3 < 2 ^ 24 := by
    have h1 := ck_bytesToNatLE_lt bytes3; rw [hb3_len] at h1; exact h1
  let H := lo / 2 ^ 32 + (b3 + t3 * 2 ^ 24) * 2 ^ 32
  let Lw := lo % 2 ^ 32 + H % 1350125107 * 2 ^ 32
  have hH_lt : H < 2 ^ 64 := by simp only [H]; omega
  have hLw_lt : Lw < 2 ^ 64 := by simp only [Lw]; omega
  have hXeq : bytesToNatLE cb + top3.getD ch 0 * 2 ^ 88 = (b3 + t3 * 2 ^ 24) * 2 ^ 64 + lo := by
    rw [hgetD, ck_bytesToNatLE_split cb 8 (by omega)]; simp only [lo, b3, bytes8, bytes3]; ring
  have hsb := ck_d1_schoolbook (b3 + t3 * 2 ^ 24) lo H Lw rfl rfl
  rw [← hXeq] at hsb
  have hX_lt : bytesToNatLE cb + top3.getD ch 0 * 2 ^ 88 < 2 ^ 91 := by rw [hXeq]; omega
  -- 793..795
  let sI := ckb_793_795.foldl execInstrBr state
  have hI_pc : sI.pc = BitVec.ofNat 64 (0x1000 + 4 * 796) := by
    rw [pc_foldl_linear ckb_793_795 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have hI_mem : ∀ a, sI.getMem a = state.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_793_795 state a (by decide) (by simp)
  have hI_reg : ∀ r, r ∉ [.x10, .x12, .x13] → sI.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_793_795 state r
      (reg_not_in_block ckb_793_795 [.x10, .x12, .x13] (by decide) r hr)
  have hI_x10 : sI.getReg .x10 = BitVec.ofNat 64 (bytesToNatLE (bytes8.take 0)) := by
    simp only [sI, ckb_793_795, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x0#12 = 0 by decide]; rfl
  have hI_x12 : sI.getReg .x12 = BitVec.ofNat 64 0 := by
    simp only [sI, ckb_793_795, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x0#12 = 0 by decide]; rfl
  have hI_x13 : sI.getReg .x13 = BitVec.ofNat 64 8 := by
    simp only [sI, ckb_793_795, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x8#12 = BitVec.ofNat 64 8 by decide, BitVec.zero_add]
  rw [show 273 + b = ckb_793_795.length + (7 * 8 + (ckb_803_805.length + (7 * 3 + (ckb_813_824.length +
      (ckb_825_835.length + (11 * 5 + (ckb_847_848.length + (11 * 10 + b)))))))) by
    change 273 + b = 3 + (56 + (3 + (21 + (12 + (11 + (55 + (2 + (110 + b)))))))); omega]
  apply checkReach_linear ckb_793_795 ckbm_793_795 (by decide) (by decide) state hpc
    (fun i hi => by simp only [ckb_793_795, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply ck_d1_read_loop10 796 (by decide) ckbm_796_801 ckd_802
    (c67Base + 11 * ch) bytes8 8 (by decide) hb8_len (by omega) 0 8 (by decide) rfl
    sI hI_pc hI_x10 hI_x12 hI_x13 (by rw [hI_reg .x21 (by decide), hx21, Nat.add_zero])
    (fun j hj => by
      have h := hsrc (11 * ch + j) (by omega)
      rw [ck_getByte_of_getMem_eq sI state _ (hI_mem _)]
      simp only [bytes8, cb, List.getElem_take, List.getElem_drop, Nat.add_assoc]; exact h)
  intro s1 hpc1 hacc1 hx21_1 hreg1 hmem1
  -- 803..805
  let s2 := ckb_803_805.foldl execInstrBr s1
  have h2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 806) := by
    rw [pc_foldl_linear ckb_803_805 s1 (by decide), hpc1, ← BitVec.ofNat_add]; rfl
  have h2_mem : ∀ a, s2.getMem a = state.getMem a := fun a =>
    (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_803_805 s1 a (by decide) (by simp)).trans ((hmem1 a).trans (hI_mem a))
  have h2_reg : ∀ r, r ∉ [.x11, .x12, .x13] → s2.getReg r = s1.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_803_805 s1 r
      (reg_not_in_block ckb_803_805 [.x11, .x12, .x13] (by decide) r hr)
  have h2_x11 : s2.getReg .x11 = BitVec.ofNat 64 (bytesToNatLE (bytes3.take 0)) := by
    simp only [s2, ckb_803_805, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x0#12 = 0 by decide]; rfl
  have h2_x12 : s2.getReg .x12 = BitVec.ofNat 64 0 := by
    simp only [s2, ckb_803_805, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x0#12 = 0 by decide]; rfl
  have h2_x13 : s2.getReg .x13 = BitVec.ofNat 64 3 := by
    simp only [s2, ckb_803_805, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x3#12 = BitVec.ofNat 64 3 by decide, BitVec.zero_add]
  apply checkReach_linear ckb_803_805 ckbm_803_805 (by decide) (by decide) s1 hpc1
    (fun i hi => by simp only [ckb_803_805, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply ck_d1_read_loop11_806 (c67Base + 11 * ch + 8) bytes3 3 (by decide) hb3_len (by omega) 0 3 (by decide) rfl
    s2 h2_pc h2_x11 h2_x12 h2_x13 (by rw [h2_reg .x21 (by decide), hx21_1, Nat.add_zero])
    (fun j hj => by
      have h := hsrc (11 * ch + (8 + j)) (by omega)
      rw [ck_getByte_of_getMem_eq s2 state _ (h2_mem _)]
      simp only [bytes3, cb, List.getElem_take, List.getElem_drop, Nat.add_assoc]; exact h)
  intro s3 hpc3 hacc3 hx21_3 hreg3 hmem3
  have h3_mem : ∀ a, s3.getMem a = state.getMem a := fun a => (hmem3 a).trans (h2_mem a)
  have h3_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x21] → s3.getReg r = state.getReg r := fun r hr =>
    (hreg3 r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
      ((h2_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
        ((hreg1 r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
          (hI_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm)))))
  have h3_x10 : s3.getReg .x10 = BitVec.ofNat 64 lo :=
    (hreg3 .x10 (by decide)).trans ((h2_reg .x10 (by decide)).trans hacc1)
  have h3_x11 : s3.getReg .x11 = BitVec.ofNat 64 b3 := hacc3
  have h3_x8 := (h3_reg .x8 (by decide)).trans hx8
  have h3_x9 := (h3_reg .x9 (by decide)).trans hx9
  have h3_x16 := (h3_reg .x16 (by decide)).trans hx16
  have h3_x20 := (h3_reg .x20 (by decide)).trans hx20
  have h3_x23 := (h3_reg .x23 (by decide)).trans hx23
  have h3_x28 := (h3_reg .x28 (by decide)).trans hx28
  have h3_x29 := (h3_reg .x29 (by decide)).trans hx29
  -- 813..824 then 825..835
  let s4a := ckb_813_824.foldl execInstrBr s3
  let s4 := ckb_825_835.foldl execInstrBr s4a
  have hgb : s3.getByte (BitVec.ofNat 64 (base3 + (ml + ch) + 0)) = BitVec.ofNat 8 t3 := by
    rw [ck_getByte_of_getMem_eq s3 state _ (h3_mem _)]
    have h := h3top ch hch
    simpa only [Nat.add_zero, Nat.add_assoc] using h
  have hz : (BitVec.ofNat 8 t3).zeroExtend 64 = BitVec.ofNat 64 t3 := by
    rw [ck_zeroExtend64_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hor0 : BitVec.ofNat 64 b3 ||| BitVec.ofNat 64 (t3 * 2 ^ 24) = BitVec.ofNat 64 (b3 + t3 * 2 ^ 24) :=
    ck_bv_or_shift_add hb3_lt (by omega)
  have hor1 : BitVec.ofNat 64 ((b3 + t3 * 2 ^ 24) * 2 ^ 32) ||| BitVec.ofNat 64 (lo / 2 ^ 32) = BitVec.ofNat 64 H := by
    rw [BitVec.or_comm]; exact ck_bv_or_shift_add (by omega) (by omega)
  have hor2 : BitVec.ofNat 64 (H % 1350125107 * 2 ^ 32) ||| BitVec.ofNat 64 (lo % 2 ^ 32) = BitVec.ofNat 64 Lw := by
    rw [BitVec.or_comm]; exact ck_bv_or_shift_add (by omega) (by omega)
  have hD_lt : 1350125107 < 2 ^ 64 := by decide
  have hD_ne : 1350125107 ≠ 0 := by decide
  have h4a_val : ∀ (k : Nat) (hk : k < ckb_813_824.length),
      memoryArgumentsValid ((ckb_813_824.take k).foldl execInstrBr s3) ckb_813_824[k] = true := by
    intro k hk; simp only [ckb_813_824, List.length_cons, List.length_nil] at hk
    interval_cases k
    · rfl
    · rfl
    · simp only [ckb_813_824, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
        List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h3_x20, h3_x23, h3_x29,
        ck_ofNat_add, show signExtend12 0x0#12 = BitVec.ofNat 64 0 by decide]
      exact ck_accessValid_1 _ (by omega)
    all_goals rfl
  have h4a_pc : s4a.pc = BitVec.ofNat 64 (0x1000 + 4 * 825) := by
    rw [pc_foldl_linear ckb_813_824 s3 (by decide), hpc3, ← BitVec.ofNat_add]; rfl
  have h4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 836) := by
    rw [pc_foldl_linear ckb_825_835 s4a (by decide), h4a_pc, ← BitVec.ofNat_add]; rfl
  have h4a_mem : ∀ a, s4a.getMem a = state.getMem a := fun a =>
    (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_813_824 s3 a (by decide) (by simp)).trans (h3_mem a)
  have h4_mem : ∀ a, s4.getMem a = state.getMem a := fun a =>
    (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_825_835 s4a a (by decide) (by simp)).trans (h4a_mem a)
  have h4a_reg : ∀ r, r ∉ [.x6, .x7, .x11, .x14] → s4a.getReg r = s3.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_813_824 s3 r
      (reg_not_in_block ckb_813_824 [.x6, .x7, .x11, .x14] (by decide) r hr)
  have h4_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] → s4.getReg r = s3.getReg r := fun r hr =>
    (foldl_execInstrBr_getReg_preserved ckb_825_835 s4a r
      (reg_not_in_block ckb_825_835 [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] (by decide) r hr)).trans
      (h4a_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm)))
  have h4a_x6 : s4a.getReg .x6 = BitVec.ofNat 64 (H % 1350125107 * 2 ^ 32) := by
    simp only [s4a, ckb_813_824, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      h3_x10, h3_x11, h3_x16, h3_x20, h3_x23, h3_x29, ck_ofNat_add,
      show signExtend12 0x0#12 = BitVec.ofNat 64 0 by decide, ck_setPC_getByte, ck_setReg_getByte, hgb, hz,
      show (0x18#6).toNat = 24 from rfl, show (0x20#6).toNat = 32 from rfl, ck_ofNat_shl,
      hor0, ck_ofNat_shr lo 32 hlo_lt, hor1, ck_rv64_remu hH_lt hD_lt hD_ne]
  have h4a_x7 : s4a.getReg .x7 = BitVec.ofNat 64 (lo * 2 ^ 32) := by
    simp only [s4a, ckb_813_824, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      h3_x10, show (0x20#6).toNat = 32 from rfl, ck_ofNat_shl]
  have h4a_x14 : s4a.getReg .x14 = BitVec.ofNat 64 (H / 1350125107) := by
    simp only [s4a, ckb_813_824, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      h3_x10, h3_x11, h3_x16, h3_x20, h3_x23, h3_x29, ck_ofNat_add,
      show signExtend12 0x0#12 = BitVec.ofNat 64 0 by decide, ck_setPC_getByte, ck_setReg_getByte, hgb, hz,
      show (0x18#6).toNat = 24 from rfl, show (0x20#6).toNat = 32 from rfl, ck_ofNat_shl,
      hor0, ck_ofNat_shr lo 32 hlo_lt, hor1, ck_rv64_divu hH_lt hD_lt hD_ne]
  have h4a_x8 := (h4a_reg .x8 (by decide)).trans h3_x8
  have h4a_x16 := (h4a_reg .x16 (by decide)).trans h3_x16
  have h4a_x20 := (h4a_reg .x20 (by decide)).trans h3_x20
  have h4_x10 : s4.getReg .x10 = BitVec.ofNat 64 ((bytesToNatLE cb + top3.getD ch 0 * 2 ^ 88) % 1350125107) := by
    simp only [s4, ckb_825_835, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      h4a_x6, h4a_x7, h4a_x16, show (0x20#6).toNat = 32 from rfl,
      ck_shl_shr_32, hor2, ck_rv64_remu hLw_lt hD_lt hD_ne]
    exact congrArg (BitVec.ofNat 64) hsb.2.symm
  have h4_x15 : s4.getReg .x15 = BitVec.ofNat 64 ((bytesToNatLE cb + top3.getD ch 0 * 2 ^ 88) / 1350125107) := by
    simp only [s4, ckb_825_835, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      h4a_x6, h4a_x7, h4a_x14, h4a_x16, show (0x20#6).toNat = 32 from rfl, ck_ofNat_shl,
      ck_shl_shr_32, hor2, ck_rv64_divu hLw_lt hD_lt hD_ne, ck_ofNat_add]
    exact congrArg (BitVec.ofNat 64) hsb.1.symm
  have h4_x11 : s4.getReg .x11 = BitVec.ofNat 64 (ml0 + 15 * ch) := by
    simp only [s4, ckb_825_835, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      h4a_x8, h4a_x20, show signExtend12 0xf#12 = BitVec.ofNat 64 15 by decide, BitVec.zero_add,
      ck_ofNat_mul, ck_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have h4_x12 : s4.getReg .x12 = BitVec.ofNat 64 0 := by
    simp only [s4, ckb_825_835, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x0#12 = 0 by decide]; rfl
  have h4_x13 : s4.getReg .x13 = BitVec.ofNat 64 5 := by
    simp only [s4, ckb_825_835, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x5#12 = BitVec.ofNat 64 5 by decide, BitVec.zero_add]
  apply checkReach_linear ckb_813_824 ckbm_813_824 (by decide) (by decide) s3 hpc3 h4a_val
  apply checkReach_linear ckb_825_835 ckbm_825_835 (by decide) (by decide) s4a h4a_pc
    (fun i hi => by simp only [ckb_825_835, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply ck_d1_digit_loop 836 67 (by decide) (by decide) (by decide) ckbm_836_845 ckd_846
    low28Bytes low3 ml hml_lt hl28_len hl3_len hl3_lt (ml0 + 15 * ch) 5 0 5 (by decide) rfl (by omega)
    ((bytesToNatLE cb + top3.getD ch 0 * 2 ^ 88) % 1350125107) (by omega)
    s4 h4_pc ((h4_reg .x9 (by decide)).trans h3_x9) h4_x10 h4_x11 h4_x12 h4_x13 ((h4_reg .x28 (by decide)).trans h3_x28)
    (fun s hs hge => (read_digest_congr s4 state _ (by omega) (fun _ _ => h4_mem _)).trans (hrem s hs (by omega)))
  intro s5 hpc5 _hx10_5 hx12_5 hreg5 hdig5 hout5
  -- 847..848
  let s6 := ckb_847_848.foldl execInstrBr s5
  have h6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 849) := by
    rw [pc_foldl_linear ckb_847_848 s5 (by decide), hpc5, ← BitVec.ofNat_add]; rfl
  have h6_mem : ∀ a, s6.getMem a = s5.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_847_848 s5 a (by decide) (by simp)
  have h6_reg : ∀ r, r ∉ [.x10, .x13] → s6.getReg r = s5.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_847_848 s5 r
      (reg_not_in_block ckb_847_848 [.x10, .x13] (by decide) r hr)
  have h5_x15 : s5.getReg .x15 = BitVec.ofNat 64 ((bytesToNatLE cb + top3.getD ch 0 * 2 ^ 88) / 1350125107) :=
    (hreg5 .x15 (by decide)).trans h4_x15
  have h6_x10 : s6.getReg .x10 = BitVec.ofNat 64 ((bytesToNatLE cb + top3.getD ch 0 * 2 ^ 88) / 1350125107) := by
    simp only [s6, ckb_847_848, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      h5_x15, show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
  have h6_x13 : s6.getReg .x13 = BitVec.ofNat 64 15 := by
    simp only [s6, ckb_847_848, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0xf#12 = BitVec.ofNat 64 15 by decide, BitVec.zero_add]
  have h5_st : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x17, .x21] → s5.getReg r = state.getReg r := fun r hr =>
    (hreg5 r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
      ((h4_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
        (h3_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))
  apply checkReach_linear ckb_847_848 ckbm_847_848 (by decide) (by decide) s5 hpc5
    (fun i hi => by simp only [ckb_847_848, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply ck_d1_digit_loop 849 67 (by decide) (by decide) (by decide) ckbm_849_858 ckd_859
    low28Bytes low3 ml hml_lt hl28_len hl3_len hl3_lt (ml0 + 15 * ch) 15 5 10 (by decide) rfl (by omega)
    ((bytesToNatLE cb + top3.getD ch 0 * 2 ^ 88) / 1350125107) (by omega)
    s6 h6_pc ((h6_reg .x9 (by decide)).trans ((h5_st .x9 (by decide)).trans hx9)) h6_x10
    ((h6_reg .x11 (by decide)).trans ((hreg5 .x11 (by decide)).trans h4_x11))
    ((h6_reg .x12 (by decide)).trans hx12_5) h6_x13
    ((h6_reg .x28 (by decide)).trans ((h5_st .x28 (by decide)).trans hx28))
    (fun s hs hge => (read_digest_congr s6 state _ (by omega)
      (fun w hw => (h6_mem _).trans ((hout5 _ (by omega) (Or.inr (by omega))).trans (h4_mem _)))).trans (hrem s hs (by omega)))
  intro s7 hpc7 hx10_7 _hx12_7 hreg7 hdig7 hout7
  exact hcont s7 hpc7
    (by rw [hx10_7, show (1350125107 : Nat) = 67 ^ 5 by norm_num, Nat.div_div_eq_div_mul, ← Nat.pow_add])
    (by
      rw [hreg7 .x21 (by decide), h6_reg .x21 (by decide), hreg5 .x21 (by decide), h4_reg .x21 (by decide), hx21_3]
      exact congrArg (BitVec.ofNat 64) (by omega))
    (fun r hr => (hreg7 r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
      ((h6_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans (h5_st r hr)))
    (fun k hk => by
      by_cases hk5 : k < 5
      · have h := hdig5 k hk5
        rw [ck_d1_digit_low _ k hk5] at h
        have heq : ml0 + 15 * ch + 0 + k = ml0 + 15 * ch + k := by omega
        have h' : readBuffer s5 (SCRATCH_SIB_LOW + 32 * (ml0 + 15 * ch + k)) 32 =
            BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * (ml0 + 15 * ch + k))).take 28) +
              low3[ml0 + 15 * ch + k]'(by omega) * 2 ^ 224 +
              ((bytesToNatLE cb + top3.getD ch 0 * 2 ^ 88) / 67 ^ k % 67) * 2 ^ 227) := by
          simpa only [heq] using h
        exact (read_digest_congr s7 s5 _ (by omega)
          (fun w hw => (hout7 _ (by omega) (Or.inl (by omega))).trans (h6_mem _))).trans h'
      · have h := hdig7 (k - 5) (by omega)
        have hidx : ml0 + 15 * ch + 5 + (k - 5) = ml0 + 15 * ch + k := by omega
        have hpw : ∀ X : Nat, X / 1350125107 / 67 ^ (k - 5) = X / 67 ^ k := fun X => by
          rw [show (1350125107 : Nat) = 67 ^ 5 by norm_num, Nat.div_div_eq_div_mul, ← Nat.pow_add,
            show 5 + (k - 5) = k by omega]
        simpa only [hidx, hpw] using h)
    (fun a ha hout => (hout7 a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
      ((h6_mem _).trans ((hout5 a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
        (h4_mem _))))

private theorem ck_t67_chunk_loop {b c : Nat}
    (c67Base : Nat) (c67Bytes low28Bytes : List Byte) (low3 top3 : List Nat)
    (ml0 ml5 ml base3 : Nat) (hsplit : ml0 + ml5 ≤ ml) (hml_lt : ml < LENGTH)
    (hbase3_lo : SCRATCH_5BIT ≤ base3) (hbase3_hi : base3 + ml + ml5 / 15 ≤ SCRATCH_5BIT + 3 * LENGTH)
    (hcb_len : c67Bytes.length = 11 * (ml5 / 15))
    (hl28_len : low28Bytes.length = 28 * ml) (hl3_len : low3.length = ml) (hl3_lt : ∀ v ∈ low3, v < 8)
    (ht3_len : top3.length = ml5 / 15) (ht3_lt : ∀ v ∈ top3, v < 8)
    (hsrc_lt : c67Base + c67Bytes.length ≤ SCRATCH_SIB_LOW)
    (ch remCh : Nat) (hsum : ch + remCh = ml5 / 15)
    (prevTops : List Nat) (hpt_len : prevTops.length = 15 * ch)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 792))
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 ml0)
    (hx9 : state.getReg .x9 = 67#64)
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 1350125107)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 ch)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (c67Base + 11 * ch))
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 base3)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 ml)
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 (ml5 / 15))
    (hsrc : ∀ j (hj : j < c67Bytes.length), state.getByte (BitVec.ofNat 64 (c67Base + j)) = c67Bytes[j])
    (h3top : ∀ c' (hc' : c' < ml5 / 15),
      state.getByte (BitVec.ofNat 64 (base3 + ml + c')) = BitVec.ofNat 8 (top3[c']'(ht3_len.symm ▸ hc')))
    (hdone : ∀ s (hs : s < 15 * ch),
      readBuffer state (SCRATCH_SIB_LOW + 32 * (ml0 + s)) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * (ml0 + s))).take 28) +
          low3[ml0 + s]'(by omega) * 2 ^ 224 + prevTops[s]'(by omega) * 2 ^ 227))
    (hrem : ∀ s (hs : s < ml), ml0 + 15 * ch ≤ s →
      readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low3[s]'(by omega) * 2 ^ 224))
    {f : List Nat → OracleComp World Bool}
    (hcont : ∀ dss,
      (((List.range (ml5 / 15)).drop ch).mapM fun ch' =>
        decodeBase67 15 (bytesToNatLE ((c67Bytes.drop (11 * ch')).take 11) + top3.getD ch' 0 * 2 ^ 88)) = some dss →
      (prevTops ++ dss.flatten).length = 15 * (ml5 / 15) →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 863) →
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x17, .x20, .x21] → s'.getReg r = state.getReg r) →
      s'.getReg .x20 = BitVec.ofNat 64 (ml5 / 15) →
      s'.getReg .x21 = BitVec.ofNat 64 (c67Base + 11 * (ml5 / 15)) →
      (∀ s (hs : s < 15 * (ml5 / 15)),
        readBuffer s' (SCRATCH_SIB_LOW + 32 * (ml0 + s)) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * (ml0 + s))).take 28) +
            low3[ml0 + s]'(by omega) * 2 ^ 224 + (prevTops ++ dss.flatten).getD s 0 * 2 ^ 227)) →
      (∀ s (hs : s < ml), ml0 + 15 * (ml5 / 15) ≤ s →
        readBuffer s' (SCRATCH_SIB_LOW + 32 * s) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low3[s]'(by omega) * 2 ^ 224)) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_LOW + 32 * ml0 ∨ SCRATCH_SIB_LOW + 32 * (ml0 + 15 * (ml5 / 15)) ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (f (prevTops ++ dss.flatten)) c) :
    CheckReach (277 * remCh + 5 + b) state
      (match ((List.range (ml5 / 15)).drop ch).mapM fun ch' =>
          decodeBase67 15 (bytesToNatLE ((c67Bytes.drop (11 * ch')).take 11) + top3.getD ch' 0 * 2 ^ 88) with
       | none => pure false
       | some dss => f (prevTops ++ dss.flatten)) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hSL : SCRATCH_SIB_LOW = 0x440000000 := rfl
  have hS5 : SCRATCH_5BIT = 0x460000000 := rfl
  let g : Nat → Option (List Nat) := fun ch' =>
    decodeBase67 15 (bytesToNatLE ((c67Bytes.drop (11 * ch')).take 11) + top3.getD ch' 0 * 2 ^ 88)
  change CheckReach (277 * remCh + 5 + b) state
    (match ((List.range (ml5 / 15)).drop ch).mapM g with | none => pure false | some dss => f (prevTops ++ dss.flatten)) c
  induction remCh generalizing ch prevTops state with
  | zero =>
    have hch_eq : ch = ml5 / 15 := by omega
    have hdrop_nil : (List.range (ml5 / 15)).drop ch = [] := List.drop_eq_nil_of_le (by simp; omega)
    let sBr := execInstrBr state (.BGEU .x20 .x30 0x11c#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 863) := by
      have hult : BitVec.ult (BitVec.ofNat 64 ch) (BitVec.ofNat 64 (ml5 / 15)) = false :=
        ck_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx30, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x11c#13 = BitVec.ofNat 64 284 by decide, ck_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    simp only [Nat.mul_zero, Nat.zero_add, hdrop_nil, List.mapM_nil, pure]
    refine checkReach_mono (b1 := 1 + b) ?_ (by omega) le_rfl
    apply checkReach_single (.BGEU .x20 .x30 0x11c#13) (by decide) ckd_792 (by simp) state hpc rfl
    exact hcont [] (by simp [hdrop_nil]) (by simp [hpt_len, hch_eq]) sBr hBr_pc
      (fun r _ => hBr_reg r) (by rw [hBr_reg, hx20, hch_eq]) (by rw [hBr_reg, hx21, hch_eq])
      (fun s hs => by
        rw [read_digest_congr sBr state _ (by omega) (fun _ _ => hBr_mem _)]
        simp only [List.flatten_nil, List.append_nil, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : s < prevTops.length), Option.getD_some]
        exact hdone s (by omega))
      (fun s hs hge => (read_digest_congr sBr state _ (by omega) (fun _ _ => hBr_mem _)).trans (hrem s hs (by omega)))
      (fun a _ _ => hBr_mem _)
  | succ remCh' ih =>
    have hch_lt : ch < ml5 / 15 := by omega
    have hdrop_cons : (List.range (ml5 / 15)).drop ch = ch :: (List.range (ml5 / 15)).drop (ch + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    let acc := bytesToNatLE ((c67Bytes.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88
    have hacc_lt : acc < 2 ^ 91 := by
      have h1 := ck_bytesToNatLE_lt ((c67Bytes.drop (11 * ch)).take 11)
      have h2 : ((c67Bytes.drop (11 * ch)).take 11).length = 11 := by
        simp only [List.length_take, List.length_drop, hcb_len]; omega
      rw [h2] at h1
      have h3 : top3.getD ch 0 < 8 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show ch < top3.length by omega), Option.getD_some]
        exact ht3_lt _ (List.getElem_mem _)
      simp only [acc]; omega
    have hg_eq : g ch = decodeBase67 15 acc := rfl
    let s1 := execInstrBr state (.BGEU .x20 .x30 0x11c#13)
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 793) := by
      have hult : BitVec.ult (BitVec.ofNat 64 ch) (BitVec.ofNat 64 (ml5 / 15)) = true :=
        ck_ult_of_lt (by omega) (by omega) hch_lt
      simp only [s1, execInstrBr, hx20, hx30, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hs1_reg : ∀ r, s1.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hs1_mem : ∀ a, s1.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    rw [hdrop_cons, List.mapM_cons, hg_eq, decodeBase67_eq_ite,
      show 277 * (remCh' + 1) + 5 + b = 1 + (273 + (1 + (ckb_861_861.length + (1 + (277 * remCh' + 5 + b))))) by
        change _ = 1 + (273 + (1 + (1 + (1 + _)))); omega]
    apply checkReach_single (.BGEU .x20 .x30 0x11c#13) (by decide) ckd_792 (by simp) state hpc rfl
    apply ck_t67_chunk_body c67Base c67Bytes low28Bytes low3 top3 ml0 ml5 ml base3 hsplit hml_lt hbase3_lo hbase3_hi hcb_len
      hl28_len hl3_len hl3_lt ht3_len ht3_lt hsrc_lt ch hch_lt s1 hs1_pc
      ((hs1_reg _).trans hx8) ((hs1_reg _).trans hx9) ((hs1_reg _).trans hx16) ((hs1_reg _).trans hx20)
      ((hs1_reg _).trans hx21) ((hs1_reg _).trans hx23) ((hs1_reg _).trans hx28) ((hs1_reg _).trans hx29)
      (fun j hj => (ck_getByte_of_getMem_eq s1 state _ (hs1_mem _)).trans (hsrc j hj))
      (fun c' hc' => (ck_getByte_of_getMem_eq s1 state _ (hs1_mem _)).trans (h3top c' hc'))
      (fun s hs hge => (read_digest_congr s1 state _ (by omega) (fun _ _ => hs1_mem _)).trans (hrem s hs hge))
    intro s860 h860_pc h860_x10 h860_x21 h860_reg h860_dig h860_out
    let sBr := execInstrBr s860 (.BNE .x10 .x0 0x1858#13)
    have hBr_reg : ∀ r, sBr.getReg r = s860.getReg r := fun r => getReg_execInstrBr_of_ne s860 _ r (by simp [instrDestReg])
    have hBr_mem : ∀ a, sBr.getMem a = s860.getMem a := fun a => getMem_execInstrBr_of_no_write s860 _ a rfl
    apply checkReach_single (.BNE .x10 .x0 0x1858#13) (by decide) ckd_860 (by simp) s860 h860_pc rfl
    by_cases hres : acc / 67 ^ 15 = 0
    · simp only [hres, ↓reduceIte]
      let ds := (List.range 15).map fun k => (acc / 67 ^ k) % 67
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 861) := by
        have h10 : s860.getReg .x10 = 0#64 := by rw [h860_x10, hres]
        simp only [sBr, execInstrBr, h10, getReg_x0, h860_pc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      let s862 := ckb_861_861.foldl execInstrBr sBr
      let sJ := execInstrBr s862 (.JAL .x0 0x1ffee8#21)
      have h862_pc : s862.pc = BitVec.ofNat 64 (0x1000 + 4 * 862) := by
        rw [pc_foldl_linear ckb_861_861 sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 792) := by
        simp only [sJ, execInstrBr, setPC_pc, h862_pc]
        rw [ck_se21_neg 280 (by decide) (by decide), show (0x1000 + 4 * 862 : Nat) = (0x1000 + 4 * 792) + 280 by decide, ck_add_neg _ 280 (by decide)]
      have hJ_mem : ∀ a, sJ.getMem a = s860.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write s862 _ a rfl).trans
          ((foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_861_861 sBr a (by decide) (by simp)).trans (hBr_mem a))
      have hJ_reg : ∀ r, r ∉ [.x20] → sJ.getReg r = s860.getReg r := fun r hr =>
        (ck_getReg_jal_x0 s862 _ r).trans
          ((foldl_execInstrBr_getReg_preserved ckb_861_861 sBr r
            (reg_not_in_block ckb_861_861 [.x20] (by decide) r hr)).trans (hBr_reg r))
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (ch + 1) := by
        rw [ck_getReg_jal_x0]
        have h20 : sBr.getReg .x20 = BitVec.ofNat 64 ch :=
          (hBr_reg .x20).trans ((h860_reg .x20 (by decide)).trans ((hs1_reg .x20).trans hx20))
        simp only [s862, ckb_861_861, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
          getReg_setReg_if, reduceCtorEq, ↓reduceIte, h20, show signExtend12 0x1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      have hmatch_eq : (match (do let a ← some ds; let rest ← ((List.range (ml5 / 15)).drop (ch + 1)).mapM g; pure (a :: rest) : Option (List (List Nat))) with
            | none => pure false | some dss => f (prevTops ++ dss.flatten)) =
          (match ((List.range (ml5 / 15)).drop (ch + 1)).mapM g with
            | none => pure false | some rest => f ((prevTops ++ ds) ++ rest.flatten)) := by
        cases ((List.range (ml5 / 15)).drop (ch + 1)).mapM g with
        | none => rfl
        | some rest => simp [List.flatten_cons, List.append_assoc]
      rw [hmatch_eq]
      apply checkReach_linear ckb_861_861 ckbm_861_861 (by decide) (by decide) sBr hBr_pc
        (fun i hi => by simp only [ckb_861_861, List.length_cons, List.length_nil] at hi; interval_cases i; rfl)
      apply checkReach_single (.JAL .x0 0x1ffee8#21) (by decide) ckd_862 (by simp) s862 h862_pc rfl
      have hst : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x17, .x20, .x21] → sJ.getReg r = state.getReg r := fun r hr =>
        (hJ_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
          ((h860_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans (hs1_reg r))
      exact ih (ch + 1) (by omega) (prevTops ++ ds) (by simp [ds, hpt_len]; omega) sJ hJ_pc
        ((hst .x8 (by decide)).trans hx8) ((hst .x9 (by decide)).trans hx9) ((hst .x16 (by decide)).trans hx16)
        hJ_x20 ((hJ_reg .x21 (by decide)).trans h860_x21)
        ((hst .x23 (by decide)).trans hx23) ((hst .x28 (by decide)).trans hx28)
        ((hst .x29 (by decide)).trans hx29) ((hst .x30 (by decide)).trans hx30)
        (fun j hj => by
          rw [ck_getByte_of_getMem_eq sJ state _ ((hJ_mem _).trans ((h860_out _ (by omega)
            (Or.inl (by omega))).trans (hs1_mem _)))]
          exact hsrc j hj)
        (fun c' hc' => by
          rw [ck_getByte_of_getMem_eq sJ state _ ((hJ_mem _).trans ((h860_out _ (by omega)
            (Or.inr (by omega))).trans (hs1_mem _)))]
          exact h3top c' hc')
        (fun s hs => by
          rw [read_digest_congr sJ s860 _ (by omega) (fun _ _ => hJ_mem _)]
          by_cases hlt : s < 15 * ch
          · rw [List.getElem_append_left (by omega : s < prevTops.length)]
            exact (read_digest_congr s860 state _ (by omega)
              (fun w hw => (h860_out _ (by omega) (Or.inl (by omega))).trans (hs1_mem _))).trans
              (hdone s (by omega))
          · have hk : s - 15 * ch < 15 := by omega
            have h1 := h860_dig (s - 15 * ch) hk
            have heq : ml0 + 15 * ch + (s - 15 * ch) = ml0 + s := by omega
            have h1' : readBuffer s860 (SCRATCH_SIB_LOW + 32 * (ml0 + s)) 32 =
                BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * (ml0 + s))).take 28) +
                  low3[ml0 + s]'(by omega) * 2 ^ 224 + ((acc / 67 ^ (s - 15 * ch)) % 67) * 2 ^ 227) := by
              simpa only [heq] using h1
            rw [List.getElem_append_right (by omega : prevTops.length ≤ s)]
            have hidx : s - prevTops.length = s - 15 * ch := by omega
            simp only [ds, hidx, List.getElem_map, List.getElem_range]
            exact h1')
        (fun s hs hge => (read_digest_congr sJ state _ (by omega)
          (fun w hw => (hJ_mem _).trans ((h860_out _ (by omega) (Or.inr (by omega))).trans (hs1_mem _)))).trans
          (hrem s hs (by omega)))
        (fun rest hrest hlen_rest s' hpc' hreg' hx20' hx21' hdig' hrem' hout' => by
          have hfull : ((List.range (ml5 / 15)).drop ch).mapM g = some (ds :: rest) := by
            rw [hdrop_cons, List.mapM_cons, hg_eq, decodeBase67_eq_ite]
            simp only [hres, ↓reduceIte]
            change (do let a ← some ds; let b ← ((List.range (ml5 / 15)).drop (ch + 1)).mapM g; pure (a :: b)) = some (ds :: rest)
            rw [hrest]; rfl
          have heq_f : (prevTops ++ ds) ++ rest.flatten = prevTops ++ (ds :: rest).flatten := by simp [List.flatten_cons]
          rw [heq_f] at hlen_rest hdig' ⊢
          exact hcont (ds :: rest) hfull hlen_rest s' hpc'
            (fun r hr => (hreg' r hr).trans (hst r hr))
            hx20' hx21' hdig' hrem'
            (fun a ha hout => (hout' a ha hout).trans ((hJ_mem _).trans ((h860_out a ha
              (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans (hs1_mem _)))))
    · simp only [hres, ↓reduceIte]
      change CheckReach _ _ (match (none : Option (List (List Nat))) with | none => pure false | some dss => f (prevTops ++ dss.flatten)) c
      dsimp only
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 370) := by
        have hneq : (BitVec.ofNat 64 (acc / 67 ^ 15) != 0#64) = true := by
          simp only [bne_iff_ne]
          exact ck_bv64_ne (Nat.div_lt_of_lt_mul (lt_of_lt_of_le hacc_lt (by norm_num))) (by decide) hres
        have h860_x10' : s860.getReg .x10 = BitVec.ofNat 64 (acc / 67 ^ 15) := h860_x10
        simp only [sBr, execInstrBr, h860_x10', getReg_x0, h860_pc, hneq, ↓reduceIte, setPC_pc]
        rw [ck_se13_neg 1960 (by decide) (by decide), show (0x1000 + 4 * 860 : Nat) = (0x1000 + 4 * 370) + 1960 by decide, ck_add_neg _ 1960 (by decide)]
      exact checkReach_mono (checkReach_reject sBr hBr_pc) (by omega) (Nat.zero_le _)

theorem ck_stage_top67 {b c : Nat}
    (c67Base : Nat) (c67Bytes t67Bytes low28Bytes : List Byte) (low3 top3 : List Nat)
    (ml0 ml5 ml base3 : Nat) (hsplit : ml0 + ml5 ≤ ml) (hml_lt : ml < LENGTH)
    (hbase3_lo : SCRATCH_5BIT ≤ base3) (hbase3_hi : base3 + ml + ml5 / 15 ≤ SCRATCH_5BIT + 3 * LENGTH)
    (hcb_len : c67Bytes.length = 11 * (ml5 / 15)) (ht67_len : t67Bytes.length = ml5 % 15)
    (hl28_len : low28Bytes.length = 28 * ml) (hl3_len : low3.length = ml) (hl3_lt : ∀ v ∈ low3, v < 8)
    (ht3_len : top3.length = ml5 / 15) (ht3_lt : ∀ v ∈ top3, v < 8)
    (hsrc_lt : c67Base + 11 * (ml5 / 15) + ml5 % 15 ≤ SCRATCH_SIB_LOW)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 785))
    (hx1 : state.getReg .x1 = BitVec.ofNat 64 SCRATCH_IO)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 ml0)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 c67Base)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 base3)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 ml)
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 (ml5 / 15))
    (hio8 : state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8)) = BitVec.ofNat 64 (ml0 + ml5))
    (hc67_src : ∀ j (hj : j < c67Bytes.length), state.getByte (BitVec.ofNat 64 (c67Base + j)) = c67Bytes[j])
    (ht67_src : ∀ j (hj : j < t67Bytes.length), state.getByte (BitVec.ofNat 64 (c67Base + 11 * (ml5 / 15) + j)) = t67Bytes[j])
    (h3top : ∀ c' (hc' : c' < ml5 / 15),
      state.getByte (BitVec.ofNat 64 (base3 + ml + c')) = BitVec.ofNat 8 (top3[c']'(ht3_len.symm ▸ hc')))
    (hlow_rem : ∀ s (hs : s < ml), ml0 ≤ s →
      readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low3[s]'(by omega) * 2 ^ 224))
    {f : List Nat → OracleComp World Bool}
    (hcont : ∀ d67 tl67,
      ((List.range (ml5 / 15)).mapM fun ch =>
        decodeBase67 15 (bytesToNatLE ((c67Bytes.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88)) = some d67 →
      t67Bytes.mapM (decodeTailDigit 67) = some tl67 →
      (d67.flatten ++ tl67).length = ml5 →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 879) →
      s'.getReg .x21 = BitVec.ofNat 64 (c67Base + 11 * (ml5 / 15) + ml5 % 15) →
      (∀ r, r ∉ [.x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x20, .x21] → s'.getReg r = state.getReg r) →
      (∀ s (hs : s < ml5),
        readBuffer s' (SCRATCH_SIB_LOW + 32 * (ml0 + s)) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * (ml0 + s))).take 28) +
            low3[ml0 + s]'(by omega) * 2 ^ 224 + (d67.flatten ++ tl67).getD s 0 * 2 ^ 227)) →
      (∀ s (hs : s < ml), ml0 + ml5 ≤ s →
        readBuffer s' (SCRATCH_SIB_LOW + 32 * s) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low3[s]'(by omega) * 2 ^ 224)) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_LOW + 32 * ml0 ∨ SCRATCH_SIB_LOW + 32 * (ml0 + ml5) ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (f (d67.flatten ++ tl67)) c) :
    CheckReach (277 * (ml5 / 15) + 12 * (ml5 % 15) + 23 + b) state
      (match (List.range (ml5 / 15)).mapM fun ch =>
          decodeBase67 15 (bytesToNatLE ((c67Bytes.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88) with
       | none => pure false
       | some d67 =>
         match t67Bytes.mapM (decodeTailDigit 67) with
         | none => pure false
         | some tl67 => f (d67.flatten ++ tl67)) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hSL : SCRATCH_SIB_LOW = 0x440000000 := rfl
  have hIO : SCRATCH_IO = 0x400000000 := rfl
  let s1 := ckb_785_791.foldl execInstrBr state
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 792) := by
    rw [pc_foldl_linear ckb_785_791 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have hs1_mem : ∀ a, s1.getMem a = state.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_785_791 state a (by decide) (by simp)
  have hs1_reg : ∀ r, r ∉ [.x9, .x16, .x20] → s1.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_785_791 state r
      (reg_not_in_block ckb_785_791 [.x9, .x16, .x20] (by decide) r hr)
  have hs1_x9 : s1.getReg .x9 = 67#64 := by
    simp only [s1, ckb_785_791, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x43#12 = 67#64 by decide, BitVec.zero_add]
  have hs1_x16 : s1.getReg .x16 = BitVec.ofNat 64 1350125107 := by
    simp only [s1, ckb_785_791, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 0 := by
    simp only [s1, ckb_785_791, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x0#12 = 0 by decide]; rfl
  rw [show 277 * (ml5 / 15) + 12 * (ml5 % 15) + 23 + b =
      ckb_785_791.length + (277 * (ml5 / 15) + 5 + (ckb_863_866.length + (12 * (ml5 % 15) + 7 + b))) by
      change _ = 7 + (_ + (4 + _)); omega]
  apply checkReach_linear ckb_785_791 ckbm_785_791 (by decide) (by decide) state hpc
    (fun i hi => by simp only [ckb_785_791, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  let fMid : List Nat → OracleComp World Bool := fun d67f =>
    match t67Bytes.mapM (decodeTailDigit 67) with
    | none => pure false
    | some tl67 => f (d67f ++ tl67)
  have hconv1 : (match (List.range (ml5 / 15)).mapM fun ch =>
        decodeBase67 15 (bytesToNatLE ((c67Bytes.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88) with
      | none => pure false | some d67 => match t67Bytes.mapM (decodeTailDigit 67) with | none => pure false | some tl67 => f (d67.flatten ++ tl67)) =
      (match ((List.range (ml5 / 15)).drop 0).mapM fun ch =>
        decodeBase67 15 (bytesToNatLE ((c67Bytes.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88) with
      | none => pure false | some d67 => fMid ([] ++ d67.flatten)) := by
    simp only [List.drop_zero, List.nil_append, fMid]
  rw [hconv1]
  apply ck_t67_chunk_loop (f := fMid) c67Base c67Bytes low28Bytes low3 top3 ml0 ml5 ml base3 hsplit hml_lt hbase3_lo hbase3_hi
    hcb_len hl28_len hl3_len hl3_lt ht3_len ht3_lt (by omega) 0 (ml5 / 15) (Nat.zero_add _) [] rfl
    s1 hs1_pc ((hs1_reg .x8 (by decide)).trans hx8) hs1_x9 hs1_x16 hs1_x20
    (by rw [hs1_reg .x21 (by decide), hx21, Nat.mul_zero, Nat.add_zero])
    ((hs1_reg .x23 (by decide)).trans hx23) ((hs1_reg .x28 (by decide)).trans hx28)
    ((hs1_reg .x29 (by decide)).trans hx29) ((hs1_reg .x30 (by decide)).trans hx30)
    (fun j hj => (ck_getByte_of_getMem_eq s1 state _ (hs1_mem _)).trans (hc67_src j hj))
    (fun c' hc' => (ck_getByte_of_getMem_eq s1 state _ (hs1_mem _)).trans (h3top c' hc'))
    (fun _ hs => absurd hs (Nat.not_lt_zero _))
    (fun s hs hge => (read_digest_congr s1 state _ (by omega) (fun _ _ => hs1_mem _)).trans (hlow_rem s hs (by omega)))
  intro d67 hd67 hd67_len s2 hs2_pc hs2_reg hs2_x20 hs2_x21 hs2_dig hs2_rem hs2_out
  simp only [List.drop_zero, List.nil_append] at hd67 hd67_len hs2_dig ⊢
  dsimp only [fMid]
  have hs2_x1 : s2.getReg .x1 = BitVec.ofNat 64 SCRATCH_IO := (hs2_reg .x1 (by decide)).trans ((hs1_reg .x1 (by decide)).trans hx1)
  have hs2_x8 : s2.getReg .x8 = BitVec.ofNat 64 ml0 := (hs2_reg .x8 (by decide)).trans ((hs1_reg .x8 (by decide)).trans hx8)
  have hs2_io8 : s2.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8)) = BitVec.ofNat 64 (ml0 + ml5) :=
    (hs2_out (SCRATCH_IO + 8) (by omega) (Or.inl (by omega))).trans ((hs1_mem _).trans hio8)
  let s3 := ckb_863_866.foldl execInstrBr s2
  have hs3_val : ∀ (k : Nat) (hk : k < ckb_863_866.length),
      memoryArgumentsValid ((ckb_863_866.take k).foldl execInstrBr s2) ckb_863_866[k] = true := by
    intro k hk; simp only [ckb_863_866, List.length_cons, List.length_nil] at hk
    interval_cases k
    · simp only [List.take_zero, List.foldl_nil, ckb_863_866, List.getElem_cons_zero, memoryArgumentsValid, memAccess,
        hs2_x1, show signExtend12 0x8#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
    all_goals rfl
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 867) := by
    rw [pc_foldl_linear ckb_863_866 s2 (by decide), hs2_pc, ← BitVec.ofNat_add]; rfl
  have hs3_mem : ∀ a, s3.getMem a = s2.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_863_866 s2 a (by decide) (by simp)
  have hs3_reg : ∀ r, r ∉ [.x13, .x14, .x15] → s3.getReg r = s2.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_863_866 s2 r
      (reg_not_in_block ckb_863_866 [.x13, .x14, .x15] (by decide) r hr)
  have hs3_x15 : s3.getReg .x15 = BitVec.ofNat 64 (ml0 + ml5) := by
    simp only [s3, ckb_863_866, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hs2_x1, show signExtend12 0x8#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add, hs2_io8]
  have hs3_x14 : s3.getReg .x14 = BitVec.ofNat 64 (ml0 + 15 * (ml5 / 15) + 0) := by
    simp only [s3, ckb_863_866, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hs2_x8, hs2_x20, show signExtend12 0xf#12 = BitVec.ofNat 64 15 by decide, BitVec.zero_add,
      ck_ofNat_mul, ck_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  apply checkReach_linear ckb_863_866 ckbm_863_866 (by decide) (by decide) s2 hs2_pc hs3_val
  have hconv2 : (match t67Bytes.mapM (decodeTailDigit 67) with | none => pure false | some tl => f (d67.flatten ++ tl)) =
      (match (t67Bytes.drop 0).mapM (decodeTailDigit 67) with | none => pure false | some tl => f (d67.flatten ++ tl)) := by
    simp only [List.drop_zero]
  rw [hconv2]
  apply ck_d1_tail_loop 867 67 879 2000 .x15 0x30#13 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ckd_867 ckbm_868_869 ckd_870 ckbm_871_877 ckd_878
    (c67Base + 11 * (ml5 / 15)) t67Bytes low28Bytes low3 ml hml_lt hl28_len hl3_len hl3_lt
    (ml0 + 15 * (ml5 / 15)) (ml0 + ml5) (by omega) (by have := Nat.mul_div_le ml5 15; omega) hsplit (by omega)
    0 (ml5 % 15) (by omega) s3 hs3_pc
    ((hs3_reg .x9 (by decide)).trans ((hs2_reg .x9 (by decide)).trans hs1_x9))
    hs3_x14 (by rw [hs3_reg .x21 (by decide), hs2_x21, Nat.add_zero])
    ((hs3_reg .x28 (by decide)).trans ((hs2_reg .x28 (by decide)).trans ((hs1_reg .x28 (by decide)).trans hx28)))
    hs3_x15
    (fun j hj => by
      rw [ck_getByte_of_getMem_eq s3 state _ ((hs3_mem _).trans ((hs2_out _ (by omega) (Or.inl (by omega))).trans (hs1_mem _)))]
      exact ht67_src j hj)
    (fun s hs hge => (read_digest_congr s3 s2 _ (by omega) (fun _ _ => hs3_mem _)).trans (hs2_rem s (by omega) hge))
    (f := fun tl => f (d67.flatten ++ tl))
  intro tl67 htl67 htl67_len s4 hs4_pc hs4_x21 hs4_reg hs4_dig hs4_out
  simp only [List.drop_zero] at htl67
  have hlen_all : (d67.flatten ++ tl67).length = ml5 := by simp [hd67_len, htl67_len]; omega
  exact hcont d67 tl67 hd67 htl67 hlen_all s4 hs4_pc (by rw [hs4_x21, ht67_len])
    (fun r hr => (hs4_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
      ((hs3_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
        ((hs2_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
          (hs1_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))))
    (fun s hs => by
      by_cases hlt : s < 15 * (ml5 / 15)
      · rw [read_digest_congr s4 s2 _ (by omega) (fun w hw => (hs4_out _ (by omega) (Or.inl (by omega))).trans (hs3_mem _))]
        have h1 := hs2_dig s hlt
        have hgd : (d67.flatten ++ tl67).getD s 0 = d67.flatten.getD s 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : s < d67.flatten.length)]
        rw [hgd]; exact h1
      · have hk : s - 15 * (ml5 / 15) < ml5 % 15 := by omega
        have h1 := hs4_dig (s - 15 * (ml5 / 15)) hk
        have heq : ml0 + 15 * (ml5 / 15) + 0 + (s - 15 * (ml5 / 15)) = ml0 + s := by omega
        have hgd : (d67.flatten ++ tl67).getD s 0 = tl67.getD (s - 15 * (ml5 / 15)) 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : d67.flatten.length ≤ s), hd67_len]
        rw [hgd]; simpa only [heq] using h1)
    (fun s hs hge => by
      rw [read_digest_congr s4 s2 _ (by omega) (fun w hw => (hs4_out _ (by omega) (Or.inr (by omega))).trans (hs3_mem _))]
      exact hs2_rem s hs (by omega))
    (fun a ha hout =>
      (hs4_out a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
        ((hs3_mem _).trans ((hs2_out a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
          (hs1_mem _))))

/-! ### Stage 3: Base-47 (`47^10 → 7B`, words `879..928` → `187`) -/

private theorem ck_t47_chunk_loop {b c : Nat}
    (c47Base : Nat) (c47Bytes low28Bytes : List Byte) (low3 : List Nat)
    (ml05 ml6 ml : Nat) (hml_eq : ml = ml05 + ml6) (hml_lt : ml < LENGTH)
    (hc47_len : c47Bytes.length = 7 * (ml6 / 10))
    (hl28_len : low28Bytes.length = 28 * ml) (hl3_len : low3.length = ml) (hl3_lt : ∀ v ∈ low3, v < 8)
    (hsrc_lt : c47Base + c47Bytes.length ≤ SCRATCH_SIB_LOW)
    (ch remCh : Nat) (hsum : ch + remCh = ml6 / 10)
    (prevTops : List Nat) (hpt_len : prevTops.length = 10 * ch)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 885))
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 ml05)
    (hx9 : state.getReg .x9 = 47#64)
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 (ml6 / 10))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 ch)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (c47Base + 7 * ch))
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW)
    (hsrc : ∀ j (hj : j < c47Bytes.length), state.getByte (BitVec.ofNat 64 (c47Base + j)) = c47Bytes[j])
    (hdone : ∀ s (hs : s < 10 * ch),
      readBuffer state (SCRATCH_SIB_LOW + 32 * (ml05 + s)) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * (ml05 + s))).take 28) +
          low3[ml05 + s]'(by omega) * 2 ^ 224 + prevTops[s]'(by omega) * 2 ^ 227))
    (hrem : ∀ s (hs : s < ml), ml05 + 10 * ch ≤ s →
      readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low3[s]'(by omega) * 2 ^ 224))
    {f : List Nat → OracleComp World Bool}
    (hcont : ∀ dss,
      (((List.range (ml6 / 10)).drop ch).mapM fun ch' =>
        decodeBase47 10 (bytesToNatLE ((c47Bytes.drop (7 * ch')).take 7))) = some dss →
      (prevTops ++ dss.flatten).length = 10 * (ml6 / 10) →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 914) →
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x17, .x20, .x21] → s'.getReg r = state.getReg r) →
      s'.getReg .x20 = BitVec.ofNat 64 (ml6 / 10) →
      s'.getReg .x21 = BitVec.ofNat 64 (c47Base + 7 * (ml6 / 10)) →
      (∀ s (hs : s < 10 * (ml6 / 10)),
        readBuffer s' (SCRATCH_SIB_LOW + 32 * (ml05 + s)) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * (ml05 + s))).take 28) +
            low3[ml05 + s]'(by omega) * 2 ^ 224 + (prevTops ++ dss.flatten).getD s 0 * 2 ^ 227)) →
      (∀ s (hs : s < ml), ml05 + 10 * (ml6 / 10) ≤ s →
        readBuffer s' (SCRATCH_SIB_LOW + 32 * s) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low3[s]'(by omega) * 2 ^ 224)) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_LOW + 32 * ml05 ∨ SCRATCH_SIB_LOW + 32 * (ml05 + 10 * (ml6 / 10)) ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (f (prevTops ++ dss.flatten)) c) :
    CheckReach (170 * remCh + 5 + b) state
      (match ((List.range (ml6 / 10)).drop ch).mapM fun ch' =>
          decodeBase47 10 (bytesToNatLE ((c47Bytes.drop (7 * ch')).take 7)) with
       | none => pure false
       | some dss => f (prevTops ++ dss.flatten)) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hSL : SCRATCH_SIB_LOW = 0x440000000 := rfl
  let g : Nat → Option (List Nat) := fun ch' =>
    decodeBase47 10 (bytesToNatLE ((c47Bytes.drop (7 * ch')).take 7))
  change CheckReach (170 * remCh + 5 + b) state
    (match ((List.range (ml6 / 10)).drop ch).mapM g with | none => pure false | some dss => f (prevTops ++ dss.flatten)) c
  induction remCh generalizing ch prevTops state with
  | zero =>
    have hch_eq : ch = ml6 / 10 := by omega
    have hdrop_nil : (List.range (ml6 / 10)).drop ch = [] := List.drop_eq_nil_of_le (by simp; omega)
    let sBr := execInstrBr state (.BGEU .x20 .x16 0x74#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 914) := by
      have hult : BitVec.ult (BitVec.ofNat 64 ch) (BitVec.ofNat 64 (ml6 / 10)) = false :=
        ck_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx16, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x74#13 = BitVec.ofNat 64 116 by decide, ck_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    simp only [Nat.mul_zero, Nat.zero_add, hdrop_nil, List.mapM_nil, pure]
    refine checkReach_mono (b1 := 1 + b) ?_ (by omega) le_rfl
    apply checkReach_single (.BGEU .x20 .x16 0x74#13) (by decide) ckd_885 (by simp) state hpc rfl
    exact hcont [] (by simp [hdrop_nil]) (by simp [hpt_len, hch_eq]) sBr hBr_pc
      (fun r _ => hBr_reg r) (by rw [hBr_reg, hx20, hch_eq]) (by rw [hBr_reg, hx21, hch_eq])
      (fun s hs => by
        rw [read_digest_congr sBr state _ (by omega) (fun _ _ => hBr_mem _)]
        simp only [List.flatten_nil, List.append_nil, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : s < prevTops.length), Option.getD_some]
        exact hdone s (by omega))
      (fun s hs hge => (read_digest_congr sBr state _ (by omega) (fun _ _ => hBr_mem _)).trans (hrem s hs (by omega)))
      (fun a _ _ => hBr_mem _)
  | succ remCh' ih =>
    have hch_lt : ch < ml6 / 10 := by omega
    have hdrop_cons : (List.range (ml6 / 10)).drop ch = ch :: (List.range (ml6 / 10)).drop (ch + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    let cb := (c47Bytes.drop (7 * ch)).take 7
    have hcbl : cb.length = 7 := by simp only [cb, List.length_take, List.length_drop, hc47_len]; omega
    let acc := bytesToNatLE cb
    have hacc_lt : acc < 2 ^ 56 := by
      have h1 := ck_bytesToNatLE_lt cb; rw [hcbl] at h1; exact h1
    have hacc_lt64 : acc < 2 ^ 64 := lt_trans hacc_lt (by decide)
    have hg_eq : g ch = decodeBase47 10 acc := rfl
    let s1 := execInstrBr state (.BGEU .x20 .x16 0x74#13)
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 886) := by
      have hult : BitVec.ult (BitVec.ofNat 64 ch) (BitVec.ofNat 64 (ml6 / 10)) = true :=
        ck_ult_of_lt (by omega) (by omega) hch_lt
      simp only [s1, execInstrBr, hx20, hx16, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hs1_reg : ∀ r, s1.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hs1_mem : ∀ a, s1.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    let s2 := ckb_886_888.foldl execInstrBr s1
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 889) := by
      rw [pc_foldl_linear ckb_886_888 s1 (by decide), hs1_pc, ← BitVec.ofNat_add]; rfl
    have hs2_mem : ∀ a, s2.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_886_888 s1 a (by decide) (by simp)).trans (hs1_mem a)
    have hs2_reg : ∀ r, r ∉ [.x10, .x12, .x13] → s2.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved ckb_886_888 s1 r
        (reg_not_in_block ckb_886_888 [.x10, .x12, .x13] (by decide) r hr)).trans (hs1_reg r)
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 (bytesToNatLE (cb.take 0)) := by
      simp only [s2, ckb_886_888, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x0#12 = 0 by decide]; rfl
    have hs2_x12 : s2.getReg .x12 = BitVec.ofNat 64 0 := by
      simp only [s2, ckb_886_888, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x0#12 = 0 by decide]; rfl
    have hs2_x13 : s2.getReg .x13 = BitVec.ofNat 64 7 := by
      simp only [s2, ckb_886_888, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x7#12 = BitVec.ofNat 64 7 by decide, BitVec.zero_add]
    rw [hdrop_cons, List.mapM_cons, hg_eq, decodeBase47_eq_ite,
      show 170 * (remCh' + 1) + 5 + b = 1 + (ckb_886_888.length + (7 * 7 + (ckb_896_899.length +
        (11 * 10 + (1 + (ckb_912_912.length + (1 + (170 * remCh' + 5 + b)))))))) by
        change _ = 1 + (3 + (49 + (4 + (110 + (1 + (1 + (1 + _))))))); omega]
    apply checkReach_single (.BGEU .x20 .x16 0x74#13) (by decide) ckd_885 (by simp) state hpc rfl
    apply checkReach_linear ckb_886_888 ckbm_886_888 (by decide) (by decide) s1 hs1_pc
      (fun i hi => by simp only [ckb_886_888, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_d1_read_loop10 889 (by decide) ckbm_889_894 ckd_895
      (c47Base + 7 * ch) cb 7 (by decide) hcbl (by omega) 0 7 (by decide) rfl
      s2 hs2_pc hs2_x10 hs2_x12 hs2_x13 (by rw [hs2_reg .x21 (by decide), hx21, Nat.add_zero])
      (fun j hj => by
        rw [ck_getByte_of_getMem_eq s2 state _ (hs2_mem _), show c47Base + 7 * ch + j = c47Base + (7 * ch + j) by omega,
          hsrc (7 * ch + j) (by omega)]
        simp only [cb, List.getElem_take, List.getElem_drop])
    intro s3 hs3_pc hs3_x10 hs3_x21 hs3_reg hs3_mem
    let s4 := ckb_896_899.foldl execInstrBr s3
    have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 900) := by
      rw [pc_foldl_linear ckb_896_899 s3 (by decide), hs3_pc, ← BitVec.ofNat_add]; rfl
    have hs4_mem : ∀ a, s4.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_896_899 s3 a (by decide) (by simp)).trans ((hs3_mem a).trans (hs2_mem a))
    have hs4_reg : ∀ r, r ∉ [.x11, .x12, .x13] → s4.getReg r = s3.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved ckb_896_899 s3 r
        (reg_not_in_block ckb_896_899 [.x11, .x12, .x13] (by decide) r hr)
    have hs3_x8 : s3.getReg .x8 = BitVec.ofNat 64 ml05 := (hs3_reg .x8 (by decide)).trans ((hs2_reg .x8 (by decide)).trans hx8)
    have hs3_x20 : s3.getReg .x20 = BitVec.ofNat 64 ch := (hs3_reg .x20 (by decide)).trans ((hs2_reg .x20 (by decide)).trans hx20)
    have hs4_x11 : s4.getReg .x11 = BitVec.ofNat 64 (ml05 + 10 * ch) := by
      simp only [s4, ckb_896_899, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        hs3_x8, hs3_x20, show signExtend12 0xa#12 = BitVec.ofNat 64 10 by decide, BitVec.zero_add,
        ck_ofNat_mul, ck_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs4_x12 : s4.getReg .x12 = BitVec.ofNat 64 0 := by
      simp only [s4, ckb_896_899, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x0#12 = 0 by decide]; rfl
    have hs4_x13 : s4.getReg .x13 = BitVec.ofNat 64 10 := by
      simp only [s4, ckb_896_899, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0xa#12 = BitVec.ofNat 64 10 by decide, BitVec.zero_add]
    apply checkReach_linear ckb_896_899 ckbm_896_899 (by decide) (by decide) s3 hs3_pc
      (fun i hi => by simp only [ckb_896_899, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_d1_digit_loop 900 47 (by decide) (by decide) (by decide) ckbm_900_909 ckd_910
      low28Bytes low3 ml hml_lt hl28_len hl3_len hl3_lt (ml05 + 10 * ch) 10 0 10 (by decide) rfl (by omega) acc hacc_lt64
      s4 hs4_pc ((hs4_reg .x9 (by decide)).trans ((hs3_reg .x9 (by decide)).trans ((hs2_reg .x9 (by decide)).trans hx9)))
      ((hs4_reg .x10 (by decide)).trans hs3_x10) hs4_x11 hs4_x12 hs4_x13
      ((hs4_reg .x28 (by decide)).trans ((hs3_reg .x28 (by decide)).trans ((hs2_reg .x28 (by decide)).trans hx28)))
      (fun s hs hge => (read_digest_congr s4 state _ (by omega) (fun _ _ => hs4_mem _)).trans (hrem s hs (by omega)))
    intro s5 hs5_pc hs5_x10 _hs5_x12 hs5_reg hs5_dig hs5_out
    let sBr := execInstrBr s5 (.BNE .x10 .x0 0x178c#13)
    have hBr_reg : ∀ r, sBr.getReg r = s5.getReg r := fun r => getReg_execInstrBr_of_ne s5 _ r (by simp [instrDestReg])
    have hBr_mem : ∀ a, sBr.getMem a = s5.getMem a := fun a => getMem_execInstrBr_of_no_write s5 _ a rfl
    apply checkReach_single (.BNE .x10 .x0 0x178c#13) (by decide) ckd_911 (by simp) s5 hs5_pc rfl
    by_cases hres : acc / 47 ^ 10 = 0
    · simp only [hres, ↓reduceIte]
      let ds := (List.range 10).map fun k => (acc / 47 ^ k) % 47
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 912) := by
        have h10 : s5.getReg .x10 = 0#64 := by rw [hs5_x10, hres]
        simp only [sBr, execInstrBr, h10, getReg_x0, hs5_pc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      let s6 := ckb_912_912.foldl execInstrBr sBr
      let sJ := execInstrBr s6 (.JAL .x0 0x1fff90#21)
      have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 913) := by
        rw [pc_foldl_linear ckb_912_912 sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 885) := by
        simp only [sJ, execInstrBr, setPC_pc, hs6_pc]
        rw [ck_se21_neg 112 (by decide) (by decide), show (0x1000 + 4 * 913 : Nat) = (0x1000 + 4 * 885) + 112 by decide, ck_add_neg _ 112 (by decide)]
      have hJ_mem : ∀ a, sJ.getMem a = s5.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write s6 _ a rfl).trans
          ((foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_912_912 sBr a (by decide) (by simp)).trans (hBr_mem a))
      have hJ_reg : ∀ r, r ∉ [.x20] → sJ.getReg r = s5.getReg r := fun r hr =>
        (ck_getReg_jal_x0 s6 _ r).trans
          ((foldl_execInstrBr_getReg_preserved ckb_912_912 sBr r
            (reg_not_in_block ckb_912_912 [.x20] (by decide) r hr)).trans (hBr_reg r))
      have hst : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x17, .x20, .x21] → sJ.getReg r = state.getReg r := fun r hr =>
        (hJ_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
          ((hs5_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
            ((hs4_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
              ((hs3_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
                (hs2_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))))
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (ch + 1) := by
        rw [ck_getReg_jal_x0]
        have h20 : sBr.getReg .x20 = BitVec.ofNat 64 ch :=
          (hBr_reg .x20).trans ((hs5_reg .x20 (by decide)).trans ((hs4_reg .x20 (by decide)).trans hs3_x20))
        simp only [s6, ckb_912_912, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
          getReg_setReg_if, reduceCtorEq, ↓reduceIte, h20, show signExtend12 0x1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      have hJ_x21 : sJ.getReg .x21 = BitVec.ofNat 64 (c47Base + 7 * (ch + 1)) := by
        rw [hJ_reg .x21 (by decide), hs5_reg .x21 (by decide), hs4_reg .x21 (by decide), hs3_x21]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hmatch_eq : (match (do let a ← some ds; let rest ← ((List.range (ml6 / 10)).drop (ch + 1)).mapM g; pure (a :: rest) : Option (List (List Nat))) with
            | none => pure false | some dss => f (prevTops ++ dss.flatten)) =
          (match ((List.range (ml6 / 10)).drop (ch + 1)).mapM g with
            | none => pure false | some rest => f ((prevTops ++ ds) ++ rest.flatten)) := by
        cases ((List.range (ml6 / 10)).drop (ch + 1)).mapM g with
        | none => rfl
        | some rest => simp [List.flatten_cons, List.append_assoc]
      rw [hmatch_eq]
      apply checkReach_linear ckb_912_912 ckbm_912_912 (by decide) (by decide) sBr hBr_pc
        (fun i hi => by simp only [ckb_912_912, List.length_cons, List.length_nil] at hi; interval_cases i; rfl)
      apply checkReach_single (.JAL .x0 0x1fff90#21) (by decide) ckd_913 (by simp) s6 hs6_pc rfl
      exact ih (ch + 1) (by omega) (prevTops ++ ds) (by simp [ds, hpt_len]; omega) sJ hJ_pc
        ((hst .x8 (by decide)).trans hx8) ((hst .x9 (by decide)).trans hx9) ((hst .x16 (by decide)).trans hx16)
        hJ_x20 hJ_x21 ((hst .x28 (by decide)).trans hx28)
        (fun j hj => by
          rw [ck_getByte_of_getMem_eq sJ state _ ((hJ_mem _).trans ((hs5_out _ (by omega)
            (Or.inl (by omega))).trans (hs4_mem _)))]
          exact hsrc j hj)
        (fun s hs => by
          rw [read_digest_congr sJ s5 _ (by omega) (fun _ _ => hJ_mem _)]
          by_cases hlt : s < 10 * ch
          · rw [List.getElem_append_left (by omega : s < prevTops.length)]
            exact (read_digest_congr s5 state _ (by omega)
              (fun w hw => (hs5_out _ (by omega) (Or.inl (by omega))).trans (hs4_mem _))).trans
              (hdone s (by omega))
          · have hk : s - 10 * ch < 10 := by omega
            have h1 := hs5_dig (s - 10 * ch) hk
            have heq : ml05 + 10 * ch + 0 + (s - 10 * ch) = ml05 + s := by omega
            have h1' : readBuffer s5 (SCRATCH_SIB_LOW + 32 * (ml05 + s)) 32 =
                BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * (ml05 + s))).take 28) +
                  low3[ml05 + s]'(by omega) * 2 ^ 224 + (acc / 47 ^ (s - 10 * ch) % 47) * 2 ^ 227) := by
              simpa only [heq] using h1
            rw [List.getElem_append_right (by omega : prevTops.length ≤ s)]
            have hidx : s - prevTops.length = s - 10 * ch := by omega
            simp only [ds, hidx, List.getElem_map, List.getElem_range]
            exact h1')
        (fun s hs hge => (read_digest_congr sJ state _ (by omega)
          (fun w hw => (hJ_mem _).trans ((hs5_out _ (by omega) (Or.inr (by omega))).trans (hs4_mem _)))).trans
          (hrem s hs (by omega)))
        (fun rest hrest hlen_rest s' hpc' hreg' hx20' hx21' hdig' hrem' hout' => by
          have hfull : ((List.range (ml6 / 10)).drop ch).mapM g = some (ds :: rest) := by
            rw [hdrop_cons, List.mapM_cons, hg_eq, decodeBase47_eq_ite]
            simp only [hres, ↓reduceIte]
            change (do let a ← some ds; let b ← ((List.range (ml6 / 10)).drop (ch + 1)).mapM g; pure (a :: b)) = some (ds :: rest)
            rw [hrest]; rfl
          have heq_f : (prevTops ++ ds) ++ rest.flatten = prevTops ++ (ds :: rest).flatten := by simp [List.flatten_cons]
          rw [heq_f] at hlen_rest hdig' ⊢
          exact hcont (ds :: rest) hfull hlen_rest s' hpc'
            (fun r hr => (hreg' r hr).trans (hst r hr))
            hx20' hx21' hdig' hrem'
            (fun a ha hout => (hout' a ha hout).trans ((hJ_mem _).trans ((hs5_out a ha
              (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans (hs4_mem _)))))
    · simp only [hres, ↓reduceIte]
      change CheckReach _ _ (match (none : Option (List (List Nat))) with | none => pure false | some dss => f (prevTops ++ dss.flatten)) c
      dsimp only
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 370) := by
        have hneq : (BitVec.ofNat 64 (acc / 47 ^ 10) != 0#64) = true := by
          simp only [bne_iff_ne]
          exact ck_bv64_ne (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hacc_lt64) (by decide) hres
        simp only [sBr, execInstrBr, hs5_x10, getReg_x0, hs5_pc, hneq, ↓reduceIte, setPC_pc]
        rw [ck_se13_neg 2164 (by decide) (by decide), show (0x1000 + 4 * 911 : Nat) = (0x1000 + 4 * 370) + 2164 by decide, ck_add_neg _ 2164 (by decide)]
      exact checkReach_mono (checkReach_reject sBr hBr_pc) (by omega) (Nat.zero_le _)

theorem ck_stage_top47 {b c : Nat}
    (c47Base : Nat) (c47Bytes t47Bytes low28Bytes : List Byte) (low3 : List Nat)
    (ml05 ml6 ml : Nat) (hml_eq : ml = ml05 + ml6) (hml_lt : ml < LENGTH)
    (hc47_len : c47Bytes.length = 7 * (ml6 / 10)) (ht47_len : t47Bytes.length = ml6 % 10)
    (hl28_len : low28Bytes.length = 28 * ml) (hl3_len : low3.length = ml) (hl3_lt : ∀ v ∈ low3, v < 8)
    (hsrc_lt : c47Base + 7 * (ml6 / 10) + ml6 % 10 ≤ SCRATCH_SIB_LOW)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 879))
    (hx1 : state.getReg .x1 = BitVec.ofNat 64 SCRATCH_IO)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 c47Base)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 ml)
    (hio8 : state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8)) = BitVec.ofNat 64 ml05)
    (hc47_src : ∀ j (hj : j < c47Bytes.length), state.getByte (BitVec.ofNat 64 (c47Base + j)) = c47Bytes[j])
    (ht47_src : ∀ j (hj : j < t47Bytes.length), state.getByte (BitVec.ofNat 64 (c47Base + 7 * (ml6 / 10) + j)) = t47Bytes[j])
    (hlow_rem : ∀ s (hs : s < ml), ml05 ≤ s →
      readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low3[s]'(by omega) * 2 ^ 224))
    {f : List Nat → OracleComp World Bool}
    (hcont : ∀ d47 tl47,
      ((List.range (ml6 / 10)).mapM fun ch => decodeBase47 10 (bytesToNatLE ((c47Bytes.drop (7 * ch)).take 7))) = some d47 →
      t47Bytes.mapM (decodeTailDigit 47) = some tl47 →
      (d47.flatten ++ tl47).length = ml6 →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 187) →
      (∀ r, r ∉ [.x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x16, .x17, .x20, .x21] → s'.getReg r = state.getReg r) →
      (∀ s (hs : s < ml6),
        readBuffer s' (SCRATCH_SIB_LOW + 32 * (ml05 + s)) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * (ml05 + s))).take 28) +
            low3[ml05 + s]'(by omega) * 2 ^ 224 + (d47.flatten ++ tl47).getD s 0 * 2 ^ 227)) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_LOW + 32 * ml05 ∨ SCRATCH_SIB_LOW + 32 * ml ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (f (d47.flatten ++ tl47)) c) :
    CheckReach (170 * (ml6 / 10) + 12 * (ml6 % 10) + 21 + b) state
      (match (List.range (ml6 / 10)).mapM fun ch => decodeBase47 10 (bytesToNatLE ((c47Bytes.drop (7 * ch)).take 7)) with
       | none => pure false
       | some d47 =>
         match t47Bytes.mapM (decodeTailDigit 47) with
         | none => pure false
         | some tl47 => f (d47.flatten ++ tl47)) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hSL : SCRATCH_SIB_LOW = 0x440000000 := rfl
  have hIO : SCRATCH_IO = 0x400000000 := rfl
  let s1 := ckb_879_884.foldl execInstrBr state
  have hs1_val : ∀ (k : Nat) (hk : k < ckb_879_884.length),
      memoryArgumentsValid ((ckb_879_884.take k).foldl execInstrBr state) ckb_879_884[k] = true := by
    intro k hk; simp only [ckb_879_884, List.length_cons, List.length_nil] at hk
    interval_cases k
    · simp only [List.take_zero, List.foldl_nil, ckb_879_884, List.getElem_cons_zero, memoryArgumentsValid, memAccess,
        hx1, show signExtend12 0x8#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
    all_goals rfl
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 885) := by
    rw [pc_foldl_linear ckb_879_884 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have hs1_mem : ∀ a, s1.getMem a = state.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_879_884 state a (by decide) (by simp)
  have hs1_reg : ∀ r, r ∉ [.x6, .x7, .x8, .x9, .x16, .x20] → s1.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_879_884 state r
      (reg_not_in_block ckb_879_884 [.x6, .x7, .x8, .x9, .x16, .x20] (by decide) r hr)
  have hs1_x8 : s1.getReg .x8 = BitVec.ofNat 64 ml05 := by
    simp only [s1, ckb_879_884, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hx1, show signExtend12 0x8#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add, hio8]
  have hs1_x9 : s1.getReg .x9 = 47#64 := by
    simp only [s1, ckb_879_884, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x2f#12 = 47#64 by decide, BitVec.zero_add]
  have hs1_x16 : s1.getReg .x16 = BitVec.ofNat 64 (ml6 / 10) := by
    simp only [s1, ckb_879_884, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hx1, hx29, show signExtend12 0x8#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add, hio8,
      show signExtend12 0xa#12 = BitVec.ofNat 64 10 by decide, BitVec.zero_add]
    rw [ck_ofNat_sub (by omega : ml05 ≤ ml) (by omega : ml < 2 ^ 64), show ml - ml05 = ml6 by omega]
    exact ck_rv64_divu (by omega : ml6 < 2 ^ 64) (by decide : 10 < 2 ^ 64) (by decide)
  have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 0 := by
    simp only [s1, ckb_879_884, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x0#12 = 0 by decide]; rfl
  rw [show 170 * (ml6 / 10) + 12 * (ml6 % 10) + 21 + b =
      ckb_879_884.length + (170 * (ml6 / 10) + 5 + (ckb_914_916.length + (12 * (ml6 % 10) + 7 + b))) by
      change _ = 6 + (_ + (3 + _)); omega]
  apply checkReach_linear ckb_879_884 ckbm_879_884 (by decide) (by decide) state hpc hs1_val
  let fMid : List Nat → OracleComp World Bool := fun d47f =>
    match t47Bytes.mapM (decodeTailDigit 47) with
    | none => pure false
    | some tl47 => f (d47f ++ tl47)
  have hconv1 : (match (List.range (ml6 / 10)).mapM fun ch => decodeBase47 10 (bytesToNatLE ((c47Bytes.drop (7 * ch)).take 7)) with
      | none => pure false | some d47 => match t47Bytes.mapM (decodeTailDigit 47) with | none => pure false | some tl47 => f (d47.flatten ++ tl47)) =
      (match ((List.range (ml6 / 10)).drop 0).mapM fun ch => decodeBase47 10 (bytesToNatLE ((c47Bytes.drop (7 * ch)).take 7)) with
      | none => pure false | some d47 => fMid ([] ++ d47.flatten)) := by
    simp only [List.drop_zero, List.nil_append, fMid]
  rw [hconv1]
  apply ck_t47_chunk_loop (f := fMid) c47Base c47Bytes low28Bytes low3 ml05 ml6 ml hml_eq hml_lt hc47_len hl28_len hl3_len hl3_lt
    (by omega) 0 (ml6 / 10) (Nat.zero_add _) [] rfl s1 hs1_pc hs1_x8 hs1_x9 hs1_x16 hs1_x20
    (by rw [hs1_reg .x21 (by decide), hx21, Nat.mul_zero, Nat.add_zero])
    ((hs1_reg .x28 (by decide)).trans hx28)
    (fun j hj => (ck_getByte_of_getMem_eq s1 state _ (hs1_mem _)).trans (hc47_src j hj))
    (fun _ hs => absurd hs (Nat.not_lt_zero _))
    (fun s hs hge => (read_digest_congr s1 state _ (by omega) (fun _ _ => hs1_mem _)).trans (hlow_rem s hs (by omega)))
  intro d47 hd47 hd47_len s2 hs2_pc hs2_reg hs2_x20 hs2_x21 hs2_dig hs2_rem hs2_out
  simp only [List.drop_zero, List.nil_append] at hd47 hd47_len hs2_dig ⊢
  dsimp only [fMid]
  have hs2_x8 : s2.getReg .x8 = BitVec.ofNat 64 ml05 := (hs2_reg .x8 (by decide)).trans hs1_x8
  let s3 := ckb_914_916.foldl execInstrBr s2
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 917) := by
    rw [pc_foldl_linear ckb_914_916 s2 (by decide), hs2_pc, ← BitVec.ofNat_add]; rfl
  have hs3_mem : ∀ a, s3.getMem a = s2.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_914_916 s2 a (by decide) (by simp)
  have hs3_reg : ∀ r, r ∉ [.x13, .x14] → s3.getReg r = s2.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_914_916 s2 r
      (reg_not_in_block ckb_914_916 [.x13, .x14] (by decide) r hr)
  have hs3_x14 : s3.getReg .x14 = BitVec.ofNat 64 (ml05 + 10 * (ml6 / 10) + 0) := by
    simp only [s3, ckb_914_916, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hs2_x8, hs2_x20, show signExtend12 0xa#12 = BitVec.ofNat 64 10 by decide, BitVec.zero_add,
      ck_ofNat_mul, ck_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  apply checkReach_linear ckb_914_916 ckbm_914_916 (by decide) (by decide) s2 hs2_pc
    (fun i hi => by simp only [ckb_914_916, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  have hconv2 : (match t47Bytes.mapM (decodeTailDigit 47) with | none => pure false | some tl => f (d47.flatten ++ tl)) =
      (match (t47Bytes.drop 0).mapM (decodeTailDigit 47) with | none => pure false | some tl => f (d47.flatten ++ tl)) := by
    simp only [List.drop_zero]
  rw [hconv2]
  apply ck_d1_tail_loop 917 47 187 2200 .x29 0x1498#13 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ckd_917 ckbm_918_919 ckd_920 ckbm_921_927 ckd_928
    (c47Base + 7 * (ml6 / 10)) t47Bytes low28Bytes low3 ml hml_lt hl28_len hl3_len hl3_lt
    (ml05 + 10 * (ml6 / 10)) ml (by omega) (by have := Nat.mul_div_le ml6 10; omega) le_rfl (by omega)
    0 (ml6 % 10) (by omega) s3 hs3_pc
    ((hs3_reg .x9 (by decide)).trans ((hs2_reg .x9 (by decide)).trans hs1_x9))
    hs3_x14 (by rw [hs3_reg .x21 (by decide), hs2_x21, Nat.add_zero])
    ((hs3_reg .x28 (by decide)).trans ((hs2_reg .x28 (by decide)).trans ((hs1_reg .x28 (by decide)).trans hx28)))
    ((hs3_reg .x29 (by decide)).trans ((hs2_reg .x29 (by decide)).trans ((hs1_reg .x29 (by decide)).trans hx29)))
    (fun j hj => by
      rw [ck_getByte_of_getMem_eq s3 state _ ((hs3_mem _).trans ((hs2_out _ (by omega) (Or.inl (by omega))).trans (hs1_mem _)))]
      exact ht47_src j hj)
    (fun s hs hge => (read_digest_congr s3 s2 _ (by omega) (fun _ _ => hs3_mem _)).trans (hs2_rem s (by omega) hge))
    (f := fun tl => f (d47.flatten ++ tl))
  intro tl47 htl47 htl47_len s4 hs4_pc _hs4_x21 hs4_reg hs4_dig hs4_out
  simp only [List.drop_zero] at htl47
  have hlen_all : (d47.flatten ++ tl47).length = ml6 := by simp [hd47_len, htl47_len]; omega
  exact hcont d47 tl47 hd47 htl47 hlen_all s4 hs4_pc
    (fun r hr => (hs4_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
      ((hs3_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
        ((hs2_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
          (hs1_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))))
    (fun s hs => by
      by_cases hlt : s < 10 * (ml6 / 10)
      · rw [read_digest_congr s4 s2 _ (by omega) (fun w hw => (hs4_out _ (by omega) (Or.inl (by omega))).trans (hs3_mem _))]
        have h1 := hs2_dig s hlt
        have hgd : (d47.flatten ++ tl47).getD s 0 = d47.flatten.getD s 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : s < d47.flatten.length)]
        rw [hgd]; exact h1
      · have hk : s - 10 * (ml6 / 10) < ml6 % 10 := by omega
        have h1 := hs4_dig (s - 10 * (ml6 / 10)) hk
        have heq : ml05 + 10 * (ml6 / 10) + 0 + (s - 10 * (ml6 / 10)) = ml05 + s := by omega
        have hgd : (d47.flatten ++ tl47).getD s 0 = tl47.getD (s - 10 * (ml6 / 10)) 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : d47.flatten.length ≤ s), hd47_len]
        rw [hgd]; simpa only [heq] using h1)
    (fun a ha hout =>
      (hs4_out a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
        ((hs3_mem _).trans ((hs2_out a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
          (hs1_mem _))))

end CommitGolfCandidate
