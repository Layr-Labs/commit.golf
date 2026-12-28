import CommitGolfCandidate.Check.Base

/-! Phase 5b of `check`: 4-ary permutation cap hashing (`1024..1098` → `355`),
matching `specMergeCapQGo 0 cur16 ls16 cs` within `35 + 520 * cur16.length` steps
and `4 * cur16.length` permutation oracle calls. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp

attribute [local irreducible] CommitGolf.Artifact.checkCode CommitGolf.Artifact.checkData

/-! ### Small Helpers for Phase 5b -/

private theorem ch_se13_neg (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ 4096) :
    signExtend13 (BitVec.ofNat 13 (8192 - k)) = BitVec.ofNat 64 (2 ^ 64 - k) := by
  apply BitVec.eq_of_toInt_eq; unfold signExtend13
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [show ¬ (2 * (8192 - k) < 2 ^ 13) by omega, show ¬ (2 * (2 ^ 64 - k) < 2 ^ 64) by omega, ↓reduceIte]
  omega

private theorem ch_se21_neg (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ 524288) :
    signExtend21 (BitVec.ofNat 21 (2 ^ 21 - k)) = BitVec.ofNat 64 (2 ^ 64 - k) := by
  apply BitVec.eq_of_toInt_eq; unfold signExtend21
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [show ¬ (2 * (2 ^ 21 - k) < 2 ^ 21) by omega, show ¬ (2 * (2 ^ 64 - k) < 2 ^ 64) by omega, ↓reduceIte]
  omega

private theorem ch_add_neg (a k : Nat) (h : k ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - k) = BitVec.ofNat 64 (a - k) := by
  rw [ck_ofNat_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
  rw [show a + (2 ^ 64 - k) = 2 ^ 64 + (a - k) by omega, Nat.add_mod_left]

private theorem ch_se13_neg2684 : signExtend13 0x1584#13 = BitVec.ofNat 64 (2 ^ 64 - 2684) :=
  ch_se13_neg 2684 (by decide) (by decide)
private theorem ch_se13_neg112 : signExtend13 0x1f90#13 = BitVec.ofNat 64 (2 ^ 64 - 112) :=
  ch_se13_neg 112 (by decide) (by decide)
private theorem ch_se21_neg264 : signExtend21 0x1ffef8#21 = BitVec.ofNat 64 (2 ^ 64 - 264) :=
  ch_se21_neg 264 (by decide) (by decide)
private theorem ch_se21_neg292 : signExtend21 0x1ffedc#21 = BitVec.ofNat 64 (2 ^ 64 - 292) :=
  ch_se21_neg 292 (by decide) (by decide)

private theorem ch_readBuffer_32_from_words (state : MachineState) (ptr : Nat) (d : Digest)
    (hal : ptr % 8 = 0)
    (hw : ∀ j < 4, state.getMem (BitVec.ofNat 64 (ptr + 8 * j)) = wordOf256 d j) :
    readBuffer state ptr 32 = d := by
  rw [readBuffer_32_eq_ofWords4 state ptr hal]
  have h0 := hw 0 (by decide); have h1 := hw 1 (by decide)
  have h2 := hw 2 (by decide); have h3 := hw 3 (by decide)
  simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h0 h1
  rw [h0, h1, h2, h3]; exact ofWords4_wordOf256 d

/-- `CheckReach` combinator for the permutation `ECALL` at word `1080` (`ckd_1080`). -/
private theorem ch_slot4ConsumeVal_fst_map (c : Nat) (cur : List (Nat × Digest)) (sibs : List Digest) :
    (slot4ConsumeVal c cur sibs).2.1.map Prod.fst = (slot4Consume c (cur.map Prod.fst)).2 := by
  cases cur with
  | nil => cases sibs <;> rfl
  | cons hd tl =>
    rcases hd with ⟨u, vu⟩
    simp only [slot4ConsumeVal, slot4Consume, List.map_cons]
    split_ifs <;> cases sibs <;> rfl

private theorem checkReach_perm_1080 {b c : Nat} (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 1080))
    (hx5 : state.getReg .x5 = 0#64)
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 SCRATCH_IO)
    (hx11 : state.getReg .x11 = 200#64)
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO)
    (hx13 : state.getReg .x13 = 1#64)
    (inp : PermState) (hinp : readBuffer state SCRATCH_IO 200 = inp)
    (cont : PermState → OracleComp World Bool)
    (hcont : ∀ s : PermState, CheckReach b (writeBits state (BitVec.ofNat 64 SCRATCH_IO) s) (cont s) c) :
    CheckReach (1 + b) state (permQ inp >>= cont) (1 + c) := by
  intro steps hsteps
  have hsp : steps = (steps - 1) + 1 := by omega
  have hio200 : SCRATCH_IO + 200 ≤ MEMORY_BYTES := by unfold SCRATCH_IO MEMORY_BYTES; omega
  have hex : execute (submission.image .check) steps state false =
      (do let s ← permQ inp
          let r ← execute (submission.image .check) (steps - 1) (writeBits state (BitVec.ofNat 64 SCRATCH_IO) s) false
          return r.charge 8 1) := by
    conv_lhs => rw [hsp]
    rw [check_img_eq,
        execute_perm_ecall_packed CommitGolf.Artifact.checkCode _ 1080 (by decide) ckd_1080 (by decide)
          state hpc hx5 hx13 hx11
          (by rw [hx10, scratch_io_toNat]; exact scratch_io_al)
          (by rw [hx12, scratch_io_toNat]; exact scratch_io_al)
          (by rw [hx10, scratch_io_toNat]; exact hio200)
          (by rw [hx12, scratch_io_toNat]; exact hio200)
          (steps - 1) false,
        hx10, scratch_io_toNat, hx12, hinp, ← check_img_eq]
  rw [hex]
  refine ⟨?_, ?_⟩
  · simp only [map_bind, map_pure, Execution.charge]
    apply bind_congr; intro s
    simpa only [map_eq_bind_pure_comp, Function.comp_def] using (hcont s (steps - 1) (by omega)).1
  · intro r hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨s, _, hr⟩ := hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨e, he, hrp⟩ := hr
    simp only [support_pure, Set.mem_singleton_iff] at hrp
    subst hrp
    obtain ⟨h1e, h2e⟩ := (hcont s (steps - 1) (by omega)).2 e he
    simp only [Execution.charge]
    exact ⟨h1e, by omega⟩

/-! ### `slot4ConsumeVal` / `group4SplitVal` / `octopus4Step` Helpers -/

def cap4StepN (xs : List Nat) : Nat → List Nat
  | 0 => xs
  | n + 1 => (octopus4Step (cap4StepN xs n)).1

private theorem ch_octopus4Step_cons (u : Nat) (rest : List Nat) :
    let (sibs, rem) := group4Split (u / 4) (u :: rest)
    let (ps, ss) := octopus4Step rem
    octopus4Step (u :: rest) = (u / 4 :: ps, sibs ++ ss) := by
  rw [octopus4Step.eq_def]

theorem cap4StepN_activeAt_eq (active0 : List Nat) (l : Nat) :
    cap4StepN (activeAt active0 CAP_START) l = active4At active0 l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [cap4StepN, active4At, ih]

private theorem slot4Consume_len_eq (c : Nat) (xs : List Nat) :
    (slot4Consume c xs).1.length ≤ 1 := by
  cases xs with
  | nil => simp [slot4Consume]
  | cons a t => dsimp only [slot4Consume]; split_ifs <;> simp

private theorem group4Split_adv_ge_one (u : Nat) (rest : List Nat) :
    (group4Split (u / 4) (u :: rest)).2.length < (u :: rest).length :=
  group4Split_lt u rest

/-! ### 1. Copy 4 Words from `x11` to `SCRATCH_IO + 72 + 32 * j` (`1062..1074`) -/

private theorem ck_ch_copy4_spec (state : MachineState) (j src : Nat) (d : Digest)
    (hj : j < 4) (hsrc_al : src % 8 = 0) (hsrc_lo : SCRATCH_VAL ≤ src) (hsrc_hi : src + 32 ≤ MEMORY_BYTES)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 src)
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 j)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hsrc : readBuffer state src 32 = d) :
    let s1 := ckb_1062_1073.foldl execInstrBr state
    let s2 := execInstrBr s1 (.BLTU .x16 .x6 0x1f90#13)
    (∀ (i : Nat) (hi : i < ckb_1062_1073.length),
      memoryArgumentsValid ((ckb_1062_1073.take i).foldl execInstrBr state) ckb_1062_1073[i] = true) ∧
    (state.pc = BitVec.ofNat 64 (0x1000 + 4 * 1062) →
      s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 1074) ∧
      s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (if j + 1 < 4 then 1046 else 1075))) ∧
    s2.getReg .x16 = BitVec.ofNat 64 (j + 1) ∧
    (∀ r, r ∉ [.x6, .x16, .x17] → s2.getReg r = state.getReg r) ∧
    (∀ k < 4, s2.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + k))) = wordOf256 d k) ∧
    (∀ a, (∀ k < 4, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + k))) → s2.getMem a = state.getMem a) := by
  have hM := ck_mem_eq
  have hIO : SCRATCH_IO = 0x400000000 := rfl
  have hSV : SCRATCH_VAL = 0x410000000 := rfl
  have hsrc_w : ∀ k < 4, state.getMem (BitVec.ofNat 64 (src + 8 * k)) = wordOf256 d k := fun k hk => by
    rw [← hsrc]; exact (read_digest_word state src k hsrc_al hk).symm
  have hdisj : ∀ k1 < 4, ∀ k2 < 4,
      BitVec.ofNat 64 (src + 8 * k1) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + k2)) :=
    fun k1 hk1 k2 hk2 => ck_bv64_ne (by omega) (by omega) (by omega)
  have hio_ne : ∀ k1 < 4, ∀ k2 < 4, k1 ≠ k2 →
      BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + k1)) ≠
        BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + k2)) :=
    fun k1 hk1 k2 hk2 hne => ck_bv64_ne (by omega) (by omega) (by omega)
  let bPre : List Instr := [.SLLI .x17 .x16 0x5#6, .ADD .x17 .x21 .x17]
  let bCp : List Instr :=
    [.LD .x6 .x11 0x0#12, .SD .x17 .x6 0x48#12,
     .LD .x6 .x11 0x8#12, .SD .x17 .x6 0x50#12,
     .LD .x6 .x11 0x10#12, .SD .x17 .x6 0x58#12,
     .LD .x6 .x11 0x18#12, .SD .x17 .x6 0x60#12]
  let bPost : List Instr := [.ADDI .x16 .x16 0x1#12, .ADDI .x6 .x0 0x4#12]
  have hsp : ckb_1062_1073 = bPre ++ bCp ++ bPost := rfl
  let sP := bPre.foldl execInstrBr state
  let sC := bCp.foldl execInstrBr sP
  let s1 := ckb_1062_1073.foldl execInstrBr state
  have hs1_eq : s1 = bPost.foldl execInstrBr sC := by simp only [s1, sC, sP, hsp, List.foldl_append]
  have hP_x17 : sP.getReg .x17 = BitVec.ofNat 64 (SCRATCH_IO + 32 * j) := by
    simp only [sP, bPre, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx16, hx21, show (0x5#6).toNat = 5 from rfl,
      ck_ofNat_shl, ck_ofNat_add]; congr 1; omega
  have hP_x11 : sP.getReg .x11 = BitVec.ofNat 64 src := by
    simp only [sP, bPre, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx11]
  have hP_mem : ∀ a, sP.getMem a = state.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] bPre state a (by decide) (by simp)
  have hpair : ∀ (st : MachineState) (offL offS : BitVec 12) (oL oS : Nat) (v : Word),
      signExtend12 offL = BitVec.ofNat 64 oL → signExtend12 offS = BitVec.ofNat 64 oS →
      st.getReg .x11 = BitVec.ofNat 64 src →
      st.getReg .x17 = BitVec.ofNat 64 (SCRATCH_IO + 32 * j) →
      st.getMem (BitVec.ofNat 64 (src + oL)) = v →
      let st' := execInstrBr (execInstrBr st (.LD .x6 .x11 offL)) (.SD .x17 .x6 offS)
      st'.getReg .x11 = BitVec.ofNat 64 src ∧
      st'.getReg .x17 = BitVec.ofNat 64 (SCRATCH_IO + 32 * j) ∧
      (∀ a, st'.getMem a = (st.setMem (BitVec.ofNat 64 (SCRATCH_IO + 32 * j + oS)) v).getMem a) := by
    intro st offL offS oL oS v hoL hoS h11 h17 hv
    refine ⟨?_, ?_, fun a => ?_⟩
    · simp only [execInstrBr, MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h11]
    · simp only [execInstrBr, MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h17]
    · simp only [execInstrBr, setPC_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h11, h17, hoL, hoS, ck_ofNat_add, hv]
      exact ck_setMem_getMem_congr (fun y => by simp only [setPC_getMem, setReg_getMem]) _ _ a
  have hp0 := hpair sP 0x0#12 0x48#12 0 72 (wordOf256 d 0) (by decide) (by decide) hP_x11 hP_x17
    ((hP_mem _).trans (by simpa using hsrc_w 0 (by decide)))
  set c1 := execInstrBr (execInstrBr sP (.LD .x6 .x11 0x0#12)) (.SD .x17 .x6 0x48#12)
  have hc1_m : ∀ a, c1.getMem a = (state.setMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + 0))) (wordOf256 d 0)).getMem a := by
    intro a; rw [hp0.2.2, show SCRATCH_IO + 32 * j + 72 = SCRATCH_IO + 8 * (9 + 4 * j + 0) by omega]
    exact ck_setMem_getMem_congr hP_mem _ _ a
  have hp1 := hpair c1 0x8#12 0x50#12 8 80 (wordOf256 d 1) (by decide) (by decide) hp0.1 hp0.2.1 (by
    rw [hc1_m, MachineState.getMem_setMem_ne (by simpa using hdisj 1 (by decide) 0 (by decide))]
    exact hsrc_w 1 (by decide))
  set c2 := execInstrBr (execInstrBr c1 (.LD .x6 .x11 0x8#12)) (.SD .x17 .x6 0x50#12)
  have hc2_m : ∀ a, c2.getMem a = ((state.setMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + 0))) (wordOf256 d 0)).setMem
      (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + 1))) (wordOf256 d 1)).getMem a := by
    intro a; rw [hp1.2.2, show SCRATCH_IO + 32 * j + 80 = SCRATCH_IO + 8 * (9 + 4 * j + 1) by omega]
    exact ck_setMem_getMem_congr hc1_m _ _ a
  have hp2 := hpair c2 0x10#12 0x58#12 16 88 (wordOf256 d 2) (by decide) (by decide) hp1.1 hp1.2.1 (by
    rw [hc2_m, MachineState.getMem_setMem_ne (by simpa using hdisj 2 (by decide) 1 (by decide)),
        MachineState.getMem_setMem_ne (by simpa using hdisj 2 (by decide) 0 (by decide))]
    exact hsrc_w 2 (by decide))
  set c3 := execInstrBr (execInstrBr c2 (.LD .x6 .x11 0x10#12)) (.SD .x17 .x6 0x58#12)
  have hc3_m : ∀ a, c3.getMem a = (((state.setMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + 0))) (wordOf256 d 0)).setMem
      (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + 1))) (wordOf256 d 1)).setMem
      (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + 2))) (wordOf256 d 2)).getMem a := by
    intro a; rw [hp2.2.2, show SCRATCH_IO + 32 * j + 88 = SCRATCH_IO + 8 * (9 + 4 * j + 2) by omega]
    exact ck_setMem_getMem_congr hc2_m _ _ a
  have hp3 := hpair c3 0x18#12 0x60#12 24 96 (wordOf256 d 3) (by decide) (by decide) hp2.1 hp2.2.1 (by
    rw [hc3_m, MachineState.getMem_setMem_ne (by simpa using hdisj 3 (by decide) 2 (by decide)),
        MachineState.getMem_setMem_ne (by simpa using hdisj 3 (by decide) 1 (by decide)),
        MachineState.getMem_setMem_ne (by simpa using hdisj 3 (by decide) 0 (by decide))]
    exact hsrc_w 3 (by decide))
  have hsC_m : ∀ a, sC.getMem a = ((((state.setMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + 0))) (wordOf256 d 0)).setMem
      (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + 1))) (wordOf256 d 1)).setMem
      (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + 2))) (wordOf256 d 2)).setMem
      (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + 3))) (wordOf256 d 3)).getMem a := by
    intro a
    change (execInstrBr (execInstrBr c3 (.LD .x6 .x11 0x18#12)) (.SD .x17 .x6 0x60#12)).getMem a = _
    rw [hp3.2.2, show SCRATCH_IO + 32 * j + 96 = SCRATCH_IO + 8 * (9 + 4 * j + 3) by omega]
    exact ck_setMem_getMem_congr hc3_m _ _ a
  have hs1_m : ∀ a, s1.getMem a = sC.getMem a := fun a => by
    rw [hs1_eq]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] bPost sC a (by decide) (by simp)
  have hs2_m : ∀ a, (execInstrBr s1 (.BLTU .x16 .x6 0x1f90#13)).getMem a = sC.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write s1 _ a rfl).trans (hs1_m a)
  have hval : ∀ (i : Nat) (hi : i < ckb_1062_1073.length),
      memoryArgumentsValid ((ckb_1062_1073.take i).foldl execInstrBr state) ckb_1062_1073[i] = true := by
    intro i hi
    have hx11_p : ∀ k, ((ckb_1062_1073.take k).foldl execInstrBr state).getReg .x11 = BitVec.ofNat 64 src := fun k => by
      have hreg := reg_not_in_block ckb_1062_1073 [.x6, .x16, .x17] (by decide) .x11 (by decide)
      rw [foldl_execInstrBr_getReg_preserved _ state .x11
        (List.all_eq_true.mpr fun ins hins => List.all_eq_true.mp hreg ins (List.mem_of_mem_take hins)), hx11]
    have hx17_p : ∀ k, 2 ≤ k → ((ckb_1062_1073.take k).foldl execInstrBr state).getReg .x17 = BitVec.ofNat 64 (SCRATCH_IO + 32 * j) := fun k hk => by
      have htk : ckb_1062_1073.take k = bPre ++ (bCp ++ bPost).take (k - 2) := by
        rw [show ckb_1062_1073 = bPre ++ (bCp ++ bPost) from rfl, List.take_append,
            List.take_of_length_le (show bPre.length ≤ k by change 2 ≤ k; exact hk)]; rfl
      rw [htk, List.foldl_append]
      have hreg := reg_not_in_block (bCp ++ bPost) [.x6, .x16] (by decide) .x17 (by decide)
      rw [foldl_execInstrBr_getReg_preserved _ sP .x17
        (List.all_eq_true.mpr fun ins hins => List.all_eq_true.mp hreg ins (List.mem_of_mem_take hins)), hP_x17]
    simp only [ckb_1062_1073, List.length_cons, List.length_nil] at hi
    interval_cases i
    · rfl
    · rfl
    · conv_lhs => arg 2; simp only [ckb_1062_1073, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx11_p, show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · conv_lhs => arg 2; simp only [ckb_1062_1073, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx17_p 3 (by decide), show signExtend12 0x48#12 = BitVec.ofNat 64 72 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · conv_lhs => arg 2; simp only [ckb_1062_1073, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx11_p, show signExtend12 0x8#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · conv_lhs => arg 2; simp only [ckb_1062_1073, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx17_p 5 (by decide), show signExtend12 0x50#12 = BitVec.ofNat 64 80 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · conv_lhs => arg 2; simp only [ckb_1062_1073, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx11_p, show signExtend12 0x10#12 = BitVec.ofNat 64 16 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · conv_lhs => arg 2; simp only [ckb_1062_1073, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx17_p 7 (by decide), show signExtend12 0x58#12 = BitVec.ofNat 64 88 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · conv_lhs => arg 2; simp only [ckb_1062_1073, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx11_p, show signExtend12 0x18#12 = BitVec.ofNat 64 24 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · conv_lhs => arg 2; simp only [ckb_1062_1073, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx17_p 9 (by decide), show signExtend12 0x60#12 = BitVec.ofNat 64 96 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · rfl
    · rfl
  have hsC_x16 : sC.getReg .x16 = BitVec.ofNat 64 j := by
    have hreg := reg_not_in_block (bPre ++ bCp) [.x6, .x17] (by decide) .x16 (by decide)
    have heq : sC = (bPre ++ bCp).foldl execInstrBr state := by simp [sC, sP, List.foldl_append]
    rw [heq, foldl_execInstrBr_getReg_preserved _ state .x16 hreg, hx16]
  have hs1_x16 : s1.getReg .x16 = BitVec.ofNat 64 (j + 1) := by
    rw [hs1_eq]; simp only [bPost, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hsC_x16,
      show signExtend12 0x1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 4 := by
    rw [hs1_eq]; simp only [bPost, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  refine ⟨hval, ?_, (getReg_execInstrBr_of_ne s1 _ .x16 (by simp [instrDestReg])).trans hs1_x16, ?_, ?_, ?_⟩
  · intro hpc
    have h1pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 1074) := by
      rw [pc_foldl_linear ckb_1062_1073 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
    refine ⟨h1pc, ?_⟩
    change (execInstrBr s1 (.BLTU .x16 .x6 0x1f90#13)).pc = _
    by_cases hlt : j + 1 < 4
    · have hult := ck_ult_of_lt (a := j + 1) (b := 4) (by omega) (by decide) hlt
      simp only [execInstrBr, hs1_x16, hs1_x6, h1pc, hult, hlt, ↓reduceIte, setPC_pc, ch_se13_neg112]
      exact (ch_add_neg (0x1000 + 4 * 1074) 112 (by omega) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
    · have hult := ck_ult_of_ge (a := j + 1) (b := 4) (by omega) (by decide) (by omega)
      simp only [execInstrBr, hs1_x16, hs1_x6, h1pc, hult, hlt, Bool.false_eq_true, ↓reduceIte, setPC_pc]
      exact (pc_add_4 _).trans (congrArg (BitVec.ofNat 64) (by omega))
  · intro r hr
    rw [getReg_execInstrBr_of_ne s1 _ r (by simp [instrDestReg])]
    exact foldl_execInstrBr_getReg_preserved ckb_1062_1073 state r
      (reg_not_in_block ckb_1062_1073 [.x6, .x16, .x17] (by decide) r hr)
  · intro k hk
    rw [hs2_m, hsC_m]
    interval_cases k
    · rw [MachineState.getMem_setMem_ne (hio_ne 0 (by decide) 3 (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hio_ne 0 (by decide) 2 (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hio_ne 0 (by decide) 1 (by decide) (by decide)),
          MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (hio_ne 1 (by decide) 3 (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hio_ne 1 (by decide) 2 (by decide) (by decide)),
          MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (hio_ne 2 (by decide) 3 (by decide) (by decide)),
          MachineState.getMem_setMem_eq]
    · exact MachineState.getMem_setMem_eq
  · intro a ha
    rw [hs2_m, hsC_m, MachineState.getMem_setMem_ne (ha 3 (by decide)),
        MachineState.getMem_setMem_ne (ha 2 (by decide)),
        MachineState.getMem_setMem_ne (ha 1 (by decide)),
        MachineState.getMem_setMem_ne (ha 0 (by decide))]

/-! ### 2. Single Child Slot Step (`1046..1074`, `≤ 23` steps, `0` calls) -/

private theorem ck_ch_slot_step {b c : Nat}
    (l g j : Nat) (hl : l < 4) (hg : g < 2 ^ (6 - 2 * l)) (hj : j < 4)
    (cur : List (Nat × Digest)) (hcur_len : cur.length ≤ 256)
    (hcur_lt : ∀ p ∈ cur, p.1 < 2 ^ (8 - 2 * l))
    (pos : Nat) (hpos : pos ≤ cur.length)
    (lowBase : Nat) (ls16 cs : List Digest) (lsIdx csIdx : Nat)
    (hlow_al : lowBase % 8 = 0) (hlow_lo : SCRATCH_SIB_LOW ≤ lowBase)
    (hlow_hi : lowBase + 32 * ls16.length ≤ SCRATCH_5BIT)
    (hcs_bd : cs.length < 64)
    (hls_le : lsIdx ≤ ls16.length) (hcs_le : csIdx ≤ cs.length)
    (hsib_avail : (slot4Consume (4 * g + j) ((cur.drop pos).map Prod.fst)).1.length ≤
      if l = 0 then ls16.length - lsIdx else cs.length - csIdx)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 1046))
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 pos)
    (hx15 : state.getReg .x15 = BitVec.ofNat 64 (4 * g))
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 j)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 l)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 (lowBase + 32 * lsIdx))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * csIdx))
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 cur.length)
    (hidx : ∀ i (hi : i < cur.length), pos ≤ i →
      state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 cur[i].1)
    (hval : ∀ i (hi : i < cur.length), pos ≤ i →
      readBuffer state (SCRATCH_VAL + 32 * i) 32 = cur[i].2)
    (hls : ∀ s (hs : s < ls16.length), readBuffer state (lowBase + 32 * s) 32 = ls16[s])
    (hcs : ∀ s (hs : s < cs.length), readBuffer state (SCRATCH_SIB_CAP + 32 * s) 32 = cs[s])
    {comp : OracleComp World Bool}
    (hcont : ∀ (pos' lsIdx' csIdx' : Nat) (s' : MachineState),
      let sibs := if l = 0 then ls16 else cs
      let sidx := if l = 0 then lsIdx else csIdx
      let res := slot4ConsumeVal (4 * g + j) (cur.drop pos) (sibs.drop sidx)
      pos ≤ pos' ∧ pos' ≤ cur.length ∧ res.2.1 = cur.drop pos' ∧
      lsIdx ≤ lsIdx' ∧ lsIdx' ≤ ls16.length ∧
      csIdx ≤ csIdx' ∧ csIdx' ≤ cs.length ∧
      (if l = 0 then ls16.drop lsIdx' else cs.drop csIdx') = res.2.2 ∧
      (if l = 0 then csIdx' = csIdx else lsIdx' = lsIdx) ∧
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if j + 1 < 4 then 1046 else 1075)) ∧
      s'.getReg .x8 = BitVec.ofNat 64 pos' ∧
      s'.getReg .x16 = BitVec.ofNat 64 (j + 1) ∧
      s'.getReg .x24 = BitVec.ofNat 64 (lowBase + 32 * lsIdx') ∧
      s'.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * csIdx') ∧
      (∀ r, r ∉ [.x6, .x7, .x8, .x11, .x14, .x16, .x17, .x24, .x25] → s'.getReg r = state.getReg r) ∧
      (∀ k < 4, s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + k))) = wordOf256 res.1 k) ∧
      (∀ a, (∀ k < 4, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + 4 * j + k))) → s'.getMem a = state.getMem a) →
      CheckReach b s' comp c) :
    CheckReach (23 + b) state comp c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hIO : SCRATCH_IO = 0x400000000 := rfl
  have hSI : SCRATCH_IDX = 0x400001000 := rfl
  have hSV : SCRATCH_VAL = 0x410000000 := rfl
  have hSL : SCRATCH_SIB_LOW = 0x440000000 := rfl
  have hS5 : SCRATCH_5BIT = 0x460000000 := rfl
  have hSC : SCRATCH_SIB_CAP = 0x470000000 := rfl
  have hpow_le : 2 ^ (8 - 2 * l) ≤ 256 := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hcj_lt : 4 * g + j < 2 ^ (8 - 2 * l) := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega
  -- Helper for sibling branch (`1056..1074`, ≤ 17 steps)
  have hsib_cont : ∀ (s1056 : MachineState),
      (∀ hlt : pos < cur.length, cur[pos].1 ≠ 4 * g + j) →
      s1056.pc = BitVec.ofNat 64 (0x1000 + 4 * 1056) →
      (∀ r, r ∉ [.x6, .x7, .x14] → s1056.getReg r = state.getReg r) →
      (∀ a, s1056.getMem a = state.getMem a) →
      CheckReach (17 + b) s1056 comp c := by
    intro s1056 hmiss h1056_pc h1056_reg h1056_mem
    have hs1_len : (slot4Consume (4 * g + j) ((cur.drop pos).map Prod.fst)).1.length = 1 := by
      by_cases hlt : pos < cur.length
      · rw [List.drop_eq_getElem_cons hlt, List.map_cons]; simp [slot4Consume, hmiss hlt]
      · rw [List.drop_eq_nil_of_le (by omega), List.map_nil]; rfl
    let sBne := execInstrBr s1056 (.BNE .x20 .x0 0x10#13)
    have hBne_reg : ∀ r, sBne.getReg r = s1056.getReg r := fun r => getReg_execInstrBr_of_ne s1056 _ r (by simp [instrDestReg])
    have hBne_mem : ∀ a, sBne.getMem a = state.getMem a := fun a => (getMem_execInstrBr_of_no_write s1056 _ a rfl).trans (h1056_mem a)
    by_cases hl0 : l = 0
    · subst hl0
      have hls_lt : lsIdx < ls16.length := by simp only [↓reduceIte, hs1_len] at hsib_avail; omega
      have hres_eq : slot4ConsumeVal (4 * g + j) (cur.drop pos) (ls16.drop lsIdx) =
          (ls16[lsIdx], cur.drop pos, ls16.drop (lsIdx + 1)) := by
        rw [List.drop_eq_getElem_cons hls_lt]
        by_cases hlt : pos < cur.length
        · rw [List.drop_eq_getElem_cons hlt]; simp [slot4ConsumeVal, hmiss hlt]
        · rw [List.drop_eq_nil_of_le (by omega)]; rfl
      have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 1057) := by
        have h20 : s1056.getReg .x20 = 0#64 := (h1056_reg .x20 (by decide)).trans hx20
        simp only [sBne, execInstrBr, h20, getReg_x0, h1056_pc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      let sA := ckb_1057_1058.foldl execInstrBr sBne
      let sJ := execInstrBr sA (.JAL .x0 0xc#21)
      have hA_pc : sA.pc = BitVec.ofNat 64 (0x1000 + 4 * 1059) := by
        rw [pc_foldl_linear ckb_1057_1058 sBne (by decide), hBne_pc, ← BitVec.ofNat_add]; rfl
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 1062) := by
        simp only [sJ, execInstrBr, setPC_pc, hA_pc, show signExtend21 0xc#21 = BitVec.ofNat 64 12 by decide, ck_ofNat_add]
      have hJ_mem : ∀ a, sJ.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sA _ a rfl).trans
          ((foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_1057_1058 sBne a (by decide) (by simp)).trans (hBne_mem a))
      have hJ_reg : ∀ r, r ∉ [.x6, .x7, .x11, .x14, .x24] → sJ.getReg r = state.getReg r := fun r hr => by
        rw [ck_getReg_jal_x0, foldl_execInstrBr_getReg_preserved ckb_1057_1058 sBne r
          (reg_not_in_block ckb_1057_1058 [.x11, .x24] (by decide) r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl <;> simp at hr)),
          hBne_reg]
        exact h1056_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr)
      have hJ_x11 : sJ.getReg .x11 = BitVec.ofNat 64 (lowBase + 32 * lsIdx) := by
        rw [ck_getReg_jal_x0]
        simp only [sA, ckb_1057_1058, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
          getReg_setReg_if, reduceCtorEq, ↓reduceIte, hBne_reg, h1056_reg .x24 (by decide), hx24,
          show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
      have hJ_x24 : sJ.getReg .x24 = BitVec.ofNat 64 (lowBase + 32 * (lsIdx + 1)) := by
        rw [ck_getReg_jal_x0]
        simp only [sA, ckb_1057_1058, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
          getReg_setReg_if, reduceCtorEq, ↓reduceIte, hBne_reg, h1056_reg .x24 (by decide), hx24,
          show signExtend12 0x20#12 = BitVec.ofNat 64 32 by decide, ck_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hcp := ck_ch_copy4_spec sJ j (lowBase + 32 * lsIdx) ls16[lsIdx] hj (by omega) (by omega) (by omega)
        hJ_x11 ((hJ_reg .x16 (by decide)).trans hx16) ((hJ_reg .x21 (by decide)).trans hx21)
        ((read_digest_congr sJ state _ (by omega) (fun _ _ => hJ_mem _)).trans (hls lsIdx hls_lt))
      rw [show 17 + b = 1 + (ckb_1057_1058.length + (1 + (ckb_1062_1073.length + (1 + b)))) by change _ = 1 + (2 + (1 + (12 + (1 + b)))); omega]
      apply checkReach_single (.BNE .x20 .x0 0x10#13) (by decide) ckd_1056 (by simp) s1056 h1056_pc rfl
      apply checkReach_linear ckb_1057_1058 ckbm_1057_1058 (by decide) (by decide) sBne hBne_pc
        (fun i hi => by simp only [ckb_1057_1058, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply checkReach_single (.JAL .x0 0xc#21) (by decide) ckd_1059 (by simp) sA hA_pc rfl
      apply checkReach_linear ckb_1062_1073 ckbm_1062_1073 (by decide) (by decide) sJ hJ_pc hcp.1
      apply checkReach_single (.BLTU .x16 .x6 0x1f90#13) (by decide) ckd_1074 (by simp) _ (hcp.2.1 hJ_pc).1 rfl
      apply hcont pos (lsIdx + 1) csIdx
      simp only [↓reduceIte, hres_eq]
      refine ⟨le_rfl, hpos, trivial, by omega, by omega, le_rfl, hcs_le, trivial, trivial,
        (hcp.2.1 hJ_pc).2,
        (hcp.2.2.2.1 .x8 (by decide)).trans ((hJ_reg .x8 (by decide)).trans hx8),
        hcp.2.2.1,
        (hcp.2.2.2.1 .x24 (by decide)).trans hJ_x24,
        (hcp.2.2.2.1 .x25 (by decide)).trans ((hJ_reg .x25 (by decide)).trans hx25),
        fun r hr => (hcp.2.2.2.1 r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr)).trans
          (hJ_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl|rfl <;> simp at hr)),
        hcp.2.2.2.2.1, fun a ha => (hcp.2.2.2.2.2 a ha).trans (hJ_mem a)⟩
    · have hcs_lt : csIdx < cs.length := by simp only [hl0, ↓reduceIte, hs1_len] at hsib_avail; omega
      have hres_eq : slot4ConsumeVal (4 * g + j) (cur.drop pos) (cs.drop csIdx) =
          (cs[csIdx], cur.drop pos, cs.drop (csIdx + 1)) := by
        rw [List.drop_eq_getElem_cons hcs_lt]
        by_cases hlt : pos < cur.length
        · rw [List.drop_eq_getElem_cons hlt]; simp [slot4ConsumeVal, hmiss hlt]
        · rw [List.drop_eq_nil_of_le (by omega)]; rfl
      have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 1060) := by
        have h20 : s1056.getReg .x20 = BitVec.ofNat 64 l := (h1056_reg .x20 (by decide)).trans hx20
        have hneq : (BitVec.ofNat 64 l != 0#64) = true := by simp only [bne_iff_ne]; exact ck_bv64_ne (by omega) (by decide) hl0
        simp only [sBne, execInstrBr, h20, getReg_x0, h1056_pc, hneq, ↓reduceIte, setPC_pc,
          show signExtend13 0x10#13 = BitVec.ofNat 64 16 by decide, ck_ofNat_add]
      let sA := ckb_1060_1061.foldl execInstrBr sBne
      have hA_pc : sA.pc = BitVec.ofNat 64 (0x1000 + 4 * 1062) := by
        rw [pc_foldl_linear ckb_1060_1061 sBne (by decide), hBne_pc, ← BitVec.ofNat_add]; rfl
      have hA_mem : ∀ a, sA.getMem a = state.getMem a := fun a =>
        (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_1060_1061 sBne a (by decide) (by simp)).trans (hBne_mem a)
      have hA_reg : ∀ r, r ∉ [.x6, .x7, .x11, .x14, .x25] → sA.getReg r = state.getReg r := fun r hr => by
        rw [foldl_execInstrBr_getReg_preserved ckb_1060_1061 sBne r
          (reg_not_in_block ckb_1060_1061 [.x11, .x25] (by decide) r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl <;> simp at hr)),
          hBne_reg]
        exact h1056_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr)
      have hA_x11 : sA.getReg .x11 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * csIdx) := by
        simp only [sA, ckb_1060_1061, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
          getReg_setReg_if, reduceCtorEq, ↓reduceIte, hBne_reg, h1056_reg .x25 (by decide), hx25,
          show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
      have hA_x25 : sA.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * (csIdx + 1)) := by
        simp only [sA, ckb_1060_1061, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
          getReg_setReg_if, reduceCtorEq, ↓reduceIte, hBne_reg, h1056_reg .x25 (by decide), hx25,
          show signExtend12 0x20#12 = BitVec.ofNat 64 32 by decide, ck_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hcp := ck_ch_copy4_spec sA j (SCRATCH_SIB_CAP + 32 * csIdx) cs[csIdx] hj (by omega) (by omega) (by omega)
        hA_x11 ((hA_reg .x16 (by decide)).trans hx16) ((hA_reg .x21 (by decide)).trans hx21)
        ((read_digest_congr sA state _ (by omega) (fun _ _ => hA_mem _)).trans (hcs csIdx hcs_lt))
      refine checkReach_mono (b1 := 1 + (ckb_1060_1061.length + (ckb_1062_1073.length + (1 + b)))) ?_ (by change 1 + (2 + (12 + _)) ≤ _; omega) le_rfl
      apply checkReach_single (.BNE .x20 .x0 0x10#13) (by decide) ckd_1056 (by simp) s1056 h1056_pc rfl
      apply checkReach_linear ckb_1060_1061 ckbm_1060_1061 (by decide) (by decide) sBne hBne_pc
        (fun i hi => by simp only [ckb_1060_1061, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply checkReach_linear ckb_1062_1073 ckbm_1062_1073 (by decide) (by decide) sA hA_pc hcp.1
      apply checkReach_single (.BLTU .x16 .x6 0x1f90#13) (by decide) ckd_1074 (by simp) _ (hcp.2.1 hA_pc).1 rfl
      apply hcont pos lsIdx (csIdx + 1)
      simp only [hl0, ↓reduceIte, hres_eq]
      refine ⟨le_rfl, hpos, trivial, le_rfl, hls_le, by omega, by omega, trivial, trivial,
        (hcp.2.1 hA_pc).2,
        (hcp.2.2.2.1 .x8 (by decide)).trans ((hA_reg .x8 (by decide)).trans hx8),
        hcp.2.2.1,
        (hcp.2.2.2.1 .x24 (by decide)).trans ((hA_reg .x24 (by decide)).trans hx24),
        (hcp.2.2.2.1 .x25 (by decide)).trans hA_x25,
        fun r hr => (hcp.2.2.2.1 r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr)).trans
          (hA_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl|rfl <;> simp at hr)),
        hcp.2.2.2.2.1, fun a ha => (hcp.2.2.2.2.2 a ha).trans (hA_mem a)⟩
  -- Entry: `1046: ADD x14 x15 x16`, `1047: BGEU x8 x27 +36`
  let s1047 := ckb_1046_1046.foldl execInstrBr state
  have h1047_pc : s1047.pc = BitVec.ofNat 64 (0x1000 + 4 * 1047) := by
    rw [pc_foldl_linear ckb_1046_1046 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have h1047_mem : ∀ a, s1047.getMem a = state.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_1046_1046 state a (by decide) (by simp)
  have h1047_reg : ∀ r, r ≠ .x14 → s1047.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_1046_1046 state r
      (reg_not_in_block ckb_1046_1046 [.x14] (by decide) r (by simpa using hr))
  have h1047_x14 : s1047.getReg .x14 = BitVec.ofNat 64 (4 * g + j) := by
    simp only [s1047, ckb_1046_1046, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx15, hx16, ck_ofNat_add]
  let sBr1 := execInstrBr s1047 (.BGEU .x8 .x27 0x24#13)
  have hBr1_mem : ∀ a, sBr1.getMem a = state.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write s1047 _ a rfl).trans (h1047_mem a)
  have hBr1_reg : ∀ r, r ≠ .x14 → sBr1.getReg r = state.getReg r := fun r hr =>
    (getReg_execInstrBr_of_ne s1047 _ r (by simp [instrDestReg])).trans (h1047_reg r hr)
  have hBr1_x14 : sBr1.getReg .x14 = BitVec.ofNat 64 (4 * g + j) :=
    (getReg_execInstrBr_of_ne s1047 _ .x14 (by simp [instrDestReg])).trans h1047_x14
  by_cases hlt : pos < cur.length
  · have hBr1_pc : sBr1.pc = BitVec.ofNat 64 (0x1000 + 4 * 1048) := by
      have hult := ck_ult_of_lt (by omega) (by omega) hlt
      simp only [sBr1, execInstrBr, h1047_reg .x8 (by decide), h1047_reg .x27 (by decide), hx8, hx27,
        h1047_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    let s1051 := ckb_1048_1050.foldl execInstrBr sBr1
    have h1051_pc : s1051.pc = BitVec.ofNat 64 (0x1000 + 4 * 1051) := by
      rw [pc_foldl_linear ckb_1048_1050 sBr1 (by decide), hBr1_pc, ← BitVec.ofNat_add]; rfl
    have h1051_mem : ∀ a, s1051.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_1048_1050 sBr1 a (by decide) (by simp)).trans (hBr1_mem a)
    have h1051_reg : ∀ r, r ∉ [.x6, .x7] → s1051.getReg r = sBr1.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved ckb_1048_1050 sBr1 r
        (reg_not_in_block ckb_1048_1050 [.x6, .x7] (by decide) r hr)
    have h1051_val : ∀ (i : Nat) (hi : i < ckb_1048_1050.length),
        memoryArgumentsValid ((ckb_1048_1050.take i).foldl execInstrBr sBr1) ckb_1048_1050[i] = true := by
      intro i hi; simp only [ckb_1048_1050, List.length_cons, List.length_nil] at hi
      interval_cases i
      · rfl
      · rfl
      · simp only [List.take, List.foldl_cons, List.foldl_nil, ckb_1048_1050, List.getElem_cons_succ, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBr1_reg .x8 (by decide), hBr1_reg .x19 (by decide), hx8, hx19, show (0x3#6).toNat = 3 from rfl,
          ck_ofNat_shl, ck_ofNat_add, show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
        exact ck_accessValid_8 _ (by omega) (by omega)
    have h1051_x7 : s1051.getReg .x7 = BitVec.ofNat 64 cur[pos].1 := by
      simp only [s1051, ckb_1048_1050, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
        setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hBr1_reg .x8 (by decide), hBr1_reg .x19 (by decide), hx8, hx19, hBr1_mem,
        show (0x3#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
        show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
      rw [show SCRATCH_IDX + pos * 2 ^ 3 = SCRATCH_IDX + 8 * pos by omega]; exact hidx pos hlt le_rfl
    have h1051_x14 : s1051.getReg .x14 = BitVec.ofNat 64 (4 * g + j) := (h1051_reg .x14 (by decide)).trans hBr1_x14
    let sBr2 := execInstrBr s1051 (.BNE .x7 .x14 0x14#13)
    have hBr2_mem : ∀ a, sBr2.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s1051 _ a rfl).trans (h1051_mem a)
    have hBr2_reg : ∀ r, r ∉ [.x6, .x7, .x14] → sBr2.getReg r = state.getReg r := fun r hr => by
      rw [getReg_execInstrBr_of_ne s1051 _ r (by simp [instrDestReg]),
          h1051_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl <;> simp at hr)]
      exact hBr1_reg r (by intro h; subst h; simp at hr)
    by_cases heq : cur[pos].1 = 4 * g + j
    · have hres_eq : slot4ConsumeVal (4 * g + j) (cur.drop pos) ((if l = 0 then ls16 else cs).drop (if l = 0 then lsIdx else csIdx)) =
          (cur[pos].2, cur.drop (pos + 1), (if l = 0 then ls16 else cs).drop (if l = 0 then lsIdx else csIdx)) := by
        rw [List.drop_eq_getElem_cons hlt]; simp [slot4ConsumeVal, heq]
      have hBr2_pc : sBr2.pc = BitVec.ofNat 64 (0x1000 + 4 * 1052) := by
        have hnz : (BitVec.ofNat 64 cur[pos].1 != BitVec.ofNat 64 (4 * g + j)) = false := by rw [heq]; simp
        simp only [sBr2, execInstrBr, h1051_x7, h1051_x14, h1051_pc, hnz, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      let sM := ckb_1052_1054.foldl execInstrBr sBr2
      let sJ := execInstrBr sM (.JAL .x0 0x1c#21)
      have hM_pc : sM.pc = BitVec.ofNat 64 (0x1000 + 4 * 1055) := by
        rw [pc_foldl_linear ckb_1052_1054 sBr2 (by decide), hBr2_pc, ← BitVec.ofNat_add]; rfl
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 1062) := by
        simp only [sJ, execInstrBr, setPC_pc, hM_pc, show signExtend21 0x1c#21 = BitVec.ofNat 64 28 by decide, ck_ofNat_add]
      have hJ_mem : ∀ a, sJ.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sM _ a rfl).trans
          ((foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_1052_1054 sBr2 a (by decide) (by simp)).trans (hBr2_mem a))
      have hJ_reg : ∀ r, r ∉ [.x6, .x7, .x8, .x11, .x14] → sJ.getReg r = state.getReg r := fun r hr => by
        rw [ck_getReg_jal_x0, foldl_execInstrBr_getReg_preserved ckb_1052_1054 sBr2 r
          (reg_not_in_block ckb_1052_1054 [.x8, .x11] (by decide) r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl <;> simp at hr))]
        exact hBr2_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr)
      have hJ_x11 : sJ.getReg .x11 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * pos) := by
        rw [ck_getReg_jal_x0]
        simp only [sM, ckb_1052_1054, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
          getReg_setReg_if, reduceCtorEq, ↓reduceIte, hBr2_reg .x8 (by decide), hBr2_reg .x23 (by decide), hx8, hx23,
          show (0x5#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add]; congr 1; omega
      have hJ_x8 : sJ.getReg .x8 = BitVec.ofNat 64 (pos + 1) := by
        rw [ck_getReg_jal_x0]
        simp only [sM, ckb_1052_1054, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
          getReg_setReg_if, reduceCtorEq, ↓reduceIte, hBr2_reg .x8 (by decide), hx8,
          show signExtend12 0x1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      have hcp := ck_ch_copy4_spec sJ j (SCRATCH_VAL + 32 * pos) cur[pos].2 hj (by omega) (by omega) (by omega)
        hJ_x11 ((hJ_reg .x16 (by decide)).trans hx16) ((hJ_reg .x21 (by decide)).trans hx21)
        ((read_digest_congr sJ state _ (by omega) (fun _ _ => hJ_mem _)).trans (hval pos hlt le_rfl))
      rw [show 23 + b = ckb_1046_1046.length + (1 + (ckb_1048_1050.length + (1 + (ckb_1052_1054.length + (1 + (ckb_1062_1073.length + (1 + b))))))) by change _ = 1 + (1 + (3 + (1 + (3 + (1 + (12 + (1 + b))))))); omega]
      apply checkReach_linear ckb_1046_1046 ckbm_1046_1046 (by decide) (by decide) state hpc
        (fun i hi => by simp only [ckb_1046_1046, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply checkReach_single (.BGEU .x8 .x27 0x24#13) (by decide) ckd_1047 (by simp) s1047 h1047_pc rfl
      apply checkReach_linear ckb_1048_1050 ckbm_1048_1050 (by decide) (by decide) sBr1 hBr1_pc h1051_val
      apply checkReach_single (.BNE .x7 .x14 0x14#13) (by decide) ckd_1051 (by simp) s1051 h1051_pc rfl
      apply checkReach_linear ckb_1052_1054 ckbm_1052_1054 (by decide) (by decide) sBr2 hBr2_pc
        (fun i hi => by simp only [ckb_1052_1054, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply checkReach_single (.JAL .x0 0x1c#21) (by decide) ckd_1055 (by simp) sM hM_pc rfl
      apply checkReach_linear ckb_1062_1073 ckbm_1062_1073 (by decide) (by decide) sJ hJ_pc hcp.1
      apply checkReach_single (.BLTU .x16 .x6 0x1f90#13) (by decide) ckd_1074 (by simp) _ (hcp.2.1 hJ_pc).1 rfl
      apply hcont (pos + 1) lsIdx csIdx
      rw [hres_eq]
      refine ⟨by omega, by omega, rfl, le_rfl, hls_le, le_rfl, hcs_le, by split_ifs <;> rfl, by split_ifs <;> rfl,
        (hcp.2.1 hJ_pc).2,
        (hcp.2.2.2.1 .x8 (by decide)).trans hJ_x8,
        hcp.2.2.1,
        (hcp.2.2.2.1 .x24 (by decide)).trans ((hJ_reg .x24 (by decide)).trans hx24),
        (hcp.2.2.2.1 .x25 (by decide)).trans ((hJ_reg .x25 (by decide)).trans hx25),
        fun r hr => (hcp.2.2.2.1 r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr)).trans
          (hJ_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl|rfl <;> simp at hr)),
        hcp.2.2.2.2.1, fun a ha => (hcp.2.2.2.2.2 a ha).trans (hJ_mem a)⟩
    · have hcp_lt : cur[pos].1 < 2 ^ (8 - 2 * l) := hcur_lt cur[pos] (List.getElem_mem hlt)
      have hBr2_pc : sBr2.pc = BitVec.ofNat 64 (0x1000 + 4 * 1056) := by
        have hnz : (BitVec.ofNat 64 cur[pos].1 != BitVec.ofNat 64 (4 * g + j)) = true := by
          simp only [bne_iff_ne]; exact ck_bv64_ne (by omega) (by omega) heq
        simp only [sBr2, execInstrBr, h1051_x7, h1051_x14, h1051_pc, hnz, ↓reduceIte, setPC_pc,
          show signExtend13 0x14#13 = BitVec.ofNat 64 20 by decide, ck_ofNat_add]
      rw [show 23 + b = ckb_1046_1046.length + (1 + (ckb_1048_1050.length + (1 + (17 + b)))) by change _ = 1 + (1 + (3 + (1 + (17 + b)))); omega]
      apply checkReach_linear ckb_1046_1046 ckbm_1046_1046 (by decide) (by decide) state hpc
        (fun i hi => by simp only [ckb_1046_1046, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply checkReach_single (.BGEU .x8 .x27 0x24#13) (by decide) ckd_1047 (by simp) s1047 h1047_pc rfl
      apply checkReach_linear ckb_1048_1050 ckbm_1048_1050 (by decide) (by decide) sBr1 hBr1_pc h1051_val
      apply checkReach_single (.BNE .x7 .x14 0x14#13) (by decide) ckd_1051 (by simp) s1051 h1051_pc rfl
      exact hsib_cont sBr2 (fun _ => heq) hBr2_pc hBr2_reg hBr2_mem
  · have hBr1_pc : sBr1.pc = BitVec.ofNat 64 (0x1000 + 4 * 1056) := by
      have hult := ck_ult_of_ge (a := pos) (b := cur.length) (by omega) (by omega) (by omega)
      simp only [sBr1, execInstrBr, h1047_reg .x8 (by decide), h1047_reg .x27 (by decide), hx8, hx27,
        h1047_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc,
        show signExtend13 0x24#13 = BitVec.ofNat 64 36 by decide, ck_ofNat_add]
    refine checkReach_mono (b1 := ckb_1046_1046.length + (1 + (17 + b))) ?_ (by change 1 + (1 + _) ≤ _; omega) le_rfl
    apply checkReach_linear ckb_1046_1046 ckbm_1046_1046 (by decide) (by decide) state hpc
      (fun i hi => by simp only [ckb_1046_1046, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply checkReach_single (.BGEU .x8 .x27 0x24#13) (by decide) ckd_1047 (by simp) s1047 h1047_pc rfl
    exact hsib_cont sBr1 (fun h => absurd h hlt) hBr1_pc
      (fun r hr => hBr1_reg r (by intro h; subst h; simp at hr)) hBr1_mem

/-! ### 3. Four-Slot Group Collector (`1046..1074` × 4 → `1075`, `≤ 92` steps) -/

private theorem ck_ch_four_slots {b c : Nat}
    (l g : Nat) (hl : l < 4) (hg : g < 2 ^ (6 - 2 * l))
    (cur : List (Nat × Digest)) (hcur_len : cur.length ≤ 256)
    (hcur_lt : ∀ p ∈ cur, p.1 < 2 ^ (8 - 2 * l))
    (pos : Nat) (hpos : pos ≤ cur.length)
    (lowBase : Nat) (ls16 cs : List Digest) (lsIdx csIdx : Nat)
    (hlow_al : lowBase % 8 = 0) (hlow_lo : SCRATCH_SIB_LOW ≤ lowBase)
    (hlow_hi : lowBase + 32 * ls16.length ≤ SCRATCH_5BIT)
    (hcs_bd : cs.length < 64)
    (hls_le : lsIdx ≤ ls16.length) (hcs_le : csIdx ≤ cs.length)
    (hsib_avail : (group4Split g ((cur.drop pos).map Prod.fst)).1.length ≤
      if l = 0 then ls16.length - lsIdx else cs.length - csIdx)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 1046))
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 pos)
    (hx15 : state.getReg .x15 = BitVec.ofNat 64 (4 * g))
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 0)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 l)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 (lowBase + 32 * lsIdx))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * csIdx))
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 cur.length)
    (hidx : ∀ i (hi : i < cur.length), pos ≤ i →
      state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 cur[i].1)
    (hval : ∀ i (hi : i < cur.length), pos ≤ i →
      readBuffer state (SCRATCH_VAL + 32 * i) 32 = cur[i].2)
    (hls : ∀ s (hs : s < ls16.length), readBuffer state (lowBase + 32 * s) 32 = ls16[s])
    (hcs : ∀ s (hs : s < cs.length), readBuffer state (SCRATCH_SIB_CAP + 32 * s) 32 = cs[s])
    {comp : OracleComp World Bool}
    (hcont : ∀ (pos' lsIdx' csIdx' : Nat) (s' : MachineState),
      let sibs := if l = 0 then ls16 else cs
      let sidx := if l = 0 then lsIdx else csIdx
      let sp := group4SplitVal g (cur.drop pos) (sibs.drop sidx)
      pos ≤ pos' ∧ pos' ≤ cur.length ∧ sp.2.1 = cur.drop pos' ∧
      lsIdx ≤ lsIdx' ∧ lsIdx' ≤ ls16.length ∧
      csIdx ≤ csIdx' ∧ csIdx' ≤ cs.length ∧
      (if l = 0 then ls16.drop lsIdx' else cs.drop csIdx') = sp.2.2 ∧
      (if l = 0 then csIdx' = csIdx else lsIdx' = lsIdx) ∧
      (if l = 0 then lsIdx' - lsIdx else csIdx' - csIdx) = (group4Split g ((cur.drop pos).map Prod.fst)).1.length ∧
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 1075) ∧
      s'.getReg .x8 = BitVec.ofNat 64 pos' ∧
      s'.getReg .x24 = BitVec.ofNat 64 (lowBase + 32 * lsIdx') ∧
      s'.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * csIdx') ∧
      (∀ r, r ∉ [.x6, .x7, .x8, .x11, .x14, .x16, .x17, .x24, .x25] → s'.getReg r = state.getReg r) ∧
      (∀ k < 4, s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + k))) = wordOf256 sp.1.1 k) ∧
      (∀ k < 4, s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * (13 + k))) = wordOf256 sp.1.2.1 k) ∧
      (∀ k < 4, s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * (17 + k))) = wordOf256 sp.1.2.2.1 k) ∧
      (∀ k < 4, s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * (21 + k))) = wordOf256 sp.1.2.2.2 k) ∧
      (∀ a, (∀ k < 16, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + k))) → s'.getMem a = state.getMem a) →
      CheckReach b s' comp c) :
    CheckReach (92 + b) state comp c := by
  have hM := ck_mem_eq
  have hIO : SCRATCH_IO = 0x400000000 := rfl
  have hSI : SCRATCH_IDX = 0x400001000 := rfl
  have hSV : SCRATCH_VAL = 0x410000000 := rfl
  have hSL : SCRATCH_SIB_LOW = 0x440000000 := rfl
  have hS5 : SCRATCH_5BIT = 0x460000000 := rfl
  have hSC : SCRATCH_SIB_CAP = 0x470000000 := rfl
  -- Unfold `group4Split` availability into the 4 slots
  unfold group4Split at hsib_avail; dsimp only at hsib_avail
  simp only [List.length_append] at hsib_avail
  have hsib_step : ∀ (x : Nat) (p : Nat) (sb : List Digest) (si si' : Nat),
      si ≤ si' → si' ≤ sb.length →
      (slot4Consume x ((cur.drop p).map Prod.fst)).1.length ≤ sb.length - si →
      sb.drop si' = (slot4ConsumeVal x (cur.drop p) (sb.drop si)).2.2 →
      si' - si = (slot4Consume x ((cur.drop p).map Prod.fst)).1.length := by
    intro x p sb si si' h1 h2 h3 h4
    have hlen := congrArg List.length h4
    simp only [List.length_drop] at hlen
    cases hdp : cur.drop p with
    | nil =>
      rw [hdp] at h3 h4 hlen
      simp only [List.map_nil, slot4Consume, List.length_singleton] at h3 ⊢
      rw [List.drop_eq_getElem_cons (by omega : si < sb.length)] at hlen
      simp only [slot4ConsumeVal, List.length_drop] at hlen; omega
    | cons hd tl =>
      rcases hd with ⟨a, v⟩
      rw [hdp] at h3 h4 hlen
      simp only [List.map_cons, slot4Consume, slot4ConsumeVal] at h3 hlen ⊢
      by_cases ha : a = x
      · simp only [ha, ↓reduceIte, List.length_drop, List.length_nil] at hlen ⊢; omega
      · simp only [ha, ↓reduceIte, List.length_singleton] at h3 ⊢
        rw [List.drop_eq_getElem_cons (by omega : si < sb.length)] at hlen
        simp only [ha, ↓reduceIte, List.length_drop] at hlen; omega
  have hdrop_map : ∀ p : Nat, (cur.drop p).map Prod.fst = (cur.map Prod.fst).drop p := fun p => List.map_drop
  have hlift : ∀ (st : MachineState),
      (∀ a, (∀ k < 16, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + k))) → st.getMem a = state.getMem a) →
      (∀ i (hi : i < cur.length), pos ≤ i → st.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 cur[i].1) ∧
      (∀ i (hi : i < cur.length), pos ≤ i → readBuffer st (SCRATCH_VAL + 32 * i) 32 = cur[i].2) ∧
      (∀ s (hs : s < ls16.length), readBuffer st (lowBase + 32 * s) 32 = ls16[s]) ∧
      (∀ s (hs : s < cs.length), readBuffer st (SCRATCH_SIB_CAP + 32 * s) 32 = cs[s]) := by
    intro st hm
    refine ⟨fun i hi hpi => (hm _ (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega))).trans (hidx i hi hpi),
      fun i hi hpi => (read_digest_congr st state _ (by omega) (fun w hw => hm _ (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega)))).trans (hval i hi hpi),
      fun s hs => (read_digest_congr st state _ (by omega) (fun w hw => hm _ (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega)))).trans (hls s hs),
      fun s hs => (read_digest_congr st state _ (by omega) (fun w hw => hm _ (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega)))).trans (hcs s hs)⟩
  set sibs := if l = 0 then ls16 else cs
  set sidx0 := if l = 0 then lsIdx else csIdx
  rw [show 92 + b = 23 + (23 + (23 + (23 + b))) by omega]
  -- Slot j = 0
  apply ck_ch_slot_step l g 0 hl hg (by decide) cur hcur_len hcur_lt pos hpos lowBase ls16 cs lsIdx csIdx
    hlow_al hlow_lo hlow_hi hcs_bd hls_le hcs_le (by simp only [Nat.add_zero]; omega)
    state hpc hx8 hx15 hx16 hx19 hx20 hx21 hx23 hx24 hx25 hx27 hidx hval hls hcs
  intro p0 l0 c0 s0; dsimp only; rintro ⟨hp0_1, hp0_2, hr0, hl0_1, hl0_2, hc0_1, hc0_2, hsib0, hoth0, h0_pc, h0_8, h0_16, h0_24, h0_25, h0_reg, h0_io, h0_out⟩
  have h0_diff : (if l = 0 then l0 - lsIdx else c0 - csIdx) = (slot4Consume (4 * g) ((cur.drop pos).map Prod.fst)).1.length := by
    by_cases hzl : l = 0
    · simp only [hzl, ↓reduceIte] at hsib0 hsib_avail ⊢
      exact hsib_step (4 * g) pos ls16 lsIdx l0 hl0_1 hl0_2 (by omega) (by simpa only [Nat.add_zero] using hsib0)
    · simp only [hzl, ↓reduceIte] at hsib0 hsib_avail ⊢
      exact hsib_step (4 * g) pos cs csIdx c0 hc0_1 hc0_2 (by omega) (by simpa only [Nat.add_zero] using hsib0)
  have h0_rem : (slot4Consume (4 * g) ((cur.drop pos).map Prod.fst)).2 = (cur.drop p0).map Prod.fst := by
    rw [← hr0]; exact (ch_slot4ConsumeVal_fst_map (4 * g) (cur.drop pos) (sibs.drop sidx0)).symm
  have h0_out16 : ∀ a, (∀ k < 16, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + k))) → s0.getMem a = state.getMem a :=
    fun a ha => h0_out a (fun k hk => ha k (by omega))
  have h0_m := hlift s0 h0_out16
  -- Slot j = 1
  apply ck_ch_slot_step l g 1 hl hg (by decide) cur hcur_len hcur_lt p0 hp0_2 lowBase ls16 cs l0 c0
    hlow_al hlow_lo hlow_hi hcs_bd hl0_2 hc0_2 (by rw [← h0_rem]; by_cases hzl : l = 0 <;> simp only [hzl, ↓reduceIte] at h0_diff hsib_avail ⊢ <;> omega)
    s0 h0_pc h0_8 ((h0_reg .x15 (by decide)).trans hx15) h0_16
    ((h0_reg .x19 (by decide)).trans hx19) ((h0_reg .x20 (by decide)).trans hx20)
    ((h0_reg .x21 (by decide)).trans hx21) ((h0_reg .x23 (by decide)).trans hx23)
    h0_24 h0_25 ((h0_reg .x27 (by decide)).trans hx27)
    (fun i hi hpi => h0_m.1 i hi (by omega)) (fun i hi hpi => h0_m.2.1 i hi (by omega)) h0_m.2.2.1 h0_m.2.2.2
  intro p1 l1 c1 s1; dsimp only; rintro ⟨hp1_1, hp1_2, hr1, hl1_1, hl1_2, hc1_1, hc1_2, hsib1, hoth1, h1_pc, h1_8, h1_16, h1_24, h1_25, h1_reg, h1_io, h1_out⟩
  have h1_diff : (if l = 0 then l1 - l0 else c1 - c0) = (slot4Consume (4 * g + 1) ((cur.drop p0).map Prod.fst)).1.length := by
    by_cases hzl : l = 0
    · simp only [hzl, ↓reduceIte] at hsib1 h0_diff hsib_avail ⊢
      exact hsib_step (4 * g + 1) p0 ls16 l0 l1 hl1_1 hl1_2 (by rw [← h0_rem]; omega) hsib1
    · simp only [hzl, ↓reduceIte] at hsib1 h0_diff hsib_avail ⊢
      exact hsib_step (4 * g + 1) p0 cs c0 c1 hc1_1 hc1_2 (by rw [← h0_rem]; omega) hsib1
  have h1_rem : (slot4Consume (4 * g + 1) ((cur.drop p0).map Prod.fst)).2 = (cur.drop p1).map Prod.fst := by
    rw [← hr1]; exact (ch_slot4ConsumeVal_fst_map (4 * g + 1) (cur.drop p0) _).symm
  have h1_reg0 : ∀ r, r ∉ [.x6, .x7, .x8, .x11, .x14, .x16, .x17, .x24, .x25] → s1.getReg r = state.getReg r :=
    fun r hr => (h1_reg r hr).trans (h0_reg r hr)
  have h1_out16 : ∀ a, (∀ k < 16, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + k))) → s1.getMem a = state.getMem a :=
    fun a ha => (h1_out a (fun k hk => by simpa only [show 9 + 4 * 1 + k = 9 + (4 + k) by omega] using ha (4 + k) (by omega))).trans (h0_out16 a ha)
  have h1_m := hlift s1 h1_out16
  -- Slot j = 2
  apply ck_ch_slot_step l g 2 hl hg (by decide) cur hcur_len hcur_lt p1 hp1_2 lowBase ls16 cs l1 c1
    hlow_al hlow_lo hlow_hi hcs_bd hl1_2 hc1_2 (by rw [← h1_rem]; by_cases hzl : l = 0 <;> simp only [hzl, ↓reduceIte] at h0_diff h1_diff hsib_avail ⊢ <;> rw [h0_rem] at hsib_avail <;> omega)
    s1 h1_pc h1_8 ((h1_reg0 .x15 (by decide)).trans hx15) h1_16
    ((h1_reg0 .x19 (by decide)).trans hx19) ((h1_reg0 .x20 (by decide)).trans hx20)
    ((h1_reg0 .x21 (by decide)).trans hx21) ((h1_reg0 .x23 (by decide)).trans hx23)
    h1_24 h1_25 ((h1_reg0 .x27 (by decide)).trans hx27)
    (fun i hi hpi => h1_m.1 i hi (by omega)) (fun i hi hpi => h1_m.2.1 i hi (by omega)) h1_m.2.2.1 h1_m.2.2.2
  intro p2 l2 c2 s2; dsimp only; rintro ⟨hp2_1, hp2_2, hr2, hl2_1, hl2_2, hc2_1, hc2_2, hsib2, hoth2, h2_pc, h2_8, h2_16, h2_24, h2_25, h2_reg, h2_io, h2_out⟩
  have h2_diff : (if l = 0 then l2 - l1 else c2 - c1) = (slot4Consume (4 * g + 2) ((cur.drop p1).map Prod.fst)).1.length := by
    by_cases hzl : l = 0
    · simp only [hzl, ↓reduceIte] at hsib2 h0_diff h1_diff hsib_avail ⊢
      exact hsib_step (4 * g + 2) p1 ls16 l1 l2 hl2_1 hl2_2 (by rw [← h1_rem, h0_rem] at *; omega) hsib2
    · simp only [hzl, ↓reduceIte] at hsib2 h0_diff h1_diff hsib_avail ⊢
      exact hsib_step (4 * g + 2) p1 cs c1 c2 hc2_1 hc2_2 (by rw [← h1_rem, h0_rem] at *; omega) hsib2
  have h2_rem : (slot4Consume (4 * g + 2) ((cur.drop p1).map Prod.fst)).2 = (cur.drop p2).map Prod.fst := by
    rw [← hr2]; exact (ch_slot4ConsumeVal_fst_map (4 * g + 2) (cur.drop p1) _).symm
  have h2_reg0 : ∀ r, r ∉ [.x6, .x7, .x8, .x11, .x14, .x16, .x17, .x24, .x25] → s2.getReg r = state.getReg r :=
    fun r hr => (h2_reg r hr).trans (h1_reg0 r hr)
  have h2_out16 : ∀ a, (∀ k < 16, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + k))) → s2.getMem a = state.getMem a :=
    fun a ha => (h2_out a (fun k hk => by simpa only [show 9 + 4 * 2 + k = 9 + (8 + k) by omega] using ha (8 + k) (by omega))).trans (h1_out16 a ha)
  have h2_m := hlift s2 h2_out16
  -- Slot j = 3
  apply ck_ch_slot_step l g 3 hl hg (by decide) cur hcur_len hcur_lt p2 hp2_2 lowBase ls16 cs l2 c2
    hlow_al hlow_lo hlow_hi hcs_bd hl2_2 hc2_2 (by rw [← h2_rem]; by_cases hzl : l = 0 <;> simp only [hzl, ↓reduceIte] at h0_diff h1_diff h2_diff hsib_avail ⊢ <;> rw [h0_rem, h1_rem] at hsib_avail <;> omega)
    s2 h2_pc h2_8 ((h2_reg0 .x15 (by decide)).trans hx15) h2_16
    ((h2_reg0 .x19 (by decide)).trans hx19) ((h2_reg0 .x20 (by decide)).trans hx20)
    ((h2_reg0 .x21 (by decide)).trans hx21) ((h2_reg0 .x23 (by decide)).trans hx23)
    h2_24 h2_25 ((h2_reg0 .x27 (by decide)).trans hx27)
    (fun i hi hpi => h2_m.1 i hi (by omega)) (fun i hi hpi => h2_m.2.1 i hi (by omega)) h2_m.2.2.1 h2_m.2.2.2
  intro p3 l3 c3 s3; dsimp only; rintro ⟨hp3_1, hp3_2, hr3, hl3_1, hl3_2, hc3_1, hc3_2, hsib3, hoth3, h3_pc, h3_8, _h3_16, h3_24, h3_25, h3_reg, h3_io, h3_out⟩
  have h3_diff : (if l = 0 then l3 - l2 else c3 - c2) = (slot4Consume (4 * g + 3) ((cur.drop p2).map Prod.fst)).1.length := by
    by_cases hzl : l = 0
    · simp only [hzl, ↓reduceIte] at hsib3 h0_diff h1_diff h2_diff hsib_avail ⊢
      exact hsib_step (4 * g + 3) p2 ls16 l2 l3 hl3_1 hl3_2 (by rw [← h2_rem, h0_rem, h1_rem] at *; omega) hsib3
    · simp only [hzl, ↓reduceIte] at hsib3 h0_diff h1_diff h2_diff hsib_avail ⊢
      exact hsib_step (4 * g + 3) p2 cs c2 c3 hc3_1 hc3_2 (by rw [← h2_rem, h0_rem, h1_rem] at *; omega) hsib3
  have hs0_eq : (if l = 0 then ls16.drop l0 else cs.drop c0) = (if l = 0 then ls16 else cs).drop (if l = 0 then l0 else c0) := by split_ifs <;> rfl
  have hs1_eq : (if l = 0 then ls16.drop l1 else cs.drop c1) = (if l = 0 then ls16 else cs).drop (if l = 0 then l1 else c1) := by split_ifs <;> rfl
  have hs2_eq : (if l = 0 then ls16.drop l2 else cs.drop c2) = (if l = 0 then ls16 else cs).drop (if l = 0 then l2 else c2) := by split_ifs <;> rfl
  have hsp_eq : group4SplitVal g (cur.drop pos) (sibs.drop sidx0) =
      (((slot4ConsumeVal (4 * g) (cur.drop pos) (sibs.drop sidx0)).1,
        (slot4ConsumeVal (4 * g + 1) (cur.drop p0) (sibs.drop (if l = 0 then l0 else c0))).1,
        (slot4ConsumeVal (4 * g + 2) (cur.drop p1) (sibs.drop (if l = 0 then l1 else c1))).1,
        (slot4ConsumeVal (4 * g + 3) (cur.drop p2) (sibs.drop (if l = 0 then l2 else c2))).1),
       (slot4ConsumeVal (4 * g + 3) (cur.drop p2) (sibs.drop (if l = 0 then l2 else c2))).2.1,
       (slot4ConsumeVal (4 * g + 3) (cur.drop p2) (sibs.drop (if l = 0 then l2 else c2))).2.2) := by
    unfold group4SplitVal; dsimp only
    have hr0' : (slot4ConsumeVal (4 * g) (cur.drop pos) (sibs.drop sidx0)).2.1 = cur.drop p0 := by simpa only [Nat.add_zero] using hr0
    have hsib0' : (slot4ConsumeVal (4 * g) (cur.drop pos) (sibs.drop sidx0)).2.2 = sibs.drop (if l = 0 then l0 else c0) := by
      have h0s : (if l = 0 then ls16.drop l0 else cs.drop c0) = (slot4ConsumeVal (4 * g) (cur.drop pos) (sibs.drop sidx0)).2.2 := by
        simpa only [Nat.add_zero] using hsib0
      rw [← hs0_eq]; exact h0s.symm
    rw [hr0', hsib0']
    have hsib1' : (slot4ConsumeVal (4 * g + 1) (cur.drop p0) (sibs.drop (if l = 0 then l0 else c0))).2.2 = sibs.drop (if l = 0 then l1 else c1) := by
      rw [← hs1_eq]; exact hsib1.symm
    rw [hr1, hsib1']
    have hsib2' : (slot4ConsumeVal (4 * g + 2) (cur.drop p1) (sibs.drop (if l = 0 then l1 else c1))).2.2 = sibs.drop (if l = 0 then l2 else c2) := by
      rw [← hs2_eq]; exact hsib2.symm
    rw [hr2, hsib2']
  apply hcont p3 l3 c3 s3
  rw [hsp_eq]
  refine ⟨by omega, hp3_2, hr3, by omega, hl3_2, by omega, hc3_2, hsib3,
    by by_cases hzl : l = 0 <;> simp only [hzl, ↓reduceIte] at hoth0 hoth1 hoth2 hoth3 ⊢ <;> omega,
    ?_, h3_pc, h3_8, h3_24, h3_25, fun r hr => (h3_reg r hr).trans (h2_reg0 r hr), ?_, ?_, ?_, ?_, ?_⟩
  · unfold group4Split; dsimp only; simp only [List.length_append]
    rw [h0_rem, h1_rem, h2_rem]
    by_cases hzl : l = 0 <;> simp only [hzl, ↓reduceIte] at h0_diff h1_diff h2_diff h3_diff ⊢ <;> omega
  · intro k hk
    rw [h3_out _ (fun k' hk' => ck_bv64_ne (by omega) (by omega) (by omega)),
        h2_out _ (fun k' hk' => ck_bv64_ne (by omega) (by omega) (by omega)),
        h1_out _ (fun k' hk' => ck_bv64_ne (by omega) (by omega) (by omega))]
    simpa only [Nat.mul_zero, Nat.add_zero] using h0_io k hk
  · intro k hk
    rw [h3_out _ (fun k' hk' => ck_bv64_ne (by omega) (by omega) (by omega)),
        h2_out _ (fun k' hk' => ck_bv64_ne (by omega) (by omega) (by omega))]
    simpa only [show 9 + 4 * 1 + k = 13 + k by omega] using h1_io k hk
  · intro k hk
    rw [h3_out _ (fun k' hk' => ck_bv64_ne (by omega) (by omega) (by omega))]
    simpa only [show 9 + 4 * 2 + k = 17 + k by omega] using h2_io k hk
  · intro k hk
    simpa only [show 9 + 4 * 3 + k = 21 + k by omega] using h3_io k hk
  · intro a ha
    exact (h3_out a (fun k hk => by simpa only [show 9 + 4 * 3 + k = 9 + (12 + k) by omega] using ha (12 + k) (by omega))).trans (h2_out16 a ha)

/-! ### 4. Group Header (`1030..1045`) and Writeback (`1081..1095`) Specs -/

private theorem ck_ch_grp_init (state : MachineState) (l pos u : Nat)
    (hpos : pos < 256) (hu : u < 256)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 pos)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 l)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hidx_pos : state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * pos)) = BitVec.ofNat 64 u) :
    let s1 := ckb_1030_1041.foldl execInstrBr state
    let s2 := ckb_1042_1045.foldl execInstrBr s1
    (∀ (i : Nat) (hi : i < ckb_1030_1041.length),
      memoryArgumentsValid ((ckb_1030_1041.take i).foldl execInstrBr state) ckb_1030_1041[i] = true) ∧
    (∀ (i : Nat) (hi : i < ckb_1042_1045.length),
      memoryArgumentsValid ((ckb_1042_1045.take i).foldl execInstrBr s1) ckb_1042_1045[i] = true) ∧
    s2.getReg .x18 = BitVec.ofNat 64 (u / 4) ∧
    s2.getReg .x15 = BitVec.ofNat 64 (4 * (u / 4)) ∧
    s2.getReg .x16 = BitVec.ofNat 64 0 ∧
    (∀ r, r ∉ [.x6, .x12, .x15, .x16, .x18] → s2.getReg r = state.getReg r) ∧
    (∀ j < 8, s2.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) ∧
    s2.getMem (BitVec.ofNat 64 (SCRATCH_IO + 64)) = BitVec.ofNat 64 (0x10 + l) ∧
    (∀ a, (∀ j < 9, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → s2.getMem a = state.getMem a) := by
  have hM := ck_mem_eq
  have hIO : SCRATCH_IO = 0x400000000 := rfl
  have hSI : SCRATCH_IDX = 0x400001000 := rfl
  let bLd : List Instr := [.SLLI .x6 .x8 0x3#6, .ADD .x6 .x19 .x6, .LD .x12 .x6 0x0#12, .SRLI .x18 .x12 0x2#6, .SLLI .x15 .x18 0x2#6]
  let bZ7 : List Instr := ([0, 8, 16, 24, 32, 40, 48].map fun k => Instr.SD .x21 .x0 (BitVec.ofNat 12 k))
  have hsp1 : ckb_1030_1041 = bLd ++ bZ7 := rfl
  let sL := bLd.foldl execInstrBr state
  let s1 := ckb_1030_1041.foldl execInstrBr state
  let s2 := ckb_1042_1045.foldl execInstrBr s1
  have hs1_eq : s1 = bZ7.foldl execInstrBr sL := by simp only [s1, sL, hsp1, List.foldl_append]
  have hL_mem : ∀ a, sL.getMem a = state.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] bLd state a (by decide) (by simp)
  have hL_reg : ∀ r, r ∉ [.x6, .x12, .x15, .x18] → sL.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved bLd state r (reg_not_in_block bLd [.x6, .x12, .x15, .x18] (by decide) r hr)
  have hL_x18 : sL.getReg .x18 = BitVec.ofNat 64 (u / 4) := by
    simp only [sL, bLd, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx8, hx19, show (0x3#6).toNat = 3 from rfl, show (0x2#6).toNat = 2 from rfl,
      ck_ofNat_shl, ck_ofNat_add, show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
    rw [show SCRATCH_IDX + pos * 2 ^ 3 = SCRATCH_IDX + 8 * pos by omega, hidx_pos, ck_ofNat_shr u 2 (by omega)]; rfl
  have hL_x15 : sL.getReg .x15 = BitVec.ofNat 64 (4 * (u / 4)) := by
    have hx12 : (bLd.take 3 |>.foldl execInstrBr state).getReg .x12 = BitVec.ofNat 64 u := by
      simp only [bLd, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
        setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx8, hx19, show (0x3#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
        show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
      rw [show SCRATCH_IDX + pos * 2 ^ 3 = SCRATCH_IDX + 8 * pos by omega]; exact hidx_pos
    simp only [sL, bLd, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx8, hx19, show (0x3#6).toNat = 3 from rfl, show (0x2#6).toNat = 2 from rfl,
      ck_ofNat_shl, ck_ofNat_add, show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
    rw [show SCRATCH_IDX + pos * 2 ^ 3 = SCRATCH_IDX + 8 * pos by omega, hidx_pos,
        ck_ofNat_shr u 2 (by omega), ck_ofNat_shl]; congr 1; omega
  have hZ_step : ∀ (offs : List Nat) (st : MachineState),
      st.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO → (∀ o ∈ offs, o < 64) →
      (∀ r, ((offs.map fun k => Instr.SD .x21 .x0 (BitVec.ofNat 12 k)).foldl execInstrBr st).getReg r = st.getReg r) ∧
      (∀ o ∈ offs, ((offs.map fun k => Instr.SD .x21 .x0 (BitVec.ofNat 12 k)).foldl execInstrBr st).getMem (BitVec.ofNat 64 (SCRATCH_IO + o)) = 0#64) ∧
      (∀ a, (∀ o ∈ offs, a ≠ BitVec.ofNat 64 (SCRATCH_IO + o)) →
        ((offs.map fun k => Instr.SD .x21 .x0 (BitVec.ofNat 12 k)).foldl execInstrBr st).getMem a = st.getMem a) := by
    intro offs
    induction offs with
    | nil => intro st _ _; exact ⟨fun _ => rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
    | cons o rest ih =>
      intro st h21 hlt
      simp only [List.map_cons, List.foldl_cons]
      have ho : o < 64 := hlt o (by simp)
      have hse : signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 o := by
        rw [signExtend12_of_lt_2048 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      let st1 := execInstrBr st (.SD .x21 .x0 (BitVec.ofNat 12 o))
      have h1_reg : ∀ r, st1.getReg r = st.getReg r := fun r => by simp only [st1, execInstrBr, MachineState.getReg_setPC, setMem_getReg]
      have h1_eq : st1.getMem (BitVec.ofNat 64 (SCRATCH_IO + o)) = 0#64 := by
        simp only [st1, execInstrBr, setPC_getMem, getReg_x0, h21, hse, ck_ofNat_add, MachineState.getMem_setMem_eq]
      have h1_ne : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + o) → st1.getMem a = st.getMem a := fun a ha => by
        simp only [st1, execInstrBr, setPC_getMem, h21, hse, ck_ofNat_add]; exact MachineState.getMem_setMem_ne ha
      obtain ⟨ih_r, ih_m, ih_o⟩ := ih st1 ((h1_reg .x21).trans h21) (fun k hk => hlt k (by simp [hk]))
      refine ⟨fun r => (ih_r r).trans (h1_reg r), ?_, fun a ha => (ih_o a (fun k hk => ha k (by simp [hk]))).trans (h1_ne a (ha o (by simp)))⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hrest
      · by_cases hdup : ∃ k ∈ rest, BitVec.ofNat 64 (SCRATCH_IO + q) = BitVec.ofNat 64 (SCRATCH_IO + k)
        · obtain ⟨k, hk, heq⟩ := hdup; rw [heq]; exact ih_m k hk
        · exact (ih_o _ (fun k hk h => hdup ⟨k, hk, h⟩)).trans h1_eq
      · exact ih_m q hrest
  obtain ⟨hZ_r, hZ_m, hZ_o⟩ := hZ_step [0, 8, 16, 24, 32, 40, 48] sL ((hL_reg .x21 (by decide)).trans hx21) (by decide)
  have h1_x21 : s1.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := by rw [hs1_eq, hZ_r, hL_reg .x21 (by decide), hx21]
  have h1_x20 : s1.getReg .x20 = BitVec.ofNat 64 l := by rw [hs1_eq, hZ_r, hL_reg .x20 (by decide), hx20]
  have hval1 : ∀ (i : Nat) (hi : i < ckb_1030_1041.length),
      memoryArgumentsValid ((ckb_1030_1041.take i).foldl execInstrBr state) ckb_1030_1041[i] = true := by
    intro i hi
    have hx21_p : ∀ k, ((ckb_1030_1041.take k).foldl execInstrBr state).getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := fun k => by
      have hreg := reg_not_in_block ckb_1030_1041 [.x6, .x12, .x15, .x18] (by decide) .x21 (by decide)
      rw [foldl_execInstrBr_getReg_preserved _ state .x21
        (List.all_eq_true.mpr fun ins hins => List.all_eq_true.mp hreg ins (List.mem_of_mem_take hins)), hx21]
    simp only [ckb_1030_1041, List.length_cons, List.length_nil] at hi
    interval_cases i
    · rfl
    · rfl
    · simp only [List.take, List.foldl_cons, List.foldl_nil, ckb_1030_1041, List.getElem_cons_succ, List.getElem_cons_zero,
        memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx8, hx19, show (0x3#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
        show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · rfl
    · rfl
    all_goals (
      conv_lhs => arg 2; simp only [ckb_1030_1041, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx21_p,
        show signExtend12 0x0#12 = BitVec.ofNat 64 0 by decide,
        show signExtend12 0x8#12 = BitVec.ofNat 64 8 by decide,
        show signExtend12 0x10#12 = BitVec.ofNat 64 16 by decide,
        show signExtend12 0x18#12 = BitVec.ofNat 64 24 by decide,
        show signExtend12 0x20#12 = BitVec.ofNat 64 32 by decide,
        show signExtend12 0x28#12 = BitVec.ofNat 64 40 by decide,
        show signExtend12 0x30#12 = BitVec.ofNat 64 48 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega))
  have hval2 : ∀ (i : Nat) (hi : i < ckb_1042_1045.length),
      memoryArgumentsValid ((ckb_1042_1045.take i).foldl execInstrBr s1) ckb_1042_1045[i] = true := by
    intro i hi
    simp only [ckb_1042_1045, List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp only [List.take, List.foldl_nil, ckb_1042_1045, List.getElem_cons_zero, memoryArgumentsValid, memAccess,
        h1_x21, show signExtend12 0x38#12 = BitVec.ofNat 64 56 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · rfl
    · simp only [List.take, List.foldl_cons, List.foldl_nil, ckb_1042_1045, List.getElem_cons_succ, List.getElem_cons_zero,
        memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if,
        reduceCtorEq, ↓reduceIte, h1_x21, show signExtend12 0x40#12 = BitVec.ofNat 64 64 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · rfl
  have h2_mem : ∀ a, s2.getMem a = ((s1.setMem (BitVec.ofNat 64 (SCRATCH_IO + 56)) 0#64).setMem
      (BitVec.ofNat 64 (SCRATCH_IO + 64)) (BitVec.ofNat 64 (0x10 + l))).getMem a := by
    intro a
    simp only [s2, ckb_1042_1045, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem, setReg_getMem,
      MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      h1_x21, h1_x20, show signExtend12 0x38#12 = BitVec.ofNat 64 56 by decide,
      show signExtend12 0x40#12 = BitVec.ofNat 64 64 by decide,
      show signExtend12 0x10#12 = BitVec.ofNat 64 16 by decide, ck_ofNat_add,
      show l + 16 = 0x10 + l by omega]
    apply ck_setMem_getMem_congr; intro x
    simp only [setPC_getMem, setReg_getMem]
  have h2_reg : ∀ r, r ∉ [.x6, .x16] → s2.getReg r = s1.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_1042_1045 s1 r (reg_not_in_block ckb_1042_1045 [.x6, .x16] (by decide) r hr)
  refine ⟨hval1, hval2,
    (h2_reg .x18 (by decide)).trans (by rw [hs1_eq, hZ_r, hL_x18]),
    (h2_reg .x15 (by decide)).trans (by rw [hs1_eq, hZ_r, hL_x15]),
    by simp only [s2, ckb_1042_1045, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
         setMem_getReg, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide,
    fun r hr => (h2_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl <;> simp at hr)).trans
      (by rw [hs1_eq, hZ_r]; exact hL_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl <;> simp at hr)),
    ?_, by rw [h2_mem, MachineState.getMem_setMem_eq], ?_⟩
  · intro j hj
    rw [h2_mem, MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega))]
    by_cases hj7 : j = 7
    · subst hj7; exact MachineState.getMem_setMem_eq
    · have hj_lt7 : j < 7 := by omega
      rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)), hs1_eq]
      interval_cases j
      · exact hZ_m 0 (by decide)
      · exact hZ_m 8 (by decide)
      · exact hZ_m 16 (by decide)
      · exact hZ_m 24 (by decide)
      · exact hZ_m 32 (by decide)
      · exact hZ_m 40 (by decide)
      · exact hZ_m 48 (by decide)
  · intro a ha
    rw [h2_mem, MachineState.getMem_setMem_ne (ha 8 (by decide)),
        MachineState.getMem_setMem_ne (ha 7 (by decide)), hs1_eq]
    refine (hZ_o a ?_).trans (hL_mem a)
    intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha 0 (by decide)
    · exact ha 1 (by decide)
    · exact ha 2 (by decide)
    · exact ha 3 (by decide)
    · exact ha 4 (by decide)
    · exact ha 5 (by decide)
    · exact ha 6 (by decide)

private theorem ck_ch_writeback (state : MachineState) (nextLen g : Nat) (d : Digest)
    (hn : nextLen < 256)
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 nextLen)
    (hx18 : state.getReg .x18 = BitVec.ofNat 64 g)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL)
    (hio : ∀ k < 4, state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 d k) :
    let s1 := ckb_1081_1092.foldl execInstrBr state
    let s2 := ckb_1093_1094.foldl execInstrBr s1
    let s3 := execInstrBr s2 (.JAL .x0 0x1ffef8#21)
    (∀ (i : Nat) (hi : i < ckb_1081_1092.length),
      memoryArgumentsValid ((ckb_1081_1092.take i).foldl execInstrBr state) ckb_1081_1092[i] = true) ∧
    (∀ (i : Nat) (hi : i < ckb_1093_1094.length),
      memoryArgumentsValid ((ckb_1093_1094.take i).foldl execInstrBr s1) ckb_1093_1094[i] = true) ∧
    (state.pc = BitVec.ofNat 64 (0x1000 + 4 * 1081) →
      s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 1093) ∧
      s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 1095) ∧
      s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 1029)) ∧
    s3.getReg .x9 = BitVec.ofNat 64 (nextLen + 1) ∧
    (∀ r, r ∉ [.x6, .x7, .x9] → s3.getReg r = state.getReg r) ∧
    s3.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * nextLen)) = BitVec.ofNat 64 g ∧
    readBuffer s3 (SCRATCH_VAL + 32 * nextLen) 32 = d ∧
    (∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IDX + 8 * nextLen) →
      (∀ k < 4, a ≠ BitVec.ofNat 64 (SCRATCH_VAL + 32 * nextLen + 8 * k)) →
      s3.getMem a = state.getMem a) := by
  have hM := ck_mem_eq
  have hIO : SCRATCH_IO = 0x400000000 := rfl
  have hSI : SCRATCH_IDX = 0x400001000 := rfl
  have hSV : SCRATCH_VAL = 0x410000000 := rfl
  let bIdx : List Instr := [.SLLI .x6 .x9 0x3#6, .ADD .x6 .x19 .x6, .SD .x6 .x18 0x0#12, .SLLI .x6 .x9 0x5#6, .ADD .x7 .x23 .x6]
  let bCp4 : List Instr :=
    [.LD .x6 .x21 0x0#12, .SD .x7 .x6 0x0#12,
     .LD .x6 .x21 0x8#12, .SD .x7 .x6 0x8#12,
     .LD .x6 .x21 0x10#12, .SD .x7 .x6 0x10#12,
     .LD .x6 .x21 0x18#12, .SD .x7 .x6 0x18#12]
  have hsp : ckb_1081_1092 ++ ckb_1093_1094 = bIdx ++ bCp4 ++ [.ADDI .x9 .x9 0x1#12] := rfl
  let s1 := ckb_1081_1092.foldl execInstrBr state
  let s2 := ckb_1093_1094.foldl execInstrBr s1
  let s3 := execInstrBr s2 (.JAL .x0 0x1ffef8#21)
  let sI := bIdx.foldl execInstrBr state
  let sC := bCp4.foldl execInstrBr sI
  have hs2_eq : s2 = execInstrBr sC (.ADDI .x9 .x9 0x1#12) := by
    have h1 : s2 = (ckb_1081_1092 ++ ckb_1093_1094).foldl execInstrBr state := by simp [s2, s1, List.foldl_append]
    rw [h1, hsp, List.foldl_append, List.foldl_append]; rfl
  have hI_x7 : sI.getReg .x7 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * nextLen) := by
    simp only [sI, bIdx, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx9, hx23,
      show (0x5#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add]; congr 1; omega
  have hI_x21 : sI.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO :=
    (foldl_execInstrBr_getReg_preserved bIdx state .x21 (reg_not_in_block bIdx [.x6, .x7] (by decide) .x21 (by decide))).trans hx21
  have hI_x9 : sI.getReg .x9 = BitVec.ofNat 64 nextLen :=
    (foldl_execInstrBr_getReg_preserved bIdx state .x9 (reg_not_in_block bIdx [.x6, .x7] (by decide) .x9 (by decide))).trans hx9
  have hI_mem : ∀ a, sI.getMem a = (state.setMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * nextLen)) (BitVec.ofNat 64 g)).getMem a := by
    intro a
    simp only [sI, bIdx, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem, setReg_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx9, hx18, hx19, show (0x3#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
      show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
    rw [show SCRATCH_IDX + nextLen * 2 ^ 3 = SCRATCH_IDX + 8 * nextLen by omega]
    exact ck_setMem_getMem_congr (fun _ => by simp only [setPC_getMem, setReg_getMem]) _ _ a
  have hpair : ∀ (st : MachineState) (off : BitVec 12) (o : Nat) (v : Word),
      signExtend12 off = BitVec.ofNat 64 o →
      st.getReg .x7 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * nextLen) →
      st.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO →
      st.getMem (BitVec.ofNat 64 (SCRATCH_IO + o)) = v →
      let st' := execInstrBr (execInstrBr st (.LD .x6 .x21 off)) (.SD .x7 .x6 off)
      st'.getReg .x7 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * nextLen) ∧
      st'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      (∀ a, st'.getMem a = (st.setMem (BitVec.ofNat 64 (SCRATCH_VAL + 32 * nextLen + o)) v).getMem a) := by
    intro st off o v ho h7 h21 hv
    refine ⟨?_, ?_, fun a => ?_⟩
    · simp only [execInstrBr, MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h7]
    · simp only [execInstrBr, MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h21]
    · simp only [execInstrBr, setPC_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h7, h21, ho, ck_ofNat_add, hv]
      exact ck_setMem_getMem_congr (fun _ => by simp only [setPC_getMem, setReg_getMem]) _ _ a
  have hI_io : ∀ k < 4, sI.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 d k := fun k hk => by
    rw [hI_mem, MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega))]; exact hio k hk
  have hp0 := hpair sI 0x0#12 0 (wordOf256 d 0) (by decide) hI_x7 hI_x21 (by simpa using hI_io 0 (by decide))
  set w1 := execInstrBr (execInstrBr sI (.LD .x6 .x21 0x0#12)) (.SD .x7 .x6 0x0#12)
  have hp1 := hpair w1 0x8#12 8 (wordOf256 d 1) (by decide) hp0.1 hp0.2.1 (by
    rw [hp0.2.2, MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega))]; exact hI_io 1 (by decide))
  set w2 := execInstrBr (execInstrBr w1 (.LD .x6 .x21 0x8#12)) (.SD .x7 .x6 0x8#12)
  have hp2 := hpair w2 0x10#12 16 (wordOf256 d 2) (by decide) hp1.1 hp1.2.1 (by
    rw [hp1.2.2, MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
        hp0.2.2, MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega))]; exact hI_io 2 (by decide))
  set w3 := execInstrBr (execInstrBr w2 (.LD .x6 .x21 0x10#12)) (.SD .x7 .x6 0x10#12)
  have hp3 := hpair w3 0x18#12 24 (wordOf256 d 3) (by decide) hp2.1 hp2.2.1 (by
    rw [hp2.2.2, MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
        hp1.2.2, MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
        hp0.2.2, MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega))]; exact hI_io 3 (by decide))
  have hs3_mem : ∀ a, s3.getMem a = (((((state.setMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * nextLen)) (BitVec.ofNat 64 g)).setMem
      (BitVec.ofNat 64 (SCRATCH_VAL + 32 * nextLen + 0)) (wordOf256 d 0)).setMem
      (BitVec.ofNat 64 (SCRATCH_VAL + 32 * nextLen + 8)) (wordOf256 d 1)).setMem
      (BitVec.ofNat 64 (SCRATCH_VAL + 32 * nextLen + 16)) (wordOf256 d 2)).setMem
      (BitVec.ofNat 64 (SCRATCH_VAL + 32 * nextLen + 24)) (wordOf256 d 3)).getMem a := by
    intro a
    rw [show s3.getMem a = s2.getMem a from getMem_execInstrBr_of_no_write s2 _ a rfl,
        hs2_eq, show (execInstrBr sC (.ADDI .x9 .x9 0x1#12)).getMem a = sC.getMem a from getMem_execInstrBr_of_no_write sC _ a rfl]
    change (execInstrBr (execInstrBr w3 (.LD .x6 .x21 0x18#12)) (.SD .x7 .x6 0x18#12)).getMem a = _
    rw [hp3.2.2]; apply ck_setMem_getMem_congr; intro x1
    rw [hp2.2.2]; apply ck_setMem_getMem_congr; intro x2
    rw [hp1.2.2]; apply ck_setMem_getMem_congr; intro x3
    rw [hp0.2.2]; exact ck_setMem_getMem_congr hI_mem _ _ x3
  have hval1 : ∀ (i : Nat) (hi : i < ckb_1081_1092.length),
      memoryArgumentsValid ((ckb_1081_1092.take i).foldl execInstrBr state) ckb_1081_1092[i] = true := by
    intro i hi
    have hx21_p : ∀ k, ((ckb_1081_1092.take k).foldl execInstrBr state).getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := fun k => by
      have hreg := reg_not_in_block ckb_1081_1092 [.x6, .x7] (by decide) .x21 (by decide)
      rw [foldl_execInstrBr_getReg_preserved _ state .x21
        (List.all_eq_true.mpr fun ins hins => List.all_eq_true.mp hreg ins (List.mem_of_mem_take hins)), hx21]
    have hx7_p : ∀ k, 5 ≤ k → ((ckb_1081_1092.take k).foldl execInstrBr state).getReg .x7 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * nextLen) := fun k hk => by
      have htk : ckb_1081_1092.take k = bIdx ++ (bCp4.take 7).take (k - 5) := by
        rw [show ckb_1081_1092 = bIdx ++ bCp4.take 7 from rfl, List.take_append,
            List.take_of_length_le (show bIdx.length ≤ k by change 5 ≤ k; exact hk)]; rfl
      rw [htk, List.foldl_append]
      have hreg := reg_not_in_block (bCp4.take 7) [.x6] (by decide) .x7 (by decide)
      rw [foldl_execInstrBr_getReg_preserved _ sI .x7
        (List.all_eq_true.mpr fun ins hins => List.all_eq_true.mp hreg ins (List.mem_of_mem_take hins)), hI_x7]
    simp only [ckb_1081_1092, List.length_cons, List.length_nil] at hi
    interval_cases i
    · rfl
    · rfl
    · simp only [List.take, List.foldl_cons, List.foldl_nil, ckb_1081_1092, List.getElem_cons_succ, List.getElem_cons_zero,
        memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx9, hx19, show (0x3#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
        show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · rfl
    · rfl
    · conv_lhs => arg 2; simp only [ckb_1081_1092, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx21_p, show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · conv_lhs => arg 2; simp only [ckb_1081_1092, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx7_p 6 (by decide), show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · conv_lhs => arg 2; simp only [ckb_1081_1092, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx21_p, show signExtend12 0x8#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · conv_lhs => arg 2; simp only [ckb_1081_1092, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx7_p 8 (by decide), show signExtend12 0x8#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · conv_lhs => arg 2; simp only [ckb_1081_1092, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx21_p, show signExtend12 0x10#12 = BitVec.ofNat 64 16 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · conv_lhs => arg 2; simp only [ckb_1081_1092, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx7_p 10 (by decide), show signExtend12 0x10#12 = BitVec.ofNat 64 16 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · conv_lhs => arg 2; simp only [ckb_1081_1092, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx21_p, show signExtend12 0x18#12 = BitVec.ofNat 64 24 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
  have h1_x7 : s1.getReg .x7 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * nextLen) := by
    have heq : s1 = (bIdx ++ bCp4.take 7).foldl execInstrBr state := rfl
    rw [heq, List.foldl_append]
    exact (foldl_execInstrBr_getReg_preserved (bCp4.take 7) sI .x7 (reg_not_in_block (bCp4.take 7) [.x6] (by decide) .x7 (by decide))).trans hI_x7
  have hval2 : ∀ (i : Nat) (hi : i < ckb_1093_1094.length),
      memoryArgumentsValid ((ckb_1093_1094.take i).foldl execInstrBr s1) ckb_1093_1094[i] = true := by
    intro i hi; simp only [ckb_1093_1094, List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp only [List.take, List.foldl_nil, ckb_1093_1094, List.getElem_cons_zero, memoryArgumentsValid, memAccess,
        h1_x7, show signExtend12 0x18#12 = BitVec.ofNat 64 24 by decide, ck_ofNat_add]
      exact ck_accessValid_8 _ (by omega) (by omega)
    · rfl
  have hC_x9 : sC.getReg .x9 = BitVec.ofNat 64 nextLen :=
    (foldl_execInstrBr_getReg_preserved bCp4 sI .x9 (reg_not_in_block bCp4 [.x6] (by decide) .x9 (by decide))).trans hI_x9
  refine ⟨hval1, hval2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpc
    have h1pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 1093) := by
      rw [pc_foldl_linear ckb_1081_1092 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
    have h2pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 1095) := by
      rw [pc_foldl_linear ckb_1093_1094 s1 (by decide), h1pc, ← BitVec.ofNat_add]; rfl
    refine ⟨h1pc, h2pc, ?_⟩
    change (execInstrBr s2 (.JAL .x0 0x1ffef8#21)).pc = _
    simp only [execInstrBr, setPC_pc, h2pc, ch_se21_neg264]
    exact (ch_add_neg (0x1000 + 4 * 1095) 264 (by omega) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
  · rw [ck_getReg_jal_x0]; change s2.getReg .x9 = _; rw [hs2_eq]
    simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hC_x9,
      show signExtend12 0x1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
  · intro r hr
    rw [ck_getReg_jal_x0, foldl_execInstrBr_getReg_preserved ckb_1093_1094 s1 r
      (reg_not_in_block ckb_1093_1094 [.x9] (by decide) r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; subst h; simp at hr))]
    exact foldl_execInstrBr_getReg_preserved ckb_1081_1092 state r
      (reg_not_in_block ckb_1081_1092 [.x6, .x7] (by decide) r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl <;> simp at hr))
  · rw [hs3_mem, MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_eq]
  · apply ch_readBuffer_32_from_words s3 (SCRATCH_VAL + 32 * nextLen) d (by omega)
    intro k hk; rw [hs3_mem]; interval_cases k
    · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
          MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
          MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
          MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
          MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
          MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
          MachineState.getMem_setMem_eq]
    · exact MachineState.getMem_setMem_eq
  · intro a hneI hneV
    rw [hs3_mem, MachineState.getMem_setMem_ne (hneV 3 (by decide)),
        MachineState.getMem_setMem_ne (hneV 2 (by decide)),
        MachineState.getMem_setMem_ne (hneV 1 (by decide)),
        MachineState.getMem_setMem_ne (hneV 0 (by decide)),
        MachineState.getMem_setMem_ne hneI]

/-! ### 5. One Complete 4-Ary Cap Level (`1029..1098` → `1025`, matching `specMerge4StepQ`) -/

set_option maxHeartbeats 600000 in
private theorem ck_ch_level_loop {b c : Nat}
    (l : Nat) (hl : l < 4)
    (cur : List (Nat × Digest)) (hcur_len : cur.length ≤ 256)
    (hcur_lt : ∀ p ∈ cur, p.1 < 2 ^ (8 - 2 * l))
    (lowBase : Nat) (ls16 cs : List Digest)
    (hlow_al : lowBase % 8 = 0) (hlow_lo : SCRATCH_SIB_LOW ≤ lowBase)
    (hlow_hi : lowBase + 32 * ls16.length ≤ SCRATCH_5BIT)
    (hcs_bd : cs.length < 64)
    (fuel pos lsIdx csIdx : Nat) (done : List (Nat × Digest))
    (hpos : pos ≤ cur.length) (hfuel : cur.length - pos ≤ fuel)
    (hdone_le : done.length ≤ pos)
    (hdone_lt : ∀ p ∈ done, p.1 < 2 ^ (8 - 2 * (l + 1)))
    (hls_le : lsIdx ≤ ls16.length) (hcs_le : csIdx ≤ cs.length)
    (hsib_avail : (octopus4Step ((cur.drop pos).map Prod.fst)).2.length ≤
      if l = 0 then ls16.length - lsIdx else cs.length - csIdx)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 1029))
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 pos)
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 done.length)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 l)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 (lowBase + 32 * lsIdx))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * csIdx))
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 cur.length)
    (hidx_rem : ∀ i (hi : i < cur.length), pos ≤ i →
      state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 cur[i].1)
    (hval_rem : ∀ i (hi : i < cur.length), pos ≤ i →
      readBuffer state (SCRATCH_VAL + 32 * i) 32 = cur[i].2)
    (hidx_done : ∀ i (hi : i < done.length),
      state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 done[i].1)
    (hval_done : ∀ i (hi : i < done.length),
      readBuffer state (SCRATCH_VAL + 32 * i) 32 = done[i].2)
    (hls : ∀ s (hs : s < ls16.length), readBuffer state (lowBase + 32 * s) 32 = ls16[s])
    (hcs : ∀ s (hs : s < cs.length), readBuffer state (SCRATCH_SIB_CAP + 32 * s) 32 = cs[s])
    {cont : List (Nat × Digest) × List Digest → OracleComp World Bool}
    (hcont : ∀ (nxt : List (Nat × Digest)) (lsIdx' csIdx' : Nat) (s' : MachineState),
      let sibs := if l = 0 then ls16 else cs
      let sidx := if l = 0 then lsIdx else csIdx
      let fin := if l = 0 then ls16.drop lsIdx' else cs.drop csIdx'
      let all := done ++ nxt
      nxt.map Prod.fst = (octopus4Step ((cur.drop pos).map Prod.fst)).1 →
      all.length ≤ cur.length →
      (∀ p ∈ all, p.1 < 2 ^ (8 - 2 * (l + 1))) →
      lsIdx ≤ lsIdx' → lsIdx' ≤ ls16.length →
      csIdx ≤ csIdx' → csIdx' ≤ cs.length →
      (if l = 0 then csIdx' = csIdx else lsIdx' = lsIdx) →
      (if l = 0 then lsIdx' - lsIdx else csIdx' - csIdx) = (octopus4Step ((cur.drop pos).map Prod.fst)).2.length →
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 1025) →
      s'.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX →
      s'.getReg .x20 = BitVec.ofNat 64 (l + 1) →
      s'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO →
      s'.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL →
      s'.getReg .x24 = BitVec.ofNat 64 (lowBase + 32 * lsIdx') →
      s'.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * csIdx') →
      s'.getReg .x27 = BitVec.ofNat 64 all.length →
      s'.getReg .x26 = state.getReg .x26 →
      (∀ i (hi : i < all.length), s'.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 all[i].1) →
      (∀ i (hi : i < all.length), readBuffer s' (SCRATCH_VAL + 32 * i) 32 = all[i].2) →
      (∀ s (hs : s < ls16.length), readBuffer s' (lowBase + 32 * s) 32 = ls16[s]) →
      (∀ s (hs : s < cs.length), readBuffer s' (SCRATCH_SIB_CAP + 32 * s) 32 = cs[s]) →
      (∀ a, a < 2 ^ 64 → a < SCRATCH_IO → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (cont (nxt, fin)) c) :
    let sibs := if l = 0 then ls16 else cs
    let sidx := if l = 0 then lsIdx else csIdx
    CheckReach (130 * fuel + 4 + b) state (specMerge4StepQ l (cur.drop pos) (sibs.drop sidx) >>= cont) (fuel + c) := by
  have hM := ck_mem_eq
  have hIO : SCRATCH_IO = 0x400000000 := rfl
  have hSI : SCRATCH_IDX = 0x400001000 := rfl
  have hSV : SCRATCH_VAL = 0x410000000 := rfl
  have hSL : SCRATCH_SIB_LOW = 0x440000000 := rfl
  have hS5 : SCRATCH_5BIT = 0x460000000 := rfl
  have hSC : SCRATCH_SIB_CAP = 0x470000000 := rfl
  have hpow_le : 2 ^ (8 - 2 * l) ≤ 256 := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  induction fuel generalizing pos lsIdx csIdx done state cont with
  | zero =>
    have hpeq : pos = cur.length := by omega
    subst hpeq
    dsimp only
    rw [List.drop_length, specMerge4StepQ, pure_bind]
    let sBr := execInstrBr state (.BGEU .x8 .x27 0x10c#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 1096) := by
      have hult := ck_ult_of_ge (by omega) (by omega) (le_refl cur.length)
      simp only [sBr, execInstrBr, hx8, hx27, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc,
        show signExtend13 0x10c#13 = BitVec.ofNat 64 268 by decide, ck_ofNat_add]
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    let sE := ckb_1096_1097.foldl execInstrBr sBr
    let sJ := execInstrBr sE (.JAL .x0 0x1ffedc#21)
    have hE_pc : sE.pc = BitVec.ofNat 64 (0x1000 + 4 * 1098) := by
      rw [pc_foldl_linear ckb_1096_1097 sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 1025) := by
      simp only [sJ, execInstrBr, setPC_pc, hE_pc, ch_se21_neg292]
      exact (ch_add_neg (0x1000 + 4 * 1098) 292 (by omega) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
    have hJ_mem : ∀ a, sJ.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sE _ a rfl).trans
        ((foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_1096_1097 sBr a (by decide) (by simp)).trans (hBr_mem a))
    have hJ_reg : ∀ r, r ∉ [.x20, .x27] → sJ.getReg r = state.getReg r := fun r hr =>
      (ck_getReg_jal_x0 sE _ r).trans ((foldl_execInstrBr_getReg_preserved ckb_1096_1097 sBr r
        (reg_not_in_block ckb_1096_1097 [.x20, .x27] (by decide) r hr)).trans (hBr_reg r))
    rw [show 130 * 0 + 4 + b = 1 + (ckb_1096_1097.length + (1 + b)) by change _ = 1 + (2 + (1 + b)); omega, Nat.zero_add]
    apply checkReach_single (.BGEU .x8 .x27 0x10c#13) (by decide) ckd_1029 (by simp) state hpc rfl
    apply checkReach_linear ckb_1096_1097 ckbm_1096_1097 (by decide) (by decide) sBr hBr_pc
      (fun i hi => by simp only [ckb_1096_1097, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply checkReach_single (.JAL .x0 0x1ffedc#21) (by decide) ckd_1098 (by simp) sE hE_pc rfl
    have hfin_eq : (if l = 0 then ls16.drop lsIdx else cs.drop csIdx) = (if l = 0 then ls16 else cs).drop (if l = 0 then lsIdx else csIdx) := by split_ifs <;> rfl
    rw [← hfin_eq]
    apply hcont [] lsIdx csIdx sJ (by simp [octopus4Step]) (by simpa using hdone_le) (by simpa using hdone_lt)
      le_rfl hls_le le_rfl hcs_le (by split_ifs <;> rfl) (by simp [octopus4Step]) hJ_pc
      ((hJ_reg .x19 (by decide)).trans hx19)
      (by rw [ck_getReg_jal_x0]; simp only [sE, ckb_1096_1097, List.foldl_cons, List.foldl_nil, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hBr_reg, hx20,
            show signExtend12 0x1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add])
      ((hJ_reg .x21 (by decide)).trans hx21) ((hJ_reg .x23 (by decide)).trans hx23)
      ((hJ_reg .x24 (by decide)).trans hx24) ((hJ_reg .x25 (by decide)).trans hx25)
      (by rw [ck_getReg_jal_x0]; simp only [sE, ckb_1096_1097, List.foldl_cons, List.foldl_nil, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hBr_reg, hx9,
            show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero, List.append_nil])
      (hJ_reg .x26 (by decide))
      (fun i hi => by simp only [List.append_nil] at hi ⊢; exact (hJ_mem _).trans (hidx_done i hi))
      (fun i hi => by simp only [List.append_nil] at hi ⊢; exact (read_digest_congr sJ state _ (by omega) (fun _ _ => hJ_mem _)).trans (hval_done i hi))
      (fun s hs => (read_digest_congr sJ state _ (by omega) (fun _ _ => hJ_mem _)).trans (hls s hs))
      (fun s hs => (read_digest_congr sJ state _ (by omega) (fun _ _ => hJ_mem _)).trans (hcs s hs))
      (fun a _ _ => hJ_mem _)
  | succ fuel' ih =>
    by_cases hlt : pos < cur.length
    · dsimp only
      let u := cur[pos].1
      let vu := cur[pos].2
      let g := u / 4
      have hu_lt : u < 2 ^ (8 - 2 * l) := hcur_lt cur[pos] (List.getElem_mem hlt)
      have hg_lt : g < 2 ^ (6 - 2 * l) := by
        have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> omega
      have hdrop_cons : cur.drop pos = (u, vu) :: cur.drop (pos + 1) := List.drop_eq_getElem_cons hlt
      have hoct_cons : octopus4Step ((cur.drop pos).map Prod.fst) =
          let sp := group4Split g ((cur.drop pos).map Prod.fst)
          let r := octopus4Step sp.2
          (g :: r.1, sp.1 ++ r.2) := by
        rw [hdrop_cons, List.map_cons]; exact ch_octopus4Step_cons u _
      have hsib_grp : (group4Split g ((cur.drop pos).map Prod.fst)).1.length +
          (octopus4Step (group4Split g ((cur.drop pos).map Prod.fst)).2).2.length ≤
          if l = 0 then ls16.length - lsIdx else cs.length - csIdx := by
        rw [hoct_cons] at hsib_avail; simpa only [List.length_append] using hsib_avail
      -- `1029: BGEU x8 x27` (not taken -> `1030`)
      let sBr := execInstrBr state (.BGEU .x8 .x27 0x10c#13)
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 1030) := by
        have hult := ck_ult_of_lt (by omega) (by omega) hlt
        simp only [sBr, execInstrBr, hx8, hx27, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
      have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
      have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
      -- `1030..1045`: group init
      have hgi := ck_ch_grp_init sBr l pos u (by omega) (by omega)
        ((hBr_reg .x8).trans hx8) ((hBr_reg .x19).trans hx19) ((hBr_reg .x20).trans hx20) ((hBr_reg .x21).trans hx21)
        ((hBr_mem _).trans (hidx_rem pos hlt le_rfl))
      let s1042 := ckb_1030_1041.foldl execInstrBr sBr
      let s1046 := ckb_1042_1045.foldl execInstrBr s1042
      have h1042_pc : s1042.pc = BitVec.ofNat 64 (0x1000 + 4 * 1042) := by
        rw [pc_foldl_linear ckb_1030_1041 sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
      have h1046_pc : s1046.pc = BitVec.ofNat 64 (0x1000 + 4 * 1046) := by
        rw [pc_foldl_linear ckb_1042_1045 s1042 (by decide), h1042_pc, ← BitVec.ofNat_add]; rfl
      have h1046_reg : ∀ r, r ∉ [.x6, .x12, .x15, .x16, .x18] → s1046.getReg r = state.getReg r :=
        fun r hr => (hgi.2.2.2.2.2.1 r hr).trans (hBr_reg r)
      have h1046_out : ∀ a, (∀ j < 9, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → s1046.getMem a = state.getMem a :=
        fun a ha => (hgi.2.2.2.2.2.2.2.2 a ha).trans (hBr_mem a)
      -- Rewrite `specMerge4StepQ` one group step
      set sibs := if l = 0 then ls16 else cs
      set sidx := if l = 0 then lsIdx else csIdx
      set sp := group4SplitVal g (cur.drop pos) (sibs.drop sidx)
      have hsp_def : sp = group4SplitVal (u / 4) ((u, vu) :: cur.drop (pos + 1)) (sibs.drop sidx) := by
        simp only [sp, g, hdrop_cons]
      have hstep_monad : (specMerge4StepQ l (cur.drop pos) (sibs.drop sidx) >>= cont) =
          (permQ (cap4Input l sp.1.1 sp.1.2.1 sp.1.2.2.1 sp.1.2.2.2) >>= fun permOut =>
            specMerge4StepQ l sp.2.1 sp.2.2 >>= fun r =>
              cont ((g, out256 permOut) :: r.1, r.2)) := by
        rw [hdrop_cons, specMerge4StepQ.eq_def]
        simp only [cap4DigestQ, bind_assoc, pure_bind, ← hsp_def]; rfl
      rw [hstep_monad]
      rw [show 130 * (fuel' + 1) + 4 + b = 1 + (ckb_1030_1041.length + (ckb_1042_1045.length + (92 + (ckb_1075_1079.length + (1 + (ckb_1081_1092.length + (ckb_1093_1094.length + (1 + (130 * fuel' + 4 + b))))))))) by change _ = 1 + (12 + (4 + (92 + (5 + (1 + (12 + (2 + (1 + _)))))))); omega]
      rw [show (fuel' + 1) + c = 1 + (fuel' + c) by omega]
      apply checkReach_single (.BGEU .x8 .x27 0x10c#13) (by decide) ckd_1029 (by simp) state hpc rfl
      apply checkReach_linear ckb_1030_1041 ckbm_1030_1041 (by decide) (by decide) sBr hBr_pc hgi.1
      apply checkReach_linear ckb_1042_1045 ckbm_1042_1045 (by decide) (by decide) s1042 h1042_pc hgi.2.1
      -- 4 child slots (`1046..1074` × 4 → `1075`)
      apply ck_ch_four_slots l g hl hg_lt cur hcur_len hcur_lt pos hpos lowBase ls16 cs lsIdx csIdx
        hlow_al hlow_lo hlow_hi hcs_bd hls_le hcs_le (by omega)
        s1046 h1046_pc ((h1046_reg .x8 (by decide)).trans hx8) hgi.2.2.2.1 hgi.2.2.2.2.1
        ((h1046_reg .x19 (by decide)).trans hx19) ((h1046_reg .x20 (by decide)).trans hx20)
        ((h1046_reg .x21 (by decide)).trans hx21) ((h1046_reg .x23 (by decide)).trans hx23)
        ((h1046_reg .x24 (by decide)).trans hx24) ((h1046_reg .x25 (by decide)).trans hx25)
        ((h1046_reg .x27 (by decide)).trans hx27)
        (fun i hi hpi => (h1046_out _ (fun j hj => ck_bv64_ne (by omega) (by omega) (by omega))).trans (hidx_rem i hi hpi))
        (fun i hi hpi => (read_digest_congr s1046 state _ (by omega) (fun w hw => h1046_out _ (fun j hj => ck_bv64_ne (by omega) (by omega) (by omega)))).trans (hval_rem i hi hpi))
        (fun s hs => (read_digest_congr s1046 state _ (by omega) (fun w hw => h1046_out _ (fun j hj => ck_bv64_ne (by omega) (by omega) (by omega)))).trans (hls s hs))
        (fun s hs => (read_digest_congr s1046 state _ (by omega) (fun w hw => h1046_out _ (fun j hj => ck_bv64_ne (by omega) (by omega) (by omega)))).trans (hcs s hs))
      intro pos' lsIdx' csIdx' s1075; dsimp only; rintro ⟨hp_1, hp_2, hsp_rem, hl_1, hl_2, hc_1, hc_2, hsp_sib, hoth, hdiff,
        h1075_pc, h1075_x8, h1075_x24, h1075_x25, h1075_reg, h1075_c0, h1075_c1, h1075_c2, h1075_c3, h1075_out⟩
      -- Prove `pos + 1 ≤ pos'` from `group4SplitVal_lt`!
      have hpos_adv : pos + 1 ≤ pos' := by
        have hlt_len := group4SplitVal_lt u vu (cur.drop (pos + 1)) (sibs.drop sidx)
        rw [← hdrop_cons] at hlt_len
        have hlen_sp : sp.2.1.length = cur.length - pos' := by rw [hsp_rem, List.length_drop]
        have hlen_dp : (cur.drop pos).length = cur.length - pos := List.length_drop
        change sp.2.1.length < (cur.drop pos).length at hlt_len
        omega
      -- `1075..1079`: perm ECALL setup
      let s1080 := ckb_1075_1079.foldl execInstrBr s1075
      have h1080_pc : s1080.pc = BitVec.ofNat 64 (0x1000 + 4 * 1080) := by
        rw [pc_foldl_linear ckb_1075_1079 s1075 (by decide), h1075_pc, ← BitVec.ofNat_add]; rfl
      have h1080_mem : ∀ a, s1080.getMem a = s1075.getMem a := fun a =>
        foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_1075_1079 s1075 a (by decide) (by simp)
      have h1080_reg : ∀ r, r ∉ [.x5, .x10, .x11, .x12, .x13] → s1080.getReg r = s1075.getReg r := fun r hr =>
        foldl_execInstrBr_getReg_preserved ckb_1075_1079 s1075 r (reg_not_in_block ckb_1075_1079 [.x5, .x10, .x11, .x12, .x13] (by decide) r hr)
      have h1075_x21 : s1075.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := (h1075_reg .x21 (by decide)).trans ((h1046_reg .x21 (by decide)).trans hx21)
      have h1080_abi : s1080.getReg .x5 = 0#64 ∧ s1080.getReg .x10 = BitVec.ofNat 64 SCRATCH_IO ∧
          s1080.getReg .x11 = 200#64 ∧ s1080.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO ∧ s1080.getReg .x13 = 1#64 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals simp only [s1080, ckb_1075_1079, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, h1075_x21,
          show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
        all_goals decide
      have h1080_in : readBuffer s1080 SCRATCH_IO 200 = cap4Input l sp.1.1 sp.1.2.1 sp.1.2.2.1 sp.1.2.2.2 := by
        apply readBuffer_200_eq_of_words s1080 SCRATCH_IO scratch_io_al _ (fun j hj => ?_)
        rw [h1080_mem, wordOf1600_cap4Input l sp.1.1 sp.1.2.1 sp.1.2.2.1 sp.1.2.2.2 j hj]
        by_cases h8 : j < 8
        · simp only [h8, ↓reduceIte]
          rw [h1075_out _ (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega))]
          exact hgi.2.2.2.2.2.2.1 j h8
        · by_cases heq8 : j = 8
          · subst heq8; simp only [show ¬ (8 < 8) by decide, ↓reduceIte]
            rw [h1075_out _ (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega))]
            exact hgi.2.2.2.2.2.2.2.1
          · by_cases h13 : j < 13
            · simp only [h8, heq8, h13, ↓reduceIte]
              simpa only [show 9 + (j - 9) = j by omega] using h1075_c0 (j - 9) (by omega)
            · by_cases h17 : j < 17
              · simp only [h8, heq8, h13, h17, ↓reduceIte]
                simpa only [show 13 + (j - 13) = j by omega] using h1075_c1 (j - 13) (by omega)
              · by_cases h21 : j < 21
                · simp only [h8, heq8, h13, h17, h21, ↓reduceIte]
                  simpa only [show 17 + (j - 17) = j by omega] using h1075_c2 (j - 17) (by omega)
                · simp only [h8, heq8, h13, h17, h21, ↓reduceIte]
                  simpa only [show 21 + (j - 21) = j by omega] using h1075_c3 (j - 21) (by omega)
      apply checkReach_linear ckb_1075_1079 ckbm_1075_1079 (by decide) (by decide) s1075 h1075_pc
        (fun i hi => by simp only [ckb_1075_1079, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply checkReach_perm_1080 s1080 h1080_pc h1080_abi.1 h1080_abi.2.1 h1080_abi.2.2.1 h1080_abi.2.2.2.1 h1080_abi.2.2.2.2
        (cap4Input l sp.1.1 sp.1.2.1 sp.1.2.2.1 sp.1.2.2.2) h1080_in
      intro permOut
      let s1081 := writeBits s1080 (BitVec.ofNat 64 SCRATCH_IO) permOut
      have h1081_pc : s1081.pc = BitVec.ofNat 64 (0x1000 + 4 * 1081) := by rw [writeBits_pc, h1080_pc, pc_add_4]
      have h1081_reg : ∀ r, s1081.getReg r = s1080.getReg r := writeBits_register s1080 _ permOut
      have h1081_w := writeBits_1600_getMem s1080 SCRATCH_IO scratch_io_al (by omega) permOut
      have h1081_out : ∀ a, (∀ k < 25, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s1081.getMem a = state.getMem a :=
        fun a ha => (h1081_w.2 a ha).trans ((h1080_mem a).trans
          ((h1075_out a (fun k hk => ha (9 + k) (by omega))).trans (h1046_out a (fun j hj => ha j (by omega)))))
      have hwb := ck_ch_writeback s1081 done.length g (out256 permOut) (by omega)
        ((h1081_reg .x9).trans ((h1080_reg .x9 (by decide)).trans ((h1075_reg .x9 (by decide)).trans ((h1046_reg .x9 (by decide)).trans hx9))))
        ((h1081_reg .x18).trans ((h1080_reg .x18 (by decide)).trans ((h1075_reg .x18 (by decide)).trans hgi.2.2.1)))
        ((h1081_reg .x19).trans ((h1080_reg .x19 (by decide)).trans ((h1075_reg .x19 (by decide)).trans ((h1046_reg .x19 (by decide)).trans hx19))))
        ((h1081_reg .x21).trans ((h1080_reg .x21 (by decide)).trans h1075_x21))
        ((h1081_reg .x23).trans ((h1080_reg .x23 (by decide)).trans ((h1075_reg .x23 (by decide)).trans ((h1046_reg .x23 (by decide)).trans hx23))))
        (fun k hk => (h1081_w.1 k (by omega)).trans (wordOf256_out256 permOut k hk).symm)
      let s1093 := ckb_1081_1092.foldl execInstrBr s1081
      let s1095 := ckb_1093_1094.foldl execInstrBr s1093
      let sNxt := execInstrBr s1095 (.JAL .x0 0x1ffef8#21)
      apply checkReach_linear ckb_1081_1092 ckbm_1081_1092 (by decide) (by decide) s1081 h1081_pc hwb.1
      apply checkReach_linear ckb_1093_1094 ckbm_1093_1094 (by decide) (by decide) s1093 (hwb.2.2.1 h1081_pc).1 hwb.2.1
      apply checkReach_single (.JAL .x0 0x1ffef8#21) (by decide) ckd_1095 (by simp) s1095 (hwb.2.2.1 h1081_pc).2.1 rfl
      -- Recursive call on `pos'`, `done' = done ++ [(g, out256 permOut)]`
      have hsp_rem_fst : (group4Split g ((cur.drop pos).map Prod.fst)).2 = (cur.drop pos').map Prod.fst := by
        rw [← hsp_rem]; exact (group4SplitVal_fst_map g (cur.drop pos) (sibs.drop sidx)).symm
      have hsib_eq' : sp.2.2 = (if l = 0 then ls16 else cs).drop (if l = 0 then lsIdx' else csIdx') := by
        rw [← hsp_sib]; split_ifs <;> rfl
      rw [hsp_rem, hsib_eq']
      have hwb_keep : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IDX + 8 * done.length) →
          (∀ k < 4, a ≠ BitVec.ofNat 64 (SCRATCH_VAL + 32 * done.length + 8 * k)) →
          (∀ k < 25, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → sNxt.getMem a = state.getMem a :=
        fun a h1 h2 h3 => (hwb.2.2.2.2.2.2.2 a h1 h2).trans (h1081_out a h3)
      have hNxt_reg_keep : ∀ r, r ∈ [.x19, .x20, .x21, .x23, .x26, .x27] → sNxt.getReg r = state.getReg r := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact (hwb.2.2.2.2.1 .x19 (by decide)).trans ((h1081_reg .x19).trans ((h1080_reg .x19 (by decide)).trans ((h1075_reg .x19 (by decide)).trans (h1046_reg .x19 (by decide)))))
        rcases List.mem_cons.mp hr with rfl | hr
        · exact (hwb.2.2.2.2.1 .x20 (by decide)).trans ((h1081_reg .x20).trans ((h1080_reg .x20 (by decide)).trans ((h1075_reg .x20 (by decide)).trans (h1046_reg .x20 (by decide)))))
        rcases List.mem_cons.mp hr with rfl | hr
        · exact (hwb.2.2.2.2.1 .x21 (by decide)).trans ((h1081_reg .x21).trans ((h1080_reg .x21 (by decide)).trans ((h1075_reg .x21 (by decide)).trans (h1046_reg .x21 (by decide)))))
        rcases List.mem_cons.mp hr with rfl | hr
        · exact (hwb.2.2.2.2.1 .x23 (by decide)).trans ((h1081_reg .x23).trans ((h1080_reg .x23 (by decide)).trans ((h1075_reg .x23 (by decide)).trans (h1046_reg .x23 (by decide)))))
        rcases List.mem_cons.mp hr with rfl | hr
        · exact (hwb.2.2.2.2.1 .x26 (by decide)).trans ((h1081_reg .x26).trans ((h1080_reg .x26 (by decide)).trans ((h1075_reg .x26 (by decide)).trans (h1046_reg .x26 (by decide)))))
        rcases List.mem_cons.mp hr with rfl | hr
        · exact (hwb.2.2.2.2.1 .x27 (by decide)).trans ((h1081_reg .x27).trans ((h1080_reg .x27 (by decide)).trans ((h1075_reg .x27 (by decide)).trans (h1046_reg .x27 (by decide)))))
        exact absurd hr List.not_mem_nil
      let done' := done ++ [(g, out256 permOut)]
      apply ih pos' lsIdx' csIdx' done' hp_2 (by omega) (by simp only [done', List.length_append, List.length_singleton]; omega)
        (fun p hp => by
          rcases List.mem_append.mp hp with hd | hs
          · exact hdone_lt p hd
          · simp only [List.mem_singleton] at hs; subst hs; simpa [show 8 - 2 * (l + 1) = 6 - 2 * l by omega] using hg_lt)
        hl_2 hc_2
        (by rw [← hsp_rem_fst]; by_cases hzl : l = 0 <;> simp only [hzl, ↓reduceIte] at hdiff hsib_grp ⊢ <;> omega)
        sNxt (hwb.2.2.1 h1081_pc).2.2
        ((hwb.2.2.2.2.1 .x8 (by decide)).trans ((h1081_reg .x8).trans ((h1080_reg .x8 (by decide)).trans h1075_x8)))
        (by rw [hwb.2.2.2.1]; simp [done'])
        ((hNxt_reg_keep .x19 (by decide)).trans hx19) ((hNxt_reg_keep .x20 (by decide)).trans hx20)
        ((hNxt_reg_keep .x21 (by decide)).trans hx21) ((hNxt_reg_keep .x23 (by decide)).trans hx23)
        ((hwb.2.2.2.2.1 .x24 (by decide)).trans ((h1081_reg .x24).trans ((h1080_reg .x24 (by decide)).trans h1075_x24)))
        ((hwb.2.2.2.2.1 .x25 (by decide)).trans ((h1081_reg .x25).trans ((h1080_reg .x25 (by decide)).trans h1075_x25)))
        ((hNxt_reg_keep .x27 (by decide)).trans hx27)
        (fun i hi hpi => (hwb_keep _ (ck_bv64_ne (by omega) (by omega) (by omega))
          (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega)) (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega))).trans (hidx_rem i hi (by omega)))
        (fun i hi hpi => (read_digest_congr sNxt state _ (by omega) (fun w hw => hwb_keep _
          (ck_bv64_ne (by omega) (by omega) (by omega)) (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega))
          (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega)))).trans (hval_rem i hi (by omega)))
        (fun i hi => by
          by_cases hil : i < done.length
          · rw [List.getElem_append_left hil]
            exact (hwb_keep _ (ck_bv64_ne (by omega) (by omega) (by omega))
              (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega))
              (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega))).trans (hidx_done i hil)
          · have hieq : i = done.length := by simp only [done', List.length_append, List.length_singleton] at hi; omega
            subst hieq; simp only [done', List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
            exact hwb.2.2.2.2.2.1)
        (fun i hi => by
          by_cases hil : i < done.length
          · rw [List.getElem_append_left hil]
            exact (read_digest_congr sNxt state _ (by omega) (fun w hw => hwb_keep _
              (ck_bv64_ne (by omega) (by omega) (by omega)) (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega))
              (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega)))).trans (hval_done i hil)
          · have hieq : i = done.length := by simp only [done', List.length_append, List.length_singleton] at hi; omega
            subst hieq; simp only [done', List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
            exact hwb.2.2.2.2.2.2.1)
        (fun s hs => (read_digest_congr sNxt state _ (by omega) (fun w hw => hwb_keep _
          (ck_bv64_ne (by omega) (by omega) (by omega)) (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega))
          (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega)))).trans (hls s hs))
        (fun s hs => (read_digest_congr sNxt state _ (by omega) (fun w hw => hwb_keep _
          (ck_bv64_ne (by omega) (by omega) (by omega)) (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega))
          (fun k hk => ck_bv64_ne (by omega) (by omega) (by omega)))).trans (hcs s hs))
      intro nxt lsF csF sF; dsimp only
      intro hfst hall_len hall_lt hlsF1 hlsF2 hcsF1 hcsF2 hothF hdiffF
        hF_pc hF_19 hF_20 hF_21 hF_23 hF_24 hF_25 hF_27 hF_26 hF_idx hF_val hF_ls hF_cs hF_in
      have hall_eq : done ++ ((g, out256 permOut) :: nxt) = done' ++ nxt := by simp [done']
      apply hcont ((g, out256 permOut) :: nxt) lsF csF sF
        (by rw [hoct_cons]; dsimp only; rw [List.map_cons, hfst, ← hsp_rem_fst])
        (by rw [hall_eq]; exact hall_len)
        (by rw [hall_eq]; exact hall_lt)
        (by omega) hlsF2 (by omega) hcsF2
        (by by_cases hzl : l = 0 <;> simp only [hzl, ↓reduceIte] at hoth hothF ⊢ <;> omega)
        (by rw [hoct_cons]; simp only [List.length_append]; rw [hsp_rem_fst]
            by_cases hzl : l = 0 <;> simp only [hzl, ↓reduceIte] at hdiff hdiffF ⊢ <;> omega)
        hF_pc hF_19 hF_20 hF_21 hF_23 hF_24 hF_25
        (by rw [hall_eq]; exact hF_27)
        (hF_26.trans (hNxt_reg_keep .x26 (by decide)))
        (fun i hi => by revert hi; rw [hall_eq]; intro hi; exact hF_idx i hi)
        (fun i hi => by revert hi; rw [hall_eq]; intro hi; exact hF_val i hi)
        hF_ls hF_cs
        (fun a ha hltIO => (hF_in a ha hltIO).trans (hwb_keep _ (ck_bv64_ne ha (by omega) (by omega))
          (fun k hk => ck_bv64_ne ha (by omega) (by omega)) (fun k hk => ck_bv64_ne ha (by omega) (by omega))))
    · -- `pos = cur.length`, delegate to `ih` with budget weakening
      refine checkReach_mono (c1 := fuel' + c) ?_ (show 130 * fuel' + 4 + b ≤ 130 * (fuel' + 1) + 4 + b by omega) (by omega)
      exact ih pos lsIdx csIdx done hpos (by omega) hdone_le hdone_lt hls_le hcs_le hsib_avail
        state hpc hx8 hx9 hx19 hx20 hx21 hx23 hx24 hx25 hx27 hidx_rem hval_rem hidx_done hval_done hls hcs hcont

/-! ### 6. Full Phase 5b Outer Loop (`1024..1098` → `355`, matching `specMergeCapQGo`) -/

private theorem ck_cap4_outer {b c : Nat}
    (rem l : Nat) (hsum : l + rem = 4)
    (cur : List (Nat × Digest)) (hcur_ne : cur ≠ []) (hcur_len : cur.length ≤ 256)
    (hcur_lt : ∀ p ∈ cur, p.1 < 2 ^ (8 - 2 * l))
    (lowBase : Nat) (ls16 cs : List Digest) (lsIdx csIdx : Nat)
    (hlow_al : lowBase % 8 = 0) (hlow_lo : SCRATCH_SIB_LOW ≤ lowBase)
    (hlow_hi : lowBase + 32 * ls16.length ≤ SCRATCH_5BIT)
    (hcs_bd : cs.length < 64)
    (hls_le : lsIdx ≤ ls16.length) (hcs_le : csIdx ≤ cs.length)
    (hls_avail : l = 0 → (octopus4Step (cur.map Prod.fst)).2.length ≤ ls16.length - lsIdx)
    (hcs_avail : (∑ d ∈ Finset.range (if l = 0 then 3 else rem),
        (octopus4Step (cap4StepN (cur.map Prod.fst) (d + if l = 0 then 1 else 0))).2.length) ≤ cs.length - csIdx)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 1025))
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 l)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 (lowBase + 32 * lsIdx))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * csIdx))
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 cur.length)
    (hidx : ∀ i (hi : i < cur.length), state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 cur[i].1)
    (hval : ∀ i (hi : i < cur.length), readBuffer state (SCRATCH_VAL + 32 * i) 32 = cur[i].2)
    (hls : ∀ s (hs : s < ls16.length), readBuffer state (lowBase + 32 * s) 32 = ls16[s])
    (hcs : ∀ s (hs : s < cs.length), readBuffer state (SCRATCH_SIB_CAP + 32 * s) 32 = cs[s])
    {cont : Digest → OracleComp World Bool}
    (hcont : ∀ (rt : Digest) (s' : MachineState),
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 355) →
      s'.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL →
      s'.getReg .x26 = state.getReg .x26 →
      readBuffer s' SCRATCH_VAL 32 = rt →
      (∀ a, a < 2 ^ 64 → a < SCRATCH_IO → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (cont rt) c) :
    CheckReach (rem * (130 * cur.length + 8) + 2 + b) state
      (specMergeCapQGo l cur (if l = 0 then ls16.drop lsIdx else []) (cs.drop csIdx) >>= cont)
      (rem * cur.length + c) := by
  have hM := ck_mem_eq
  have hSC : SCRATCH_SIB_CAP = 0x470000000 := rfl
  induction rem generalizing l cur lsIdx csIdx state with
  | zero =>
    have hl4 : l = 4 := by omega
    subst hl4
    rw [specMergeCapQGo.eq_def]; simp only [ge_iff_le, le_refl, ↓reduceIte]
    cases hcur : cur with
    | nil => exact absurd hcur hcur_ne
    | cons hd tl =>
      rcases hd with ⟨u0, rt⟩
      rw [pure_bind]
      let s1026 := ckb_1025_1025.foldl execInstrBr state
      let s355 := execInstrBr s1026 (.BGEU .x20 .x6 0x1584#13)
      have h1026_pc : s1026.pc = BitVec.ofNat 64 (0x1000 + 4 * 1026) := by
        rw [pc_foldl_linear ckb_1025_1025 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
      have h1026_reg : ∀ r, r ≠ .x6 → s1026.getReg r = state.getReg r := fun r hr =>
        foldl_execInstrBr_getReg_preserved ckb_1025_1025 state r (reg_not_in_block ckb_1025_1025 [.x6] (by decide) r (by simpa using hr))
      have h1026_x6 : s1026.getReg .x6 = BitVec.ofNat 64 4 := by
        simp only [s1026, ckb_1025_1025, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
          getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
      have h355_pc : s355.pc = BitVec.ofNat 64 (0x1000 + 4 * 355) := by
        have hult := ck_ult_of_ge (by decide : 4 < 2 ^ 64) (by decide : 4 < 2 ^ 64) le_rfl
        simp only [s355, execInstrBr, h1026_reg .x20 (by decide), hx20, h1026_x6, h1026_pc,
          hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc, ch_se13_neg2684]
        exact (ch_add_neg (0x1000 + 4 * 1026) 2684 (by omega) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
      have h355_mem : ∀ a, s355.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write s1026 _ a rfl).trans
          (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_1025_1025 state a (by decide) (by simp))
      have h355_reg : ∀ r, r ≠ .x6 → s355.getReg r = state.getReg r := fun r hr =>
        (getReg_execInstrBr_of_ne s1026 _ r (by simp [instrDestReg])).trans (h1026_reg r hr)
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [show 2 + b = ckb_1025_1025.length + (1 + b) by change 2 + b = 1 + (1 + b); omega]
      apply checkReach_linear ckb_1025_1025 ckbm_1025_1025 (by decide) (by decide) state hpc
        (fun i hi => by simp only [ckb_1025_1025, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply checkReach_single (.BGEU .x20 .x6 0x1584#13) (by decide) ckd_1026 (by simp) s1026 h1026_pc rfl
      apply hcont rt s355 h355_pc ((h355_reg .x23 (by decide)).trans hx23) (h355_reg .x26 (by decide))
        ((read_digest_congr s355 state _ (by unfold SCRATCH_VAL; omega) (fun _ _ => h355_mem _)).trans
          (by simpa [hcur] using hval 0 (by simp [hcur])))
        (fun a _ _ => h355_mem _)
  | succ rem' ih =>
    have hl_lt : l < 4 := by omega
    have hnot4 : ¬ l ≥ 4 := by omega
    let s1026 := ckb_1025_1025.foldl execInstrBr state
    let s1027 := execInstrBr s1026 (.BGEU .x20 .x6 0x1584#13)
    let s1029 := ckb_1027_1028.foldl execInstrBr s1027
    have h1026_pc : s1026.pc = BitVec.ofNat 64 (0x1000 + 4 * 1026) := by
      rw [pc_foldl_linear ckb_1025_1025 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
    have h1026_reg : ∀ r, r ≠ .x6 → s1026.getReg r = state.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved ckb_1025_1025 state r (reg_not_in_block ckb_1025_1025 [.x6] (by decide) r (by simpa using hr))
    have h1026_x6 : s1026.getReg .x6 = BitVec.ofNat 64 4 := by
      simp only [s1026, ckb_1025_1025, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have h1027_pc : s1027.pc = BitVec.ofNat 64 (0x1000 + 4 * 1027) := by
      have hult := ck_ult_of_lt (by omega) (by decide) hl_lt
      simp only [s1027, execInstrBr, h1026_reg .x20 (by decide), hx20, h1026_x6, h1026_pc,
        hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have h1029_pc : s1029.pc = BitVec.ofNat 64 (0x1000 + 4 * 1029) := by
      rw [pc_foldl_linear ckb_1027_1028 s1027 (by decide), h1027_pc, ← BitVec.ofNat_add]; rfl
    have h1029_mem : ∀ a, s1029.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_1027_1028 s1027 a (by decide) (by simp)).trans
        ((getMem_execInstrBr_of_no_write s1026 _ a rfl).trans
          (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_1025_1025 state a (by decide) (by simp)))
    have h1029_reg : ∀ r, r ∉ [.x6, .x8, .x9] → s1029.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved ckb_1027_1028 s1027 r
        (reg_not_in_block ckb_1027_1028 [.x8, .x9] (by decide) r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl <;> simp at hr))).trans
        ((getReg_execInstrBr_of_ne s1026 _ r (by simp [instrDestReg])).trans
          (h1026_reg r (by intro h; subst h; simp at hr)))
    have h1029_x8 : s1029.getReg .x8 = BitVec.ofNat 64 0 := by
      simp only [s1029, ckb_1027_1028, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have h1029_x9 : s1029.getReg .x9 = BitVec.ofNat 64 0 := by
      simp only [s1029, ckb_1027_1028, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have hstep_avail : (octopus4Step (cur.map Prod.fst)).2.length ≤
        if l = 0 then ls16.length - lsIdx else cs.length - csIdx := by
      by_cases hl0 : l = 0
      · simp only [hl0, ↓reduceIte]; exact hls_avail hl0
      · simp only [hl0, ↓reduceIte] at hcs_avail ⊢
        rw [Finset.sum_range_succ'] at hcs_avail
        simp only [Nat.zero_add, cap4StepN] at hcs_avail; omega
    have hoct_ne : (octopus4Step (cur.map Prod.fst)).1 ≠ [] := by
      cases hcur : cur with
      | nil => exact absurd hcur hcur_ne
      | cons hd tl => rcases hd with ⟨u, v⟩; rw [List.map_cons, ch_octopus4Step_cons]; simp
    have hstep_rew : (specMergeCapQGo l cur (if l = 0 then ls16.drop lsIdx else []) (cs.drop csIdx) >>= cont) =
        (specMerge4StepQ l (cur.drop 0) ((if l = 0 then ls16 else cs).drop (if l = 0 then lsIdx else csIdx)) >>= fun r =>
          specMergeCapQGo (l + 1) r.1 [] (if l = 0 then cs.drop csIdx else r.2) >>= cont) := by
      rw [specMergeCapQGo.eq_def, List.drop_zero]
      simp only [hnot4, ↓reduceIte]
      by_cases hl0 : l = 0
      · subst hl0; simp only [↓reduceIte, bind_assoc]
      · simp only [hl0, ↓reduceIte, bind_assoc]
    rw [hstep_rew]
    rw [show (rem' + 1) * (130 * cur.length + 8) + 2 + b =
        ckb_1025_1025.length + (1 + (ckb_1027_1028.length + (130 * cur.length + 4 + (rem' * (130 * cur.length + 8) + 2 + b)))) by
      change _ = 1 + (1 + (2 + (130 * cur.length + 4 + _))); ring]
    rw [show (rem' + 1) * cur.length + c = cur.length + (rem' * cur.length + c) by ring]
    apply checkReach_linear ckb_1025_1025 ckbm_1025_1025 (by decide) (by decide) state hpc
      (fun i hi => by simp only [ckb_1025_1025, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply checkReach_single (.BGEU .x20 .x6 0x1584#13) (by decide) ckd_1026 (by simp) s1026 h1026_pc rfl
    apply checkReach_linear ckb_1027_1028 ckbm_1027_1028 (by decide) (by decide) s1027 h1027_pc
      (fun i hi => by simp only [ckb_1027_1028, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_ch_level_loop l hl_lt cur hcur_len hcur_lt lowBase ls16 cs hlow_al hlow_lo hlow_hi hcs_bd
      cur.length 0 lsIdx csIdx [] (Nat.zero_le _) (by omega) (Nat.zero_le _) (fun _ h => by simp at h)
      hls_le hcs_le (by simpa only [List.drop_zero] using hstep_avail)
      s1029 h1029_pc h1029_x8 h1029_x9
      ((h1029_reg .x19 (by decide)).trans hx19) ((h1029_reg .x20 (by decide)).trans hx20)
      ((h1029_reg .x21 (by decide)).trans hx21) ((h1029_reg .x23 (by decide)).trans hx23)
      ((h1029_reg .x24 (by decide)).trans hx24) ((h1029_reg .x25 (by decide)).trans hx25)
      ((h1029_reg .x27 (by decide)).trans hx27)
      (fun i hi _ => (h1029_mem _).trans (hidx i hi))
      (fun i hi _ => (read_digest_congr s1029 state _ (by unfold SCRATCH_VAL; omega) (fun _ _ => h1029_mem _)).trans (hval i hi))
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (fun s hs => (read_digest_congr s1029 state _ (by omega) (fun _ _ => h1029_mem _)).trans (hls s hs))
      (fun s hs => (read_digest_congr s1029 state _ (by omega) (fun _ _ => h1029_mem _)).trans (hcs s hs))
    intro nxt lsIdx' csIdx' sNxt; dsimp only
    intro hfst hnxt_len hnxt_lt hls1 hls2 hcs1 hcs2 hoth hdiff
      hN_pc hN_19 hN_20 hN_21 hN_23 hN_24 hN_25 hN_27 hN_26 hN_idx hN_val hN_ls hN_cs hN_in
    simp only [List.drop_zero] at hfst hdiff
    simp only [List.nil_append] at hnxt_len hnxt_lt hN_27 hN_idx hN_val
    have hnxt_ne : nxt ≠ [] := fun hnil => hoct_ne (by rw [← hfst, hnil]; rfl)
    have hcap_shift : ∀ d : Nat, cap4StepN (nxt.map Prod.fst) d = cap4StepN (cur.map Prod.fst) (d + 1) := by
      intro d; induction d with
      | zero => exact hfst
      | succ d' ihd => rw [cap4StepN, ihd]; rfl
    have hcs_avail' : (∑ d ∈ Finset.range (if l + 1 = 0 then 3 else rem'),
        (octopus4Step (cap4StepN (nxt.map Prod.fst) (d + if l + 1 = 0 then 1 else 0))).2.length) ≤
        cs.length - csIdx' := by
      simp only [show l + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_zero]
      have hsum_eq : (∑ d ∈ Finset.range rem', (octopus4Step (cap4StepN (nxt.map Prod.fst) d)).2.length) =
          ∑ d ∈ Finset.range rem', (octopus4Step (cap4StepN (cur.map Prod.fst) (d + 1))).2.length :=
        Finset.sum_congr rfl fun d _ => by rw [hcap_shift d]
      rw [hsum_eq]
      by_cases hl0 : l = 0
      · subst hl0; simp only [↓reduceIte] at hoth hcs_avail
        have hrem3 : rem' = 3 := by omega
        subst hrem3; rw [hoth]; exact hcs_avail
      · simp only [hl0, ↓reduceIte] at hdiff hcs_avail
        rw [Finset.sum_range_succ'] at hcs_avail
        have h0c : cap4StepN (cur.map Prod.fst) 0 = cur.map Prod.fst := rfl
        simp only [Nat.add_zero] at hcs_avail
        rw [h0c] at hcs_avail
        omega
    have hgoal_eq : (if l = 0 then cs.drop csIdx else if l = 0 then ls16.drop lsIdx' else cs.drop csIdx') = cs.drop csIdx' := by
      by_cases hl0 : l = 0
      · simp only [hl0, ↓reduceIte] at hoth ⊢; rw [hoth]
      · simp only [hl0, ↓reduceIte]
    have hls_eq_nil : (if l + 1 = 0 then ls16.drop lsIdx' else []) = [] := by simp
    rw [hgoal_eq, ← hls_eq_nil]
    refine checkReach_mono ?_
      (show rem' * (130 * nxt.length + 8) + 2 + b ≤ rem' * (130 * cur.length + 8) + 2 + b by
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left rem' (Nat.add_le_add_right (Nat.mul_le_mul_left 130 hnxt_len) 8)) 2) b)
      (Nat.add_le_add_right (Nat.mul_le_mul_left rem' hnxt_len) c)
    exact ih (l + 1) (by omega) nxt hnxt_ne (hnxt_len.trans hcur_len) hnxt_lt lsIdx' csIdx' hls2 hcs2
      (fun h => absurd h (by omega)) hcs_avail' sNxt hN_pc hN_19 hN_20 hN_21 hN_23 hN_24 hN_25 hN_27
      hN_idx hN_val hN_ls hN_cs (fun rt sF hF_pc hF_23 hF_26 hF_rt hF_in =>
        hcont rt sF hF_pc hF_23 (hF_26.trans (hN_26.trans (h1029_reg .x26 (by decide)))) hF_rt
          (fun a ha hltIO => (hF_in a ha hltIO).trans ((hN_in a ha hltIO).trans (h1029_mem _))))

/-- Top-level Phase 5b theorem (`1024..1098` → `355`): executes all 4 4-ary permutation cap levels
matching `specMergeCapQGo 0 cur16 ls16 cs`, returning root digest `rt` at `SCRATCH_VAL`. -/
theorem ck_cap4_hash {b c : Nat}
    (cur16 : List (Nat × Digest)) (hcur_ne : cur16 ≠ []) (hcur_len : cur16.length ≤ 256)
    (hcur_lt : ∀ p ∈ cur16, p.1 < 256)
    (lowBase : Nat) (ls16 cs : List Digest)
    (hlow_al : lowBase % 8 = 0) (hlow_lo : SCRATCH_SIB_LOW ≤ lowBase)
    (hlow_hi : lowBase + 32 * ls16.length ≤ SCRATCH_5BIT)
    (hcs_bd : cs.length < 64)
    (hls_avail : (octopus4Step (cur16.map Prod.fst)).2.length ≤ ls16.length)
    (hcs_avail : (∑ d ∈ Finset.range 3, (octopus4Step (cap4StepN (cur16.map Prod.fst) (d + 1))).2.length) ≤ cs.length)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 1024))
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 lowBase)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 SCRATCH_SIB_CAP)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 cur16.length)
    (hidx : ∀ i (hi : i < cur16.length), state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 cur16[i].1)
    (hval : ∀ i (hi : i < cur16.length), readBuffer state (SCRATCH_VAL + 32 * i) 32 = cur16[i].2)
    (hls : ∀ s (hs : s < ls16.length), readBuffer state (lowBase + 32 * s) 32 = ls16[s])
    (hcs : ∀ s (hs : s < cs.length), readBuffer state (SCRATCH_SIB_CAP + 32 * s) 32 = cs[s])
    {cont : Digest → OracleComp World Bool}
    (hcont : ∀ (rt : Digest) (s' : MachineState),
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 355) →
      s'.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL →
      s'.getReg .x26 = state.getReg .x26 →
      readBuffer s' SCRATCH_VAL 32 = rt →
      (∀ a, a < 2 ^ 64 → a < SCRATCH_IO → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (cont rt) c) :
    CheckReach (520 * cur16.length + 35 + b) state
      (specMergeCapQGo 0 cur16 ls16 cs >>= cont)
      (4 * cur16.length + c) := by
  let s1025 := ckb_1024_1024.foldl execInstrBr state
  have h1025_pc : s1025.pc = BitVec.ofNat 64 (0x1000 + 4 * 1025) := by
    rw [pc_foldl_linear ckb_1024_1024 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have h1025_mem : ∀ a, s1025.getMem a = state.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_1024_1024 state a (by decide) (by simp)
  have h1025_reg : ∀ r, r ≠ .x20 → s1025.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_1024_1024 state r (reg_not_in_block ckb_1024_1024 [.x20] (by decide) r (by simpa using hr))
  have h1025_x20 : s1025.getReg .x20 = BitVec.ofNat 64 0 := by
    simp only [s1025, ckb_1024_1024, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  rw [show 520 * cur16.length + 35 + b = ckb_1024_1024.length + (4 * (130 * cur16.length + 8) + 2 + b) by change _ = 1 + _; ring]
  apply checkReach_linear ckb_1024_1024 ckbm_1024_1024 (by decide) (by decide) state hpc
    (fun i hi => by simp only [ckb_1024_1024, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  simpa only [↓reduceIte, List.drop_zero, Nat.sub_zero, Nat.mul_zero, Nat.add_zero] using
    ck_cap4_outer 4 0 rfl cur16 hcur_ne hcur_len hcur_lt lowBase ls16 cs 0 0 hlow_al hlow_lo hlow_hi hcs_bd
      (Nat.zero_le _) (Nat.zero_le _) (fun _ => by simpa using hls_avail) (by simpa using hcs_avail)
      s1025 h1025_pc ((h1025_reg .x19 (by decide)).trans hx19) h1025_x20
      ((h1025_reg .x21 (by decide)).trans hx21) ((h1025_reg .x23 (by decide)).trans hx23)
      (by simpa using (h1025_reg .x24 (by decide)).trans hx24)
      (by simpa using (h1025_reg .x25 (by decide)).trans hx25)
      ((h1025_reg .x27 (by decide)).trans hx27)
      (fun i hi => (h1025_mem _).trans (hidx i hi))
      (fun i hi => (read_digest_congr s1025 state _ (by unfold SCRATCH_VAL; omega) (fun _ _ => h1025_mem _)).trans (hval i hi))
      (fun s hs => (read_digest_congr s1025 state _ (by omega) (fun _ _ => h1025_mem _)).trans (hls s hs))
      (fun s hs => (read_digest_congr s1025 state _ (by unfold SCRATCH_SIB_CAP; omega) (fun _ _ => h1025_mem _)).trans (hcs s hs))
      (fun rt sF hF_pc hF_23 hF_26 hF_rt hF_in =>
        hcont rt sF hF_pc hF_23 (hF_26.trans (h1025_reg .x26 (by decide))) hF_rt
          (fun a ha hltIO => (hF_in a ha hltIO).trans (h1025_mem _)))

end CommitGolfCandidate
