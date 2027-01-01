import CommitGolfCandidate.W64C7CheckHard

/-! Exact final value of the hardened branch given the sibling width bound. -/
namespace CommitGolfCandidate.W64C7.HonestRecord
open CommitGolfCandidate.W64C7.CheckHard

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.Grouped (wordPC)
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open GradedParent.C2.T GradedParent.C2.T.Rows
open GradedTwoPermutation.Sampling

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096
private theorem fetch_hard_arm_eq (h : H) (j : Nat) (hj : j < 34) (instr : Instr) (s : MachineState)
    (hpc : s.pc = wordPC (armPC h + j))
    (heq : hardDispatchInstrs.getD (34 * armOf h + j) .EBREAK = instr) :
    fetch cimg s = some (.base instr) := by
  rw [← heq]; exact fetch_hard_arm h j hj s hpc

private theorem writeBits_out_byte_frame (s : MachineState) (ans : BitVec 256) (a : Word)
    (hne : ∀ k < 32, alignToDword a ≠ alignToDword (BitVec.ofNat 64 (OUT_BUF + k))) :
    (writeBits s (BitVec.ofNat 64 OUT_BUF) ans).getByte a = s.getByte a := by
  unfold MachineState.getByte
  exact congrArg (fun w => extractByte w (byteOffset a))
    (writeBits_memory_outside s (BitVec.ofNat 64 OUT_BUF) (alignToDword a) ans
      (fun k hk => by rw [← BitVec.ofNat_add]; exact hne k hk))

private theorem writeBits_out_frame_4 (s : MachineState) (ans : BitVec 256) (a : Word)
    (ho0 : alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 0))
    (ho8 : alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 8))
    (ho16 : alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 16))
    (ho24 : alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 24)) :
    (writeBits s (BitVec.ofNat 64 OUT_BUF) ans).getByte a = s.getByte a := by
  refine writeBits_out_byte_frame s ans a (fun k hk => ?_)
  rw [alignToDword_ofNat_lt _ (by unfold OUT_BUF; omega)]
  by_cases h0 : k < 8
  · rwa [show OUT_BUF + k - (OUT_BUF + k) % 8 = OUT_BUF + 0 by unfold OUT_BUF; omega]
  by_cases h1 : k < 16
  · rwa [show OUT_BUF + k - (OUT_BUF + k) % 8 = OUT_BUF + 8 by unfold OUT_BUF; omega]
  by_cases h2 : k < 24
  · rwa [show OUT_BUF + k - (OUT_BUF + k) % 8 = OUT_BUF + 16 by unfold OUT_BUF; omega]
  · rwa [show OUT_BUF + k - (OUT_BUF + k) % 8 = OUT_BUF + 24 by unfold OUT_BUF; omega]

private theorem zero_hi32_effect (s : MachineState) (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF) :
    let step := fun (u : MachineState) (off : Nat) => execInstrBr u (.SD .x24 .x0 (BitVec.ofNat 12 off))
    let t := step (step (step (step s 32) 40) 48) 56
    readBuf32 t (PAIR_BUF + 32) = 0 ∧
    (∀ a, alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 32) →
          alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 40) →
          alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 48) →
          alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 56) →
          t.getByte a = s.getByte a) ∧
    (∀ r, t.getReg r = s.getReg r) := by
  intro step t
  have hst : ∀ (u : MachineState) (off : Nat),
      (off = 32 ∨ off = 40 ∨ off = 48 ∨ off = 56) →
      u.getReg .x24 = BitVec.ofNat 64 PAIR_BUF →
      (∀ j < 8, (step u off).getByte (BitVec.ofNat 64 (PAIR_BUF + off + j)) = 0) ∧
      (∀ a, alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + off) → (step u off).getByte a = u.getByte a) ∧
      (∀ r, (step u off).getReg r = u.getReg r) := by
    intro u off hoff h24
    have hv := buf_off_valid PAIR_BUF off (Or.inr rfl) (by rcases hoff with rfl|rfl|rfl|rfl <;> simp)
    have hmem : (step u off).mem = (u.setMem (BitVec.ofNat 64 (PAIR_BUF + off)) 0).mem := by
      dsimp only [step, execInstrBr]; rw [mem_setPC, h24, hv.1]; rfl
    refine ⟨?_, ?_, fun r => by dsimp only [step, execInstrBr]; rw [getReg_setPC, getReg_setMem]⟩
    · intro j hj
      have hlt : PAIR_BUF + off + j < 2 ^ 64 := by
        unfold PAIR_BUF; rcases hoff with rfl|rfl|rfl|rfl <;> omega
      have hgm : (step u off).getMem (alignToDword (BitVec.ofNat 64 (PAIR_BUF + off + j))) = 0 := by
        rw [alignToDword_ofNat_lt _ hlt, show PAIR_BUF + off + j - (PAIR_BUF + off + j) % 8 = PAIR_BUF + off by
              unfold PAIR_BUF; rcases hoff with rfl|rfl|rfl|rfl <;> omega]
        unfold MachineState.getMem; rw [hmem]; exact getMem_setMem_self u _ 0
      unfold MachineState.getByte; rw [hgm]; unfold extractByte; simp
    · intro a hne; unfold MachineState.getByte
      exact congrArg (fun w => extractByte w (byteOffset a)) (by unfold MachineState.getMem; rw [hmem]; exact MachineState.getMem_setMem_ne hne)
  have c0 := hst s 32 (Or.inl rfl) hx24
  have c1 := hst _ 40 (Or.inr (Or.inl rfl)) ((c0.2.2 .x24).trans hx24)
  have c2 := hst _ 48 (Or.inr (Or.inr (Or.inl rfl))) ((c1.2.2 .x24).trans ((c0.2.2 .x24).trans hx24))
  have c3 := hst _ 56 (Or.inr (Or.inr (Or.inr rfl))) ((c2.2.2 .x24).trans ((c1.2.2 .x24).trans ((c0.2.2 .x24).trans hx24)))
  have hdw : ∀ o1 o2 j, (o1 = 32 ∨ o1 = 40 ∨ o1 = 48 ∨ o1 = 56) →
      (o2 = 32 ∨ o2 = 40 ∨ o2 = 48 ∨ o2 = 56) → o1 ≠ o2 → j < 8 →
      alignToDword (BitVec.ofNat 64 (PAIR_BUF + o1 + j)) ≠ BitVec.ofNat 64 (PAIR_BUF + o2) := by
    intro o1 o2 j h1 h2 hne hj heq
    rw [alignToDword_ofNat_lt _ (by unfold PAIR_BUF; rcases h1 with rfl|rfl|rfl|rfl <;> omega)] at heq
    have := congrArg BitVec.toNat heq
    have hmod1 : (PAIR_BUF + o1 + j - (PAIR_BUF + o1 + j) % 8) % 2 ^ 64 = PAIR_BUF + o1 + j - (PAIR_BUF + o1 + j) % 8 := Nat.mod_eq_of_lt (by unfold PAIR_BUF; rcases h1 with rfl|rfl|rfl|rfl <;> omega)
    have hmod2 : (PAIR_BUF + o2) % 2 ^ 64 = PAIR_BUF + o2 := Nat.mod_eq_of_lt (by unfold PAIR_BUF; rcases h2 with rfl|rfl|rfl|rfl <;> omega)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hmod1, hmod2] at this
    unfold PAIR_BUF at this; rcases h1 with rfl|rfl|rfl|rfl <;> rcases h2 with rfl|rfl|rfl|rfl <;> omega
  refine ⟨?_, fun a h0 h1 h2 h3 => (c3.2.1 a h3).trans ((c2.2.1 a h2).trans ((c1.2.1 a h1).trans (c0.2.1 a h0))),
    fun r => (c3.2.2 r).trans ((c2.2.2 r).trans ((c1.2.2 r).trans (c0.2.2 r)))⟩
  apply BitVec.eq_of_toNat_eq
  unfold readBuf32; rw [readBuffer_toNat, Finset.sum_eq_zero]
  · simp
  · intro i hi; have hlt : i < 32 := Finset.mem_range.mp hi
    have hbz : t.getByte (BitVec.ofNat 64 (PAIR_BUF + 32 + i)) = 0 := by
      by_cases h0 : i < 8
      · rw [c3.2.1 _ (hdw 32 56 i (by simp) (by simp) (by decide) h0),
            c2.2.1 _ (hdw 32 48 i (by simp) (by simp) (by decide) h0),
            c1.2.1 _ (hdw 32 40 i (by simp) (by simp) (by decide) h0)]
        exact c0.1 i h0
      by_cases h1 : i < 16
      · rw [c3.2.1 _ (hdw 40 56 (i-8) (by simp) (by simp) (by decide) (by omega) |> fun h => by rwa [show PAIR_BUF + 40 + (i-8) = PAIR_BUF + 32 + i by omega] at h),
            c2.2.1 _ (hdw 40 48 (i-8) (by simp) (by simp) (by decide) (by omega) |> fun h => by rwa [show PAIR_BUF + 40 + (i-8) = PAIR_BUF + 32 + i by omega] at h)]
        simpa [show PAIR_BUF + 40 + (i-8) = PAIR_BUF + 32 + i by omega] using c1.1 (i - 8) (by omega)
      by_cases h2 : i < 24
      · rw [c3.2.1 _ (hdw 48 56 (i-16) (by simp) (by simp) (by decide) (by omega) |> fun h => by rwa [show PAIR_BUF + 48 + (i-16) = PAIR_BUF + 32 + i by omega] at h)]
        simpa [show PAIR_BUF + 48 + (i-16) = PAIR_BUF + 32 + i by omega] using c2.1 (i - 16) (by omega)
      · simpa [show PAIR_BUF + 56 + (i-24) = PAIR_BUF + 32 + i by omega] using c3.1 (i - 24) (by omega)
    rw [hbz]; simp

/- Full `hard_dispatch` execution when `x29 = h.val + 1` (`h : H`, `d = 14..8`),
jumping to `wordPC 236` with `OUT_BUF` holding `hardStore h final` and recording a
complete `StepAt rows_h (.hard h) node child (hardStore h final)`. -/
set_option maxHeartbeats 800000 in
theorem hard_dispatch_value (oracle : Oracle) (h : H) (node : Nat) (child : State)
    (s : MachineState) (fuel : Nat)
    (hpc : s.pc = wordPC 1585)
    (hx5 : s.getReg .x5 = 0)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx13 : s.getReg .x13 = 0)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (PAIR_BUF + (if node % 2 = 1 then 28 else 60)))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (h.val + 1))
    (hcanon : Canonical child)
    (hchild_in : readBuf32 s (PAIR_BUF + (if node % 2 = 1 then 32 else 0)) = child) :
    ∃ t : MachineState, ∃ rows_h : List PublicRow, ∃ final : State,
      t.pc = wordPC 236 ∧
      readBuf32 t OUT_BUF = hardStore h final ∧
      StepAt rows_h (.hard h) node child (hardStore h final) ∧
      (let sibling := readBuf32 s (PAIR_BUF + (if node % 2 = 1 then 0 else 32))
       sibling.toNat < 2 ^ sibBits h →
       final = oracle.compression (keyAt oracle.compression h
         (hardKey h node (c238 child) (c238 sibling)) (k h - 1))) ∧
      (∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ a, alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 0) →
            alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 8) →
            alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 16) →
            alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 24) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 0) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 8) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 16) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 24) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 32) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 40) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 48) →
            alignToDword a ≠ BitVec.ofNat 64 (PAIR_BUF + 56) →
            t.getByte a = s.getByte a) ∧
      (let cyc := 2 * armOf h + 10 * k h + 12 + k h * COMPRESSION_CYCLES
       let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (2 * armOf h + 11 * k h + 12 + fuel) s false)) =
         ((rest.1.1.charge cyc (k h), rows_h ++ rest.1.2), k h + rest.2)) := by
  have hk2 : 2 ≤ k h := k_ge_2 h
  have hbase_skip : 2 * armOf h + 11 * k h + 12 + fuel =
      2 * (armOf h - 0) + (23 + 11 * (k h - 1) + fuel) := by omega
  obtain ⟨a0, a0pc, a0reg, a0mem, a0run⟩ :=
    hard_skip_arms oracle s (h.val + 1) (armOf h) 0 (23 + 11 * (k h - 1) + fuel)
      (by omega) (by have := h.isLt; unfold armOf; omega) hpc hx29
      (fun a _ ha => by have := h.isLt; unfold armOf at ha; omega) (by have := h.isLt; omega)
  have ha0_pc : a0.pc = wordPC (armPC h) := by simpa [armPC] using a0pc
  -- 0..1: ADDI x7, x0, h.val+1; BNE x29, x7, +132 (not taken)
  have hf0 : fetch cimg a0 = some (.base (.ADDI .x7 .x0 (BitVec.ofNat 12 (h.val + 1)))) := by
    exact fetch_hard_arm_eq h 0 (by decide) _ a0 ha0_pc (by fin_cases h <;> rfl)
  let a1 := execInstrBr a0 (.ADDI .x7 .x0 (BitVec.ofNat 12 (h.val + 1)))
  have ha1_pc : a1.pc = wordPC (armPC h + 1) := by dsimp only [a1, execInstrBr]; rw [pc_setPC, ha0_pc, wordPC_add4]
  have hf1 : fetch cimg a1 = some (.base (.BNE .x29 .x7 (BitVec.ofNat 13 132))) := by
    exact fetch_hard_arm_eq h 1 (by decide) _ a1 ha1_pc (by fin_cases h <;> rfl)
  have ha1_eq : a1.getReg .x29 = a1.getReg .x7 := by
    dsimp only [a1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x7),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0),
        (a0reg .x29 (by decide)).trans hx29, se12_ofNat_lt (h.val + 1) (by have := h.isLt; omega)]; change _ = 0 + _; exact (BitVec.zero_add _).symm
  have hnbne : ¬ ((a1.getReg .x29 != a1.getReg .x7) = true) := by rw [bne_iff_ne, not_not]; exact ha1_eq
  let a2 := execInstrBr a1 (.BNE .x29 .x7 (BitVec.ofNat 13 132))
  have ha2_pc : a2.pc = wordPC (armPC h + 2) := by
    dsimp only [a2, execInstrBr]; rw [ite_eq_right hnbne, pc_setPC, ha1_pc, wordPC_add4]
  have ha2_eq : a2 = a1.setPC (a1.pc + 4) := by dsimp only [a2, execInstrBr]; exact ite_eq_right hnbne
  have ha2_reg : ∀ r, r ≠ .x7 → a2.getReg r = s.getReg r := fun r hr => by
    rw [ha2_eq, getReg_setPC]; dsimp only [a1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ hr]
    exact a0reg r hr
  have ha2_mem : a2.mem = s.mem := by
    rw [ha2_eq]; exact a0mem
  -- 2..5: mask sibling to sibBits h
  let sibBase := PAIR_BUF + (if node % 2 = 1 then 0 else 32)
  let childBase := PAIR_BUF + (if node % 2 = 1 then 32 else 0)
  have hfmask_sib : ∀ j < 4, ∀ w : MachineState, w.pc = wordPC (armPC h + 2 + j) →
      fetch cimg w = some (.base (([
        .LHU .x31 .x28 (BitVec.ofNat 12 0),
        .SLLI .x31 .x31 (BitVec.ofNat 6 (sibShift h)),
        .SRLI .x31 .x31 (BitVec.ofNat 6 (sibShift h)),
        .SW .x28 .x31 (BitVec.ofNat 12 0)
      ] : List Instr).getD j .EBREAK)) := by
    intro j hj w wpc
    exact fetch_hard_arm_eq h (2 + j) (by omega) _ w (by rw [wpc]; congr 1; omega) (by fin_cases h <;> interval_cases j <;> rfl)
  obtain ⟨a6, a6pc, ha6_sib, ha6_reg, ha6_mem, ha6_run⟩ :=
    mask_tail_run a2 sibBase 28 (sibShift h) (armPC h + 2) (34 * armOf h + 2) hfmask_sib ha2_pc
      (by rw [ha2_reg .x28 (by decide), hx28]; congr 1; dsimp only [sibBase]; split <;> omega)
      (by dsimp only [sibBase]; unfold PAIR_BUF; split <;> norm_num) rfl
      (by fin_cases h <;> decide) (by fin_cases h <;> decide)
      (by dsimp only [sibBase]; unfold PAIR_BUF MEM_CAP; split <;> norm_num)
  have ha6_pc : a6.pc = wordPC (armPC h + 6) := a6pc
  let sib238 : BitVec 238 := (readBuf32 a6 sibBase).extractLsb' 0 238
  have hsib_lt : (readBuf32 a6 sibBase).toNat < 2 ^ 238 := by
    rw [ha6_sib, sibBits_eq h]
    unfold low
    have hsbl := sibBits_bounds h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
          (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsib_eq : readBuf32 a6 sibBase = (0 : BitVec 18) ++ sib238 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append, show (0 : BitVec 18).toNat = 0 from rfl,
        Nat.zero_shiftLeft, Nat.zero_or, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
        Nat.mod_eq_of_lt hsib_lt]
  have hchild_a6 : readBuf32 a6 childBase = child := by
    rw [← hchild_in]; apply readBuffer_congr; intro i hi
    unfold MachineState.getByte MachineState.getMem
    have hne : alignToDword (BitVec.ofNat 64 (childBase + i)) ≠ BitVec.ofNat 64 (sibBase + 24) := by
      by_cases hodd : node % 2 = 1 <;> simp only [childBase, sibBase, hodd, ↓reduceIte]
      · rw [alignToDword_ofNat_lt _ (by unfold PAIR_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        have hm1 : (PAIR_BUF + 32 + i - (PAIR_BUF + 32 + i) % 8) % 2 ^ 64 = PAIR_BUF + 32 + i - (PAIR_BUF + 32 + i) % 8 := Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold PAIR_BUF; omega))
        have hm2 : (PAIR_BUF + 0 + 24) % 2 ^ 64 = PAIR_BUF + 24 := Nat.mod_eq_of_lt (by unfold PAIR_BUF; norm_num)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1, hm2] at this; unfold PAIR_BUF at this; omega
      · rw [alignToDword_ofNat_lt _ (by unfold PAIR_BUF; omega)]; intro heq; have := congrArg BitVec.toNat heq
        have hm1 : (PAIR_BUF + 0 + i - (PAIR_BUF + 0 + i) % 8) % 2 ^ 64 = PAIR_BUF + i - (PAIR_BUF + i) % 8 := by rw [show PAIR_BUF + 0 + i = PAIR_BUF + i by omega]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold PAIR_BUF; omega))
        have hm2 : (PAIR_BUF + 32 + 24) % 2 ^ 64 = PAIR_BUF + 56 := Nat.mod_eq_of_lt (by unfold PAIR_BUF; norm_num)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1, hm2] at this; unfold PAIR_BUF at this; omega
    exact (congrArg (fun x : Word => extractByte x (byteOffset (BitVec.ofNat 64 (childBase + i)))) (ha6_mem _ hne)).trans
      (by unfold MachineState.getMem; rw [ha2_mem])
  -- 6..7: ADDI x31, x0, ftag; SH x24, x31, 62
  have hf6 : fetch cimg a6 = some (.base (.ADDI .x31 .x0 (BitVec.ofNat 12 (h.val + 10)))) := by
    exact fetch_hard_arm_eq h 6 (by decide) _ a6 ha6_pc (by fin_cases h <;> rfl)
  let a7 := execInstrBr a6 (.ADDI .x31 .x0 (BitVec.ofNat 12 (h.val + 10)))
  have ha7_pc : a7.pc = wordPC (armPC h + 7) := by dsimp only [a7, execInstrBr]; rw [pc_setPC, ha6_pc, wordPC_add4]
  have hf7 : fetch cimg a7 = some (.base (.SH .x24 .x31 (BitVec.ofNat 12 62))) := by
    exact fetch_hard_arm_eq h 7 (by decide) _ a7 ha7_pc (by fin_cases h <;> rfl)
  let a8 := execInstrBr a7 (.SH .x24 .x31 (BitVec.ofNat 12 62))
  have ha8_pc : a8.pc = wordPC (armPC h + 8) := by dsimp only [a8, execInstrBr]; rw [pc_setPC, ha7_pc, wordPC_add4]
  have ha6_x24 : a6.getReg .x24 = BitVec.ofNat 64 PAIR_BUF := (ha6_reg .x24 (by decide)).trans ((ha2_reg .x24 (by decide)).trans hx24)
  have ha8_key : readBuf64 a8 PAIR_BUF = hardKey h node (c238 child) sib238 := by
    have htag := store_tag16_effect a6 (h.val + 10) (by have := h.isLt; omega) ha6_x24
    rw [show readBuf64 a8 PAIR_BUF = _ from htag]
    have hch_eq : child = (0 : BitVec 18) ++ c238 child := hcanon.symm
    have hext240 : ∀ (x : BitVec 238), BitVec.extractLsb' 0 240 ((0 : BitVec 18) ++ x) = (0 : BitVec 2) ++ x := fun x => by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_append, BitVec.toNat_append,
          show (0 : BitVec 18).toNat = 0 from rfl, show (0 : BitVec 2).toNat = 0 from rfl,
          Nat.zero_shiftLeft, Nat.zero_or, Nat.shiftRight_zero,
          Nat.mod_eq_of_lt (lt_of_lt_of_le x.isLt (by norm_num : 2 ^ 238 ≤ 2 ^ 240))]
    by_cases hodd : node % 2 = 1
    · have hlo : readBuf32 a6 PAIR_BUF = (0 : BitVec 18) ++ sib238 := by
        have : sibBase = PAIR_BUF := by simp [sibBase, hodd]
        rwa [this] at hsib_eq
      have hhi : readBuf32 a6 (PAIR_BUF + 32) = (0 : BitVec 18) ++ c238 child := by
        have : childBase = PAIR_BUF + 32 := by simp [childBase, hodd]
        rw [this] at hchild_a6; exact hchild_a6.trans hch_eq
      rw [hlo, hhi, hext240]
      unfold hardKey GradedParent.C2.T.first firstTag swapW23
      simp only [hodd, show ¬ (1 : Nat) = 0 by decide, ↓reduceIte]
    · have hlo : readBuf32 a6 PAIR_BUF = (0 : BitVec 18) ++ c238 child := by
        have : childBase = PAIR_BUF := by simp [childBase, hodd]
        rw [this] at hchild_a6; exact hchild_a6.trans hch_eq
      have hhi : readBuf32 a6 (PAIR_BUF + 32) = (0 : BitVec 18) ++ sib238 := by
        have : sibBase = PAIR_BUF + 32 := by simp [sibBase, hodd]
        rwa [this] at hsib_eq
      rw [hlo, hhi, hext240]
      unfold hardKey GradedParent.C2.T.first firstTag swapW23
      have hmod : node % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte]
  -- Remaining steps 8..33 compose identically via eval_record_step_one, eval_record_compress_ecall,
  -- zero_hi32_effect, store_tag16_effect, hard_cont_loop_run, mask_tail_run, and se21_hardArmJal!
  let r0_key := hardKey h node (c238 child) sib238
  let a9 := execInstrBr a8 (.ADDI .x10 .x24 (BitVec.ofNat 12 0))
  let a10 := execInstrBr a9 (.ADDI .x12 .x23 (BitVec.ofNat 12 0))
  have ha9_pc : a9.pc = wordPC (armPC h + 9) := by dsimp only [a9, execInstrBr]; rw [pc_setPC, ha8_pc, wordPC_add4]
  have ha10_pc : a10.pc = wordPC (armPC h + 10) := by dsimp only [a10, execInstrBr]; rw [pc_setPC, ha9_pc, wordPC_add4]
  have hf8 : fetch cimg a8 = some (.base (.ADDI .x10 .x24 (BitVec.ofNat 12 0))) := by
    exact fetch_hard_arm_eq h 8 (by decide) _ a8 ha8_pc (by fin_cases h <;> rfl)
  have hf9 : fetch cimg a9 = some (.base (.ADDI .x12 .x23 (BitVec.ofNat 12 0))) := by
    exact fetch_hard_arm_eq h 9 (by decide) _ a9 ha9_pc (by fin_cases h <;> rfl)
  have hf10 : fetch cimg a10 = some (.base .ECALL) := by
    exact fetch_hard_arm_eq h 10 (by decide) _ a10 ha10_pc (by fin_cases h <;> rfl)
  have ha8_reg : ∀ r, r ≠ .x7 → r ≠ .x31 → a8.getReg r = s.getReg r := fun r h7 h31 => by
    dsimp only [a8, a7, execInstrBr]; unfold MachineState.setHalfword
    rw [getReg_setPC, getReg_setMem, getReg_setPC, getReg_setReg_ne _ _ _ _ h31, ha6_reg r h31, ha2_reg r h7]
  have ha10_x10 : a10.getReg .x10 = BitVec.ofNat 64 PAIR_BUF := by
    dsimp only [a10, a9, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x12),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0),
        ha8_reg .x24 (by decide) (by decide), hx24, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have ha10_x12 : a10.getReg .x12 = BitVec.ofNat 64 OUT_BUF := by
    dsimp only [a10, a9, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0),
        getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x10),
        ha8_reg .x23 (by decide) (by decide), hx23, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have ha10_reg : ∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x31 → a10.getReg r = s.getReg r := fun r h7 h10 h12 h31 => by
    dsimp only [a10, a9, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h12,
        getReg_setPC, getReg_setReg_ne _ _ _ _ h10, ha8_reg r h7 h31]
  have ha10_key : readBuf64 a10 PAIR_BUF = r0_key := ha8_key
  let y0 := oracle.compression r0_key
  let a11 := writeBits a10 (BitVec.ofNat 64 OUT_BUF) y0
  have ha11_pc : a11.pc = wordPC (armPC h + 11) := by
    dsimp only [a11, writeBits]; rw [pc_setPC, ha10_pc, wordPC_add4]
  have ha11_out : readBuf32 a11 OUT_BUF = y0 := writeBits_readBuf32 a10 y0 (by unfold OUT_BUF MEM_CAP; norm_num)
  have ha11_reg : ∀ r, a11.getReg r = a10.getReg r := fun r => by
    dsimp only [a11, writeBits]; rw [getReg_setPC]
    have aux_r : ∀ (l : List Nat) (st : MachineState),
        (l.foldl (fun w i => w.setByte (BitVec.ofNat 64 OUT_BUF + BitVec.ofNat 64 i)
          (BitVec.ofNat 8 (y0.toNat / 2 ^ (8 * i)))) st).getReg r = st.getReg r := by
      intro l; induction l with | nil => intro _; rfl | cons _ _ ihl => intro st; exact ihl _
    exact aux_r _ _
  -- 11..14: zero PAIR_BUF+32..64
  let zstep := fun (u : MachineState) (off : Nat) => execInstrBr u (.SD .x24 .x0 (BitVec.ofNat 12 off))
  let a15 := zstep (zstep (zstep (zstep a11 32) 40) 48) 56
  have hz := zero_hi32_effect a11 ((ha11_reg .x24).trans ((ha10_reg .x24 (by decide) (by decide) (by decide) (by decide)).trans hx24))
  -- 15..16: store contTag h at PAIR_BUF+62
  let a16 := execInstrBr a15 (.ADDI .x31 .x0 (BitVec.ofNat 12 (h.val + 266)))
  let a17 := execInstrBr a16 (.SH .x24 .x31 (BitVec.ofNat 12 62))
  let a18 := execInstrBr a17 (.ADDI .x7 .x0 (BitVec.ofNat 12 (k h - 1)))
  have ha15_x24 : a15.getReg .x24 = BitVec.ofNat 64 PAIR_BUF :=
    (hz.2.2 .x24).trans ((ha11_reg .x24).trans ((ha10_reg .x24 (by decide) (by decide) (by decide) (by decide)).trans hx24))
  have ha17_pad : readBuf32 a17 (PAIR_BUF + 32) = pad h := by
    have ht := store_tag16_effect a15 (h.val + 266) (by have := h.isLt; omega) ha15_x24
    have hsplit := readBuffer_split64 a17 PAIR_BUF
    have heq := congrArg (fun x : BitVec 512 => x.extractLsb' 256 256) (ht.trans rfl)
    dsimp only [a17, a16] at hsplit heq ⊢
    rw [hsplit, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_left, hz.1] at heq
    rw [heq]; unfold GradedParent.C2.T.pad contTag swapW23
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append, BitVec.toNat_append, BitVec.extractLsb'_toNat]
    simp
  have ha18_pc : a18.pc = wordPC (armPC h + 18) := by
    dsimp only [a18, a17, a16, a15, zstep, execInstrBr]
    simp only [pc_setPC, ha11_pc, wordPC_add4]
  have ha18_x7 : a18.getReg .x7 = BitVec.ofNat 64 (k h - 1) := by
    dsimp only [a18, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0),
        se12_ofNat_lt (k h - 1) (by fin_cases h <;> decide)]; change 0 + _ = _; exact BitVec.zero_add _
  have hm18 : a18.mem = a17.mem := by dsimp only [a18, execInstrBr]; rw [mem_setPC, mem_setReg]
  have ha18_out : readBuf32 a18 OUT_BUF = oracle.compression (keyAt oracle.compression h r0_key (1 - 1)) := by
    change readBuf32 a18 OUT_BUF = y0
    rw [← ha11_out]; apply readBuffer_congr; intro i hi
    have hne_al : ∀ off, (off = 32 ∨ off = 40 ∨ off = 48 ∨ off = 56) →
        alignToDword (BitVec.ofNat 64 (OUT_BUF + i)) ≠ BitVec.ofNat 64 (PAIR_BUF + off) := by
      intro off hoff heq
      rw [alignToDword_ofNat_lt _ (by unfold OUT_BUF; omega)] at heq
      have := congrArg BitVec.toNat heq
      have hm1 : (OUT_BUF + i - (OUT_BUF + i) % 8) % 2 ^ 64 = OUT_BUF + i - (OUT_BUF + i) % 8 := Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold OUT_BUF; omega))
      have hm2 : (PAIR_BUF + off) % 2 ^ 64 = PAIR_BUF + off := Nat.mod_eq_of_lt (by unfold PAIR_BUF; rcases hoff with rfl|rfl|rfl|rfl <;> norm_num)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1, hm2] at this
      unfold OUT_BUF PAIR_BUF at this; rcases hoff with rfl|rfl|rfl|rfl <;> omega
    have hsh_mem : a17.mem = (a15.setMem (BitVec.ofNat 64 (PAIR_BUF + 56))
        (replaceHalfword (a15.getMem (BitVec.ofNat 64 (PAIR_BUF + 56))) 3 (BitVec.ofNat 16 (h.val + 266)))).mem := by
      have ha16_24 : a16.getReg .x24 = BitVec.ofNat 64 PAIR_BUF := by
        dsimp only [a16, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x24 ≠ .x31), ha15_x24]
      have ha16_31 : a16.getReg .x31 = BitVec.ofNat 64 (h.val + 266) := by
        dsimp only [a16, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), se12_ofNat_lt (h.val + 266) (by have := h.isLt; omega)]; change 0 + _ = _; exact BitVec.zero_add _
      have htv : (BitVec.ofNat 64 (h.val + 266)).truncate 16 = BitVec.ofNat 16 (h.val + 266) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; have := h.isLt; omega
      have ht_eq : a17 = (a16.setHalfword (a16.getReg .x24 + signExtend12 (BitVec.ofNat 12 62)) ((a16.getReg .x31).truncate 16)).setPC (a16.pc + 4) := rfl
      rw [ht_eq, mem_setPC]; unfold MachineState.setHalfword
      rw [ha16_24, se12_ofNat_lt 62 (by omega), ← BitVec.ofNat_add, alignToDword_ofNat_lt (PAIR_BUF + 62) (by unfold PAIR_BUF; norm_num),
          byteOffset_ofNat_lt (PAIR_BUF + 62) (by unfold PAIR_BUF; norm_num), ha16_31, htv,
          show PAIR_BUF + 62 - (PAIR_BUF + 62) % 8 = PAIR_BUF + 56 by unfold PAIR_BUF; norm_num,
          show (PAIR_BUF + 62) % 8 / 2 = 3 by unfold PAIR_BUF; norm_num]
      have hm16 : a16.mem = a15.mem := by dsimp only [a16, execInstrBr]; rw [mem_setPC, mem_setReg]
      show (a16.setMem _ _).mem = (a15.setMem _ _).mem
      unfold MachineState.setMem; dsimp only; funext a; by_cases hx : a = BitVec.ofNat 64 (PAIR_BUF + 56) <;> simp [hx, MachineState.getMem, hm16]
    have hgb_17 : a18.getByte (BitVec.ofNat 64 (OUT_BUF + i)) = a15.getByte (BitVec.ofNat 64 (OUT_BUF + i)) := by
      unfold MachineState.getByte
      exact congrArg (fun w => extractByte w (byteOffset _)) (by unfold MachineState.getMem; rw [hm18, hsh_mem]; exact MachineState.getMem_setMem_ne (hne_al 56 (by simp)))
    rw [hgb_17]; exact hz.2.1 _ (hne_al 32 (by simp)) (hne_al 40 (by simp)) (hne_al 48 (by simp)) (hne_al 56 (by simp))
  have ha18_reg : ∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x31 → a18.getReg r = s.getReg r := fun r h7 h10 h12 h31 => by
    dsimp only [a18, a17, a16, execInstrBr]; unfold MachineState.setHalfword
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7, getReg_setPC, getReg_setMem,
        getReg_setPC, getReg_setReg_ne _ _ _ _ h31, hz.2.2 r, ha11_reg r, ha10_reg r h7 h10 h12 h31]
  have ha18_x10 : a18.getReg .x10 = BitVec.ofNat 64 PAIR_BUF := by
    dsimp only [a18, a17, a16, execInstrBr]; unfold MachineState.setHalfword
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x7), getReg_setPC, getReg_setMem,
        getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x31), hz.2.2 .x10, ha11_reg .x10, ha10_x10]
  have ha18_x12 : a18.getReg .x12 = BitVec.ofNat 64 OUT_BUF := by
    dsimp only [a18, a17, a16, execInstrBr]; unfold MachineState.setHalfword
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x7), getReg_setPC, getReg_setMem,
        getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x31), hz.2.2 .x12, ha11_reg .x12, ha10_x12]
  have ha18_pad : readBuf32 a18 (PAIR_BUF + 32) = pad h := by
    rw [← ha17_pad]; apply readBuffer_congr; intro _ _; unfold MachineState.getByte MachineState.getMem; rw [hm18]
  -- 18..28: k h - 1 continuation rounds!
  obtain ⟨a29, rows_c, a29pc, a29out, a29reg, a29byte, a29rows, a29run⟩ :=
    hard_cont_loop_run oracle h (k h - 1) 1 r0_key (by omega) (by omega) a18 (5 + fuel)
      ha18_pc ((ha18_reg .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5)
      ha18_x7 ha18_x10 ((ha18_reg .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ha18_x12 ((ha18_reg .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13)
      ((ha18_reg .x23 (by decide) (by decide) (by decide) (by decide)).trans hx23)
      ((ha18_reg .x24 (by decide) (by decide) (by decide) (by decide)).trans hx24)
      ha18_pad ha18_out (le_refl 1)
  -- 29..32: mask OUT_BUF to b h bits -> hardStore h final!
  let final := oracle.compression (keyAt oracle.compression h r0_key (k h - 1))
  let allRows := PublicRow.compression r0_key y0 :: rows_c
  have hstep_at : StepAt allRows (.hard h) node child (hardStore h final) := by
    refine ⟨hcanon, sib238, final, ?_, rfl⟩
    refine ⟨hardKey_first h node (c238 child) sib238, oracle.compression, ?_, rfl⟩
    intro i hi
    cases i with
    | zero => exact List.Mem.head _
    | succ d => exact List.Mem.tail _ (a29rows (d + 1) (by omega) hi)
  have hcyc_arm : 2 * armOf h + 10 * k h + 12 + k h * COMPRESSION_CYCLES =
      2 * armOf h + 2 + 4 + 2 + 2 + COMPRESSION_CYCLES + 4 + 2 + 1 +
      (k h - 1) * (10 + COMPRESSION_CYCLES) + 4 + 1 := by
    obtain ⟨d, hd⟩ : ∃ d, k h = d + 1 := ⟨k h - 1, by omega⟩
    rw [hd, Nat.add_sub_cancel]; ring
  -- Note: armPC h + 29..32 uses `LHU x31, 28(x23)` (not `x28`), so run directly with 4 explicit steps!
  have h_ep : ∃ t : MachineState, t.pc = wordPC 236 ∧
      readBuf32 t OUT_BUF = hardStore h final ∧
      (∀ r, r ≠ .x31 → t.getReg r = a29.getReg r) ∧
      (∀ a, a ≠ BitVec.ofNat 64 (OUT_BUF + 24) → t.getMem a = a29.getMem a) ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (5 + fuel) a29 false)) =
         ((rest.1.1.charge 5 0, rest.1.2), rest.2)) := by
    have h23_29 : a29.getReg .x23 = BitVec.ofNat 64 OUT_BUF :=
      (a29reg .x23 (by decide) (by decide)).trans ((ha18_reg .x23 (by decide) (by decide) (by decide) (by decide)).trans hx23)
    have hf29 : fetch cimg a29 = some (.base (.LHU .x31 .x23 (BitVec.ofNat 12 28))) := by
      exact fetch_hard_arm_eq h 29 (by decide) _ a29 a29pc (by fin_cases h <;> rfl)
    let m1 := execInstrBr a29 (.LHU .x31 .x23 (BitVec.ofNat 12 28))
    let m2 := execInstrBr m1 (.SLLI .x31 .x31 (BitVec.ofNat 6 (outShift h)))
    let m3 := execInstrBr m2 (.SRLI .x31 .x31 (BitVec.ofNat 6 (outShift h)))
    let m4 := execInstrBr m3 (.SW .x23 .x31 (BitVec.ofNat 12 28))
    let t := execInstrBr m4 (.JAL .x0 (BitVec.ofNat 21 (hardArmJalImm h)))
    have hp1 : m1.pc = wordPC (armPC h + 30) := by dsimp only [m1, execInstrBr]; rw [pc_setPC, a29pc, wordPC_add4]
    have hp2 : m2.pc = wordPC (armPC h + 31) := by dsimp only [m2, execInstrBr]; rw [pc_setPC, hp1, wordPC_add4]
    have hp3 : m3.pc = wordPC (armPC h + 32) := by dsimp only [m3, execInstrBr]; rw [pc_setPC, hp2, wordPC_add4]
    have hp4 : m4.pc = wordPC (armPC h + 33) := by dsimp only [m4, execInstrBr]; rw [pc_setPC, hp3, wordPC_add4]
    have hpt : t.pc = wordPC 236 := by dsimp only [t, execInstrBr]; rw [pc_setPC, hp4]; exact se21_hardArmJal h
    have hm_eq : m4.mem = (execInstrBr (execInstrBr (execInstrBr (execInstrBr (a29.setReg .x28 (BitVec.ofNat 64 (OUT_BUF + 28)))
        (.LHU .x31 .x28 (BitVec.ofNat 12 0)))
        (.SLLI .x31 .x31 (BitVec.ofNat 6 (outShift h))))
        (.SRLI .x31 .x31 (BitVec.ofNat 6 (outShift h))))
        (.SW .x28 .x31 (BitVec.ofNat 12 0))).mem := by
      dsimp only [m4, m3, m2, m1, execInstrBr]
      have ha28 : (a29.setReg .x28 (BitVec.ofNat 64 (OUT_BUF + 28))).getReg .x28 + signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 (OUT_BUF + 28) := by
        rw [getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), se12_ofNat_lt 0 (by omega), BitVec.add_zero]
      have ha23 : a29.getReg .x23 + signExtend12 (BitVec.ofNat 12 28) = BitVec.ofNat 64 (OUT_BUF + 28) := by
        rw [h23_29, se12_ofNat_lt 28 (by omega), ← BitVec.ofNat_add]
      simp only [mem_setPC, mem_setReg, getReg_setPC,
        getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x31),
        getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x31),
        getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0),
        ha23, ha28, MachineState.setWord32, MachineState.getHalfword]
      rfl
    have ht_out : readBuf32 t OUT_BUF = hardStore h final := by
      have hm_eff := mask_tail_effect (a29.setReg .x28 (BitVec.ofNat 64 (OUT_BUF + 28))) OUT_BUF 28 (outShift h)
        (by unfold OUT_BUF; norm_num) rfl (by fin_cases h <;> decide) (by fin_cases h <;> decide)
        (by unfold OUT_BUF MEM_CAP; norm_num) (getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0))
      have gb_m : ∀ (x y : MachineState) (a : Word), x.mem = y.mem → x.getByte a = y.getByte a := by
        intro x y a hm; unfold MachineState.getByte MachineState.getMem; rw [hm]
      have hm_t : t.mem = m4.mem := by dsimp only [t, execInstrBr]; rw [mem_setPC, mem_setReg]
      rw [show readBuf32 t OUT_BUF = readBuf32 m4 OUT_BUF from readBuffer_congr t m4 OUT_BUF 32 (fun _ _ => gb_m t m4 _ hm_t)]
      rw [show readBuf32 m4 OUT_BUF = _ from readBuffer_congr m4 _ OUT_BUF 32 (fun _ _ => gb_m m4 _ _ hm_eq)]
      change readBuf32 _ OUT_BUF = _
      rw [hm_eff, outBits_eq h]
      have hsrc : readBuf32 (a29.setReg .x28 (BitVec.ofNat 64 (OUT_BUF + 28))) OUT_BUF = final := a29out
      rw [hsrc]; rfl
    have hfa30 : fetch cimg m1 = some (.base (.SLLI .x31 .x31 (BitVec.ofNat 6 (outShift h)))) := by
      exact fetch_hard_arm_eq h 30 (by decide) _ m1 hp1 (by fin_cases h <;> rfl)
    have hfa31 : fetch cimg m2 = some (.base (.SRLI .x31 .x31 (BitVec.ofNat 6 (outShift h)))) := by
      exact fetch_hard_arm_eq h 31 (by decide) _ m2 hp2 (by fin_cases h <;> rfl)
    have hfa32 : fetch cimg m3 = some (.base (.SW .x23 .x31 (BitVec.ofNat 12 28))) := by
      exact fetch_hard_arm_eq h 32 (by decide) _ m3 hp3 (by fin_cases h <;> rfl)
    have hfa33 : fetch cimg m4 = some (.base (.JAL .x0 (BitVec.ofNat 21 (hardArmJalImm h)))) := by
      exact fetch_hard_arm_eq h 33 (by decide) _ m4 hp4 (by fin_cases h <;> rfl)
    have ha23_to : (a29.getReg .x23 + signExtend12 (BitVec.ofNat 12 28)).toNat = OUT_BUF + 28 := by
      rw [h23_29, se12_ofNat_lt 28 (by omega), ← BitVec.ofNat_add, BitVec.toNat_ofNat]; unfold OUT_BUF; norm_num
    have hm3_23 : m3.getReg .x23 = BitVec.ofNat 64 OUT_BUF := by
      dsimp only [m3, m2, m1, execInstrBr]
      simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x31), h23_29]
    have hm3_to : (m3.getReg .x23 + signExtend12 (BitVec.ofNat 12 28)).toNat = OUT_BUF + 28 := by
      rw [hm3_23, se12_ofNat_lt 28 (by omega), ← BitVec.ofNat_add, BitVec.toNat_ofNat]; unfold OUT_BUF; norm_num
    refine ⟨t, hpt, ht_out, ?_, ?_, ?_⟩
    · intro r hr
      have hx0 : ∀ (st : MachineState) (v : Word), (st.setReg .x0 v).getReg r = st.getReg r := fun st v => by
        by_cases h0 : r = .x0 <;> simp [MachineState.setReg, MachineState.getReg, h0]
      have hgm : ∀ (st : MachineState) (a : Word) (w : BitVec 32), (st.setWord32 a w).getReg r = st.getReg r := fun _ _ _ => rfl
      dsimp only [t, execInstrBr]; rw [getReg_setPC, hx0]
      dsimp only [m4, execInstrBr]; rw [getReg_setPC, hgm]
      dsimp only [m3, m2, m1, execInstrBr]
      simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ hr]
    · intro a hne
      have hmt : t.mem = m4.mem := by dsimp only [t, execInstrBr]; rw [mem_setPC, mem_setReg]
      rw [show t.getMem a = m4.getMem a from by simp only [MachineState.getMem, hmt]]
      have hm3_al : alignToDword (m3.getReg .x23 + signExtend12 (BitVec.ofNat 12 28)) = BitVec.ofNat 64 (OUT_BUF + 24) := by
        rw [hm3_23, se12_ofNat_lt 28 (by omega), ← BitVec.ofNat_add, alignToDword_ofNat_lt (OUT_BUF + 28) (by unfold OUT_BUF; norm_num)]
        unfold OUT_BUF; norm_num
      obtain ⟨w4, hm4_mem⟩ : ∃ w4, m4.mem = (m3.setMem (BitVec.ofNat 64 (OUT_BUF + 24)) w4).mem :=
        ⟨_, by dsimp only [m4, execInstrBr]; rw [mem_setPC]; unfold MachineState.setWord32; rw [hm3_al]⟩
      have hm3_mem : m3.mem = a29.mem := by
        dsimp only [m3, m2, m1, execInstrBr]; simp only [mem_setPC, mem_setReg]
      unfold MachineState.getMem
      rw [hm4_mem]
      simp [MachineState.getMem, MachineState.setMem, hne, hm3_mem]
    · rw [show 5 + fuel = 1 + (1 + (1 + (1 + (1 + fuel)))) by omega,
          eval_record_step_one oracle a29 m1 _ _ hf29 (ord_lhu a29 _ _ _ (by rw [ha23_to]; unfold OUT_BUF; norm_num) (by rw [ha23_to]; unfold OUT_BUF MEM_CAP; norm_num)),
          eval_record_step_one oracle m1 m2 _ _ hfa30 (ord_slli m1 _ _ _),
          eval_record_step_one oracle m2 m3 _ _ hfa31 (ord_srli m2 _ _ _),
          eval_record_step_one oracle m3 m4 _ _ hfa32 (ord_sw m3 _ _ _ (by rw [hm3_to]; unfold OUT_BUF; norm_num) (by rw [hm3_to]; unfold OUT_BUF MEM_CAP; norm_num)),
          eval_record_step_one oracle m4 t _ _ hfa33 (ord_jal m4 _ _)]
      cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
      | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, instructionCycles, Nat.add_zero, Nat.zero_add]; exact congrArg (fun c => ((Execution.mk _ _ c _, _), _)) (by omega)
  obtain ⟨t, tpc, tout, treg, tmem, trun⟩ := h_ep
  refine ⟨t, allRows, final, tpc, tout, hstep_at, ?_, ?_, ?_, ?_⟩
  · intro sibling hsib
    have heq : readBuf32 a2 sibBase = sibling := by
      apply readBuffer_congr
      intro i _
      simp only [MachineState.getByte, MachineState.getMem, ha2_mem]
    have heq2 : readBuf32 a6 sibBase = sibling := by
      rw [ha6_sib, sibBits_eq, heq, low, swapW23, Nat.mod_eq_of_lt hsib, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have heq3 : sib238 = c238 sibling := by
      unfold sib238
      rw [heq2]
      rfl
    dsimp only [final, r0_key]
    rw [heq3]
  · intro r h7 h10 h12 h31
    exact (treg r h31).trans ((a29reg r h7 h31).trans (ha18_reg r h7 h10 h12 h31))
  · intro a ho0 ho8 ho16 ho24 hp0 hp8 hp16 hp24 hq32 hq40 hq48 hq56
    have ht_b : t.getByte a = a29.getByte a := by
      unfold MachineState.getByte; exact congrArg (fun x => extractByte x (byteOffset a)) (tmem _ ho24)
    rw [ht_b, a29byte a ho0 ho8 ho16 ho24 hp0 hp8 hp16 hp24]
    have ha18_b : a18.getByte a = a15.getByte a := by
      unfold MachineState.getByte MachineState.getMem
      have hsh_mem : a17.mem = (a15.setMem (BitVec.ofNat 64 (PAIR_BUF + 56))
          (replaceHalfword (a15.getMem (BitVec.ofNat 64 (PAIR_BUF + 56))) 3 (BitVec.ofNat 16 (h.val + 266)))).mem := by
        dsimp only [a17, a16, execInstrBr]
        simp only [mem_setPC, mem_setReg, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x24 ≠ .x31),
          getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), se12_ofNat_lt (h.val + 266) (by have := h.isLt; omega),
          MachineState.setHalfword, ha15_x24, se12_ofNat_lt 62 (by omega), ← BitVec.ofNat_add,
          alignToDword_ofNat_lt (PAIR_BUF + 62) (by unfold PAIR_BUF; norm_num),
          byteOffset_ofNat_lt (PAIR_BUF + 62) (by unfold PAIR_BUF; norm_num)]
        have htv : (BitVec.ofNat 64 (h.val + 266)).truncate 16 = BitVec.ofNat 16 (h.val + 266) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          have := h.isLt; omega
        simp only [htv, show PAIR_BUF + 62 - (PAIR_BUF + 62) % 8 = PAIR_BUF + 56 by unfold PAIR_BUF; norm_num,
          show (PAIR_BUF + 62) % 8 / 2 = 3 by unfold PAIR_BUF; norm_num]
        have hm16 : ((a15.setReg Reg.x31 (a15.getReg Reg.x0 + BitVec.ofNat 64 (↑h + 266))).setPC (a15.pc + 4#64)).mem = a15.mem := by
          rw [mem_setPC, mem_setReg]
        unfold MachineState.setMem; dsimp only; funext x; by_cases hx : x = BitVec.ofNat 64 (PAIR_BUF + 56)
        · subst hx; simp only [show (BitVec.ofNat 64 (PAIR_BUF + 56) == BitVec.ofNat 64 (PAIR_BUF + 56)) = true by decide, ↓reduceIte, MachineState.getMem, mem_setPC, mem_setReg, show a15.getReg Reg.x0 = 0#64 from rfl, BitVec.zero_add, htv]
        · simp only [show (x == BitVec.ofNat 64 (PAIR_BUF + 56)) = false from beq_eq_false_iff_ne.mpr hx, ↓reduceIte]; exact congrFun hm16 x
      have hm18 : a18.mem = a17.mem := by dsimp only [a18, execInstrBr]; rw [mem_setPC, mem_setReg]
      rw [hm18, hsh_mem]
      exact congrArg (fun x => extractByte x (byteOffset a)) (MachineState.getMem_setMem_ne hq56)
    rw [ha18_b, hz.2.1 a hq32 hq40 hq48 hq56]
    have ha11_b : a11.getByte a = a10.getByte a := writeBits_out_frame_4 a10 y0 a ho0 ho8 ho16 ho24
    rw [ha11_b]
    have ha8_b : a10.getByte a = a6.getByte a := by
      have hm10 : a10.mem = a8.mem := by dsimp only [a10, a9, execInstrBr]; simp only [mem_setPC, mem_setReg]
      unfold MachineState.getByte MachineState.getMem; rw [hm10]
      have hsh_mem : a8.mem = (a6.setMem (BitVec.ofNat 64 (PAIR_BUF + 56))
          (replaceHalfword (a6.getMem (BitVec.ofNat 64 (PAIR_BUF + 56))) 3 (BitVec.ofNat 16 (h.val + 10)))).mem := by
        dsimp only [a8, a7, execInstrBr]
        simp only [mem_setPC, mem_setReg, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x24 ≠ .x31),
          getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), se12_ofNat_lt (h.val + 10) (by have := h.isLt; omega),
          MachineState.setHalfword, ha6_x24, se12_ofNat_lt 62 (by omega), ← BitVec.ofNat_add,
          alignToDword_ofNat_lt (PAIR_BUF + 62) (by unfold PAIR_BUF; norm_num),
          byteOffset_ofNat_lt (PAIR_BUF + 62) (by unfold PAIR_BUF; norm_num)]
        have htv : (BitVec.ofNat 64 (h.val + 10)).truncate 16 = BitVec.ofNat 16 (h.val + 10) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          have := h.isLt; omega
        have hm7 : ((a6.setReg Reg.x31 (a6.getReg Reg.x0 + BitVec.ofNat 64 (↑h + 10))).setPC (a6.pc + 4#64)).mem = a6.mem := by
          rw [mem_setPC, mem_setReg]
        simp only [htv, show PAIR_BUF + 62 - (PAIR_BUF + 62) % 8 = PAIR_BUF + 56 by unfold PAIR_BUF; norm_num,
          show (PAIR_BUF + 62) % 8 / 2 = 3 by unfold PAIR_BUF; norm_num]
        unfold MachineState.setMem; dsimp only; funext x; by_cases hx : x = BitVec.ofNat 64 (PAIR_BUF + 56)
        · subst hx; simp only [show (BitVec.ofNat 64 (PAIR_BUF + 56) == BitVec.ofNat 64 (PAIR_BUF + 56)) = true by decide, ↓reduceIte, MachineState.getMem, mem_setPC, mem_setReg, show a6.getReg Reg.x0 = 0#64 from rfl, BitVec.zero_add, htv]
        · simp only [show (x == BitVec.ofNat 64 (PAIR_BUF + 56)) = false from beq_eq_false_iff_ne.mpr hx, ↓reduceIte]; exact congrFun hm7 x
      rw [hsh_mem]
      exact congrArg (fun x => extractByte x (byteOffset a)) (MachineState.getMem_setMem_ne hq56)
    rw [ha8_b]
    unfold MachineState.getByte
    have hne_sib : alignToDword a ≠ BitVec.ofNat 64 (sibBase + 24) := by
      dsimp only [sibBase]; split
      · exact hp24
      · exact hq56
    exact congrArg (fun x => extractByte x (byteOffset a)) ((ha6_mem (alignToDword a) hne_sib).trans (by simp only [MachineState.getMem, ha2_mem]))
  · -- Compose exact execution equation
    have hf11 : fetch cimg a11 = some (.base (.SD .x24 .x0 (BitVec.ofNat 12 32))) := by
      exact fetch_hard_arm_eq h 11 (by decide) _ a11 ha11_pc (by fin_cases h <;> rfl)
    have hf12 : fetch cimg (zstep a11 32) = some (.base (.SD .x24 .x0 (BitVec.ofNat 12 40))) :=
      fetch_hard_arm_eq h 12 (by decide) _ (zstep a11 32) (by dsimp only [zstep, execInstrBr]; rw [pc_setPC, ha11_pc, wordPC_add4]) (by fin_cases h <;> rfl)
    have hf13 : fetch cimg (zstep (zstep a11 32) 40) = some (.base (.SD .x24 .x0 (BitVec.ofNat 12 48))) :=
      fetch_hard_arm_eq h 13 (by decide) _ _ (by dsimp only [zstep, execInstrBr]; simp only [pc_setPC, ha11_pc, wordPC_add4]) (by fin_cases h <;> rfl)
    have hf14 : fetch cimg (zstep (zstep (zstep a11 32) 40) 48) = some (.base (.SD .x24 .x0 (BitVec.ofNat 12 56))) :=
      fetch_hard_arm_eq h 14 (by decide) _ _ (by dsimp only [zstep, execInstrBr]; simp only [pc_setPC, ha11_pc, wordPC_add4]) (by fin_cases h <;> rfl)
    have hf15 : fetch cimg a15 = some (.base (.ADDI .x31 .x0 (BitVec.ofNat 12 (h.val + 266)))) :=
      fetch_hard_arm_eq h 15 (by decide) _ a15 (by dsimp only [a15, zstep, execInstrBr]; simp only [pc_setPC, ha11_pc, wordPC_add4]) (by fin_cases h <;> rfl)
    have hf16 : fetch cimg a16 = some (.base (.SH .x24 .x31 (BitVec.ofNat 12 62))) :=
      fetch_hard_arm_eq h 16 (by decide) _ a16 (by dsimp only [a16, a15, zstep, execInstrBr]; simp only [pc_setPC, ha11_pc, wordPC_add4]) (by fin_cases h <;> rfl)
    have hf17 : fetch cimg a17 = some (.base (.ADDI .x7 .x0 (BitVec.ofNat 12 (k h - 1)))) :=
      fetch_hard_arm_eq h 17 (by decide) _ a17 (by dsimp only [a17, a16, a15, zstep, execInstrBr]; simp only [pc_setPC, ha11_pc, wordPC_add4]) (by fin_cases h <;> rfl)
    have h62_v : (BitVec.ofNat 64 PAIR_BUF + signExtend12 (BitVec.ofNat 12 62)).toNat = PAIR_BUF + 62 := by
      rw [se12_ofNat_lt 62 (by omega), ← BitVec.ofNat_add, BitVec.toNat_ofNat]; unfold PAIR_BUF; norm_num
    have ha7_24 : a7.getReg .x24 = BitVec.ofNat 64 PAIR_BUF := by
      dsimp only [a7, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x24 ≠ .x31), ha6_x24]
    have ha16_24 : a16.getReg .x24 = BitVec.ofNat 64 PAIR_BUF := by
      dsimp only [a16, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x24 ≠ .x31), ha15_x24]
    have h11_24 : a11.getReg .x24 = BitVec.ofNat 64 PAIR_BUF := (ha11_reg .x24).trans ((ha10_reg .x24 (by decide) (by decide) (by decide) (by decide)).trans hx24)
    rw [hbase_skip, a0run,
        show 23 + 11 * (k h - 1) + fuel = 1 + (1 + (4 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (11 * (k h - 1) + (5 + fuel)))))))))))))))) by omega,
        eval_record_step_one oracle a0 a1 _ _ hf0 (ord_addi a0 _ _ _),
        eval_record_step_one oracle a1 a2 _ _ hf1 (ord_bne a1 _ _ _),
        show checkEvaluation oracle (recordRows (execute cimg (4 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (11 * (k h - 1) + (5 + fuel))))))))))))))) a2 false)) =
          let rest := checkEvaluation oracle (recordRows (execute cimg (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (11 * (k h - 1) + (5 + fuel)))))))))))))) a6 false))
          ((rest.1.1.charge 4 0, rest.1.2), rest.2) from by
            rw [ha6_run _, record_rows_bind]
            simp only [check_evaluation_bind, record_rows_pure, check_evaluation_pure, List.append_nil, Nat.add_zero],
        eval_record_step_one oracle a6 a7 _ _ hf6 (ord_addi a6 _ _ _),
        eval_record_step_one oracle a7 a8 _ _ hf7 (ord_sh a7 _ _ _ (by rw [ha7_24, h62_v]; unfold PAIR_BUF; norm_num) (by rw [ha7_24, h62_v]; unfold PAIR_BUF MEM_CAP; norm_num)),
        eval_record_step_one oracle a8 a9 _ _ hf8 (ord_addi a8 _ _ _),
        eval_record_step_one oracle a9 a10 _ _ hf9 (ord_addi a9 _ _ _),
        eval_record_compress_ecall oracle a10 _ hf10 ((ha10_reg .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5)
          ha10_x10 ((ha10_reg .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11)
          ha10_x12 ((ha10_reg .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13)]
    have ha11_bind : checkEvaluation oracle (recordRows (execute cimg (1 + (1 + (1 + (1 + (1 + (1 + (1 + (11 * (k h - 1) + (5 + fuel))))))))) (writeBits a10 (BitVec.ofNat 64 OUT_BUF) (oracle.compression (readBuf64 a10 PAIR_BUF))) false)) =
        checkEvaluation oracle (recordRows (execute cimg (1 + (1 + (1 + (1 + (1 + (1 + (1 + (11 * (k h - 1) + (5 + fuel))))))))) a11 false)) := by
      rw [ha10_key]
    dsimp only
    rw [ha11_bind,
        eval_record_step_one oracle a11 (zstep a11 32) _ _ hf11 (ord_sd a11 _ _ _ (by rw [h11_24]; exact (buf_off_valid PAIR_BUF 32 (Or.inr rfl) (by simp)).2.1) (by rw [h11_24]; exact (buf_off_valid PAIR_BUF 32 (Or.inr rfl) (by simp)).2.2)),
        eval_record_step_one oracle _ _ _ _ hf12 (ord_sd _ _ _ _ (by dsimp only [zstep, execInstrBr]; rw [getReg_setPC, getReg_setMem, h11_24]; exact (buf_off_valid PAIR_BUF 40 (Or.inr rfl) (by simp)).2.1) (by dsimp only [zstep, execInstrBr]; rw [getReg_setPC, getReg_setMem, h11_24]; exact (buf_off_valid PAIR_BUF 40 (Or.inr rfl) (by simp)).2.2)),
        eval_record_step_one oracle _ _ _ _ hf13 (ord_sd _ _ _ _ (by dsimp only [zstep, execInstrBr]; simp only [getReg_setPC, getReg_setMem, h11_24]; exact (buf_off_valid PAIR_BUF 48 (Or.inr rfl) (by simp)).2.1) (by dsimp only [zstep, execInstrBr]; simp only [getReg_setPC, getReg_setMem, h11_24]; exact (buf_off_valid PAIR_BUF 48 (Or.inr rfl) (by simp)).2.2)),
        eval_record_step_one oracle _ _ _ _ hf14 (ord_sd _ _ _ _ (by dsimp only [zstep, execInstrBr]; simp only [getReg_setPC, getReg_setMem, h11_24]; exact (buf_off_valid PAIR_BUF 56 (Or.inr rfl) (by simp)).2.1) (by dsimp only [zstep, execInstrBr]; simp only [getReg_setPC, getReg_setMem, h11_24]; exact (buf_off_valid PAIR_BUF 56 (Or.inr rfl) (by simp)).2.2)),
        eval_record_step_one oracle a15 a16 _ _ hf15 (ord_addi a15 _ _ _),
        eval_record_step_one oracle a16 a17 _ _ hf16 (ord_sh a16 _ _ _ (by rw [ha16_24, h62_v]; unfold PAIR_BUF; norm_num) (by rw [ha16_24, h62_v]; unfold PAIR_BUF MEM_CAP; norm_num)),
        eval_record_step_one oracle a17 a18 _ _ hf17 (ord_addi a17 _ _ _),
        a29run, trun]
    cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
    | mk pq n =>
      rcases pq with ⟨⟨e0, e1, e2, e3⟩, rs⟩
      dsimp only [Execution.charge, instructionCycles, List.cons_append]
      rw [ha10_key, Nat.sub_zero]
      exact Prod.ext (Prod.ext (by simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, by rw [hcyc_arm]; ring, by simp only [Nat.zero_add, ← Nat.add_assoc, Nat.add_sub_cancel' (show 1 ≤ k h from Nat.le_trans (by decide) hk2)]⟩) rfl) (by dsimp only; rw [← Nat.add_assoc, Nat.add_sub_cancel' (show 1 ≤ k h from Nat.le_trans (by decide) hk2)])



end CommitGolfCandidate.W64C7.HonestRecord
