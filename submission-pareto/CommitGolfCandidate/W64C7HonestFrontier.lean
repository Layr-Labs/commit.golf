import CommitGolfCandidate.W64C7CheckFrontier

/-! Honest evaluation of the top eight levels of the C7 checker.
Unlike path soundness, this argument computes the exact node in each visited subtree.
Only marked depth-eight nodes and the supplied cap siblings need to start with heap values. -/
namespace CommitGolfCandidate.W64C7.HonestFrontier
open CommitGolfCandidate.W64C7.CheckFrontier
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.Grouped (wordPC)
open CommitGolfCandidate.W64C7.OpenStream (checkDec)
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckCap
open CommitGolfCandidate.W64C7.Format
open GradedParent.C2.T GradedParent.C2.T.Rows
open GradedTwoPermutation.Sampling

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096

theorem c7HeapFrom_parent (oracle : Oracle) (base : Nat → BitVec 256) (p : Nat)
    (hp1 : 1 ≤ p) (hp256 : p < 256) :
    c7HeapFrom oracle.compression base p =
      narrowStore (oracle.compression (pathPair (2 * p)
        (c7HeapFrom oracle.compression base (2 * p))
        (c7HeapFrom oracle.compression base (2 * p + 1)))) := by
  rw [c7HeapFrom, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hp1,
      pathPair, ite_eq_left (by omega)]
  rfl

private theorem mem_read (u v : MachineState) (a : Nat) (h : u.mem = v.mem) :
    readBuf32 u a = readBuf32 v a :=
  readBuffer_congr u v a 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, h])

private theorem read_dword_bit (s : MachineState) (base k i : Nat)
    (ha : base % 8 = 0) (hf : base + 32 ≤ MEM_CAP) (hk : k < 4) (hi : i < 64) :
    (readBuf32 s base).toNat.testBit (64 * k + i) =
      (s.getMem (BitVec.ofNat 64 (base + 8 * k))).toNat.testBit i := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hal : alignToDword (BitVec.ofNat 64 (base + (64 * k + i) / 8)) =
      BitVec.ofNat 64 (base + 8 * k) := by
    rw [alignToDword_ofNat_lt _ (by omega)]; congr 1; omega
  have hbo : byteOffset (BitVec.ofNat 64 (base + (64 * k + i) / 8)) = i / 8 := by
    rw [byteOffset_ofNat_lt _ (by omega)]; omega
  rw [readBuf32, readBuffer_testBit s base 32 _ (by omega), MachineState.getByte,
      hal, hbo, extractByte_eq_testBit _ _ _ (by omega) (by omega),
      show 8 * (i / 8) + (64 * k + i) % 8 = i by omega]

private theorem root_dwords (s : MachineState) (a b : Nat)
    (ha : a % 8 = 0) (hb : b % 8 = 0) (hfa : a + 32 ≤ MEM_CAP) (hfb : b + 32 ≤ MEM_CAP)
    (heq : readBuf32 s a = readBuf32 s b) (k : Nat) (hk : k < 4) :
    s.getMem (BitVec.ofNat 64 (a + 8 * k)) = s.getMem (BitVec.ofNat 64 (b + 8 * k)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (read_dword_bit s a k i ha hfa hk hi).symm.trans
    ((congrArg (fun x : BitVec 256 => x.toNat.testBit (64 * k + i)) heq).trans
      (read_dword_bit s b k i hb hfb hk hi))

private def Active (ordered : List Index) (p : Nat) : Prop :=
  markOf ordered p = true ∨ p ∈ capD8Nodes ordered ∨ p ∈ capHiNodes ordered

private theorem active_of_sibling (ordered : List Index) (p : Nat)
    (hlo : 2 ≤ p) (hhi : p < 512)
    (h : markOf ordered p = true ∨ markOf ordered (p ^^^ 1) = true) : Active ordered p := by
  by_cases hm : markOf ordered p = true
  · exact Or.inl hm
  have hs := h.resolve_left hm
  right
  by_cases h8 : 256 ≤ p
  · left
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p - 256, List.mem_range.mpr (by omega), by omega⟩,
      by simp [hm, hs]⟩
  · right
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p - 2, List.mem_range.mpr (by omega), by omega⟩,
      by simp [hm, hs]⟩

private theorem children_active (ordered : List Index) (p : Nat)
    (hp1 : 1 ≤ p) (hp256 : p < 256) (hm : markOf ordered p = true) :
    Active ordered (2*p) ∧ Active ordered (2*p+1) := by
  rw [CheckCap.markOf_parent ordered p hp1 hp256, Bool.or_eq_true] at hm
  constructor
  · apply active_of_sibling ordered _ (by omega) (by omega)
    rw [Nat.xor_one_of_even (Nat.even_iff.mpr (by omega))]
    exact hm
  · apply active_of_sibling ordered _ (by omega) (by omega)
    rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega)), Nat.add_sub_cancel]
    exact hm.symm

private def Seed (ordered : List Index) (n : Nat) : Prop :=
  (256 ≤ n ∧ markOf ordered n = true) ∨ n ∈ capD8Nodes ordered ∨ n ∈ capHiNodes ordered

private theorem canonical_tag_zero {v : State} (hcan : Canonical v) :
    (swapW23 v).extractLsb' 240 16 = 0 := by
  unfold Canonical at hcan
  have hv : swapW23 v = ((0 : BitVec 18) ++ c238 v : BitVec 256) :=
    (congrArg swapW23 hcan.symm).trans (swapW23_involutive _)
  rw [hv]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append]
  have hzero : (0 : BitVec 18).toNat = 0 := rfl
  rw [hzero, Nat.zero_shiftLeft, Nat.zero_or]
  have hlt : (c238 v).toNat < 2 ^ 240 :=
    lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  simp

set_option maxHeartbeats 800000 in
private theorem honest_subtree (oracle : Oracle) (ordered : List Index) (heap : Nat → BitVec 256) (s : MachineState) (p : Nat)
    (hp1 : 1 ≤ p) (hp512 : p < 512)
    (hpc : s.pc = wordPC 287)
    (hx5 : s.getReg .x5 = 0)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 p)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx13 : s.getReg .x13 = 0)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 256)
    (hmarks : ∀ n, 1 ≤ n → n < 512 →
      s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0)
    (hcan_nodes : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0)
    (hparent : ∀ p, 1 ≤ p → p < 256 →
      heap p = narrowStore (oracle.compression (pathPair (2 * p) (heap (2 * p)) (heap (2 * p + 1)))))
    (hactive : Active ordered p)
    (hseed : ∀ n, n < 512 → inSubtree p n → Seed ordered n →
      readBuf32 s (NODE_BUF + 32 * n) = heap n) :
    let m := countMarkedInternal ordered p
    ∃ t : MachineState, ∃ rows : List PublicRow, ∃ cyc : Nat,
      t.pc = wordPC 330 ∧
      t.getReg .x6 = BitVec.ofNat 64 p ∧
      rows.length = m ∧
      readBuf32 t (NODE_BUF + 32 * p) = heap p ∧
      (∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 t (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0) ∧
      (∀ n, n < 512 → ¬ (inSubtree p n ∧ n < 256) →
        readBuf32 t (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n)) ∧
      (∀ n, 1 ≤ n → n < 512 →
        t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0) ∧
      (∀ addr, addr + 32 ≤ NODE_BUF ∨ NODE_BUF + 16384 ≤ addr → addr + 32 ≤ MEM_CAP →
        readBuf32 t addr = readBuf32 s addr) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      cyc ≤ 30 * (2 ^ (9 - Nat.log2 p) - 1) ∧
      (∀ fuel,
        let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
        checkEvaluation oracle (recordRows (execute cimg (cyc + m + fuel) s false)) =
          ((rest.1.1.charge (cyc + m * COMPRESSION_CYCLES) m, rows ++ rest.1.2), m + rest.2)) := by
  intro m
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hp_av := mark_addr_valid p hp512
  -- Common prefix 287..290: SLLI x7,x6,3; ADD x7,x26,x7; LD x28,0(x7); BEQ x28,x0,+16 (-> 294)
  let s1 := execInstrBr s (.SLLI .x7 .x6 (BitVec.ofNat 6 3))
  let s2 := execInstrBr s1 (.ADD .x7 .x26 .x7)
  let s3 := execInstrBr s2 (.LD .x28 .x7 (BitVec.ofNat 12 0))
  let s4 := execInstrBr s3 (.BEQ .x28 .x0 (BitVec.ofNat 13 16))
  have p1 : s1.pc = wordPC 288 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC 289 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have p3 : s3.pc = wordPC 290 := by dsimp only [s3, execInstrBr]; rw [pc_setPC, p2, wordPC_add4]
  have h7_2 : s2.getReg .x7 = BitVec.ofNat 64 (MARK_BUF + 8 * p) := by
    have h7_1 : s1.getReg .x7 = BitVec.ofNat 64 (8 * p) := by
      dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), hx6]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show 3 % 2 ^ 6 = 3 by norm_num,
          Nat.mod_eq_of_lt (by omega : p < 2 ^ 64), Nat.shiftLeft_eq, show 2 ^ 3 = 8 by norm_num,
          Nat.mod_eq_of_lt (by omega : p * 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * p < 2 ^ 64)]; omega
    have h26_1 : s1.getReg .x26 = BitVec.ofNat 64 MARK_BUF := by
      dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x26 ≠ .x7), hx26]
    dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h26_1, h7_1, ← BitVec.ofNat_add]
  have h28_3 : s3.getReg .x28 = if markOf ordered p then 1 else 0 := by
    dsimp only [s3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), h7_2, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
    exact hmarks p hp1 hp512
  have hpre4 : ∀ f',
      let rest := checkEvaluation oracle (recordRows (execute cimg f' s4 false))
      checkEvaluation oracle (recordRows (execute cimg (4 + f') s false)) =
        ((rest.1.1.charge 4 0, rest.1.2), rest.2) := fun f' => by
    rw [show 4 + f' = 1 + (1 + (1 + (1 + f'))) by omega,
        eval_record_step_one oracle s s1 _ _ (fetch_frontierHead 2 (by decide) s (by rw [hpc])) (ord_slli s _ _ _),
        eval_record_step_one oracle s1 s2 _ _ (fetch_frontierHead 3 (by decide) s1 (by rw [p1])) (ord_add s1 _ _ _),
        eval_record_step_one oracle s2 s3 _ _ (fetch_frontierHead 4 (by decide) s2 (by rw [p2]))
          (ord_ld s2 _ _ _ (by rw [h7_2, se12_ofNat_lt 0 (by omega), BitVec.add_zero]; exact hp_av.2.1)
                           (by rw [h7_2, se12_ofNat_lt 0 (by omega), BitVec.add_zero]; exact hp_av.2.2)),
        eval_record_step_one oracle s3 s4 _ _ (fetch_frontierHead 5 (by decide) s3 (by rw [p3])) (ord_beq s3 _ _ _)]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f' s4 false)) with
    | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, Nat.zero_add, hcyc_fh 2 (by decide), hcyc_fh 3 (by decide), hcyc_fh 4 (by decide), hcyc_fh 5 (by decide), Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]; try omega
  have hreg4 : ∀ r, r ≠ .x7 → r ≠ .x28 → s4.getReg r = s.getReg r := fun r h7 h28 => by
    have : s4.getReg r = s3.getReg r := by dsimp only [s4, execInstrBr]; split <;> rfl
    rw [this]; dsimp only [s3, s2, s1, execInstrBr]; simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ h28, getReg_setReg_ne _ _ _ _ h7]
  have hmem4 : s4.mem = s.mem := by dsimp only [s4, execInstrBr]; split <;> rfl
  by_cases hmp : markOf ordered p = false
  · -- Unmarked node: BEQ taken -> 294 -> JAL -> 330 (5 cycles, 0 calls)
    have hm_eq : m = 0 := by
      dsimp only [m]; unfold countMarkedInternal; split_ifs <;> simp_all
    have hbeq : (s3.getReg .x28 == s3.getReg .x0) = true := beq_iff_eq.mpr (by rw [h28_3, hmp]; rfl)
    have hs4_eq : s4 = s3.setPC (s3.pc + signExtend13 (BitVec.ofNat 13 16)) := by dsimp only [s4, execInstrBr]; exact ite_eq_left hbeq
    have p4 : s4.pc = wordPC 294 := by rw [hs4_eq, pc_setPC, p3, se13_ofNat_lt 16 (by omega)]; exact wordPC_add_words 290 4 (by norm_num)
    let t := execInstrBr s4 (.JAL .x0 (BitVec.ofNat 21 144))
    have ht_pc : t.pc = wordPC 330 := by dsimp only [t, execInstrBr]; rw [pc_setPC, p4]; exact se21_294_to_330
    have ht_mem : t.mem = s.mem := by rw [show t.mem = s4.mem by dsimp only [t, execInstrBr]; rw [mem_setPC, mem_setReg], hmem4]
    have ht_reg : ∀ r, r ≠ .x7 → r ≠ .x28 → t.getReg r = s.getReg r := fun r h7 h28 => by
      have : t.getReg r = s4.getReg r := by dsimp only [t, execInstrBr]; rw [getReg_setPC]; simp [MachineState.setReg, MachineState.getReg]
      rw [this, hreg4 r h7 h28]
    refine ⟨t, [], 5, ht_pc, (ht_reg .x6 (by decide) (by decide)).trans hx6, by simp [hm_eq],
      by
        rw [mem_read t s _ ht_mem]
        exact hseed p hp512 (inSubtree_self _) (Or.inr
          (Or.resolve_left hactive (by simp [hmp]))),
      fun n h1 h2 => by
        rw [show readBuf32 t (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n) from readBuffer_congr t s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht_mem])]
        exact hcan_nodes n h1 h2,
      fun _ _ _ => readBuffer_congr t s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht_mem]),
      fun n h1 h2 => by rw [show t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) by simp [MachineState.getMem, ht_mem]]; exact hmarks n h1 h2,
      fun _ _ _ => readBuffer_congr t s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht_mem]),
      fun r _ h7 _ _ h28 _ => ht_reg r h7 h28,
      by
        have hlog_le : Nat.log2 p ≤ 8 :=
          Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr (show p < 2 ^ 9 by omega))
        have hpow : 2 ≤ 2 ^ (9 - Nat.log2 p) := by
          have : 2 ^ 1 ≤ 2 ^ (9 - Nat.log2 p) := Nat.pow_le_pow_right (by norm_num) (by omega)
          simpa using this
        omega, fun fuel => ?_⟩
    rw [hm_eq, show 5 + 0 + fuel = 4 + (1 + fuel) by omega, hpre4 _,
        eval_record_step_one oracle s4 t _ _ (fetch_frontierHead 9 (by decide) s4 (by rw [p4])) (ord_jal s4 _ _)]
    cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
    | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, hcyc_fh 9 (by decide), List.nil_append, Nat.zero_add, Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]; omega
  · -- Marked node
    have hmp_t : markOf ordered p = true := Bool.eq_true_of_not_eq_false hmp
    have hnb : ¬ ((s3.getReg .x28 == s3.getReg .x0) = true) := by
      rw [beq_iff_eq, h28_3, hmp_t]; show ¬ (1 : Word) = 0; decide
    have hs4_eq : s4 = s3.setPC (s3.pc + 4) := by dsimp only [s4, execInstrBr]; exact ite_eq_right hnb
    have p4 : s4.pc = wordPC 291 := by rw [hs4_eq, pc_setPC, p3, wordPC_add4]
    let s5 := execInstrBr s4 (.BGEU .x6 .x27 (BitVec.ofNat 13 156))
    have hs4_6 : s4.getReg .x6 = BitVec.ofNat 64 p := (hreg4 .x6 (by decide) (by decide)).trans hx6
    have hs4_27 : s4.getReg .x27 = BitVec.ofNat 64 256 := (hreg4 .x27 (by decide) (by decide)).trans hx27
    by_cases hleaf : 256 ≤ p
    · -- d = 8 leaf of frontier walk: BGEU taken -> 330 (5 cycles, 0 calls, exact value)
      have hm_eq : m = 0 := by dsimp only [m]; unfold countMarkedInternal; split_ifs with hp <;> omega
      have hge_b : (s4.getReg .x6).ult (s4.getReg .x27) = false := by
        rw [hs4_6, hs4_27, BitVec.ult]; simp; omega
      have hs5_eq : s5 = s4.setPC (s4.pc + signExtend13 (BitVec.ofNat 13 156)) := by
        dsimp only [s5, execInstrBr]; simp [hge_b]
      have p5 : s5.pc = wordPC 330 := by rw [hs5_eq, pc_setPC, p4, se13_ofNat_lt 156 (by omega)]; exact wordPC_add_words 291 39 (by norm_num)
      have hs5_mem : s5.mem = s.mem := by rw [hs5_eq]; exact hmem4
      have hs5_reg : ∀ r, r ≠ .x7 → r ≠ .x28 → s5.getReg r = s.getReg r := fun r h7 h28 => by
        rw [hs5_eq, getReg_setPC]; exact hreg4 r h7 h28
      have hlog : Nat.log2 p = 8 :=
        le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr (show p < 2 ^ 9 by omega)))
          ((Nat.le_log2 (by omega)).mpr (show 2 ^ 8 ≤ p by omega))
      refine ⟨s5, [], 5, p5, (hs5_reg .x6 (by decide) (by decide)).trans hx6, by simp [hm_eq],
        by
          rw [mem_read s5 s _ hs5_mem]
          exact hseed p hp512 (inSubtree_self _) (Or.inl ⟨hleaf, hmp_t⟩),
        fun n h1 h2 => by
          rw [show readBuf32 s5 (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n) from readBuffer_congr s5 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs5_mem])]
          exact hcan_nodes n h1 h2,
        fun _ _ _ => readBuffer_congr s5 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs5_mem]),
        fun n h1 h2 => by rw [show s5.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) by simp [MachineState.getMem, hs5_mem]]; exact hmarks n h1 h2,
        fun _ _ _ => readBuffer_congr s5 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs5_mem]),
        fun r _ h7 _ _ h28 _ => hs5_reg r h7 h28,
        by rw [hlog]; norm_num, fun fuel => ?_⟩
      rw [hm_eq, show 5 + 0 + fuel = 4 + (1 + fuel) by omega, hpre4 _,
          eval_record_step_one oracle s4 s5 _ _ (fetch_frontierHead 6 (by decide) s4 (by rw [p4])) (ord_bgeu s4 _ _ _)]
      cases hres : checkEvaluation oracle (recordRows (execute cimg fuel s5 false)) with
      | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, hcyc_fh 6 (by decide), List.nil_append, Nat.zero_add, Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]; omega
    · -- Internal marked node `1 ≤ p < 256`: descend 2p, step to 2p+1, descend 2p+1, narrow_step_339!
      have hp256 : p < 256 := by omega
      have h0 : p ≠ 0 := by omega
      have hm_eq : m = 1 + countMarkedInternal ordered (2 * p) + countMarkedInternal ordered (2 * p + 1) := by
        dsimp only [m]
        rw [countMarkedInternal]
        rw [dite_eq_left hp256, ite_eq_right h0, ite_eq_left hmp_t]
      have hge_f : (s4.getReg .x6).ult (s4.getReg .x27) = true := by
        rw [hs4_6, hs4_27, BitVec.ult]; simp; omega
      have hs5_eq : s5 = s4.setPC (s4.pc + 4) := by dsimp only [s5, execInstrBr]; simp [hge_f]
      have p5 : s5.pc = wordPC 292 := by rw [hs5_eq, pc_setPC, p4, wordPC_add4]
      let s6 := execInstrBr s5 (.SLLI .x6 .x6 (BitVec.ofNat 6 1))
      let s7 := execInstrBr s6 (.JAL .x0 (BitVec.ofNat 21 2097128))
      have p6 : s6.pc = wordPC 293 := by dsimp only [s6, execInstrBr]; rw [pc_setPC, p5, wordPC_add4]
      have p7 : s7.pc = wordPC 287 := by dsimp only [s7, execInstrBr]; rw [pc_setPC, p6]; exact se21_293_to_287
      have hs7_6 : s7.getReg .x6 = BitVec.ofNat 64 (2 * p) := by
        have h6_6 : s6.getReg .x6 = BitVec.ofNat 64 (2 * p) := by
          dsimp only [s6, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), hs5_eq, getReg_setPC, hs4_6]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show 1 % 2 ^ 6 = 1 by norm_num,
              Nat.mod_eq_of_lt (by omega : p < 2 ^ 64), Nat.shiftLeft_eq, show 2 ^ 1 = 2 by norm_num,
              Nat.mod_eq_of_lt (by omega : p * 2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 * p < 2 ^ 64)]; omega
        have : s7.getReg .x6 = s6.getReg .x6 := by
          dsimp only [s7, execInstrBr]; rw [getReg_setPC]; simp [MachineState.setReg, MachineState.getReg]
        exact this.trans h6_6
      have hs7_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → s7.getReg r = s.getReg r := fun r h6 h7 h28 => by
        have h0 : ∀ (st : MachineState) v, (st.setReg .x0 v).getReg r = st.getReg r := fun st v => by simp [MachineState.setReg, MachineState.getReg]
        dsimp only [s7, s6, execInstrBr]; rw [getReg_setPC, h0, getReg_setPC, getReg_setReg_ne _ _ _ _ h6, hs5_eq, getReg_setPC, hreg4 r h7 h28]
      have hs7_mem : s7.mem = s.mem := by dsimp only [s7, s6, execInstrBr]; rw [mem_setPC, mem_setReg, mem_setPC, mem_setReg, hs5_eq]; exact hmem4
      have hdisj_lr : ∀ n, inSubtree (2 * p) n → ¬ inSubtree (2 * p + 1) n := by
        rintro n ⟨d1, hd1⟩ ⟨d2, hd2⟩
        have hord : d1 = d2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : n / 2 ^ d2 ≤ (n / 2 ^ d1) / 2 := by
              rw [show d2 = d1 + (1 + (d2 - d1 - 1)) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one,
                  ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_self _ _
            omega
          · have : n / 2 ^ d1 ≤ (n / 2 ^ d2) / 2 := by
              rw [show d1 = d2 + (1 + (d1 - d2 - 1)) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one,
                  ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_self _ _
            omega
        subst hord; omega
      have hlog_l : Nat.log2 (2 * p) = Nat.log2 p + 1 := by
        have := Nat.log2_two_mul (by omega : p ≠ 0); simpa [Nat.add_comm] using this
      have hlog_r : Nat.log2 (2 * p + 1) = Nat.log2 p + 1 := by
        have hge : 2 ^ (Nat.log2 p + 1) ≤ 2 * p + 1 := by
          have := Nat.log2_self_le (by omega : p ≠ 0); rw [Nat.pow_succ]; omega
        have hlt : 2 * p + 1 < 2 ^ (Nat.log2 p + 2) := by
          have := Nat.lt_log2_self (n := p); rw [Nat.pow_succ, Nat.pow_succ]; omega
        exact le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr hlt)) ((Nat.le_log2 (by omega)).mpr hge)
      have hlog_lt : Nat.log2 p < 8 := (Nat.log2_lt (by omega)).mpr (show p < 2 ^ 8 by omega)
      -- Step 330..333, 342..343 (6 cycles): `2*p` -> `2*p + 1` at `wordPC 287`
      have hstep_to_r : ∀ (u : MachineState),
          u.pc = wordPC 330 → u.getReg .x6 = BitVec.ofNat 64 (2 * p) →
          ∃ v : MachineState, v.pc = wordPC 287 ∧ v.getReg .x6 = BitVec.ofNat 64 (2 * p + 1) ∧
            v.mem = u.mem ∧ (∀ r, r ≠ .x6 → r ≠ .x7 → v.getReg r = u.getReg r) ∧
            (∀ f',
              let rest := checkEvaluation oracle (recordRows (execute cimg f' v false))
              checkEvaluation oracle (recordRows (execute cimg (6 + f') u false)) =
                ((rest.1.1.charge 6 0, rest.1.2), rest.2)) := fun u upc ux6 => by
        let v1 := execInstrBr u (.ADDI .x7 .x0 (BitVec.ofNat 12 1))
        let v2 := execInstrBr v1 (.BEQ .x6 .x7 (BitVec.ofNat 13 52))
        let v3 := execInstrBr v2 (.ANDI .x7 .x6 (BitVec.ofNat 12 1))
        let v4 := execInstrBr v3 (.BEQ .x7 .x0 (BitVec.ofNat 13 36))
        let v5 := execInstrBr v4 (.ADDI .x6 .x6 (BitVec.ofNat 12 1))
        let v6 := execInstrBr v5 (.JAL .x0 (BitVec.ofNat 21 2096928))
        have hv1_pc : v1.pc = wordPC 331 := by dsimp only [v1, execInstrBr]; rw [pc_setPC, upc, wordPC_add4]
        have hv1_7 : v1.getReg .x7 = 1 := by dsimp only [v1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
        have hv1_6 : v1.getReg .x6 = BitVec.ofNat 64 (2 * p) := by dsimp only [v1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7), ux6]
        have hne1 : ¬ ((v1.getReg .x6 == v1.getReg .x7) = true) := by
          rw [beq_iff_eq, hv1_6, hv1_7]; intro heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * p < 2 ^ 64)] at this; change 2 * p = 1 at this; omega
        have hv2_eq : v2 = v1.setPC (v1.pc + 4) := by dsimp only [v2, execInstrBr]; exact ite_eq_right hne1
        have hv2_pc : v2.pc = wordPC 332 := by rw [hv2_eq, pc_setPC, hv1_pc, wordPC_add4]
        have hv3_pc : v3.pc = wordPC 333 := by dsimp only [v3, execInstrBr]; rw [pc_setPC, hv2_pc, wordPC_add4]
        have hv3_7 : v3.getReg .x7 = 0 := by
          dsimp only [v3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), hv2_eq, getReg_setPC, hv1_6, se12_ofNat_lt 1 (by omega)]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * p < 2 ^ 64), show (1#64).toNat = 1 by rfl, show (1 : Nat) = 2 ^ 1 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, show (0 : Word).toNat = 0 from rfl]; omega
        have heq0 : (v3.getReg .x7 == v3.getReg .x0) = true := beq_iff_eq.mpr hv3_7
        have hv4_eq : v4 = v3.setPC (v3.pc + signExtend13 (BitVec.ofNat 13 36)) := by dsimp only [v4, execInstrBr]; exact ite_eq_left heq0
        have hv4_pc : v4.pc = wordPC 342 := by rw [hv4_eq, pc_setPC, hv3_pc, se13_ofNat_lt 36 (by omega)]; exact wordPC_add_words 333 9 (by norm_num)
        have hv5_pc : v5.pc = wordPC 343 := by dsimp only [v5, execInstrBr]; rw [pc_setPC, hv4_pc, wordPC_add4]
        have hv6_pc : v6.pc = wordPC 287 := by dsimp only [v6, execInstrBr]; rw [pc_setPC, hv5_pc]; exact se21_343_to_287
        have hv6_6 : v6.getReg .x6 = BitVec.ofNat 64 (2 * p + 1) := by
          have : v6.getReg .x6 = v5.getReg .x6 := by dsimp only [v6, execInstrBr]; rw [getReg_setPC]; simp [MachineState.setReg, MachineState.getReg]
          rw [this]; dsimp only [v5, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), hv4_eq, getReg_setPC]
          dsimp only [v3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7), hv2_eq, getReg_setPC, hv1_6, se12_ofNat_lt 1 (by omega), ← BitVec.ofNat_add]
        have hv6_mem : v6.mem = u.mem := by
          dsimp only [v6, v5, execInstrBr]; rw [mem_setPC, mem_setReg, mem_setPC, mem_setReg, hv4_eq, mem_setPC]
          dsimp only [v3, execInstrBr]; rw [mem_setPC, mem_setReg, hv2_eq, mem_setPC]; rfl
        have hv6_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → v6.getReg r = u.getReg r := fun r h6 h7 => by
          have h0 : ∀ (st : MachineState) v, (st.setReg .x0 v).getReg r = st.getReg r := fun st v => by simp [MachineState.setReg, MachineState.getReg]
          dsimp only [v6, v5, execInstrBr]; rw [getReg_setPC, h0]
          rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h6, hv4_eq, getReg_setPC]
          dsimp only [v3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7, hv2_eq, getReg_setPC]
          dsimp only [v1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
        refine ⟨v6, hv6_pc, hv6_6, hv6_mem, hv6_reg, fun f' => ?_⟩
        rw [show 6 + f' = 1 + (1 + (1 + (1 + (1 + (1 + f'))))) by omega,
            eval_record_step_one oracle u v1 _ _ (fetch_frontierTail 0 (by decide) u (by rw [upc])) (ord_addi u _ _ _),
            eval_record_step_one oracle v1 v2 _ _ (fetch_frontierTail 1 (by decide) v1 (by rw [hv1_pc])) (ord_beq v1 _ _ _),
            eval_record_step_one oracle v2 v3 _ _ (fetch_frontierTail 2 (by decide) v2 (by rw [hv2_pc])) (ord_andi v2 _ _ _),
            eval_record_step_one oracle v3 v4 _ _ (fetch_frontierTail 3 (by decide) v3 (by rw [hv3_pc])) (ord_beq v3 _ _ _),
            eval_record_step_one oracle v4 v5 _ _ (fetch_frontierTail 12 (by decide) v4 (by rw [hv4_pc])) (ord_addi v4 _ _ _),
            eval_record_step_one oracle v5 v6 _ _ (fetch_frontierTail 13 (by decide) v5 (by rw [hv5_pc])) (ord_jal v5 _ _)]
        cases hres : checkEvaluation oracle (recordRows (execute cimg f' v6 false)) with
        | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, Nat.zero_add, hcyc_ft 0 (by decide), hcyc_ft 1 (by decide), hcyc_ft 2 (by decide), hcyc_ft 3 (by decide), hcyc_ft 12 (by decide), hcyc_ft 13 (by decide), Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]; try omega
      -- Step 330..333 (4 cycles) for odd child `2 * p + 1` -> `334`
      have hstep_to_ec : ∀ (u : MachineState),
          u.pc = wordPC 330 → u.getReg .x6 = BitVec.ofNat 64 (2 * p + 1) →
          ∃ v : MachineState, v.pc = wordPC 334 ∧ v.getReg .x6 = BitVec.ofNat 64 (2 * p + 1) ∧
            v.mem = u.mem ∧ (∀ r, r ≠ .x7 → v.getReg r = u.getReg r) ∧
            (∀ f',
              let rest := checkEvaluation oracle (recordRows (execute cimg f' v false))
              checkEvaluation oracle (recordRows (execute cimg (4 + f') u false)) =
                ((rest.1.1.charge 4 0, rest.1.2), rest.2)) := fun u upc ux6 => by
        let v1 := execInstrBr u (.ADDI .x7 .x0 (BitVec.ofNat 12 1))
        let v2 := execInstrBr v1 (.BEQ .x6 .x7 (BitVec.ofNat 13 52))
        let v3 := execInstrBr v2 (.ANDI .x7 .x6 (BitVec.ofNat 12 1))
        let v4 := execInstrBr v3 (.BEQ .x7 .x0 (BitVec.ofNat 13 36))
        have hv1_pc : v1.pc = wordPC 331 := by dsimp only [v1, execInstrBr]; rw [pc_setPC, upc, wordPC_add4]
        have hv1_7 : v1.getReg .x7 = 1 := by dsimp only [v1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
        have hv1_6 : v1.getReg .x6 = BitVec.ofNat 64 (2 * p + 1) := by dsimp only [v1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7), ux6]
        have hne1 : ¬ ((v1.getReg .x6 == v1.getReg .x7) = true) := by
          rw [beq_iff_eq, hv1_6, hv1_7]; intro heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * p + 1 < 2 ^ 64)] at this; change 2 * p + 1 = 1 at this; omega
        have hv2_eq : v2 = v1.setPC (v1.pc + 4) := by dsimp only [v2, execInstrBr]; exact ite_eq_right hne1
        have hv2_pc : v2.pc = wordPC 332 := by rw [hv2_eq, pc_setPC, hv1_pc, wordPC_add4]
        have hv3_pc : v3.pc = wordPC 333 := by dsimp only [v3, execInstrBr]; rw [pc_setPC, hv2_pc, wordPC_add4]
        have hv3_7 : v3.getReg .x7 = 1 := by
          dsimp only [v3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), hv2_eq, getReg_setPC, hv1_6, se12_ofNat_lt 1 (by omega)]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * p + 1 < 2 ^ 64), show (1#64).toNat = 1 by rfl, show (1 : Nat) = 2 ^ 1 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, show (1 : Word).toNat = 1 by rfl]; omega
        have hne0 : ¬ ((v3.getReg .x7 == v3.getReg .x0) = true) := by
          rw [beq_iff_eq, hv3_7]; show ¬ (1 : Word) = 0; decide
        have hv4_eq : v4 = v3.setPC (v3.pc + 4) := by dsimp only [v4, execInstrBr]; exact ite_eq_right hne0
        have hv4_pc : v4.pc = wordPC 334 := by rw [hv4_eq, pc_setPC, hv3_pc, wordPC_add4]
        have hv4_mem : v4.mem = u.mem := by rw [hv4_eq, mem_setPC]; dsimp only [v3, execInstrBr]; rw [mem_setPC, mem_setReg, hv2_eq, mem_setPC]; rfl
        have hv4_reg : ∀ r, r ≠ .x7 → v4.getReg r = u.getReg r := fun r h7 => by
          rw [hv4_eq, getReg_setPC]; dsimp only [v3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7, hv2_eq, getReg_setPC]
          dsimp only [v1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
        refine ⟨v4, hv4_pc, (hv4_reg .x6 (by decide)).trans ux6, hv4_mem, hv4_reg, fun f' => ?_⟩
        rw [show 4 + f' = 1 + (1 + (1 + (1 + f'))) by omega,
            eval_record_step_one oracle u v1 _ _ (fetch_frontierTail 0 (by decide) u (by rw [upc])) (ord_addi u _ _ _),
            eval_record_step_one oracle v1 v2 _ _ (fetch_frontierTail 1 (by decide) v1 (by rw [hv1_pc])) (ord_beq v1 _ _ _),
            eval_record_step_one oracle v2 v3 _ _ (fetch_frontierTail 2 (by decide) v2 (by rw [hv2_pc])) (ord_andi v2 _ _ _),
            eval_record_step_one oracle v3 v4 _ _ (fetch_frontierTail 3 (by decide) v3 (by rw [hv3_pc])) (ord_beq v3 _ _ _)]
        cases hres : checkEvaluation oracle (recordRows (execute cimg f' v4 false)) with
        | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, Nat.zero_add, hcyc_ft 0 (by decide), hcyc_ft 1 (by decide), hcyc_ft 2 (by decide), hcyc_ft 3 (by decide), Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]; try omega
      -- Chain s -> s7 (7) -> tl (cl) -> r0 (6) -> tr (cr) -> ec (4) -> t (13) using exact `∀ fuel`!
      have hmarks7 : ∀ n, 1 ≤ n → n < 512 → s7.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0 :=
        fun n h1 h2 => by rw [show s7.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) by simp [MachineState.getMem, hs7_mem]]; exact hmarks n h1 h2
      have hcan7 : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s7 (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 :=
        fun n h1 h2 => by
          rw [show readBuf32 s7 (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n) from readBuffer_congr s7 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs7_mem])]
          exact hcan_nodes n h1 h2
      obtain ⟨hal, har⟩ := children_active ordered p hp1 hp256 hmp_t
      obtain ⟨tl, rows_l, cl, htl_pc, htl_6, hrl_len, htl_val, htl_can, htl_fr, htl_mk, htl_out_fr, htl_reg, hcl_le, htl_run⟩ :=
        honest_subtree oracle ordered heap s7 (2 * p) (by omega) (by omega) p7
          ((hs7_reg .x5 (by decide) (by decide) (by decide)).trans hx5) hs7_6
          ((hs7_reg .x11 (by decide) (by decide) (by decide)).trans hx11)
          ((hs7_reg .x13 (by decide) (by decide) (by decide)).trans hx13)
          ((hs7_reg .x25 (by decide) (by decide) (by decide)).trans hx25)
          ((hs7_reg .x26 (by decide) (by decide) (by decide)).trans hx26)
          ((hs7_reg .x27 (by decide) (by decide) (by decide)).trans hx27)
          hmarks7 hcan7 hparent hal (fun n hn hsub hsn => by
            rw [mem_read s7 s _ hs7_mem]
            exact hseed n hn (inSubtree_child (Or.inl hsub)) hsn)
      obtain ⟨r0, hr0_pc, hr0_6, hr0_mem, hr0_reg, hr0_run⟩ := hstep_to_r tl htl_pc htl_6
      have hmarks_r0 : ∀ n, 1 ≤ n → n < 512 → r0.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0 :=
        fun n h1 h2 => by rw [show r0.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = tl.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) by simp [MachineState.getMem, hr0_mem]]; exact htl_mk n h1 h2
      have hcan_r0 : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 r0 (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 :=
        fun n h1 h2 => by
          rw [show readBuf32 r0 (NODE_BUF + 32 * n) = readBuf32 tl (NODE_BUF + 32 * n) from readBuffer_congr r0 tl _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hr0_mem])]
          exact htl_can n h1 h2
      obtain ⟨tr, rows_r, cr, htr_pc, htr_6, hrr_len, htr_val, htr_can, htr_fr, htr_mk, htr_out_fr, htr_reg, hcr_le, htr_run⟩ :=
        honest_subtree oracle ordered heap r0 (2 * p + 1) (by omega) (by omega) hr0_pc
          ((hr0_reg .x5 (by decide) (by decide)).trans ((htl_reg .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hs7_reg .x5 (by decide) (by decide) (by decide)).trans hx5)))
          hr0_6
          ((hr0_reg .x11 (by decide) (by decide)).trans ((htl_reg .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hs7_reg .x11 (by decide) (by decide) (by decide)).trans hx11)))
          ((hr0_reg .x13 (by decide) (by decide)).trans ((htl_reg .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hs7_reg .x13 (by decide) (by decide) (by decide)).trans hx13)))
          ((hr0_reg .x25 (by decide) (by decide)).trans ((htl_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hs7_reg .x25 (by decide) (by decide) (by decide)).trans hx25)))
          ((hr0_reg .x26 (by decide) (by decide)).trans ((htl_reg .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hs7_reg .x26 (by decide) (by decide) (by decide)).trans hx26)))
          ((hr0_reg .x27 (by decide) (by decide)).trans ((htl_reg .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hs7_reg .x27 (by decide) (by decide) (by decide)).trans hx27)))
          hmarks_r0 hcan_r0 hparent har (fun n hn hsub hsn => by
            rw [mem_read r0 tl _ hr0_mem, htl_fr n hn (fun h => hdisj_lr n h.1 hsub),
                mem_read s7 s _ hs7_mem]
            exact hseed n hn (inSubtree_child (Or.inr hsub)) hsn)
      obtain ⟨ec, hec_pc, hec_6, hec_mem, hec_reg, hec_run⟩ := hstep_to_ec tr htr_pc htr_6
      have hreg_ec : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x31 → ec.getReg r = s.getReg r :=
        fun r h6 h7 h10 h12 h28 h31 =>
          (hec_reg r h7).trans ((htr_reg r h6 h7 h10 h12 h28 h31).trans
            ((hr0_reg r h6 h7).trans ((htl_reg r h6 h7 h10 h12 h28 h31).trans (hs7_reg r h6 h7 h28))))
      have hcan_ec : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 ec (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 :=
        fun n h1 h2 => by
          rw [show readBuf32 ec (NODE_BUF + 32 * n) = readBuf32 tr (NODE_BUF + 32 * n) from readBuffer_congr ec tr _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hec_mem])]
          exact htr_can n h1 h2
      obtain ⟨t, ht_pc, ht_6, ht_out, _, _, ht_canon, ht_fr, ht_mk, ht_out_fr, ht_reg, ht_run⟩ :=
        narrow_step_339 oracle ec p hp1 hp256 hec_pc
          ((hreg_ec .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5)
          hec_6
          ((hreg_ec .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
          ((hreg_ec .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
          ((hreg_ec .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx25)
          (hcan_ec)
      let row := PublicRow.compression
        (pathPair (2 * p) (readBuf32 ec (NODE_BUF + 32 * (2 * p))) (readBuf32 ec (NODE_BUF + 32 * (2 * p + 1))))
        (oracle.compression (pathPair (2 * p) (readBuf32 ec (NODE_BUF + 32 * (2 * p))) (readBuf32 ec (NODE_BUF + 32 * (2 * p + 1)))))
      have hmarks_t : ∀ n, 1 ≤ n → n < 512 →
          t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0 := by
        intro n h1 h2; rw [ht_mk n h1 h2, show ec.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = tr.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) by simp [MachineState.getMem, hec_mem]]
        exact htr_mk n h1 h2
      have hcan_t : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 t (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 := by
        intro n h1 h2
        by_cases hnp : n = p
        · subst hnp; rw [ht_out]; exact canonical_tag_zero ht_canon
        · rw [ht_fr n h2 hnp]; exact hcan_ec n h1 h2
      have hcyc_le : 7 + cl + 6 + cr + 4 + 12 ≤ 30 * (2 ^ (9 - Nat.log2 p) - 1) := by
        rw [hlog_l] at hcl_le
        rw [hlog_r] at hcr_le
        have hlog_le : Nat.log2 p ≤ 7 :=
          Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr (show p < 2 ^ 8 by omega))
        have heq_sub : 9 - (Nat.log2 p + 1) = 8 - Nat.log2 p := by omega
        rw [heq_sub] at hcl_le hcr_le
        have heq_pow : 2 ^ (9 - Nat.log2 p) = 2 * 2 ^ (8 - Nat.log2 p) := by
          rw [show 9 - Nat.log2 p = (8 - Nat.log2 p) + 1 by omega, Nat.pow_succ]; omega
        have hpos : 1 ≤ 2 ^ (8 - Nat.log2 p) := Nat.one_le_pow _ _ (by norm_num)
        rw [heq_pow]; omega
      refine ⟨t, rows_l ++ rows_r ++ [row], 7 + cl + 6 + cr + 4 + 12, ht_pc, ht_6,
        by simp [hrl_len, hrr_len, hm_eq]; omega, ?_, hcan_t, ?_, hmarks_t, ?_, ?_, hcyc_le, ?_⟩
      · rw [ht_out, mem_read ec tr _ hec_mem, mem_read ec tr _ hec_mem,
            htr_fr (2 * p) (by omega) (fun h => hdisj_lr _ (inSubtree_self _) h.1),
            mem_read r0 tl _ hr0_mem, htl_val, htr_val, hparent p hp1 hp256]
      · intro n hn hnot
        have hnp : n ≠ p := fun heq => hnot ⟨heq ▸ inSubtree_self p, heq ▸ hp256⟩
        have hnl : ¬ (inSubtree (2 * p) n ∧ n < 256) := fun ⟨h1, h2⟩ => hnot ⟨inSubtree_child (Or.inl h1), h2⟩
        have hnr : ¬ (inSubtree (2 * p + 1) n ∧ n < 256) := fun ⟨h1, h2⟩ => hnot ⟨inSubtree_child (Or.inr h1), h2⟩
        rw [ht_fr n hn hnp,
            show readBuf32 ec _ = readBuf32 tr _ from readBuffer_congr ec tr _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hec_mem]),
            htr_fr n hn hnr,
            show readBuf32 r0 _ = readBuf32 tl _ from readBuffer_congr r0 tl _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hr0_mem]),
            htl_fr n hn hnl,
            show readBuf32 s7 _ = readBuf32 s _ from readBuffer_congr s7 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs7_mem])]
      · intro addr hout hfit
        rw [ht_out_fr addr hout hfit,
            show readBuf32 ec addr = readBuf32 tr addr from readBuffer_congr ec tr _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hec_mem]),
            htr_out_fr addr hout hfit,
            show readBuf32 r0 addr = readBuf32 tl addr from readBuffer_congr r0 tl _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hr0_mem]),
            htl_out_fr addr hout hfit,
            show readBuf32 s7 addr = readBuf32 s addr from readBuffer_congr s7 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs7_mem])]
      · intro r h6 h7 h10 h12 h28 h31
        exact (ht_reg r h6 h10 h12 h31).trans (hreg_ec r h6 h7 h10 h12 h28 h31)
      · intro fuel
        have hstep_s7 : ∀ f',
            let rest := checkEvaluation oracle (recordRows (execute cimg f' s7 false))
            checkEvaluation oracle (recordRows (execute cimg (7 + f') s false)) =
              ((rest.1.1.charge 7 0, rest.1.2), rest.2) := fun f' => by
          rw [show 7 + f' = 4 + (1 + (1 + (1 + f'))) by omega,
              hpre4 _,
              eval_record_step_one oracle s4 s5 _ _ (fetch_frontierHead 6 (by decide) s4 (by rw [p4])) (ord_bgeu s4 _ _ _),
              eval_record_step_one oracle s5 s6 _ _ (fetch_frontierHead 7 (by decide) s5 (by rw [p5])) (ord_slli s5 _ _ _),
              eval_record_step_one oracle s6 s7 _ _ (fetch_frontierHead 8 (by decide) s6 (by rw [p6])) (ord_jal s6 _ _)]
          cases hres : checkEvaluation oracle (recordRows (execute cimg f' s7 false)) with
          | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, Nat.zero_add, hcyc_fh 6 (by decide), hcyc_fh 7 (by decide), hcyc_fh 8 (by decide), Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]; omega
        rw [hm_eq, show (7 + cl + 6 + cr + 4 + 12) + (1 + countMarkedInternal ordered (2 * p) + countMarkedInternal ordered (2 * p + 1)) + fuel = 7 + (cl + countMarkedInternal ordered (2 * p) + (6 + (cr + countMarkedInternal ordered (2 * p + 1) + (4 + (13 + fuel))))) by omega,
            hstep_s7,
            htl_run, hr0_run, htr_run, hec_run, ht_run]
        cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
        | mk pq n =>
          cases pq with
          | mk ex rs =>
            cases ex
            simp only [Execution.charge, List.append_assoc, List.singleton_append, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.zero_add]
            exact congrArg₂ Prod.mk (congrArg₂ Prod.mk (congrArg₂ (Execution.mk _ _) (by omega) (by omega)) rfl) (by omega)
termination_by 512 - p
decreasing_by all_goals omega

theorem frontier_walk_accept_all (oracle : Oracle) (ordered : List Index) (heap : Nat → BitVec 256) (s : MachineState) (rootPtr : Nat)
    (hpc : s.pc = wordPC 285)
    (hx5 : s.getReg .x5 = 0)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 rootPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx2122 : s.getReg .x21 = s.getReg .x22)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 256)
    (hroot_al : rootPtr % 8 = 0) (hroot_fit : rootPtr + 32 ≤ MEM_CAP)
    (hroot_out : rootPtr + 32 ≤ NODE_BUF ∨ NODE_BUF + 16384 ≤ rootPtr)
    (hmarks : ∀ n, 1 ≤ n → n < 512 →
      s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0)
    (hcan_nodes : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0)
    (hmarked : markOf ordered 1 = true)
    (hroot : readBuf32 s rootPtr = heap 1)
    (hd8 : ∀ n, 256 ≤ n → n < 512 → markOf ordered n = true →
      readBuf32 s (NODE_BUF + 32 * n) = heap n)
    (hcapD8 : ∀ n ∈ capD8Nodes ordered, readBuf32 s (NODE_BUF + 32 * n) = heap n)
    (hcapHi : ∀ n ∈ capHiNodes ordered, readBuf32 s (NODE_BUF + 32 * n) = heap n)
    (hparent : ∀ p, 1 ≤ p → p < 256 →
      heap p = narrowStore (oracle.compression (pathPair (2 * p) (heap (2 * p)) (heap (2 * p + 1))))) :
    let m := countMarkedInternal ordered 1
    ∃ (rows : List PublicRow) (cyc : Nat),
      rows.length = m ∧ m ≤ 255 ∧ m ≤ 8 * ordered.length ∧ cyc ≤ 15354 ∧
      ∀ fuel, ∃ ex : Execution,
      checkEvaluation oracle (recordRows (execute cimg (cyc + m + fuel) s false)) =
        ((ex, rows), m) ∧
      ex.cycles = cyc + m * COMPRESSION_CYCLES ∧ ex.oracleCalls = m ∧
      ex.exit = .success := by
  let s1 := execInstrBr s (.ADDI .x13 .x0 (BitVec.ofNat 12 0))
  let s2 := execInstrBr s1 (.ADDI .x6 .x0 (BitVec.ofNat 12 1))
  have p1 : s1.pc = wordPC 286 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC 287 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have hs2_reg : ∀ r, r ≠ .x6 → r ≠ .x13 → s2.getReg r = s.getReg r := fun r h6 h13 => by
    dsimp only [s2, s1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h6, getReg_setPC, getReg_setReg_ne _ _ _ _ h13]
  have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 1 := by
    dsimp only [s2, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
  have hs2_13 : s2.getReg .x13 = 0 := by
    dsimp only [s2, s1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x13 ≠ .x6),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x13 ≠ .x0), se12_ofNat_lt 0 (by omega)]; rfl
  have hs2_mem : s2.mem = s.mem := by dsimp only [s2, s1, execInstrBr]; rw [mem_setPC, mem_setReg, mem_setPC, mem_setReg]
  have hmarks2 : ∀ n, 1 ≤ n → n < 512 →
      s2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0 :=
    fun n h1 h2 => by rw [show s2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) by simp [MachineState.getMem, hs2_mem]]; exact hmarks n h1 h2
  have hcan2 : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s2 (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 :=
    fun n h1 h2 => by
      rw [show readBuf32 s2 (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n) from readBuffer_congr s2 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs2_mem])]
      exact hcan_nodes n h1 h2
  obtain ⟨t, rows, csub, ht_pc, ht_6, hr_len, ht_val, _, _, _, ht_out_fr, ht_reg, hcsub_le, ht_run⟩ :=
    honest_subtree oracle ordered heap s2 1 (by decide) (by decide) p2
      ((hs2_reg .x5 (by decide) (by decide)).trans hx5) hs2_6
      ((hs2_reg .x11 (by decide) (by decide)).trans hx11) hs2_13
      ((hs2_reg .x25 (by decide) (by decide)).trans hx25)
      ((hs2_reg .x26 (by decide) (by decide)).trans hx26)
      ((hs2_reg .x27 (by decide) (by decide)).trans hx27)
      hmarks2 hcan2 hparent (Or.inl hmarked) (fun n hn _ hsn => by
        rw [mem_read s2 s _ hs2_mem]
        rcases hsn with ⟨hlo, hm⟩ | h | h
        · exact hd8 n hlo hn hm
        · exact hcapD8 n h
        · exact hcapHi n h)
  let t1 := execInstrBr t (.ADDI .x7 .x0 (BitVec.ofNat 12 1))
  let t2 := execInstrBr t1 (.BEQ .x6 .x7 (BitVec.ofNat 13 52))
  have pt1 : t1.pc = wordPC 331 := by dsimp only [t1, execInstrBr]; rw [pc_setPC, ht_pc, wordPC_add4]
  have hbeq : (t1.getReg .x6 == t1.getReg .x7) = true := by
    rw [beq_iff_eq]
    dsimp only [t1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7), ht_6,
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
  have ht2_eq : t2 = t1.setPC (t1.pc + signExtend13 (BitVec.ofNat 13 52)) := by dsimp only [t2, execInstrBr]; exact ite_eq_left hbeq
  have pt2 : t2.pc = wordPC 344 := by rw [ht2_eq, pc_setPC, pt1]; exact se13_331_to_344
  have ht2_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x28 → r ≠ .x31 → t2.getReg r = s.getReg r :=
    fun r h6 h7 h10 h12 h13 h28 h31 => by
      rw [ht2_eq, getReg_setPC]; dsimp only [t1, execInstrBr]
      rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
      exact (ht_reg r h6 h7 h10 h12 h28 h31).trans (hs2_reg r h6 h13)
  have ht2_mem : t2.mem = t.mem := by rw [ht2_eq, mem_setPC]; dsimp only [t1, execInstrBr]; rw [mem_setPC, mem_setReg]
  have hroot_t2 : readBuf32 t2 (NODE_BUF + 32) = readBuf32 t2 rootPtr := by
    rw [mem_read t2 t _ ht2_mem, mem_read t2 t _ ht2_mem, ht_out_fr rootPtr hroot_out hroot_fit,
        mem_read s2 s _ hs2_mem, hroot]
    exact ht_val
  have h21 := ht2_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h22 := ht2_reg .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨rows, 2 + csub + 2 + 16, hr_len, countMarkedInternal_le_255 ordered,
    countMarkedInternal_le_8K ordered,
    by have : Nat.log2 1 = 0 := rfl; rw [this] at hcsub_le; omega, ?_⟩
  intro fuel
  obtain ⟨u, hrc_run⟩ := root_check_accept_run oracle t2 rootPtr fuel pt2
      ((ht2_reg .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx9)
      ((ht2_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx25)
      (by rw [h21, h22, hx2122]) hroot_al hroot_fit
      (root_dwords t2 _ _ (by decide) hroot_al (by decide) hroot_fit hroot_t2)
  let ex : Execution := ⟨.success, u, 16, 0⟩
  refine ⟨ex.charge (2 + csub + 2 + countMarkedInternal ordered 1 * COMPRESSION_CYCLES) (countMarkedInternal ordered 1),
    ?_,
    by simp [ex, Execution.charge]; omega, by simp [ex, Execution.charge], rfl⟩
  · rw [show (2 + csub + 2 + 16) + countMarkedInternal ordered 1 + fuel = 1 + (1 + (csub + countMarkedInternal ordered 1 + (1 + (1 + (16 + fuel))))) by omega,
        eval_record_step_one oracle s s1 _ _ (fetch_frontierHead 0 (by decide) s (by rw [hpc])) (ord_addi s _ _ _),
        eval_record_step_one oracle s1 s2 _ _ (fetch_frontierHead 1 (by decide) s1 (by rw [p1])) (ord_addi s1 _ _ _),
        ht_run,
        eval_record_step_one oracle t t1 _ _ (fetch_frontierTail 0 (by decide) t (by rw [ht_pc])) (ord_addi t _ _ _),
        eval_record_step_one oracle t1 t2 _ _ (fetch_frontierTail 1 (by decide) t1 (by rw [pt1])) (ord_beq t1 _ _ _),
        hrc_run]
    simp only [ex, Execution.charge, hcyc_fh 0 (by decide), hcyc_fh 1 (by decide), hcyc_ft 0 (by decide), hcyc_ft 1 (by decide), List.append_nil, Nat.add_zero, Nat.zero_add, Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]
    omega

theorem frontier_walk_accept (oracle : Oracle) (ordered : List Index) (heap : Nat → BitVec 256) (s : MachineState) (rootPtr fuel : Nat)
    (hpc : s.pc = wordPC 285)
    (hx5 : s.getReg .x5 = 0)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 rootPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx2122 : s.getReg .x21 = s.getReg .x22)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 256)
    (hroot_al : rootPtr % 8 = 0) (hroot_fit : rootPtr + 32 ≤ MEM_CAP)
    (hroot_out : rootPtr + 32 ≤ NODE_BUF ∨ NODE_BUF + 16384 ≤ rootPtr)
    (hmarks : ∀ n, 1 ≤ n → n < 512 →
      s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0)
    (hcan_nodes : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0)
    (hmarked : markOf ordered 1 = true)
    (hroot : readBuf32 s rootPtr = heap 1)
    (hd8 : ∀ n, 256 ≤ n → n < 512 → markOf ordered n = true →
      readBuf32 s (NODE_BUF + 32 * n) = heap n)
    (hcapD8 : ∀ n ∈ capD8Nodes ordered, readBuf32 s (NODE_BUF + 32 * n) = heap n)
    (hcapHi : ∀ n ∈ capHiNodes ordered, readBuf32 s (NODE_BUF + 32 * n) = heap n)
    (hparent : ∀ p, 1 ≤ p → p < 256 →
      heap p = narrowStore (oracle.compression (pathPair (2 * p) (heap (2 * p)) (heap (2 * p + 1))))) :
    let m := countMarkedInternal ordered 1
    ∃ (ex : Execution) (rows : List PublicRow) (cyc : Nat),
      rows.length = m ∧ m ≤ 255 ∧ m ≤ 8 * ordered.length ∧ cyc ≤ 15354 ∧
      checkEvaluation oracle (recordRows (execute cimg (cyc + m + fuel) s false)) =
        ((ex, rows), m) ∧
      ex.cycles = cyc + m * COMPRESSION_CYCLES ∧ ex.oracleCalls = m ∧
      ex.exit = .success := by
  obtain ⟨rows, cyc, hlen, hm, hmk, hcyc, hrun⟩ :=
    frontier_walk_accept_all oracle ordered heap s rootPtr hpc hx5 hx9 hx11 hx2122 hx25 hx26 hx27
      hroot_al hroot_fit hroot_out hmarks hcan_nodes hmarked hroot hd8 hcapD8 hcapHi hparent
  obtain ⟨ex, hex⟩ := hrun fuel
  exact ⟨ex, rows, cyc, hlen, hm, hmk, hcyc, hex⟩

end CommitGolfCandidate.W64C7.HonestFrontier
