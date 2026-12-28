import CommitGolfCandidate.FastCommit.LeafBody
import CommitGolfCandidate.FastCommit.Node
import CommitGolfCandidate.FastCommit.Cap

/-! Design Beta-Clean 298-word commit: loops (`fc_leaf_phase`, `fc_hard5_phase`, `fc_hard6_phase`,
`fc_cap4_phase`).

| phase | words | steps | cycles | calls |
|---|---|---:|---:|---:|
| leaf phase (2^24 leaves) | 45..117 | 1,224,736,768 | 2,566,914,048 | 184,549,376 |
| hard5 phase (h = 1..11) | 118..172 | 318,611,753 | 955,834,665 | 83,845,120 |
| hard6 phase (h = 12..16) | 173..222 | 166,794 | 523,914 | 47,616 |
| cap4 phase (l = 0..2) | 223..266 | 10,027 | 10,615 | 84 | -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp OracleSpec

attribute [local irreducible] CommitGolf.Artifact.commitCode CommitGolf.Artifact.commitData

/-! ### Generic Branch & Frame Helpers -/

theorem fc_branch_regs (s : MachineState) (ins : Instr) (h : instrDestReg ins = none) (r : Reg) :
    (execInstrBr s ins).getReg r = s.getReg r :=
  getReg_execInstrBr_of_ne s ins r (by rw [h]; simp)

theorem fc_bne_pc (s : MachineState) (r1 r2 : Reg) (off : BitVec 13) :
    (execInstrBr s (.BNE r1 r2 off)).pc =
      if s.getReg r1 = s.getReg r2 then s.pc + 4 else s.pc + signExtend13 off := by
  by_cases h : s.getReg r1 = s.getReg r2
  · simp only [execInstrBr, h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc]
  · have h' : (s.getReg r1 != s.getReg r2) = true := by simpa using h
    simp only [execInstrBr, h', h, ↓reduceIte, setPC_pc]

theorem fc_bltu_pc (s : MachineState) (r1 r2 : Reg) (off : BitVec 13) :
    (execInstrBr s (.BLTU r1 r2 off)).pc =
      if BitVec.ult (s.getReg r1) (s.getReg r2) = true then s.pc + signExtend13 off else s.pc + 4 := by
  simp only [execInstrBr]; split <;> rfl

theorem fc_jal_pc (s : MachineState) (off : BitVec 21) :
    (execInstrBr s (.JAL .x0 off)).pc = s.pc + signExtend21 off := rfl

theorem fc_jal_regs (s : MachineState) (off : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 off)).getReg r = s.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_if]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem fc_treeNode_succ (c : Compression) (f : Nat → Digest) (h u : Nat) (hh : 1 ≤ h) :
    treeNode c f h u = parentDigest c h (treeNode c f (h - 1) (2 * u)) (treeNode c f (h - 1) (2 * u + 1)) := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  rfl

theorem fc_pow_level (h : Nat) (hh : 1 ≤ h) (hD : h ≤ DEPTH) :
    2 ^ (DEPTH - (h - 1)) = 2 * 2 ^ (DEPTH - h) := by
  rw [show DEPTH - (h - 1) = DEPTH - h + 1 by omega, Nat.pow_succ]; omega

theorem fc_pow_bounds (h : Nat) (hh : 1 ≤ h ∧ h ≤ 16) :
    2 ≤ 2 ^ (DEPTH - h) ∧ 2 ^ (DEPTH - h) ≤ LENGTH / 2 := by
  have hD : DEPTH = 24 := depth_eq
  have hL : LENGTH = 16777216 := len_eq
  refine ⟨?_, ?_⟩
  · calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (DEPTH - h) := Nat.pow_le_pow_right (by decide) (by omega)
  · calc 2 ^ (DEPTH - h) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = LENGTH / 2 := by rw [hL]

theorem fc_frame_slot {s s' : MachineState} {o : Nat}
    (hframe : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * o + 8 * j)) →
      addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * o + 56) → s'.getMem addr = s.getMem addr)
    (ho : o + 1 < 2 * LENGTH) {t k : Nat} (ht : t < 2 * LENGTH) (hk : k < 4) (h1 : t ≠ o)
    (h2 : t ≠ o + 1) :
    s'.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) =
      s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) :=
  hframe _ (fun j hj => heap_word_ne_heap_word ht (by omega) hk hj h1) (by
    rw [show COMMIT_TRAP_BASE + 32 * o + 56 = COMMIT_TRAP_BASE + 32 * (o + 1) + 8 * 3 by omega]
    exact heap_word_ne_heap_word ht ho hk (by decide) h2)

theorem fc_frame_slot_salts {s s' : MachineState} {o : Nat} {salts : Index → Salt}
    (hframe : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * o + 8 * j)) →
      addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * o + 56) → s'.getMem addr = s.getMem addr)
    (ho : o + 1 < 2 * LENGTH) (h : SaltsOK s salts) : SaltsOK s' salts := by
  intro i b hb
  have hi := i.isLt; have hL : LENGTH = 16777216 := len_eq
  rw [maskSaltByte_eq_of_getMem_eq s' s b _ (by simp only [COMMIT_SALT_BASE, COMMIT_TRAP_BASE]; omega)
    (hframe _ (fun j hj => salt_dw_ne_heap_word hb (by omega) hj) (by
      rw [show COMMIT_TRAP_BASE + 32 * o + 56 = COMMIT_TRAP_BASE + 32 * (o + 1) + 8 * 3 by omega]
      exact salt_dw_ne_heap_word hb ho (by decide)))]
  exact h i b hb

theorem fc_frame_slot_H {s s' : MachineState} {o : Nat}
    (hframe : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * o + 8 * j)) →
      addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * o + 56) → s'.getMem addr = s.getMem addr)
    (ho : o + 1 < 2 * LENGTH) (h : ZeroUpper s SCRATCH_IO) : ZeroUpper s' SCRATCH_IO :=
  ZeroUpper.of_frame h (fun k hk => by
    rw [show SCRATCH_IO + 32 + 8 * k = SCRATCH_IO + 8 * (4 + k) by omega]
    exact hframe _ (fun j hj => (heap_word_ne_io (by omega) hj (by omega)).symm) (by
      rw [show COMMIT_TRAP_BASE + 32 * o + 56 = COMMIT_TRAP_BASE + 32 * (o + 1) + 8 * 3 by omega]
      exact (heap_word_ne_io ho (by decide) (by omega)).symm))

theorem fc_frame_H_slot {s s' : MachineState}
    (hframe : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
      addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) → s'.getMem addr = s.getMem addr)
    {t k : Nat} (ht : t < 2 * LENGTH) (hk : k < 4) :
    s'.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) =
      s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) :=
  hframe _ (fun j hj => heap_word_ne_io ht hk (by omega))
    (by rw [show SCRATCH_IO + 56 = SCRATCH_IO + 8 * 7 by rfl]; exact heap_word_ne_io ht hk (by decide))

theorem fc_frame_H_salts {s s' : MachineState} {salts : Index → Salt}
    (hframe : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
      addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) → s'.getMem addr = s.getMem addr)
    (h : SaltsOK s salts) : SaltsOK s' salts := by
  intro i b hb
  have hi := i.isLt; have hL : LENGTH = 16777216 := len_eq
  rw [maskSaltByte_eq_of_getMem_eq s' s b _ (by simp only [COMMIT_SALT_BASE, COMMIT_TRAP_BASE]; omega)
    (hframe _ (fun j hj => salt_dw_ne_io hb (by omega))
      (by rw [show SCRATCH_IO + 56 = SCRATCH_IO + 8 * 7 by rfl]; exact salt_dw_ne_io hb (by decide)))]
  exact h i b hb

theorem fc_no_mem_valid (blk : List Instr) (h : blk.all (fun i => match i with
    | .LD .. | .LW .. | .LH .. | .LB .. | .LWU .. | .LHU .. | .LBU ..
    | .SD .. | .SW .. | .SH .. | .SB .. => false | _ => true) = true) (s : MachineState) :
    ∀ (i : Nat) (hi : i < blk.length),
      memoryArgumentsValid ((blk.take i).foldl execInstrBr s) blk[i] = true := by
  intro i hi
  have hm : (match blk[i] with
    | .LD .. | .LW .. | .LH .. | .LB .. | .LWU .. | .LHU .. | .LBU ..
    | .SD .. | .SW .. | .SH .. | .SB .. => false | _ => true) = true :=
    List.all_eq_true.mp h blk[i] (List.getElem_mem hi)
  cases hins : blk[i] <;> simp [hins] at hm <;> rfl

/-! ### Phase 1: Leaf Loop (`45..117`, `2^24` iterations) -/

theorem fc_leaf_phase (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (s : MachineState) (hpc : s.pc = fcPC 45) (hregs : LeafRegs s 0)
    (hmsg : ∀ v (hv : v < LENGTH), ∀ w < 32,
      s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w)
    (hsalts : SaltsOK s salts) (hH : ZeroUpper s SCRATCH_IO)
    (hzero : ∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
      s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) :
    ∃ s', CommitSeg oracle 1224736768 2566914048 184549376 s s' ∧
      s'.pc = fcPC 118 ∧ FastABI s' ∧
      s'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      (∀ v < LENGTH, readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot 0 v) 32 =
        honestLeafFn oracle.compression oracle.permutation message salts v) ∧
      (∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
        s'.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) ∧
      SaltsOK s' salts ∧ ZeroUpper s' SCRATCH_IO := by
  have hL : LENGTH = 16777216 := len_eq
  have hgo : ∀ rem u, 0 < rem → u + rem = LENGTH → ∀ st,
      st.pc = fcPC 45 → LeafRegs st u →
      (∀ v (hv : v < LENGTH), u ≤ v → ∀ w < 32,
        st.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w) →
      (∀ v < u, readBuffer st (COMMIT_LEAF_BASE + 32 * v) 32 =
        honestLeafFn oracle.compression oracle.permutation message salts v) →
      (∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
        st.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) →
      SaltsOK st salts → ZeroUpper st SCRATCH_IO →
      ∃ st', CommitSeg oracle (73 * rem) (153 * rem) (11 * rem) st st' ∧
        st'.pc = fcPC 118 ∧ FastABI st' ∧
        st'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
        (∀ v < LENGTH, readBuffer st' (COMMIT_LEAF_BASE + 32 * v) 32 =
          honestLeafFn oracle.compression oracle.permutation message salts v) ∧
        (∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
          st'.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) ∧
        SaltsOK st' salts ∧ ZeroUpper st' SCRATCH_IO := by
    intro rem
    induction rem with
    | zero => intro u hpos _ _ _ _ _ _ _ _ _; omega
    | succ r ih =>
      intro u _ hu st hst_pc hst_r hst_msg hst_done hst_z hst_salts hst_H
      have huL : u < LENGTH := by omega
      obtain ⟨st1, seg1, pc1, r1, abi1, leaf1, frame1⟩ :=
        fc_leaf_iter_spec oracle message salts u huL st hst_pc hst_r (hst_msg u huL (le_refl _)) hst_salts
      have hne_E_L : ∀ a, COMMIT_TRAP_BASE ≤ a → a < 2 ^ 64 →
          ∀ k < 41, BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u - 72 + 8 * k) :=
        fun a ha1 ha2 k hk => bv64_ne_of_lt ha2 (by unfold COMMIT_MSG_BASE; omega)
          (by unfold COMMIT_TRAP_BASE COMMIT_MSG_BASE at *; omega)
      have hdone1 : ∀ v < u + 1, readBuffer st1 (COMMIT_LEAF_BASE + 32 * v) 32 =
          honestLeafFn oracle.compression oracle.permutation message salts v := by
        intro v hv
        by_cases hvu : v = u
        · subst hvu; exact leaf1
        · rw [readBuffer_32_congr st1 st _ (by unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; omega) (fun j hj =>
            frame1 _ (hne_E_L _ (by unfold COMMIT_LEAF_BASE; omega) (by unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; omega))
              (fun j' hj' => bv64_ne_of_lt (by unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; omega)
                (by unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; omega) (by omega)))]
          exact hst_done v (by omega)
      have hz1 : ∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
          st1.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0 := fun t ht1 ht2 k hk => by
        rw [frame1 _ (hne_E_L _ (by omega) (by unfold COMMIT_TRAP_BASE; omega))
            (fun j hj => bv64_ne_of_lt (by unfold COMMIT_TRAP_BASE; omega)
              (by unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; omega)
              (by unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; omega))]
        exact hst_z t ht1 ht2 k hk
      have hsalts1 : SaltsOK st1 salts := fun i b hb => by
        have hi := i.isLt
        have ha : COMMIT_SALT_BASE + 16 * i.val + b < 2 ^ 64 := by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega
        have hdw : 8 * ((COMMIT_SALT_BASE + 16 * i.val + b) / 8) = COMMIT_SALT_BASE + 16 * i.val + 8 * (b / 8) := by
          unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega
        rw [maskSaltByte_eq_of_getMem_eq st1 st b _ ha (by
          rw [hdw]
          exact frame1 _ (hne_E_L _ (by unfold COMMIT_SALT_BASE; omega) (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega))
            (fun j hj => bv64_ne_of_lt (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega)
              (by unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; omega)
              (by unfold COMMIT_SALT_BASE COMMIT_LEAF_BASE COMMIT_TRAP_BASE; omega)))]
        exact hst_salts i b hb
      have hH1 : ZeroUpper st1 SCRATCH_IO := ZeroUpper.of_frame hst_H fun k hk =>
        frame1 _ (hne_E_L _ (by unfold SCRATCH_IO COMMIT_TRAP_BASE; omega) (by unfold SCRATCH_IO; omega))
          (fun j hj => bv64_ne_of_lt (by unfold SCRATCH_IO; omega)
            (by unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; omega)
            (by unfold SCRATCH_IO COMMIT_LEAF_BASE COMMIT_TRAP_BASE; omega))
      cases r with
      | zero =>
        simp only [show ¬ (u + 1 < LENGTH) by omega, ↓reduceIte] at pc1
        exact ⟨st1, seg1.cast (by omega) (by omega) (by omega), pc1, abi1, r1.1.2.1,
          fun v hv => hdone1 v (by omega), hz1, hsalts1, hH1⟩
      | succ r' =>
        simp only [show u + 1 < LENGTH by omega, ↓reduceIte] at pc1
        have hmsg1 : ∀ v (hv : v < LENGTH), u + 1 ≤ v → ∀ w < 32,
            st1.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w := by
          intro v hv huv w hw
          rw [frame1 _ (fun k hk => bv64_ne_of_lt (by unfold COMMIT_MSG_BASE; omega) (by unfold COMMIT_MSG_BASE; omega) (by unfold COMMIT_MSG_BASE; omega))
              (fun j hj => bv64_ne_of_lt (by unfold COMMIT_MSG_BASE; omega) (by unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; omega)
                (by unfold COMMIT_MSG_BASE COMMIT_LEAF_BASE COMMIT_TRAP_BASE; omega))]
          exact hst_msg v hv (by omega) w hw
        obtain ⟨st2, seg2, pc2, abi2, x21_2, done2, z2, salts2, H2⟩ :=
          ih (u + 1) (by omega) (by omega) st1 pc1 r1 hmsg1 hdone1 hz1 hsalts1 hH1
        exact ⟨st2, (seg1.trans seg2).cast (by omega) (by omega) (by omega), pc2, abi2, x21_2, done2, z2, salts2, H2⟩
  obtain ⟨s', seg, pc, abi, x21, done, z, salts', H'⟩ :=
    hgo LENGTH 0 (by omega) (by omega) s hpc hregs (fun v hv _ w hw => hmsg v hv w hw)
      (fun v hv => by omega) hzero hsalts hH
  refine ⟨s', seg.cast (by rw [hL]) (by rw [hL]) (by rw [hL]), pc, abi, x21,
    fun v hv => ?_, z, salts', H'⟩
  have hslot : COMMIT_TRAP_BASE + 32 * heapSlot 0 v = COMMIT_LEAF_BASE + 32 * v := by
    unfold COMMIT_LEAF_BASE heapSlot DEPTH LENGTH LOG_LENGTH; omega
  rw [hslot]; exact done v hv

/-! ### Unified Hardened-Level Engine (`h = 1..11` and `h = 12..16`) -/

private def FcHMem (oracle : Oracle) (message : Message) (salts : Index → Salt) (s : MachineState)
    (h n j : Nat) : Prop :=
  (∀ h' < h, ∀ u < 2 ^ (DEPTH - h'), readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot h' u) 32 =
    treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h' u) ∧
  (∀ u < j, readBuffer s (COMMIT_TRAP_BASE + 32 * (n + u)) 32 =
    treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h u) ∧
  (∀ t, 1 ≤ t → t < n → ∀ k < 4, s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) ∧
  (∀ t, n + j + 1 ≤ t → t < 2 * n → ∀ k < 4,
    s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) ∧
  (j < n - 1 → ZeroUpper s (COMMIT_TRAP_BASE + 32 * (n + j)))

/-- Parameterized single-level hardened engine (post-level-setup) shared by Phase A (`k=5`) and Phase B (`k=6`). -/
private theorem fc_hlevel_generic (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (h hEnd bodyPC bodyEndPC copyPC lvlPC stepPC nextPC : Nat)
    (bodySt bodyCy bodyCalls : Nat)
    (hh : 1 ≤ h ∧ h < hEnd ∧ hEnd ≤ 17)
    (hK : Nat) (copyBlk stepBlk : List Instr)
    (hCopyEq : copyBlk = copy4Block .x27)
    (hStepEq : stepBlk = [.ADDI .x24 .x24 1#12, .SRLI .x19 .x19 1#6])
    (hbmCopy : BlockMatches CommitGolf.Artifact.commitCode copyPC copyBlk)
    (hbmStep : BlockMatches CommitGolf.Artifact.commitCode stepPC stepBlk)
    (hStepPC : copyPC + 8 = stepPC) (hBrLvlPC : stepPC + 2 < 298)
    (hBodyEnd : bodyEndPC + 4 = copyPC) (hCopyBd : copyPC + 10 < 298)
    (offBody offBne offLvl : BitVec 13) (offJal21 : BitVec 21)
    (hDec0 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨bodyEndPC, by omega⟩) = some (.base (.BLTU .x12 .x27 offBody)))
    (hDec1 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨bodyEndPC + 1, by omega⟩) = some (.base (.BNE .x12 .x27 offBne)))
    (hDec2 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨bodyEndPC + 2, by omega⟩) = some (.base (.ADDI .x12 .x21 0#12)))
    (hDec3 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨bodyEndPC + 3, by omega⟩) = some (.base (.JAL .x0 offJal21)))
    (hDecLvl : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨stepPC + 2, hBrLvlPC⟩) = some (.base (.BLTU .x24 .x25 offLvl)))
    (hOffBody : fcPC bodyEndPC + signExtend13 offBody = fcPC bodyPC)
    (hOffBne : fcPC (bodyEndPC + 1) + signExtend13 offBne = fcPC copyPC)
    (hOffJal : fcPC (bodyEndPC + 3) + signExtend21 offJal21 = fcPC bodyPC)
    (hOffLvl : fcPC (stepPC + 2) + signExtend13 offLvl = fcPC lvlPC)
    (hNextEq : fcPC (stepPC + 3) = fcPC nextPC)
    (hBody : ∀ (P O : Nat) (L R : Digest) (st : MachineState),
      st.pc = fcPC bodyPC → FastABI st →
      st.getReg .x8 = BitVec.ofNat 64 P → st.getReg .x12 = BitVec.ofNat 64 O →
      st.getReg .x22 = BitVec.ofNat 64 hK →
      st.getReg .x20 = BitVec.ofNat 64 (15 + h) →
      st.getReg .x14 = BitVec.ofNat 64 (32 + 8 * h) →
      st.getReg .x15 = BitVec.ofNat 64 (33 + 8 * h) →
      st.getReg .x16 = BitVec.ofNat 64 (34 + 8 * h) →
      st.getReg .x17 = BitVec.ofNat 64 (35 + 8 * h) →
      (12 ≤ h → st.getReg .x28 = BitVec.ofNat 64 (36 + 8 * h)) →
      P % 8 = 0 ∧ P + 64 ≤ MEMORY_BYTES → O % 8 = 0 ∧ O + 64 ≤ MEMORY_BYTES →
      (P + 64 ≤ O ∨ O + 64 ≤ P) →
      readBuffer st P 32 = L → readBuffer st (P + 32) 32 = R →
      L.extractLsb' 248 8 = 0#8 → R.extractLsb' 248 8 = 0#8 →
      ZeroUpper st O →
      ∃ st', CommitSeg oracle bodySt bodyCy bodyCalls st st' ∧ st'.pc = fcPC bodyEndPC ∧
        readBuffer st' O 32 = parentDigest oracle.compression h L R ∧
        ZeroUpper st' O ∧
        st'.getReg .x8 = BitVec.ofNat 64 (P + 64) ∧ st'.getReg .x12 = BitVec.ofNat 64 (O + 32) ∧
        (∀ r, r ∉ [.x6, .x8, .x10, .x12] → st'.getReg r = st.getReg r) ∧
        (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (O + 8 * j)) → addr ≠ BitVec.ofNat 64 (O + 56) →
          st'.getMem addr = st.getMem addr))
    (s1 : MachineState) (hpc1 : s1.pc = fcPC bodyPC) (habi1 : FastABI s1)
    (hx9 : s1.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx21 : s1.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : s1.getReg .x22 = BitVec.ofNat 64 hK)
    (hx24 : s1.getReg .x24 = BitVec.ofNat 64 h)
    (hx25 : s1.getReg .x25 = BitVec.ofNat 64 hEnd)
    (hx19 : s1.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h)))
    (hx8 : s1.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64 * 2 ^ (DEPTH - h)))
    (hx12 : s1.getReg .x12 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * 2 ^ (DEPTH - h)))
    (hx27 : s1.getReg .x27 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (2 * 2 ^ (DEPTH - h) - 1)))
    (hx20 : s1.getReg .x20 = BitVec.ofNat 64 (15 + h))
    (hx14 : s1.getReg .x14 = BitVec.ofNat 64 (32 + 8 * h))
    (hx15 : s1.getReg .x15 = BitVec.ofNat 64 (33 + 8 * h))
    (hx16 : s1.getReg .x16 = BitVec.ofNat 64 (34 + 8 * h))
    (hx17 : s1.getReg .x17 = BitVec.ofNat 64 (35 + 8 * h))
    (hx28 : 12 ≤ h → s1.getReg .x28 = BitVec.ofNat 64 (36 + 8 * h))
    (hlow : ∀ h' < h, ∀ u < 2 ^ (DEPTH - h'), readBuffer s1 (COMMIT_TRAP_BASE + 32 * heapSlot h' u) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h' u)
    (hzero : ∀ t, 1 ≤ t → t < 2 ^ (DEPTH - h + 1) → ∀ k < 4,
      s1.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0)
    (hsalts : SaltsOK s1 salts) (hH : ZeroUpper s1 SCRATCH_IO) :
    let n := 2 ^ (DEPTH - h)
    ∃ s', CommitSeg oracle ((bodySt + 1) * n + 15) ((bodyCy + 1) * n + 15) (bodyCalls * n) s1 s' ∧
      s'.pc = fcPC (if h + 1 < hEnd then lvlPC else nextPC) ∧ FastABI s' ∧
      s'.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
      s'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s'.getReg .x22 = BitVec.ofNat 64 hK ∧
      s'.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧ s'.getReg .x25 = BitVec.ofNat 64 hEnd ∧
      s'.getReg .x19 = BitVec.ofNat 64 (n / 2) ∧
      (∀ h' < h + 1, ∀ u < 2 ^ (DEPTH - h'), readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h' u) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h' u) ∧
      (∀ t, 1 ≤ t → t < n → ∀ k < 4,
        s'.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) ∧
      SaltsOK s' salts ∧ ZeroUpper s' SCRATCH_IO := by
  have hL : LENGTH = 16777216 := len_eq
  have hD : DEPTH = 24 := depth_eq
  obtain ⟨hn1, hn2⟩ := fc_pow_bounds h ⟨hh.1, by omega⟩
  have hpow := fc_pow_level h hh.1 (by omega)
  have hpow1 : 2 ^ (DEPTH - h + 1) = 2 * 2 ^ (DEPTH - h) := by rw [Nat.pow_succ]; omega
  set n := 2 ^ (DEPTH - h)
  let InvRegs (st : MachineState) : Prop :=
    FastABI st ∧ st.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
    st.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ st.getReg .x22 = BitVec.ofNat 64 hK ∧
    st.getReg .x24 = BitVec.ofNat 64 h ∧ st.getReg .x25 = BitVec.ofNat 64 hEnd ∧
    st.getReg .x19 = BitVec.ofNat 64 n ∧ st.getReg .x27 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (2 * n - 1)) ∧
    st.getReg .x20 = BitVec.ofNat 64 (15 + h) ∧
    st.getReg .x14 = BitVec.ofNat 64 (32 + 8 * h) ∧ st.getReg .x15 = BitVec.ofNat 64 (33 + 8 * h) ∧
    st.getReg .x16 = BitVec.ofNat 64 (34 + 8 * h) ∧ st.getReg .x17 = BitVec.ofNat 64 (35 + 8 * h) ∧
    (12 ≤ h → st.getReg .x28 = BitVec.ofNat 64 (36 + 8 * h))
  have hInv_pres : ∀ {st st' : MachineState}, InvRegs st →
      (∀ r, r ∉ [.x6, .x8, .x10, .x12] → st'.getReg r = st.getReg r) → InvRegs st' := fun {st st'} hr hp =>
    ⟨⟨(hp .x5 (by decide)).trans hr.1.1, (hp .x11 (by decide)).trans hr.1.2.1, (hp .x13 (by decide)).trans hr.1.2.2⟩,
     (hp .x9 (by decide)).trans hr.2.1, (hp .x21 (by decide)).trans hr.2.2.1, (hp .x22 (by decide)).trans hr.2.2.2.1,
     (hp .x24 (by decide)).trans hr.2.2.2.2.1, (hp .x25 (by decide)).trans hr.2.2.2.2.2.1,
     (hp .x19 (by decide)).trans hr.2.2.2.2.2.2.1, (hp .x27 (by decide)).trans hr.2.2.2.2.2.2.2.1,
     (hp .x20 (by decide)).trans hr.2.2.2.2.2.2.2.2.1, (hp .x14 (by decide)).trans hr.2.2.2.2.2.2.2.2.2.1,
     (hp .x15 (by decide)).trans hr.2.2.2.2.2.2.2.2.2.2.1, (hp .x16 (by decide)).trans hr.2.2.2.2.2.2.2.2.2.2.2.1,
     (hp .x17 (by decide)).trans hr.2.2.2.2.2.2.2.2.2.2.2.2.1,
     fun h12 => (hp .x28 (by decide)).trans (hr.2.2.2.2.2.2.2.2.2.2.2.2.2 h12)⟩
  -- 1. Inner node loop for j = 0 .. n - 2 (`n - 1` iterations, each body + BLTU)
  have hloop : ∀ k j, j + k = n - 1 → ∀ st,
      st.pc = fcPC bodyPC → InvRegs st →
      st.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64 * (n + j)) →
      st.getReg .x12 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (n + j)) →
      FcHMem oracle message salts st h n j → SaltsOK st salts → ZeroUpper st SCRATCH_IO →
      ∃ st', CommitSeg oracle ((bodySt + 1) * k) ((bodyCy + 1) * k) (bodyCalls * k) st st' ∧
        st'.pc = fcPC (if k = 0 then bodyPC else bodyEndPC + 1) ∧ InvRegs st' ∧
        st'.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64 * (2 * n - 1)) ∧
        st'.getReg .x12 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (2 * n - 1)) ∧
        FcHMem oracle message salts st' h n (n - 1) ∧ SaltsOK st' salts ∧ ZeroUpper st' SCRATCH_IO := by
    intro k
    induction k with
    | zero =>
      intro j hj st hpc hr h8 h12 hm hs hH0
      have hj_eq : j = n - 1 := by omega
      subst hj_eq
      refine ⟨st, CommitSeg.refl oracle st, hpc, hr, ?_, ?_, hm, hs, hH0⟩
      · rw [h8, show n + (n - 1) = 2 * n - 1 by omega]
      · rw [h12, show n + (n - 1) = 2 * n - 1 by omega]
    | succ k' ih =>
      intro j hj st hpc hr h8 h12 hm hs hH0
      obtain ⟨hm_low, hm_cur, hm_zlo, hm_zhi, hm_Z⟩ := hm
      have hL_rb : readBuffer st (COMMIT_TRAP_BASE + 64 * (n + j)) 32 =
          treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) (h - 1) (2 * j) := by
        have hEq : COMMIT_TRAP_BASE + 64 * (n + j) = COMMIT_TRAP_BASE + 32 * heapSlot (h - 1) (2 * j) := by
          unfold heapSlot; rw [hpow]; omega
        rw [hEq]; exact hm_low (h - 1) (by omega) (2 * j) (by rw [hpow]; omega)
      have hR_rb : readBuffer st (COMMIT_TRAP_BASE + 64 * (n + j) + 32) 32 =
          treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) (h - 1) (2 * j + 1) := by
        have hEq : COMMIT_TRAP_BASE + 64 * (n + j) + 32 = COMMIT_TRAP_BASE + 32 * heapSlot (h - 1) (2 * j + 1) := by
          unfold heapSlot; rw [hpow]; omega
        rw [hEq]; exact hm_low (h - 1) (by omega) (2 * j + 1) (by rw [hpow]; omega)
      obtain ⟨st1, seg1, pc1, out1, Z1, x8_1, x12_1, reg1, frame1⟩ := hBody
        (COMMIT_TRAP_BASE + 64 * (n + j)) (COMMIT_TRAP_BASE + 32 * (n + j)) _ _ st hpc hr.1 h8 h12
        hr.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.1
        hr.2.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.2.2
        ⟨by unfold COMMIT_TRAP_BASE; omega, by unfold COMMIT_TRAP_BASE MEMORY_BYTES; omega⟩
        ⟨by unfold COMMIT_TRAP_BASE; omega, by unfold COMMIT_TRAP_BASE MEMORY_BYTES; omega⟩
        (Or.inr (by omega)) hL_rb hR_rb
        (treeNode_clean248 _ _ (honestLeafFn_clean248 _ _ _ _) (h - 1) (2 * j))
        (treeNode_clean248 _ _ (honestLeafFn_clean248 _ _ _ _) (h - 1) (2 * j + 1)) (hm_Z (by omega))
      have segBr := CommitSeg.single oracle (.BLTU .x12 .x27 offBody) (by omega) hDec0 (by simp) st1 pc1 rfl
      let st2 := execInstrBr st1 (.BLTU .x12 .x27 offBody)
      have h2_reg : ∀ r, st2.getReg r = st1.getReg r := fun r => fc_branch_regs st1 _ rfl r
      have h2_mem : ∀ a, st2.getMem a = st1.getMem a := fun a => by dsimp only [st2, execInstrBr]; split_ifs <;> rfl
      have hr2 : InvRegs st2 := hInv_pres (hInv_pres hr reg1) (fun r _ => h2_reg r)
      have h8_2 : st2.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64 * (n + (j + 1))) := by
        rw [h2_reg, x8_1]; congr 1
      have h12_2 : st2.getReg .x12 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (n + (j + 1))) := by
        rw [h2_reg, x12_1]; congr 1
      have hult : BitVec.ult (st1.getReg .x12) (st1.getReg .x27) = decide (j + 1 < n - 1) := by
        rw [x12_1, (hInv_pres hr reg1).2.2.2.2.2.2.2.1]
        simp only [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold COMMIT_TRAP_BASE; omega : COMMIT_TRAP_BASE + 32 * (n + j) + 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by unfold COMMIT_TRAP_BASE; omega : COMMIT_TRAP_BASE + 32 * (2 * n - 1) < 2 ^ 64)]
        by_cases hlt : j + 1 < n - 1 <;> simp [hlt, show (COMMIT_TRAP_BASE + 32 * (n + j) + 32 < COMMIT_TRAP_BASE + 32 * (2 * n - 1)) ↔ (j + 1 < n - 1) by omega]
      have pc2 : st2.pc = fcPC (if j + 1 < n - 1 then bodyPC else bodyEndPC + 1) := by
        rw [fc_bltu_pc, hult, pc1]
        by_cases hlt : j + 1 < n - 1
        · simp only [hlt, decide_true, ↓reduceIte, hOffBody]
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, pc_add_4]; unfold fcPC; congr 1
      have hframe2 : ∀ addr, (∀ i < 4, addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (n + j) + 8 * i)) →
          addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (n + j) + 56) → st2.getMem addr = st.getMem addr :=
        fun addr ha h56 => (h2_mem addr).trans (frame1 addr ha h56)
      have hm2 : FcHMem oracle message salts st2 h n (j + 1) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro h' hh' u hu
          have hge : 2 * n ≤ heapSlot h' u := by
            have : 2 * n ≤ 2 ^ (DEPTH - h') := by rw [← hpow]; exact Nat.pow_le_pow_right (by decide) (by omega)
            unfold heapSlot; omega
          have hsl := heapSlot_lt_2len (show h' < DEPTH by omega) hu
          rw [readBuffer_32_congr st2 st _ (by unfold COMMIT_TRAP_BASE; omega)
              (fun i hi => fc_frame_slot hframe2 (by omega) hsl hi (by omega) (by omega))]
          exact hm_low h' hh' u hu
        · intro u hu
          by_cases huj : u = j
          · subst huj
            rw [readBuffer_32_congr st2 st1 _ (by unfold COMMIT_TRAP_BASE; omega) (fun _ _ => h2_mem _),
                out1, fc_treeNode_succ _ _ h u hh.1]
          · rw [readBuffer_32_congr st2 st _ (by unfold COMMIT_TRAP_BASE; omega)
                (fun i hi => fc_frame_slot hframe2 (by omega) (by omega) hi (by omega) (by omega))]
            exact hm_cur u (by omega)
        · intro t ht1 ht2 k' hk'
          rw [fc_frame_slot hframe2 (by omega) (by omega) hk' (by omega) (by omega)]
          exact hm_zlo t ht1 ht2 k' hk'
        · intro t ht1 ht2 k' hk'
          rw [fc_frame_slot hframe2 (by omega) (by omega) hk' (by omega) (by omega)]
          exact hm_zhi t (by omega) ht2 k' hk'
        · intro hj_lt
          have hz_next : ∀ k' < 4, st2.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (n + (j + 1)) + 32 + 8 * k')) = 0 := by
            intro k' hk'
            rw [show COMMIT_TRAP_BASE + 32 * (n + (j + 1)) + 32 + 8 * k' = COMMIT_TRAP_BASE + 32 * (n + j + 2) + 8 * k' by omega,
                fc_frame_slot hframe2 (by omega) (by omega) hk' (by omega) (by omega)]
            exact hm_zhi (n + j + 2) (by omega) (by omega) k' hk'
          exact ⟨hz_next 0 (by decide), hz_next 1 (by decide), hz_next 2 (by decide), by rw [hz_next 3 (by decide)]; rfl⟩
      have hs2 : SaltsOK st2 salts := fc_frame_slot_salts hframe2 (by omega) hs
      have hH2 : ZeroUpper st2 SCRATCH_IO := fc_frame_slot_H hframe2 (by omega) hH0
      cases k' with
      | zero =>
        simp only [show ¬ (j + 1 < n - 1) by omega, ↓reduceIte] at pc2
        refine ⟨st2, (seg1.trans segBr).cast (by omega) (by simp [instructionCycles]) (by omega),
          pc2, hr2, ?_, ?_, ?_, hs2, hH2⟩
        · rw [h8_2, show n + (j + 1) = 2 * n - 1 by omega]
        · rw [h12_2, show n + (j + 1) = 2 * n - 1 by omega]
        · simpa only [show j + 1 = n - 1 by omega] using hm2
      | succ k'' =>
        simp only [show j + 1 < n - 1 by omega, ↓reduceIte] at pc2
        obtain ⟨st3, seg3, pc3, hr3, h8_3, h12_3, hm3, hs3, hH3⟩ :=
          ih (j + 1) (by omega) st2 pc2 hr2 h8_2 h12_2 hm2 hs2 hH2
        exact ⟨st3, ((seg1.trans segBr).trans seg3).cast (by simp only [Nat.mul_add, Nat.mul_one]; omega) (by simp only [instructionCycles, Nat.mul_add, Nat.mul_one]; omega) (by simp only [Nat.mul_add, Nat.mul_one]; omega),
          pc3, hr3, h8_3, h12_3, hm3, hs3, hH3⟩
  -- Initial FcHMem at j = 0
  have hm0 : FcHMem oracle message salts s1 h n 0 := by
    refine ⟨hlow, fun u hu => by omega,
      fun t ht1 ht2 k hk => hzero t ht1 (by omega) k hk,
      fun t ht1 ht2 k hk => hzero t (by omega) (by omega) k hk,
      fun _ => ?_⟩
    have hz1 : ∀ k < 4, s1.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (n + 0) + 32 + 8 * k)) = 0 := fun k hk => by
      rw [show COMMIT_TRAP_BASE + 32 * (n + 0) + 32 + 8 * k = COMMIT_TRAP_BASE + 32 * (n + 1) + 8 * k by omega]
      exact hzero (n + 1) (by omega) (by omega) k hk
    exact ⟨hz1 0 (by decide), hz1 1 (by decide), hz1 2 (by decide), by rw [hz1 3 (by decide)]; rfl⟩
  have hr0 : InvRegs s1 := ⟨habi1, hx9, hx21, hx22, hx24, hx25, hx19, hx27, hx20, hx14, hx15, hx16, hx17, hx28⟩
  obtain ⟨s2, seg2, pc2, hr2, h8_2, h12_2, hm2, hs2, hH2⟩ :=
    hloop (n - 1) 0 (by omega) s1 hpc1 hr0 (by simpa using hx8) (by simpa using hx12) hm0 hsalts hH
  simp only [show n - 1 ≠ 0 by omega, ↓reduceIte] at pc2
  -- 2. Redirect to SCRATCH_IO: BNE (not taken) + ADDI x12 x21 0 + JAL bodyPC
  have seg3a := CommitSeg.single oracle (.BNE .x12 .x27 offBne) (by omega) hDec1 (by simp) s2 pc2 rfl
  let s3a := execInstrBr s2 (.BNE .x12 .x27 offBne)
  have h3a_pc : s3a.pc = fcPC (bodyEndPC + 2) := by
    rw [fc_bne_pc, h12_2, hr2.2.2.2.2.2.2.2.1]; simp only [↓reduceIte, pc2, pc_add_4]; unfold fcPC; congr 1
  have h3a_reg : ∀ r, s3a.getReg r = s2.getReg r := fun r => fc_branch_regs s2 _ rfl r
  have h3a_mem : ∀ a, s3a.getMem a = s2.getMem a := fun a => by dsimp only [s3a, execInstrBr]; split_ifs <;> rfl
  have seg3b := CommitSeg.single oracle (.ADDI .x12 .x21 0#12) (by omega) hDec2 (by simp) s3a h3a_pc rfl
  let s3b := execInstrBr s3a (.ADDI .x12 .x21 0#12)
  have h3b_pc : s3b.pc = fcPC (bodyEndPC + 3) := by
    simp only [s3b, execInstrBr, setPC_pc, h3a_pc, pc_add_4]; unfold fcPC; congr 1
  have h3b_x12 : s3b.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO := by
    simp only [s3b, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      h3a_reg, hr2.2.2.1, c_se12_0]; exact BitVec.add_zero _
  have h3b_reg : ∀ r, r ≠ .x12 → s3b.getReg r = s2.getReg r := fun r hr => by
    simp only [s3b, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, hr, ↓reduceIte, h3a_reg]
  have h3b_mem : ∀ a, s3b.getMem a = s2.getMem a := fun a => by
    simp only [s3b, execInstrBr, setPC_getMem, setReg_getMem, h3a_mem]
  have seg3c := CommitSeg.single oracle (.JAL .x0 offJal21) (by omega) hDec3 (by simp) s3b h3b_pc rfl
  let s3 := execInstrBr s3b (.JAL .x0 offJal21)
  have h3_pc : s3.pc = fcPC bodyPC := by rw [fc_jal_pc, h3b_pc, hOffJal]
  have h3_reg : ∀ r, r ≠ .x12 → s3.getReg r = s2.getReg r := fun r hr => (fc_jal_regs s3b _ r).trans (h3b_reg r hr)
  have h3_x12 : s3.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO := (fc_jal_regs s3b _ .x12).trans h3b_x12
  have h3_mem : ∀ a, s3.getMem a = s2.getMem a := fun a => by
    simp only [s3, execInstrBr, setPC_getMem, setReg_getMem, h3b_mem]
  have hr3 : InvRegs s3 := hInv_pres hr2 (fun r hr => h3_reg r (by intro h; exact hr (by simp [h])))
  -- 3. Final node u = n - 1 into O = SCRATCH_IO
  have hL_last : readBuffer s3 (COMMIT_TRAP_BASE + 64 * (2 * n - 1)) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) (h - 1) (2 * (n - 1)) := by
    have hEq : COMMIT_TRAP_BASE + 64 * (2 * n - 1) = COMMIT_TRAP_BASE + 32 * heapSlot (h - 1) (2 * (n - 1)) := by
      unfold heapSlot; rw [hpow]; omega
    rw [hEq, readBuffer_32_congr s3 s2 _ (by unfold COMMIT_TRAP_BASE; omega) (fun _ _ => h3_mem _)]
    exact hm2.1 (h - 1) (by omega) (2 * (n - 1)) (by rw [hpow]; omega)
  have hR_last : readBuffer s3 (COMMIT_TRAP_BASE + 64 * (2 * n - 1) + 32) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) (h - 1) (2 * (n - 1) + 1) := by
    have hEq : COMMIT_TRAP_BASE + 64 * (2 * n - 1) + 32 = COMMIT_TRAP_BASE + 32 * heapSlot (h - 1) (2 * (n - 1) + 1) := by
      unfold heapSlot; rw [hpow]; omega
    rw [hEq, readBuffer_32_congr s3 s2 _ (by unfold COMMIT_TRAP_BASE; omega) (fun _ _ => h3_mem _)]
    exact hm2.1 (h - 1) (by omega) (2 * (n - 1) + 1) (by rw [hpow]; omega)
  obtain ⟨s4, seg4, pc4, out4, Z4, _, x12_4, reg4, frame4⟩ := hBody
    (COMMIT_TRAP_BASE + 64 * (2 * n - 1)) SCRATCH_IO _ _ s3 h3_pc hr3.1
    ((h3_reg .x8 (by decide)).trans h8_2) h3_x12
    hr3.2.2.2.1 hr3.2.2.2.2.2.2.2.2.1 hr3.2.2.2.2.2.2.2.2.2.1 hr3.2.2.2.2.2.2.2.2.2.2.1
    hr3.2.2.2.2.2.2.2.2.2.2.2.1 hr3.2.2.2.2.2.2.2.2.2.2.2.2.1 hr3.2.2.2.2.2.2.2.2.2.2.2.2.2
    ⟨by unfold COMMIT_TRAP_BASE; omega, by unfold COMMIT_TRAP_BASE MEMORY_BYTES; omega⟩
    ⟨by unfold SCRATCH_IO; omega, by unfold SCRATCH_IO MEMORY_BYTES; omega⟩
    (Or.inl (by unfold COMMIT_TRAP_BASE SCRATCH_IO; omega)) hL_last hR_last
    (treeNode_clean248 _ _ (honestLeafFn_clean248 _ _ _ _) (h - 1) (2 * (n - 1)))
    (treeNode_clean248 _ _ (honestLeafFn_clean248 _ _ _ _) (h - 1) (2 * (n - 1) + 1))
    (ZeroUpper.of_frame hH2 (fun _ _ => h3_mem _))
  have hr4 : InvRegs s4 := hInv_pres hr3 reg4
  -- 4. BLTU (not taken, SCRATCH_IO + 32 ≥ x27) + BNE (taken -> copyPC)
  have seg5a := CommitSeg.single oracle (.BLTU .x12 .x27 offBody) (by omega) hDec0 (by simp) s4 pc4 rfl
  let s5a := execInstrBr s4 (.BLTU .x12 .x27 offBody)
  have h5a_ult : BitVec.ult (s4.getReg .x12) (s4.getReg .x27) = false := by
    rw [x12_4, hr4.2.2.2.2.2.2.2.1]
    exact c_ult_of_ge (by unfold SCRATCH_IO; omega) (by unfold COMMIT_TRAP_BASE; omega)
      (by unfold COMMIT_TRAP_BASE SCRATCH_IO; omega)
  have h5a_pc : s5a.pc = fcPC (bodyEndPC + 1) := by
    rw [fc_bltu_pc, h5a_ult]; simp only [Bool.false_eq_true, ↓reduceIte, pc4, pc_add_4]; unfold fcPC; congr 1
  have h5a_reg : ∀ r, s5a.getReg r = s4.getReg r := fun r => fc_branch_regs s4 _ rfl r
  have h5a_mem : ∀ a, s5a.getMem a = s4.getMem a := fun a => by dsimp only [s5a, execInstrBr]; split_ifs <;> rfl
  have seg5b := CommitSeg.single oracle (.BNE .x12 .x27 offBne) (by omega) hDec1 (by simp) s5a h5a_pc rfl
  let s5 := execInstrBr s5a (.BNE .x12 .x27 offBne)
  have h5_ne : s5a.getReg .x12 ≠ s5a.getReg .x27 := by
    rw [h5a_reg, h5a_reg, x12_4, hr4.2.2.2.2.2.2.2.1]
    exact bv64_ne_of_lt (by unfold SCRATCH_IO; omega) (by unfold COMMIT_TRAP_BASE; omega)
      (by unfold COMMIT_TRAP_BASE SCRATCH_IO; omega)
  have h5_pc : s5.pc = fcPC copyPC := by
    rw [fc_bne_pc, if_neg h5_ne, h5a_pc, hOffBne]
  have h5_reg : ∀ r, s5.getReg r = s4.getReg r := fun r => (fc_branch_regs s5a _ rfl r).trans (h5a_reg r)
  have h5_mem : ∀ a, s5.getMem a = s4.getMem a := fun a => by
    have : (execInstrBr s5a (.BNE .x12 .x27 offBne)).getMem a = s5a.getMem a := by
      dsimp only [execInstrBr]; split_ifs <;> rfl
    exact this.trans (h5a_mem a)
  have hr5 : InvRegs s5 := hInv_pres hr4 (fun r _ => h5_reg r)
  -- 5. Copy 32B from SCRATCH_IO to x27 = COMMIT_TRAP_BASE + 32 * (2*n - 1)
  have hcp := copy4Block_spec .x27 (Or.inr (Or.inr (Or.inr rfl))) s5 (COMMIT_TRAP_BASE + 32 * (2 * n - 1))
    (parentDigest oracle.compression h
      (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) (h - 1) (2 * (n - 1)))
      (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) (h - 1) (2 * (n - 1) + 1)))
    hr5.2.2.1 hr5.2.2.2.2.2.2.2.1
    (by unfold COMMIT_TRAP_BASE; omega) (by unfold COMMIT_TRAP_BASE MEMORY_BYTES; omega)
    (fun j hj k hk => bv64_ne_of_lt (by unfold COMMIT_TRAP_BASE; omega) (by unfold SCRATCH_IO; omega)
      (by unfold COMMIT_TRAP_BASE SCRATCH_IO; omega))
    (fun k hk => by
      rw [h5_mem, ← out4]; exact (read_digest_word s4 SCRATCH_IO k (by unfold SCRATCH_IO; omega) hk).symm)
  rw [← hCopyEq] at hcp
  have hcopy_len : copyBlk.length = 8 := by rw [hCopyEq]; rfl
  have hcopy_lin : copyBlk.all isLinearInstr = true := by rw [hCopyEq]; rfl
  have hcopy_cy : blockCycles copyBlk = 8 := by rw [hCopyEq]; rfl
  obtain ⟨s6, seg6, hs6, pc6⟩ := CommitSeg.linear' oracle copyBlk hbmCopy hcopy_lin (by omega) s5 h5_pc hcp.1
  rw [← hs6] at hcp
  rw [hcopy_len, hStepPC] at pc6
  -- 6. Step: ADDI x24 x24 1, SRLI x19 x19 1
  have hstep_len : stepBlk.length = 2 := by rw [hStepEq]; rfl
  have hstep_lin : stepBlk.all isLinearInstr = true := by rw [hStepEq]; rfl
  have hstep_cy : blockCycles stepBlk = 2 := by rw [hStepEq]; rfl
  obtain ⟨s7, seg7, hs7, pc7⟩ := CommitSeg.linear' oracle stepBlk hbmStep hstep_lin (by omega) s6 pc6
    (fc_no_mem_valid stepBlk (by rw [hStepEq]; rfl) s6)
  rw [hstep_len] at pc7
  have h7_mem : ∀ a, s7.getMem a = s6.getMem a := fun a => by
    rw [hs7, hStepEq]; simp only [List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem, setReg_getMem]
  have h7_reg_pres : ∀ r, r ∉ [Reg.x19, .x24] → s7.getReg r = s6.getReg r := fun r hr => by
    rw [hs7, hStepEq]; exact foldl_execInstrBr_getReg_preserved _ s6 r
      (reg_not_in_block _ [.x19, .x24] (by decide) r hr)
  have h7_x24 : s7.getReg .x24 = BitVec.ofNat 64 (h + 1) := by
    rw [hs7, hStepEq]
    simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, hcp.2.2.2 .x24 (by decide), hr5.2.2.2.2.1,
      c_se12_1, c_ofNat_add]
  have h7_x19 : s7.getReg .x19 = BitVec.ofNat 64 (n / 2) := by
    rw [hs7, hStepEq]
    simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, hcp.2.2.2 .x19 (by decide), hr5.2.2.2.2.2.2.1,
      sh1_toNat, c_ofNat_shr n 1 (by omega)]
    rfl
  have h7_x25 : s7.getReg .x25 = BitVec.ofNat 64 hEnd :=
    (h7_reg_pres .x25 (by decide)).trans ((hcp.2.2.2 .x25 (by decide)).trans hr5.2.2.2.2.2.1)
  -- 7. Level branch: BLTU x24 x25 offLvl
  have seg8 := CommitSeg.single oracle (.BLTU .x24 .x25 offLvl) hBrLvlPC hDecLvl (by simp) s7 pc7 rfl
  let s8 := execInstrBr s7 (.BLTU .x24 .x25 offLvl)
  have h8_reg : ∀ r, s8.getReg r = s7.getReg r := fun r => fc_branch_regs s7 _ rfl r
  have h8_mem : ∀ a, s8.getMem a = s7.getMem a := fun a => by dsimp only [s8, execInstrBr]; split_ifs <;> rfl
  have h8_ult : BitVec.ult (s7.getReg .x24) (s7.getReg .x25) = decide (h + 1 < hEnd) := by
    rw [h7_x24, h7_x25]
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : h + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : hEnd < 2 ^ 64)]
  have h8_pc : s8.pc = fcPC (if h + 1 < hEnd then lvlPC else nextPC) := by
    rw [fc_bltu_pc, h8_ult, pc7]
    by_cases hlt : h + 1 < hEnd
    · simp only [hlt, decide_true, ↓reduceIte, hOffLvl]
    · simp only [hlt, decide_false, ↓reduceIte, pc_add_4]
      rw [show 0x1000 + 4 * (stepPC + 2) + 4 = 0x1000 + 4 * (stepPC + 3) by omega]; exact hNextEq
  -- Combined memory frame from s2 to s8 for anything outside slot (2*n - 1) and SCRATCH_IO
  have hframe28 : ∀ a, (∀ j < 4, a ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (2 * n - 1) + 8 * j)) →
      (∀ j < 4, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → a ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) →
      s8.getMem a = s2.getMem a := fun a hslot hio hio56 => by
    rw [h8_mem, h7_mem, hcp.2.2.1 a hslot, h5_mem, frame4 a hio hio56, h3_mem]
  have hseg_all := ((((((((seg2.trans seg3a).trans seg3b).trans seg3c).trans seg4).trans seg5a).trans seg5b).trans seg6).trans seg7).trans seg8
  have hmul_st : (bodySt + 1) * n = (bodySt + 1) * (n - 1) + (bodySt + 1) := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hmul_cy : (bodyCy + 1) * n = (bodyCy + 1) * (n - 1) + (bodyCy + 1) := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hmul_ca : bodyCalls * n = bodyCalls * (n - 1) + bodyCalls := by
    rw [← Nat.mul_succ]; congr 1; omega
  refine ⟨s8, hseg_all.cast (by rw [hcopy_len, hstep_len]; omega)
      (by rw [hcopy_cy, hstep_cy]; simp [instructionCycles]; omega) (by omega),
    h8_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(h8_reg .x5).trans ((h7_reg_pres .x5 (by decide)).trans ((hcp.2.2.2 .x5 (by decide)).trans hr5.1.1)),
           (h8_reg .x11).trans ((h7_reg_pres .x11 (by decide)).trans ((hcp.2.2.2 .x11 (by decide)).trans hr5.1.2.1)),
           (h8_reg .x13).trans ((h7_reg_pres .x13 (by decide)).trans ((hcp.2.2.2 .x13 (by decide)).trans hr5.1.2.2))⟩
  · exact (h8_reg .x9).trans ((h7_reg_pres .x9 (by decide)).trans ((hcp.2.2.2 .x9 (by decide)).trans hr5.2.1))
  · exact (h8_reg .x21).trans ((h7_reg_pres .x21 (by decide)).trans ((hcp.2.2.2 .x21 (by decide)).trans hr5.2.2.1))
  · exact (h8_reg .x22).trans ((h7_reg_pres .x22 (by decide)).trans ((hcp.2.2.2 .x22 (by decide)).trans hr5.2.2.2.1))
  · exact (h8_reg .x24).trans h7_x24
  · exact (h8_reg .x25).trans h7_x25
  · exact (h8_reg .x19).trans h7_x19
  · intro h' hh' u hu
    by_cases heq : h' = h
    · subst h'
      have hslot_eq : heapSlot h u = n + u := rfl
      rw [hslot_eq]
      by_cases hlast : u = n - 1
      · subst hlast
        rw [show n + (n - 1) = 2 * n - 1 by omega,
            readBuffer_32_congr s8 s6 _ (by unfold COMMIT_TRAP_BASE; omega) (fun _ _ => (h8_mem _).trans (h7_mem _)),
            hcp.2.1, fc_treeNode_succ _ _ h (n - 1) hh.1]
      · rw [readBuffer_32_congr s8 s2 _ (by unfold COMMIT_TRAP_BASE; omega) (fun j hj =>
            hframe28 _ (fun j' hj' => heap_word_ne_heap_word (by omega) (by omega) hj hj' (by omega))
              (fun j' hj' => heap_word_ne_io (by omega) hj (by omega))
              (by rw [show SCRATCH_IO + 56 = SCRATCH_IO + 8 * 7 by rfl]; exact heap_word_ne_io (by omega) hj (by decide)))]
        exact hm2.2.1 u (by omega)
    · have hge : 2 * n ≤ heapSlot h' u := by
        have : 2 * n ≤ 2 ^ (DEPTH - h') := by rw [← hpow]; exact Nat.pow_le_pow_right (by decide) (by omega)
        unfold heapSlot; omega
      have hsl := heapSlot_lt_2len (show h' < DEPTH by omega) hu
      rw [readBuffer_32_congr s8 s2 _ (by unfold COMMIT_TRAP_BASE; omega) (fun j hj =>
          hframe28 _ (fun j' hj' => heap_word_ne_heap_word hsl (by omega) hj hj' (by omega))
            (fun j' hj' => heap_word_ne_io hsl hj (by omega))
            (by rw [show SCRATCH_IO + 56 = SCRATCH_IO + 8 * 7 by rfl]; exact heap_word_ne_io hsl hj (by decide)))]
      exact hm2.1 h' (by omega) u hu
  · intro t ht1 ht2 k hk
    rw [hframe28 _ (fun j' hj' => heap_word_ne_heap_word (by omega) (by omega) hk hj' (by omega))
          (fun j' hj' => heap_word_ne_io (by omega) hk (by omega))
          (by rw [show SCRATCH_IO + 56 = SCRATCH_IO + 8 * 7 by rfl]; exact heap_word_ne_io (by omega) hk (by decide))]
    exact hm2.2.2.1 t ht1 ht2 k hk
  · intro i b hb
    have hi := i.isLt
    rw [maskSaltByte_eq_of_getMem_eq s8 s2 b _ (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega)
      (hframe28 _ (fun j' hj' => salt_dw_ne_heap_word hb (by omega) hj')
        (fun j' hj' => salt_dw_ne_io hb (by omega))
        (by rw [show SCRATCH_IO + 56 = SCRATCH_IO + 8 * 7 by rfl]; exact salt_dw_ne_io hb (by decide)))]
    exact hs2 i b hb
  · exact ZeroUpper.of_frame Z4 (fun k hk => by
      rw [h8_mem, h7_mem, hcp.2.2.1 _ (fun j' hj' => by
        rw [show SCRATCH_IO + 32 + 8 * k = SCRATCH_IO + 8 * (4 + k) by omega]
        exact (heap_word_ne_io (by omega) hj' (by omega)).symm), h5_mem])

/-! ### Phase 2a: Hardened 5-Call Levels (`h = 1..11`, words `118..172`) -/

private theorem fc_h5level_spec (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (h : Nat) (hh : 1 ≤ h ∧ h ≤ 11)
    (s : MachineState) (hpc : s.pc = fcPC 129) (habi : FastABI s)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 FC_K67)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 12)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h)))
    (hlow : ∀ h' < h, ∀ u < 2 ^ (DEPTH - h'), readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot h' u) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h' u)
    (hzero : ∀ t, 1 ≤ t → t < 2 ^ (DEPTH - h + 1) → ∀ k < 4,
      s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0)
    (hsalts : SaltsOK s salts) (hH : ZeroUpper s SCRATCH_IO) :
    let n := 2 ^ (DEPTH - h)
    ∃ s', CommitSeg oracle (19 * n + 26) (57 * n + 26) (5 * n) s s' ∧
      s'.pc = fcPC (if h + 1 < 12 then 129 else 173) ∧ FastABI s' ∧
      s'.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
      s'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s'.getReg .x22 = BitVec.ofNat 64 FC_K67 ∧
      s'.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧ s'.getReg .x25 = BitVec.ofNat 64 12 ∧
      s'.getReg .x19 = BitVec.ofNat 64 (n / 2) ∧
      (∀ h' < h + 1, ∀ u < 2 ^ (DEPTH - h'), readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h' u) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h' u) ∧
      (∀ t, 1 ≤ t → t < n → ∀ k < 4,
        s'.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) ∧
      SaltsOK s' salts ∧ ZeroUpper s' SCRATCH_IO := by
  have hL : LENGTH = 16777216 := len_eq
  obtain ⟨hn1, hn2⟩ := fc_pow_bounds h ⟨hh.1, by omega⟩
  set n := 2 ^ (DEPTH - h)
  obtain ⟨s1, seg1, hs1, pc1⟩ := CommitSeg.linear' oracle fcB_h5_lvl fc_bm_h5_lvl (by decide) (by decide) s hpc
    (fc_no_mem_valid fcB_h5_lvl (by decide) s)
  have h1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_h5_lvl s a (by decide) (by simp)
  have h1_reg : ∀ r, r ∉ [Reg.x6, .x8, .x12, .x27, .x20, .x14, .x15, .x16, .x17] → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1]; exact foldl_execInstrBr_getReg_preserved fcB_h5_lvl s r
      (reg_not_in_block fcB_h5_lvl [.x6, .x8, .x12, .x27, .x20, .x14, .x15, .x16, .x17] (by decide) r hr)
  have hse_neg32 : signExtend12 (0xfe0#12) = BitVec.ofNat 64 (2 ^ 64 - 32) := by decide
  have h1_vals :
      s1.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64 * n) ∧
      s1.getReg .x12 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * n) ∧
      s1.getReg .x27 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (2 * n - 1)) ∧
      s1.getReg .x20 = BitVec.ofNat 64 (15 + h) ∧
      s1.getReg .x14 = BitVec.ofNat 64 (32 + 8 * h) ∧
      s1.getReg .x15 = BitVec.ofNat 64 (33 + 8 * h) ∧
      s1.getReg .x16 = BitVec.ofNat 64 (34 + 8 * h) ∧
      s1.getReg .x17 = BitVec.ofNat 64 (35 + 8 * h) := by
    have hse15 : signExtend12 0xf#12 = BitVec.ofNat 64 15 := by decide
    have hse32 : signExtend12 0x20#12 = BitVec.ofNat 64 32 := by decide
    have hse1 : signExtend12 0x1#12 = BitVec.ofNat 64 1 := by decide
    have hse2 : signExtend12 0x2#12 = BitVec.ofNat 64 2 := by decide
    have hse3 : signExtend12 0x3#12 = BitVec.ofNat 64 3 := by decide
    have hsh3 : (3#6).toNat = 3 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [hs1]; simp only [fcB_h5_lvl, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx9, hx19, hx24,
      sh5_toNat, sh6_toNat, hsh3, c_ofNat_shl, c_ofNat_add, hse_neg32, hse15, hse32, hse1, hse2, hse3]
    · congr 1; omega
    · congr 1; omega
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
      have hw : COMMIT_TRAP_BASE + n * 2 ^ 6 + (2 ^ 64 - 32) = 2 ^ 64 + (COMMIT_TRAP_BASE + 32 * (2 * n - 1)) := by
        unfold COMMIT_TRAP_BASE; omega
      rw [hw, Nat.add_mod_left]
    · congr 1; omega
    · congr 1; omega
    · congr 1; omega
    · congr 1; omega
    · congr 1; omega
  obtain ⟨r8, r12, r27, r20, r14, r15, r16, r17⟩ := h1_vals
  obtain ⟨s', seg2, pc2, abi2, x9_2, x21_2, x22_2, x24_2, x25_2, x19_2, low2, z2, salts2, H2⟩ :=
    fc_hlevel_generic oracle message salts h 12 140 158 162 129 170 173 18 56 5 ⟨hh.1, by omega, by decide⟩
      FC_K67 fcB_h5_copy fcB_h5_step fcB_h5_copy_eq rfl fc_bm_h5_copy fc_bm_h5_step rfl (by decide) rfl (by decide)
      0x1fb8#13 0xc#13 0x1f54#13 0x1fffac#21 fc_dec_158 fc_dec_159 fc_dec_160 fc_dec_161 fc_dec_172
      (by decide) (by decide) (by decide) (by decide) rfl
      (fun P O L R st hpc habi h8 h12 h22 h20 h14 h15 h16 h17 _ hP hO hdisj hL hR hLc hRc hZ =>
        fc_h5Body_spec oracle h ⟨hh.1, by omega⟩ P O L R st hpc habi h8 h12 h22 h20 h14 h15 h16 h17 hP hO hdisj hL hR hLc hRc hZ)
      s1 pc1 ⟨(h1_reg .x5 (by decide)).trans habi.1, (h1_reg .x11 (by decide)).trans habi.2.1, (h1_reg .x13 (by decide)).trans habi.2.2⟩
      ((h1_reg .x9 (by decide)).trans hx9) ((h1_reg .x21 (by decide)).trans hx21) ((h1_reg .x22 (by decide)).trans hx22)
      ((h1_reg .x24 (by decide)).trans hx24) ((h1_reg .x25 (by decide)).trans hx25) ((h1_reg .x19 (by decide)).trans hx19)
      r8 r12 r27 r20 r14 r15 r16 r17 (fun h12 => by omega)
      (fun h' hh' u hu => by rw [readBuffer_32_congr s1 s _ (by unfold COMMIT_TRAP_BASE; omega) (fun _ _ => h1_mem _)]; exact hlow h' hh' u hu)
      (fun t ht1 ht2 k hk => (h1_mem _).trans (hzero t ht1 ht2 k hk))
      (fun i b hb => by
        have hi := i.isLt
        rw [maskSaltByte_eq_of_getMem_eq s1 s b _ (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega) (h1_mem _)]
        exact hsalts i b hb)
      (ZeroUpper.of_frame hH (fun _ _ => h1_mem _))
  exact ⟨s', (seg1.trans seg2).cast (by change 11 + _ = _; omega) (by change 11 + _ = _; omega) (by omega),
    pc2, abi2, x9_2, x21_2, x22_2, x24_2, x25_2, x19_2, low2, z2, salts2, H2⟩

theorem fc_hard5_phase (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (s : MachineState) (hpc : s.pc = fcPC 118) (habi : FastABI s)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hleaves : ∀ v < LENGTH, readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot 0 v) 32 =
      honestLeafFn oracle.compression oracle.permutation message salts v)
    (hzero : ∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
      s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0)
    (hsalts : SaltsOK s salts) (hH : ZeroUpper s SCRATCH_IO) :
    ∃ s', CommitSeg oracle 318611753 955834665 83845120 s s' ∧
      s'.pc = fcPC 173 ∧ FastABI s' ∧
      s'.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
      s'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      s'.getReg .x24 = BitVec.ofNat 64 12 ∧
      s'.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - 12)) ∧
      (∀ h < 12, ∀ u < 2 ^ (DEPTH - h), readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h u) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h u) ∧
      (∀ t, 1 ≤ t → t < 2 ^ (DEPTH - 11) → ∀ k < 4,
        s'.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) ∧
      SaltsOK s' salts ∧ ZeroUpper s' SCRATCH_IO := by
  obtain ⟨s0, seg0, hs0, pc0⟩ := CommitSeg.linear' oracle fcB_h5_init fc_bm_h5_init (by decide) (by decide) s hpc
    (fc_no_mem_valid fcB_h5_init (by decide) s)
  have h0_mem : ∀ a, s0.getMem a = s.getMem a := fun a => by
    rw [hs0]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_h5_init s a (by decide) (by simp)
  have h0_reg : ∀ r, r ∉ [Reg.x9, .x22, .x24, .x25, .x19] → s0.getReg r = s.getReg r := fun r hr => by
    rw [hs0]; exact foldl_execInstrBr_getReg_preserved fcB_h5_init s r
      (reg_not_in_block fcB_h5_init [.x9, .x22, .x24, .x25, .x19] (by decide) r hr)
  have h0_vals :
      s0.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
      s0.getReg .x22 = BitVec.ofNat 64 FC_K67 ∧
      s0.getReg .x24 = BitVec.ofNat 64 1 ∧
      s0.getReg .x25 = BitVec.ofNat 64 12 ∧
      s0.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - 1)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [hs0]; simp only [fcB_h5_init, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  obtain ⟨r9, r22, r24, r25, r19⟩ := h0_vals
  have abi0 : FastABI s0 := ⟨(h0_reg .x5 (by decide)).trans habi.1, (h0_reg .x11 (by decide)).trans habi.2.1, (h0_reg .x13 (by decide)).trans habi.2.2⟩
  have x21_0 : s0.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := (h0_reg .x21 (by decide)).trans hx21
  have low0 : ∀ h' < 1, ∀ u < 2 ^ (DEPTH - h'), readBuffer s0 (COMMIT_TRAP_BASE + 32 * heapSlot h' u) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h' u := by
    intro h' hh' u hu
    have h0 : h' = 0 := by omega
    subst h0
    rw [readBuffer_32_congr s0 s _ (by unfold COMMIT_TRAP_BASE; omega) (fun _ _ => h0_mem _)]
    exact hleaves u hu
  have z0 : ∀ t, 1 ≤ t → t < 2 ^ (DEPTH - 1 + 1) → ∀ k < 4, s0.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0 :=
    fun t ht1 ht2 k hk => (h0_mem _).trans (hzero t ht1 ht2 k hk)
  have salts0 : SaltsOK s0 salts := fun i b hb => by
    have hi := i.isLt; have := len_eq
    rw [maskSaltByte_eq_of_getMem_eq s0 s b _ (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega) (h0_mem _)]
    exact hsalts i b hb
  have H0 : ZeroUpper s0 SCRATCH_IO := ZeroUpper.of_frame hH (fun _ _ => h0_mem _)
  obtain ⟨s1, seg1, pc1, abi1, x9_1, x21_1, x22_1, x24_1, x25_1, x19_1, low1, z1, salts1, H1⟩ := fc_h5level_spec oracle message salts 1 (by decide) s0 pc0 abi0 r9 x21_0 r22 r24 r25 r19 low0 z0 salts0 H0
  obtain ⟨s2, seg2, pc2, abi2, x9_2, x21_2, x22_2, x24_2, x25_2, x19_2, low2, z2, salts2, H2⟩ := fc_h5level_spec oracle message salts 2 (by decide) s1 pc1 abi1 x9_1 x21_1 x22_1 x24_1 x25_1 x19_1 low1 z1 salts1 H1
  obtain ⟨s3, seg3, pc3, abi3, x9_3, x21_3, x22_3, x24_3, x25_3, x19_3, low3, z3, salts3, H3⟩ := fc_h5level_spec oracle message salts 3 (by decide) s2 pc2 abi2 x9_2 x21_2 x22_2 x24_2 x25_2 x19_2 low2 z2 salts2 H2
  obtain ⟨s4, seg4, pc4, abi4, x9_4, x21_4, x22_4, x24_4, x25_4, x19_4, low4, z4, salts4, H4⟩ := fc_h5level_spec oracle message salts 4 (by decide) s3 pc3 abi3 x9_3 x21_3 x22_3 x24_3 x25_3 x19_3 low3 z3 salts3 H3
  obtain ⟨s5, seg5, pc5, abi5, x9_5, x21_5, x22_5, x24_5, x25_5, x19_5, low5, z5, salts5, H5⟩ := fc_h5level_spec oracle message salts 5 (by decide) s4 pc4 abi4 x9_4 x21_4 x22_4 x24_4 x25_4 x19_4 low4 z4 salts4 H4
  obtain ⟨s6, seg6, pc6, abi6, x9_6, x21_6, x22_6, x24_6, x25_6, x19_6, low6, z6, salts6, H6⟩ := fc_h5level_spec oracle message salts 6 (by decide) s5 pc5 abi5 x9_5 x21_5 x22_5 x24_5 x25_5 x19_5 low5 z5 salts5 H5
  obtain ⟨s7, seg7, pc7, abi7, x9_7, x21_7, x22_7, x24_7, x25_7, x19_7, low7, z7, salts7, H7⟩ := fc_h5level_spec oracle message salts 7 (by decide) s6 pc6 abi6 x9_6 x21_6 x22_6 x24_6 x25_6 x19_6 low6 z6 salts6 H6
  obtain ⟨s8, seg8, pc8, abi8, x9_8, x21_8, x22_8, x24_8, x25_8, x19_8, low8, z8, salts8, H8⟩ := fc_h5level_spec oracle message salts 8 (by decide) s7 pc7 abi7 x9_7 x21_7 x22_7 x24_7 x25_7 x19_7 low7 z7 salts7 H7
  obtain ⟨s9, seg9, pc9, abi9, x9_9, x21_9, x22_9, x24_9, x25_9, x19_9, low9, z9, salts9, H9⟩ := fc_h5level_spec oracle message salts 9 (by decide) s8 pc8 abi8 x9_8 x21_8 x22_8 x24_8 x25_8 x19_8 low8 z8 salts8 H8
  obtain ⟨s10, seg10, pc10, abi10, x9_10, x21_10, x22_10, x24_10, x25_10, x19_10, low10, z10, salts10, H10⟩ := fc_h5level_spec oracle message salts 10 (by decide) s9 pc9 abi9 x9_9 x21_9 x22_9 x24_9 x25_9 x19_9 low9 z9 salts9 H9
  obtain ⟨s11, seg11, pc11, abi11, x9_11, x21_11, _, x24_11, _, x19_11, low11, z11, salts11, H11⟩ := fc_h5level_spec oracle message salts 11 (by decide) s10 pc10 abi10 x9_10 x21_10 x22_10 x24_10 x25_10 x19_10 low10 z10 salts10 H10
  have segAll := seg0.trans (seg1.trans (seg2.trans (seg3.trans (seg4.trans (seg5.trans (seg6.trans (seg7.trans (seg8.trans (seg9.trans (seg10.trans seg11))))))))))
  exact ⟨s11, segAll.cast (by decide) (by decide) (by decide), pc11, abi11, x9_11, x21_11, x24_11, x19_11, low11, z11, salts11, H11⟩

/-! ### Phase 2b: Hardened 6-Call Levels (`h = 12..16`, words `173..222`) -/

private theorem fc_h6level_spec (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (h : Nat) (hh : 12 ≤ h ∧ h ≤ 16)
    (s : MachineState) (hpc : s.pc = fcPC 176) (habi : FastABI s)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 FC_K47)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 17)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h)))
    (hlow : ∀ h' < h, ∀ u < 2 ^ (DEPTH - h'), readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot h' u) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h' u)
    (hzero : ∀ t, 1 ≤ t → t < 2 ^ (DEPTH - h + 1) → ∀ k < 4,
      s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0)
    (hsalts : SaltsOK s salts) (hH : ZeroUpper s SCRATCH_IO) :
    let n := 2 ^ (DEPTH - h)
    ∃ s', CommitSeg oracle (21 * n + 27) (66 * n + 27) (6 * n) s s' ∧
      s'.pc = fcPC (if h + 1 < 17 then 176 else 223) ∧ FastABI s' ∧
      s'.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
      s'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s'.getReg .x22 = BitVec.ofNat 64 FC_K47 ∧
      s'.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧ s'.getReg .x25 = BitVec.ofNat 64 17 ∧
      s'.getReg .x19 = BitVec.ofNat 64 (n / 2) ∧
      (∀ h' < h + 1, ∀ u < 2 ^ (DEPTH - h'), readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h' u) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h' u) ∧
      (∀ t, 1 ≤ t → t < n → ∀ k < 4,
        s'.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) ∧
      SaltsOK s' salts ∧ ZeroUpper s' SCRATCH_IO := by
  have hL : LENGTH = 16777216 := len_eq
  obtain ⟨hn1, hn2⟩ := fc_pow_bounds h ⟨by omega, hh.2⟩
  set n := 2 ^ (DEPTH - h)
  obtain ⟨s1, seg1, hs1, pc1⟩ := CommitSeg.linear' oracle fcB_h6_lvl fc_bm_h6_lvl (by decide) (by decide) s hpc
    (fc_no_mem_valid fcB_h6_lvl (by decide) s)
  have h1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_h6_lvl s a (by decide) (by simp)
  have h1_reg : ∀ r, r ∉ [Reg.x6, .x8, .x12, .x27, .x20, .x14, .x15, .x16, .x17, .x28] → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1]; exact foldl_execInstrBr_getReg_preserved fcB_h6_lvl s r
      (reg_not_in_block fcB_h6_lvl [.x6, .x8, .x12, .x27, .x20, .x14, .x15, .x16, .x17, .x28] (by decide) r hr)
  have hse_neg32 : signExtend12 (0xfe0#12) = BitVec.ofNat 64 (2 ^ 64 - 32) := by decide
  have h1_vals :
      s1.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64 * n) ∧
      s1.getReg .x12 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * n) ∧
      s1.getReg .x27 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (2 * n - 1)) ∧
      s1.getReg .x20 = BitVec.ofNat 64 (15 + h) ∧
      s1.getReg .x14 = BitVec.ofNat 64 (32 + 8 * h) ∧
      s1.getReg .x15 = BitVec.ofNat 64 (33 + 8 * h) ∧
      s1.getReg .x16 = BitVec.ofNat 64 (34 + 8 * h) ∧
      s1.getReg .x17 = BitVec.ofNat 64 (35 + 8 * h) ∧
      s1.getReg .x28 = BitVec.ofNat 64 (36 + 8 * h) := by
    have hse15 : signExtend12 0xf#12 = BitVec.ofNat 64 15 := by decide
    have hse32 : signExtend12 0x20#12 = BitVec.ofNat 64 32 := by decide
    have hse1 : signExtend12 0x1#12 = BitVec.ofNat 64 1 := by decide
    have hse2 : signExtend12 0x2#12 = BitVec.ofNat 64 2 := by decide
    have hse3 : signExtend12 0x3#12 = BitVec.ofNat 64 3 := by decide
    have hse4 : signExtend12 0x4#12 = BitVec.ofNat 64 4 := by decide
    have hsh3 : (3#6).toNat = 3 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [hs1]; simp only [fcB_h6_lvl, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx9, hx19, hx24,
      sh5_toNat, sh6_toNat, hsh3, c_ofNat_shl, c_ofNat_add, hse_neg32, hse15, hse32, hse1, hse2, hse3, hse4]
    · congr 1; omega
    · congr 1; omega
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
      have hw : COMMIT_TRAP_BASE + n * 2 ^ 6 + (2 ^ 64 - 32) = 2 ^ 64 + (COMMIT_TRAP_BASE + 32 * (2 * n - 1)) := by
        unfold COMMIT_TRAP_BASE; omega
      rw [hw, Nat.add_mod_left]
    · congr 1; omega
    · congr 1; omega
    · congr 1; omega
    · congr 1; omega
    · congr 1; omega
    · congr 1; omega
  obtain ⟨r8, r12, r27, r20, r14, r15, r16, r17, r28⟩ := h1_vals
  obtain ⟨s', seg2, pc2, abi2, x9_2, x21_2, x22_2, x24_2, x25_2, x19_2, low2, z2, salts2, H2⟩ :=
    fc_hlevel_generic oracle message salts h 17 188 208 212 176 220 223 20 65 6 ⟨by omega, by omega, by decide⟩
      FC_K47 fcB_h6_copy fcB_h6_step fcB_h6_copy_eq rfl fc_bm_h6_copy fc_bm_h6_step rfl (by decide) rfl (by decide)
      0x1fb0#13 0xc#13 0x1f48#13 0x1fffa4#21 fc_dec_208 fc_dec_209 fc_dec_210 fc_dec_211 fc_dec_222
      (by decide) (by decide) (by decide) (by decide) rfl
      (fun P O L R st hpc habi h8 h12 h22 h20 h14 h15 h16 h17 h28 hP hO hdisj hL hR hLc hRc hZ =>
        fc_h6Body_spec oracle h hh P O L R st hpc habi h8 h12 h22 h20 h14 h15 h16 h17 (h28 hh.1) hP hO hdisj hL hR hLc hRc hZ)
      s1 pc1 ⟨(h1_reg .x5 (by decide)).trans habi.1, (h1_reg .x11 (by decide)).trans habi.2.1, (h1_reg .x13 (by decide)).trans habi.2.2⟩
      ((h1_reg .x9 (by decide)).trans hx9) ((h1_reg .x21 (by decide)).trans hx21) ((h1_reg .x22 (by decide)).trans hx22)
      ((h1_reg .x24 (by decide)).trans hx24) ((h1_reg .x25 (by decide)).trans hx25) ((h1_reg .x19 (by decide)).trans hx19)
      r8 r12 r27 r20 r14 r15 r16 r17 (fun _ => r28)
      (fun h' hh' u hu => by rw [readBuffer_32_congr s1 s _ (by unfold COMMIT_TRAP_BASE; omega) (fun _ _ => h1_mem _)]; exact hlow h' hh' u hu)
      (fun t ht1 ht2 k hk => (h1_mem _).trans (hzero t ht1 ht2 k hk))
      (fun i b hb => by
        have hi := i.isLt
        rw [maskSaltByte_eq_of_getMem_eq s1 s b _ (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega) (h1_mem _)]
        exact hsalts i b hb)
      (ZeroUpper.of_frame hH (fun _ _ => h1_mem _))
  exact ⟨s', (seg1.trans seg2).cast (by change 12 + _ = _; omega) (by change 12 + _ = _; omega) (by omega),
    pc2, abi2, x9_2, x21_2, x22_2, x24_2, x25_2, x19_2, low2, z2, salts2, H2⟩

theorem fc_hard6_phase (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (s : MachineState) (hpc : s.pc = fcPC 173) (habi : FastABI s)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 12)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - 12)))
    (hlow : ∀ h < 12, ∀ u < 2 ^ (DEPTH - h), readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot h u) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h u)
    (hzero : ∀ t, 1 ≤ t → t < 2 ^ (DEPTH - 11) → ∀ k < 4,
      s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0)
    (hsalts : SaltsOK s salts) (hH : ZeroUpper s SCRATCH_IO) :
    ∃ s', CommitSeg oracle 166794 523914 47616 s s' ∧
      s'.pc = fcPC 223 ∧ FastABI s' ∧
      s'.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
      s'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      (∀ h ≤ CAP_START, ∀ u < 2 ^ (DEPTH - h), readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h u) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h u) ∧
      SaltsOK s' salts := by
  obtain ⟨s0, seg0, hs0, pc0⟩ := CommitSeg.linear' oracle fcB_h6_init fc_bm_h6_init (by decide) (by decide) s hpc
    (fc_no_mem_valid fcB_h6_init (by decide) s)
  have h0_mem : ∀ a, s0.getMem a = s.getMem a := fun a => by
    rw [hs0]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_h6_init s a (by decide) (by simp)
  have h0_reg : ∀ r, r ∉ [Reg.x22, .x25] → s0.getReg r = s.getReg r := fun r hr => by
    rw [hs0]; exact foldl_execInstrBr_getReg_preserved fcB_h6_init s r
      (reg_not_in_block fcB_h6_init [.x22, .x25] (by decide) r hr)
  have r22 : s0.getReg .x22 = BitVec.ofNat 64 FC_K47 := by
    rw [hs0]; simp only [fcB_h6_init, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  have r25 : s0.getReg .x25 = BitVec.ofNat 64 17 := by
    rw [hs0]; simp only [fcB_h6_init, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  have abi0 : FastABI s0 := ⟨(h0_reg .x5 (by decide)).trans habi.1, (h0_reg .x11 (by decide)).trans habi.2.1, (h0_reg .x13 (by decide)).trans habi.2.2⟩
  have low0 : ∀ h' < 12, ∀ u < 2 ^ (DEPTH - h'), readBuffer s0 (COMMIT_TRAP_BASE + 32 * heapSlot h' u) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h' u :=
    fun h' hh' u hu => by rw [readBuffer_32_congr s0 s _ (by unfold COMMIT_TRAP_BASE; omega) (fun _ _ => h0_mem _)]; exact hlow h' hh' u hu
  have z0 : ∀ t, 1 ≤ t → t < 2 ^ (DEPTH - 12 + 1) → ∀ k < 4, s0.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0 :=
    fun t ht1 ht2 k hk => (h0_mem _).trans (hzero t ht1 ht2 k hk)
  have salts0 : SaltsOK s0 salts := fun i b hb => by
    have hi := i.isLt; have := len_eq
    rw [maskSaltByte_eq_of_getMem_eq s0 s b _ (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega) (h0_mem _)]
    exact hsalts i b hb
  have H0 : ZeroUpper s0 SCRATCH_IO := ZeroUpper.of_frame hH (fun _ _ => h0_mem _)
  obtain ⟨s1, seg1, pc1, abi1, x9_1, x21_1, x22_1, x24_1, x25_1, x19_1, low1, z1, salts1, H1⟩ :=
    fc_h6level_spec oracle message salts 12 (by decide) s0 pc0 abi0 ((h0_reg .x9 (by decide)).trans hx9)
      ((h0_reg .x21 (by decide)).trans hx21) r22 ((h0_reg .x24 (by decide)).trans hx24) r25 ((h0_reg .x19 (by decide)).trans hx19) low0 z0 salts0 H0
  obtain ⟨s2, seg2, pc2, abi2, x9_2, x21_2, x22_2, x24_2, x25_2, x19_2, low2, z2, salts2, H2⟩ :=
    fc_h6level_spec oracle message salts 13 (by decide) s1 pc1 abi1 x9_1 x21_1 x22_1 x24_1 x25_1 x19_1 low1 z1 salts1 H1
  obtain ⟨s3, seg3, pc3, abi3, x9_3, x21_3, x22_3, x24_3, x25_3, x19_3, low3, z3, salts3, H3⟩ :=
    fc_h6level_spec oracle message salts 14 (by decide) s2 pc2 abi2 x9_2 x21_2 x22_2 x24_2 x25_2 x19_2 low2 z2 salts2 H2
  obtain ⟨s4, seg4, pc4, abi4, x9_4, x21_4, x22_4, x24_4, x25_4, x19_4, low4, z4, salts4, H4⟩ :=
    fc_h6level_spec oracle message salts 15 (by decide) s3 pc3 abi3 x9_3 x21_3 x22_3 x24_3 x25_3 x19_3 low3 z3 salts3 H3
  obtain ⟨s5, seg5, pc5, abi5, x9_5, x21_5, _, _, _, _, low5, _, salts5, _⟩ :=
    fc_h6level_spec oracle message salts 16 (by decide) s4 pc4 abi4 x9_4 x21_4 x22_4 x24_4 x25_4 x19_4 low4 z4 salts4 H4
  have segAll := seg0.trans (seg1.trans (seg2.trans (seg3.trans (seg4.trans seg5))))
  exact ⟨s5, segAll.cast (by decide) (by decide) (by decide), pc5, abi5, x9_5, x21_5,
    fun h hh u hu => low5 h (by rw [cap_eq] at hh; omega) u hu, salts5⟩

/-! ### Phase 3: 4-Ary Permutation Cap (`l = 0, 1, 2`, words `223..266`) -/

private theorem fc_cap4_level_spec (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (l : Nat) (hl : l < 3)
    (s : MachineState) (hpc : s.pc = fcPC 230) (habi : PermABI s)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 SCRATCH_IO)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (0x10 + l))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 0x13)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (2 ^ (6 - 2 * l)))
    (hbin : ∀ h ≤ CAP_START, ∀ u < 2 ^ (DEPTH - h), readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot h u) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h u)
    (hcap : ∀ l' ≤ l, ∀ u < 2 ^ (8 - 2 * l'),
      readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l') u) 32 =
        cap4Node oracle.permutation (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) CAP_START) l' u)
    (hsalts : SaltsOK s salts) :
    let n := 2 ^ (6 - 2 * l)
    ∃ s', CommitSeg oracle (119 * n + 8) (126 * n + 8) n s s' ∧
      s'.pc = fcPC (if l + 1 < 3 then 230 else 267) ∧ PermABI s' ∧
      s'.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
      s'.getReg .x10 = BitVec.ofNat 64 SCRATCH_IO ∧
      s'.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO ∧
      s'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      s'.getReg .x20 = BitVec.ofNat 64 (0x10 + (l + 1)) ∧
      s'.getReg .x25 = BitVec.ofNat 64 0x13 ∧
      s'.getReg .x19 = BitVec.ofNat 64 (n / 4) ∧
      (∀ h ≤ CAP_START, ∀ u < 2 ^ (DEPTH - h), readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h u) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h u) ∧
      (∀ l' ≤ l + 1, ∀ u < 2 ^ (8 - 2 * l'),
        readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l') u) 32 =
          cap4Node oracle.permutation (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) CAP_START) l' u) ∧
      SaltsOK s' salts := by
  have hD : DEPTH = 24 := depth_eq
  have hC : CAP_START = 16 := cap_eq
  have hL : LENGTH = 16777216 := len_eq
  set n := 2 ^ (6 - 2 * l)
  have hn_pos : 4 ≤ n ∧ n ≤ 64 := by
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have h4n : 4 * n = 2 ^ (8 - 2 * l) := by
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hn_eq : n = 2 ^ (8 - 2 * (l + 1)) := by
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hslot_in : ∀ u, heapSlot (CAP_START + 2 * l) u = 4 * n + u := fun u => by
    unfold heapSlot; rw [hD, hC, h4n]; congr 1; congr 1; omega
  have hslot_out : ∀ u, heapSlot (CAP_START + 2 * (l + 1)) u = n + u := fun u => by
    unfold heapSlot; rw [hD, hC, hn_eq]; congr 1; congr 1; omega
  -- 1. Level setup: fcB_cap_lvl (5 st/cy)
  obtain ⟨s1, seg1, hs1, pc1⟩ := CommitSeg.linear' oracle fcB_cap_lvl fc_bm_cap_lvl (by decide) (by decide) s hpc
    (fc_no_mem_valid fcB_cap_lvl (by decide) s)
  have h1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_cap_lvl s a (by decide) (by simp)
  have h1_reg : ∀ r, r ∉ [Reg.x6, .x8, .x14, .x27] → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1]; exact foldl_execInstrBr_getReg_preserved fcB_cap_lvl s r
      (reg_not_in_block fcB_cap_lvl [.x6, .x8, .x14, .x27] (by decide) r hr)
  have hsh7 : (7#6).toNat = 7 := rfl
  have h1_x8 : s1.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 128 * n) := by
    rw [hs1]; simp only [fcB_cap_lvl, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx9, hx19, hsh7, c_ofNat_shl, c_ofNat_add]
    congr 1; omega
  have h1_x14 : s1.getReg .x14 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * n) := by
    rw [hs1]; simp only [fcB_cap_lvl, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx9, hx19, sh5_toNat, c_ofNat_shl, c_ofNat_add]
    congr 1; omega
  have h1_x27 : s1.getReg .x27 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64 * n) := by
    rw [hs1]; simp only [fcB_cap_lvl, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx9, hx19, sh5_toNat, c_ofNat_shl, c_ofNat_add]
    congr 1; omega
  -- 2. Inner node loop: n calls to fc_capNode_spec
  let CapRegs (st : MachineState) : Prop :=
    PermABI st ∧ st.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
    st.getReg .x10 = BitVec.ofNat 64 SCRATCH_IO ∧ st.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO ∧
    st.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ st.getReg .x20 = BitVec.ofNat 64 (0x10 + l) ∧
    st.getReg .x25 = BitVec.ofNat 64 0x13 ∧ st.getReg .x19 = BitVec.ofNat 64 n ∧
    st.getReg .x27 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64 * n)
  have hCap_pres : ∀ {st st' : MachineState}, CapRegs st →
      (∀ r, r ∉ [.x6, .x7, .x8, .x14, .x15, .x16] → st'.getReg r = st.getReg r) → CapRegs st' := fun {st st'} hr hp =>
    ⟨⟨(hp .x5 (by decide)).trans hr.1.1, (hp .x11 (by decide)).trans hr.1.2.1, (hp .x13 (by decide)).trans hr.1.2.2⟩,
     (hp .x9 (by decide)).trans hr.2.1, (hp .x10 (by decide)).trans hr.2.2.1, (hp .x12 (by decide)).trans hr.2.2.2.1,
     (hp .x21 (by decide)).trans hr.2.2.2.2.1, (hp .x20 (by decide)).trans hr.2.2.2.2.2.1,
     (hp .x25 (by decide)).trans hr.2.2.2.2.2.2.1, (hp .x19 (by decide)).trans hr.2.2.2.2.2.2.2.1,
     (hp .x27 (by decide)).trans hr.2.2.2.2.2.2.2.2⟩
  have hinner : ∀ rem u, 0 < rem → u + rem = n → ∀ st,
      st.pc = fcPC 235 → CapRegs st →
      st.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 128 * n + 128 * u) →
      st.getReg .x14 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * n + 32 * u) →
      (∀ h ≤ CAP_START, ∀ v < 2 ^ (DEPTH - h), readBuffer st (COMMIT_TRAP_BASE + 32 * heapSlot h v) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h v) →
      (∀ l' ≤ l, ∀ v < 2 ^ (8 - 2 * l'),
        readBuffer st (COMMIT_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l') v) 32 =
          cap4Node oracle.permutation (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) CAP_START) l' v) →
      (∀ v < u, readBuffer st (COMMIT_TRAP_BASE + 32 * (n + v)) 32 =
        cap4Node oracle.permutation (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) CAP_START) (l + 1) v) →
      SaltsOK st salts →
      ∃ st', CommitSeg oracle (119 * rem) (126 * rem) rem st st' ∧
        st'.pc = fcPC 264 ∧ CapRegs st' ∧
        (∀ h ≤ CAP_START, ∀ v < 2 ^ (DEPTH - h), readBuffer st' (COMMIT_TRAP_BASE + 32 * heapSlot h v) 32 =
          treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h v) ∧
        (∀ l' ≤ l, ∀ v < 2 ^ (8 - 2 * l'),
          readBuffer st' (COMMIT_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l') v) 32 =
            cap4Node oracle.permutation (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) CAP_START) l' v) ∧
        (∀ v < n, readBuffer st' (COMMIT_TRAP_BASE + 32 * (n + v)) 32 =
          cap4Node oracle.permutation (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) CAP_START) (l + 1) v) ∧
        SaltsOK st' salts := by
    intro rem
    induction rem with
    | zero => intro u hpos _ _ _ _ _ _ _ _ _ _; omega
    | succ r ih =>
      intro u _ hu st hpc hr h8 h14 hb hc hd hs
      have hchild : ∀ c < 4, readBuffer st (COMMIT_TRAP_BASE + 128 * n + 128 * u + 32 * c) 32 =
          cap4Node oracle.permutation (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) CAP_START) l (4 * u + c) := by
        intro c hc_lt
        have hEq : COMMIT_TRAP_BASE + 128 * n + 128 * u + 32 * c =
            COMMIT_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) (4 * u + c) := by
          rw [hslot_in]; omega
        rw [hEq]; exact hc l (le_refl l) (4 * u + c) (by rw [← h4n]; omega)
      obtain ⟨st1, seg1, pc1, out1, x8_1, x14_1, reg1, frame1⟩ :=
        fc_capNode_spec oracle l hl (COMMIT_TRAP_BASE + 128 * n + 128 * u) (COMMIT_TRAP_BASE + 32 * n + 32 * u)
          (COMMIT_TRAP_BASE + 64 * n) _ _ _ _ st hpc hr.1 h8 hr.2.2.1 hr.2.2.2.1 h14
          hr.2.2.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.2.2.2
          ⟨by unfold COMMIT_TRAP_BASE; omega, by unfold COMMIT_TRAP_BASE SCRATCH_IO; omega⟩
          ⟨by unfold COMMIT_TRAP_BASE; omega, by unfold COMMIT_TRAP_BASE SCRATCH_IO; omega⟩
          (by unfold COMMIT_TRAP_BASE SCRATCH_IO; omega)
          (by simpa using hchild 0 (by decide)) (hchild 1 (by decide)) (hchild 2 (by decide)) (hchild 3 (by decide))
      have hr1 : CapRegs st1 := hCap_pres hr reg1
      have hbin1 : ∀ h ≤ CAP_START, ∀ v < 2 ^ (DEPTH - h), readBuffer st1 (COMMIT_TRAP_BASE + 32 * heapSlot h v) 32 =
          treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h v := by
        intro h hh v hv
        have hsl_ge : 256 ≤ heapSlot h v := by
          have : 2 ^ 8 ≤ 2 ^ (DEPTH - h) := Nat.pow_le_pow_right (by decide) (by omega)
          unfold heapSlot; omega
        have hsl_lt : heapSlot h v < 2 * LENGTH := heapSlot_lt_2len (by omega) hv
        rw [readBuffer_32_congr st1 st _ (by unfold COMMIT_TRAP_BASE; omega) (fun j hj =>
            frame1 _ (fun j' hj' => by
              rw [show COMMIT_TRAP_BASE + 32 * n + 32 * u + 8 * j' = COMMIT_TRAP_BASE + 32 * (n + u) + 8 * j' by omega]
              exact heap_word_ne_heap_word hsl_lt (by omega) hj hj' (by omega))
              (fun k hk => heap_word_ne_io hsl_lt hj hk))]
        exact hb h hh v hv
      have hcap1 : ∀ l' ≤ l, ∀ v < 2 ^ (8 - 2 * l'),
          readBuffer st1 (COMMIT_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l') v) 32 =
            cap4Node oracle.permutation (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) CAP_START) l' v := by
        intro l' hl' v hv
        have hsl_ge : 4 * n ≤ heapSlot (CAP_START + 2 * l') v := by
          have : 2 ^ (8 - 2 * l) ≤ 2 ^ (8 - 2 * l') := Nat.pow_le_pow_right (by decide) (by omega)
          have hpeq : 2 ^ (24 - (16 + 2 * l')) = 2 ^ (8 - 2 * l') := by congr 1; omega
          unfold heapSlot; rw [hD, hC, hpeq, ← h4n] at *; omega
        have hsl_lt : heapSlot (CAP_START + 2 * l') v < 2 * LENGTH :=
          heapSlot_lt_2len (by omega) (by rw [hD, hC]; simpa [show 24 - (16 + 2 * l') = 8 - 2 * l' by omega] using hv)
        rw [readBuffer_32_congr st1 st _ (by unfold COMMIT_TRAP_BASE; omega) (fun j hj =>
            frame1 _ (fun j' hj' => by
              rw [show COMMIT_TRAP_BASE + 32 * n + 32 * u + 8 * j' = COMMIT_TRAP_BASE + 32 * (n + u) + 8 * j' by omega]
              exact heap_word_ne_heap_word hsl_lt (by omega) hj hj' (by omega))
              (fun k hk => heap_word_ne_io hsl_lt hj hk))]
        exact hc l' hl' v hv
      have hdone1 : ∀ v < u + 1, readBuffer st1 (COMMIT_TRAP_BASE + 32 * (n + v)) 32 =
          cap4Node oracle.permutation (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) CAP_START) (l + 1) v := by
        intro v hv
        by_cases hvu : v = u
        · subst hvu
          rw [show COMMIT_TRAP_BASE + 32 * (n + v) = COMMIT_TRAP_BASE + 32 * n + 32 * v by omega, out1]; rfl
        · rw [readBuffer_32_congr st1 st _ (by unfold COMMIT_TRAP_BASE; omega) (fun j hj =>
              frame1 _ (fun j' hj' => by
                rw [show COMMIT_TRAP_BASE + 32 * n + 32 * u + 8 * j' = COMMIT_TRAP_BASE + 32 * (n + u) + 8 * j' by omega]
                exact heap_word_ne_heap_word (by omega) (by omega) hj hj' (by omega))
                (fun k hk => heap_word_ne_io (by omega) hj hk))]
          exact hd v (by omega)
      have hs1' : SaltsOK st1 salts := fun i b hb => by
        have hi := i.isLt
        rw [maskSaltByte_eq_of_getMem_eq st1 st b _ (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega)
          (frame1 _ (fun j' hj' => by
            rw [show COMMIT_TRAP_BASE + 32 * n + 32 * u + 8 * j' = COMMIT_TRAP_BASE + 32 * (n + u) + 8 * j' by omega]
            exact salt_dw_ne_heap_word hb (by omega) hj')
            (fun k hk => salt_dw_ne_io hb hk))]
        exact hs i b hb
      cases r with
      | zero =>
        simp only [show ¬ (COMMIT_TRAP_BASE + 32 * n + 32 * u + 32 < COMMIT_TRAP_BASE + 64 * n) by omega, ↓reduceIte] at pc1
        exact ⟨st1, seg1.cast (by omega) (by omega) (by omega), pc1, hr1, hbin1, hcap1,
          fun v hv => hdone1 v (by omega), hs1'⟩
      | succ r' =>
        simp only [show COMMIT_TRAP_BASE + 32 * n + 32 * u + 32 < COMMIT_TRAP_BASE + 64 * n by omega, ↓reduceIte] at pc1
        obtain ⟨st2, seg2, pc2, hr2, hb2, hc2, hd2, hs2⟩ :=
          ih (u + 1) (by omega) (by omega) st1 pc1 hr1 (by rw [x8_1]; congr 1) (by rw [x14_1]; congr 1)
            hbin1 hcap1 hdone1 hs1'
        exact ⟨st2, (seg1.trans seg2).cast (by omega) (by omega) (by omega), pc2, hr2, hb2, hc2, hd2, hs2⟩
  have hr1 : CapRegs s1 :=
    ⟨⟨(h1_reg .x5 (by decide)).trans habi.1, (h1_reg .x11 (by decide)).trans habi.2.1, (h1_reg .x13 (by decide)).trans habi.2.2⟩,
     (h1_reg .x9 (by decide)).trans hx9, (h1_reg .x10 (by decide)).trans hx10, (h1_reg .x12 (by decide)).trans hx12,
     (h1_reg .x21 (by decide)).trans hx21, (h1_reg .x20 (by decide)).trans hx20, (h1_reg .x25 (by decide)).trans hx25,
     (h1_reg .x19 (by decide)).trans hx19, h1_x27⟩
  obtain ⟨s2, seg2, pc2, hr2, hb2, hc2, hd2, hs2⟩ := hinner n 0 (by omega) (by omega) s1 pc1 hr1
    (by simpa using h1_x8) (by simpa using h1_x14)
    (fun h hh v hv => by rw [readBuffer_32_congr s1 s _ (by unfold COMMIT_TRAP_BASE; omega) (fun _ _ => h1_mem _)]; exact hbin h hh v hv)
    (fun l' hl' v hv => by rw [readBuffer_32_congr s1 s _ (by unfold COMMIT_TRAP_BASE; omega) (fun _ _ => h1_mem _)]; exact hcap l' hl' v hv)
    (fun v hv => by omega)
    (fun i b hb => by
      have hi := i.isLt
      rw [maskSaltByte_eq_of_getMem_eq s1 s b _ (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega) (h1_mem _)]
      exact hsalts i b hb)
  -- 3. Step + level branch (`264..266`)
  obtain ⟨s3, seg3, hs3, pc3⟩ := CommitSeg.linear' oracle fcB_cap_step fc_bm_cap_step (by decide) (by decide) s2 pc2
    (fc_no_mem_valid fcB_cap_step (by decide) s2)
  have h3_mem : ∀ a, s3.getMem a = s2.getMem a := fun a => by
    rw [hs3]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_cap_step s2 a (by decide) (by simp)
  have h3_reg : ∀ r, r ∉ [Reg.x20, .x19] → s3.getReg r = s2.getReg r := fun r hr => by
    rw [hs3]; exact foldl_execInstrBr_getReg_preserved fcB_cap_step s2 r
      (reg_not_in_block fcB_cap_step [.x20, .x19] (by decide) r hr)
  have h3_x20 : s3.getReg .x20 = BitVec.ofNat 64 (0x10 + (l + 1)) := by
    rw [hs3]; simp only [fcB_cap_step, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hr2.2.2.2.2.2.1, c_se12_1, c_ofNat_add]; congr 1
  have h3_x19 : s3.getReg .x19 = BitVec.ofNat 64 (n / 4) := by
    rw [hs3]; simp only [fcB_cap_step, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hr2.2.2.2.2.2.2.2.1, sh2_toNat,
      c_ofNat_shr n 2 (by omega)]; rfl
  have h3_x25 : s3.getReg .x25 = BitVec.ofNat 64 0x13 := (h3_reg .x25 (by decide)).trans hr2.2.2.2.2.2.2.1
  have seg4 := CommitSeg.single oracle (.BLTU .x20 .x25 0x1f70#13) (by decide) fc_dec_266 (by simp) s3 pc3 rfl
  let s4 := execInstrBr s3 (.BLTU .x20 .x25 0x1f70#13)
  have h4_reg : ∀ r, s4.getReg r = s3.getReg r := fun r => fc_branch_regs s3 _ rfl r
  have h4_mem : ∀ a, s4.getMem a = s3.getMem a := fun a => by
    have hbltu : ∀ (st : MachineState) (imm : BitVec 13), (execInstrBr st (.BLTU .x20 .x25 imm)).getMem a = st.getMem a := fun st imm => by
      dsimp only [execInstrBr]; split <;> exact setPC_getMem _ _ _
    exact hbltu s3 0x1f70#13
  have h4_ult : BitVec.ult (s3.getReg .x20) (s3.getReg .x25) = decide (l + 1 < 3) := by
    rw [h3_x20, h3_x25]
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 0x10 + (l + 1) < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 0x13 < 2 ^ 64)]
    by_cases hlt : l + 1 < 3 <;> simp [hlt, show (0x10 + (l + 1) < 0x13) ↔ (l + 1 < 3) by omega]
  have h4_pc : s4.pc = fcPC (if l + 1 < 3 then 230 else 267) := by
    rw [fc_bltu_pc, h4_ult, pc3]
    by_cases hlt : l + 1 < 3
    · simp only [hlt, decide_true, ↓reduceIte]; decide
    · simp only [hlt, decide_false, ↓reduceIte]; decide
  have hst_len : fcB_cap_step.length = 2 := rfl
  have hst_cy : blockCycles fcB_cap_step = 2 := rfl
  refine ⟨s4, ((seg1.trans seg2).trans (seg3.trans seg4)).cast (by change 5 + _ + _ = _; rw [hst_len]; omega)
      (by change 5 + _ + _ = _; rw [hst_cy]; simp [instructionCycles]; omega) (by omega),
    h4_pc,
    ⟨(h4_reg .x5).trans ((h3_reg .x5 (by decide)).trans hr2.1.1),
     (h4_reg .x11).trans ((h3_reg .x11 (by decide)).trans hr2.1.2.1),
     (h4_reg .x13).trans ((h3_reg .x13 (by decide)).trans hr2.1.2.2)⟩,
    (h4_reg .x9).trans ((h3_reg .x9 (by decide)).trans hr2.2.1),
    (h4_reg .x10).trans ((h3_reg .x10 (by decide)).trans hr2.2.2.1),
    (h4_reg .x12).trans ((h3_reg .x12 (by decide)).trans hr2.2.2.2.1),
    (h4_reg .x21).trans ((h3_reg .x21 (by decide)).trans hr2.2.2.2.2.1),
    (h4_reg .x20).trans h3_x20, (h4_reg .x25).trans h3_x25, (h4_reg .x19).trans h3_x19,
    fun h hh v hv => by rw [readBuffer_32_congr s4 s2 _ (by unfold COMMIT_TRAP_BASE; omega) (fun _ _ => (h4_mem _).trans (h3_mem _))]; exact hb2 h hh v hv,
    fun l' hl' v hv => by
      rw [readBuffer_32_congr s4 s2 _ (by unfold COMMIT_TRAP_BASE; omega) (fun _ _ => (h4_mem _).trans (h3_mem _))]
      by_cases heq : l' = l + 1
      · subst heq; rw [hslot_out]; exact hd2 v (by rw [hn_eq]; exact hv)
      · exact hc2 l' (by omega) v hv,
    fun i b hb => by
      have hi := i.isLt
      rw [maskSaltByte_eq_of_getMem_eq s4 s2 b _ (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega) ((h4_mem _).trans (h3_mem _))]
      exact hs2 i b hb⟩

theorem fc_cap4_phase (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (s : MachineState) (hpc : s.pc = fcPC 223) (habi : FastABI s)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hbin : ∀ h ≤ CAP_START, ∀ u < 2 ^ (DEPTH - h), readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot h u) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h u)
    (hsalts : SaltsOK s salts) :
    ∃ s', CommitSeg oracle 10027 10615 84 s s' ∧
      s'.pc = fcPC 267 ∧ PermABI s' ∧
      s'.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
      s'.getReg .x10 = BitVec.ofNat 64 SCRATCH_IO ∧
      s'.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO ∧
      s'.getReg .x20 = BitVec.ofNat 64 0x13 ∧
      s'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      (∀ h ≤ CAP_START, ∀ u < 2 ^ (DEPTH - h), readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h u) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h u) ∧
      (∀ l < 4, ∀ u < 2 ^ (8 - 2 * l),
        readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) u) 32 =
          cap4Node oracle.permutation (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) CAP_START) l u) ∧
      SaltsOK s' salts := by
  obtain ⟨s0, seg0, hs0, pc0⟩ := CommitSeg.linear' oracle fcB_cap_init fc_bm_cap_init (by decide) (by decide) s hpc
    (fc_no_mem_valid fcB_cap_init (by decide) s)
  have h0_mem : ∀ a, s0.getMem a = s.getMem a := fun a => by
    rw [hs0]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_cap_init s a (by decide) (by simp)
  have h0_reg : ∀ r, r ∉ [Reg.x11, .x13, .x10, .x12, .x19, .x20, .x25] → s0.getReg r = s.getReg r := fun r hr => by
    rw [hs0]; exact foldl_execInstrBr_getReg_preserved fcB_cap_init s r
      (reg_not_in_block fcB_cap_init [.x11, .x13, .x10, .x12, .x19, .x20, .x25] (by decide) r hr)
  have h0_vals :
      s0.getReg .x11 = 200#64 ∧ s0.getReg .x13 = 1#64 ∧
      s0.getReg .x10 = BitVec.ofNat 64 SCRATCH_IO ∧ s0.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO ∧
      s0.getReg .x19 = BitVec.ofNat 64 64 ∧ s0.getReg .x20 = BitVec.ofNat 64 0x10 ∧
      s0.getReg .x25 = BitVec.ofNat 64 0x13 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [hs0]; simp only [fcB_cap_init, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hx21]; decide
  obtain ⟨r11, r13, r10, r12, r19, r20, r25⟩ := h0_vals
  have habi0 : PermABI s0 := ⟨(h0_reg .x5 (by decide)).trans habi.1, r11, r13⟩
  have hbin0 : ∀ h ≤ CAP_START, ∀ u < 2 ^ (DEPTH - h), readBuffer s0 (COMMIT_TRAP_BASE + 32 * heapSlot h u) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) h u :=
    fun h hh u hu => by rw [readBuffer_32_congr s0 s _ (by unfold COMMIT_TRAP_BASE; omega) (fun _ _ => h0_mem _)]; exact hbin h hh u hu
  have hcap0 : ∀ l' ≤ 0, ∀ u < 2 ^ (8 - 2 * l'),
      readBuffer s0 (COMMIT_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l') u) 32 =
        cap4Node oracle.permutation (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts) CAP_START) l' u := by
    intro l' hl' u hu
    have hl0 : l' = 0 := by omega
    subst hl0
    simpa [cap4Node, depth_eq, cap_eq] using hbin0 CAP_START (le_refl _) u (by rw [depth_eq, cap_eq]; exact hu)
  have hsalts0 : SaltsOK s0 salts := fun i b hb => by
    have hi := i.isLt; have := len_eq
    rw [maskSaltByte_eq_of_getMem_eq s0 s b _ (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega) (h0_mem _)]
    exact hsalts i b hb
  obtain ⟨s1, seg1, pc1, abi1, x9_1, x10_1, x12_1, x21_1, x20_1, x25_1, x19_1, bin1, cap1, salts1⟩ :=
    fc_cap4_level_spec oracle message salts 0 (by decide) s0 pc0 habi0 ((h0_reg .x9 (by decide)).trans hx9)
      r10 r12 ((h0_reg .x21 (by decide)).trans hx21) r20 r25 r19 hbin0 hcap0 hsalts0
  obtain ⟨s2, seg2, pc2, abi2, x9_2, x10_2, x12_2, x21_2, x20_2, x25_2, x19_2, bin2, cap2, salts2⟩ :=
    fc_cap4_level_spec oracle message salts 1 (by decide) s1 pc1 abi1 x9_1 x10_1 x12_1 x21_1 x20_1 x25_1 x19_1 bin1 cap1 salts1
  obtain ⟨s3, seg3, pc3, abi3, x9_3, x10_3, x12_3, x21_3, x20_3, _, _, bin3, cap3, salts3⟩ :=
    fc_cap4_level_spec oracle message salts 2 (by decide) s2 pc2 abi2 x9_2 x10_2 x12_2 x21_2 x20_2 x25_2 x19_2 bin2 cap2 salts2
  exact ⟨s3, (seg0.trans (seg1.trans (seg2.trans seg3))).cast (by decide) (by decide) (by decide),
    pc3, abi3, x9_3, x10_3, x12_3, x20_3, x21_3, bin3, fun l hl u hu => cap3 l (by omega) u hu, salts3⟩

end CommitGolfCandidate
