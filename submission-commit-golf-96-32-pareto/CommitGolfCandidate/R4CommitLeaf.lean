import CommitGolfCandidate.R4CommitBase

set_option Elab.async false

/-! Exact RV64IM execution proof for Phase 1 of the R4a `commit` image (zero-rebase 3-subpass
late-salt leaf pipeline, words 32797..180277):
- Phase 1A (`leaf0_loop`, words 32797..81959): `u_i = C(M_i[0..96)) -> M_i[64..96)` (`1,024 × 16,384`)
- Phase 1B (`leaf12_loop`, words 81960..131122): `(a_i, b_i)` written into paired rows (`2,048 × 4,096`)
- Phase 1C (`leaf3_loop`, words 131123..180277): late-salted `leafDigest` into `L0` (`1,024 × 8,192`). -/
namespace CommitGolfCandidate.R4
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

/-! ### 2. Phase 1A: `leaf0_loop` + Mid1A Setup (words `32797..81959`) -/

private theorem commit_leaf0_step (h768 : COMPRESSION_INPUT_LENGTH = 768)
    (oracle : Oracle) (msg : Message) (k idx : Nat) (hk : k < 16384) (hidx : idx < LENGTH)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (32797 + 3 * k)))
    (hx5 : s.getReg .x5 = 0#64) (hx11 : s.getReg .x11 = 96#64) (hx13 : s.getReg .x13 = 0#64)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (C_MSG + 256 * idx - 256))
    (hmsg : ∀ j < 256, s.getByte (BitVec.ofNat 64 (C_MSG + 256 * idx + j)) =
      (msg ⟨idx, hidx⟩).extractLsb' (8 * j) 8) :
    let c96 : Comp96 := fun x => oracle.compression (x.cast h768.symm)
    ∃ s',
      DetRun oracle (submission.image .commit) s 3 s' 10 1 ∧
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (32797 + 3 * (k + 1))) ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x12 → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (C_MSG + 256 * idx) ∧
      readBuffer s' (C_MSG + 256 * idx + 64) 96 =
        leafAInput (c96 (leafUInput (msg ⟨idx, hidx⟩))) (msg ⟨idx, hidx⟩) ∧
      readBuffer s' (C_MSG + 256 * idx + 160) 96 = leafBInput (msg ⟨idx, hidx⟩) ∧
      MemPreservedOutside s s' (C_MSG + 256 * idx + 64) (C_MSG + 256 * idx + 96) := by
  have hC_MSG : C_MSG = 4096 := rfl
  have hLEN : LENGTH = 16777216 := rfl
  have hMB : MEMORY_BYTES = 68719476736 := rfl
  let c96 : Comp96 := fun x => oracle.compression (x.cast h768.symm)
  let M : Nat := C_MSG + 256 * idx
  let s1 := execInstrBr s (.ADDI .x10 .x10 (256#12))
  let s2 := execInstrBr s1 (.ADDI .x12 .x10 (64#12))
  let u := c96 (leafUInput (msg ⟨idx, hidx⟩))
  let s3 := writeBits s2 (BitVec.ofNat 64 (M + 64)) u
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (32797 + 3 * k + 1)) := pc_step_idx s _ hpc
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (32797 + 3 * k + 2)) := pc_step_idx s1 _ hs1_pc
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (32797 + 3 * (k + 1))) :=
    (pc_step_idx s2 _ hs2_pc).trans (congrArg (BitVec.ofNat 64) (by omega))
  have hm2 : s2.mem = s.mem := (mem_exec_ADDI s1 _ _ _).trans (mem_exec_ADDI s _ _ _)
  have hs2_reg : ∀ r : Reg, r ≠ .x10 → r ≠ .x12 → s2.getReg r = s.getReg r := fun r h10 h12 => by
    simp only [s2, s1, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_ne' .x12 r (Ne.symm h12), getReg_setReg_ne' .x10 r (Ne.symm h10)]
  have hs1_a0 : s1.getReg .x10 = BitVec.ofNat 64 M := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x10 ≠ .x0), hx10,
      add_signExtend12_ofNat_small _ 256 (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 M := by
    simp only [s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_ne' .x12 .x10 (by decide), hs1_a0]
  have hs2_a2 : s2.getReg .x12 = BitVec.ofNat 64 (M + 64) := by
    simp only [s2, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x12 ≠ .x0), hs1_a0,
      add_signExtend12_ofNat_small _ 64 (by omega)]
  have hs2_in : readBuffer s2 M 96 = leafUInput (msg ⟨idx, hidx⟩) := by
    rw [readBuffer_of_mem_eq hm2]
    have hr := read_serialized_slice s (msg ⟨idx, hidx⟩) M 0 96 (fun j hj => by
      simpa only [Nat.zero_add] using hmsg j (by omega))
    simpa [leafUInput] using hr
  have hst0 : DetRun oracle (submission.image .commit) s 1 s1 1 0 :=
    DetRun.step1 (commit_fetch_leaf0 s k 0 hk (by omega) (by simpa only [Nat.add_zero] using hpc)) rfl
  have hst1 : DetRun oracle (submission.image .commit) s1 1 s2 1 0 :=
    DetRun.step1 (commit_fetch_leaf0 s1 k 1 hk (by omega) hs1_pc) rfl
  have hst2 : DetRun oracle (submission.image .commit) s2 1 s3 8 1 :=
    DetRun.compress_eq h768 (oracle := oracle) (img := submission.image .commit) (s := s2)
      (commit_fetch_leaf0 s2 k 2 hk (by omega) hs2_pc)
      ((hs2_reg .x5 (by decide) (by decide)).trans hx5)
      ((hs2_reg .x11 (by decide) (by decide)).trans hx11)
      ((hs2_reg .x13 (by decide) (by decide)).trans hx13)
      M (M + 64) hs2_a0 hs2_a2 (by omega) (by omega) (by omega) (by omega) u (by rw [hs2_in])
  have hpres : MemPreservedOutside s s3 (M + 64) (M + 96) :=
    (MemPreservedOutside.of_mem_eq hm2 _ _).trans (memPreserved_writeBits s2 (M + 64) u (by omega))
  refine ⟨s3, (hst0.trans hst1).trans hst2, hs3_pc,
    fun r h10 h12 => (writeBits_register s2 _ u r).trans (hs2_reg r h10 h12),
    (writeBits_register s2 _ u .x10).trans hs2_a0, ?_, ?_, hpres⟩
  · rw [readBuffer_leafA, writeBits_readBuffer_digest s2 (M + 64) u]
    have hmid : readBuffer s3 (M + 64 + 32) 64 = (msg ⟨idx, hidx⟩).extractLsb' 768 512 := by
      have ha : M + 64 + 32 = M + 96 := by omega
      rw [ha]
      have hr := read_serialized_slice s3 (msg ⟨idx, hidx⟩) (M + 96) 96 64 (fun j hj => by
        rw [hpres (M + 96 + j) (by omega) (by omega), show M + 96 + j = M + (96 + j) by omega]
        exact hmsg (96 + j) (by omega))
      simpa using hr
    rw [hmid]; rfl
  · have hr := read_serialized_slice s3 (msg ⟨idx, hidx⟩) (M + 160) 160 96 (fun j hj => by
      rw [hpres (M + 160 + j) (by omega) (by omega), show M + 160 + j = M + (160 + j) by omega]
      exact hmsg (160 + j) (by omega))
    simpa [leafBInput] using hr

/-- Leaf-loop latch at word `81949`: `BEQ x10,x19,+24` (to word 81955) and `JAL x0` (to word 32797).
The back edge takes two steps; the exit branch takes one. -/
private theorem leaf_latch_back (o : Oracle) (s : MachineState) (pc : s.pc = lpc 81949)
    (ne : (s.getReg .x10 != s.getReg .x19) = true) :
    DetRun o (submission.image .commit) s 2 (latchResult s 32797 81955) 2 0 := by
  have eB : longOp 81949 (.BEQ .x10 .x19 24) := by decide +kernel
  have eJ : longOp 81950 (.JAL .x0 (longOff 81949 32797)) := by decide +kernel
  have eOff : lpc (81949+1) + signExtend21 (longOff 81949 32797) = lpc 32797 := by decide +kernel
  have h : ¬ (s.getReg .x10 == s.getReg .x19) = true := by
    intro h'; simp [bne, h'] at ne
  have step := pc_step_idx s 81949 pc
  let u := s.setPC (lpc (81949+1))
  have b : DetRun o (submission.image .commit) s 1 u 1 0 := by
    apply DetRun.step1 (fetchLong s pc eB)
    change some (if _ then _ else _) = some u
    rw [if_neg h,step];rfl
  refine b.trans (DetRun.step1 (fetchLong u (by rfl) eJ) ?_)
  change some (u.setPC (lpc (81949+1) + signExtend21 (longOff 81949 32797))) = some (latchResult s 32797 81955)
  rw [eOff];simp only [latchResult,ne,ite_true];rfl

private theorem leaf_latch_exit (o : Oracle) (s : MachineState) (pc : s.pc = lpc 81949)
    (eq : (s.getReg .x10 != s.getReg .x19) = false) :
    DetRun o (submission.image .commit) s 1 (latchResult s 32797 81955) 1 0 := by
  have eB : longOp 81949 (.BEQ .x10 .x19 24) := by decide +kernel
  have h : (s.getReg .x10 == s.getReg .x19) = true := by
    cases hb : (s.getReg .x10 == s.getReg .x19)
    · simp [bne, hb] at eq
    · rfl
  have skip : s.pc + signExtend13 24 = lpc 81955 := by
    rw [pc]; decide +kernel
  apply DetRun.step1 (fetchLong s pc eB)
  change some (if _ then _ else _) = some (latchResult s 32797 81955)
  rw [if_pos h,skip];simp only [latchResult,eq,Bool.false_eq_true,ite_false]

/-- Steps (and cycles) of the leaf latch after chunk `c`. -/
def leafLatch (c : Nat) : Nat := if c + 1 < 1024 then 2 else 1

/-- One 16,384-leaf chunk of Phase 1A (`words 32797..81951`: `49152 + leafLatch c` steps and cycles `+ 114688`, `16,384` calls). -/
private theorem commit_phase1A_chunk (h768 : COMPRESSION_INPUT_LENGTH = 768)
    (oracle : Oracle) (msg : Message) (c : Nat) (hc : c < 1024) (sc : MachineState)
    (hpc : sc.pc = BitVec.ofNat 64 (0x1000 + 4 * 32797))
    (hx5 : sc.getReg .x5 = 0#64) (hx11 : sc.getReg .x11 = 96#64) (hx13 : sc.getReg .x13 = 0#64)
    (hx10 : sc.getReg .x10 = BitVec.ofNat 64 (C_MSG + 256 * (16384 * c) - 256))
    (hx19 : sc.getReg .x19 = BitVec.ofNat 64 (C_MSG + 2 ^ 32 - 256))
    (hmsg : ∀ (k : Nat) (hk : k < 16384), ∀ j < 256,
      sc.getByte (BitVec.ofNat 64 (C_MSG + 256 * (16384 * c + k) + j)) =
        (msg ⟨16384 * c + k, by unfold LENGTH LOG_LENGTH; omega⟩).extractLsb' (8 * j) 8) :
    let c96 : Comp96 := fun x => oracle.compression (x.cast h768.symm)
    ∃ sbne,
      DetRun oracle (submission.image .commit) sc (49152 + leafLatch c) sbne (163840 + leafLatch c) 16384 ∧
      sbne.pc = BitVec.ofNat 64 (0x1000 + 4 * (if c + 1 < 1024 then 32797 else 81955)) ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x12 → sbne.getReg r = sc.getReg r) ∧
      sbne.getReg .x10 = BitVec.ofNat 64 (C_MSG + 256 * (16384 * (c + 1)) - 256) ∧
      (∀ (k : Nat) (hk : k < 16384),
        let idx : Index := ⟨16384 * c + k, by unfold LENGTH LOG_LENGTH; omega⟩
        readBuffer sbne (C_MSG + 256 * idx.val + 64) 96 =
          leafAInput (c96 (leafUInput (msg idx))) (msg idx) ∧
        readBuffer sbne (C_MSG + 256 * idx.val + 160) 96 = leafBInput (msg idx)) ∧
      MemPreservedOutside sc sbne (C_MSG + 256 * (16384 * c)) (C_MSG + 256 * (16384 * (c + 1))) := by
  have hC_MSG : C_MSG = 4096 := rfl
  have hLEN : LENGTH = 16777216 := rfl
  let c96 : Comp96 := fun x => oracle.compression (x.cast h768.symm)
  have hind : ∀ (m : Nat) (hm : m ≤ 16384),
      ∃ sm,
        DetRun oracle (submission.image .commit) sc (3 * m) sm (10 * m) m ∧
        sm.pc = BitVec.ofNat 64 (0x1000 + 4 * (32797 + 3 * m)) ∧
        (∀ r : Reg, r ≠ .x10 → r ≠ .x12 → sm.getReg r = sc.getReg r) ∧
        sm.getReg .x10 = BitVec.ofNat 64 (C_MSG + 256 * (16384 * c + m) - 256) ∧
        (∀ (k : Nat) (hk : k < m),
          let idx : Index := ⟨16384 * c + k, by omega⟩
          readBuffer sm (C_MSG + 256 * idx.val + 64) 96 =
            leafAInput (c96 (leafUInput (msg idx))) (msg idx) ∧
          readBuffer sm (C_MSG + 256 * idx.val + 160) 96 = leafBInput (msg idx)) ∧
        MemPreservedOutside sc sm (C_MSG + 256 * (16384 * c)) (C_MSG + 256 * (16384 * c + m)) := by
    intro m hm; induction m with
    | zero =>
      exact ⟨sc, DetRun.refl _ _ _, by simpa using hpc, fun _ _ _ => rfl,
        by simpa using hx10, fun _ h => (Nat.not_lt_zero _ h).elim, MemPreservedOutside.refl _ _ _⟩
    | succ m ih =>
      obtain ⟨sm, hrunm, hpcm, hregm, hx10m, hresm, hpresm⟩ := ih (by omega)
      obtain ⟨sn, hrun1, hpcn, hregn, hx10n, ha1, hb1, hpres1⟩ :=
        commit_leaf0_step h768 oracle msg m (16384 * c + m) (by omega) (by omega) sm hpcm
          ((hregm .x5 (by decide) (by decide)).trans hx5)
          ((hregm .x11 (by decide) (by decide)).trans hx11)
          ((hregm .x13 (by decide) (by decide)).trans hx13) hx10m
          (fun j hj => by
            rw [hpresm (C_MSG + 256 * (16384 * c + m) + j) (by omega) (by omega)]
            exact hmsg m (by omega) j hj)
      have hrun_next : DetRun oracle (submission.image .commit) sc (3 * (m + 1)) sn (10 * (m + 1)) (m + 1) := by
        have h := hrunm.trans hrun1
        rw [show 3 * m + 3 = 3 * (m + 1) by omega, show 10 * m + 10 = 10 * (m + 1) by omega] at h
        exact h
      refine ⟨sn, hrun_next, hpcn, fun r h10 h12 => (hregn r h10 h12).trans (hregm r h10 h12),
        by rw [hx10n]; exact congrArg (BitVec.ofNat 64) (by omega), ?_,
        (hpresm.mono (le_refl _) (by omega)).trans (hpres1.mono (by omega) (by omega))⟩
      intro k hk
      dsimp only
      by_cases hkm : k = m
      · subst hkm; exact ⟨ha1, hb1⟩
      · obtain ⟨hak, hbk⟩ := hresm k (by omega)
        dsimp only at hak hbk
        exact ⟨(hpres1.readBuffer_eq (by omega) (by omega)).trans hak,
               (hpres1.readBuffer_eq (by omega) (by omega)).trans hbk⟩
  obtain ⟨sm, hrun256, hpc256, hreg256, hx10_256, hres256, hpres256⟩ := hind 16384 (le_refl _)
  let sbne := latchResult sm 32797 81955
  have hpcL : sm.pc = lpc 81949 := hpc256
  have hx19L : sm.getReg .x19 = BitVec.ofNat 64 (C_MSG + 2 ^ 32 - 256) :=
    (hreg256 .x19 (by decide) (by decide)).trans hx19
  have hbne : DetRun oracle (submission.image .commit) sm (leafLatch c) sbne (leafLatch c) 0 := by
    by_cases hlt : c + 1 < 1024
    · have hne : (sm.getReg .x10 != sm.getReg .x19) = true := by
        rw [hx10_256, hx19L, bne_iff_ne]
        exact bv64_ne_of_nat_ne (by omega) (by omega) (by omega)
      rw [leafLatch, if_pos hlt]; exact leaf_latch_back oracle sm hpcL hne
    · have heq : (sm.getReg .x10 != sm.getReg .x19) = false := by
        rw [hx10_256, hx19L, show C_MSG + 256 * (16384 * c + 16384) - 256 = C_MSG + 2 ^ 32 - 256 by omega]
        exact bne_self_eq_false _
      rw [leafLatch, if_neg hlt]; exact leaf_latch_exit oracle sm hpcL heq
  have hmem_bne : sbne.mem = sm.mem := rfl
  have hreg_bne : ∀ r, sbne.getReg r = sm.getReg r := fun _ => rfl
  have hpc_end : sbne.pc = BitVec.ofNat 64 (0x1000 + 4 * (if c + 1 < 1024 then 32797 else 81955)) := by
    have hx19m : sm.getReg .x19 = BitVec.ofNat 64 (C_MSG + 2 ^ 32 - 256) :=
      (hreg256 .x19 (by decide) (by decide)).trans hx19
    by_cases hlt : c + 1 < 1024
    · have hne : (sm.getReg .x10 != sm.getReg .x19) = true := by
        rw [hx10_256, hx19m, bne_iff_ne]
        exact bv64_ne_of_nat_ne (by omega) (by omega) (by omega)
      simp [latchResult,sbne,hlt,hne,lpc,pc_setPC]
    · have heq : (sm.getReg .x10 != sm.getReg .x19) = false := by
        rw [hx10_256, hx19m, show C_MSG + 256 * (16384 * c + 16384) - 256 = C_MSG + 2 ^ 32 - 256 by omega]
        exact bne_self_eq_false _
      simp [latchResult,sbne,hlt,heq,lpc,pc_setPC]
  refine ⟨sbne, hrun256.trans hbne, hpc_end,
    fun r h10 h12 => (hreg_bne r).trans (hreg256 r h10 h12),
    by rw [hreg_bne, hx10_256]; exact congrArg (BitVec.ofNat 64) (by omega),
    fun k hk =>
      let ⟨ha, hb⟩ := hres256 k hk
      ⟨(readBuffer_of_mem_eq hmem_bne _ _).trans ha,
       (readBuffer_of_mem_eq hmem_bne _ _).trans hb⟩,
    (hpres256.mono (le_refl _) (by omega)).trans (MemPreservedOutside.of_mem_eq hmem_bne _ _)⟩

/-- Full Phase 1A (`words 32797..81959`): `50,333,695` steps, `167,774,207` cycles, `16,777,216` calls. -/
theorem commit_phase1A (h768 : COMPRESSION_INPUT_LENGTH = 768)
    (oracle : Oracle) (msg : Message) (s0 : MachineState)
    (hpc : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 32797))
    (hx2 : s0.getReg .x2 = BitVec.ofNat 64 C_DB)
    (hx5 : s0.getReg .x5 = 0#64) (hx8 : s0.getReg .x8 = BitVec.ofNat 64 C_MSG)
    (htd : s0.getReg .x12 = BitVec.ofNat 64 C_TD)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 (C_MSG - 256))
    (hx11 : s0.getReg .x11 = 96#64) (hx13 : s0.getReg .x13 = 0#64)
    (hx18 : s0.getReg .x18 = BitVec.ofNat 64 C_ROW)
    (hx19 : s0.getReg .x19 = BitVec.ofNat 64 (C_MSG + 2 ^ 32 - 256))
    (hx26 : s0.getReg .x26 = BitVec.ofNat 64 C_CMT)
    (hmsg0 : ∀ (i : Index) (j : Nat), j < 256 →
      s0.getByte (BitVec.ofNat 64 (C_MSG + 256 * i.val + j)) = (msg i).extractLsb' (8 * j) 8) :
    let c96 : Comp96 := fun x => oracle.compression (x.cast h768.symm)
    ∃ s1,
      DetRun oracle (submission.image .commit) s0 50333695 s1 167774207 16777216 ∧
      s1.pc=BitVec.ofNat 64 (4096+4*81955) ∧
      (∀ reg:Reg,reg≠.x10 → reg≠.x12 → s1.getReg reg=s0.getReg reg) ∧
      (∀ i : Index,
        readBuffer s1 (C_MSG + 256 * i.val + 64) 96 =
          leafAInput (c96 (leafUInput (msg i))) (msg i) ∧
        readBuffer s1 (C_MSG + 256 * i.val + 160) 96 = leafBInput (msg i)) ∧
      MemPreservedOutside s0 s1 C_MSG (C_MSG + 2 ^ 32) := by
  have hC_MSG : C_MSG = 4096 := rfl
  have hLEN : LENGTH = 16777216 := rfl
  let c96 : Comp96 := fun x => oracle.compression (x.cast h768.symm)
  have hloop : ∀ (n : Nat) (hn : n ≤ 1024),
      ∃ sn,
        DetRun oracle (submission.image .commit) s0 (49154 * n - (if n = 1024 then 1 else 0)) sn
          (163842 * n - (if n = 1024 then 1 else 0)) (16384 * n) ∧
        sn.pc = BitVec.ofNat 64 (0x1000 + 4 * (if n < 1024 then 32797 else 81955)) ∧
        (∀ r : Reg, r ≠ .x10 → r ≠ .x12 → sn.getReg r = s0.getReg r) ∧
        sn.getReg .x10 = BitVec.ofNat 64 (C_MSG + 256 * (16384 * n) - 256) ∧
        (∀ idx : Nat, ∀ hlt : idx < 16384 * n,
          let i : Index := ⟨idx, by omega⟩
          readBuffer sn (C_MSG + 256 * idx + 64) 96 =
            leafAInput (c96 (leafUInput (msg i))) (msg i) ∧
          readBuffer sn (C_MSG + 256 * idx + 160) 96 = leafBInput (msg i)) ∧
        MemPreservedOutside s0 sn C_MSG (C_MSG + 256 * (16384 * n)) := by
    intro n hn; induction n with
    | zero =>
      refine ⟨s0, ?_, by simpa using hpc, fun _ _ _ => rfl,
        by simpa using hx10, fun _ h => (Nat.not_lt_zero _ h).elim, MemPreservedOutside.refl _ _ _⟩
      have e1 : 49154 * 0 - (if 0 = 1024 then 1 else 0) = 0 := by decide
      have e2 : 163842 * 0 - (if 0 = 1024 then 1 else 0) = 0 := by decide
      simp only [e1, e2]
      exact DetRun.refl _ _ _
    | succ n ih =>
      obtain ⟨sn, hrunn, hpcn, hregn, hx10n, hresn, hpresn⟩ := ih (by omega)
      have hpc_in : sn.pc = BitVec.ofNat 64 (0x1000 + 4 * 32797) := by
        simpa only [show n < 1024 by omega, ite_true] using hpcn
      obtain ⟨sm, hrunC, hpcm, hregC, hx10m, hresC, hpresC⟩ :=
        commit_phase1A_chunk h768 oracle msg n (by omega) sn hpc_in
          ((hregn .x5 (by decide) (by decide)).trans hx5)
          ((hregn .x11 (by decide) (by decide)).trans hx11)
          ((hregn .x13 (by decide) (by decide)).trans hx13) hx10n
          ((hregn .x19 (by decide) (by decide)).trans hx19)
          (fun k hk j hj => by
            rw [hpresn (C_MSG + 256 * (16384 * n + k) + j) (by omega) (by omega)]
            exact hmsg0 ⟨16384 * n + k, by omega⟩ j hj)
      have hrun_n1 : DetRun oracle (submission.image .commit) s0 (49154 * (n + 1) - (if n + 1 = 1024 then 1 else 0)) sm
          (163842 * (n + 1) - (if n + 1 = 1024 then 1 else 0)) (16384 * (n + 1)) := by
        have h := hrunn.trans hrunC
        have hs : 49154 * n - (if n = 1024 then 1 else 0) + (49152 + leafLatch n) =
            49154 * (n + 1) - (if n + 1 = 1024 then 1 else 0) := by
          simp only [leafLatch]; split_ifs <;> omega
        have hy : 163842 * n - (if n = 1024 then 1 else 0) + (163840 + leafLatch n) =
            163842 * (n + 1) - (if n + 1 = 1024 then 1 else 0) := by
          simp only [leafLatch]; split_ifs <;> omega
        rw [hs, hy, show 16384 * n + 16384 = 16384 * (n + 1) by omega] at h
        exact h
      refine ⟨sm, hrun_n1, hpcm, fun r h10 h12 => (hregC r h10 h12).trans (hregn r h10 h12),
        hx10m, ?_, (hpresn.mono (le_refl _) (by omega)).trans (hpresC.mono (by omega) (le_refl _))⟩
      intro idx hlt
      by_cases hold : idx < 16384 * n
      · obtain ⟨ha, hb⟩ := hresn idx hold
        exact ⟨(hpresC.readBuffer_eq (by omega) (by omega)).trans ha,
               (hpresC.readBuffer_eq (by omega) (by omega)).trans hb⟩
      · have hk : idx - 16384 * n < 16384 := by omega
        have heq : 16384 * n + (idx - 16384 * n) = idx := by omega
        have hc := hresC (idx - 16384 * n) hk
        simpa only [heq] using hc
  obtain ⟨sb, hrun_loop, hpc_b, hreg_b, _, hres_b, hpres_b⟩ := hloop 1024 (le_refl _)
  rw [show 49154 * 1024 - (if 1024 = 1024 then 1 else 0) = 50333695 by decide,
    show 163842 * 1024 - (if 1024 = 1024 then 1 else 0) = 167774207 by decide] at hrun_loop
  have hpc_b' : sb.pc = BitVec.ofNat 64 (0x1000 + 4 * 81955) := by
    simpa only [Nat.lt_irrefl, ite_false] using hpc_b
  exact ⟨sb,hrun_loop,hpc_b',hreg_b,fun i=>hres_b i.val (by have:=i.isLt;omega),hpres_b⟩
end CommitGolfCandidate.R4
