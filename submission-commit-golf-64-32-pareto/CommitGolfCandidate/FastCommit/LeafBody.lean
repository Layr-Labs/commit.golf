import CommitGolfCandidate.FastCommit.LeafLow
import CommitGolfCandidate.FastCommit.LeafMid

/-! Lane A, fast S1U1 commit: the whole leaf body, copy `i < 8` of the unrolled leaf loop
(words `99 i + 230 .. 99 i + 328`; 99 steps, 186 cycles, 12 calls).
Owner: A3. Consumed by `Loops.lean` (A5).

Assembly: `fc_leafBlock1_spec` → `fc_leafBlock2_spec` → `fc_leafMid_spec k` (k = 3..7) →
`fc_leafBlock8_spec` → `fc_leafHarden_spec` → `fc_leafReduce_spec`, composed with `CommitSeg.trans`
(cycles 23 + 15 + 5·18 + 13 + 38 + 7 = 186). The chaining values are
`y0 = c (leafCall0Input ..)`, `y(j) = c (leafCallJInput y(j-1) entry j)`; `y7 = leafAbsorb ..`,
`reduce17 (harden4Raw c y7 32) = leafDigest ..` (by `rfl`/unfolding `leafDigest`, `harden4`). -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp OracleSpec

attribute [local irreducible] CommitGolf.Artifact.commitCode CommitGolf.Artifact.commitData

private theorem lb_nm {r : Reg} {l1 l2 : List Reg} (h : r ∉ l2) (hsub : ∀ x ∈ l1, x ∈ l2) : r ∉ l1 :=
  fun h1 => h (hsub r h1)

/-- Leaf `u` as copy `i` of the unrolled loop, from word `99 i + 230` to word `99 i + 329`. The leaf's message words are consumed (garbage afterwards),
`H[0..32)` and `H+56` change (`ZeroUpper H` is preserved), the leaf heap slot gets `leafDigest`. -/
theorem fc_leafBody_spec (oracle : Oracle) (i : Nat) (hi : i < 8) (u : Nat) (hu : u < LENGTH) (hiu : i ≤ u) (entry : Entry) (salt : Salt)
    (s : MachineState) (hg : (u - i) % 8 = 0)
    (hpc : s.pc = fcPC (99 * i + 230)) (hregs : LeafRegsAt s u i)
    (hmsg : ∀ w < 32, s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w)) = wordOfEntry entry w)
    (hsalt0 : s.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * u)) = salt.extractLsb' 0 64)
    (hsalt1 : s.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * u + 8)) &&& BitVec.ofNat 64 FC_MASK53 =
      (0#11) ++ salt.extractLsb' 64 53)
    (hH : ZeroUpper s SCRATCH_IO) :
    ∃ s', CommitSeg oracle 99 186 12 s s' ∧ s'.pc = fcPC (99 * i + 329) ∧
      readBuffer s' (COMMIT_LEAF_BASE + 32 * u) 32 = leafDigest oracle.compression salt ⟨u, hu⟩ entry ∧
      s'.getReg .x20 = BitVec.ofNat 64 (u + 1) <<< 56 ∧
      (∀ r, r ∉ [.x10, .x12, .x20, .x26, .x27, .x28, .x29, .x30, .x31] → s'.getReg r = s.getReg r) ∧
      ZeroUpper s' SCRATCH_IO ∧
      (∀ addr, (∀ w < 32, addr ≠ BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w)) →
        (∀ j < 4, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
        addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) →
        (∀ j < 4, addr ≠ BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u + 8 * j)) →
        s'.getMem addr = s.getMem addr) := by
  obtain ⟨habi, hx8, hx18, hx23, hx21, hx22, hx19, hx20, hx24, hx25, ht1, ht2, ht3, ht4, ht5, ht6, ht7,
    ht32, ht33, ht34, ht35⟩ := hregs
  replace hx24 : s.getReg .x24 = BitVec.ofNat 64 (u / 256) := by rw [hx24]; congr 1; omega
  have hLEN : LENGTH = 16777216 := len_eq
  have hMB : COMMIT_MSG_BASE = 4096 := rfl
  have hIO : SCRATCH_IO = 17179869184 := rfl
  have hLB : COMMIT_LEAF_BASE = 4294971424 + 32 * 16777216 := by
    unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; rw [hLEN]
  have abi_of : ∀ s' : MachineState,
      (∀ r, r ∉ [Reg.x10, .x12, .x26, .x27, .x28, .x29, .x30, .x31] → s'.getReg r = s.getReg r) →
      FastABI s' := fun s' h =>
    ⟨(h .x5 (by decide)).trans habi.1, (h .x11 (by decide)).trans habi.2.1,
     (h .x13 (by decide)).trans habi.2.2⟩
  -- block 1 (call 0)
  obtain ⟨s1, seg1, pc1, out1, msg1, regs1, mem1⟩ :=
    fc_leafBlock1_spec oracle i hi u hu hiu entry salt s hpc habi hx8 hx18 hx19 hx20 hx24 hmsg hsalt0 hsalt1
  have R1 : ∀ r, r ∉ [Reg.x10, .x12, .x26, .x27, .x28, .x29, .x30, .x31] → s1.getReg r = s.getReg r :=
    fun r hr => regs1 r (lb_nm hr (by decide))
  -- block 2 (call 1)
  obtain ⟨s2, seg2, pc2, out2, msg2, x26_2, regs2, mem2⟩ :=
    fc_leafBlock2_spec oracle i hi u hu hiu entry _ s1 pc1 (abi_of s1 R1) ((R1 .x8 (by decide)).trans hx8)
      ((R1 .x1 (by decide)).trans ht1) out1 msg1
  have R2 : ∀ r, r ∉ [Reg.x10, .x12, .x26, .x27, .x28, .x29, .x30, .x31] → s2.getReg r = s.getReg r :=
    fun r hr => (regs2 r (lb_nm hr (by decide))).trans (R1 r hr)
  -- mid blocks k = 3..7 (calls 2..6)
  obtain ⟨s3, seg3, pc3, out3, msg3, cur3, regs3, mem3⟩ :=
    fc_leafMid_spec oracle i hi 3 (by decide) u hu hiu entry _ s2 pc2 (abi_of s2 R2) ((R2 .x8 (by decide)).trans hx8)
      ((R2 .x2 (by decide)).trans ht2) x26_2 (fun j hj => out2 j hj) (fun w h1 h2 => msg2 w (by omega) h2)
  have R3 : ∀ r, r ∉ [Reg.x10, .x12, .x26, .x27, .x28, .x29, .x30, .x31] → s3.getReg r = s.getReg r :=
    fun r hr => (regs3 r (lb_nm hr (by decide))).trans (R2 r hr)
  obtain ⟨s4, seg4, pc4, out4, msg4, cur4, regs4, mem4⟩ :=
    fc_leafMid_spec oracle i hi 4 (by decide) u hu hiu entry _ s3 pc3 (abi_of s3 R3) ((R3 .x8 (by decide)).trans hx8)
      ((R3 .x3 (by decide)).trans ht3) cur3 (fun j hj => out3 j hj) (fun w h1 h2 => msg3 w (by omega) h2)
  have R4 : ∀ r, r ∉ [Reg.x10, .x12, .x26, .x27, .x28, .x29, .x30, .x31] → s4.getReg r = s.getReg r :=
    fun r hr => (regs4 r (lb_nm hr (by decide))).trans (R3 r hr)
  obtain ⟨s5, seg5, pc5, out5, msg5, cur5, regs5, mem5⟩ :=
    fc_leafMid_spec oracle i hi 5 (by decide) u hu hiu entry _ s4 pc4 (abi_of s4 R4) ((R4 .x8 (by decide)).trans hx8)
      ((R4 .x4 (by decide)).trans ht4) cur4 (fun j hj => out4 j hj) (fun w h1 h2 => msg4 w (by omega) h2)
  have R5 : ∀ r, r ∉ [Reg.x10, .x12, .x26, .x27, .x28, .x29, .x30, .x31] → s5.getReg r = s.getReg r :=
    fun r hr => (regs5 r (lb_nm hr (by decide))).trans (R4 r hr)
  obtain ⟨s6, seg6, pc6, out6, msg6, cur6, regs6, mem6⟩ :=
    fc_leafMid_spec oracle i hi 6 (by decide) u hu hiu entry _ s5 pc5 (abi_of s5 R5) ((R5 .x8 (by decide)).trans hx8)
      ((R5 .x6 (by decide)).trans ht5) cur5 (fun j hj => out5 j hj) (fun w h1 h2 => msg5 w (by omega) h2)
  have R6 : ∀ r, r ∉ [Reg.x10, .x12, .x26, .x27, .x28, .x29, .x30, .x31] → s6.getReg r = s.getReg r :=
    fun r hr => (regs6 r (lb_nm hr (by decide))).trans (R5 r hr)
  obtain ⟨s7, seg7, pc7, out7, msg7, cur7, regs7, mem7⟩ :=
    fc_leafMid_spec oracle i hi 7 (by decide) u hu hiu entry _ s6 pc6 (abi_of s6 R6) ((R6 .x8 (by decide)).trans hx8)
      ((R6 .x7 (by decide)).trans ht6) cur6 (fun j hj => out6 j hj) (fun w h1 h2 => msg6 w (by omega) h2)
  have R7 : ∀ r, r ∉ [Reg.x10, .x12, .x26, .x27, .x28, .x29, .x30, .x31] → s7.getReg r = s.getReg r :=
    fun r hr => (regs7 r (lb_nm hr (by decide))).trans (R6 r hr)
  -- block 8 (call 7)
  obtain ⟨s8, seg8, pc8, out8, x12_8, regs8, mem8⟩ :=
    fc_leafBlock8_spec oracle i hi u hu hiu entry _ s7 pc7 (abi_of s7 R7) ((R7 .x8 (by decide)).trans hx8)
      ((R7 .x21 (by decide)).trans hx21) ((R7 .x9 (by decide)).trans ht7) cur7
      (fun j hj => out7 j hj) (fun w h1 h2 => msg7 w (by omega) h2)
  have R8 : ∀ r, r ∉ [Reg.x10, .x12, .x26, .x27, .x28, .x29, .x30, .x31] → s8.getReg r = s.getReg r :=
    fun r hr => (regs8 r (lb_nm hr (by decide))).trans (R7 r hr)
  have F8 : ∀ addr, (∀ w < 32, addr ≠ BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w)) →
      (∀ j < 4, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → s8.getMem addr = s.getMem addr := by
    intro addr hm hh
    rw [mem8 addr hh (hm 26 (by omega)), mem7 addr (fun j hj => hm _ (by omega)),
      mem6 addr (fun j hj => hm _ (by omega)), mem5 addr (fun j hj => hm _ (by omega)),
      mem4 addr (fun j hj => hm _ (by omega)), mem3 addr (fun j hj => hm _ (by omega)),
      mem2 addr (fun j hj => hm _ (by omega)), mem1 addr (fun j hj => hm _ (by omega))]
  have hH8 : ZeroUpper s8 SCRATCH_IO := ZeroUpper.of_frame hH (fun k hk => F8 _
    (fun w hw => bv64_ne_of_lt (by omega) (by omega) (by omega))
    (fun j hj => bv64_ne_of_lt (by omega) (by omega) (by omega)))
  -- leaf harden (4 calls) and reduction
  obtain ⟨s9, seg9, pc9, out9, hH9, regs9, mem9⟩ :=
    fc_leafHarden_spec oracle i hi u hu hiu _ s8 pc8 (abi_of s8 R8) ((R8 .x21 (by decide)).trans hx21) x12_8
      ((R8 .x23 (by decide)).trans hx23) ((R8 .x14 (by decide)).trans ht32)
      ((R8 .x15 (by decide)).trans ht33) ((R8 .x16 (by decide)).trans ht34)
      ((R8 .x17 (by decide)).trans ht35) out8 hH8
  have R9 : ∀ r, r ∉ [Reg.x10, .x12, .x26, .x27, .x28, .x29, .x30, .x31] → s9.getReg r = s.getReg r :=
    fun r hr => (regs9 r (lb_nm hr (by decide))).trans (R8 r hr)
  obtain ⟨s10, seg10, pc10, rb10, x20_10, regs10, mem10⟩ :=
    fc_leafReduce_spec oracle i hi u hu hiu _ s9 pc9 ((R9 .x23 (by decide)).trans hx23)
      ((R9 .x22 (by decide)).trans hx22) ((R9 .x20 (by decide)).trans hx20)
      ((R9 .x25 (by decide)).trans hx25) out9
  refine ⟨s10, ?_, pc10, ?_, x20_10, ?_, ?_, ?_⟩
  · exact (seg1.trans (seg2.trans (seg3.trans (seg4.trans (seg5.trans (seg6.trans (seg7.trans
      (seg8.trans (seg9.trans seg10))))))))).cast rfl rfl rfl
  · rw [rb10]; rfl
  · intro r hr
    exact (regs10 r (lb_nm hr (by decide))).trans (R9 r (lb_nm hr (by decide)))
  · exact ZeroUpper.of_frame hH9 (fun k hk => mem10 _ (bv64_ne_of_lt (by omega) (by omega) (by omega)))
  · intro addr hm hh h56 hl
    rw [mem10 addr (hl 3 (by decide)), mem9 addr hh h56 hl, F8 addr hm hh]

end CommitGolfCandidate
