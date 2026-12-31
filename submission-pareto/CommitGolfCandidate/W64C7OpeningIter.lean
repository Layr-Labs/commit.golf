import CommitGolfCandidate.W64C7OpeningTailFinish

/-! # `W64-C7+d14+d8` opening iteration, loop, and `nonempty_resources`

Composes:
`head_inv_post_run` (`22`, `1`) → `chain_run_c7` (`chainCycles i ≤ 279`, `chainCalls i ≤ 34`)
→ `salt4_writer75_run` (`79`, `Has240`) → `bandB_run` (`bandBCyc (bs.length % 64)`).

Exports `nonempty_resources` (`K = 128`: `cycles ≤ 153724`, `proofBytes ≤ 71544`, `calls ≤ 97 * K`).
-/
namespace CommitGolfCandidate.W64C7.OpenIter
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open TwoPermutationPrototype.GroupedOpening
open TwoPermutationPrototype.GroupedOpening.Layout2 (posAt)
open TwoPermutationPrototype.GroupedOpening.Layout2F (headRows postRows inverseQuery)
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.OpenStream
open CommitGolfCandidate.W64C7.OpenLoops
open CommitGolfCandidate.W64C7.OpenBandB
open CommitGolfCandidate.W64C7.OpenPre
open CommitGolfCandidate.W64C7.OpenRun
open CommitGolfCandidate.W64C7.OpenRunAll
open CommitGolfCandidate.W64C7.OpenTail
open CommitGolfCandidate.W64C7.OpenTailFinish

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits

/-- `chainLinks i ≤ 33`, `chainCalls i ≤ 34`, `chainCycles i ≤ 279`. -/
theorem chain_bounds (i : Index) :
    chainLinks i ≤ 33 ∧ chainCalls i ≤ 34 ∧ chainCycles i ≤ 279 := by
  have h1 : chainLinks i ≤ 33 := by unfold chainLinks; omega
  have h2 : chainCalls i ≤ 34 := by unfold chainCalls; omega
  have h3 : chainCycles i ≤ 279 := by unfold chainCycles chainSteps; omega
  exact ⟨h1, h2, h3⟩

/-- `bandBTotal` split lemma (assuming `r < 64`). -/
theorem bandBTotal_add (r a b : Nat) (hr : r < 64) :
    bandBTotal r (a + b) = bandBTotal r a + bandBTotal ((r + 334 * a) % 64) b := by
  induction a generalizing r with
  | zero => simp [bandBTotal, Nat.mod_eq_of_lt hr]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [bandBTotal]
    rw [ih ((r + 334) % 64) (Nat.mod_lt _ (by decide))]
    have hmod : ((r + 334) % 64 + 334 * a) % 64 = (r + 334 * (a + 1)) % 64 := by omega
    rw [hmod]
    omega

/-- Word equality from `memoryView` preservation. -/
private theorem getMem_of_view {u s : MachineState} {a : Word} (ha : a.toNat % 8 = 0)
    (hv : memoryView u (a.toNat / 8) = memoryView s (a.toNat / 8)) :
    u.getMem a = s.getMem a := by
  have hrep : wordAddress (a.toNat / 8) = a := by
    unfold wordAddress
    rw [show 8 * (a.toNat / 8) = a.toNat by omega]
    exact BitVec.ofNat_toNat 64 a
  change u.getMem (wordAddress (a.toNat / 8)) = s.getMem (wordAddress (a.toNat / 8)) at hv
  rwa [hrep] at hv

/-- Build a 256-bit value from its 4 aligned 64-bit words in memory. -/
private def readNode256 (s : MachineState) (base : Word) : BitVec 256 :=
  s.getMem (base + 24) ++ s.getMem (base + 16) ++ s.getMem (base + 8) ++ s.getMem base

private theorem readNode256_extract (s : MachineState) (base : Word) (k : Nat) (hk : k < 4) :
    (readNode256 s base).extractLsb' (64 * k) 64 = s.getMem (base + BitVec.ofNat 64 (8 * k)) := by
  unfold readNode256
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hb, Bool.true_and]
  interval_cases k
  · simp only [Nat.mul_zero, Nat.zero_add, BitVec.getLsbD_append, hb, decide_true, ite_true]
    change (s.getMem base).getLsbD b = (s.getMem (base + 0)).getLsbD b; simp
  · simp only [Nat.mul_one, BitVec.getLsbD_append, show ¬ 64 + b < 64 by omega, decide_false,
      Bool.false_and, Bool.or_false, show 64 + b - 64 = b by omega, hb, decide_true, ite_true]
    simp
  · simp only [BitVec.getLsbD_append, show ¬ 64 * 2 + b < 64 by omega,
      show ¬ 64 * 2 + b - 64 < 64 by omega, decide_false, ite_false,
      show 64 * 2 + b - 64 - 64 = b by omega, hb, decide_true, ite_true]
    rfl
  · simp only [BitVec.getLsbD_append, show ¬ 64 * 3 + b < 64 by omega,
      show ¬ 64 * 3 + b - 64 < 64 by omega, show ¬ 64 * 3 + b - 64 - 64 < 64 by omega,
      decide_false, ite_false, show 64 * 3 + b - 64 - 64 - 64 = b by omega, hb, decide_true, ite_true]
    rfl

/-- Build a 128-bit salt from its 2 aligned 64-bit words at `readAt i`. -/
private def readSalt128 (s : MachineState) (base : Word) : BitVec 128 :=
  s.getMem (base + 8) ++ s.getMem base

private theorem readSalt128_extract (s : MachineState) (base : Word) (k : Nat) (hk : k < 2) :
    (readSalt128 s base).extractLsb' (64 * k) 64 = s.getMem (base + BitVec.ofNat 64 (8 * k)) := by
  unfold readSalt128
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hb, Bool.true_and]
  interval_cases k
  · simp only [Nat.mul_zero, Nat.zero_add, BitVec.getLsbD_append, hb, decide_true, ite_true]
    change (s.getMem base).getLsbD b = (s.getMem (base + 0)).getLsbD b; simp
  · simp only [Nat.mul_one, BitVec.getLsbD_append, show ¬ 64 + b < 64 by omega, decide_false,
      ite_false, show 64 + b - 64 = b by omega, hb, decide_true, ite_true]
    rfl

/-- Loop invariant for `c7_iter_run` / `c7_loop_run` (omits `low_mem` on `1024`, which is only the
    chain counter and is never read by `c7_tail_run`). -/
structure IterInv (p : Positions) (heap : Nat → BitVec 256) (s0 : MachineState)
    (ord : Nat) (bs : List Bool) (s : MachineState) : Prop where
  le : ord ≤ p.card
  card_le : p.card ≤ 16777216
  pc : s.pc = (if ord < p.card then wordPC 4100 else wordPC 4620)
  x25 : s.getReg .x25 = 4294971424
  x9 : s.getReg .x9 = 4294967328
  x26 : s.getReg .x26 = 4096
  x23 : s.getReg .x23 = 1
  x15 : s.getReg .x15 = BitVec.ofNat 64 proofBaseC7
  x21 : s.getReg .x21 = BitVec.ofNat 64 (proofBaseC7 + 488 * ord)
  x8 : s.getReg .x8 = indexAt ord
  x17 : s.getReg .x17 = indexAt p.card
  x19 : s.getReg .x19 = 2097284
  x24 : s.getReg .x24 = BitVec.ofNat 64 groupSlots
  x2 : s.getReg .x2 = BitVec.ofNat 64 tableBase
  x5 : s.getReg .x5 = 0
  x11 : s.getReg .x11 = 200
  table : TableAt s
  buf : BitBuf s (proofBaseC7 + 488 * p.card) bs
  bs_len : bs.length = 334 * ord
  indices : ∀ j, j < p.card → s.getMem (indexAt j) = BitVec.ofNat 64 (posAt p j).val
  marks : ∀ j, j < 256 →
    s.getByte (BitVec.ofNat 64 (4096 + 256 + j)) =
      if markOf ((p.sort (· ≤ ·)).take ord) (256 + j) then 1 else 0
  heap_words : ∀ n, 1 ≤ n → n < 4194304 → ∀ k < 4,
    s.getMem (BitVec.ofNat 64 (4294971424 + 32 * n + 8 * k)) = (heap n).extractLsb' (64 * k) 64

def IterInv.ofLoopInv {p heap s0 ord bs s} (h : LoopInv p heap s0 ord bs s) :
    IterInv p heap s0 ord bs s :=
  ⟨h.le, h.card_le, h.pc, h.x25, h.x9, h.x26, h.x23, h.x15, h.x21, h.x8, h.x17, h.x19, h.x24,
   h.x2, h.x5, h.x11, h.table, h.buf, h.bs_len, h.indices, h.marks, h.heap_words⟩

def IterInv.toLoopInvSelf {p heap s0 ord bs s} (h : IterInv p heap s0 ord bs s) :
    LoopInv p heap s ord bs s :=
  ⟨h.le, h.card_le, h.pc, h.x25, h.x9, h.x26, h.x23, h.x15, h.x21, h.x8, h.x17, h.x19, h.x24,
   h.x2, h.x5, h.x11, h.table, h.buf, h.bs_len, h.indices, h.marks, h.heap_words,
   fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Direct `or_table` for `c7_head_run` (`(i <<< 4) ||| tableBase = wordAddress (tableWord (i % 4096))`). -/
private theorem c7_or_table (i : Index) :
    (BitVec.ofNat 64 i.val <<< (4 : Nat)) ||| BitVec.ofNat 64 tableBase =
      wordAddress (tableWord (i.val % 4096)) := by
  have hi : i.val < 16777216 := i.isLt
  have hmod : i.val % 4096 < 4096 := Nat.mod_lt _ (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      wordAddress, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : tableBase < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : i.val * 2 ^ 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold tableWord; omega : 8 * tableWord (i.val % 4096) < 2 ^ 64)]
  have eT : (tableBase : Nat) = 2 ^ 16 * (2 ^ 20 - 1) + 0 := by decide
  have eW : 8 * tableWord (i.val % 4096) = 2 ^ 16 * (2 ^ 20 - 1) + 16 * (i.val % 4096) := by
    unfold tableWord; omega
  have eN : i.val * 2 ^ 4 = 2 ^ 16 * (i.val / 4096) + 16 * (i.val % 4096) := by omega
  have hq : i.val / 4096 < 2 ^ 12 := by omega
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_or, eN, eT, eW,
      Nat.testBit_two_pow_mul_add _ (by omega : 16 * (i.val % 4096) < 2 ^ 16),
      Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2 ^ 16),
      Nat.testBit_two_pow_mul_add _ (by omega : 16 * (i.val % 4096) < 2 ^ 16)]
  by_cases hj : j < 16
  · simp [hj]
  · simp only [hj, ite_false, Nat.testBit_two_pow_sub_one]
    by_cases hk : j - 16 < 20
    · simp [hk]
    · have z : (i.val / 4096).testBit (j - 16) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hk, z]

/-- Straight-line properties of `headRows 0` on any `IterInv` state `s` (`ord < p.card`). -/
private theorem c7_head_post (s : MachineState) (i : Index) (ord : Nat)
    (hpc : s.pc = wordPC 4100) (h8 : s.getReg .x8 = indexAt ord)
    (hloaded : s.getMem (indexAt ord) = BitVec.ofNat 64 i.val)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 groupSlots)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 tableBase)
    (htab : TableAt s) :
    let a11 := walkRows s (headRows 0)
    a11.pc = address 4111 ∧ a11.mem = s.mem ∧
    a11.getReg .x18 = wordAddress (nodeWordOf (i.val / 4 ^^^ 1)) ∧
    a11.getReg .x6 = BitVec.ofNat 64 i.val ∧
    a11.getReg .x3 = BitVec.ofNat 64 i.val <<< (8 : Nat) ∧
    a11.getReg .x30 = wordAddress (tableWord (i.val % 4096)) ∧
    (∀ k, k ≠ .x6 → k ≠ .x7 → k ≠ .x10 → k ≠ .x12 → k ≠ .x13 → k ≠ .x28 → k ≠ .x30 → k ≠ .x18 → k ≠ .x3 →
      a11.getReg k = s.getReg k) := by
  have hi : i.val < 16777216 := i.isLt
  have hmod : i.val % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have hld : s.getMem (s.getReg .x8 + signExtend12 0) = BitVec.ofNat 64 i.val := by
    rw [h8, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]; exact hloaded
  have h30_eq : (BitVec.ofNat 64 i.val <<< (4 : Nat)) ||| s.getReg .x2 =
      wordAddress (tableWord (i.val % 4096)) := by rw [h2]; exact c7_or_table i
  have h7_eq : (BitVec.ofNat 64 i.val <<< (8 : Nat)) + s.getReg .x24 =
      BitVec.ofNat 64 (groupSlots + 256 * i.val) := by
    rw [h24]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hg : groupSlots = 4294971424 + 536870912 := rfl
    rw [hg]; omega
  have hhe := entry_half s (i.val % 4096) hmod htab
  have hG := GroupedOpening.node_offset i
  obtain ⟨u1, hu1⟩ : ∃ x, x = execInstrBr s (.LD .x6 .x8 0) := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ x, x = execInstrBr u1 (.SLLI .x3 .x6 8) := ⟨_, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ x, x = execInstrBr u2 (.SLLI .x30 .x6 4) := ⟨_, rfl⟩
  obtain ⟨u4, hu4⟩ : ∃ x, x = execInstrBr u3 (.OR .x30 .x30 .x2) := ⟨_, rfl⟩
  obtain ⟨u5, hu5⟩ : ∃ x, x = execInstrBr u4 (.ADD .x7 .x3 .x24) := ⟨_, rfl⟩
  obtain ⟨u6, hu6⟩ : ∃ x, x = execInstrBr u5 (.ADDI .x12 .x21 0) := ⟨_, rfl⟩
  obtain ⟨u7, hu7⟩ : ∃ x, x = execInstrBr u6 (.LH .x10 .x30 4) := ⟨_, rfl⟩
  obtain ⟨u8, hu8⟩ : ∃ x, x = execInstrBr u7 (.ADD .x10 .x10 .x7) := ⟨_, rfl⟩
  obtain ⟨u9, hu9⟩ : ∃ x, x = execInstrBr u8 (.LH .x18 .x30 6) := ⟨_, rfl⟩
  obtain ⟨u10, hu10⟩ : ∃ x, x = execInstrBr u9 (.ADD .x18 .x18 .x7) := ⟨_, rfl⟩
  obtain ⟨u11, hu11⟩ : ∃ x, x = execInstrBr u10 (.ADDI .x13 .x0 2) := ⟨_, rfl⟩
  have hm1 : u1.mem = s.mem := by rw [hu1]; rfl
  have hm2 : u2.mem = s.mem := by rw [hu2]; exact hm1
  have hm3 : u3.mem = s.mem := by rw [hu3]; exact hm2
  have hm4 : u4.mem = s.mem := by rw [hu4]; exact hm3
  have hm5 : u5.mem = s.mem := by rw [hu5]; exact hm4
  have hm6 : u6.mem = s.mem := by rw [hu6]; exact hm5
  have hm7 : u7.mem = s.mem := by rw [hu7]; exact hm6
  have hm8 : u8.mem = s.mem := by rw [hu8]; exact hm7
  have hm9 : u9.mem = s.mem := by rw [hu9]; exact hm8
  have hm10 : u10.mem = s.mem := by rw [hu10]; exact hm9
  have hm11 : u11.mem = s.mem := by rw [hu11]; exact hm10
  have p1 : u1.pc = address 4101 := by rw [hu1]; simp only [execInstrBr, pc_setPC, hpc, wordPC, address]; rfl
  have p2 : u2.pc = address 4102 := by rw [hu2]; simp only [execInstrBr, pc_setPC, p1, address]; rfl
  have p3 : u3.pc = address 4103 := by rw [hu3]; simp only [execInstrBr, pc_setPC, p2, address]; rfl
  have p4 : u4.pc = address 4104 := by rw [hu4]; simp only [execInstrBr, pc_setPC, p3, address]; rfl
  have p5 : u5.pc = address 4105 := by rw [hu5]; simp only [execInstrBr, pc_setPC, p4, address]; rfl
  have p6 : u6.pc = address 4106 := by rw [hu6]; simp only [execInstrBr, pc_setPC, p5, address]; rfl
  have p7 : u7.pc = address 4107 := by rw [hu7]; simp only [execInstrBr, pc_setPC, p6, address]; rfl
  have p8 : u8.pc = address 4108 := by rw [hu8]; simp only [execInstrBr, pc_setPC, p7, address]; rfl
  have p9 : u9.pc = address 4109 := by rw [hu9]; simp only [execInstrBr, pc_setPC, p8, address]; rfl
  have p10 : u10.pc = address 4110 := by rw [hu10]; simp only [execInstrBr, pc_setPC, p9, address]; rfl
  have p11 : u11.pc = address 4111 := by rw [hu11]; simp only [execInstrBr, pc_setPC, p10, address]; rfl
  have kr1 (q : Reg) (hq : q ≠ .x6) : u1.getReg q = s.getReg q := by
    rw [hu1]; simp [execInstrBr, getReg_setReg_any, hq]
  have kr2 (q : Reg) (hq : q ≠ .x3) : u2.getReg q = u1.getReg q := by
    rw [hu2]; simp [execInstrBr, getReg_setReg_any, hq]
  have kr3 (q : Reg) (hq : q ≠ .x30) : u3.getReg q = u2.getReg q := by
    rw [hu3]; simp [execInstrBr, getReg_setReg_any, hq]
  have kr4 (q : Reg) (hq : q ≠ .x30) : u4.getReg q = u3.getReg q := by
    rw [hu4]; simp [execInstrBr, getReg_setReg_any, hq]
  have kr5 (q : Reg) (hq : q ≠ .x7) : u5.getReg q = u4.getReg q := by
    rw [hu5]; simp [execInstrBr, getReg_setReg_any, hq]
  have kr6 (q : Reg) (hq : q ≠ .x12) : u6.getReg q = u5.getReg q := by
    rw [hu6]; simp [execInstrBr, getReg_setReg_any, hq]
  have kr7 (q : Reg) (hq : q ≠ .x10) : u7.getReg q = u6.getReg q := by
    rw [hu7]; simp [execInstrBr, getReg_setReg_any, hq]
  have kr8 (q : Reg) (hq : q ≠ .x10) : u8.getReg q = u7.getReg q := by
    rw [hu8]; simp [execInstrBr, getReg_setReg_any, hq]
  have kr9 (q : Reg) (hq : q ≠ .x18) : u9.getReg q = u8.getReg q := by
    rw [hu9]; simp [execInstrBr, getReg_setReg_any, hq]
  have kr10 (q : Reg) (hq : q ≠ .x18) : u10.getReg q = u9.getReg q := by
    rw [hu10]; simp [execInstrBr, getReg_setReg_any, hq]
  have kr11 (q : Reg) (hq : q ≠ .x13) : u11.getReg q = u10.getReg q := by
    rw [hu11]; simp [execInstrBr, getReg_setReg_any, hq]
  have r1_6 : u1.getReg .x6 = BitVec.ofNat 64 i.val := by
    rw [hu1]; simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any]; exact hld
  have r2_3 : u2.getReg .x3 = BitVec.ofNat 64 i.val <<< (8 : Nat) := by
    rw [hu2]; simp [execInstrBr, getReg_setReg_any, r1_6]
  have r2_6 : u2.getReg .x6 = BitVec.ofNat 64 i.val := (kr2 .x6 (by decide)).trans r1_6
  have r3_30 : u3.getReg .x30 = BitVec.ofNat 64 i.val <<< (4 : Nat) := by
    rw [hu3]; simp [execInstrBr, getReg_setReg_any, r2_6]
  have r3_2 : u3.getReg .x2 = s.getReg .x2 :=
    (kr3 .x2 (by decide)).trans ((kr2 .x2 (by decide)).trans (kr1 .x2 (by decide)))
  have r4_30 : u4.getReg .x30 = wordAddress (tableWord (i.val % 4096)) := by
    rw [hu4]; simp [execInstrBr, getReg_setReg_any, r3_30, r3_2, h30_eq]
  have r4_3 : u4.getReg .x3 = BitVec.ofNat 64 i.val <<< (8 : Nat) :=
    (kr4 .x3 (by decide)).trans ((kr3 .x3 (by decide)).trans r2_3)
  have r4_24 : u4.getReg .x24 = s.getReg .x24 :=
    (kr4 .x24 (by decide)).trans ((kr3 .x24 (by decide)).trans ((kr2 .x24 (by decide)).trans (kr1 .x24 (by decide))))
  have r5_7 : u5.getReg .x7 = BitVec.ofNat 64 (groupSlots + 256 * i.val) := by
    rw [hu5]; simp [execInstrBr, getReg_setReg_any, r4_3, r4_24, h7_eq]
  have r8_30 : u8.getReg .x30 = wordAddress (tableWord (i.val % 4096)) :=
    (kr8 .x30 (by decide)).trans ((kr7 .x30 (by decide)).trans ((kr6 .x30 (by decide)).trans ((kr5 .x30 (by decide)).trans r4_30)))
  have r9_7 : u9.getReg .x7 = BitVec.ofNat 64 (groupSlots + 256 * i.val) :=
    (kr9 .x7 (by decide)).trans ((kr8 .x7 (by decide)).trans ((kr7 .x7 (by decide)).trans ((kr6 .x7 (by decide)).trans r5_7)))
  have r9_18 : u9.getReg .x18 =
      (s.getHalfword (wordAddress (tableWord (i.val % 4096)) + signExtend12 6)).signExtend 64 := by
    have hhm : u8.getHalfword (wordAddress (tableWord (i.val % 4096)) + signExtend12 6) =
        s.getHalfword (wordAddress (tableWord (i.val % 4096)) + signExtend12 6) := by
      unfold MachineState.getHalfword MachineState.getMem; rw [hm8]
    rw [hu9]; simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, r8_30, ne_eq, reduceCtorEq, not_false_eq_true, ite_true]
    exact congrArg (BitVec.signExtend 64) hhm
  have r10_18 : u10.getReg .x18 = wordAddress (nodeWordOf (i.val / 4 ^^^ 1)) := by
    rw [hu10]; simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, r9_18, r9_7, ne_eq, reduceCtorEq, not_false_eq_true, ite_true]
    rw [show signExtend12 (6 : BitVec 12) = signExtend12 6#12 from rfl, hhe.2]; exact hG
  have hw : walkRows s (headRows 0) = u11 := by
    simp only [walkRows, headRows, List.foldl_cons, List.foldl_nil]
    rw [← hu1, ← hu2, ← hu3, ← hu4, ← hu5, ← hu6, ← hu7, ← hu8, ← hu9, ← hu10, ← hu11]
  rw [hw]
  refine ⟨p11, hm11,
    (kr11 .x18 (by decide)).trans r10_18,
    (kr11 .x6 (by decide)).trans ((kr10 .x6 (by decide)).trans ((kr9 .x6 (by decide)).trans ((kr8 .x6 (by decide)).trans ((kr7 .x6 (by decide)).trans ((kr6 .x6 (by decide)).trans ((kr5 .x6 (by decide)).trans ((kr4 .x6 (by decide)).trans ((kr3 .x6 (by decide)).trans r2_6)))))))),
    (kr11 .x3 (by decide)).trans ((kr10 .x3 (by decide)).trans ((kr9 .x3 (by decide)).trans ((kr8 .x3 (by decide)).trans ((kr7 .x3 (by decide)).trans ((kr6 .x3 (by decide)).trans ((kr5 .x3 (by decide)).trans r4_3)))))),
    (kr11 .x30 (by decide)).trans ((kr10 .x30 (by decide)).trans ((kr9 .x30 (by decide)).trans r8_30)),
    fun k h6 h7 h10 h12 h13 _ h30 h18 h3 =>
      (kr11 k h13).trans ((kr10 k h18).trans ((kr9 k h18).trans ((kr8 k h10).trans ((kr7 k h10).trans
        ((kr6 k h12).trans ((kr5 k h7).trans ((kr4 k h30).trans ((kr3 k h30).trans ((kr2 k h3).trans (kr1 k h6))))))))))⟩

private theorem writeBits_getMem_outside (s : MachineState) (recBase : Nat) (y : BitVec 1600)
    (hrec_al : recBase % 8 = 0) (hrec_hi : recBase + 200 ≤ MEMORY_BYTES)
    (a : Word) (hout : a.toNat < recBase ∨ recBase + 200 ≤ a.toNat) (ha : a.toNat % 8 = 0) :
    (writeBits s (BitVec.ofNat 64 recBase) y).getMem a = s.getMem a := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := by unfold MEMORY_BYTES; decide
  have hword := write_bits_read_outside s y recBase a.toNat 8
    (by omega) (by omega) (by omega)
  have h1 := GroupedOpening.word_at (writeBits s (BitVec.ofNat 64 recBase) y) a.toNat ha
  have h2 := GroupedOpening.word_at s a.toNat ha
  have hrep : BitVec.ofNat 64 a.toNat = a := BitVec.ofNat_toNat 64 a
  rw [hrep] at h1 h2
  exact h1.symm.trans (hword.trans h2)

/-- One `c7` loop iteration: `4100` → (`4100` if `ord+1 < K` else `4620`). -/
private theorem tableWord_addr_toNat (e k : Nat) (he : e < 4096) (hk : k < 2) :
    (wordAddress (tableWord e + k)).toNat = 8 * (tableWord e + k) := by
  unfold wordAddress
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold tableWord; omega)]

private theorem tableWord_addr_bounds (e k : Nat) (he : e < 4096) (hk : k < 2) :
    (wordAddress (tableWord e + k)).toNat % 8 = 0 ∧
    68719411200 ≤ (wordAddress (tableWord e + k)).toNat := by
  rw [tableWord_addr_toNat e k he hk]
  exact ⟨Nat.mul_mod_right 8 _, by unfold tableWord; omega⟩

/-- Unsigned halfword `tabM e = 32 * (e % 4)` at entry byte offset `+12` (`dword 1`, halfword `2`). -/
private theorem entry_tabM (s : MachineState) (e : Nat) (he : e < 4096) (tab : TableAt s) :
    s.getHalfword (wordAddress (tableWord e) + signExtend12 12) = BitVec.ofNat 16 (32 * (e % 4)) := by
  have fit : 8 * (tableWord e + 1) + 8 ≤ 2 ^ 64 := by unfold tableWord; omega
  have w1 := tab e he 1 (by decide)
  have haddr : wordAddress (tableWord e) + signExtend12 12 =
      BitVec.ofNat 64 (8 * (tableWord e + 1) + 2 * 2) := by
    rw [show signExtend12 (12 : BitVec 12) = BitVec.ofNat 64 12 by decide]
    unfold wordAddress; rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  rw [haddr, table_half s (tableWord e + 1) 2 fit (by decide)]
  change (memoryView s (tableWord e + 1) >>> (2 * 16)).setWidth 16 = _
  rw [w1]
  have hd : tabEntry e 1 = tabD e + 4294967296 * tabM e := by simp [tabEntry]
  have hdl : tabD e < 2 ^ 32 := tab_d_lt e
  have hml : tabM e < 65536 := tab_m_lt e
  rw [hd]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have hlt1 : tabD e + 4294967296 * tabM e < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.shiftRight_eq_div_pow]
  unfold tabM at *; omega

private theorem charge_three (z : Execution) (a1 a2 c d e f : Nat) :
    ((z.charge (a1 + a2) 0).charge c d).charge e f = z.charge (e + c + a1 + a2) (f + d) := by
  cases z with | mk ex st cyc cl =>
    dsimp only [Execution.charge]
    exact congrArg₂ (Execution.mk ex st) (by omega) (by omega)

theorem c7_iter_run (p : Positions) (heap : Nat → BitVec 256) (s0 s : MachineState)
    (ord : Nat) (hord : ord < p.card) (bs : List Bool)
    (h240 : Has240 heap (p.sort (· ≤ ·)))
    (inv : IterInv p heap s0 ord bs s) (fuel : Nat) :
    let i := posAt p ord
    let stepCyc := 22 + chainCycles i + 79 + bandBCyc (bs.length % 64)
    let stepCalls := 1 + chainCalls i
    ∃ tr : OracleComp World MachineState,
      execute img (15 + chainSteps i + 79 + bandBCyc (bs.length % 64) + fuel) s true =
        (do let t ← tr
            let z ← execute img fuel t true
            return z.charge stepCyc stepCalls) ∧
      (∀ t ∈ support tr, IterInv p heap s0 (ord + 1) (bs ++ bandBTailsBits heap i) t) := by
  have hK : p.card ≤ 16777216 := inv.card_le
  have hord128 : ord < 16777216 := by omega
  let i := posAt p ord
  let recBase := proofBaseC7 + 488 * ord
  let outBase := proofBaseC7 + 488 * p.card
  have hMB : MEMORY_BYTES = 2 ^ 36 := by unfold MEMORY_BYTES; decide
  have hrec_al : recBase % 8 = 0 := by dsimp only [recBase]; unfold proofBaseC7; omega
  have hrec_lo : 13824430176 ≤ recBase := by dsimp only [recBase]; unfold proofBaseC7; omega
  have hrec_hi : recBase + 488 ≤ outBase := by dsimp only [recBase, outBase]; omega
  have hrec_hi_tab : recBase + 296 ≤ 68719411200 := by dsimp only [recBase]; unfold proofBaseC7; omega
  have hrec_hi_mem : recBase + 200 ≤ MEMORY_BYTES := by dsimp only [recBase]; unfold proofBaseC7; omega
  have hpc0 : s.pc = wordPC 4100 := by simpa [hord] using inv.pc
  have hloaded : s.getMem (indexAt ord) = BitVec.ofNat 64 i.val := inv.indices ord hord
  have hfit_bb : proofBaseC7 + 488 * p.card + 8 * ((bs.length + 334 + 63) / 64) + 64 ≤ MEMORY_BYTES := by
    have := inv.bs_len; unfold proofBaseC7; omega
  have hi_mem : i ∈ p.sort (· ≤ ·) := by
    have : i = (p.sort (· ≤ ·))[ord]'(by rw [Finset.length_sort]; exact hord) := by
      simp [i, posAt, hord, Opening.sortedIndex]
    rw [this]; exact List.getElem_mem _
  have h240_i : ∀ l, 2 ≤ l → l ≤ 5 →
      (heap (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' 192 64 =
        (0 : BitVec 16) ++ (heap (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' 192 48 :=
    fun l hl2 hl5 => h240 i hi_mem l hl2 hl5
  have hord_eq : (p.sort (· ≤ ·))[ord]'(by rw [Finset.length_sort]; exact hord) = i := by
    simp [i, posAt, hord, Opening.sortedIndex]
  have hhead_info := c7_head_post s i ord hpc0 inv.x8 hloaded inv.x24 inv.x2 inv.table
  have hhead := head_inv_post_run s i ord recBase hord128 hrec_al hrec_hi_mem hpc0
    inv.x8 hloaded inv.x21 inv.x24 inv.x2 inv.x5 inv.x11 inv.table
    (chainSteps i + 79 + bandBCyc (bs.length % 64) + fuel)
  have hchain_and_rest_gen (y : BitVec 1600) (a11 c h : MachineState)
      (ha11 : a11 = walkRows s (headRows 0))
      (hc : c = writeBits a11 (BitVec.ofNat 64 recBase) y)
      (hh : h = walkRows c (postRows 0)) :
      execute img (chainSteps i + 79 + bandBCyc (bs.length % 64) + fuel) h true =
        (do let u ← chainTrace h i 0
            let z ← execute img (79 + bandBCyc (bs.length % 64) + fuel) u true
            return z.charge (chainCycles i) (chainCalls i)) ∧
      (∀ u ∈ support (chainTrace h i 0),
        ∃ t : MachineState,
          execute img (79 + bandBCyc (bs.length % 64) + fuel) u true =
            (do let z ← execute img fuel t true
                return z.charge (79 + bandBCyc (bs.length % 64)) 0) ∧
          IterInv p heap s0 (ord + 1) (bs ++ bandBTailsBits heap i) t) := by
    have ha11_info : a11.pc = address 4111 ∧ a11.mem = s.mem ∧
        a11.getReg .x18 = wordAddress (nodeWordOf (i.val / 4 ^^^ 1)) ∧
        a11.getReg .x6 = BitVec.ofNat 64 i.val ∧
        a11.getReg .x3 = BitVec.ofNat 64 i.val <<< (8 : Nat) ∧
        a11.getReg .x30 = wordAddress (tableWord (i.val % 4096)) ∧
        (∀ k, k ≠ .x6 → k ≠ .x7 → k ≠ .x10 → k ≠ .x12 → k ≠ .x13 → k ≠ .x28 → k ≠ .x30 → k ≠ .x18 → k ≠ .x3 →
          a11.getReg k = s.getReg k) := by rw [ha11]; exact hhead_info
    obtain ⟨a11pc, a11mem, a11_18, a11_6, a11_3, a11_30, a11keep⟩ := ha11_info
    have hc_mem_out (a : Word) (hout : a.toNat < recBase ∨ recBase + 200 ≤ a.toNat) (ha : a.toNat % 8 = 0) :
        c.getMem a = s.getMem a := by
      rw [hc, writeBits_getMem_outside a11 recBase y hrec_al hrec_hi_mem a hout ha]
      change a11.mem a = s.mem a; rw [a11mem]
    have hc_pc : c.pc = address (4112 + 272 * 0) := by
      rw [hc, write_pc, a11pc]; rfl
    have hpost_res := Layout2F.post_run c 0 (by decide) hc_pc
    rw [← hh] at hpost_res
    obtain ⟨_, hpc_h, hx10_h, hx12_h, hx13_h, hkeep_h, hmem_h⟩ := hpost_res
    have hreg_h (q : Reg) (h10 : q ≠ .x10) (h12 : q ≠ .x12) (h13 : q ≠ .x13) :
        h.getReg q = a11.getReg q := (hkeep_h q h10 h12 h13).trans (by rw [hc]; exact writeBits_register a11 _ y q)
    have hmem_h_out (a : Word) (hout : a.toNat < recBase ∨ recBase + 200 ≤ a.toNat) (ha : a.toNat % 8 = 0) :
        h.getMem a = s.getMem a := by
      change h.mem a = s.mem a; rw [hmem_h]; exact hc_mem_out a hout ha
    have htab_h : TableAt h := by
      intro e he k hk
      have hb := tableWord_addr_bounds e k he hk
      apply Eq.trans _ (inv.table e he k hk)
      exact hmem_h_out _ (Or.inr (by omega)) hb.1
    have hent : ChainEntry h i 0 :=
      ⟨by decide, by simpa using hpc_h, hx10_h, hx12_h,
       (hreg_h .x5 (by decide) (by decide) (by decide)).trans ((a11keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x5),
       (hreg_h .x11 (by decide) (by decide) (by decide)).trans ((a11keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x11),
       hx13_h,
       (hreg_h .x6 (by decide) (by decide) (by decide)).trans a11_6,
       (hreg_h .x3 (by decide) (by decide) (by decide)).trans a11_3,
       (hreg_h .x30 (by decide) (by decide) (by decide)).trans a11_30,
       htab_h⟩
    constructor
    · rw [show chainSteps i + 79 + bandBCyc (bs.length % 64) + fuel = chainSteps i + (79 + bandBCyc (bs.length % 64) + fuel) by omega]
      exact chain_run_c7 h i hent (79 + bandBCyc (bs.length % 64) + fuel)
    · intro u hu
      obtain ⟨upc, u28, u30, ukeep, uview⟩ := chain_post h i 0 hent u hu
      have u28_r : u.getReg .x28 = readAt i := u28.trans (Layout2F.tab_s_read i)
      have u_reg_s (q : Reg) (hq3 : q ≠ .x3) (hq6 : q ≠ .x6) (hq7 : q ≠ .x7) (hq10 : q ≠ .x10)
          (hq12 : q ≠ .x12) (hq13 : q ≠ .x13) (hq18 : q ≠ .x18) (hq28 : q ≠ .x28)
          (hq30 : q ≠ .x30) (hq31 : q ≠ .x31) : u.getReg q = s.getReg q :=
        (ukeep q hq3 hq7 hq10 hq28 hq30 hq31).trans
          ((hreg_h q hq10 hq12 hq13).trans
            (a11keep q hq6 hq7 hq10 hq12 hq13 hq28 hq30 hq18 hq3))
      have u_mem_s (a : Word) (ha : a.toNat % 8 = 0) (ha_hi : a.toNat < 2 ^ 36)
          (hlo_ch : a.toNat ≠ 1024) (hout_ch : a.toNat < 1536 ∨ 1736 ≤ a.toNat)
          (hout_rec : a.toNat < recBase ∨ recBase + 200 ≤ a.toNat) : u.getMem a = s.getMem a := by
        have hv := uview (a.toNat / 8) (by omega) (by omega)
          (by rcases hout_ch with h1 | h2 <;> omega)
        exact (getMem_of_view ha hv).trans (hmem_h_out a hout_rec ha)
      let l0_idx := 4194304 + (i.val / 4 ^^^ 1)
      let l0_addr := wordAddress (nodeWordOf (i.val / 4 ^^^ 1))
      let heap' : Nat → BitVec 256 := fun n => if n = l0_idx then readNode256 u l0_addr else heap n
      let salt' : BitVec 128 := readSalt128 u (readAt i)
      have hheap_lt (n : Nat) (hn : n < 4194304) : heap' n = heap n := by
        dsimp only [heap']; exact ite_eq_right (by dsimp only [l0_idx]; omega)
      have h240_i' : ∀ l, 2 ≤ l → l ≤ 5 →
          (heap' (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' 192 64 =
            (0 : BitVec 16) ++ (heap' (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' 192 48 := by
        intro l hl2 hl5
        have hlt : ((4194304 + i.val / 4) / 2 ^ l) ^^^ 1 < 4194304 := by
          have hi' : i.val < 16777216 := i.isLt
          have hc : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
          rcases hc with rfl | rfl | rfl | rfl <;> (rw [nat_xor_one]; split <;> omega)
        rw [hheap_lt _ hlt]; exact h240_i l hl2 hl5
      have htab_u : TableAt u := by
        intro e he k hk
        have hb := tableWord_addr_bounds e k he hk
        apply Eq.trans _ (inv.table e he k hk)
        have hhi : (wordAddress (tableWord e + k)).toNat < 2 ^ 36 := by rw [tableWord_addr_toNat e k he hk]; unfold tableWord; omega
        exact u_mem_s _ hb.1 hhi (by omega) (Or.inr (by omega)) (Or.inr (by omega))
      have htab_m : u.getHalfword (wordAddress (tableWord (i.val % 4096)) + signExtend12 12) =
          BitVec.ofNat 16 (32 * (i.val % 4)) := by
        have hm := entry_tabM u (i.val % 4096) (Nat.mod_lt _ (by decide)) htab_u
        rwa [show (i.val % 4096) % 4 = i.val % 4 by omega] at hm
      obtain ⟨v, hrun_sw, hpc_v, hx6_v, _, _, _, _, _, _, hmem_v, hreg_v⟩ :=
        salt4_writer75_run u i recBase hrec_al hrec_lo hrec_hi_tab heap' salt'
          (by simpa [address, wordPC] using upc)
          ((ukeep .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hreg_h .x6 (by decide) (by decide) (by decide)).trans a11_6))
          (u_reg_s .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans inv.x9)
          (u_reg_s .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans inv.x19)
          (u_reg_s .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans inv.x21)
          u28_r u30
          ((ukeep .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hreg_h .x18 (by decide) (by decide) (by decide)).trans a11_18))
          (fun k hk => (readSalt128_extract u (readAt i) k hk).symm)
          (fun k hk => by
            dsimp only [heap']; rw [ite_eq_left rfl]
            exact (readNode256_extract u l0_addr k hk).symm)
          htab_m
          (fun l hl1 hl5 k hk => by
            have hi' : i.val < 16777216 := i.isLt
            have hlt : ((4194304 + i.val / 4) / 2 ^ l) ^^^ 1 < 4194304 := by
              have hc : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
              rcases hc with rfl | rfl | rfl | rfl | rfl <;> (rw [nat_xor_one]; split <;> omega)
            have hpos_n : 1 ≤ ((4194304 + i.val / 4) / 2 ^ l) ^^^ 1 := by
              have hc : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
              rcases hc with rfl | rfl | rfl | rfl | rfl <;> (rw [nat_xor_one]; split <;> omega)
            rw [hheap_lt _ hlt]
            have ha_eq : (BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 8 * k)).toNat =
                4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 8 * k := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rw [u_mem_s _ (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))]
            exact inv.heap_words _ hpos_n hlt k hk)
          h240_i' (bandBCyc (bs.length % 64) + fuel)
      have hbuf_v : BitBuf v outBase bs := by
        refine ⟨inv.buf.aligned, inv.buf.fit,
          (hreg_v .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((u_reg_s .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.buf.x20),
          (hreg_v .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((u_reg_s .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.buf.x1),
          (hreg_v .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((u_reg_s .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.buf.x4),
          fun k hk => by
            have ha_lt : outBase + 8 * k < 2 ^ 64 := by
              have := inv.bs_len; dsimp only [outBase]; unfold proofBaseC7; omega
            rw [hmem_v _ (Or.inr (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]; omega))),
                u_mem_s _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]; dsimp only [outBase]; unfold proofBaseC7; omega)
                  (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]; have := inv.bs_len; dsimp only [outBase]; unfold proofBaseC7; omega)
                  (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]; dsimp only [outBase]; unfold proofBaseC7; omega)
                  (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]; dsimp only [outBase]; unfold proofBaseC7; omega))
                  (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]; omega))]
            exact inv.buf.mem k hk⟩
      have hheap_v : ∀ j < 8, ∀ k < 4,
          v.getMem (BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ (6 + j)) ^^^ 1) + 8 * k)) =
            (heap (((4194304 + i.val / 4) / 2 ^ (6 + j)) ^^^ 1)).extractLsb' (64 * k) 64 := by
        intro j hj k hk
        have hi' : i.val < 16777216 := i.isLt
        have hbn : 1 ≤ ((4194304 + i.val / 4) / 2 ^ (6 + j)) ^^^ 1 ∧
            ((4194304 + i.val / 4) / 2 ^ (6 + j)) ^^^ 1 < 4194304 := by
          interval_cases j <;> (rw [nat_xor_one]; split <;> omega)
        have ha_eq : (BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ (6 + j)) ^^^ 1) + 8 * k)).toNat =
            4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ (6 + j)) ^^^ 1) + 8 * k := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hmem_v _ (Or.inl (by rw [ha_eq]; dsimp only [recBase]; unfold proofBaseC7; omega)),
            u_mem_s _ (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by rw [ha_eq]; dsimp only [recBase]; unfold proofBaseC7; omega))]
        exact inv.heap_words _ hbn.1 hbn.2 k hk
      have hreg_v_s (q : Reg) (hq1 : q ≠ .x1) (hq3 : q ≠ .x3) (hq4 : q ≠ .x4) (hq6 : q ≠ .x6)
          (hq7 : q ≠ .x7) (hq10 : q ≠ .x10) (hq12 : q ≠ .x12) (hq13 : q ≠ .x13) (hq18 : q ≠ .x18)
          (hq20 : q ≠ .x20) (hq28 : q ≠ .x28) (hq30 : q ≠ .x30) (hq31 : q ≠ .x31) :
          v.getReg q = s.getReg q :=
        (hreg_v q hq6 hq7 hq10 hq28 hq31).trans (u_reg_s q hq3 hq6 hq7 hq10 hq12 hq13 hq18 hq28 hq30 hq31)
      obtain ⟨t, hrun_bb, hbuf_t, hpc_t, hx21_t, hx8_t, _, hmark_set, hmark_other, hmem_t, hreg_t⟩ :=
        bandB_run i.val ord p.card proofBaseC7 i.isLt hord hK rfl heap bs hfit_bb v hbuf_v hpc_v
          ((hreg_v_s .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x9)
          ((hreg_v_s .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x21)
          ((hreg_v_s .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x26)
          ((hreg_v_s .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x23)
          ((hreg_v_s .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x8)
          ((hreg_v_s .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x17)
          hx6_v hheap_v fuel
      have hfull_rest : execute img (79 + bandBCyc (bs.length % 64) + fuel) u true =
          (do let z ← execute img fuel t true; return z.charge (79 + bandBCyc (bs.length % 64)) 0) := by
        rw [show 79 + bandBCyc (bs.length % 64) + fuel = 79 + (bandBCyc (bs.length % 64) + fuel) by omega,
            hrun_sw, hrun_bb]
        simp only [bind_assoc, pure_bind]
        apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
      have hreg_t_s (q : Reg) (hq1 : q ≠ .x1) (hq3 : q ≠ .x3) (hq4 : q ≠ .x4) (hq6 : q ≠ .x6)
          (hq7 : q ≠ .x7) (hq8 : q ≠ .x8) (hq10 : q ≠ .x10) (hq12 : q ≠ .x12) (hq13 : q ≠ .x13)
          (hq18 : q ≠ .x18) (hq20 : q ≠ .x20) (hq21 : q ≠ .x21) (hq28 : q ≠ .x28)
          (hq30 : q ≠ .x30) (hq31 : q ≠ .x31) : t.getReg q = s.getReg q :=
        (hreg_t q hq1 hq4 hq6 hq7 hq8 hq20 hq21 hq28 hq30 hq31).trans
          (hreg_v_s q hq1 hq3 hq4 hq6 hq7 hq10 hq12 hq13 hq18 hq20 hq28 hq30 hq31)
      have hmem_t_s (a : Word) (ha : a.toNat % 8 = 0) (ha_hi : a.toNat < 2 ^ 36)
          (hlo_m : 4608 ≤ a.toNat ∨ a.toNat < 4096)
          (hlo_ch : a.toNat ≠ 1024) (hout_ch : a.toNat < 1536 ∨ 1736 ≤ a.toNat)
          (hout_rec : a.toNat < recBase ∨ recBase + 488 ≤ a.toNat)
          (hout_out : a.toNat < outBase ∨ outBase + 8 * ((bs.length + 334 + 63) / 64) ≤ a.toNat) :
          t.getMem a = s.getMem a := by
        have hi' : i.val < 16777216 := i.isLt
        have hm_disj : a.toNat < 4096 + 256 + i.val / 65536 ∨ 4096 + 256 + i.val / 65536 + 1 ≤ a.toNat := by
          rcases hlo_m with h1 | h2 <;> omega
        have hm_al : a ≠ alignToDword (BitVec.ofNat 64 (4096 + 256 + i.val / 65536)) := by
          intro eq; have hv := congrArg BitVec.toNat eq
          have hi' : i.val < 16777216 := i.isLt
          have hle : (alignToDword (BitVec.ofNat 64 (4096 + 256 + i.val / 65536))).toNat ≤ 4096 + 256 + i.val / 65536 := by
            change (BitVec.ofNat 64 _ &&& BitVec.ofNat 64 (2 ^ 64 - 8)).toNat ≤ _
            rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.and_le_left
          have hge : 4096 ≤ (alignToDword (BitVec.ofNat 64 (4096 + 256 + i.val / 65536))).toNat := by
            have hall : (List.range 256).all (fun k => decide (4096 ≤ (4096 + 256 + k) &&& (2 ^ 64 - 8))) = true := by decide
            change 4096 ≤ (BitVec.ofNat 64 _ &&& BitVec.ofNat 64 (2 ^ 64 - 8)).toNat
            rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact of_decide_eq_true ((List.all_eq_true.mp hall) (i.val / 65536) (List.mem_range.mpr (by omega)))
          rcases hlo_m with h1 | h2 <;> omega
        rw [hmem_t a hm_disj hm_al (by rcases hout_rec with h1 | h2 <;> omega) hout_out,
            hmem_v a (by rcases hout_rec with h1 | h2 <;> omega),
            u_mem_s a ha ha_hi hlo_ch hout_ch (by rcases hout_rec with h1 | h2 <;> omega)]
      refine ⟨t, hfull_rest, ⟨by omega, hK, hpc_t,
        (hreg_t_s .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x25,
        (hreg_t_s .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x9,
        (hreg_t_s .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x26,
        (hreg_t_s .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x23,
        (hreg_t_s .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x15,
        hx21_t, hx8_t,
        (hreg_t_s .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x17,
        (hreg_t_s .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x19,
        (hreg_t_s .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x24,
        (hreg_t_s .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x2,
        (hreg_t_s .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x5,
        (hreg_t_s .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x11,
        ?_, hbuf_t, ?_, ?_, ?_, ?_⟩⟩
      · intro e he k hk
        apply Eq.trans _ (inv.table e he k hk)
        have htn := tableWord_addr_toNat e k he hk
        have hlo : 68719411200 ≤ (wordAddress (tableWord e + k)).toNat := by rw [htn]; unfold tableWord; omega
        have hhi : (wordAddress (tableWord e + k)).toNat < 2 ^ 36 := by rw [htn]; unfold tableWord; omega
        have hal : (wordAddress (tableWord e + k)).toNat % 8 = 0 := by rw [htn]; exact Nat.mul_mod_right 8 _
        have hrec_b : recBase + 488 ≤ 68719411200 := by dsimp only [recBase]; unfold proofBaseC7; omega
        have hout_b : outBase + 8 * ((bs.length + 334 + 63) / 64) ≤ 68719411200 := by
          have := inv.bs_len; dsimp only [outBase]; unfold proofBaseC7; omega
        exact hmem_t_s _ hal hhi (Or.inl (by omega)) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      · rw [List.length_append, bandBTailsBits_length, inv.bs_len]; omega
      · intro j hj
        have hja : (indexAt j).toNat = 9395245088 + 8 * j := by
          unfold indexAt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hrec_lo' : 9395245088 + 8 * j < recBase := by dsimp only [recBase]; unfold proofBaseC7; omega
        have hout_lo' : 9395245088 + 8 * j < outBase := by dsimp only [outBase]; unfold proofBaseC7; omega
        exact (hmem_t_s (indexAt j) (by omega) (by omega) (Or.inl (by omega)) (by omega)
          (Or.inr (by omega)) (Or.inl (by rw [hja]; exact hrec_lo')) (Or.inl (by rw [hja]; exact hout_lo'))).trans (inv.indices j hj)
      · intro j hj
        have hm_eq := mark_after_insert (p.sort (· ≤ ·)) ord (by rw [Finset.length_sort]; exact hord)
          (256 + j) (by omega) (by omega)
        rw [hord_eq] at hm_eq
        change t.getByte (BitVec.ofNat 64 (4096 + 256 + j)) =
          if ((p.sort (· ≤ ·)).take (ord + 1)).any _ = true then 1 else 0
        rw [hm_eq]
        by_cases heq : j = i.val / 65536
        · subst heq; simp [hmark_set]
        · rw [hmark_other j hj heq]
          have hbne : ((256 + j == 256 + i.val / 65536) : Bool) = false := beq_false_of_ne (by omega)
          rw [hbne, Bool.or_false]
          have hvb : v.getByte (BitVec.ofNat 64 (4096 + 256 + j)) = s.getByte (BitVec.ofNat 64 (4096 + 256 + j)) := by
            unfold MachineState.getByte
            have hi' : i.val < 16777216 := i.isLt
            have hle : (alignToDword (BitVec.ofNat 64 (4096 + 256 + j))).toNat ≤ 4096 + 256 + j := by
              change (BitVec.ofNat 64 _ &&& BitVec.ofNat 64 (2 ^ 64 - 8)).toNat ≤ _
              rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.and_le_left
            have hge : 4096 ≤ (alignToDword (BitVec.ofNat 64 (4096 + 256 + j))).toNat := by
              have hall : (List.range 256).all (fun k => decide (4096 ≤ (4096 + 256 + k) &&& (2 ^ 64 - 8))) = true := by decide
              change 4096 ≤ (BitVec.ofNat 64 _ &&& BitVec.ofNat 64 (2 ^ 64 - 8)).toNat
              rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              exact of_decide_eq_true ((List.all_eq_true.mp hall) j (List.mem_range.mpr hj))
            have hrec_lo_m : (alignToDword (BitVec.ofNat 64 (4096 + 256 + j))).toNat < recBase := by dsimp only [recBase]; unfold proofBaseC7; omega
            rw [hmem_v _ (Or.inl hrec_lo_m), u_mem_s _ (GroupedOpening.aligned_word_mod _) (by omega) (by omega) (Or.inr (by omega)) (Or.inl hrec_lo_m)]
          exact hvb.trans (inv.marks j hj)
      · intro n hn1 hn2 k hk
        have hna : (BitVec.ofNat 64 (4294971424 + 32 * n + 8 * k)).toNat = 4294971424 + 32 * n + 8 * k := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hrec_lo' : 4294971424 + 32 * n + 8 * k < recBase := by dsimp only [recBase]; unfold proofBaseC7; omega
        have hout_lo' : 4294971424 + 32 * n + 8 * k < outBase := by dsimp only [outBase]; unfold proofBaseC7; omega
        exact (hmem_t_s _ (by omega) (by omega) (Or.inl (by omega)) (by omega)
          (Or.inr (by omega)) (Or.inl (by rw [hna]; exact hrec_lo')) (Or.inl (by rw [hna]; exact hout_lo'))).trans (inv.heap_words n hn1 hn2 k hk)
  have hchain_and_rest (y : BitVec 1600) := hchain_and_rest_gen y
    (walkRows s (headRows 0))
    (writeBits (walkRows s (headRows 0)) (BitVec.ofNat 64 recBase) y)
    (walkRows (writeBits (walkRows s (headRows 0)) (BitVec.ofNat 64 recBase) y) (postRows 0))
    rfl rfl rfl
  classical
  let pick (y : BitVec 1600) (u : MachineState) : MachineState :=
    let h := walkRows (writeBits (walkRows s (headRows 0)) (BitVec.ofNat 64 recBase) y) (postRows 0)
    if hu : u ∈ support (chainTrace h i 0) then Classical.choose ((hchain_and_rest y).2 u hu) else u
  let tr : OracleComp World MachineState := do
    let y ← World.query (.inr (.inr (.inr (inverseQuery s i))))
    let h := walkRows (writeBits (walkRows s (headRows 0)) (BitVec.ofNat 64 recBase) y) (postRows 0)
    let u ← chainTrace h i 0
    return pick y u
  refine ⟨tr, ?_, ?_⟩
  · rw [show 15 + chainSteps i + 79 + bandBCyc (bs.length % 64) + fuel =
      15 + (chainSteps i + 79 + bandBCyc (bs.length % 64) + fuel) by omega]
    rw [hhead]
    simp only [tr, bind_assoc, pure_bind]
    apply bind_congr; intro y
    have h1 := (hchain_and_rest y).1
    have hstep1 := congrArg (fun m : OracleComp World Execution => m >>= fun z => Pure.pure (z.charge 22 1)) h1
    simp only [bind_assoc, pure_bind] at hstep1
    refine hstep1.trans ?_
    apply OracleComp.bind_congr_of_forall_mem_support; intro u hu
    have hp_eq : pick y u = Classical.choose ((hchain_and_rest y).2 u hu) := by
      show (if h' : u ∈ support _ then _ else _) = _; exact dite_eq_left hu
    have hs := (Classical.choose_spec ((hchain_and_rest y).2 u hu)).1
    refine (congrArg (fun m : OracleComp World Execution => m >>= fun z => Pure.pure ((z.charge (chainCycles i) (chainCalls i)).charge 22 1)) hs).trans ?_
    simp only [bind_assoc, pure_bind]
    refine (congrArg (fun t => execute img fuel t true >>= fun z => Pure.pure (((z.charge (79 + bandBCyc (bs.length % 64)) 0).charge (chainCycles i) (chainCalls i)).charge 22 1)) hp_eq.symm).trans ?_
    apply congrArg (fun f => execute img fuel (pick y u) true >>= f)
    funext z
    exact congrArg Pure.pure (charge_three z 79 (bandBCyc (bs.length % 64)) (chainCycles i) (chainCalls i) 22 1)
  · intro t ht
    simp only [tr, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨y, _, u, hu, rfl⟩ := ht
    have hp_eq : pick y u = Classical.choose ((hchain_and_rest y).2 u hu) := by
      show (if h' : u ∈ support _ then _ else _) = _; exact dite_eq_left hu
    rw [hp_eq]
    exact (Classical.choose_spec ((hchain_and_rest y).2 u hu)).2


private theorem charge_two (z : Execution) (a b c d : Nat) :
    (z.charge a b).charge c d = z.charge (a + c) (b + d) := by
  cases z with | mk ex st cyc cl =>
    dsimp only [Execution.charge]
    exact congrArg₂ (Execution.mk ex st) (by omega) (by omega)

private theorem bandBCyc_le_200 (r : Nat) (hr : r < 64) : bandBCyc r ≤ 200 := by
  have h : (List.range 64).all (fun k => decide (bandBCyc k ≤ 200)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) r (List.mem_range.mpr hr))

private theorem chainSteps_le_279 (i : Index) : chainSteps i ≤ 279 := by
  have h := (chain_bounds i).1
  unfold chainSteps; omega

/-- Clean inductive loop theorem for `W64-C7+d14+d8`:
    for any `total ≥ 600 * rem + tailFuel`, any execution `z` from `s` splits into
    `z'.charge cyc calls` starting from a post-loop state `t` with exact bitstream
    `bs ++ ((p.sort (· ≤ ·)).drop ord).flatMap (bandBTailsBits heap)`,
    `cyc ≤ 380 * rem + bandBTotal (bs.length % 64) rem`, `calls ≤ 35 * rem`,
    and remaining fuel `remFuel ≥ tailFuel`! -/
theorem c7_loop_exec (p : Positions) (heap : Nat → BitVec 256) (s0 : MachineState)
    (h240 : Has240 heap (p.sort (· ≤ ·))) :
    ∀ rem ord (hrem : ord + rem = p.card) (bs : List Bool) (s : MachineState)
      (inv : IterInv p heap s0 ord bs s) (total tailFuel : Nat)
      (hroom : 600 * rem + tailFuel ≤ total) (z : Execution)
      (hz : z ∈ support (execute img total s true)),
      ∃ t : MachineState, ∃ z' : Execution, ∃ remFuel cyc calls : Nat,
        IterInv p heap s0 p.card
          (bs ++ ((p.sort (· ≤ ·)).drop ord).flatMap (bandBTailsBits heap)) t ∧
        tailFuel ≤ remFuel ∧
        z' ∈ support (execute img remFuel t true) ∧
        z = z'.charge cyc calls ∧
        cyc ≤ 380 * rem + bandBTotal (bs.length % 64) rem ∧
        calls ≤ 35 * rem
  | 0, ord, hrem, bs, s, inv, total, tailFuel, hroom, z, hz => by
    have heq : ord = p.card := by omega
    subst heq
    have hdrop : (p.sort (· ≤ ·)).drop p.card = [] := by
      apply List.drop_eq_nil_of_le; rw [Finset.length_sort]
    refine ⟨s, z, total, 0, 0, ?_, by omega, hz, ?_, by simp [bandBTotal], by omega⟩
    · simpa [hdrop] using inv
    · cases z; simp [Execution.charge]
  | rem + 1, ord, hrem, bs, s, inv, total, tailFuel, hroom, z, hz => by
    have hord : ord < p.card := by omega
    let i := posAt p ord
    let s1 := 15 + chainSteps i + 79 + bandBCyc (bs.length % 64)
    let c1 := 22 + chainCycles i + 79 + bandBCyc (bs.length % 64)
    let q1 := 1 + chainCalls i
    have hcb := chain_bounds i
    have hs1_le : s1 ≤ 600 := by
      have h1 := chainSteps_le_279 i; have h2 := bandBCyc_le_200 (bs.length % 64) (Nat.mod_lt bs.length (by decide)); omega
    have hsplit : total = s1 + (total - s1) := by omega
    rw [hsplit] at hz
    obtain ⟨tr, hrun, hpost⟩ := c7_iter_run p heap s0 s ord hord bs h240 inv (total - s1)
    rw [hrun] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨t1, ht1, z1, hz1, rfl⟩ := hz
    have inv1 := hpost t1 ht1
    let bs' := bs ++ bandBTailsBits heap i
    obtain ⟨t, z', remFuel, cyc2, calls2, inv_end, htf, hz', hzeq, hcyc2, hcalls2⟩ :=
      c7_loop_exec p heap s0 h240 rem (ord + 1) (by omega) bs' t1 inv1 (total - s1) tailFuel
        (by omega) z1 hz1
    have hord_eq : (p.sort (· ≤ ·))[ord]'(by rw [Finset.length_sort]; exact hord) = i := by
      simp [i, posAt, hord, Opening.sortedIndex]
    have hbs_eq : bs' ++ ((p.sort (· ≤ ·)).drop (ord + 1)).flatMap (bandBTailsBits heap) =
        bs ++ ((p.sort (· ≤ ·)).drop ord).flatMap (bandBTailsBits heap) := by
      have hdrop : (p.sort (· ≤ ·)).drop ord = i :: (p.sort (· ≤ ·)).drop (ord + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [Finset.length_sort]; exact hord), hord_eq]
      rw [hdrop]
      simp [bs', List.append_assoc]
    have hlen_mod : bs'.length % 64 = (bs.length % 64 + 334) % 64 := by
      rw [show bs'.length = bs.length + 334 by simp [bs', bandBTailsBits_length]]; omega
    refine ⟨t, z', remFuel, cyc2 + c1, calls2 + q1, ?_, htf, hz', ?_, ?_, ?_⟩
    · rwa [hbs_eq] at inv_end
    · rw [hzeq]; exact charge_two z' cyc2 calls2 c1 q1
    · simp only [bandBTotal]
      rw [hlen_mod] at hcyc2
      have := hcb.2.2; omega
    · have := hcb.2.1; omega

private theorem openingSucceeded_eq (z : Execution) :
    Artifact.submission.openingSucceeded z = true ↔
      z.exit = .success ∧ (z.state.getReg .x11).toNat ≤ 8959041024 := by
  unfold Submission.openingSucceeded
  change (z.exit == .success && decide ((z.state.getReg .x11).toNat ≤ 8959041024)) = true ↔ _
  simp [Bool.and_eq_true, beq_iff_eq]

private theorem readProof_len_eq (z : Execution)
    (hok : Artifact.submission.openingSucceeded z = true) :
    (Artifact.submission.readProof z).length = (z.state.getReg .x11).toNat := by
  simp [Submission.readProof, hok]

/-- `dispSteps k ≤ 128` for all `k < 128`. -/
private theorem dispSteps_le_128 (k : Nat) (_hk : k < 128) :
    W64.OpeningCode.dispSteps k ≤ 128 := by
  unfold W64.OpeningCode.dispSteps W64.OpeningCode.dispOps
  split <;> simp [W64.OpeningCode.oddSeq]

/-- Complete resource theorem for nonempty `W64-C7+d14+d8` openings (`0 < p.card`). -/
theorem c7_nonempty_resources_128 (td : Commit.TD) (p : Positions) (nz : 0 < p.card) (hK : p.card ≤ 128) (z : Execution)
    (hit : z ∈ support (Artifact.submission.run .opening (td, p))) :
    z.exit = .success ∧ Artifact.submission.openingSucceeded z = true ∧
      (p.card = BATCH → z.cycles ≤ 153724 ∧ (Artifact.submission.readProof z).length ≤ 71544) ∧
      z.oracleCalls ≤ 97 * p.card := by
  have hrun_eq : Artifact.submission.run .opening (td, p) =
      execute img 549755813888 (W64.Initial.orig td p) true := by
    have himg : Artifact.submission.image .opening = img := rfl
    have himg_w : Artifact.submission.image .opening = W64.actual.image .opening := rfl
    have hlay : Artifact.submission.layout = W64.actual.layout := rfl
    have hsz : Artifact.submission.sizes = W64.actual.sizes := rfl
    have hst : Artifact.submission.steps .opening = 549755813888 := rfl
    have hinit : Artifact.submission.initialState .opening (td, p) = W64.Initial.orig td p := by
      simp only [Submission.initialState, Submission.inputBuffers, himg_w, hlay]; rfl
    unfold Submission.run
    rw [himg, hst, hinit]
    exact ite_eq_left rfl
  rw [hrun_eq] at hit
  have hrep_le : replaySteps p ≤ 44 + 128 + 212 * 128 := by
    unfold replaySteps
    have := dispSteps_le_128 (p.card % 128) (Nat.mod_lt _ (by decide))
    have := W64.ReplayStep.pos_steps_le p.card
    omega
  let afterRep := 549755813888 - replaySteps p
  rw [show (549755813888 : Nat) = replaySteps p + afterRep by omega] at hit
  rw [replay_run td p nz afterRep] at hit
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hit
  obtain ⟨t_rep, ht_rep, z_rep, hz_rep, rfl⟩ := hit
  have hpost_rep := replay_post td p nz t_rep ht_rep
  obtain ⟨s0, heap, hepi, hinv0, h240⟩ := c7_epi_init td p nz (by omega) t_rep hpost_rep (afterRep - 21)
  rw [show afterRep = 21 + (afterRep - 21) by omega, hepi] at hz_rep
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz_rep
  obtain ⟨z_loop, hz_loop, rfl⟩ := hz_rep
  obtain ⟨t_end, z_tail, remFuel, cycL, callsL, hinv_end, htf, hz_tail, hz_loop_eq, hcycL, hcallsL⟩ :=
    c7_loop_exec p heap s0 h240 p.card 0 (by omega) [] s0 (IterInv.ofLoopInv hinv0)
      (afterRep - 21) 12841 (by omega) z_loop hz_loop
  subst hz_loop_eq
  rw [show remFuel = 12841 + (remFuel - 12841) by omega] at hz_tail
  obtain ⟨z_fin, hrun_fin, hex_fin, hcyc_fin, hcalls_fin, hx11_fin, hlen_fin, _, _⟩ :=
    c7_tail_run p nz hK heap t_end t_end _ hinv_end.toLoopInvSelf (remFuel - 12841)
  rw [hrun_fin, support_pure, Set.mem_singleton_iff] at hz_tail
  rw [hz_tail]
  have hok_len : (z_fin.state.getReg .x11).toNat ≤ 8959041024 := by
    rw [hx11_fin, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hok : Artifact.submission.openingSucceeded
      (((z_fin.charge cycL callsL).charge 24 0).charge (replaySteps p + 7 * (51 * p.card)) (51 * p.card)) = true := by
    rw [openingSucceeded_eq]
    exact ⟨hex_fin, hok_len⟩
  refine ⟨hex_fin, hok, ?_, ?_⟩
  · intro hbatch
    have hc128 : p.card = 128 := hbatch
    have hrep128 : replaySteps p + 7 * (51 * p.card) = 69039 := by
      unfold replaySteps
      rw [hc128, show W64.OpeningCode.dispSteps (128 % 128) = 1 from rfl, W64.ReplayStep.pos_steps_batch]
    have hbb128 : bandBTotal (([] : List Bool).length % 64) p.card = 23180 := by
      rw [hc128]; exact bandBTotal_128
    constructor
    · have hc : (((z_fin.charge cycL callsL).charge 24 0).charge (replaySteps p + 7 * (51 * p.card)) (51 * p.card)).cycles = z_fin.cycles + cycL + 24 + (replaySteps p + 7 * (51 * p.card)) := by cases z_fin; simp only [Execution.charge]; omega
      rw [hc]
      rw [hbb128, hc128] at hcycL
      omega
    · rw [readProof_len_eq _ hok]
      change (z_fin.state.getReg .x11).toNat ≤ 71544
      rw [hx11_fin, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  · have hcl : (((z_fin.charge cycL callsL).charge 24 0).charge (replaySteps p + 7 * (51 * p.card)) (51 * p.card)).oracleCalls = z_fin.oracleCalls + callsL + 0 + 51 * p.card := by cases z_fin; simp only [Execution.charge]; omega
    rw [hcl]; omega


/-- Unconditional resource theorem for ALL nonempty `p : Positions` (`0 < p.card ≤ 2^24`). -/
theorem c7_nonempty_resources (td : Commit.TD) (p : Positions) (nz : 0 < p.card) (z : Execution)
    (hit : z ∈ support (Artifact.submission.run .opening (td, p))) :
    z.exit = .success ∧ Artifact.submission.openingSucceeded z = true ∧
      (p.card = BATCH → z.cycles ≤ 153724 ∧ (Artifact.submission.readProof z).length ≤ 71544) ∧
      z.oracleCalls ≤ 97 * p.card := by
  by_cases hK : p.card ≤ 128
  · exact c7_nonempty_resources_128 td p nz hK z hit
  · have hK_all : p.card ≤ 16777216 := by
      calc p.card ≤ Fintype.card Index := Finset.card_le_univ p
        _ = 16777216 := Fintype.card_fin LENGTH
    have hrun_eq : Artifact.submission.run .opening (td, p) =
        execute img 549755813888 (W64.Initial.orig td p) true := by
      have himg : Artifact.submission.image .opening = img := rfl
      have himg_w : Artifact.submission.image .opening = W64.actual.image .opening := rfl
      have hlay : Artifact.submission.layout = W64.actual.layout := rfl
      have hst : Artifact.submission.steps .opening = 549755813888 := rfl
      have hinit : Artifact.submission.initialState .opening (td, p) = W64.Initial.orig td p := by
        simp only [Submission.initialState, Submission.inputBuffers, himg_w, hlay]; rfl
      unfold Submission.run
      rw [himg, hst, hinit]
      exact ite_eq_left rfl
    rw [hrun_eq] at hit
    have hrep_le : replaySteps p ≤ 44 + 128 + 212 * 16777216 := by
      unfold replaySteps
      have := dispSteps_le_128 (p.card % 128) (Nat.mod_lt _ (by decide))
      have := W64.ReplayStep.pos_steps_le p.card
      omega
    let afterRep := 549755813888 - replaySteps p
    rw [show (549755813888 : Nat) = replaySteps p + afterRep by omega] at hit
    rw [replay_run td p nz afterRep] at hit
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hit
    obtain ⟨t_rep, ht_rep, z_rep, hz_rep, rfl⟩ := hit
    have hpost_rep := replay_post td p nz t_rep ht_rep
    obtain ⟨s0, heap, hepi, hinv0, h240⟩ := c7_epi_init td p nz hK_all t_rep hpost_rep (afterRep - 21)
    rw [show afterRep = 21 + (afterRep - 21) by omega, hepi] at hz_rep
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz_rep
    obtain ⟨z_loop, hz_loop, rfl⟩ := hz_rep
    obtain ⟨t_end, z_tail, remFuel, cycL, callsL, hinv_end, htf, hz_tail, hz_loop_eq, hcycL, hcallsL⟩ :=
      c7_loop_exec p heap s0 h240 p.card 0 (by omega) [] s0 (IterInv.ofLoopInv hinv0)
        (afterRep - 21) 33721 (by omega) z_loop hz_loop
    subst hz_loop_eq
    rw [show remFuel = 33721 + (remFuel - 33721) by omega] at hz_tail
    obtain ⟨z_fin, hrun_fin, hex_fin, hcyc_fin, hcalls_fin, hx11_fin, hlen_fin, _, _⟩ :=
      c7_tail_run_any p nz heap t_end t_end _ hinv_end.toLoopInvSelf (remFuel - 33721)
    rw [hrun_fin, support_pure, Set.mem_singleton_iff] at hz_tail
    rw [hz_tail]
    have hok_len : (z_fin.state.getReg .x11).toNat ≤ 8959041024 := by
      rw [hx11_fin, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hok : Artifact.submission.openingSucceeded
        (((z_fin.charge cycL callsL).charge 24 0).charge (replaySteps p + 7 * (51 * p.card)) (51 * p.card)) = true := by
      rw [openingSucceeded_eq]; exact ⟨hex_fin, hok_len⟩
    refine ⟨hex_fin, hok, fun hb => False.elim (hK (by change p.card = 128 at hb; omega)), ?_⟩
    have hcl : (((z_fin.charge cycL callsL).charge 24 0).charge (replaySteps p + 7 * (51 * p.card)) (51 * p.card)).oracleCalls =
        z_fin.oracleCalls + callsL + 0 + 51 * p.card := by cases z_fin; simp only [Execution.charge]; omega
    rw [hcl]; omega

end CommitGolfCandidate.W64C7.OpenIter

