import CommitGolfCandidate.W64C7OpeningRunAll

/-! # `W64-C7+d14+d8` opening tail: `epi10` → `init_stream` → `loop` → `prop` → `capD8` → `capHi` → `flush`

Exports `nonempty_resources`: for every `td` and `p` with `0 < p.card`,
- `z.exit = .success`, `Artifact.submission.openingSucceeded z = true`,
- `p.card = 128 → z.cycles ≤ 151813 ∧ (Artifact.submission.readProof z).length ≤ 71544`,
- `z.oracleCalls ≤ 97 * p.card`.
-/
namespace CommitGolfCandidate.W64C7.OpenTail
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open TwoPermutationPrototype.GroupedOpening
open TwoPermutationPrototype.GroupedOpening.Layout2 (posAt)
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.OpenStream
open CommitGolfCandidate.W64C7.OpenLoops
open CommitGolfCandidate.W64C7.OpenBandB
open CommitGolfCandidate.W64C7.OpenPre
open CommitGolfCandidate.W64C7.OpenRun
open CommitGolfCandidate.W64C7.OpenRunAll
open CommitGolfCandidate.W64.ReplayStep (MemoryAt Heap)

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits

/-- Disjointness helper for `BitVec.ofNat 64 a ≠ c` when `a < 2^64`. -/
private theorem bv_ne_of_lt (a : Nat) (c : Word) (ha : a < 2 ^ 64) (hne : a ≠ c.toNat) :
    BitVec.ofNat 64 a ≠ c := by
  intro eq; have hv := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at hv
  exact hne hv

/-- Memory word read for a heap node `n` at `heapBaseC7 + 32 * n + 8 * k`. -/
private theorem mem_of_nodeDigest (s : MachineState) (n : Nat) (h : BitVec 256)
    (hd : nodeDigest s n = h) (k : Nat) (hk : k < 4) (_hn : n < 4194304) :
    s.getMem (BitVec.ofNat 64 (4294971424 + 32 * n + 8 * k)) = h.extractLsb' (64 * k) 64 := by
  have heq : 8 * treeWord n = 4294971424 + 32 * n := by unfold treeWord; omega
  have h1 := CommitGolfCandidate.read_digest_word s (4294971424 + 32 * n) k (by omega) hk
  rw [← heq] at h1 ⊢
  unfold nodeDigest at hd
  rw [hd] at h1
  simpa only [memoryView, wordAddress] using h1.symm

/-- Loop invariant at `wordPC 4100` (for `ord < p.card`) or `wordPC 4620` (for `ord = p.card`). -/
structure LoopInv (p : Positions) (heap : Nat → BitVec 256) (s0 : MachineState)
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
  low_mem : ∀ a : Word, 1024 ≤ a.toNat → a.toNat < 1056 → s.getMem a = s0.getMem a
  high_mem : ∀ a : Word, 4294971424 ≤ a.toNat → a.toNat < proofBaseC7 → s.getMem a = s0.getMem a

private theorem markOf_take_zero (xs : List Index) (n : Nat) :
    markOf (xs.take 0) n = false := by simp [markOf]

private theorem xor_4294971424_4096 : (4294971424 : Word) ^^^ 4096 = 4294967328 := by decide

/-- Zero marks `[4096 + 256, 4096 + 512)` hold on any post-replay state `t`. -/
private theorem replay_marks_zero (td : Commit.TD) (p : Positions) (nz : 0 < p.card)
    (t : MachineState) (heap : Heap) (hm : MemoryAt (W64.Initial.beginAt td p) t heap)
    (j : Nat) (hj : j < 256) :
    t.getByte (BitVec.ofNat 64 (4096 + 256 + j)) = 0 := by
  have hword : t.getMem (alignToDword (BitVec.ofNat 64 (4096 + 256 + j))) = 0 := by
    let a := (alignToDword (BitVec.ofNat 64 (4096 + 256 + j))).toNat
    have ha_le : a ≤ 4096 + 256 + j := by
      change (BitVec.ofNat 64 _ &&& BitVec.ofNat 64 (2 ^ 64 - 8)).toNat ≤ _
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact Nat.and_le_left
    have ha_ge : 4096 ≤ a := by
      change 4096 ≤ (BitVec.ofNat 64 _ &&& BitVec.ofNat 64 (2 ^ 64 - 8)).toNat
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hlo : 4096 + 256 + j < 4096 + 512 := by omega
      have hall : (List.range 256).all (fun k => decide (4096 ≤ (4096 + 256 + k) &&& (2 ^ 64 - 8))) = true := by decide
      exact of_decide_eq_true ((List.all_eq_true.mp hall) j (List.mem_range.mpr hj))
    have hsep : a + 8 ≤ 4294971424 := by omega
    have halg : a % 8 = 0 := GroupedOpening.aligned_word_mod _
    have hb_out := hm.outside a 8 (by omega) (Or.inl (by change a + 8 ≤ 8 * 536871428; omega)) (Or.inr (by omega))
    have habove := W64.Initial.above td p nz a 8 (by omega) (by omega)
    have hrep : BitVec.ofNat 64 a = alignToDword (BitVec.ofNat 64 (4096 + 256 + j)) :=
      BitVec.ofNat_toNat 64 _
    rw [← hrep, ← GroupedOpening.word_at t a halg, hb_out, habove, GroupedOpening.word_at _ a halg]
    change (K1Artifact.submission.initialState .opening (td, p)).getMem (BitVec.ofNat 64 a) = 0
    rw [initial_input_word K1Artifact.submission .opening (td, p) a (by omega)]
    have hzero : ∀ b < 8, inputByte K1Artifact.submission .opening (td, p) (a + b) = 0 := by
      intro b hb
      have hbef : ¬ (4294971424 ≤ a + b ∧ a + b < 4294971424 + (8 * 5100273664 + 7) / 8) := by omega
      have hout : ¬ (9395245088 ≤ a + b ∧ a + b < 9395245088 + 8 * (p.sort (· ≤ ·)).length) := by omega
      have hdb : ¬ dataBase (K1Artifact.submission.image .opening) ≤ a + b := by
        rw [GroupedOpening.actual_data_base]; simp only [tableBase]; omega
      have h1 : K1Artifact.submission.layout.trapdoor = 4294971424 := rfl
      have h2 : K1Artifact.submission.sizes.trapdoor = 5100273664 := rfl
      have h3 : K1Artifact.submission.layout.indices = 9395245088 := rfl
      simp only [inputByte, Submission.inputBuffers, List.find?_cons, fixedBuffer, positionsBuffer,
        h1, h2, h3, hbef, hout, decide_false, List.find?_nil, ite_eq_right hdb]
    rw [Finset.sum_congr rfl (fun b hb => by rw [hzero b (Finset.mem_range.mp hb)])]
    simp
  unfold MachineState.getByte
  rw [hword]
  simp [extractByte]

/-- `epi10_run` followed by `init_stream_run`: `24` cycles, `0` calls, establishes `LoopInv` at `ord = 0`. -/
theorem c7_epi_init (td : Commit.TD) (p : Positions) (nz : 0 < p.card) (hK : p.card ≤ 16777216)
    (t : MachineState) (hp : ReplayPost td p t) (fuel : Nat) :
    ∃ s : MachineState, ∃ heap : Heap,
      execute img (21 + fuel) t true =
        (do let z ← execute img fuel s true; return z.charge 24 0) ∧
      LoopInv p heap s 0 [] s ∧ Has240 heap (p.sort (· ≤ ·)) := by
  obtain ⟨heap, hm, h240⟩ := hp.h240
  obtain ⟨t1, hrun1, hpc1, h19_1, _, hmem1, hreg1⟩ :=
    epi10_run t hp.pc hp.x10 hp.x22 hp.x19 (11 + fuel)
  have h8_1 : t1.getReg .x8 = t1.getReg .x17 - BitVec.ofNat 64 (8 * p.card) := by
    rw [hreg1 .x8 (by decide) (by decide) (by decide),
        hreg1 .x17 (by decide) (by decide) (by decide), hp.x8, hp.x17]
    unfold indexAt
    rw [show 8 * 0 = 0 by omega, Nat.add_zero,
        show (9395245088 + 8 * p.card : Nat) = 9395245088 + 8 * p.card from rfl,
        BitVec.ofNat_add, BitVec.add_sub_cancel]
  have h15_1 : t1.getReg .x15 = BitVec.ofNat 64 proofBaseC7 :=
    (hreg1 .x15 (by decide) (by decide) (by decide)).trans hp.x15
  obtain ⟨s, hrun2, hpc2, h25_2, h9_2, h1_2, h4_2, h20_2, hmem2, hreg2⟩ :=
    init_stream_run t1 p.card proofBaseC7 hK (by unfold proofBaseC7; omega) h8_1 h15_1 hpc1 fuel
  have hfull : execute img (21 + fuel) t true =
      (do let z ← execute img fuel s true; return z.charge 24 0) := by
    rw [show 21 + fuel = 10 + (11 + fuel) by omega, hrun1, hrun2]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
  have hmem_s (a : Word) (h1 : a ≠ 1032) (h2 : a ≠ 1040) (h3 : a ≠ 1048) :
      s.getMem a = t.getMem a := by
    change s.mem a = t.mem a; rw [hmem2]; exact hmem1 a h1 h2 h3
  have hreg_s (q : Reg) (h1 : q ≠ .x1) (h4 : q ≠ .x4) (h7 : q ≠ .x7) (h9 : q ≠ .x9)
      (h19 : q ≠ .x19) (h20 : q ≠ .x20) (h25 : q ≠ .x25) (h31 : q ≠ .x31) :
      s.getReg q = t.getReg q :=
    (hreg2 q h1 h4 h7 h9 h20 h25).trans (hreg1 q h1 h19 h31)
  have hbuf : BitBuf s (proofBaseC7 + 488 * p.card) [] := by
    refine ⟨by unfold proofBaseC7; omega, ?_, ?_, h1_2, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · simp only [List.length_nil]; unfold proofBaseC7 MEMORY_BYTES; omega
    · simpa only [List.length_nil, Nat.zero_div, Nat.mul_zero, Nat.add_zero] using h20_2
    · change s.getReg .x4 = 0; exact h4_2
  refine ⟨s, heap, hfull, ?_, h240⟩
  refine ⟨by omega, hK, by rw [ite_eq_left nz]; exact hpc2,
    h25_2.trans ((hreg1 .x9 (by decide) (by decide) (by decide)).trans hp.x9),
    h9_2.trans (by rw [hreg1 .x9 (by decide) (by decide) (by decide), hreg1 .x26 (by decide) (by decide) (by decide), hp.x9, hp.x26]; exact xor_4294971424_4096),
    (hreg_s .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hp.x26,
    (hreg_s .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hp.x23,
    (hreg_s .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hp.x15,
    (hreg_s .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simpa using hp.x21),
    (hreg_s .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hp.x8,
    (hreg_s .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hp.x17,
    (hreg2 .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h19_1,
    (hreg_s .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hp.x24,
    (hreg_s .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hp.x2,
    (hreg_s .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hp.x5,
    (hreg_s .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hp.x11,
    ?_, hbuf, rfl, ?_, ?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · intro e he h hh
    apply Eq.trans _ (hp.table e he h hh)
    unfold memoryView wordAddress
    exact hmem_s _
      (bv_ne_of_lt _ 1032 (by simp only [tableWord]; omega) (by simp only [tableWord]; change _ ≠ 1032; omega))
      (bv_ne_of_lt _ 1040 (by simp only [tableWord]; omega) (by simp only [tableWord]; change _ ≠ 1040; omega))
      (bv_ne_of_lt _ 1048 (by simp only [tableWord]; omega) (by simp only [tableWord]; change _ ≠ 1048; omega))
  · intro j hj
    unfold indexAt
    exact (hmem_s _
      (bv_ne_of_lt _ 1032 (by omega) (by change _ ≠ 1032; omega))
      (bv_ne_of_lt _ 1040 (by omega) (by change _ ≠ 1040; omega))
      (bv_ne_of_lt _ 1048 (by omega) (by change _ ≠ 1048; omega))).trans (hp.indices j hj)
  · intro j hj
    rw [markOf_take_zero]; simp only [Bool.false_eq_true, ite_false]
    have hbyte_eq : s.getByte (BitVec.ofNat 64 (4096 + 256 + j)) =
        t.getByte (BitVec.ofNat 64 (4096 + 256 + j)) := by
      unfold MachineState.getByte
      have ha_ge : 4096 ≤ (alignToDword (BitVec.ofNat 64 (4096 + 256 + j))).toNat := by
        change 4096 ≤ (BitVec.ofNat 64 _ &&& BitVec.ofNat 64 (2 ^ 64 - 8)).toNat
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hall : (List.range 256).all (fun k => decide (4096 ≤ (4096 + 256 + k) &&& (2 ^ 64 - 8))) = true := by decide
        exact of_decide_eq_true ((List.all_eq_true.mp hall) j (List.mem_range.mpr hj))
      have hne (c : Word) (hc : c.toNat < 4096) :
          alignToDword (BitVec.ofNat 64 (4096 + 256 + j)) ≠ c :=
        fun eq => by have := congrArg BitVec.toNat eq; omega
      rw [hmem_s _ (hne 1032 (by decide)) (hne 1040 (by decide)) (hne 1048 (by decide))]
    exact hbyte_eq.trans (replay_marks_zero td p nz t heap hm j hj)
  · intro n hn1 hn2 k hk
    exact (hmem_s _
      (bv_ne_of_lt _ 1032 (by omega) (by change _ ≠ 1032; omega))
      (bv_ne_of_lt _ 1040 (by omega) (by change _ ≠ 1040; omega))
      (bv_ne_of_lt _ 1048 (by omega) (by change _ ≠ 1048; omega))).trans
      (mem_of_nodeDigest t n (heap n) (hm.nodes n hn2) k hk hn2)

end CommitGolfCandidate.W64C7.OpenTail
