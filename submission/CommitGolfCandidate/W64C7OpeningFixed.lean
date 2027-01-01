import CommitGolfCandidate.W64C7OpeningIter
import CommitGolfCandidate.W64C7FormatReal
import CommitGolfCandidate.W64Virtual
import CommitGolfCandidate.K3OpenChainPost
import CommitGolfCandidate.K3OpenChainReply
import CommitGolfCandidate.K1OpenSalt

/-! # Fixed-oracle execution and exact proof bytes for `W64-C7+d14+d8` opening

Exports:
- `c7ProofOf (_o : Oracle) (td : Commit.TD) (p : Positions) : Proof`
- `c7_nonempty_fixed`: for all `o`, `td`, `p` with `0 < p.card`,
  `fixedOracleRun o (Artifact.submission.scheme.opening td p) = Pure.pure (c7ProofOf o td p)`.
-/
namespace CommitGolfCandidate.W64C7.OpenFixed
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open TwoPermutationPrototype.GroupedOpening
open TwoPermutationPrototype.GroupedOpening.Layout2 (posAt)
open TwoPermutationPrototype.GroupedOpening.Layout2F (headRows postRows inverseQuery)
open TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.Sampling.Quartet (leafAt quartetPayload)
open CommitGolfCandidate.Permutation.CounterSalt (coord)
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.FormatReal
open CommitGolfCandidate.W64C7.OpenStream
open CommitGolfCandidate.W64C7.OpenLoops
open CommitGolfCandidate.W64C7.OpenBandB
open CommitGolfCandidate.W64C7.OpenPre
open CommitGolfCandidate.W64C7.OpenRun
open CommitGolfCandidate.W64C7.OpenRunAll
open CommitGolfCandidate.W64C7.OpenTail
open CommitGolfCandidate.W64C7.OpenTailFinish
open CommitGolfCandidate.W64C7.OpenIter
open CommitGolfCandidate.W64 (virtual)
open CommitGolfCandidate.W64.Initial (orig beginAt)
open CommitGolfCandidate.W64.ReplayStep (Heap midState returned fixed_positions_memory post_positions all_entries)

set_option Elab.async false
set_option maxHeartbeats 1200000
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits W64.virtual

/-! ### Oracle & `fixedOracleRun` helpers -/

private theorem fixed_public_bind {α : Type} (o : Oracle) (q : PublicSpec.Domain)
    (k : PublicSpec.Range q → OracleComp World α) :
    fixedOracleRun o (World.query (.inr q) >>= k) =
      fixedOracleRun o (k (o.answer (m := Id) q)) := by
  unfold fixedOracleRun
  simp only [oracle_run_public_bind, pure_bind, map_eq_bind_pure_comp, bind_assoc, Function.comp_def]

private theorem answer_inverse (o : Oracle) (q : BitVec PERMUTATION_WIDTH) :
    o.answer (m := Id) (.inr (.inr q)) = o.permutation.symm q := rfl

private theorem chain_fixed_run (o : Oracle) (k : BitVec 192) (h : MachineState) (i : Index)
    (e : ChainEntry h i 0) (hk : KeyWords h k) :
    fixedOracleRun o (chainTrace h i 0) = Pure.pure (chainState o h i 0) := by
  unfold fixedOracleRun
  rw [chain_fixed o k h i 0 e hk]; rfl

private theorem replay_fixed_run (o : Oracle) (td : Commit.TD) (p : Positions) :
    fixedOracleRun o (rebuilding td p) = Pure.pure (rebuilt o td p) := by
  unfold fixedOracleRun
  rw [replay_counted o td p]; rfl

/-! ### Canonical virtual leaves, heap, and salt definitions -/

noncomputable def c7LeavesOf (o : Oracle) (vt : Commit.TD) : DigestTape :=
  fun idx =>
    (o.permutation.symm (trapdoorGroupReply vt (idx.val / 4))).extractLsb'
      (576 + 256 * (idx.val % 4)) 256

noncomputable def c7HeapOf (o : Oracle) (vt : Commit.TD) : Nat → BitVec 256 :=
  fun n =>
    if 4194304 ≤ n then
      quartetNode (n - 4194304) (trapdoorGroupReply vt (n - 4194304))
    else
      vt.extractLsb' (256 * n) 256

noncomputable def c7SaltOf (o : Oracle) (vt : Commit.TD) (i : Index) : BitVec 128 :=
  (Permutation.LinkedSalt.salts QuartetCounterCertificate.linkedSchedule o.permutation (keyOf vt)) i

noncomputable def c7ProofOf (o : Oracle) (td : Commit.TD) (p : Positions) : Proof :=
  if p.card = 0 then []
  else
    let vt := virtual o td p
    let leaves := c7LeavesOf o vt
    let heap := c7HeapOf o vt
    let ordered := p.sort (· ≤ ·)
    ordered.flatMap (fun i => c7RecPrefixReal leaves heap i (c7SaltOf o vt i)) ++
      packBitsLE (c7StreamBits heap ordered)

/-! ### Byte extraction helpers from aligned 64-bit words -/

private theorem getByte_of_getMem (s : MachineState) (base r : Nat) (hal : base % 8 = 0)
    (hr : r < 8) (hhi : base + 8 ≤ 2 ^ 64) :
    s.getByte (BitVec.ofNat 64 (base + r)) =
      (s.getMem (BitVec.ofNat 64 base)).extractLsb' (8 * r) 8 := by
  have hmem_eq : readBuffer s base 8 = s.getMem (BitVec.ofNat 64 base) :=
    GroupedOpening.word_at s base hal
  have hslice := CommitGolfCandidate.read_buffer_slice s base 8 r 1 (by omega)
  have h1 : readBuffer s (base + r) 1 = s.getByte (BitVec.ofNat 64 (base + r)) := by
    unfold readBuffer
    simp only [Finset.range_one, Finset.sum_singleton, Nat.mul_zero, Nat.pow_zero, Nat.mul_one,
      Nat.add_zero]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (s.getByte _).isLt]
  rw [← hmem_eq, hslice, h1]

private theorem extract8_of_extract64 {N : Nat} (v : BitVec N) (k r : Nat) (hr : r < 8) :
    (v.extractLsb' (64 * k) 64).extractLsb' (8 * r) 8 = v.extractLsb' (64 * k + 8 * r) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, show 8 * r + b < 64 by omega, decide_true, Bool.true_and]
  rw [show 64 * k + (8 * r + b) = 64 * k + 8 * r + b by omega]

private theorem digestBytes_getD (d : BitVec 256) (j : Nat) (hj : j < 32) :
    (digestBytes d).getD j 0 = d.extractLsb' (8 * j) 8 := by
  unfold digestBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hj]
  rfl

private theorem saltBytes_getD (x : BitVec 128) (j : Nat) (hj : j < 16) :
    (saltBytes x).getD j 0 = x.extractLsb' (8 * j) 8 := by
  unfold saltBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hj]
  rfl

private theorem bytesOf192_getD (w : BitVec 192) (j : Nat) (hj : j < 24) :
    (bytesOf192 w).getD j 0 = w.extractLsb' (8 * j) 8 := by
  unfold bytesOf192
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    Nat.testBit_shiftRight, BitVec.testBit_toNat]

private theorem getByte_of_words (s : MachineState) (base : Nat) {w : Nat} (v : BitVec (64 * w))
    (hal : base % 8 = 0) (hhi : base + 8 * w ≤ 2 ^ 64)
    (hw : ∀ k < w, s.getMem (BitVec.ofNat 64 (base + 8 * k)) = v.extractLsb' (64 * k) 64)
    (j : Nat) (hj : j < 8 * w) :
    s.getByte (BitVec.ofNat 64 (base + j)) = v.extractLsb' (8 * j) 8 := by
  have hk : j / 8 < w := by omega
  have hr : j % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [show base + j = (base + 8 * (j / 8)) + j % 8 by omega]
  rw [getByte_of_getMem s (base + 8 * (j / 8)) (j % 8) (by omega) hr (by omega)]
  rw [hw (j / 8) hk, extract8_of_extract64 v (j / 8) (j % 8) hr]
  congr 1; omega

/-! ### `pack48s` byte equality with `salt4_writer75_run` output -/

private theorem pack48s_byte_eq (s : MachineState) (recBase : Nat)
    (a b c d : BitVec 48) (hal : recBase % 8 = 0) (hhi : recBase + 296 ≤ 2 ^ 64)
    (h0 : s.getMem (BitVec.ofNat 64 (recBase + 272)) = b.extractLsb' 0 16 ++ a)
    (h1 : s.getMem (BitVec.ofNat 64 (recBase + 280)) = c.extractLsb' 0 32 ++ b.extractLsb' 16 32)
    (h2 : s.getMem (BitVec.ofNat 64 (recBase + 288)) = d ++ c.extractLsb' 32 16)
    (j : Nat) (hj : j < 24) :
    s.getByte (BitVec.ofNat 64 (recBase + 272 + j)) = (pack48s [a, b, c, d]).getD j 0 := by
  let v : BitVec 192 := d ++ c ++ b ++ a
  have hv0 : v.extractLsb' 0 64 = b.extractLsb' 0 16 ++ a := by
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    simp only [v, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hbit, decide_true, Bool.true_and, Nat.zero_add]
    by_cases h48 : bit < 48
    · rw [ite_eq_left h48, ite_eq_left h48]
    · rw [ite_eq_right h48, ite_eq_right h48, ite_eq_left (show bit - 48 < 48 by omega),
          decide_eq_true (show bit - 48 < 16 by omega), Bool.true_and]
  have hv1 : v.extractLsb' 64 64 = c.extractLsb' 0 32 ++ b.extractLsb' 16 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    simp only [v, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hbit, decide_true, Bool.true_and]
    by_cases h32 : bit < 32
    · rw [ite_eq_left h32, ite_eq_right (show ¬ 64 + bit < 48 by omega), ite_eq_left (show 64 + bit - 48 < 48 by omega),
          decide_eq_true (show bit < 32 by omega), Bool.true_and,
          show 64 + bit - 48 = 16 + bit by omega]
    · rw [ite_eq_right h32, ite_eq_right (show ¬ 64 + bit < 48 by omega), ite_eq_right (show ¬ 64 + bit - 48 < 48 by omega),
          ite_eq_left (show 64 + bit - 48 - 48 < 48 by omega),
          decide_eq_true (show bit - 32 < 32 by omega), Bool.true_and, Nat.zero_add,
          show 64 + bit - 48 - 48 = bit - 32 by omega]
  have hv2 : v.extractLsb' 128 64 = d ++ c.extractLsb' 32 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    simp only [v, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hbit, decide_true, Bool.true_and]
    by_cases h16 : bit < 16
    · rw [ite_eq_left h16, ite_eq_right (show ¬ 128 + bit < 48 by omega), ite_eq_right (show ¬ 128 + bit - 48 < 48 by omega),
          ite_eq_left (show 128 + bit - 48 - 48 < 48 by omega),
          decide_eq_true (show bit < 16 by omega), Bool.true_and,
          show 128 + bit - 48 - 48 = 32 + bit by omega]
    · rw [ite_eq_right h16, ite_eq_right (show ¬ 128 + bit < 48 by omega), ite_eq_right (show ¬ 128 + bit - 48 < 48 by omega),
          ite_eq_right (show ¬ 128 + bit - 48 - 48 < 48 by omega),
          show 128 + bit - 48 - 48 - 48 = bit - 16 by omega]
  have hw : ∀ k < 3, s.getMem (BitVec.ofNat 64 (recBase + 272 + 8 * k)) = v.extractLsb' (64 * k) 64 := by
    intro k hk; interval_cases k
    · simpa using h0.trans hv0.symm
    · simpa using h1.trans hv1.symm
    · simpa using h2.trans hv2.symm
  rw [getByte_of_words s (recBase + 272) (w := 3) v (by omega) (by omega) hw j (by omega)]
  unfold pack48s
  exact (bytesOf192_getD v j hj).symm

/-! ### Quartet reply readback (`inverseQuery` and `nodeWordOf`) -/

private theorem memoryView_of_trapdoor_reply (td : Commit.TD) (p : Positions) (g : Nat) (hg : g < 4194304)
    (m : Nat) (hm : m < 25) :
    memoryView (orig td p) (GroupedOpening.replyWord g + m) = TwoPermutationPrototype.RV64.replyWords (trapdoorGroupReply td g) ⟨m, hm⟩ := by
  have hbase : 8 * GroupedOpening.replyWord g = GroupedOpening.trapdoorBase + Grouped.groupReplyOffset g := by
    unfold GroupedOpening.replyWord GroupedOpening.blockWord GroupedOpening.trapdoorBase
      Grouped.groupReplyOffset Grouped.groupReplyWord Grouped.unitBase Grouped.unitFirst Grouped.unitStride Grouped.cellFirst Grouped.trapdoorBase
    have hL : LENGTH = 16777216 := rfl
    rw [hL]
    by_cases hpar : g % 2 = 0 <;> simp [hpar] <;> omega
  have hfit : Grouped.groupReplyOffset g + 8 * m + 8 ≤ 5100273664 := by
    unfold Grouped.groupReplyOffset Grouped.groupReplyWord Grouped.unitBase Grouped.unitFirst Grouped.unitStride Grouped.cellFirst Grouped.trapdoorBase
    by_cases hpar : g % 2 = 0 <;> simp [hpar] <;> omega
  have hslice := GroupedOpening.input_trapdoor_slice K1Artifact.submission GroupedOpening.actual_layout
    td p (Grouped.groupReplyOffset g + 8 * m) 8 hfit
  have haddr : 8 * (GroupedOpening.replyWord g + m) = GroupedOpening.trapdoorBase + (Grouped.groupReplyOffset g + 8 * m) := by
    change 8 * (GroupedOpening.replyWord g + m) = (4096 + 256 * 16777216 + 32) + (Grouped.groupReplyOffset g + 8 * m)
    change 8 * GroupedOpening.replyWord g = (4096 + 256 * 16777216 + 32) + Grouped.groupReplyOffset g at hbase
    omega
  have hw := GroupedOpening.word_at (orig td p) (8 * (GroupedOpening.replyWord g + m)) (Nat.mul_mod_right 8 _)
  have hmv : memoryView (orig td p) (GroupedOpening.replyWord g + m) = (orig td p).getMem (BitVec.ofNat 64 (8 * (GroupedOpening.replyWord g + m))) := rfl
  rw [hmv]
  have h1 : (orig td p).getMem (BitVec.ofNat 64 (8 * (GroupedOpening.replyWord g + m))) =
      readBuffer (orig td p) (GroupedOpening.trapdoorBase + (Grouped.groupReplyOffset g + 8 * m)) 8 := by
    rw [← haddr]; exact hw.symm
  rw [h1]
  refine hslice.trans ?_
  unfold TwoPermutationPrototype.RV64.replyWords Grouped.trapdoorGroupReply
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and,
    show 64 * m + bit < 1600 by omega]
  rw [show 8 * (Grouped.groupReplyOffset g + 8 * m) + bit = 8 * Grouped.groupReplyOffset g + (64 * m + bit) by omega]

private theorem readNode256_eq_quartetNode (s : MachineState) (g : Nat) (hg : g < 4194304)
    (reply : BitVec 1600)
    (hrep : ∀ m (hm : m < 25), memoryView s (GroupedOpening.replyWord g + m) = TwoPermutationPrototype.RV64.replyWords reply ⟨m, hm⟩) :
    ∀ k < 4, s.getMem (wordAddress (nodeWordOf g) + BitVec.ofNat 64 (8 * k)) =
      (quartetNode g reply).extractLsb' (64 * k) 64 := by
  intro k hk
  have hpar : nodeWordOf g = GroupedOpening.replyWord g + (if g % 2 = 0 then 0 else 21) := by
    unfold nodeWordOf GroupedOpening.replyWord GroupedOpening.blockWord; by_cases hp : g % 2 = 0 <;> simp [hp] <;> omega
  have haddr : wordAddress (nodeWordOf g) + BitVec.ofNat 64 (8 * k) =
      wordAddress (GroupedOpening.replyWord g + ((if g % 2 = 0 then 0 else 21) + k)) := by
    unfold wordAddress; rw [← BitVec.ofNat_add]; congr 1; rw [hpar]; omega
  rw [haddr]
  change memoryView s (GroupedOpening.replyWord g + ((if g % 2 = 0 then 0 else 21) + k)) = _
  rw [hrep _ (by by_cases hp : g % 2 = 0 <;> simp [hp] <;> omega)]
  unfold TwoPermutationPrototype.RV64.replyWords quartetNode
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  by_cases hp : g % 2 = 0
  · simp only [hp, ite_true, BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and, Nat.zero_add]
    exact (by rw [BitVec.getLsbD_extractLsb']; simp [show 64 * k + bit < 256 by omega] : reply.getLsbD (64 * k + bit) = (reply.extractLsb' 0 256).getLsbD (64 * k + bit))
  · simp only [hp, ite_false, BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and]
    have h2 : (BitVec.extractLsb' 1344 256 reply).getLsbD (64 * k + bit) = reply.getLsbD (1344 + (64 * k + bit)) := by
      rw [BitVec.getLsbD_extractLsb']; simp [show 64 * k + bit < 256 by omega]
    exact (congrArg reply.getLsbD (by omega : 64 * (21 + k) + bit = 1344 + (64 * k + bit))).trans h2.symm

private theorem inverseQuery_eq_reply (s : MachineState) (i : Index) (reply : BitVec 1600)
    (hrep : ∀ m (hm : m < 25), memoryView s (GroupedOpening.replyWord (i.val / 4) + m) = TwoPermutationPrototype.RV64.replyWords reply ⟨m, hm⟩) :
    inverseQuery s i = reply := by
  unfold inverseQuery
  have hw : window (memoryView s) (GroupedOpening.replyWord (i.val / 4)) = TwoPermutationPrototype.RV64.replyWords reply := by
    funext m; exact hrep m.val m.isLt
  rw [hw, GroupedOpening.reply_pack]

/-! ### `orig` zeroed memory on `[1056, 1224)` -/

private theorem orig_mem_zero_key_pad (td : Commit.TD) (p : Positions) (j : Nat) (h4 : 4 ≤ j) (h25 : j < 25) :
    memoryView (orig td p) (128 + j) = 0 := by
  have hbyte (a : Nat) (hlo : 1056 ≤ a) (hhi : a < 1224) :
      (match (K1Artifact.submission.inputBuffers .opening (td, p)).find? (fun b =>
          decide (b.address ≤ a ∧ a < b.address + b.length)) with
        | some b => b.byteAt (a - b.address)
        | none => if dataBase (K1Artifact.submission.image .opening) ≤ a then
            (K1Artifact.submission.image .opening).data[a - dataBase (K1Artifact.submission.image .opening)]?.getD 0 else 0) = 0 := by
    have hdb : dataBase (K1Artifact.submission.image .opening) = 68719411200 := by
      unfold dataBase
      have hdl : (K1Artifact.submission.image .opening).data.length = 65536 := by
        exact ArtifactEncoding.length_decode ..
      rw [hdl]; decide
    have h1 : decide ((4294971424 : Nat) ≤ a ∧ a < 4294971424 + (8 * 5100273664 + 7) / 8) = false :=
      decide_eq_false (by omega)
    have h2 : decide ((9395245088 : Nat) ≤ a ∧ a < 9395245088 + 8 * (p.sort (· ≤ ·)).length) = false :=
      decide_eq_false (by omega)
    have hf : (K1Artifact.submission.inputBuffers .opening (td, p)).find? (fun b =>
        decide (b.address ≤ a ∧ a < b.address + b.length)) = none := by
      change (List.find? _ [InputBuffer.mk 4294971424 ((8 * 5100273664 + 7) / 8) _, InputBuffer.mk 9395245088 (8 * (p.sort (· ≤ ·)).length) _]) = none
      simp only [List.find?_cons, List.find?_nil, h1, h2]
    rw [hf, ite_eq_right (by rw [hdb]; omega)]
  change (K1Artifact.submission.initialState .opening (td, p)).getMem (wordAddress (128 + j)) = 0
  unfold Submission.initialState
  simp only [MachineState.getMem_setReg]
  change BitVec.ofNat 64 (∑ k ∈ Finset.range 8, _ * 2 ^ (8 * k)) = 0
  have hwa : (wordAddress (128 + j)).toNat = 8 * (128 + j) := by
    unfold wordAddress; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsum : (∑ k ∈ Finset.range 8, (match (K1Artifact.submission.inputBuffers .opening (td, p)).find? (fun (b : InputBuffer) =>
      decide (b.address ≤ (wordAddress (128 + j)).toNat + k ∧ (wordAddress (128 + j)).toNat + k < b.address + b.length)) with
      | some b => b.byteAt ((wordAddress (128 + j)).toNat + k - b.address)
      | none => if dataBase (K1Artifact.submission.image .opening) ≤ (wordAddress (128 + j)).toNat + k then
          (K1Artifact.submission.image .opening).data[(wordAddress (128 + j)).toNat + k - dataBase (K1Artifact.submission.image .opening)]?.getD 0 else 0).toNat * 2 ^ (8 * k)) = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    have hkl : k < 8 := Finset.mem_range.mp hk
    rw [hbyte ((wordAddress (128 + j)).toNat + k) (by omega) (by omega)]
    exact Nat.zero_mul _
  exact congrArg (BitVec.ofNat 64) hsum

/-! ### Full `c7RecPrefixReal` byte match after `salt4_writer75_run` + `bandB_run` -/

private theorem recPrefixReal_byte_match (t : MachineState) (recBase : Nat)
    (hal : recBase % 8 = 0) (hhi : recBase + 488 ≤ 2 ^ 64)
    (leaves : DigestTape) (heap : Nat → BitVec 256) (i : Index) (salt : BitVec 128)
    (hsalt : ∀ k < 2, t.getMem (BitVec.ofNat 64 (recBase + 8 * k)) = salt.extractLsb' (64 * k) 64)
    (hl1 : ∀ k < 4, t.getMem (BitVec.ofNat 64 (recBase + 16 + 8 * k)) =
      (heap (((4194304 + i.val / 4) / 2) ^^^ 1)).extractLsb' (64 * k) 64)
    (hl2 : ∀ k < 3, t.getMem (BitVec.ofNat 64 (recBase + 48 + 8 * k)) =
      (heap (((4194304 + i.val / 4) / 4) ^^^ 1)).extractLsb' (64 * k) 64)
    (hq_sib : ∀ k < 4, t.getMem (BitVec.ofNat 64 (recBase + 72 + 32 * (i.val % 4) + 8 * k)) =
      (heap (4194304 + (i.val / 4 ^^^ 1))).extractLsb' (64 * k) 64)
    (hq_leaf : ∀ s < 4, s ≠ i.val % 4 → ∀ j < 32,
      t.getByte (BitVec.ofNat 64 (recBase + 72 + 32 * s + j)) =
        (leafAt leaves (4 * (i.val / 4) + s)).extractLsb' (8 * j) 8)
    (hbandA : ∀ o < 3, ∀ k < 3, t.getMem (BitVec.ofNat 64 (recBase + 200 + 24 * o + 8 * k)) =
      (heap (((4194304 + i.val / 4) / 2 ^ (3 + o)) ^^^ 1)).extractLsb' (64 * k) 64)
    (hp48_0 : t.getMem (BitVec.ofNat 64 (recBase + 272)) =
      ((heap (((4194304 + i.val / 4) / 8) ^^^ 1)).extractLsb' 192 48).extractLsb' 0 16 ++
        (heap (((4194304 + i.val / 4) / 4) ^^^ 1)).extractLsb' 192 48)
    (hp48_1 : t.getMem (BitVec.ofNat 64 (recBase + 280)) =
      ((heap (((4194304 + i.val / 4) / 16) ^^^ 1)).extractLsb' 192 48).extractLsb' 0 32 ++
        ((heap (((4194304 + i.val / 4) / 8) ^^^ 1)).extractLsb' 192 48).extractLsb' 16 32)
    (hp48_2 : t.getMem (BitVec.ofNat 64 (recBase + 288)) =
      (heap (((4194304 + i.val / 4) / 32) ^^^ 1)).extractLsb' 192 48 ++
        ((heap (((4194304 + i.val / 4) / 16) ^^^ 1)).extractLsb' 192 48).extractLsb' 32 16)
    (hbandB : ∀ j < 8, ∀ k < 3, t.getMem (BitVec.ofNat 64 (recBase + 296 + 24 * j + 8 * k)) =
      (heap (((4194304 + i.val / 4) / 2 ^ (6 + j)) ^^^ 1)).extractLsb' (64 * k) 64)
    (j : Nat) (hj : j < 488) :
    t.getByte (BitVec.ofNat 64 (recBase + j)) =
      (c7RecPrefixReal leaves heap i salt).getD j 0 := by
  have h192_get (x : BitVec 256) (off : Nat) (hoff : off < 24) :
      (x.extractLsb' 0 192).extractLsb' (8 * off) 8 = x.extractLsb' (8 * off) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [BitVec.getLsbD_extractLsb', hb, show 8 * off + b < 192 by omega]
  have hlen_salt : (saltBytes salt).length = 16 := by simp [saltBytes]
  have hlen_dig (x : BitVec 256) : (digestBytes x).length = 32 := by simp [digestBytes]
  have hlen_b192 (x : BitVec 192) : (bytesOf192 x).length = 24 := by simp [bytesOf192]
  have hdi (s' : Nat) : (if (s' == i.val % 4) = true then digestBytes (heap (4194304 + (i.val / 4 ^^^ 1)))
      else digestBytes (leafAt leaves (4 * (i.val / 4) + s'))).length = 32 := by
    by_cases h : (s' == i.val % 4) = true <;> simp [h, digestBytes]
  have hdi_eq (s' : Nat) : (if s' = i.val % 4 then digestBytes (heap (4194304 + (i.val / 4 ^^^ 1)))
      else digestBytes (leafAt leaves (4 * (i.val / 4) + s'))).length = 32 := by
    by_cases h : s' = i.val % 4 <;> simp [h, digestBytes]
  have hlen_q : ((List.range 4).flatMap fun s =>
      if s == i.val % 4 then digestBytes (heap (4194304 + (i.val / 4 ^^^ 1)))
      else digestBytes (leafAt leaves (4 * (i.val / 4) + s))).length = 128 := by
    simp only [List.length_flatMap, List.range_succ, List.range_zero, List.map_nil, List.map_cons,
      List.sum_nil, List.sum_cons, List.nil_append, List.cons_append, List.map_append, List.sum_append]
    have h0 := hdi 0; have h1 := hdi 1; have h2 := hdi 2; have h3 := hdi 3; omega
  have hlen_a : ((List.range 3).flatMap fun o =>
      bytesOf192 ((heap (((4194304 + i.val / 4) / 2 ^ (3 + o)) ^^^ 1)).extractLsb' 0 192)).length = 72 := by
    simp [List.length_flatMap, bytesOf192, List.range_succ]
  have hlen_p48 : (pack48s ((List.range 4).map fun o =>
      (heap (((4194304 + i.val / 4) / 2 ^ (2 + o)) ^^^ 1)).extractLsb' 192 48)).length = 24 := by
    simp [List.range_succ, pack48s, bytesOf192]
  have hget_app_l {α} (xs ys : List α) (d : α) (n : Nat) (hn : n < xs.length) :
      (xs ++ ys).getD n d = xs.getD n d := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hn]
  have hget_app_r {α} (xs ys : List α) (d : α) (n : Nat) (hn : xs.length ≤ n) :
      (xs ++ ys).getD n d = ys.getD (n - xs.length) d := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hn]
  unfold c7RecPrefixReal; dsimp only
  by_cases h16 : j < 16
  · rw [getByte_of_words t recBase (w := 2) salt hal (by omega) hsalt j (by omega)]
    rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q, hlen_a, hlen_p48]; omega)]
    rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q, hlen_a]; omega)]
    rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q]; omega)]
    rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192]; omega)]
    rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig]; omega)]
    rw [hget_app_l _ _ _ _ (by omega)]
    exact (saltBytes_getD salt j h16).symm
  · by_cases h48 : j < 48
    · rw [show recBase + j = (recBase + 16) + (j - 16) by omega]
      rw [getByte_of_words t (recBase + 16) (w := 4) _ (by omega) (by omega) hl1 (j - 16) (by omega)]
      rw [hget_app_l _ _ _ _ (by simp only [List.length_append]; rw [hlen_salt, hlen_dig, hlen_b192, hlen_q, hlen_a, hlen_p48]; omega)]
      rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q, hlen_a]; omega)]
      rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q]; omega)]
      rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192]; omega)]
      rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig]; omega)]
      rw [hget_app_r _ _ _ _ (by omega), hlen_salt]
      exact (digestBytes_getD _ (j - 16) (by omega)).symm
    · by_cases h72 : j < 72
      · rw [show recBase + j = (recBase + 48) + (j - 48) by omega]
        have hl2' : ∀ k < 3, t.getMem (BitVec.ofNat 64 (recBase + 48 + 8 * k)) =
            ((heap (((4194304 + i.val / 4) / 4) ^^^ 1)).extractLsb' 0 192).extractLsb' (64 * k) 64 := by
          intro k hk; rw [hl2 k hk]; apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp [hb, show 64 * k + b < 192 by omega]
        rw [getByte_of_words t (recBase + 48) (w := 3) _ (by omega) (by omega) hl2' (j - 48) (by omega)]
        rw [hget_app_l _ _ _ _ (by simp only [List.length_append]; rw [hlen_salt, hlen_dig, hlen_b192, hlen_q, hlen_a, hlen_p48]; omega)]
        rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q, hlen_a]; omega)]
        rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q]; omega)]
        rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192]; omega)]
        rw [hget_app_r _ _ _ _ (by simp [hlen_salt, hlen_dig]; omega)]
        rw [show ((saltBytes salt ++ digestBytes _).length) = 48 by simp [hlen_salt, hlen_dig]]
        exact (bytesOf192_getD _ (j - 48) (by omega)).symm
      · by_cases h200 : j < 200
        · let s := (j - 72) / 32
          let off := (j - 72) % 32
          have hs4 : s < 4 := by omega
          have hoff : off < 32 := Nat.mod_lt _ (by decide)
          have hj_eq : j - 72 = 32 * s + off := by dsimp only [s, off]; omega
          have hq_sel : ((List.range 4).flatMap fun s' =>
              if s' == i.val % 4 then digestBytes (heap (4194304 + (i.val / 4 ^^^ 1)))
              else digestBytes (leafAt leaves (4 * (i.val / 4) + s'))).getD (j - 72) 0 =
              (if s == i.val % 4 then digestBytes (heap (4194304 + (i.val / 4 ^^^ 1)))
              else digestBytes (leafAt leaves (4 * (i.val / 4) + s))).getD off 0 := by
            let f : Nat → List Byte := fun s' =>
              if (s' == i.val % 4) = true then digestBytes (heap (4194304 + (i.val / 4 ^^^ 1)))
              else digestBytes (leafAt leaves (4 * (i.val / 4) + s'))
            have hfm : ((List.range 4).flatMap f) = f 0 ++ (f 1 ++ (f 2 ++ f 3)) := by
              simp [List.range_succ, List.append_assoc]
            rw [show ((List.range 4).flatMap fun s' => _) = (List.range 4).flatMap f from rfl, hfm]
            have hf (n : Nat) : (f n).length = 32 := hdi n
            rw [hj_eq]
            interval_cases s
            · rw [hget_app_l _ _ _ _ (by rw [hf 0]; omega)]; simp [f]
            · rw [hget_app_r _ _ _ _ (by rw [hf 0]; omega), hf 0, hget_app_l _ _ _ _ (by rw [hf 1]; omega)]; congr 1; omega
            · rw [hget_app_r _ _ _ _ (by rw [hf 0]; omega), hf 0, hget_app_r _ _ _ _ (by rw [hf 1]; omega), hf 1, hget_app_l _ _ _ _ (by rw [hf 2]; omega)]; congr 1; omega
            · rw [hget_app_r _ _ _ _ (by rw [hf 0]; omega), hf 0, hget_app_r _ _ _ _ (by rw [hf 1]; omega), hf 1, hget_app_r _ _ _ _ (by rw [hf 2]; omega), hf 2]; congr 1; omega
          rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q, hlen_a, hlen_p48]; omega)]
          rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q, hlen_a]; omega)]
          rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q]; omega)]
          rw [hget_app_r _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192]; omega)]
          rw [show ((saltBytes salt ++ digestBytes _ ++ bytesOf192 _).length) = 72 by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192]]
          rw [hq_sel, show recBase + j = recBase + 72 + 32 * s + off by omega]
          by_cases hseq : s = i.val % 4
          · simp only [hseq, beq_self_eq_true, ite_true]
            rw [getByte_of_words t (recBase + 72 + 32 * (i.val % 4)) (w := 4) _ (by omega) (by omega) hq_sib off (by omega)]
            exact (digestBytes_getD _ off hoff).symm
          · simp only [beq_false_of_ne hseq, ite_false]
            rw [hq_leaf s hs4 hseq off hoff]
            exact (digestBytes_getD _ off hoff).symm
        · by_cases h272 : j < 272
          · let o := (j - 200) / 24
            let off := (j - 200) % 24
            have ho3 : o < 3 := by omega
            have hoff : off < 24 := Nat.mod_lt _ (by decide)
            have hj_eq : j - 200 = 24 * o + off := by dsimp only [o, off]; omega
            have ha_sel : ((List.range 3).flatMap fun o' =>
                bytesOf192 ((heap (((4194304 + i.val / 4) / 2 ^ (3 + o')) ^^^ 1)).extractLsb' 0 192)).getD (j - 200) 0 =
                (bytesOf192 ((heap (((4194304 + i.val / 4) / 2 ^ (3 + o)) ^^^ 1)).extractLsb' 0 192)).getD off 0 := by
              let f : Nat → List Byte := fun o' =>
                bytesOf192 ((heap (((4194304 + i.val / 4) / 2 ^ (3 + o')) ^^^ 1)).extractLsb' 0 192)
              have hfm : ((List.range 3).flatMap f) = f 0 ++ (f 1 ++ f 2) := by
                simp [List.range_succ, List.append_assoc]
              rw [show ((List.range 3).flatMap fun o' => _) = (List.range 3).flatMap f from rfl, hfm]
              have hf (n : Nat) : (f n).length = 24 := hlen_b192 _
              rw [hj_eq]
              interval_cases o
              · rw [hget_app_l _ _ _ _ (by rw [hf 0]; omega)]; simp [f]
              · rw [hget_app_r _ _ _ _ (by rw [hf 0]; omega), hf 0, hget_app_l _ _ _ _ (by rw [hf 1]; omega)]; congr 1; omega
              · rw [hget_app_r _ _ _ _ (by rw [hf 0]; omega), hf 0, hget_app_r _ _ _ _ (by rw [hf 1]; omega), hf 1]; congr 1; omega
            rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q, hlen_a, hlen_p48]; omega)]
            rw [hget_app_l _ _ _ _ (by simp only [List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q, hlen_a]; omega)]
            rw [hget_app_r _ _ _ _ (by rw [List.length_append, List.length_append, List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q]; omega)]
            rw [show ((saltBytes salt ++ digestBytes _ ++ bytesOf192 _ ++ _).length) = 200 by
              rw [List.length_append, List.length_append, List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q]]
            rw [ha_sel, show recBase + j = recBase + 200 + 24 * o + off by omega]
            have hba' : ∀ k < 3, t.getMem (BitVec.ofNat 64 (recBase + 200 + 24 * o + 8 * k)) =
                ((heap (((4194304 + i.val / 4) / 2 ^ (3 + o)) ^^^ 1)).extractLsb' 0 192).extractLsb' (64 * k) 64 := by
              intro k hk; rw [hbandA o ho3 k hk]; apply BitVec.eq_of_getLsbD_eq; intro b hb
              simp [hb, show 64 * k + b < 192 by omega]
            rw [getByte_of_words t (recBase + 200 + 24 * o) (w := 3) _ (by omega) (by omega) hba' off (by omega)]
            exact (bytesOf192_getD _ off hoff).symm
          · by_cases h296 : j < 296
            · rw [hget_app_l _ _ _ _ (by simp only [List.length_append]; rw [hlen_salt, hlen_dig, hlen_b192, hlen_q, hlen_a, hlen_p48]; omega)]
              rw [hget_app_r _ _ _ _ (by rw [List.length_append, List.length_append, List.length_append, List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q, hlen_a]; omega)]
              rw [show ((saltBytes salt ++ digestBytes _ ++ bytesOf192 _ ++ _ ++ _).length) = 272 by
                rw [List.length_append, List.length_append, List.length_append, List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q, hlen_a]]
              rw [show recBase + j = recBase + 272 + (j - 272) by omega]
              simpa [List.range_succ] using pack48s_byte_eq t recBase _ _ _ _ hal (by omega)
                hp48_0 hp48_1 hp48_2 (j - 272) (by omega)
            · let jb := (j - 296) / 24
              let off := (j - 296) % 24
              have hjb : jb < 8 := by omega
              have hoff : off < 24 := Nat.mod_lt _ (by decide)
              have hj_eq : j - 296 = 24 * jb + off := by dsimp only [jb, off]; omega
              have hb_sel : ((List.range 8).flatMap fun j' =>
                  bytesOf192 ((heap (((4194304 + i.val / 4) / 2 ^ (6 + j')) ^^^ 1)).extractLsb' 0 192)).getD (j - 296) 0 =
                  (bytesOf192 ((heap (((4194304 + i.val / 4) / 2 ^ (6 + jb)) ^^^ 1)).extractLsb' 0 192)).getD off 0 := by
                let f : Nat → List Byte := fun j' =>
                  bytesOf192 ((heap (((4194304 + i.val / 4) / 2 ^ (6 + j')) ^^^ 1)).extractLsb' 0 192)
                have hfm : ((List.range 8).flatMap f) = f 0 ++ (f 1 ++ (f 2 ++ (f 3 ++ (f 4 ++ (f 5 ++ (f 6 ++ f 7)))))) := by
                  simp [List.range_succ, List.append_assoc]
                rw [show ((List.range 8).flatMap fun j' => _) = (List.range 8).flatMap f from rfl, hfm]
                have hf (n : Nat) : (f n).length = 24 := hlen_b192 _
                rw [hj_eq]
                interval_cases jb
                · rw [hget_app_l _ _ _ _ (by rw [hf 0]; omega)]; simp [f]
                · rw [hget_app_r _ _ _ _ (by rw [hf 0]; omega), hf 0, hget_app_l _ _ _ _ (by rw [hf 1]; omega)]; congr 1; omega
                · rw [hget_app_r _ _ _ _ (by rw [hf 0]; omega), hf 0, hget_app_r _ _ _ _ (by rw [hf 1]; omega), hf 1, hget_app_l _ _ _ _ (by rw [hf 2]; omega)]; congr 1; omega
                · rw [hget_app_r _ _ _ _ (by rw [hf 0]; omega), hf 0, hget_app_r _ _ _ _ (by rw [hf 1]; omega), hf 1, hget_app_r _ _ _ _ (by rw [hf 2]; omega), hf 2, hget_app_l _ _ _ _ (by rw [hf 3]; omega)]; congr 1; omega
                · rw [hget_app_r _ _ _ _ (by rw [hf 0]; omega), hf 0, hget_app_r _ _ _ _ (by rw [hf 1]; omega), hf 1, hget_app_r _ _ _ _ (by rw [hf 2]; omega), hf 2, hget_app_r _ _ _ _ (by rw [hf 3]; omega), hf 3, hget_app_l _ _ _ _ (by rw [hf 4]; omega)]; congr 1; omega
                · rw [hget_app_r _ _ _ _ (by rw [hf 0]; omega), hf 0, hget_app_r _ _ _ _ (by rw [hf 1]; omega), hf 1, hget_app_r _ _ _ _ (by rw [hf 2]; omega), hf 2, hget_app_r _ _ _ _ (by rw [hf 3]; omega), hf 3, hget_app_r _ _ _ _ (by rw [hf 4]; omega), hf 4, hget_app_l _ _ _ _ (by rw [hf 5]; omega)]; congr 1; omega
                · rw [hget_app_r _ _ _ _ (by rw [hf 0]; omega), hf 0, hget_app_r _ _ _ _ (by rw [hf 1]; omega), hf 1, hget_app_r _ _ _ _ (by rw [hf 2]; omega), hf 2, hget_app_r _ _ _ _ (by rw [hf 3]; omega), hf 3, hget_app_r _ _ _ _ (by rw [hf 4]; omega), hf 4, hget_app_r _ _ _ _ (by rw [hf 5]; omega), hf 5, hget_app_l _ _ _ _ (by rw [hf 6]; omega)]; congr 1; omega
                · rw [hget_app_r _ _ _ _ (by rw [hf 0]; omega), hf 0, hget_app_r _ _ _ _ (by rw [hf 1]; omega), hf 1, hget_app_r _ _ _ _ (by rw [hf 2]; omega), hf 2, hget_app_r _ _ _ _ (by rw [hf 3]; omega), hf 3, hget_app_r _ _ _ _ (by rw [hf 4]; omega), hf 4, hget_app_r _ _ _ _ (by rw [hf 5]; omega), hf 5, hget_app_r _ _ _ _ (by rw [hf 6]; omega), hf 6]; congr 1; omega
              rw [hget_app_r _ _ _ _ (by rw [List.length_append, List.length_append, List.length_append, List.length_append, List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q, hlen_a, hlen_p48]; omega)]
              rw [show ((saltBytes salt ++ digestBytes _ ++ bytesOf192 _ ++ _ ++ _ ++ _).length) = 296 by
                rw [List.length_append, List.length_append, List.length_append, List.length_append, List.length_append, hlen_salt, hlen_dig, hlen_b192, hlen_q, hlen_a, hlen_p48]]
              rw [hb_sel, show recBase + j = recBase + 296 + 24 * jb + off by omega]
              have hbb' : ∀ k < 3, t.getMem (BitVec.ofNat 64 (recBase + 296 + 24 * jb + 8 * k)) =
                  ((heap (((4194304 + i.val / 4) / 2 ^ (6 + jb)) ^^^ 1)).extractLsb' 0 192).extractLsb' (64 * k) 64 := by
                intro k hk; rw [hbandB jb hjb k hk]; apply BitVec.eq_of_getLsbD_eq; intro b hb
                simp [hb, show 64 * k + b < 192 by omega]
              rw [getByte_of_words t (recBase + 296 + 24 * jb) (w := 3) _ (by omega) (by omega) hbb' off (by omega)]
              exact (bytesOf192_getD _ off hoff).symm

private theorem getMem_of_view {u s : MachineState} {a : Word} (ha : a.toNat % 8 = 0)
    (hv : memoryView u (a.toNat / 8) = memoryView s (a.toNat / 8)) :
    u.getMem a = s.getMem a := by
  have hrep : wordAddress (a.toNat / 8) = a := by
    unfold wordAddress
    rw [show 8 * (a.toNat / 8) = a.toNat by omega]
    exact BitVec.ofNat_toNat 64 a
  change u.getMem (wordAddress (a.toNat / 8)) = s.getMem (wordAddress (a.toNat / 8)) at hv
  rwa [hrep] at hv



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


private theorem align_le_self (a : Nat) (ha : a < 2 ^ 64) :
    (alignToDword (BitVec.ofNat 64 a)).toNat ≤ a := by
  change (BitVec.ofNat 64 a &&& BitVec.ofNat 64 (2 ^ 64 - 8)).toNat ≤ a
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  exact Nat.and_le_left

private theorem align_eq_div_mul (a : Nat) (ha : a < 2 ^ 64) :
    (alignToDword (BitVec.ofNat 64 a)).toNat = (a / 8) * 8 := by
  have hbv : alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 ((a / 8) * 8) := by
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have hmask : (~~~(7#64)).getLsbD bit = decide (3 ≤ bit) := by
      simp only [BitVec.getLsbD_not, hbit, decide_true, Bool.true_and]
      have : (7#64).getLsbD bit = decide (bit < 3) := by
        rw [BitVec.getLsbD_ofNat]; simp only [hbit, decide_true, Bool.true_and]
        by_cases h3 : bit < 3
        · interval_cases bit <;> decide
        · simp [h3]; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 7 < 2^3) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [this]; by_cases h3 : bit < 3 <;> simp [h3, show (3 ≤ bit ↔ ¬ bit < 3) by omega]
    change (BitVec.ofNat 64 a &&& ~~~(7#64)).getLsbD bit = _
    rw [BitVec.getLsbD_and, hmask, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp only [hbit, decide_true, Bool.true_and]
    by_cases h3 : bit < 3
    · have : ((a / 8) * 8).testBit bit = false := by
        rw [show ((a / 8) * 8) = (a / 8) <<< 3 by rw [Nat.shiftLeft_eq], Nat.testBit_shiftLeft]; simp [h3]
      simp [show ¬ 3 ≤ bit by omega, this]
    · have : ((a / 8) * 8).testBit bit = a.testBit bit := by
        rw [show ((a / 8) * 8) = (a >>> 3) <<< 3 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow],
            Nat.testBit_shiftLeft, Nat.testBit_shiftRight]; simp [show 3 ≤ bit by omega, show 3 + (bit - 3) = bit by omega]
      simp [show 3 ≤ bit by omega, this]
  have := congrArg BitVec.toNat hbv
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this

private theorem replay_marks_zero_fix (td : Commit.TD) (p : Positions) (nz : 0 < p.card)
    (t : MachineState) (heap : W64.ReplayStep.Heap) (hm : W64.ReplayStep.MemoryAt (W64.Initial.beginAt td p) t heap)
    (j : Nat) (hj : j < 256) :
    t.getByte (BitVec.ofNat 64 (4096 + 256 + j)) = 0 := by
  have hword : t.getMem (alignToDword (BitVec.ofNat 64 (4096 + 256 + j))) = 0 := by
    let a := (alignToDword (BitVec.ofNat 64 (4096 + 256 + j))).toNat
    have ha_le : a ≤ 4096 + 256 + j := align_le_self (4096 + 256 + j) (by omega)
    have ha_eq : a = ((4096 + 256 + j) / 8) * 8 := align_eq_div_mul (4096 + 256 + j) (by omega)
    have ha_ge : 4096 ≤ a := by omega
    have halg : a % 8 = 0 := by omega
    have hb_out := hm.outside a 8 (by omega) (Or.inl (by change a + 8 ≤ 8 * 536871428; omega)) (Or.inr (by omega))
    have habove := W64.Initial.above td p nz a 8 (by omega) (by omega)
    have hrep : BitVec.ofNat 64 a = alignToDword (BitVec.ofNat 64 (4096 + 256 + j)) := BitVec.ofNat_toNat 64 _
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
    apply BitVec.eq_of_toNat_eq
    have hsum : (∑ b ∈ Finset.range 8, (inputByte K1Artifact.submission .opening (td, p) (a + b)).toNat * 2 ^ (8 * b)) = 0 := by
      apply Finset.sum_eq_zero; intro b hb; rw [hzero b (Finset.mem_range.mp hb)]; exact Nat.zero_mul _
    rw [BitVec.toNat_ofNat, hsum]; rfl
  unfold MachineState.getByte
  rw [hword]; unfold extractByte; apply BitVec.eq_of_toNat_eq; simp

/-! ### Canonical replay fixed-oracle invariant (`rebuilt o td p`) -/

private theorem keyBlock_zero_of_ge4 (k : BitVec 192) (j : Nat) (h4 : 4 ≤ j) :
    GroupedOpening.keyBlock k j = 0 := by
  unfold GroupedOpening.keyBlock
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_extractLsb']
  simp only [hb, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp

private theorem readSalt128_eq_of_words (u : MachineState) (base : Word) (v : BitVec 128)
    (h : ∀ k < 2, u.getMem (base + BitVec.ofNat 64 (8 * k)) = v.extractLsb' (64 * k) 64) :
    readSalt128 u base = v := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have h1 := readSalt128_extract u base (b / 64) (by omega)
  rw [h (b / 64) (by omega)] at h1
  have h2 := congrArg (fun w : Word => w.getLsbD (b % 64)) h1
  simpa [BitVec.getLsbD_extractLsb', Nat.mod_lt b (by decide : 0 < 64), Nat.div_add_mod, hb] using h2

private theorem salt_slice_eq_c7 (o : Oracle) (vt : Commit.TD) (i : Index) (u : MachineState)
    (hrep : ∀ j : Fin 25, memoryView u (192 + j.val) = replyWords (chainReply o (keyOf vt) i) j) :
    readSalt128 u (readAt i) = c7SaltOf o vt i := by
  let rk : Fin 11 := ⟨GroupedOpening.rank i.val, Nat.mod_lt _ (by decide)⟩
  have hslot_eq : offAt i = 8 * saltSlot rk := by
    unfold offAt saltSlot; dsimp only [rk]
    by_cases h0 : GroupedOpening.rank i.val = 0
    · simp [h0]
    · by_cases h1 : GroupedOpening.rank i.val = 1
      · simp [h0, h1]
      · simp [h0, h1]; omega
  apply readSalt128_eq_of_words
  intro k hk
  have haddr : readAt i + BitVec.ofNat 64 (8 * k) = wordAddress (192 + (saltSlot rk + k)) := by
    unfold readAt wordAddress; rw [hslot_eq, ← BitVec.ofNat_add]; congr 1; omega
  rw [haddr]
  have hsb := salt_slot_bound rk
  have hm := hrep ⟨saltSlot rk + k, by omega⟩
  have hss := congrFun (salt_slice_eq (chainReply o (keyOf vt) i) rk) ⟨k, hk⟩
  change memoryView u (192 + (saltSlot rk + k)) = _
  rw [hm]
  change saltSlice (replyWords (chainReply o (keyOf vt) i)) rk ⟨k, hk⟩ = _
  rw [hss]; rfl

private theorem c7HeapOf_lt (o : Oracle) (vt : Commit.TD) (n : Nat) (hn : n < 4194304) :
    c7HeapOf o vt n = vt.extractLsb' (256 * n) 256 := by
  unfold c7HeapOf; exact ite_eq_right (by omega)

private theorem c7HeapOf_ge (o : Oracle) (vt : Commit.TD) (g : Nat) :
    c7HeapOf o vt (4194304 + g) = quartetNode g (trapdoorGroupReply vt g) := by
  unfold c7HeapOf; rw [ite_eq_left (by omega), show 4194304 + g - 4194304 = g by omega]

private theorem replay_fixed_data (o : Oracle) (td : Commit.TD) (p : Positions) (nz : 0 < p.card) :
    let t := rebuilt o td p
    let vt := virtual o td p
    (∀ j : Fin 3, t.getMem (BitVec.ofNat 64 (9126809632 + 8 * (1 + j.val))) = (keyOf vt).extractLsb' (64 * j.val) 64) ∧
    (∀ j, 4 ≤ j → j < 25 → memoryView t (128 + j) = 0) ∧
    (∀ g, g < 4194304 → ∀ m (hm : m < 25),
      memoryView t (GroupedOpening.replyWord g + m) = replyWords (trapdoorGroupReply vt g) ⟨m, hm⟩) ∧
    (∀ n, 1 ≤ n → n < 4194304 → ∀ k < 4,
      t.getMem (BitVec.ofNat 64 (4294971424 + 32 * n + 8 * k)) = (c7HeapOf o vt n).extractLsb' (64 * k) 64) ∧
    Has240 (c7HeapOf o vt) (p.sort (· ≤ ·)) := by
  let u := W64.ReplayStep.fixedPositions o p p.card 0 (beginAt td p)
  have hobs := replay_counted o td p
  have hit_t : rebuilt o td p ∈ support (rebuilding td p) := by
    apply writer_support (o.world.withAddCost Oracle.callCost) _ (rebuilt o td p, (51 * p.card : Nat))
    change (_, _) ∈ support (o.run (rebuilding td p)); rw [hobs]; simp
  have ran_u : u ∈ support (W64.ReplayStep.positions p p.card 0 (beginAt td p)) := by
    apply writer_support (o.world.withAddCost Oracle.callCost) _ (u, (51 * p.card : Nat))
    change (_, _) ∈ support (o.run (W64.ReplayStep.positions p p.card 0 (beginAt td p)))
    rw [W64.ReplayStep.counted_positions]; simp [u]
  obtain ⟨fin, keep, heap, hm⟩ := post_positions _ _ u p p.card 0 (by omega)
    (W64.Handoff.start td p nz) _ (W64.Initial.cells td p nz) (W64.Initial.index td p nz) ran_u
  obtain ⟨h240, hm240, has240⟩ := positions_h240 _ _ u p p.card 0 (by omega)
    (W64.Handoff.start td p nz) _ (W64.Initial.cells td p nz) (W64.Initial.index td p nz) []
    (fun _ h => absurd h List.not_mem_nil) ran_u
  have hsnap : virtualTd (W64.ReplayStep.returned u) = virtual o td p := W64.Handoff.snapshot o td p nz
  have rel := W64.Handoff.relation td p nz u heap hm keep (W64.Handoff.final_cursor _ _ fin)
  rw [hsnap] at rel
  have hmem_t (a : Word) : (rebuilt o td p).getMem a = (W64.ReplayStep.returned u).getMem a := by
    change (W64.ReplayStep.midState u).mem a = (W64.ReplayStep.returned u).mem a
    exact congrFun (W64.ReplayStep.return_mem u) a
  have hvis_ge (a : Nat) (hlo : 352 ≤ a) (hal : a % 8 = 0) (hhi : a < 2 ^ 64) :
      W64.WriterFrame.visible (BitVec.ofNat 64 a) := by
    constructor
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi]; exact hal
    · right; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi]; exact hlo
  have hmem_orig (a : Nat) (hlo : 352 ≤ a) (hal : a % 8 = 0) (hhi : a < 2 ^ 64) :
      (rebuilt o td p).getMem (BitVec.ofNat 64 a) = (orig (virtual o td p) p).getMem (BitVec.ofNat 64 a) := by
    rw [hmem_t]
    have h1 := rel.mem _ (hvis_ge a hlo hal hhi)
    change (W64.ReplayStep.returned u).getMem _ = (W64.WriterFrame.pre6 (orig (virtual o td p) p)).mem _ at h1
    rw [W64.WriterFrame.pre6_mem] at h1; exact h1
  have hnode_eq (n : Nat) (hn : n < 4194304) :
      (c7HeapOf o (virtual o td p) n) =
        readBuffer (W64.ReplayStep.returned u) (GroupedOpening.trapdoorBase + 32 * n) 32 := by
    rw [c7HeapOf_lt o (virtual o td p) n hn, ← hsnap]
    have h := virtual_slice (W64.ReplayStep.returned u) (32 * n) 32 (by change 32 * n + 32 ≤ 5100273664; omega)
    simpa [show 8 * (32 * n) = 256 * n by omega] using h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hlo : 352 ≤ 9126809632 + 8 * (1 + j.val) := by omega
    rw [hmem_orig _ hlo (by omega) (by omega)]
    have hfit : 4831838216 + 8 * j.val + 8 ≤ 5100273664 := by have := j.isLt; omega
    have hslice := GroupedOpening.input_trapdoor_slice K1Artifact.submission GroupedOpening.actual_layout
      (virtual o td p) p (4831838216 + 8 * j.val) 8 hfit
    have haddr : 9126809632 + 8 * (1 + j.val) = GroupedOpening.trapdoorBase + (4831838216 + 8 * j.val) := by
      change 9126809632 + 8 * (1 + j.val) = 4294971424 + (4831838216 + 8 * j.val); omega
    have hw := (GroupedOpening.word_at (orig (virtual o td p) p) (9126809632 + 8 * (1 + j.val)) (by omega)).symm
    rw [hw, haddr]
    refine hslice.trans ?_
    unfold keyOf
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    have hj : j.val < 3 := j.isLt
    have haux : ∀ {w : Nat} (x : BitVec w),
        (x.extractLsb' (8 * (4831838216 + 8 * j.val)) (8 * 8)).getLsbD b =
          ((x.extractLsb' (8 * 4831838216) 192).extractLsb' (64 * j.val) 64).getLsbD b := by
      intro w x
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
      simp only [hb, show b < 64 by omega, show 64 * j.val + b < 192 by omega, decide_true, Bool.true_and]
      exact congrArg x.getLsbD (by omega)
    exact haux (virtual o td p)
  · intro j h4 h25
    change (rebuilt o td p).getMem (wordAddress (128 + j)) = 0
    unfold wordAddress
    rw [hmem_orig _ (by omega) (by omega) (by omega)]
    exact orig_mem_zero_key_pad (virtual o td p) p j h4 h25
  · intro g hg m hm'
    change (rebuilt o td p).getMem (BitVec.ofNat 64 (8 * (GroupedOpening.replyWord g + m))) = _
    have hge352 : 352 ≤ 8 * (GroupedOpening.replyWord g + m) := by
      unfold GroupedOpening.replyWord GroupedOpening.blockWord; omega
    have hlt64 : 8 * (GroupedOpening.replyWord g + m) < 2 ^ 64 := by
      unfold GroupedOpening.replyWord GroupedOpening.blockWord; omega
    rw [hmem_orig _ hge352 (Nat.mul_mod_right 8 _) hlt64]
    exact memoryView_of_trapdoor_reply (virtual o td p) p g hg m hm'
  · intro n _ hn k hk
    have hmem_ret : (rebuilt o td p).getMem (BitVec.ofNat 64 (4294971424 + 32 * n + 8 * k)) =
        (W64.ReplayStep.returned u).getMem (BitVec.ofNat 64 (4294971424 + 32 * n + 8 * k)) := hmem_t _
    rw [hmem_ret, hnode_eq n hn]
    have hw := GroupedOpening.word_at (W64.ReplayStep.returned u) (4294971424 + 32 * n + 8 * k) (by omega)
    rw [← hw]
    have htb : GroupedOpening.trapdoorBase = 4294971424 := by unfold GroupedOpening.trapdoorBase LENGTH; decide
    rw [htb]
    have hsub := read_buffer_slice (W64.ReplayStep.returned u) (4294971424 + 32 * n) 32 (8 * k) 8 (by omega)
    rw [show 4294971424 + 32 * n + 8 * k = 4294971424 + 32 * n + 8 * k from rfl] at *
    simpa [show 8 * (8 * k) = 64 * k by omega, show 8 * 8 = 64 by decide] using hsub.symm
  · intro i hmem l hl2 hl5
    have hpos_n : ((4194304 + i.val / 4) / 2 ^ l) ^^^ 1 < 4194304 := by
      have hi' : i.val < 16777216 := i.isLt
      have hc : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> (rw [nat_xor_one]; split <;> omega)
    have hnd := hm240.nodes _ hpos_n
    rw [hnode_eq _ hpos_n]
    have hret_nd : readBuffer (W64.ReplayStep.returned u) (GroupedOpening.trapdoorBase + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)) 32 =
        h240 (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) := by
      have htb : GroupedOpening.trapdoorBase = 4294971424 := by unfold GroupedOpening.trapdoorBase LENGTH; decide
      rw [← hnd]; unfold nodeDigest
      have heq_a : GroupedOpening.trapdoorBase + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) =
          8 * treeWord (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) := by rw [htb]; unfold treeWord; omega
      rw [heq_a]; exact read_buffer_memory_congr (W64.ReplayStep.returned u) u (W64.ReplayStep.return_mem u) _ _
    rw [hret_nd]
    rw [List.nil_append, W64.ReplayStep.all_entries] at has240
    exact has240 i hmem l hl2 hl5

/-! ### Fixed-oracle loop invariant and deterministic iteration -/

structure FixedIterInv (o : Oracle) (vt : Commit.TD) (p : Positions) (s0 : MachineState)
    (ord : Nat) (bs : List Bool) (s : MachineState) : Prop extends
    IterInv p (c7HeapOf o vt) s0 ord bs s where
  keys : KeyWords s (keyOf vt)
  group_replies : ∀ g, g < 4194304 → ∀ m (hm : m < 25),
    memoryView s (GroupedOpening.replyWord g + m) = replyWords (trapdoorGroupReply vt g) ⟨m, hm⟩
  prev_recs : ∀ j, j < 488 * ord →
    s.getByte (BitVec.ofNat 64 (proofBaseC7 + j)) =
      (((p.sort (· ≤ ·)).take ord).flatMap
        (fun idx => c7RecPrefixReal (c7LeavesOf o vt) (c7HeapOf o vt) idx (c7SaltOf o vt idx))).getD j 0

private theorem c7_epi_fixed (o : Oracle) (td : Commit.TD) (p : Positions) (nz : 0 < p.card)
    (hK : p.card ≤ 16777216) (fuel : Nat) :
    let vt := virtual o td p
    ∃ s0 : MachineState,
      execute img (21 + fuel) (rebuilt o td p) true =
        (do let z ← execute img fuel s0 true; return z.charge 24 0) ∧
      FixedIterInv o vt p s0 0 [] s0 ∧
      Has240 (c7HeapOf o vt) (p.sort (· ≤ ·)) := by
  let vt := virtual o td p
  let t_rep := rebuilt o td p
  have hobs := replay_counted o td p
  have hit_t : t_rep ∈ support (rebuilding td p) := by
    apply writer_support (o.world.withAddCost Oracle.callCost) _ (t_rep, (51 * p.card : Nat))
    change (_, _) ∈ support (o.run (rebuilding td p)); rw [hobs]; simp [t_rep]
  have hp := replay_post td p nz t_rep hit_t
  obtain ⟨hkeys_rep, hpad_rep, hgrp_rep, hheap_rep, h240_rep⟩ := replay_fixed_data o td p nz
  obtain ⟨t1, hrun1, hpc1, h19_1, hcp1, hmem1, hreg1⟩ :=
    epi10_run t_rep hp.pc hp.x10 hp.x22 hp.x19 (11 + fuel)
  have h8_1 : t1.getReg .x8 = t1.getReg .x17 - BitVec.ofNat 64 (8 * p.card) := by
    rw [hreg1 .x8 (by decide) (by decide) (by decide),
        hreg1 .x17 (by decide) (by decide) (by decide), hp.x8, hp.x17]
    unfold indexAt
    rw [show 8 * 0 = 0 by omega, Nat.add_zero, BitVec.ofNat_add, BitVec.add_sub_cancel]
  have h15_1 : t1.getReg .x15 = BitVec.ofNat 64 proofBaseC7 :=
    (hreg1 .x15 (by decide) (by decide) (by decide)).trans hp.x15
  obtain ⟨s0, hrun2, hpc2, h25_2, h9_2, h1_2, h4_2, h20_2, hmem2, hreg2⟩ :=
    init_stream_run t1 p.card proofBaseC7 hK (by unfold proofBaseC7; omega) h8_1 h15_1 hpc1 fuel
  have hfull : execute img (21 + fuel) t_rep true =
      (do let z ← execute img fuel s0 true; return z.charge 24 0) := by
    rw [show 21 + fuel = 10 + (11 + fuel) by omega, hrun1, hrun2]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp only [Execution.charge]; congr 1 <;> omega
  have hmem_s (a : Word) (h1 : a ≠ 1032) (h2 : a ≠ 1040) (h3 : a ≠ 1048) :
      s0.getMem a = t_rep.getMem a := by
    change s0.mem a = t_rep.mem a; rw [hmem2]; exact hmem1 a h1 h2 h3
  have hreg_s (q : Reg) (h1 : q ≠ .x1) (h4 : q ≠ .x4) (h7 : q ≠ .x7) (h9 : q ≠ .x9)
      (h19 : q ≠ .x19) (h20 : q ≠ .x20) (h25 : q ≠ .x25) (h31 : q ≠ .x31) :
      s0.getReg q = t_rep.getReg q :=
    (hreg2 q h1 h4 h7 h9 h20 h25).trans (hreg1 q h1 h19 h31)
  have hbuf : BitBuf s0 (proofBaseC7 + 488 * p.card) [] := by
    refine ⟨by unfold proofBaseC7; omega, ?_, ?_, h1_2, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · simp only [List.length_nil]; unfold proofBaseC7 MEMORY_BYTES; omega
    · simpa only [List.length_nil, Nat.zero_div, Nat.mul_zero, Nat.add_zero] using h20_2
    · change s0.getReg .x4 = 0; exact h4_2
  obtain ⟨h240_raw, hm240_raw, _⟩ := hp.h240
  have hxor_429 : (4294971424 : Word) ^^^ 4096 = 4294967328 := by decide
  have hinv_base : IterInv p (c7HeapOf o vt) s0 0 [] s0 := by
    refine ⟨by omega, hK, by rw [ite_eq_left nz]; exact hpc2,
      h25_2.trans ((hreg1 .x9 (by decide) (by decide) (by decide)).trans hp.x9),
      h9_2.trans (by rw [hreg1 .x9 (by decide) (by decide) (by decide), hreg1 .x26 (by decide) (by decide) (by decide), hp.x9, hp.x26]; exact hxor_429),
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
      ?_, hbuf, rfl, ?_, ?_, ?_⟩
    · intro e he h hh
      apply Eq.trans _ (hp.table e he h hh)
      unfold memoryView wordAddress
      exact hmem_s _
        (fun eq => by have := congrArg BitVec.toNat eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [tableWord]; omega)] at this; simp only [tableWord] at this; change _ = 1032 at this; omega)
        (fun eq => by have := congrArg BitVec.toNat eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [tableWord]; omega)] at this; simp only [tableWord] at this; change _ = 1040 at this; omega)
        (fun eq => by have := congrArg BitVec.toNat eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [tableWord]; omega)] at this; simp only [tableWord] at this; change _ = 1048 at this; omega)
    · intro j hj
      unfold indexAt
      exact (hmem_s _
        (fun eq => by have := congrArg BitVec.toNat eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change _ = 1032 at this; omega)
        (fun eq => by have := congrArg BitVec.toNat eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change _ = 1040 at this; omega)
        (fun eq => by have := congrArg BitVec.toNat eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change _ = 1048 at this; omega)).trans (hp.indices j hj)
    · intro j hj
      have hm0 : markOf ((p.sort (· ≤ ·)).take 0) (256 + j) = false := by simp [markOf]
      rw [hm0]; simp only [Bool.false_eq_true, ite_false]
      have hbyte_eq : s0.getByte (BitVec.ofNat 64 (4096 + 256 + j)) =
          t_rep.getByte (BitVec.ofNat 64 (4096 + 256 + j)) := by
        unfold MachineState.getByte
        have hge : 4096 ≤ (alignToDword (BitVec.ofNat 64 (4096 + 256 + j))).toNat := by
          have hall : (List.range 256).all (fun k => decide (4096 ≤ (4096 + 256 + k) &&& (2 ^ 64 - 8))) = true := by decide
          change 4096 ≤ (BitVec.ofNat 64 _ &&& BitVec.ofNat 64 (2 ^ 64 - 8)).toNat
          rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact of_decide_eq_true ((List.all_eq_true.mp hall) j (List.mem_range.mpr hj))
        have hne (c : Word) (hc : c.toNat < 4096) :
            alignToDword (BitVec.ofNat 64 (4096 + 256 + j)) ≠ c :=
          fun eq => by have := congrArg BitVec.toNat eq; omega
        rw [hmem_s _ (hne 1032 (by decide)) (hne 1040 (by decide)) (hne 1048 (by decide))]
      exact hbyte_eq.trans (replay_marks_zero_fix td p nz t_rep h240_raw hm240_raw j hj)
    · intro n hn1 hn2 k hk
      exact (hmem_s _
        (fun eq => by have := congrArg BitVec.toNat eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change _ = 1032 at this; omega)
        (fun eq => by have := congrArg BitVec.toNat eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change _ = 1040 at this; omega)
        (fun eq => by have := congrArg BitVec.toNat eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change _ = 1048 at this; omega)).trans
        (hheap_rep n hn1 hn2 k hk)
  refine ⟨s0, hfull, ⟨hinv_base, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩, h240_rep⟩
  · intro j hj1 hj25
    by_cases h4 : j < 4
    · change s0.getMem (BitVec.ofNat 64 (8 * (128 + j))) = GroupedOpening.keyBlock (keyOf vt) j
      have h1024 : 8 * (128 + j) = 1024 + 8 * j := by omega
      rw [h1024]
      have hm_eq : s0.getMem (BitVec.ofNat 64 (1024 + 8 * j)) = t1.getMem (BitVec.ofNat 64 (1024 + 8 * j)) := by
        change s0.mem _ = t1.mem _; rw [hmem2]
      rw [hm_eq, hcp1 j hj1 h4]
      have := hkeys_rep ⟨j - 1, by omega⟩
      rw [show 1 + (j - 1) = j by omega] at this
      exact this
    · change s0.getMem (wordAddress (128 + j)) = GroupedOpening.keyBlock (keyOf vt) j
      rw [keyBlock_zero_of_ge4 (keyOf vt) j (by omega)]
      have hne (c : Nat) (hc : c < 1056) : wordAddress (128 + j) ≠ BitVec.ofNat 64 c := by
        intro eq; have := congrArg BitVec.toNat eq
        unfold wordAddress at this
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
      exact (hmem_s _ (hne 1032 (by decide)) (hne 1040 (by decide)) (hne 1048 (by decide))).trans
        (hpad_rep j (by omega) hj25)
  · intro g hg m hm'
    unfold memoryView wordAddress
    have hge : 1056 ≤ 8 * (GroupedOpening.replyWord g + m) := by
      unfold GroupedOpening.replyWord GroupedOpening.blockWord; omega
    have hlt : 8 * (GroupedOpening.replyWord g + m) < 2 ^ 64 := by
      unfold GroupedOpening.replyWord GroupedOpening.blockWord; omega
    have hne (c : Nat) (hc : c < 1056) : BitVec.ofNat 64 (8 * (GroupedOpening.replyWord g + m)) ≠ BitVec.ofNat 64 c := by
      intro eq; have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at this
      omega
    exact (hmem_s _ (hne 1032 (by decide)) (hne 1040 (by decide)) (hne 1048 (by decide))).trans
      (hgrp_rep g hg m hm')

private theorem c7_iter_fixed (o : Oracle) (vt : Commit.TD) (p : Positions) (s0 s : MachineState)
    (ord : Nat) (hord : ord < p.card) (bs : List Bool)
    (h240 : Has240 (c7HeapOf o vt) (p.sort (· ≤ ·)))
    (inv : FixedIterInv o vt p s0 ord bs s) (fuel : Nat) :
    let i := posAt p ord
    let stepCyc := 22 + chainCycles i + 79 + bandBCyc (bs.length % 64)
    let stepCalls := 1 + chainCalls i
    ∃ t : MachineState,
      fixedOracleRun o (execute img (15 + chainSteps i + 79 + bandBCyc (bs.length % 64) + fuel) s true) =
        (do let z ← fixedOracleRun o (execute img fuel t true)
            return z.charge stepCyc stepCalls) ∧
      FixedIterInv o vt p s0 (ord + 1) (bs ++ bandBTailsBits (c7HeapOf o vt) i) t := by
  let leaves := c7LeavesOf o vt
  let heap := c7HeapOf o vt
  have hK : p.card ≤ 16777216 := inv.card_le
  have hord_lt : ord < 16777216 := by omega
  let i := posAt p ord
  let recBase := proofBaseC7 + 488 * ord
  let outBase := proofBaseC7 + 488 * p.card
  have hMB : MEMORY_BYTES = 2 ^ 36 := by unfold MEMORY_BYTES; decide
  have hrec_al : recBase % 8 = 0 := by dsimp only [recBase]; unfold proofBaseC7; omega
  have hrec_lo : 13824430176 ≤ recBase := by dsimp only [recBase]; unfold proofBaseC7; omega
  have hrec_hi : recBase + 488 ≤ outBase := by dsimp only [recBase, outBase]; omega
  have hrec_hi_tab : recBase + 296 ≤ 68719411200 := by dsimp only [recBase]; unfold proofBaseC7; omega
  have hrec_hi_mem : recBase + 200 ≤ MEMORY_BYTES := by dsimp only [recBase]; unfold proofBaseC7; omega
  have hfit_bb : proofBaseC7 + 488 * p.card + 8 * ((bs.length + 334 + 63) / 64) + 64 ≤ MEMORY_BYTES := by
    have := inv.bs_len; unfold proofBaseC7; omega
  have hpos_eq : i = (p.sort (· ≤ ·))[ord]'(by rw [Finset.length_sort]; exact hord) := by
    dsimp only [i, posAt]; rw [dite_eq_left hord]; rfl
  have hord_eq : (p.sort (· ≤ ·)).take (ord + 1) = (p.sort (· ≤ ·)).take ord ++ [i] := by
    have hlt_len : ord < (p.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hord
    rw [List.take_add_one, List.getElem?_eq_getElem hlt_len, hpos_eq]; simp
  have hi_mem : i ∈ p.sort (· ≤ ·) := by
    have hlt_len : ord < (p.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hord
    rw [hpos_eq]; exact List.getElem_mem hlt_len
  have h240_i : ∀ l, 2 ≤ l → l ≤ 5 →
      (heap (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' 192 64 =
        (0 : BitVec 16) ++ (heap (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' 192 48 :=
    h240 i hi_mem
  have hhead := head_inv_post_run s i ord recBase hord_lt hrec_al hrec_hi_mem
    (by simpa only [hord, ite_true] using inv.pc) inv.x8 (inv.indices ord hord)
    inv.x21 inv.x24 inv.x2 inv.x5 inv.x11 inv.table
    (chainSteps i + 79 + bandBCyc (bs.length % 64) + fuel)
  have hhead_info := c7_head_post s i ord
    (by simpa only [hord, ite_true] using inv.pc) inv.x8 (inv.indices ord hord)
    inv.x24 inv.x2 inv.table
  let a11 := walkRows s (headRows 0)
  let reply := trapdoorGroupReply vt (i.val / 4)
  let y := o.permutation.symm reply
  let c := writeBits a11 (BitVec.ofNat 64 recBase) y
  let h := walkRows c (postRows 0)
  have hq_eq : inverseQuery s i = reply := inverseQuery_eq_reply s i reply (inv.group_replies (i.val / 4) (by have hi : i.val < 16777216 := i.isLt; omega))
  have ha11_pc : a11.pc = address 4111 := hhead_info.1
  have ha11_mem : a11.mem = s.mem := hhead_info.2.1
  have ha11_18 : a11.getReg .x18 = wordAddress (nodeWordOf (i.val / 4 ^^^ 1)) := hhead_info.2.2.1
  have ha11_6 : a11.getReg .x6 = BitVec.ofNat 64 i.val := hhead_info.2.2.2.1
  have ha11_3 : a11.getReg .x3 = BitVec.ofNat 64 i.val <<< (8 : Nat) := hhead_info.2.2.2.2.1
  have ha11_30 : a11.getReg .x30 = wordAddress (tableWord (i.val % 4096)) := hhead_info.2.2.2.2.2.1
  have ha11_keep := hhead_info.2.2.2.2.2.2
  have hc_mem_out (a : Word) (hout : a.toNat < recBase ∨ recBase + 200 ≤ a.toNat) (ha : a.toNat % 8 = 0) :
      c.getMem a = s.getMem a := by
    have h := writeBits_getMem_outside a11 recBase y hrec_al (by omega) a hout ha
    have hc_eq : c = writeBits a11 (BitVec.ofNat 64 recBase) y := rfl
    exact (congrFun (congrArg MachineState.getMem hc_eq) a).trans (h.trans (by change a11.mem a = s.mem a; rw [ha11_mem]))
  have hc_pc : c.pc = address (4112 + 272 * 0) := by
    rw [show c = writeBits a11 (BitVec.ofNat 64 recBase) y from rfl, write_pc, ha11_pc]; rfl
  obtain ⟨_, hpc_h, hx10_h, hx12_h, hx13_h, hkeep_h, hmem_h⟩ := Layout2F.post_run c 0 (by decide) hc_pc
  have hreg_h (q : Reg) (h10 : q ≠ .x10) (h12 : q ≠ .x12) (h13 : q ≠ .x13) :
      h.getReg q = a11.getReg q :=
    (hkeep_h q h10 h12 h13).trans (writeBits_register a11 _ y q)
  have hmem_h_out (a : Word) (hout : a.toNat < recBase ∨ recBase + 200 ≤ a.toNat) (ha : a.toNat % 8 = 0) :
      h.getMem a = s.getMem a := by
    change h.mem a = s.mem a; rw [hmem_h]; exact hc_mem_out a hout ha
  have htab_h : TableAt h := by
    intro e he k hk
    have hb := tableWord_addr_bounds e k he hk
    exact (hmem_h_out _ (Or.inr (by omega)) hb.1).trans (inv.table e he k hk)
  have hkeys_h : KeyWords h (keyOf vt) := by
    intro j hj1 hj25
    unfold memoryView wordAddress
    have h128_lt : 8 * (128 + j) < 2 ^ 64 := by omega
    have h128_lo : 8 * (128 + j) < recBase := by dsimp only [recBase]; unfold proofBaseC7; omega
    exact (hmem_h_out (BitVec.ofNat 64 (8 * (128 + j))) (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h128_lt]; exact h128_lo))
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h128_lt]; omega)).trans (inv.keys j hj1 hj25)
  have hent : ChainEntry h i 0 :=
    ⟨by decide, by simpa using hpc_h, hx10_h, hx12_h,
     (hreg_h .x5 (by decide) (by decide) (by decide)).trans ((ha11_keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x5),
     (hreg_h .x11 (by decide) (by decide) (by decide)).trans ((ha11_keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x11),
     hx13_h,
     (hreg_h .x6 (by decide) (by decide) (by decide)).trans ha11_6,
     (hreg_h .x3 (by decide) (by decide) (by decide)).trans ha11_3,
     (hreg_h .x30 (by decide) (by decide) (by decide)).trans ha11_30,
     htab_h⟩
  let u := chainState o h i 0
  have hu_mem : u ∈ support (chainTrace h i 0) := by
    apply writer_support (o.world.withAddCost Oracle.callCost) _ (u, chainCalls i)
    change (_, _) ∈ support (o.run (chainTrace h i 0))
    rw [chain_fixed o (keyOf vt) h i 0 hent hkeys_h]; simp [u]
  obtain ⟨upc, u28, u30, ukeep, uview⟩ := chain_post h i 0 hent u hu_mem
  have u28_r : u.getReg .x28 = readAt i := u28.trans (Layout2F.tab_s_read i)
  have u_reg_s (q : Reg) (hq3 : q ≠ .x3) (hq6 : q ≠ .x6) (hq7 : q ≠ .x7) (hq10 : q ≠ .x10)
      (hq12 : q ≠ .x12) (hq13 : q ≠ .x13) (hq18 : q ≠ .x18) (hq28 : q ≠ .x28)
      (hq30 : q ≠ .x30) (hq31 : q ≠ .x31) : u.getReg q = s.getReg q :=
    (ukeep q hq3 hq7 hq10 hq28 hq30 hq31).trans
      ((hreg_h q hq10 hq12 hq13).trans (ha11_keep q hq6 hq7 hq10 hq12 hq13 hq28 hq30 hq18 hq3))
  have u_mem_s (a : Word) (ha : a.toNat % 8 = 0) (ha_hi : a.toNat < 2 ^ 36)
      (hlo_ch : a.toNat ≠ 1024) (hout_ch : a.toNat < 1536 ∨ 1736 ≤ a.toNat)
      (hout_rec : a.toNat < recBase ∨ recBase + 200 ≤ a.toNat) : u.getMem a = s.getMem a := by
    have hv := uview (a.toNat / 8) (by omega) (by omega) (by rcases hout_ch with h1 | h2 <;> omega)
    exact (getMem_of_view ha hv).trans (hmem_h_out a hout_rec ha)
  have htab_u : TableAt u := by
    intro e he k hk
    have hb := tableWord_addr_bounds e k he hk
    have hhi : (wordAddress (tableWord e + k)).toNat < 2 ^ 36 := by
      rw [tableWord_addr_toNat e k he hk]; unfold tableWord; omega
    exact (u_mem_s _ hb.1 hhi (by omega) (Or.inr (by omega)) (Or.inr (by omega))).trans (inv.table e he k hk)
  have htab_m : u.getHalfword (wordAddress (tableWord (i.val % 4096)) + signExtend12 12) =
      BitVec.ofNat 16 (32 * (i.val % 4)) := by
    have hm := entry_tabM u (i.val % 4096) (Nat.mod_lt _ (by decide)) htab_u
    rwa [show (i.val % 4096) % 4 = i.val % 4 by omega] at hm
  have hgrp_u : ∀ g, g < 4194304 → ∀ m (hm : m < 25),
      memoryView u (GroupedOpening.replyWord g + m) = replyWords (trapdoorGroupReply vt g) ⟨m, hm⟩ := by
    intro g hg m hm'
    have hlo_g : 4831842136 ≤ 8 * (GroupedOpening.replyWord g + m) := by
      unfold GroupedOpening.replyWord GroupedOpening.blockWord; omega
    have hhi_g : 8 * (GroupedOpening.replyWord g + m) < 9126809632 := by
      unfold GroupedOpening.replyWord GroupedOpening.blockWord; omega
    have htn : (wordAddress (GroupedOpening.replyWord g + m)).toNat = 8 * (GroupedOpening.replyWord g + m) := by
      unfold wordAddress; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact (u_mem_s _ (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans
      (inv.group_replies g hg m hm')
  have hsalt_u : ∀ k < 2, u.getMem (readAt i + BitVec.ofNat 64 (8 * k)) =
      (c7SaltOf o vt i).extractLsb' (64 * k) 64 := by
    have hsr : readSalt128 u (readAt i) = c7SaltOf o vt i :=
      salt_slice_eq_c7 o vt i u (chain_reply o (keyOf vt) h i 0 hent hkeys_h)
    intro k hk; rw [← hsr]; exact (readSalt128_extract u (readAt i) k hk).symm
  have hl0_u : ∀ k < 4, u.getMem (wordAddress (nodeWordOf (i.val / 4 ^^^ 1)) + BitVec.ofNat 64 (8 * k)) =
      (heap (4194304 + (i.val / 4 ^^^ 1))).extractLsb' (64 * k) 64 := by
    have hgx : i.val / 4 ^^^ 1 < 4194304 := by
      have hi' : i.val < 16777216 := i.isLt
      rw [nat_xor_one]; split <;> omega
    rw [show heap (4194304 + (i.val / 4 ^^^ 1)) = quartetNode (i.val / 4 ^^^ 1) (trapdoorGroupReply vt (i.val / 4 ^^^ 1)) from c7HeapOf_ge o vt _]
    exact readNode256_eq_quartetNode u (i.val / 4 ^^^ 1) hgx (trapdoorGroupReply vt (i.val / 4 ^^^ 1)) (hgrp_u _ hgx)
  obtain ⟨v, hrun_sw, hpc_v, hx6_v, hv_salt, hv_l1, hv_l2, hv_qsib, hv_bandA, hv_p48, hmem_v, hreg_v⟩ :=
    salt4_writer75_run u i recBase hrec_al hrec_lo hrec_hi_tab heap (c7SaltOf o vt i)
      (by simpa [address, wordPC] using upc)
      ((ukeep .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hreg_h .x6 (by decide) (by decide) (by decide)).trans ha11_6))
      ((u_reg_s .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x9)
      ((u_reg_s .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x19)
      ((u_reg_s .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x21)
      u28_r u30
      ((ukeep .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hreg_h .x18 (by decide) (by decide) (by decide)).trans ha11_18))
      hsalt_u hl0_u htab_m
      (fun l hl1 hl5 k hk => by
        have hi' : i.val < 16777216 := i.isLt
        have hlt : ((4194304 + i.val / 4) / 2 ^ l) ^^^ 1 < 4194304 := by
          have hc : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> (rw [nat_xor_one]; split <;> omega)
        have hpos_n : 1 ≤ ((4194304 + i.val / 4) / 2 ^ l) ^^^ 1 := by
          have hc : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> (rw [nat_xor_one]; split <;> omega)
        have ha_eq : (BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 8 * k)).toNat =
            4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 8 * k := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [u_mem_s _ (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))]
        exact inv.heap_words _ hpos_n hlt k hk)
      h240_i (bandBCyc (bs.length % 64) + fuel)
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
        have hout_r : recBase + 296 ≤ (BitVec.ofNat 64 (outBase + 8 * k)).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]; omega
        rw [hmem_v _ (Or.inr (Or.inl hout_r)),
            u_mem_s _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]; omega)
              (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]; have := inv.bs_len; dsimp only [outBase]; unfold proofBaseC7; omega)
              (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]; dsimp only [outBase]; unfold proofBaseC7; omega)
              (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]; dsimp only [outBase]; unfold proofBaseC7; omega))
              (Or.inr (by omega))]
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
  obtain ⟨t, hrun_bb, hbuf_t, hpc_t, hx21_t, hx8_t, ht_bandB, hmark_set, hmark_other, hmem_t, hreg_t⟩ :=
    bandB_run i.val ord p.card proofBaseC7 i.isLt hord hK rfl heap bs hfit_bb v hbuf_v hpc_v
      ((hreg_v_s .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x9)
      ((hreg_v_s .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x21)
      ((hreg_v_s .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x26)
      ((hreg_v_s .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x23)
      ((hreg_v_s .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x8)
      ((hreg_v_s .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x17)
      hx6_v hheap_v fuel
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
  have hbyte_t_before (a : Nat) (ha_lo : 4608 ≤ a) (ha_hi : a < recBase) :
      t.getByte (BitVec.ofNat 64 a) = s.getByte (BitVec.ofNat 64 a) := by
    unfold MachineState.getByte
    have halt_le : (alignToDword (BitVec.ofNat 64 a)).toNat ≤ a := align_le_self a (by omega)
    have halt_eq : (alignToDword (BitVec.ofNat 64 a)).toNat = (a / 8) * 8 := align_eq_div_mul a (by omega)
    have halt_ge : 4608 ≤ (alignToDword (BitVec.ofNat 64 a)).toNat := by omega
    have hmod : (alignToDword (BitVec.ofNat 64 a)).toNat % 8 = 0 := by omega
    have := hmem_t_s _ hmod (by omega) (Or.inl halt_ge) (by omega) (Or.inr (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
    rw [this]
  have hbyte_t_rec_kept (a : Nat) (ha_lo : recBase ≤ a) (ha_hi : a < recBase + 296)
      (hdisj : a < recBase + 72 ∨ recBase + 200 ≤ a ∨
        (recBase + 72 + 32 * (i.val % 4) ≤ a ∧ a < recBase + 72 + 32 * (i.val % 4) + 32)) :
      t.getByte (BitVec.ofNat 64 a) = v.getByte (BitVec.ofNat 64 a) := by
    unfold MachineState.getByte
    have halt_le : (alignToDword (BitVec.ofNat 64 a)).toNat ≤ a := align_le_self a (by omega)
    have halt_eq : (alignToDword (BitVec.ofNat 64 a)).toNat = (a / 8) * 8 := align_eq_div_mul a (by omega)
    have halt_ge : recBase ≤ (alignToDword (BitVec.ofNat 64 a)).toNat := by omega
    have hm_disj : (alignToDword (BitVec.ofNat 64 a)).toNat < 4096 + 256 + i.val / 65536 ∨
        4096 + 256 + i.val / 65536 + 1 ≤ (alignToDword (BitVec.ofNat 64 a)).toNat := by
      have hi' : i.val < 16777216 := i.isLt; right; omega
    have hm_al : alignToDword (BitVec.ofNat 64 a) ≠ alignToDword (BitVec.ofNat 64 (4096 + 256 + i.val / 65536)) := by
      intro eq; have hv := congrArg BitVec.toNat eq
      have hi' : i.val < 16777216 := i.isLt
      have hle := align_le_self (4096 + 256 + i.val / 65536) (by omega)
      have hdiv : i.val / 65536 < 256 := by omega
      have hrl : 13824430176 ≤ recBase := hrec_lo; omega
    rw [hmem_t _ hm_disj hm_al (Or.inl (by omega)) (Or.inl (by omega))]
  have hkeep_word_t_v (a : Nat) (ha_lo : recBase ≤ a) (ha_hi : a < recBase + 296) (hal : a % 8 = 0) :
      t.getMem (BitVec.ofNat 64 a) = v.getMem (BitVec.ofNat 64 a) := by
    have htn : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hm_disj : (BitVec.ofNat 64 a).toNat < 4096 + 256 + i.val / 65536 ∨
        4096 + 256 + i.val / 65536 + 1 ≤ (BitVec.ofNat 64 a).toNat := by
      have hi' : i.val < 16777216 := i.isLt; right; omega
    have hm_al : BitVec.ofNat 64 a ≠ alignToDword (BitVec.ofNat 64 (4096 + 256 + i.val / 65536)) := by
      intro eq; have hv := congrArg BitVec.toNat eq
      have hi' : i.val < 16777216 := i.isLt
      have hle := align_le_self (4096 + 256 + i.val / 65536) (by omega)
      have hdiv : i.val / 65536 < 256 := by omega
      have hrl : 13824430176 ≤ recBase := hrec_lo; omega
    exact hmem_t _ hm_disj hm_al (Or.inl (by omega)) (Or.inl (by omega))
  -- Prove exact `recBase + j` bytes against `c7RecPrefixReal leaves heap i (c7SaltOf o vt i)`!
  have hrec_bytes : ∀ j < 488, t.getByte (BitVec.ofNat 64 (recBase + j)) =
      (c7RecPrefixReal leaves heap i (c7SaltOf o vt i)).getD j 0 := by
    apply recPrefixReal_byte_match t recBase hrec_al (by omega) leaves heap i (c7SaltOf o vt i)
    · intro k hk; rw [hkeep_word_t_v _ (by omega) (by omega) (by omega)]; exact hv_salt k hk
    · intro k hk; rw [hkeep_word_t_v _ (by omega) (by omega) (by omega)]; exact hv_l1 k hk
    · intro k hk; rw [hkeep_word_t_v _ (by omega) (by omega) (by omega)]; exact hv_l2 k hk
    · intro k hk; rw [hkeep_word_t_v _ (by omega) (by omega) (by omega)]; exact hv_qsib k hk
    · intro s' hs4 hne j hj
      have hq_lo : recBase + 72 ≤ recBase + 72 + 32 * s' + j := by omega
      have hq_hi : recBase + 72 + 32 * s' + j < recBase + 200 := by omega
      have hdisj : ¬ (recBase + 72 + 32 * (i.val % 4) ≤ recBase + 72 + 32 * s' + j ∧
          recBase + 72 + 32 * s' + j < recBase + 72 + 32 * (i.val % 4) + 32) := by omega
      have h1 : t.getByte (BitVec.ofNat 64 (recBase + 72 + 32 * s' + j)) =
          c.getByte (BitVec.ofNat 64 (recBase + 72 + 32 * s' + j)) := by
        unfold MachineState.getByte
        have halt_le := align_le_self (recBase + 72 + 32 * s' + j) (by omega)
        have hwa_mod : (recBase + 72 + 32 * s' + j) / 8 * 8 = recBase + 72 + 32 * s' + (j / 8) * 8 := by omega
        have halt_eq : (alignToDword (BitVec.ofNat 64 (recBase + 72 + 32 * s' + j))).toNat =
            recBase + 72 + 32 * s' + (j / 8) * 8 := by
          rw [align_eq_div_mul _ (by omega)]; omega
        have hm_disj : (alignToDword (BitVec.ofNat 64 (recBase + 72 + 32 * s' + j))).toNat < 4096 + 256 + i.val / 65536 ∨
            4096 + 256 + i.val / 65536 + 1 ≤ (alignToDword (BitVec.ofNat 64 (recBase + 72 + 32 * s' + j))).toNat := by
          have hi' : i.val < 16777216 := i.isLt; right; omega
        have hm_al : alignToDword (BitVec.ofNat 64 (recBase + 72 + 32 * s' + j)) ≠ alignToDword (BitVec.ofNat 64 (4096 + 256 + i.val / 65536)) := by
          intro eq; have hv := congrArg BitVec.toNat eq
          have hi' : i.val < 16777216 := i.isLt
          have hle := align_le_self (4096 + 256 + i.val / 65536) (by omega)
          have hdiv : i.val / 65536 < 256 := by omega
          have hrl : 13824430176 ≤ recBase := hrec_lo; omega
        rw [hmem_t _ hm_disj hm_al (Or.inl (by omega)) (Or.inl (by omega))]
        rw [hmem_v _ (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))]
        have hch_out : (alignToDword (BitVec.ofNat 64 (recBase + 72 + 32 * s' + j))).toNat < 1536 ∨
            1736 ≤ (alignToDword (BitVec.ofNat 64 (recBase + 72 + 32 * s' + j))).toNat := Or.inr (by omega)
        have hv_u := uview ((alignToDword (BitVec.ofNat 64 (recBase + 72 + 32 * s' + j))).toNat / 8)
          (by omega) (by omega) (by rcases hch_out with h1 | h2 <;> omega)
        rw [getMem_of_view (by omega) hv_u]
        have : h.getMem = c.getMem := by funext w; exact congrFun hmem_h w
        rw [this]
      have haddr_c : BitVec.ofNat 64 (recBase + 72 + 32 * s' + j) =
          BitVec.ofNat 64 recBase + BitVec.ofNat 64 (72 + 32 * s' + j) := by
        rw [← BitVec.ofNat_add]; congr 1; omega
      rw [h1, haddr_c]
      dsimp only [c]
      have hs_lt : s' < 4 := hs4
      have hj_lt : j < 32 := hj
      have hwb := write_bits_byte a11 (BitVec.ofNat 64 recBase) y (72 + 32 * s' + j)
        (by change 72 + 32 * s' + j < (1600 + 7) / 8; omega)
        (by change (1600 + 7) / 8 ≤ 2 ^ 64; decide)
      rw [hwb]
      simp only [show 8 * (72 + 32 * s' + j) = 576 + 256 * s' + 8 * j by omega]
      have hidx_lt : 4 * (i.val / 4) + s' < LENGTH := by have := i.isLt; unfold LENGTH LOG_LENGTH at *; omega
      have hleaf_eq : leafAt leaves (4 * (i.val / 4) + s') = y.extractLsb' (576 + 256 * s') 256 := by
        unfold leafAt; rw [dite_eq_left hidx_lt]
        change (o.permutation.symm (trapdoorGroupReply vt ((4 * (i.val / 4) + s') / 4))).extractLsb'
          (576 + 256 * ((4 * (i.val / 4) + s') % 4)) 256 = _
        rw [show (4 * (i.val / 4) + s') / 4 = i.val / 4 by omega,
            show (4 * (i.val / 4) + s') % 4 = s' by omega]
      rw [hleaf_eq]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [BitVec.getLsbD_extractLsb', hb, show 8 * j + b < 256 by omega]
      congr 1; omega
    · intro o' ho' k hk; rw [hkeep_word_t_v _ (by omega) (by omega) (by omega)]; exact hv_bandA o' ho' k hk
    · rw [hkeep_word_t_v _ (by omega) (by omega) (by omega)]; exact hv_p48.1
    · rw [hkeep_word_t_v _ (by omega) (by omega) (by omega)]; exact hv_p48.2.1
    · rw [hkeep_word_t_v _ (by omega) (by omega) (by omega)]; exact hv_p48.2.2
    · exact ht_bandB
  refine ⟨t, ?_, ⟨⟨by omega, hK, hpc_t,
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
    ?_, hbuf_t, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · -- Fixed execution equality
    rw [show 15 + chainSteps i + 79 + bandBCyc (bs.length % 64) + fuel =
      15 + (chainSteps i + 79 + bandBCyc (bs.length % 64) + fuel) by omega, hhead]
    rw [fixed_public_bind]
    have hq_ans : o.answer (m := Id) (.inr (.inr (inverseQuery s i))) = y := by
      rw [hq_eq]; rfl
    rw [hq_ans]
    have hch_rw : execute img (chainSteps i + 79 + bandBCyc (bs.length % 64) + fuel) h true =
        (do let u' ← chainTrace h i 0
            let z ← execute img (79 + bandBCyc (bs.length % 64) + fuel) u' true
            return z.charge (chainCycles i) (chainCalls i)) := by
      rw [show chainSteps i + 79 + bandBCyc (bs.length % 64) + fuel =
        chainSteps i + (79 + bandBCyc (bs.length % 64) + fuel) by omega]
      exact chain_run_c7 h i hent (79 + bandBCyc (bs.length % 64) + fuel)
    change fixedOracleRun o (do
      let z ← execute img (chainSteps i + 79 + bandBCyc (bs.length % 64) + fuel) h true
      return z.charge 22 1) = _
    rw [hch_rw]
    simp only [bind_assoc, pure_bind]
    unfold fixedOracleRun
    simp only [oracle_run_bind, chain_fixed o (keyOf vt) h i 0 hent hkeys_h, pure_bind, oracle_run_pure, Nat.add_zero]
    have hrest : execute img (79 + bandBCyc (bs.length % 64) + fuel) u true =
        (do let z ← execute img fuel t true; return z.charge (79 + bandBCyc (bs.length % 64)) 0) := by
      rw [show 79 + bandBCyc (bs.length % 64) + fuel = 79 + (bandBCyc (bs.length % 64) + fuel) by omega,
          hrun_sw, hrun_bb]
      simp only [bind_assoc, pure_bind]
      apply bind_congr; intro z; apply congrArg Pure.pure; cases z; dsimp only [Execution.charge]
      exact congrArg₂ (Execution.mk _ _) (by omega) (by omega)
    rw [hrest]
    simp only [oracle_run_bind, oracle_run_pure, map_eq_bind_pure_comp, Function.comp_def,
      pure_bind, bind_assoc, Nat.add_zero]
    apply bind_congr; intro z; apply congrArg Pure.pure
    cases z.1; dsimp only [Execution.charge]
    exact congrArg₂ (Execution.mk _ _) (by dsimp only [i]; omega) (by dsimp only [i]; omega)
  · intro e he k hk
    have htn := tableWord_addr_toNat e k he hk
    have hlo : 68719411200 ≤ (wordAddress (tableWord e + k)).toNat := by rw [htn]; unfold tableWord; omega
    have hhi : (wordAddress (tableWord e + k)).toNat < 2 ^ 36 := by rw [htn]; unfold tableWord; omega
    have hal : (wordAddress (tableWord e + k)).toNat % 8 = 0 := by rw [htn]; exact Nat.mul_mod_right 8 _
    have hrec_b : recBase + 488 ≤ 68719411200 := by dsimp only [recBase]; unfold proofBaseC7; omega
    have hout_b : outBase + 8 * ((bs.length + 334 + 63) / 64) ≤ 68719411200 := by
      have := inv.bs_len; dsimp only [outBase]; unfold proofBaseC7; omega
    exact (hmem_t_s _ hal hhi (Or.inl (by omega)) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))).trans (inv.table e he k hk)
  · rw [List.length_append, bandBTailsBits_length, inv.bs_len]; omega
  · intro j hj
    have hja : (indexAt j).toNat = 9395245088 + 8 * j := by
      unfold indexAt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact (hmem_t_s (indexAt j) (by omega) (by omega) (Or.inl (by omega)) (by omega)
      (Or.inr (by omega)) (Or.inl (by dsimp only [recBase]; unfold proofBaseC7; omega))
      (Or.inl (by dsimp only [outBase]; unfold proofBaseC7; omega))).trans (inv.indices j hj)
  · intro j hj
    have hm_eq := mark_after_insert (p.sort (· ≤ ·)) ord (by rw [Finset.length_sort]; exact hord)
      (256 + j) (by omega) (by omega)
    rw [hord_eq, ← hpos_eq] at hm_eq
    change t.getByte (BitVec.ofNat 64 (4096 + 256 + j)) =
      if markOf ((p.sort (· ≤ ·)).take (ord + 1)) (256 + j) = true then 1 else 0
    rw [hord_eq]; unfold markOf; rw [hm_eq]
    by_cases heq : j = i.val / 65536
    · subst heq
      rw [hmark_set]; simp [markOf, hord_eq, hm_eq]
    · rw [hmark_other j hj heq]
      have hvb : v.getByte (BitVec.ofNat 64 (4096 + 256 + j)) = s.getByte (BitVec.ofNat 64 (4096 + 256 + j)) := by
        unfold MachineState.getByte
        have halt_le : (alignToDword (BitVec.ofNat 64 (4096 + 256 + j))).toNat ≤ 4096 + 256 + j :=
          align_le_self (4096 + 256 + j) (by omega)
        have halt_ge : 4096 ≤ (alignToDword (BitVec.ofNat 64 (4096 + 256 + j))).toNat := by
          have hall : (List.range 256).all (fun k => decide (4096 ≤ (4096 + 256 + k) &&& (2 ^ 64 - 8))) = true := by decide
          change 4096 ≤ (BitVec.ofNat 64 _ &&& BitVec.ofNat 64 (2 ^ 64 - 8)).toNat
          rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact of_decide_eq_true ((List.all_eq_true.mp hall) j (List.mem_range.mpr hj))
        have hrec_lo_m : (alignToDword (BitVec.ofNat 64 (4096 + 256 + j))).toNat < recBase := by
          dsimp only [recBase]; unfold proofBaseC7; omega
        rw [hmem_v _ (Or.inl hrec_lo_m),
            u_mem_s _ (GroupedOpening.aligned_word_mod _) (by omega) (by omega) (Or.inr (by omega)) (Or.inl hrec_lo_m)]
      rw [hvb, inv.marks j hj]
      change (if markOf ((p.sort (· ≤ ·)).take ord) (256 + j) = true then 1 else 0) = _
      unfold markOf
      simp [heq]
  · intro n hn1 hn2 k hk
    have hna : (BitVec.ofNat 64 (4294971424 + 32 * n + 8 * k)).toNat = 4294971424 + 32 * n + 8 * k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact (hmem_t_s _ (by omega) (by omega) (Or.inl (by omega)) (by omega) (Or.inr (by omega))
      (Or.inl (by dsimp only [recBase]; unfold proofBaseC7; omega))
      (Or.inl (by dsimp only [outBase]; unfold proofBaseC7; omega))).trans (inv.heap_words n hn1 hn2 k hk)
  · intro j hj1 hj25
    unfold memoryView wordAddress
    have hkt : (BitVec.ofNat 64 (8 * (128 + j))).toNat = 8 * (128 + j) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact (hmem_t_s _ (by rw [hkt]; omega) (by rw [hkt]; omega)
      (Or.inr (by rw [hkt]; omega)) (by rw [hkt]; omega) (Or.inl (by rw [hkt]; omega))
      (Or.inl (by rw [hkt]; dsimp only [recBase]; unfold proofBaseC7; omega))
      (Or.inl (by rw [hkt]; dsimp only [outBase]; unfold proofBaseC7; omega))).trans (inv.keys j hj1 hj25)
  · intro g hg m hm'
    unfold memoryView wordAddress
    have hlo_g : 4831842136 ≤ 8 * (GroupedOpening.replyWord g + m) := by
      unfold GroupedOpening.replyWord GroupedOpening.blockWord; omega
    have hhi_g : 8 * (GroupedOpening.replyWord g + m) < 9126809632 := by
      unfold GroupedOpening.replyWord GroupedOpening.blockWord; omega
    have hga : (BitVec.ofNat 64 (8 * (GroupedOpening.replyWord g + m))).toNat = 8 * (GroupedOpening.replyWord g + m) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact (hmem_t_s _ (by rw [hga]; omega) (by rw [hga]; omega)
      (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
      (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
      (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp only [recBase]; unfold proofBaseC7; omega))
      (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp only [outBase]; unfold proofBaseC7; omega))).trans (inv.group_replies g hg m hm')
  · intro j hj
    have hlen_take : (((p.sort (· ≤ ·)).take ord).flatMap
        (fun idx => c7RecPrefixReal leaves heap idx (c7SaltOf o vt idx))).length = 488 * ord := by
      have hlen_map (xs : List Index) :
          (xs.flatMap (fun idx => c7RecPrefixReal leaves heap idx (c7SaltOf o vt idx))).length = 488 * xs.length := by
        induction xs with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, List.length_append, c7RecPrefixReal_length, ih]; omega
      rw [hlen_map, List.length_take_of_le (by rw [Finset.length_sort]; omega)]
    rw [hord_eq, List.flatMap_append, List.flatMap_singleton]
    by_cases hprev : j < 488 * ord
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen_take]; omega), ← List.getD_eq_getElem?_getD]
      exact (hbyte_t_before (proofBaseC7 + j) (by unfold proofBaseC7; omega) (by dsimp only [recBase]; omega)).trans (inv.prev_recs j hprev)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_take]; omega), hlen_take, ← List.getD_eq_getElem?_getD]
      rw [show proofBaseC7 + j = recBase + (j - 488 * ord) by dsimp only [recBase]; omega]
      exact hrec_bytes (j - 488 * ord) (by omega)

private theorem c7_loop_fixed (o : Oracle) (vt : Commit.TD) (p : Positions) (s0 : MachineState)
    (h240 : Has240 (c7HeapOf o vt) (p.sort (· ≤ ·))) :
    ∀ (rem ord : Nat), ord + rem = p.card →
    ∀ (bs : List Bool) (s : MachineState), FixedIterInv o vt p s0 ord bs s →
    ∀ (fuel tailFuel : Nat),
      tailFuel + 380 * rem + bandBTotal (bs.length % 64) rem ≤ fuel →
      ∃ (t : MachineState) (remFuel cyc calls : Nat),
        FixedIterInv o vt p s0 p.card
          (bs ++ ((p.sort (· ≤ ·)).drop ord).flatMap (bandBTailsBits (c7HeapOf o vt))) t ∧
        tailFuel ≤ remFuel ∧
        fixedOracleRun o (execute img fuel s true) =
          (do let z ← fixedOracleRun o (execute img remFuel t true)
              return z.charge cyc calls) := by
  intro rem
  induction rem with
  | zero =>
    intro ord hsum bs s inv fuel tailFuel hfuel
    have hord_eq : ord = p.card := by omega
    subst hord_eq
    have hdrop : (p.sort (· ≤ ·)).drop p.card = [] :=
      List.drop_eq_nil_of_le (by rw [Finset.length_sort])
    refine ⟨s, fuel, 0, 0, ?_, by omega, ?_⟩
    · simpa [hdrop] using inv
    · change fixedOracleRun o (execute img fuel s true) = (fixedOracleRun o (execute img fuel s true) >>= fun z => Pure.pure (z.charge 0 0))
      have hz : (fun z : Execution => Pure.pure (z.charge 0 0) : Execution → ProbComp Execution) = Pure.pure := by
        funext z; cases z; simp [Execution.charge]
      rw [hz, bind_pure]
  | succ rem ih =>
    intro ord hsum bs s inv fuel tailFuel hfuel
    let i := posAt p ord
    let stepSteps := 15 + chainSteps i + 79 + bandBCyc (bs.length % 64)
    let stepCyc := 22 + chainCycles i + 79 + bandBCyc (bs.length % 64)
    let stepCalls := 1 + chainCalls i
    have hcb := chain_bounds i
    have hcs : chainSteps i ≤ 279 := by unfold chainSteps; have := hcb.1; have := hcb.2.1; omega
    have hbb_le : bandBCyc (bs.length % 64) ≤ 200 := by
      have := bandBCyc_mod_le bs.length; omega
    have hstep_le : stepSteps ≤ 380 + bandBCyc (bs.length % 64) := by dsimp only [stepSteps]; omega
    have hbb_split := bandBTotal_add (bs.length % 64) 1 rem (Nat.mod_lt _ (by decide))
    have hstep_fuel : stepSteps ≤ fuel := by
      dsimp only [bandBTotal] at hbb_split hfuel; omega
    obtain ⟨t1, hrun1, hinv1⟩ := c7_iter_fixed o vt p s0 s ord (by omega) bs h240 inv (fuel - stepSteps)
    rw [show stepSteps + (fuel - stepSteps) = fuel by omega] at hrun1
    have hrem_fuel : tailFuel + 380 * rem +
        bandBTotal ((bs ++ bandBTailsBits (c7HeapOf o vt) i).length % 64) rem ≤ fuel - stepSteps := by
      rw [List.length_append, bandBTailsBits_length]
      have hmod : (bs.length + 334) % 64 = (bs.length % 64 + 334) % 64 := by omega
      rw [hmod]
      have h1 : bandBTotal (bs.length % 64) 1 = bandBCyc (bs.length % 64) := by simp [bandBTotal]
      rw [show 1 + rem = rem + 1 by omega] at hbb_split
      rw [h1, Nat.mul_one] at hbb_split
      omega
    obtain ⟨t_end, remFuel, cyc2, calls2, hinv_end, htf, hrun2⟩ :=
      ih (ord + 1) (by omega) (bs ++ bandBTailsBits (c7HeapOf o vt) i) t1 hinv1 (fuel - stepSteps) tailFuel hrem_fuel
    have hdrop_step : (p.sort (· ≤ ·)).drop ord = i :: (p.sort (· ≤ ·)).drop (ord + 1) := by
      have hlt_len : ord < (p.sort (· ≤ ·)).length := by rw [Finset.length_sort]; omega
      have hord : ord < p.card := by omega
      rw [List.drop_eq_getElem_cons hlt_len]; simp [i, posAt, hord, Opening.sortedIndex]
    refine ⟨t_end, remFuel, cyc2 + stepCyc, calls2 + stepCalls, ?_, htf, ?_⟩
    · simpa [hdrop_step, List.flatMap_cons, List.append_assoc] using hinv_end
    · rw [hrun1, hrun2]
      simp only [bind_assoc, pure_bind]
      apply bind_congr; intro z; apply congrArg Pure.pure
      cases z; dsimp only [Execution.charge]
      exact congrArg₂ (Execution.mk _ _) (by dsimp only [stepCyc, i]; omega) (by dsimp only [stepCalls, i]; omega)

private theorem readProof_eq_of_bytes (z : Execution) (proof : Proof)
    (hok : Artifact.submission.openingSucceeded z = true)
    (hx11 : (z.state.getReg .x11).toNat = proof.length)
    (hbytes : ∀ j, j < proof.length →
      z.state.getByte (BitVec.ofNat 64 (proofBaseC7 + j)) = proof.getD j 0) :
    Artifact.submission.readProof z = proof := by
  unfold Submission.readProof
  rw [ite_eq_left hok]
  change (List.range (z.state.getReg .x11).toNat).map (fun j =>
    z.state.getByte (BitVec.ofNat 64 (proofBaseC7 + j))) = proof
  rw [hx11]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have h := hbytes j (by simpa using h1)
    rw [List.getD_eq_getElem _ _ (by simpa using h1)] at h
    exact h

/-- Deterministic fixed-oracle execution for ALL nonempty `p : Positions` (`0 < p.card ≤ 2^24`). -/
theorem c7_nonempty_fixed (o : Oracle) (td : Commit.TD) (p : Positions) (nz : 0 < p.card) :
    fixedOracleRun o (Artifact.submission.scheme.opening td p) = Pure.pure (c7ProofOf o td p) := by
  have hK_all : p.card ≤ 16777216 := by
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
    unfold Submission.run; rw [himg, hst, hinit]; exact ite_eq_left rfl
  have hrep_le : replaySteps p ≤ 44 + 128 + 212 * 16777216 := by
    unfold replaySteps
    have : W64.OpeningCode.dispSteps (p.card % 128) ≤ 128 := by
      unfold W64.OpeningCode.dispSteps W64.OpeningCode.dispOps
      split <;> simp [W64.OpeningCode.oddSeq]
    have := W64.ReplayStep.pos_steps_le p.card; omega
  let afterRep := 549755813888 - replaySteps p
  have hrun_rep : execute img 549755813888 (W64.Initial.orig td p) true =
      (do let t ← rebuilding td p
          let z ← execute img afterRep t true
          return z.charge (replaySteps p + 7 * (51 * p.card)) (51 * p.card)) := by
    rw [show (549755813888 : Nat) = replaySteps p + afterRep by omega]
    exact replay_run td p nz afterRep
  obtain ⟨s0, hepi, hinv0, h240⟩ := c7_epi_fixed o td p nz hK_all (afterRep - 21)
  have hbb_le : bandBTotal 0 p.card ≤ 200 * p.card := by
    have : ∀ m r, r < 64 → bandBTotal r m ≤ 200 * m := by
      intro m; induction m with
      | zero => intro r _; simp [bandBTotal]
      | succ m ih =>
        intro r hr
        rw [show m + 1 = 1 + m by omega, bandBTotal_add r 1 m hr]
        have h1 : bandBTotal r 1 ≤ 200 := by
          simp only [bandBTotal, Nat.add_zero]
          exact Nat.le_trans (bandBCyc_le r hr) (by decide)
        have h2 := ih ((r + 334) % 64) (Nat.mod_lt _ (by decide))
        simp only [Nat.mul_one] at *
        omega
    exact this p.card 0 (by decide)
  have hloop_fuel : 32962 + 380 * p.card + bandBTotal (([] : List Bool).length % 64) p.card ≤ afterRep - 21 := by
    change 32962 + 380 * p.card + bandBTotal 0 p.card ≤ afterRep - 21; omega
  obtain ⟨t_end, remFuel, cycL, callsL, hinv_end, htf, hrun_loop⟩ :=
    c7_loop_fixed o (virtual o td p) p s0 h240 p.card 0 (by omega) [] s0 hinv0
      (afterRep - 21) 32962 hloop_fuel
  let vt := virtual o td p
  let leaves := c7LeavesOf o vt
  let heap := c7HeapOf o vt
  let ordered := p.sort (· ≤ ·)
  let recs := ordered.flatMap (fun idx => c7RecPrefixReal leaves heap idx (c7SaltOf o vt idx))
  let streamBits := c7StreamBits heap ordered
  have hstream_eq : ([] ++ (ordered.drop 0).flatMap (bandBTailsBits heap)) ++
      (capD8Nodes ordered).flatMap (fun n => bitsOfNat 229 (heap n).toNat) ++
      (capHiNodes ordered).flatMap (fun n => bitsOfNat 238 (heap n).toNat) = streamBits := by
    simp [streamBits, c7StreamBits]
  have hrecs_len : recs.length = 488 * p.card := by
    have hlen_map (xs : List Index) :
        (xs.flatMap (fun idx => c7RecPrefixReal leaves heap idx (c7SaltOf o vt idx))).length = 488 * xs.length := by
      induction xs with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, List.length_append, c7RecPrefixReal_length, ih]; omega
    rw [hlen_map, Finset.length_sort]
  have hproof_eq : c7ProofOf o td p = recs ++ packBitsLE streamBits := by
    unfold c7ProofOf; exact ite_eq_right (by omega)
  have htail_res : ∃ z_fin : Execution,
      execute img remFuel t_end true = Pure.pure z_fin ∧
      z_fin.exit = .success ∧
      z_fin.state.getReg .x11 = BitVec.ofNat 64 (488 * p.card + (packBitsLE streamBits).length) ∧
      (packBitsLE streamBits).length ≤ (334 * p.card + 119076 + 7) / 8 ∧
      (∀ j, j < (packBitsLE streamBits).length →
        z_fin.state.getByte (BitVec.ofNat 64 (proofBaseC7 + 488 * p.card + j)) =
          (packBitsLE streamBits).getD j 0) ∧
      (∀ j, j < 488 * p.card →
        z_fin.state.getByte (BitVec.ofNat 64 (proofBaseC7 + j)) =
          t_end.getByte (BitVec.ofNat 64 (proofBaseC7 + j))) := by
    rw [show remFuel = 32962 + (remFuel - 32962) by omega]
    obtain ⟨z_fin, hrun_fin, hex_fin, _, _, hx11_fin, hlen_fin, hbytes_fin, hkeep_fin⟩ :=
      c7_tail_run_any p nz heap t_end t_end _ hinv_end.toLoopInvSelf (remFuel - 32962)
    rw [hstream_eq] at hx11_fin hlen_fin hbytes_fin
    exact ⟨z_fin, hrun_fin, hex_fin, hx11_fin, hlen_fin, hbytes_fin, hkeep_fin⟩
  obtain ⟨z_fin, hrun_fin, hex_fin, hx11_fin, hlen_fin, hbytes_fin, hkeep_fin⟩ := htail_res
  let z_tot := (((z_fin.charge cycL callsL).charge 24 0).charge (replaySteps p + 7 * (51 * p.card)) (51 * p.card))
  have hrun_fixed : fixedOracleRun o (Artifact.submission.run .opening (td, p)) = Pure.pure z_tot := by
    rw [hrun_eq, hrun_rep]
    unfold fixedOracleRun
    rw [oracle_run_bind, replay_counted o td p]
    simp only [pure_bind, map_bind, map_pure]
    rw [show afterRep = 21 + (afterRep - 21) by omega, hepi, bind_assoc]
    simp only [pure_bind, oracle_run_pure, Nat.add_zero]
    have hf_loop : fixedOracleRun o (execute img (afterRep - 21) s0 true) = Pure.pure (z_fin.charge cycL callsL) := by
      rw [hrun_loop, hrun_fin]; simp [fixedOracleRun, oracle_run_pure]
    have hfl' := congrArg (fun m => m >>= fun w =>
      Pure.pure ((w.charge 24 0).charge (replaySteps p + 7 * (51 * p.card)) (51 * p.card))) hf_loop
    unfold fixedOracleRun at hfl'
    simpa only [oracle_run_bind, oracle_run_pure, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind, Nat.add_zero, z_tot] using hfl'
  have hz_state : z_tot.state = z_fin.state := by cases z_fin; rfl
  have hz_exit : z_tot.exit = .success := by cases z_fin; exact hex_fin
  have hok_len : (z_tot.state.getReg .x11).toNat ≤ 8959041024 := by
    rw [hz_state, hx11_fin, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hok : Artifact.submission.openingSucceeded z_tot = true := by
    change (z_tot.exit == .success && decide ((z_tot.state.getReg .x11).toNat ≤ 8959041024)) = true
    simp [hz_exit, hok_len]
  have hread : Artifact.submission.readProof z_tot = c7ProofOf o td p := by
    rw [hproof_eq]
    apply readProof_eq_of_bytes z_tot (recs ++ packBitsLE streamBits) hok
    · rw [hz_state, hx11_fin, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.length_append, hrecs_len]
    · intro j hj
      rw [hz_state]
      by_cases hlt : j < 488 * p.card
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
        rw [hkeep_fin j hlt]
        have hpr := hinv_end.prev_recs j hlt
        have htk : ordered.take p.card = ordered := by rw [← Finset.length_sort (s := p) (r := (· ≤ ·))]; exact List.take_length
        rw [htk] at hpr; exact hpr
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hrecs_len, ← List.getD_eq_getElem?_getD]
        rw [show proofBaseC7 + j = proofBaseC7 + 488 * p.card + (j - 488 * p.card) by omega]
        exact hbytes_fin (j - 488 * p.card) (by rw [List.length_append, hrecs_len] at hj; omega)
  change fixedOracleRun o (Artifact.submission.readProof <$> Artifact.submission.run .opening (td, p)) = _
  rw [map_eq_bind_pure_comp, Function.comp_def, fixed_oracle_run_bind, hrun_fixed, pure_bind, hread]
  rfl

end CommitGolfCandidate.W64C7.OpenFixed
