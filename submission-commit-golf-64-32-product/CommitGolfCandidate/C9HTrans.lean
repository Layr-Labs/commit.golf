import CommitGolfCandidate.C9OBytes
import CommitGolfCandidate.C9HCommit
import CommitGolfCandidate.PairedSaltDraws

/-! # C9 (H2, H3, H5): the transcript refinement

`C9.transcriptRefines : C3PTranscriptRefines Artifact.submission.scheme C8.c4Builder`.

* Commit side (H1, H2): against a fixed oracle the frozen commit is `draws >>= pure (end state)`
  (`commit_fixed9`), and the end state stores the graded heap and every permutation reply
  (`commit_end9`). The draws give the paired salt tape, which is uniform (`paired_salt_draws_uniform`,
  the leader's lemma, unchanged).
* Opening side (H3, H4): the opener's input memory is the commit's end memory on the trapdoor, so the
  trapdoor is honest (`honest_td`), canonical (`canon_of_honest`, from the graded heap widths), and the
  opener returns `tdProof` (`opening_tdProof`), with salts recovered through the inverse permutation of
  the stored replies. `honest_view_proof` turns that into `c4Proof` of the honest heap.
* `c4Builder` takes only the standard `TranscriptBuilder` inputs.

The generic helpers `mapM_support`, `draws_lengths`, `asTrapdoor`, `flat_map_const_length` and
`empty_read_proof` are verbatim copies of the leader's `C3PTranscript` versions (that module also builds
the leader's own opener facts, which do not apply to this image). -/

/-! ### The opening against a fixed oracle, any position count -/

namespace CommitGolfCandidate.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec TwoPermutationPrototype TwoPermutationPrototype.RV64
open CommitGolfCandidate.C7 (AS Sim MEq arun AValid)

set_option autoImplicit false

theorem opening_fixed_all (oracle : Oracle) (td : TD) (P : Positions) :
    ∃ (st : MachineState) (cy k : Nat), fixedOracleRun oracle (Artifact.submission.run .opening (td, P)) =
      pure ⟨.success, st, cy, k⟩ ∧ st.getReg .x11 = BitVec.ofNat 64 (oLen P) := by
  rw [orun_eq]
  obtain ⟨m, c', cy, k, g, hk, hcy, hf, h5, h10, h11⟩ := open_all td P (oracleAns oracle) (fun _ => 0)
  have hm := GRun.steps_le g
  have hb := oCyc_le P
  rw [show Artifact.submission.steps .opening = m + ((17179934720 - m - 1) + 1) by rw [ostep_count]; omega]
  have e := gexec_of_run g (17179934720 - m - 1) true hf h5
  rw [fixed_gexec oracle oimg _ _ true (fun _ => 0) (by rw [e])]
  rw [e]
  refine ⟨c'.st, 1 + cy, 0 + k, ?_, h11⟩
  simp [h10, Execution.charge]
  try omega

end CommitGolfCandidate.C8

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7 CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-! ### Generic helpers (verbatim from the leader's `C3PTranscript`) -/

theorem reply_pack (ws : Words 25) : replyWords (packBuffer ws) = ws := by
  funext i; exact packed_word ws i

theorem reply_words_injective : Function.Injective replyWords := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro bit hb
  have e := congrArg (fun f : Words 25 => (f ⟨bit / 64, by omega⟩).getLsbD (bit % 64)) h
  simp only [replyWords, BitVec.getLsbD_extractLsb', true_and_of (Nat.mod_lt bit (by decide : 0 < 64))] at e
  rwa [show 64 * (bit / 64) + bit % 64 = bit by omega] at e

theorem pack_reply (y : BitVec 1600) : packBuffer (replyWords y) = y :=
  reply_words_injective (reply_pack _)

theorem mapM_support {α β : Type} (f : α → ProbComp β) :
    ∀ (xs : List α) (ys : List β), ys ∈ support (xs.mapM f) →
      ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, y ∈ support (f x) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    simp only [List.mapM_nil, support_pure, Set.mem_singleton_iff] at h
    subst h; simp
  | cons x xs ih =>
    intro ys h
    simp only [List.mapM_cons, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨l, m⟩ := ih bs hbs
    refine ⟨by simp [l], ?_⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨x, List.mem_cons_self .., hb⟩
    · obtain ⟨x', hx', hy'⟩ := m y hy
      exact ⟨x', List.mem_cons_of_mem _ hx', hy'⟩

theorem draws_lengths (wss : List (List (BitVec 256)))
    (h : wss ∈ support ((List.range 2048).mapM (fun _ =>
      (List.range 4096).mapM (fun _ => ($ᵗ BitVec 256 : ProbComp (BitVec 256)))))) :
    wss.length = 2048 ∧ ∀ ws ∈ wss, ws.length = 4096 := by
  obtain ⟨l, m⟩ := mapM_support _ _ wss h
  refine ⟨by simpa using l, fun ws hws => ?_⟩
  obtain ⟨_, _, hws'⟩ := m ws hws
  simpa using (mapM_support _ _ ws hws').1

def asTrapdoor (s : Submission) (p : Commitment × BitVec (8 * s.sizes.trapdoor)) : Commitment × s.scheme.Trapdoor := p

theorem flat_map_const_length {α β : Type} (xs : List α) (ys : List β) :
    (xs.flatMap fun _ => ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]; rw [Nat.succ_mul]; omega

theorem empty_read_proof (s : Submission) (result : Execution) (h : (result.state.getReg .x11).toNat = 0) :
    s.readProof result = [] := by
  unfold Submission.readProof
  split <;> simp [h]

/-! ### Commit distribution (H2 shape) -/

theorem commit_distribution9 (s : Submission) (lay : Layout9 s) (oracle : Oracle) (msg : Message) :
    fixedOracleRun oracle (s.scheme.commit msg) =
      ((List.range 2048).mapM (fun _ => (List.range 4096).mapM (fun _ => ($ᵗ BitVec 256 : ProbComp (BitVec 256)))) >>=
        fun wss => pure (s.readCommit ⟨.success, commitEnd9 oracle (s.initialState .commit msg) wss, 1270420997,
          84186367⟩)) := by
  change fixedOracleRun oracle (s.readCommit <$> s.run .commit msg) = _
  rw [commit_run9 s lay, fixed_oracle_run_map, commit_fixed9, map_bind]
  simp only [map_pure]

theorem commit_distribution9' (s : Submission) (lay : Layout9 s) (oracle : Oracle) (msg : Message) :
    fixedOracleRun oracle (s.scheme.commit msg) =
      ((List.range 2048).mapM (fun _ => (List.range 4096).mapM (fun _ => ($ᵗ BitVec 256 : ProbComp (BitVec 256)))) >>=
        fun wss => pure (asTrapdoor s (s.readCommit ⟨.success, commitEnd9 oracle (s.initialState .commit msg) wss,
          1270420997, 84186367⟩))) :=
  commit_distribution9 s lay oracle msg

theorem scheme_opening_eq (s : Submission) (td : BitVec (8 * s.sizes.trapdoor)) (P : Positions) :
    s.scheme.opening td P = s.readProof <$> s.run .opening (td, P) := rfl

/-! ### The opener's input is the commit's end memory (H3 premise) -/

theorem td_word (R : MachineState) (td : C8.TD) (htd : td = readBuffer R 4294971424 3892318208) (P : Positions)
    {i : Nat} (hi : i < 486539776) : C8.oM0 td P (C8.TDw + i) = memoryView R (C8.TDw + i) := by
  unfold C8.oM0
  rw [C8.oview_td td P hi, htd]
  have e : (readBuffer R 4294971424 3892318208).extractLsb' (64 * i) 64 = readBuffer R (4294971424 + 8 * i) 8 := by
    have := CommitGolfCandidate.read_buffer_slice R 4294971424 3892318208 (8 * i) 8 (by omega)
    rwa [show 8 * (8 * i) = 64 * i by ring] at this
  rw [e, show 4294971424 + 8 * i = 8 * (C8.TDw + i) by unfold C8.TDw; omega, TwoPermutationPrototype.Checker.read_word]

/-- **The trapdoor the commit leaves is honest.** -/
theorem honest_td (oracle : Oracle) (msg : Message) (wss : List (List (BitVec 256))) (len : wss.length = 2048)
    (lens : ∀ ws ∈ wss, ws.length = 4096) (td : C8.TD)
    (htd : td = readBuffer (commitEnd9 oracle (Artifact.submission.initialState .commit msg) wss) 4294971424 3892318208)
    (P : Positions) :
    C8.HonestTrapdoor oracle.compression (BiPermutation.equiv Block oracle.permutation) msg (pairedSaltTape wss.flatten)
      (mNode (C8.oM0 td P)) (mReply (C8.oM0 td P)) := by
  obtain ⟨-, hheap, hrep⟩ := commit_end9 oracle msg wss len lens
  have hL : LENGTH = 16777216 := rfl
  constructor
  · intro n h0 hn
    have hw : (window (C8.oM0 td P) (C8.TDw + 4 * n) : Words 4) =
        window (memoryView (commitEnd9 oracle (Artifact.submission.initialState .commit msg) wss)) (C8.TDw + 4 * n) := by
      funext k
      simp only [window]
      rw [Nat.add_assoc]
      exact td_word _ td htd P (by have := k.isLt; omega)
    unfold mNode
    rw [hw, ← TwoPermutationPrototype.RV64.C3Leaves.c3_read_digest, show 8 * (C8.TDw + 4 * n) = 8 * treeWord n by unfold treeWord C8.TDw; omega]
    exact hheap n h0 hn
  · intro i
    have hi := i.isLt
    have hw : (window (C8.oM0 td P) (C8.TDw + 67108885 + 25 * i.val) : Words 25) =
        window (memoryView (commitEnd9 oracle (Artifact.submission.initialState .commit msg) wss))
          (C3P.replyW + 25 * i.val) := by
      funext k
      simp only [window]
      rw [show C3P.replyW + 25 * i.val + k.val = C8.TDw + (67108885 + 25 * i.val + k.val) by
          unfold C3P.replyW C8.TDw; omega,
        show C8.TDw + 67108885 + 25 * i.val + k.val = C8.TDw + (67108885 + 25 * i.val + k.val) by omega]
      exact td_word _ td htd P (by have := k.isLt; omega)
    unfold mReply
    rw [hw, hrep i.val i.isLt]
    exact pack_reply _

/-! ### Canonicity of an honest trapdoor -/

theorem div_top {x w : Nat} (h : x < 2 ^ w) (hw : 192 ≤ w) : x / 2 ^ 192 < 2 ^ (w - 192) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hw]
  exact h

theorem nW_cap' {n : Nat} (h : n < 512) : nW n = C8.capWidth n := by
  unfold nW C8.capWidth; split_ifs <;> omega

theorem nodeWidth_cap (n : Nat) : C4.nodeWidth 39 46 n = C8.capWidth n - 192 := by
  unfold C4.nodeWidth C8.capWidth; split <;> rfl

theorem capWidth_ge (n : Nat) : 192 ≤ C8.capWidth n := by
  unfold C8.capWidth; split <;> omega

theorem canon_of_honest (td : C8.TD) (P : Positions) (compress : Compression) (p : BiPermutation Block)
    (msg : Message) (salts : CompleteSaltTape)
    (h : C8.HonestTrapdoor compress p msg salts (mNode (C8.oM0 td P)) (mReply (C8.oM0 td P)))
    (hK : 1 ≤ P.card) : C8.Canon td P := by
  have hL : LENGTH = 16777216 := rfl
  constructor
  · intro j _ u hu
    rw [lvTab_range, List.mem_map] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    have hv' := List.mem_range.mp hv
    have hp : (C8.posO P j).val < LENGTH := (C8.posO P j).isLt
    obtain ⟨a, b⟩ := C8.level_node_pos _ hp (2 + v) (by omega) (by omega)
    obtain ⟨lo, hi⟩ := sib_range hp (show 2 + v < 16 by omega)
    have e1 : C8.sib (2 + v) (C8.posO P j).val = ((LENGTH + (C8.posO P j).val) / 2 ^ (2 + v)) ^^^ 1 := by
      unfold C8.sib; simp only [hL]
    dsimp only
    rw [e1, ← node_top, h.heap _ a b]
    have g := gH_lt compress (c3pFullLeafDigests compress p msg salts)
      (node := ((LENGTH + (C8.posO P j).val) / 2 ^ (2 + v)) ^^^ 1) (by omega) (by omega)
    rw [nW_level (by omega) (by omega) lo hi] at g
    exact div_top g (lw_ge (show 2 ≤ 2 + v by omega) (show 2 + v < 16 by omega)).1
  · intro i hi
    have hFL := flL_FL P hK
    have hi' : i < (FL P).length := by rw [← hFL, C8.flL_length]; exact hi
    have hmem : (C8.flL P).getD i 0 ∈ capFrontierNodes (C8.sortedGroups P) 1 8 := by
      rw [hFL, List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi'
    obtain ⟨a, b⟩ := C8.frontier_range (C8.sortedGroups P) 8 1 le_rfl (by norm_num) _ hmem
    rw [← node_top, h.heap _ a (by omega)]
    have g := gH_lt compress (c3pFullLeafDigests compress p msg salts) (node := (C8.flL P).getD i 0)
      (by omega) (by omega)
    rw [nW_cap' b] at g
    rw [nodeWidth_cap]
    exact div_top g (capWidth_ge _)

/-! ### One draw sequence (H3, H4, H5) -/

set_option maxHeartbeats 1600000 in
theorem transcript_at9 (oracle : Oracle) (msg : Message) (positions : Positions) (wss : List (List (BitVec 256)))
    (len : wss.length = 2048) (lens : ∀ ws ∈ wss, ws.length = 4096) :
    fixedOracleRun oracle (Artifact.submission.scheme.opening
        (readBuffer (commitEnd9 oracle (Artifact.submission.initialState .commit msg) wss)
          Artifact.submission.layout.trapdoor Artifact.submission.sizes.trapdoor) positions >>= fun opening =>
        pure (readBuffer (commitEnd9 oracle (Artifact.submission.initialState .commit msg) wss)
          Artifact.submission.layout.commitment DIGEST_BYTES, opening)) =
      pure (c3pHonestView C8.c4Builder oracle.compression (BiPermutation.equiv Block oracle.permutation) msg positions
        (pairedSaltTape wss.flatten)) := by
  obtain ⟨root, -, -⟩ := commit_end9 oracle msg wss len lens
  rw [layout9.trapdoor, layout9.commitment, fixed_oracle_run_bind, scheme_opening_eq]
  generalize htd : readBuffer (commitEnd9 oracle (Artifact.submission.initialState .commit msg) wss) 4294971424
    Artifact.submission.sizes.trapdoor = td
  have htd' : (td : C8.TD) = readBuffer (commitEnd9 oracle (Artifact.submission.initialState .commit msg) wss)
      4294971424 3892318208 := htd.symm
  unfold c3pHonestView
  by_cases empty : positions.card = 0
  · obtain ⟨st, cy, k, hrun, h11⟩ := C8.opening_fixed_all oracle td positions
    rw [fixed_oracle_run_map, hrun, map_pure, pure_bind, fixed_oracle_run_pure]
    refine congrArg Pure.pure (Prod.ext root ?_)
    rw [empty_read_proof _ _ (by rw [h11]; simp [C8.oLen, empty])]
    show [] = C8.c4Proof _ positions _
    rw [c4Proof_zero _ _ _ empty]
  · have hK : 1 ≤ positions.card := by omega
    have honest := honest_td oracle msg wss len lens td htd' positions
    have hc := canon_of_honest td positions _ _ _ _ honest hK
    rw [opening_tdProof oracle td positions hK hc, pure_bind, fixed_oracle_run_pure]
    refine congrArg Pure.pure (Prod.ext root ?_)
    exact (C8.honest_view_proof oracle.compression (BiPermutation.equiv Block oracle.permutation) msg positions
      (pairedSaltTape wss.flatten) _ _ honest).symm

/-! ### The refinement -/

/-- **Premise 5 (H5)**: the frozen machine's commitment and opening are the honest view of a uniform
salt tape under the corrected builder `c4Builder`. -/
theorem transcriptRefines : C3PTranscriptRefines Artifact.submission.scheme C8.c4Builder := by
  intro oracle msg positions
  let V := fun salts => c3pHonestView C8.c4Builder oracle.compression (BiPermutation.equiv Block oracle.permutation)
    msg positions salts
  unfold executableTranscript
  rw [fixed_oracle_run_bind, commit_distribution9' Artifact.submission layout9 oracle msg, bind_assoc]
  simp only [pure_bind]
  simp only [asTrapdoor, Submission.readCommit]
  rw [bind_congr_of_forall_mem_support _ (g := fun wss => (Pure.pure (V (pairedSaltTape wss.flatten)) : ProbComp _)) ?step]
  case step =>
    intro wss hw
    exact transcript_at9 oracle msg positions wss (draws_lengths wss hw).1 (draws_lengths wss hw).2
  have flat := map_tiles_flatten (m := ProbComp) (List.range 2048) (List.range 4096)
    ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  have e : ((List.range 2048).mapM (fun _ => (List.range 4096).mapM (fun _ => ($ᵗ BitVec 256 : ProbComp (BitVec 256)))) >>=
        fun wss => (pure (V (pairedSaltTape wss.flatten)) : ProbComp _)) =
      (((List.range 2048).flatMap (fun _ => List.range 4096)).mapM (fun _ => ($ᵗ BitVec 256 : ProbComp (BitVec 256))) >>=
        fun words => pure (V (pairedSaltTape words))) := by
    rw [← flat, bind_assoc]
    simp only [pure_bind]
  rw [e]
  exact paired_salt_draws_uniform _ (by rw [flat_map_const_length]; simp; rfl) (fun salts => pure (V salts))

end CommitGolfCandidate.C9
