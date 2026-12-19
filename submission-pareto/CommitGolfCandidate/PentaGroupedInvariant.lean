import CommitGolfCandidate.PentaGroupedFrame
import CommitGolfCandidate.PentaGroupedScan
import CommitGolfCandidate.LinkedSaltLayout

/-! Memory & register invariant (`Good`) preserved across all 16,777,215 loop leaves and the
trailing leaf for the paired+linked (`L = 34`) 5-ary commit program. -/
namespace TwoPermutationPrototype.PentaGrouped
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling TwoPermutationPrototype.Quad.Commit
open TwoPermutationPrototype.RV64.PackedLeaves
open CommitGolfCandidate.Permutation.CounterSalt (coord input parts)
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def digestWords (v : BitVec 256) : Words 4 := fun k => v.extractLsb' (64 * k.val) 64

abbrev chainSchedule := CommitGolfCandidate.Permutation.LinkedSalt.schedule
  CommitGolfCandidate.Permutation.LinkedSalt.period

noncomputable def chainSalts (o : Oracle) (k : BitVec 192) : CompleteSaltTape :=
  CommitGolfCandidate.Permutation.LinkedSalt.salts chainSchedule o.permutation k

def groupReply (o : Oracle) (k : BitVec 192) (i : Index) : BitVec 1600 :=
  chainSchedule.reply o.permutation input k (coord i).1

def firstOf (o : Oracle) (msg : Message) (i : Index) : BitVec 1600 :=
  (pinnedFirstRow o.permutation i (messageWords msg i)).2

noncomputable def value (o : Oracle) (k : BitVec 192) (m : Message) (i : Index) :=
  pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m (chainSalts o k) i

structure Good (o : Oracle) (k : BitVec 192) (msg : Message) (regs : Reg → Word) (m : Memory) (n : Nat) : Prop where
  messages : ∀ i : Index, n ≤ i.val → (rank n = 1 → n ≠ i.val) → window m (msgWord i.val) = messageWords msg i
  children : ∀ i : Index, i.val < n → window m (leafWord i.val) = digestWords (value o k msg i)
  zeros : ∀ l g, l ≤ 17 → g < pentaCount (l + 1) → ∀ t, t < Quad.Commit.prefixWords l → m (pentaGroupWord l g + t) = 0
  key : KeyIntact m k
  group : ∀ i : Index, n = i.val → rank n ≠ 0 → window m (genWord n) = replyWords (groupReply o k i)
  pending : ∀ i : Index, n = i.val → rank n = 1 →
    (∀ j : Fin 11, m (msgWord n + 10 + j.val) = replyWords (firstOf o msg i) ⟨14 + j.val, by omega⟩) ∧
    (∀ j : Fin 11, m (msgWord n + 21 + j.val) = messageWords msg i ⟨21 + j.val, by omega⟩)
  prefetched : ∀ i : Index, n = i.val → 9 ≤ rank n →
    regs .x14 = replyWords (groupReply o k i) ⟨18, by omega⟩ ∧
    regs .x15 = replyWords (groupReply o k i) ⟨19, by omega⟩
  previous : ∀ i j : Index, n = i.val → j.val + 11 = n → rank n = 0 → n % 3740 / 11 % 34 ≠ 0 →
    window m (genWord (n - 11)) = replyWords (groupReply o k j)

theorem next_coord (i j : Index) (step : j.val = i.val + 1) (active : rank j.val ≠ 0) :
    (coord j).1 = (coord i).1 := by
  have edge : i.val % 3740 ≠ 3739 := by
    intro h; apply active; unfold rank; rw [step, show (i.val + 1) % 3740 = 0 by omega]
  have a : j.val / 3740 = i.val / 3740 := by omega
  have b : j.val % 3740 = i.val % 3740 + 1 := by omega
  have c : j.val % 3740 / 11 = i.val % 3740 / 11 := by
    unfold rank at active; rw [b] at active ⊢; omega
  apply Fin.ext; simp only [coord, a, c]

theorem next_genWord (i : Nat) (active : rank (i + 1) ≠ 0) : genWord (i + 1) = genWord i := by
  have r := rank_next i active
  have : rank i ≤ i := by rw [rank_eq_mod]; exact Nat.mod_le i 11
  unfold genWord; rw [r, show i + 1 - (rank i + 1) = i - rank i by omega]

theorem salt_slice (o : Oracle) (k : BitVec 192) (i : Index) :
    saltWords (chainSalts o k i) = Counter.slice (replyWords (groupReply o k i)) (coord i).2 :=
  (Counter.slice_eq _ _).symm

theorem coord_rank (i : Index) : (coord i).2 = ⟨rank i.val, rank_lt i.val⟩ := rfl

theorem coord_mod (i : Index) : (coord i).1.val % 340 = i.val % 3740 / 11 := by
  unfold coord; dsimp only; omega

theorem pred_coord (i j : Index) (step : j.val + 11 = i.val) (inner : i.val % 3740 / 11 ≠ 0) :
    CommitGolfCandidate.Permutation.LinkedSalt.pred (coord i).1 = (coord j).1 := by
  have big : 11 ≤ i.val % 3740 := by
    rcases Nat.lt_or_ge (i.val % 3740) 11 with h | h
    · exfalso; apply inner; rw [Nat.div_eq_of_lt h]
    · exact h
  apply Fin.ext
  simp only [CommitGolfCandidate.Permutation.LinkedSalt.pred, coord]
  have a : j.val / 3740 = i.val / 3740 := by clear inner; omega
  have b : j.val % 3740 = i.val % 3740 - 11 := by clear inner; omega
  rw [a, b]
  have hm : i.val % 3740 < 3740 := Nat.mod_lt _ (by decide)
  generalize i.val % 3740 = x at *
  clear inner a b
  omega

theorem value_eq (o : Oracle) (k : BitVec 192) (msg : Message) (i : Index) :
    value o k msg i = outputDigest (o.permutation (packBuffer (pinnedSecondInput i (saltWords (chainSalts o k i))
      (replyWords (firstOf o msg i)) (messageWords msg i)))) := rfl

theorem digest_from_window (o : Oracle) (k : BitVec 192) (msg : Message) (M : Memory) (i : Index) (a : Nat)
    (win : window M a = pinnedSecondInput i (saltWords (chainSalts o k i)) (replyWords (firstOf o msg i))
      (messageWords msg i)) :
    lowDigest (replyWords (callReply o M a)) = digestWords (value o k msg i) := by
  funext j
  have r : callReply o M a = o.permutation (packBuffer (pinnedSecondInput i (saltWords (chainSalts o k i))
      (replyWords (firstOf o msg i)) (messageWords msg i))) := by unfold callReply; rw [win]
  rw [r]
  exact (low_digest_word _ j).trans
    (congrArg (fun d : BitVec 256 => d.extractLsb' (64 * j.val) 64) (value_eq o k msg i).symm)

theorem first_window (o : Oracle) (msg : Message) (m : Memory) (i : Index)
    (msgEq : window m (msgWord i.val) = messageWords msg i) :
    callReply o m (if rank i.val = 0 then msgWord i.val + 7 else msgWord i.val) = firstOf o msg i := by
  have w (d : Nat) (hd : d < 32) : m (msgWord i.val + d) = messageWords msg i ⟨d, hd⟩ := congrFun msgEq ⟨d, hd⟩
  have e : (window m (if rank i.val = 0 then msgWord i.val + 7 else msgWord i.val) : Words 25) =
      pinnedFirstInput i (messageWords msg i) := by
    funext j
    by_cases h : rank i.val = 0
    · simp only [pinnedFirstInput, window, h, ahead_true i h, ↓reduceIte]
      exact (congrArg m (by omega : msgWord i.val + 7 + j.val = msgWord i.val + (j.val + 7))).trans (w _ (by omega))
    · simp only [pinnedFirstInput, window, h, ahead_false i h, Bool.false_eq_true, ↓reduceIte]
      exact w _ (by omega)
  unfold callReply firstOf pinnedFirstRow; rw [e]

theorem head_generated (o : Oracle) (k : BitVec 192) (msg : Message) (regs : Reg → Word) (m : Memory) (i : Index)
    (h : Good o k msg regs m i.val) (r0 : rank i.val = 0) :
    generated o m i.val = groupReply o k i := by
  have hi : i.val < 16777216 := i.isLt
  by_cases kd : i.val % 3740 / 11 % 34 = 0
  · exact (generated_eq o m i k h.key r0 kd).trans
      (CommitGolfCandidate.Permutation.LinkedSalt.reply_keyed CommitGolfCandidate.Permutation.LinkedSalt.period
        o.permutation k (coord i).1 (by rw [coord_mod]; exact kd)).symm
  · have big : 11 ≤ i.val := Nat.le_trans (linked_big i.val kd) (Nat.mod_le _ _)
    let j : Index := ⟨i.val - 11, by omega⟩
    have step : j.val + 11 = i.val := Nat.sub_add_cancel big
    have prev := h.previous i j rfl step r0 kd
    have e := CommitGolfCandidate.Permutation.LinkedSalt.reply_linked CommitGolfCandidate.Permutation.LinkedSalt.period
      o.permutation k (coord i).1 (by rw [coord_mod]; exact kd)
    rw [pred_coord i j step (by intro z; rw [z] at kd; exact kd (by decide))] at e
    exact (generated_linked o m i.val (groupReply o k j) hi r0 kd prev).trans e.symm

private theorem step_children_zeros_key (o : Oracle) (k : BitVec 192) (msg : Message)
    (regs : Reg → Word) (m : Memory) (i : Index) (h : Good o k msg regs m i.val)
    (dig : lowDigest (replyWords (digestReply o regs m i.val)) = digestWords (value o k msg i)) :
    (∀ j : Index, j.val < i.val + 1 → window (packetMem o regs m i.val) (leafWord j.val) = digestWords (value o k msg j)) ∧
    (∀ l g, l ≤ 17 → g < pentaCount (l + 1) → ∀ t, t < Quad.Commit.prefixWords l → packetMem o regs m i.val (pentaGroupWord l g + t) = 0) ∧
    KeyIntact (packetMem o regs m i.val) k := by
  have hi : i.val < 16777216 := i.isLt
  have same := packet_frame o regs m i.val
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    by_cases eq : j = i
    · subst j; exact (new_digest ..).trans dig
    · have ne : j.val ≠ i.val := fun hh => eq (Fin.ext hh)
      apply Eq.trans _ (h.children j (by omega)); funext a
      have t := a.isLt; have ix : j.val < 16777216 := j.isLt
      have sep := leaf_digest_separate j.val i.val (by omega)
      apply same _ hi
      · unfold leafWord groupWord keyWord saltWord; omega
      · unfold leafWord groupWord msgWord; omega
      · left; omega
  · intro l g hl hg t ht
    apply Eq.trans _ (h.zeros l g hl hg t ht)
    have hple := Quad.Commit.prefix_words_le l
    have below := group_below_salts l g (by omega) hg 0
    have above := trapdoor_below_levels l g (by omega)
    apply same _ hi
    · unfold keyWord; omega
    · right; unfold msgWord; omega
    · by_cases z0 : l = 0
      · subst z0
        have ht5 : t < 5 := by simpa [Quad.Commit.prefixWords] using ht
        rw [← group_word_level]
        rcases leaf_zero_prefix_separate i.val g with h1 | h2
        · right; omega
        · left; omega
      · have ig : i.val / 5 < pentaCount 1 := by change i.val / 5 < 3355444; omega
        have ord := level_order 0 l (i.val / 5) (by omega) (by omega) ig g
        have endW := leaf_write_end i.val
        rw [← group_word_level] at ord
        have e : groupWord (i.val / 5 + 1) = groupWord (i.val / 5) + 46 := by unfold groupWord; omega
        right; omega
  · intro j lo up
    apply Eq.trans _ (h.key j lo up)
    have sep := leaf_salt_separate i.val 0 hi
    apply same _ hi
    · omega
    · right; unfold msgWord keyWord saltWord; omega
    · right; unfold keyWord; omega

theorem good_step_head (o : Oracle) (k : BitVec 192) (msg : Message) (v : View) (i : Index)
    (h : Good o k msg v.regs v.mem i.val) (r0 : rank i.val = 0) :
    Good o k msg ((plan i.val).foldl (viewStep o) v).regs (packetMem o v.regs v.mem i.val) (i.val + 1) := by
  have hi : i.val < 16777216 := i.isLt
  have c1 : rank (i.val + 1) = 1 := by rw [rank_eq_mod] at r0 ⊢; omega
  have nlt : i.val + 1 < 16777216 := by
    have : i.val ≠ 16777215 := by intro e; rw [e] at r0; exact absurd r0 (by decide)
    omega
  let c : Index := ⟨i.val + 1, nlt⟩
  have hc : c.val = i.val + 1 := rfl
  have msgI := h.messages i le_rfl (by omega)
  have msgC := h.messages c (by omega) (by omega)
  have cw : msgWord (i.val + 1) = msgWord i.val + 32 := by unfold msgWord; omega
  have sec : secondWord i.val = msgWord i.val - 7 := by unfold secondWord; rw [if_pos r0]
  have win := head_second_window o v.mem i r0
  have gen := head_generated o k msg v.regs v.mem i h r0
  have fst := first_window o msg v.mem i msgI
  rw [if_pos r0] at fst
  have dig : lowDigest (replyWords (digestReply o v.regs v.mem i.val)) = digestWords (value o k msg i) := by
    unfold digestReply preSecond; rw [if_pos r0, sec]
    apply digest_from_window
    rw [win, gen, fst, msgI, salt_slice, coord_rank]
    congr 2; exact Fin.ext r0.symm
  obtain ⟨hCh, hZ, hK⟩ := step_children_zeros_key o k msg v.regs v.mem i h dig
  have grp : groupReply o k c = groupReply o k i := by
    unfold groupReply; rw [next_coord i c hc (by rw [hc]; omega)]
  refine ⟨?_, hCh, hZ, hK, ?_, ?_, ?_, ?_⟩
  · intro j lo ex
    have j2 : i.val + 2 ≤ j.val := by
      by_cases e : i.val + 1 = j.val
      · exact absurd e (ex c1)
      · omega
    apply Eq.trans _ (h.messages j (by omega) (by omega)); funext a
    have t := a.isLt; have ix : j.val < 16777216 := j.isLt
    apply packet_frame _ _ _ _ _ hi <;> simp only [msgWord, keyWord, saltWord, leafWord, groupWord] at * <;> omega
  · intro j eq _
    have ej : j = c := Fin.ext (by omega)
    rw [ej]
    have gw : genWord (i.val + 1) = msgWord i.val + 16 := by
      unfold genWord; rw [c1, show i.val + 1 - 1 = i.val by omega]
    rw [gw, head_generator _ _ _ _ hi r0, gen, grp]
  · intro j eq _
    have ej : j = c := Fin.ext (by omega)
    rw [ej]
    constructor
    · intro t
      rw [cw, show msgWord i.val + 32 + 10 + t.val = msgWord i.val + 42 + t.val by omega,
        head_c_reply _ _ _ _ hi r0 t, c_first_eq]
      have fc := first_window o msg v.mem c msgC
      rw [hc, if_neg (show ¬rank (i.val + 1) = 0 by omega), cw] at fc
      unfold callReply at fc; rw [fc]
    · intro t
      have tt := t.isLt
      rw [cw, show msgWord i.val + 32 + 21 + t.val = msgWord i.val + 53 + t.val by omega,
        head_c_tail o v.regs v.mem i.val hi r0 (msgWord i.val + 53 + t.val) (by omega) (by omega)]
      have e := congrFun msgC ⟨21 + t.val, by omega⟩
      simp only [window] at e
      rw [hc, cw] at e
      rw [← e]; congr 1; omega
  · intro j eq rk; rw [c1] at rk; omega
  · intro _ _ _ _ rk; rw [c1] at rk; omega

theorem good_step_c (o : Oracle) (k : BitVec 192) (msg : Message) (v : View) (i : Index)
    (h : Good o k msg v.regs v.mem i.val) (r1 : rank i.val = 1)
    (x10 : v.regs .x10 = wordAddress (entryWord i.val)) :
    Good o k msg ((plan i.val).foldl (viewStep o) v).regs (packetMem o v.regs v.mem i.val) (i.val + 1) := by
  have hi : i.val < 16777216 := i.isLt
  have r0 : rank i.val ≠ 0 := by omega
  have grpI := h.group i rfl r0
  obtain ⟨pr, pt⟩ := h.pending i rfl r1
  have gw : genWord i.val + 23 = msgWord i.val + 7 := by
    have hr := genWord_rank i.val 1 r1
    have hlow : 32 ≤ msgWord i.val := by unfold msgWord; omega
    omega
  have saltW : (window v.mem (msgWord i.val + 7) : Words 2) = saltWords (chainSalts o k i) := by
    have sw := Counter.slice_window _ ⟨1, by decide⟩ _ _ grpI
    rw [show Counter.sliceStart ⟨1, by decide⟩ = 23 by decide, gw] at sw
    rw [sw, salt_slice, coord_rank]
    congr 1; exact Fin.ext r1.symm
  have sec : secondWord i.val = msgWord i.val + 7 := by unfold secondWord; rw [if_neg r0]
  have dig : lowDigest (replyWords (digestReply o v.regs v.mem i.val)) = digestWords (value o k msg i) := by
    unfold digestReply preSecond; rw [if_neg r0, if_pos r1, sec]
    apply digest_from_window
    have tag : v.regs .x10 = wordAddress (msgWord i.val + 7) := by
      rw [x10]; unfold entryWord; rw [if_pos (by omega)]
    exact c_second_window v.regs v.mem i r0 tag _ _ _ saltW pr pt
  obtain ⟨hCh, hZ, hK⟩ := step_children_zeros_key o k msg v.regs v.mem i h dig
  have n2 : rank (i.val + 1) = 2 := by rw [rank_eq_mod] at r1 ⊢; omega
  refine ⟨?_, hCh, hZ, hK, ?_, ?_, ?_, ?_⟩
  · intro j lo _
    apply Eq.trans _ (h.messages j (by omega) (by intro _ e; rw [← e] at lo; omega)); funext a
    have t := a.isLt; have ix : j.val < 16777216 := j.isLt
    apply c_frame _ _ _ _ _ r1 <;> simp only [msgWord, leafWord, groupWord] at * <;> omega
  · intro j eq _
    have gn := next_genWord i.val (by omega)
    have g1 := genWord_rank i.val 1 r1
    have grp : groupReply o k j = groupReply o k i := by
      unfold groupReply; rw [next_coord i j eq.symm (by rw [← eq]; omega)]
    rw [gn, grp, ← grpI]; funext a
    have t := a.isLt
    apply c_frame _ _ _ _ _ r1
    · omega
    · left; unfold leafWord groupWord; unfold msgWord at g1; omega
  · intro _ _ rk; omega
  · intro _ _ rk; omega
  · intro _ _ _ _ rk; omega

theorem good_step_follower (o : Oracle) (k : BitVec 192) (msg : Message) (v : View) (i : Index)
    (h : Good o k msg v.regs v.mem i.val) (r0 : rank i.val ≠ 0) (r1 : rank i.val ≠ 1) :
    Good o k msg ((plan i.val).foldl (viewStep o) v).regs (packetMem o v.regs v.mem i.val) (i.val + 1) := by
  have hi : i.val < 16777216 := i.isLt
  have rl := rank_lt i.val
  have grpI := h.group i rfl r0
  have msgI := h.messages i le_rfl (by omega)
  have g := genWord_rank i.val (rank i.val) rfl
  have gen (t : Nat) (ht : t < 25) : v.mem (genWord i.val + t) = replyWords (groupReply o k i) ⟨t, ht⟩ :=
    congrFun grpI ⟨t, ht⟩
  have saltEq : followerSalt v.regs v.mem i.val = saltWords (chainSalts o k i) := by
    rw [salt_slice, coord_rank]; funext d
    have hd := d.isLt
    unfold followerSalt Counter.slice Counter.sliceStart
    simp only [Fin.val_mk, r0, r1, ite_false]
    split
    · unfold sourceWord; rw [Nat.add_assoc, gen (2 * (rank i.val - 1) + d.val) (by omega)]
    · obtain ⟨p14, p15⟩ := h.prefetched i rfl (by omega)
      split
      · rw [p14]; congr 1; apply Fin.ext; simp only [Fin.val_mk]; omega
      · rw [p15]; congr 1; apply Fin.ext; simp only [Fin.val_mk]; omega
  have sec : secondWord i.val = msgWord i.val + 7 := by unfold secondWord; rw [if_neg r0]
  have fst := first_window o msg v.mem i msgI
  rw [if_neg r0] at fst
  have dig : lowDigest (replyWords (digestReply o v.regs v.mem i.val)) = digestWords (value o k msg i) := by
    unfold digestReply preSecond; rw [if_neg r0, if_neg r1, sec]
    apply digest_from_window
    rw [follower_second_window o v.regs v.mem i r0 r1, saltEq, fst, msgI]
  obtain ⟨hCh, hZ, hK⟩ := step_children_zeros_key o k msg v.regs v.mem i h dig
  have keepLow (a : Nat) (ha : a < msgWord i.val - 4) : packetMem o v.regs v.mem i.val a = v.mem a :=
    follower_frame _ _ _ _ _ hi r0 (Or.inl ha) (Or.inl (by unfold msgWord leafWord groupWord at *; omega))
  have gLe : genWord i.val + 25 ≤ msgWord i.val - 4 := by
    have r2 : 2 ≤ rank i.val := by omega
    have ri : rank i.val ≤ i.val := by rw [rank_eq_mod]; exact Nat.mod_le i.val 11
    unfold genWord msgWord; omega
  have pf := plan_prefetch o v i.val
  refine ⟨?_, hCh, hZ, hK, ?_, ?_, ?_, ?_⟩
  · intro j lo _
    apply Eq.trans _ (h.messages j (by omega) (by omega)); funext a
    have t := a.isLt; have ix : j.val < 16777216 := j.isLt
    apply follower_frame _ _ _ _ _ hi r0 <;> simp only [msgWord, leafWord, groupWord] at * <;> omega
  · intro j eq act
    have gn := next_genWord i.val (by omega)
    have grp : groupReply o k j = groupReply o k i := by
      unfold groupReply; rw [next_coord i j eq.symm (by rw [← eq]; omega)]
    rw [gn, grp, ← grpI]; funext a
    have t := a.isLt
    exact keepLow _ (by omega)
  · intro _ _ rk
    have ne : rank (i.val + 1) ≠ 0 := by omega
    have rn := rank_next i.val ne
    omega
  · intro j eq rk
    have ne : rank (i.val + 1) ≠ 0 := by omega
    have rn := rank_next i.val ne
    have grp : groupReply o k j = groupReply o k i := by
      unfold groupReply; rw [next_coord i j eq.symm (by rw [← eq]; omega)]
    rw [grp]
    by_cases e8 : rank i.val = 8
    · obtain ⟨p14, p15⟩ := pf.1 e8
      have at18 (t : Nat) (ht : t < 2) : preSecond o v.regs v.mem i.val (genWord i.val + (18 + t)) =
          replyWords (groupReply o k i) ⟨18 + t, by omega⟩ := by
        have gs : genWord i.val + 25 ≤ msgWord i.val := by omega
        rw [pre_packet o v.regs v.mem i.val (genWord i.val + (18 + t))
            (Or.inl (by unfold msgWord leafWord groupWord at *; omega)),
          keepLow (genWord i.val + (18 + t)) (by omega), gen (18 + t) (by omega)]
      exact ⟨p14.trans (at18 0 (by decide)), p15.trans (at18 1 (by decide))⟩
    · obtain ⟨p14, p15⟩ := pf.2 e8
      obtain ⟨q14, q15⟩ := h.prefetched i rfl (by omega)
      exact ⟨p14.trans q14, p15.trans q15⟩
  · intro c j eq step rk linked
    have nz : (i.val + 1) % 3740 ≠ 0 := by intro z; rw [z] at linked; exact linked (by decide)
    clear linked
    have r10 : rank i.val = 10 := by rw [rank_eq_mod] at rk ⊢; omega
    have grp : groupReply o k j = groupReply o k i := by
      unfold groupReply; congr 1; apply Fin.ext; simp only [coord]
      have : i.val % 3740 ≠ 3739 := by intro e; apply nz; omega
      have h10 : i.val % 3740 % 11 = 10 := r10
      omega
    have gw : genWord (i.val + 1 - 11) = genWord i.val := by
      have big : 10 ≤ i.val % 3740 := by unfold rank at r10; omega
      have st : i.val + 1 - 11 = i.val - 10 := by omega
      have r0' : rank (i.val + 1 - 11) = 0 := by rw [rank_eq_mod] at r10 ⊢; omega
      unfold genWord; rw [r0', r10, st, Nat.sub_zero]
    rw [gw, grp, ← grpI]; funext a
    have t := a.isLt
    exact keepLow _ (by omega)

theorem good_step (o : Oracle) (k : BitVec 192) (msg : Message) (v : View) (i : Index)
    (h : Good o k msg v.regs v.mem i.val) (x10 : v.regs .x10 = wordAddress (entryWord i.val)) :
    Good o k msg ((plan i.val).foldl (viewStep o) v).regs ((plan i.val).foldl (viewStep o) v).mem (i.val + 1) := by
  rw [plan_meaning]
  by_cases r0 : rank i.val = 0
  · exact good_step_head o k msg v i h r0
  by_cases r1 : rank i.val = 1
  · exact good_step_c o k msg v i h r1 x10
  exact good_step_follower o k msg v i h r0 r1

theorem good_congr (o : Oracle) (k : BitVec 192) (msg : Message) (regs regs' : Reg → Word)
    (m m' : Memory) (n : Nat) (er : ∀ r, regs' r = regs r) (eq : ∀ w < 2^33, m' w = m w)
    (bound : n ≤ 16777216) (h : Good o k msg regs m n) : Good o k msg regs' m' n := by
  constructor
  · intro i hi ex; apply Eq.trans _ (h.messages i hi ex); funext j
    apply eq; have := j.isLt; have ix : i.val < 16777216 := i.isLt; unfold msgWord; omega
  · intro i hi; apply Eq.trans _ (h.children i hi); funext j
    apply eq; have := j.isLt; have ix : i.val < 16777216 := i.isLt; unfold leafWord groupWord; omega
  · intro l g hl hg t ht
    have below := group_below_salts l g (by omega) hg 0
    have := Quad.Commit.prefix_words_le l
    exact (eq _ (by unfold saltWord at below; omega)).trans (h.zeros l g hl hg t ht)
  · intro j hj hi; exact (eq _ (by unfold keyWord saltWord; omega)).trans (h.key j hj hi)
  · intro i hi a; apply Eq.trans _ (h.group i hi a); funext v
    apply eq; have := v.isLt; have ix : i.val < 16777216 := i.isLt; unfold genWord msgWord; omega
  · intro i hi a
    obtain ⟨p1, p2⟩ := h.pending i hi a
    have ix : i.val < 16777216 := i.isLt
    exact ⟨fun j => (eq _ (by have := j.isLt; unfold msgWord; omega)).trans (p1 j),
      fun j => (eq _ (by have := j.isLt; unfold msgWord; omega)).trans (p2 j)⟩
  · intro i hi a
    obtain ⟨p14, p15⟩ := h.prefetched i hi a
    exact ⟨(er _).trans p14, (er _).trans p15⟩
  · intro i j hi hj r l; apply Eq.trans _ (h.previous i j hi hj r l); funext v
    apply eq; have := v.isLt; have ix : i.val < 16777216 := i.isLt; unfold genWord msgWord; omega

theorem fixed_packet_good (o : Oracle) (k : BitVec 192) (msg : Message) (s : MachineState)
    (i : Index) (hi : i.val < 16777215) (r : PacketRegs s i.val)
    (h : Good o k msg s.getReg (memoryView s) i.val) :
    let next := (plan i.val).foldl (fixedStep o) s
    Good o k msg next.getReg (memoryView next) (i.val + 1) := by
  let v : View := ⟨s.getReg, memoryView s⟩
  have mat := matches_ops o s v _ (walk_post _ _ _ (packet_walk s i.val hi r)).1 (matches_initial s)
  exact good_congr o k msg _ _ _ _ _ mat.1 mat.2 (by omega) (good_step o k msg v i h r.msg)

theorem fixed_trailing_good (o : Oracle) (k : BitVec 192) (msg : Message) (s : MachineState)
    (r : PacketRegs s 16777215) (h : Good o k msg s.getReg (memoryView s) 16777215) :
    let next := trailingPlan.foldl (fixedStep o) s
    Good o k msg next.getReg (memoryView next) 16777216 := by
  let v : View := ⟨s.getReg, memoryView s⟩
  have mat := matches_ops o s v _ (walk_post _ _ _ (trailing_walk s r)).1 (matches_initial s)
  have eq := trailing_plan_meaning o v
  have mm := mat.2; rw [eq] at mm
  let lastIdx : Index := ⟨16777215, by decide⟩
  have hGood := good_step_follower o k msg v lastIdx h (by decide) (by decide)
  exact good_congr o k msg _ _ _ _ _
    (fun reg => mat.1 reg) (fun w hw => mm w hw) (by decide)
    (by
      refine ⟨hGood.messages, hGood.children, hGood.zeros, hGood.key, hGood.group, hGood.pending, ?_, hGood.previous⟩
      intro j hj; exfalso; have : j.val < 16777216 := j.isLt; omega)

end TwoPermutationPrototype.PentaGrouped
