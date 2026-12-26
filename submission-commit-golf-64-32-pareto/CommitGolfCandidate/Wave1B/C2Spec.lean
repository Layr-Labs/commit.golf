import CommitGolfCandidate.Wave1B.Semantics

/-! # c2 frontier codec for `k = 128`

For a batch of exactly 128 positions the opening proof drops the 4096-byte height-17 layer.
Each non-first record of a height-17 group (`grp i = i / 2^17`, the record's group equals the
previous record's group) does not need its level-16 sibling, which follows from the group's first
record. Its slot 16 (bytes `528..560` of the record) carries instead the next height-17 layer node
of a group that no position covers (rank matching: the `r`-th non-first record carries the `r`-th
uncovered group). Every other batch size keeps the lane C format.

`c2Patch ps L` turns the lane C proof `L` (records ++ layer) into the c2 proof. -/

namespace GradedTwoPermutation.Sampling.Wave1B
open CommitGolf GradedParent GradedTwoPermutation.Sampling

set_option autoImplicit false

/-- Height-17 group of a position. -/
def grp (i : Nat) : Nat := i / 131072

/-- Record `j` is a non-first record of its group. -/
def nfB (ps : List Nat) (j : Nat) : Bool :=
  decide (0 < j) && (grp (ps.getD j 0) == grp (ps.getD (j - 1) 0))

/-- Group `g` holds one of the 128 positions. -/
def covB (ps : List Nat) (g : Nat) : Bool :=
  (List.range 128).any fun j => grp (ps.getD j 0) == g

def nfList (ps : List Nat) : List Nat := (List.range 128).filter (nfB ps)
def uncList (ps : List Nat) : List Nat := (List.range 128).filter fun g => !covB ps g

/-- Overwrite `blk.length` bytes of `L` at `off`. -/
def setBlock (L : Proof) (off : Nat) (blk : Proof) : Proof :=
  L.take off ++ blk ++ L.drop (off + blk.length)

/-- One step of the fill over groups `g = 0..127`: an uncovered group's layer node goes into slot 16
of the next non-first record (if any is left). -/
def wStep (ps : List Nat) (L : Proof) (st : Proof × Nat) (g : Nat) : Proof × Nat :=
  if covB ps g then st else
    (if h : st.2 < (nfList ps).length then
      setBlock st.1 (560 * (nfList ps)[st.2] + 528) ((L.drop (71680 + 32 * g)).take 32)
     else st.1, st.2 + 1)

def c2Patch (ps : List Nat) (L : Proof) : Proof :=
  ((List.range 128).foldl (wStep ps L) (L.take 71680, 0)).1

/-- Sorted positions as naturals. -/
def sortedIdx (p : Positions) : List Nat := (p.sort (· ≤ ·)).map Fin.val

/-- The c2 proof from the lane C proof. -/
def c2Out (p : Positions) (L : Proof) : Proof :=
  if p.card = 128 then c2Patch (sortedIdx p) L else L

/-- The c2 transcript builder. -/
def c2Builder : TranscriptBuilder := fun compress positions salts leaves =>
  ((binBuilder compress positions salts leaves).1,
    c2Out positions (binBuilder compress positions salts leaves).2)

theorem setBlock_length (L : Proof) (off : Nat) (blk : Proof) (h : off + blk.length ≤ L.length) :
    (setBlock L off blk).length = L.length := by
  unfold setBlock
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem nfList_lt (ps : List Nat) (r : Nat) (h : r < (nfList ps).length) : (nfList ps)[r] < 128 := by
  have hm : (nfList ps)[r] ∈ nfList ps := List.getElem_mem h
  unfold nfList at hm
  exact List.mem_range.mp (List.mem_filter.mp hm).1

theorem wFold_length (ps : List Nat) (L : Proof) (hL : 75776 ≤ L.length) :
    ∀ (gs : List Nat) (st : Proof × Nat), (∀ g ∈ gs, g < 128) → st.1.length = 71680 →
      (gs.foldl (wStep ps L) st).1.length = 71680
  | [], st, _, h => h
  | g :: gs, st, hg, h => by
    rw [List.foldl_cons]
    refine wFold_length ps L hL gs _ (fun x hx => hg x (List.mem_cons_of_mem _ hx)) ?_
    have hg0 : g < 128 := hg g List.mem_cons_self
    unfold wStep
    split
    · exact h
    · dsimp only
      split
      · rename_i hr
        have hn := nfList_lt ps st.2 hr
        have hb : ((L.drop (71680 + 32 * g)).take 32).length = 32 := by
          simp only [List.length_take, List.length_drop]; omega
        rw [setBlock_length _ _ _ (by rw [hb, h]; omega), h]
      · exact h

theorem c2Patch_length (ps : List Nat) (L : Proof) (hL : 75776 ≤ L.length) :
    (c2Patch ps L).length = 71680 := by
  unfold c2Patch
  exact wFold_length ps L hL _ _ (fun g hg => List.mem_range.mp hg)
    (by simp only [List.length_take]; omega)

theorem c2Builder_size (c : Compression) (p : Positions) (s : OpenedSalts p)
    (v : DigestTape) (h : p.card = 128) : (c2Builder c p s v).2.length ≤ 71680 := by
  change (c2Out p (binProof (binHeap c v) p s)).length ≤ 71680
  unfold c2Out
  rw [if_pos h, c2Patch_length _ _ (by rw [binProof_length, h]; decide)]


/-! ### Step lemmas used by the machine proofs -/

def nfUpTo (ps : List Nat) (j : Nat) : List Nat := (List.range j).filter (nfB ps)
def covUpTo (ps : List Nat) (j g : Nat) : Bool := (List.range j).any fun i => grp (ps.getD i 0) == g

theorem nfList_eq (ps : List Nat) : nfList ps = nfUpTo ps 128 := rfl
theorem covB_eq (ps : List Nat) (g : Nat) : covB ps g = covUpTo ps 128 g := rfl

theorem nfUpTo_succ (ps : List Nat) (j : Nat) :
    nfUpTo ps (j + 1) = nfUpTo ps j ++ (if nfB ps j then [j] else []) := by
  unfold nfUpTo
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : nfB ps j <;> simp [h]

theorem nfUpTo_zero (ps : List Nat) : nfUpTo ps 0 = [] := rfl

theorem covUpTo_succ (ps : List Nat) (j g : Nat) :
    covUpTo ps (j + 1) g = (covUpTo ps j g || grp (ps.getD j 0) == g) := by
  unfold covUpTo
  rw [List.range_succ, List.any_append]
  simp

theorem covUpTo_zero (ps : List Nat) (g : Nat) : covUpTo ps 0 g = false := rfl

/-- The fill fold after the first `g` groups. -/
def wFold (ps : List Nat) (L : Proof) (g : Nat) : Proof × Nat :=
  (List.range g).foldl (wStep ps L) (L.take 71680, 0)

theorem wFold_succ (ps : List Nat) (L : Proof) (g : Nat) :
    wFold ps L (g + 1) = wStep ps L (wFold ps L g) g := by
  unfold wFold
  rw [List.range_succ, List.foldl_append]
  rfl

theorem wFold_zero (ps : List Nat) (L : Proof) : wFold ps L 0 = (L.take 71680, 0) := rfl

theorem c2Patch_eq_wFold (ps : List Nat) (L : Proof) : c2Patch ps L = (wFold ps L 128).1 := rfl

theorem flatMap32_block (f : Nat → Proof) (hf : ∀ j, (f j).length = 32) :
    ∀ n g, g < n → (((List.range n).flatMap f).drop (32 * g)).take 32 = f g
  | 0, g, h => absurd h (by omega)
  | n + 1, g, h => by
    have hlen : ((List.range n).flatMap f).length = 32 * n := by
      simp only [List.length_flatMap, hf, List.map_const', List.length_range, List.sum_replicate,
        smul_eq_mul, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hg : g < n
    · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length
        (by rw [List.length_drop]; omega)]
      exact flatMap32_block f hf n g hg
    · have hgn : g = n := by omega
      subst hgn
      rw [List.drop_left' (by rw [hlen]), List.take_of_length_le (by rw [hf])]

theorem layer17Bytes_block (h : Nat → Digest) (g : Nat) (hg : g < 128) :
    ((layer17Bytes h).drop (32 * g)).take 32 = digestBytes (h (128 + g)) := by
  unfold layer17Bytes
  exact flatMap32_block (fun j => digestBytes (h (128 + j))) (fun j => digestBytes_length _) 128 g hg

end GradedTwoPermutation.Sampling.Wave1B

namespace C19B.Op
open CommitGolf CommitGolf.Riscv OracleComp
open GradedParent GradedParent.C8 GradedParent.C18Machine
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18 GradedTwoPermutation.Sampling.Wave1B

set_option autoImplicit false

/-- The opener emits the c2 transform of the reference reconstruction. -/
def OpenMeaningC2 : Prop :=
  ∀ (o : Oracle) (m : Message) (s : CompleteSaltTape) (r : Published),
    Matches o m s r → ∀ p : Positions,
    output o r.2 p = c2Out p (reconstruct (sparse r.2) o.compression
      (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) p)

theorem sparse_fields_c2 (values : OpenMeaningC2) {o : Oracle} {m : Message} {s : CompleteSaltTape}
    {r : Published} (ok : Matches o m s r) (p : Positions) :
    (r.1, output o r.2 p) = GradedTwoPermutation.Sampling.C18.honestView c2Builder o.compression
      (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) m p s := by
  have hv := sparse_view ok.2 p
  rw [view_eq] at hv
  rw [view_eq]
  change _ = ((binBuilder _ _ _ _).1, c2Out p (binBuilder _ _ _ _).2)
  rw [← hv, values o m s r ok p, ← ok.1]

theorem refinement_c2 (free : CoinFree) (commit : CommitMeaning) (values : OpenMeaningC2) :
    TranscriptRefinesView candidate.scheme (GradedTwoPermutation.Sampling.C18.honestView c2Builder) := by
  intro o m p
  obtain ⟨result, run, ok⟩ := commit o m
  rw [one_phase free]
  apply (run.bind_left (fun r : Published => (pure (r.1, output o r.2 p) : ProbComp _))).trans
  simp only [bind_assoc, pure_bind]
  apply (packed_salt_tape_uniform (fun t =>
    (pure ((result t).1, output o (result t).2 p) : ProbComp _))).trans
  apply EvalDistEq.bind_right
  intro salts
  rw [sparse_fields_c2 values (ok salts) p]

end C19B.Op
