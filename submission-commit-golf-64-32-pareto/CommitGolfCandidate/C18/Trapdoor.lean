import CommitGolfCandidate.C18.Leaf
import CommitGolfCandidate.GradedReference.C8Spec

/-! Reference reconstruction under the sparse 240N-byte trapdoor contract.
The stored permutation block is the raw reply; beside it the trapdoor keeps the
folded low word of the leaf window.
Only heights 6 through 24 are ever assumed present in the heap. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf GradedParent GradedParent.C8
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8192

theorem xor_mask (x : BitVec 256) (f : BitVec 64) :
    x ^^^ ((0 : BitVec 192) ++ f) = hi 192 64 x ++ (lo 192 64 x ^^^ f) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [hi, lo, BitVec.getLsbD_xor, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : j < 64
  · simp [h]
  · simp only [h, ↓reduceIte]
    simp [show j - 64 < 192 by omega, show 64 + (j-64) = j by omega]

structure Sparse where
  stored : Index → Block
  lowWord : Index → BitVec 64
  high : Nat → Digest
  cell : Nat → Nat → Digest

def leaves (t : Sparse) : DigestTape := fun i => rot i (hi 192 64 (window i (t.stored i)) ++ t.lowWord i)
def nodes (t : Sparse) (c : Compression) (n : Nat) : Digest :=
  if n < 524288 ∧ (n < 131072 ∨ 262144 ≤ n) then t.high n else gradedHeap c (leaves t) n

def raw (t : Sparse) (i : Index) := t.stored i
def recoverSalt (t : Sparse) (p : BiPermutation Block) (i : Index) : Salt120 :=
  saltFieldB (!decide (c3pEven i)) (p.inverse (raw t i))

def tape (c : Compression) (p : BiPermutation Block) (m : Message) (s : CompleteSaltTape120) :
    DigestTape := fun i => digest c p.forward i (messageWords m i) (s i)

/-- Right children of hardened parents (heights 8 to 15). Their stored top 16 bits
may still carry the parent's first-call tag; only their low 240 bits are specified. -/
def TagClass (n : Nat) : Prop := n % 2 = 1 ∧ 512 ≤ n ∧ n < 131072

instance (n : Nat) : Decidable (TagClass n) := by unfold TagClass; infer_instance

structure Fits (t : Sparse) (c : Compression) (p : BiPermutation Block) (m : Message)
    (s : CompleteSaltTape120) : Prop where
  z : ∀ i, t.stored i = p.forward (input c i (messageWords m i) (s i))
  u : ∀ i, t.lowWord i = lo 192 64 (window i (t.stored i)) ^^^ feedB (!decide (c3pEven i)) (qDig c i (messageWords m i))
  high : ∀ n, 0 < n → n < 524288 ∧ (n < 131072 ∨ 262144 ≤ n) → ¬ TagClass n → t.high n = gradedHeap c (tape c p m s) n
  low : ∀ n, 0 < n → n < 524288 ∧ (n < 131072 ∨ 262144 ≤ n) →
    GradedParent.C2.T.drop240 (t.high n) =
      GradedParent.C2.T.drop240 (gradedHeap c (tape c p m s) n)

  cache : ∀ g, g < 262144 →
    let v := gradedHeap c (tape c p m s)
    let j := 2*(262144+g)+(1-g%2)
    t.cell g 8 = v (2*j) ∧ t.cell g 9 = v (2*j+1) ∧
      t.cell g (16-15*(g%2)) = v (2*(262144+g)+g%2)

variable {t : Sparse} {c : Compression} {p : BiPermutation Block} {m : Message} {s : CompleteSaltTape120}

theorem read_salt (h : Fits t c p m s) (i : Index) : recoverSalt t p i = s i := by
  unfold recoverSalt raw
  rw [h.z i,p.leftInverse]
  exact salt_inputB _ _ _ _

theorem read_leaves (h : Fits t c p m s) : leaves t = tape c p m s := by
  funext i
  unfold leaves tape digest maskB
  rw [h.u i, ← h.z i, xor_mask]

theorem read_node (h : Fits t c p m s) (n : Nat) (g : 0 < n) (nt : ¬ TagClass n) :
    nodes t c n = gradedHeap c (tape c p m s) n := by
  unfold nodes
  split
  · exact h.high n g (by assumption) nt
  · rw [read_leaves h]

theorem read_low (h : Fits t c p m s) (n : Nat) (g : 0 < n) :
    GradedParent.C2.T.drop240 (nodes t c n) =
      GradedParent.C2.T.drop240 (gradedHeap c (tape c p m s) n) := by
  unfold nodes
  split
  · exact h.low n g (by assumption)
  · rw [read_leaves h]

theorem fieldBits_low {w : Nat} (h1 : 192 ≤ w) (h2 : w ≤ 240) {a b : Digest}
    (e : GradedParent.C2.T.drop240 a = GradedParent.C2.T.drop240 b) :
    fieldBits w a = fieldBits w b := by
  unfold fieldBits encodeVal
  have hlt : w < 256 := by omega
  simp only [h1, hlt, and_self, ↓reduceIte]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  have := congrArg (fun v : BitVec 240 => v.getLsbD j) e
  simp only [GradedParent.C2.T.drop240, BitVec.getLsbD_extractLsb', Nat.zero_add] at this
  simpa [show j < 240 by omega] using this

theorem read_bits (h : Fits t c p m s) (n : Nat) (g : 0 < n) (w : Nat)
    (hw : (192 ≤ w ∧ w ≤ 240) ∨ ¬ TagClass n) :
    fieldBits w (nodes t c n) = fieldBits w (gradedHeap c (tape c p m s) n) := by
  by_cases tc : TagClass n
  · have hpair := hw.resolve_right (not_not.mpr tc)
    exact fieldBits_low hpair.1 hpair.2 (read_low h n g)
  · rw [read_node h n g tc]

def fieldView (f : Nat × Digest) : Nat × List Bool := (f.1, fieldBits f.1 f.2)

theorem encode_congr : ∀ (fs gs : List (Nat × Digest)), fs.map fieldView = gs.map fieldView →
    encodeFields fs = encodeFields gs := by
  have parts : ∀ (fs gs : List (Nat × Digest)), fs.map fieldView = gs.map fieldView →
      fs.flatMap (fun f => wordPart f.1 f.2) = gs.flatMap (fun f => wordPart f.1 f.2) ∧
      fs.flatMap (fun f => restPart f.1 f.2) = gs.flatMap (fun f => restPart f.1 f.2) := by
    intro fs
    induction fs with
    | nil => intro gs e; cases gs with
      | nil => exact ⟨rfl,rfl⟩
      | cons _ _ => simp at e
    | cons f fs ih =>
      intro gs e
      cases gs with
      | nil => simp at e
      | cons g gs =>
        simp only [List.map_cons, List.cons.injEq, fieldView, Prod.mk.injEq] at e
        obtain ⟨⟨w,b⟩,rest⟩ := e
        obtain ⟨a1,a2⟩ := ih gs rest
        have hw : wordPart f.1 f.2 = wordPart g.1 g.2 := by unfold wordPart; rw [b, w]
        have hr : restPart f.1 f.2 = restPart g.1 g.2 := by unfold restPart; rw [b, w]
        simp only [List.flatMap_cons]
        exact ⟨by rw [hw, a1], by rw [hr, a2]⟩
  intro fs gs e
  obtain ⟨a,b⟩ := parts fs gs e
  unfold encodeFields
  rw [a,b]

theorem xor_one_ge (n : Nat) : n ≤ (n ^^^ 1) + 1 := by
  by_cases e : n % 2 = 0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr e)]; omega
  · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))]; omega

theorem level_ok (i : Index) (level : Nat) (h1 : 1 ≤ level) (h2 : level < 15) :
    (192 ≤ levelWidth level ∧ levelWidth level ≤ 240) ∨ ¬ TagClass (((LENGTH+i.val) / 2^level) ^^^ 1) := by
  by_cases e : level = 1
  · right
    subst e
    have size : LENGTH = 16777216 := rfl
    have hi := i.isLt
    intro tc
    have lo : 8388608 ≤ (LENGTH+i.val)/2^1 := by
      rw [pow_one, Nat.le_div_iff_mul_le (by decide)]; omega
    have x := xor_one_ge ((LENGTH+i.val)/2^1)
    unfold TagClass at tc
    omega
  · left; unfold levelWidth; split_ifs <;> omega

def record (a : Sparse) (f : Compression) (π : BiPermutation Block) (i : Index) :
    List (Nat × Digest) :=
  (128, (recoverSalt a π i).setWidth 256) ::
    (List.range 15).map fun h => (levelWidth h,
      if h = 0 then leaves a (mate i)
      else nodes a f (((LENGTH+i.val) / 2^h) ^^^ 1))

theorem read_record (h : Fits t c p m s) (i : Index) :
    (record t c p i).map fieldView = (positionFields120 (gradedHeap c (tape c p m s)) i (s i)).map fieldView := by
  unfold record positionFields120
  rw [read_salt h]
  simp only [List.map_cons, List.map_map]
  apply congrArg (List.cons _)
  refine List.map_congr_left fun level hl => ?_
  have hl' := List.mem_range.mp hl
  simp only [Function.comp, fieldView]
  by_cases z : level = 0
  · subst z
    rw [ite_eq_left rfl,read_leaves h,pow_zero,Nat.div_one,leaf_mate_node i.val i.isLt]
    rw [(gradedHeap_leaf c (tape c p m s) (mate i)).symm]
    rfl
  · rw [ite_eq_right z]
    apply congrArg (Prod.mk _)
    exact read_bits h _ (level_node_pos i.val i.isLt level (by omega) (by omega)).1 _
      (level_ok i level (by omega) hl')

def reconstruct (a : Sparse) (f : Compression) (π : BiPermutation Block) (pos : Positions) : Proof :=
  if pos.card = 0 then [] else
    encodeFields ((pos.attach.sort (fun i j => i.val ≤ j.val)).flatMap (fun i => record a f π i.val) ++
      (capFrontierNodes (sortedGroups pos) 1 9).map (fun n => (capWidth n,nodes a f n)))

theorem sparse_view (h : Fits t c p m s) (pos : Positions) :
    (t.high 1,reconstruct t c p pos) = honestView c4Builder120 c p m pos s := by
  rw [view_eq]
  change _ = (gradedHeap c (tape c p m s) 1, c4Proof120 (gradedHeap c (tape c p m s)) pos (fun i => s i.val))
  rw [h.high 1 (by decide) (by decide) (by unfold TagClass; omega),c4Proof120_eq]
  congr 1
  unfold reconstruct
  split_ifs with hc
  · rfl
  · apply encode_congr
    rw [List.map_append, List.map_append, List.map_flatMap, List.map_flatMap, List.map_map, List.map_map]
    apply congrArg₂ List.append
    · refine congrArg (fun f => List.flatMap f _) ?_
      funext i
      exact read_record h i.val
    · refine List.map_congr_left fun n hn => ?_
      obtain ⟨a,b⟩ := frontier_range (sortedGroups pos) 9 1 le_rfl (by norm_num) n hn
      simp only [Function.comp, fieldView]
      apply congrArg (Prod.mk _)
      exact read_bits h n a _ (Or.inl (by unfold capWidth; split_ifs <;> omega))

end GradedTwoPermutation.Sampling.C18
