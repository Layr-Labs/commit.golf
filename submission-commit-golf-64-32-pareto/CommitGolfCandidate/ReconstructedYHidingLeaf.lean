import CommitGolfCandidate.ReconstructedYLeaf
import CommitGolfCandidate.ReconstructedYMirrorEager

/-! # The Y leaf in the form of the direct 120-bit hiding argument

Port of lane D's `C18/Leaf.lean` interface (0xplemonade-style leaf: one permutation call whose window
carries the leaf index and the private 120-bit salt, digest = low 256 bits of the reply xor a known
feed-forward mask) to the Y window of `ReconstructedYLeaf.lean`:

* `tag i` = the three tag bytes `C ‖ B ‖ A` (bits 568, 440, 184 of the window), injective on `Index`;
* `saltField` = window bits 448..567;
* `split c msg i : Block ≃ BitVec 256 × BitVec 1344` sends a reply `y` to its leaf digest
  `outputDigest y ⊕ outputDigest (yFeed q)` and its unpublished top 1344 bits. -/

namespace TwoPermutationPrototype.Sampling.YHiding
open CommitGolf OracleComp CommitGolfCandidate CommitGolfCandidate.YGate TwoPermutationPrototype.RV64
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

abbrev Salt120 := BitVec 120
abbrev CompleteSaltTape120 := Index → Salt120
abbrev OpenedSalts120 (positions : Positions) := {i : Index // i ∈ positions} → Salt120
abbrev UnopenedSalts120 (positions : Positions) := HiddenIndex positions → Salt120
abbrev TranscriptBuilder120 := Compression → (positions : Positions) →
  OpenedSalts120 positions → DigestTape → Commitment × Proof
abbrev TranscriptView120 := Compression → BiPermutation Block → Message → Positions →
  CompleteSaltTape120 → Commitment × Proof

noncomputable local instance completeSalt120Sampler : SampleableType CompleteSaltTape120 := by
  classical
  exact SampleableType.ofFintype _

noncomputable def sampleCompleteSaltTape120 : ProbComp CompleteSaltTape120 :=
  $ᵗ CompleteSaltTape120

def lo (a b : Nat) (x : BitVec (a+b)) : BitVec b := x.extractLsb' 0 b
def hi (a b : Nat) (x : BitVec (a+b)) : BitVec a := x.extractLsb' b a
theorem lo_app {a b : Nat} (x : BitVec a) (y : BitVec b) :
    lo a b (x ++ y) = y := BitVec.extractLsb'_append_eq_right
theorem hi_app {a b : Nat} (x : BitVec a) (y : BitVec b) :
    hi a b (x ++ y) = x := BitVec.extractLsb'_append_eq_left
theorem sep {a b : Nat} {x x' : BitVec a} {y y' : BitVec b}
    (e : x ++ y = x' ++ y') : x=x' ∧ y=y' := by
  constructor
  · simpa only [hi_app] using congrArg (hi a b) e
  · simpa only [lo_app] using congrArg (lo a b) e

/-! ### Tags and salt -/

def tag (i : Index) : BitVec 24 := yTagC i ++ (yTagB i ++ yTagA i)

theorem index_eq (i j : Index) (e : tag i = tag j) : i = j := by
  obtain ⟨hc, rest⟩ := sep e
  obtain ⟨hb, ha⟩ := sep rest
  have c := congrArg BitVec.toNat hc
  have b := congrArg BitVec.toNat hb
  have a := congrArg BitVec.toNat ha
  simp only [yTagA, yTagB, yTagC, BitVec.toNat_ofNat] at a b c
  have li : i.val < 16777216 := i.isLt
  have lj : j.val < 16777216 := j.isLt
  apply Fin.ext
  omega

/-- The leaf window of entry `v` at index `i` with salt `s` (the Y window `yInput`). -/
def input (c : Compression) (i : Index) (v : Entry) (s : Salt120) : Block := yInput c i s v

/-- The window below the 1024-bit tail `E[64:192)`. -/
def low576 (x : Block) : BitVec (8 + (120 + (8 + (248 + (8 + 184))))) :=
  lo 1024 (8 + (120 + (8 + (248 + (8 + 184))))) x
def low568 (x : Block) : BitVec (120 + (8 + (248 + (8 + 184)))) :=
  lo 8 (120 + (8 + (248 + (8 + 184)))) (low576 x)
def low448 (x : Block) : BitVec (8 + (248 + (8 + 184))) :=
  lo 120 (8 + (248 + (8 + 184))) (low568 x)
def low440 (x : Block) : BitVec (248 + (8 + 184)) :=
  lo 8 (248 + (8 + 184)) (low448 x)
def low192 (x : Block) : BitVec (8 + 184) :=
  lo 248 (8 + 184) (low440 x)

def tagField (x : Block) : BitVec 24 :=
  hi 8 (120 + (8 + (248 + (8 + 184)))) (low576 x) ++
    (hi 8 (248 + (8 + 184)) (low448 x) ++ hi 8 184 (low192 x))

def saltField (x : Block) : Salt120 :=
  hi 120 (8 + (248 + (8 + 184))) (low568 x)

theorem tag_input (c : Compression) (i : Index) (v : Entry) (s : Salt120) :
    tagField (input c i v s) = tag i := by
  simp only [tagField, low576, low568, low448, low440, low192, input, yInput, yWindow, lo_app, hi_app, tag]

theorem salt_input (c : Compression) (i : Index) (v : Entry) (s : Salt120) :
    saltField (input c i v s) = s := by
  simp only [saltField, low576, low568, input, yInput, yWindow, lo_app, hi_app]

theorem input_injective (c : Compression) (i : Index) (v : Entry) :
    Function.Injective (input c i v) := by
  intro s t h
  have hs := congrArg saltField h
  rwa [salt_input, salt_input] at hs

theorem input_disjoint {c : Compression} {i j : Index} {v w : Entry} {s t : Salt120}
    (ne : i ≠ j) : input c i v s ≠ input c j w t := by
  intro h
  have ht := congrArg tagField h
  rw [tag_input, tag_input] at ht
  exact ne (index_eq i j ht)

/-! ### Digest split -/

/-- The known 256-bit mask of leaf value `v`: the low word of `q = C(v[0:64))`, zero above. -/
def mask (c : Compression) (v : Entry) : BitVec 256 := outputDigest (yFeed (c (yQKey v)))

theorem rejoin (y : Block) : y.extractLsb' 256 1344 ++ outputDigest y = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [outputDigest, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : j < 256
  · simp only [h, ↓reduceIte, decide_true, Bool.true_and, Nat.zero_add]
    rfl
  · simp only [h, ↓reduceIte]
    have hj' : j - 256 < 1344 := by
      have : j < 1600 := hj
      omega
    simp only [hj', decide_true, Bool.true_and]
    congr 1
    omega

theorem digest_of_join (t : BitVec 1344) (d : BitVec 256) : outputDigest (t ++ d) = d :=
  BitVec.extractLsb'_append_eq_right

theorem tail_of_join (t : BitVec 1344) (d : BitVec 256) : (t ++ d : Block).extractLsb' 256 1344 = t :=
  BitVec.extractLsb'_append_eq_left

def split (c : Compression) (msg : Message) (i : Index) : Block ≃ BitVec 256 × BitVec 1344 where
  toFun y := (outputDigest y ^^^ mask c (msg i), y.extractLsb' 256 1344)
  invFun z := z.2 ++ (z.1 ^^^ mask c (msg i))
  left_inv y := by
    simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    exact rejoin y
  right_inv z := by
    rcases z with ⟨d, t⟩
    simp only [digest_of_join, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    exact congrArg (Prod.mk d) (tail_of_join t _)

/-- The published 256-bit digest of reply `y` at leaf `i` of message `msg`. -/
def yDigestOf (c : Compression) (msg : Message) (i : Index) (y : Block) : BitVec 256 :=
  (split c msg i y).1

def leafReply (c : Compression) (msg : Message) (i : Index) (d : BitVec 256) (tail : BitVec 1344) :
    Block :=
  (split c msg i).symm (d, tail)

theorem yDigestOf_eq (c : Compression) (msg : Message) (i : Index) (y : Block) :
    yDigestOf c msg i y = outputDigest y ^^^ mask c (msg i) := rfl

theorem yDigestOf_reply (c : Compression) (msg : Message) (i : Index)
    (d : BitVec 256) (tail : BitVec 1344) :
    yDigestOf c msg i (leafReply c msg i d tail) = d := by
  simp [yDigestOf, leafReply]

theorem leafReply_injective (c : Compression) (msg : Message) (i : Index) (d : BitVec 256) :
    Function.Injective (leafReply c msg i d) := by
  intro a b h
  exact (Prod.mk.inj ((split c msg i).symm.injective h)).2

/-- The honest digest of leaf `i`: the low 256 bits of the Y reply. -/
def digest (c : Compression) (p : Block → Block) (i : Index) (v : Entry) (s : Salt120) : BitVec 256 :=
  outputDigest (yReply p c i s v)

theorem digest_eq (c : Compression) (p : Block → Block) (msg : Message) (i : Index) (s : Salt120) :
    yDigestOf c msg i (p (input c i (msg i) s)) = digest c p i (msg i) s := by
  show outputDigest (p (input c i (msg i) s)) ^^^ mask c (msg i) =
    outputDigest (BitVec.xor (p (yInput c i s (msg i))) (yFeed (c (yQKey (msg i)))))
  exact BitVec.extractLsb'_xor.symm

def honestView (build : TranscriptBuilder120) : TranscriptView120 := fun c p msg pos salts =>
  build c pos (fun i => salts i.val)
    (fun i => digest c p.forward i (msg i) (salts i))

theorem opened_same {State : Type} {openingSize : Nat}
    (challenge : Hiding.HidingChallenge State openingSize) (index : {i : Index // i ∈ challenge.positions}) :
    challenge.message₁ index.val = challenge.message₀ index.val :=
  (congrFun challenge.agree index).symm

end TwoPermutationPrototype.Sampling.YHiding
