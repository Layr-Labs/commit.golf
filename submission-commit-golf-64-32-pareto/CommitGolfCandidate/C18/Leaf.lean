import CommitGolfCandidate.GradedReference.C3PHidingScheme
import CommitGolfCandidate.GradedReference.ProjectedCollisionROM

/-! C18 unified `drop22_23` (`swapW23`) 128-bit pair-merged leaf layout.
All entries and buffer fields are little endian. Concatenation puts the left operand in the
more significant positions.
Even leaves place `q[8:22]` at `[0..14)`, `tile_even` at `[14..16)`, `q[24:32]` at `[16..24)`,
`middle` at `[24..152)`, `r[0:22]` at `[152..174)`, `offset_even` at `[174..176)`,
`r[24:32]` at `[176..184)`, and `salt_even` at `[184..200)`.
Odd leaves place `salt_odd` at `[0..16)`, `middleOdd` at `[16..144)`, `r[0:22]` at `[144..166)`,
`tile_odd` at `[166..168)`, `r[24:32]` at `[168..176)`, `q[0:22]` at `[176..198)`, and
`offset_odd` at `[198..200)`.
Both parities drop only bytes `[22..24)` (`W2[48..64)`) of `q` and `r`, unifying every
240-bit compression projection to `drop240` (`swapW23`). -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf GradedParent OracleComp GradedTwoPermutation.RV64
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

abbrev Salt120 := BitVec 128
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

def TranscriptRefinesView120 (scheme : Scheme) (view : TranscriptView120) : Prop :=
  ∀ (oracle : Oracle) (message : Message) (positions : Positions),
    fixedOracleRun oracle (executableTranscript scheme message positions) =ᵈ
      (do let salts ← sampleCompleteSaltTape120
          pure (view oracle.compression (BiPermutation.equiv Block oracle.permutation) message positions salts))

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

def tile (i : Index) := BitVec.ofNat 16 (i.val / 4096)
def offset (i : Index) := BitVec.ofNat 16 (416 * (i.val / 2) + 216 * (i.val % 2))
def tag (i : Index) : BitVec 64 := (0 : BitVec 32) ++ (tile i ++ offset i)
theorem cancel13 (a b t u : Nat) (h : 13 * a + 2048*t = 13*b + 2048*u) :
    a % 2048 = b % 2048 := by
  have d : a + 2048 * (1733 * t + 11 * a) = b + 2048 * (1733 * u + 11 * b) := by
    omega
  have dm := congrArg (· % 2048) d
  simpa only [Nat.add_mul_mod_self_left] using dm

theorem recover (a b t u x y : Nat)
    (h : 416*a + 216*(t%2) + 65536*y = 416*b + 216*(u%2) + 65536*x) :
    a % 2048 = b % 2048 ∧ t%2 = u%2 := by
  have par : t%2 = u%2 := by omega
  exact ⟨cancel13 a b y x (by omega),par⟩

theorem index_eq (i j : Index) (e : tag i = tag j) : i = j := by
  have ee := sep (sep e).2
  have ht := congrArg BitVec.toNat ee.1
  have ho := congrArg BitVec.toNat ee.2
  simp only [tile,offset,BitVec.toNat_ofNat] at ht ho
  have li : i.val < 16777216 := i.isLt
  have lj : j.val < 16777216 := j.isLt
  have h : i.val / 4096 = j.val / 4096 := by omega
  let m := 416 * (i.val / 2) + 216 * (i.val % 2)
  let n := 416 * (j.val / 2) + 216 * (j.val % 2)
  have e' : m + 65536 * (n / 65536) = n + 65536 * (m / 65536) := by
    unfold m n
    omega
  obtain ⟨dv,par⟩ := recover (i.val/2) (j.val/2) i.val j.val (m/65536) (n/65536) e'
  clear e' ho ht ee e m n
  apply Fin.ext
  omega

def midA (v : Words 32) : Words 8 := fun k => v ⟨8 + k.val, by omega⟩
def midB (v : Words 32) : Words 8 := fun k => v ⟨16 + k.val, by omega⟩
def middle (v : Words 32) : BitVec 1024 := packWords8 (midB v) ++ packWords8 (midA v)
def middleOdd (v : Words 32) : BitVec 1024 := packWords8 (midA v) ++ c3pQInput v
def qInput (i : Index) (v : Words 32) : BitVec 512 :=
  if c3pEven i then c3pQInput v else c3pRInput v
def rInput (i : Index) (v : Words 32) : BitVec 512 :=
  if c3pEven i then c3pRInput v else packWords8 (midB v)
def qDig (c : Compression) (i : Index) (v : Words 32) : BitVec 256 := c (qInput i v)
def rDig (c : Compression) (i : Index) (v : Words 32) : BitVec 256 := c (rInput i v)

/-- 240-bit compression projection dropping bytes `[22..24)` (`W2[48..64)`), in raw word order. -/
def drop240Raw (u : BitVec 256) : BitVec 240 := u.extractLsb' 192 64 ++ u.extractLsb' 0 176

/-- Overwrite bytes `[22..24)` (`W2[48..64)`) of a 256-bit digest with a 16-bit tag. -/
def embed240 (t : BitVec 16) (u : BitVec 256) : BitVec 256 :=
  u.extractLsb' 192 64 ++ (t ++ u.extractLsb' 0 176)

def retainedB (b : Bool) (u : BitVec 256) : BitVec 176 :=
  if b then u.extractLsb' 0 176 else u.extractLsb' 192 64 ++ u.extractLsb' 64 112
def feedB (b : Bool) (u : BitVec 256) : BitVec 64 :=
  if b then u.extractLsb' 192 64 else u.extractLsb' 0 64
def maskB (b : Bool) (u : BitVec 256) : BitVec 256 := (0 : BitVec 192) ++ feedB b u
def retained (u : BitVec 256) : BitVec 176 := retainedB false u
def feed (u : BitVec 256) : BitVec 64 := feedB false u
def mask (u : BitVec 256) : BitVec 256 := maskB false u

def inputEven (c : Compression) (i : Index) (v : Words 32) (s : Salt120) : Block :=
  let q := c3pQ c v
  let r := c3pR c v
  s ++ ((embed240 (offset i) r ++ middle v) ++
    (q.extractLsb' 192 64 ++ (tile i ++ q.extractLsb' 64 112)))

def inputOdd (c : Compression) (i : Index) (v : Words 32) (s : Salt120) : Block :=
  let q := qDig c i v
  let r := rDig c i v
  ((offset i ++ q.extractLsb' 0 176) ++ (embed240 (tile i) r ++ middleOdd v)) ++ s

def input (c : Compression) (i : Index) (v : Words 32) (s : Salt120) : Block :=
  if c3pEven i then inputEven c i v s else inputOdd c i v s

def tagFieldB (b : Bool) (x : Block) : BitVec 64 :=
  (0 : BitVec 32) ++
    if b then x.extractLsb' 1328 16 ++ x.extractLsb' 1584 16
    else x.extractLsb' 112 16 ++ x.extractLsb' 1392 16

def saltFieldB (b : Bool) (x : Block) : Salt120 :=
  if b then x.extractLsb' 0 128 else x.extractLsb' 1472 128

def crossEvenTarget (c : Compression) (j : Index) (w : Words 32) : Salt120 :=
  saltFieldB false (inputOdd c j w 0)

def crossOddTarget (c : Compression) (i : Index) (v : Words 32) : Salt120 :=
  saltFieldB true (inputEven c i v 0)

theorem input_even_of {c : Compression} {i : Index} {v : Words 32} {s : Salt120} (h : c3pEven i) :
    input c i v s = inputEven c i v s := ite_eq_left h

theorem input_odd_of {c : Compression} {i : Index} {v : Words 32} {s : Salt120} (h : ¬c3pEven i) :
    input c i v s = inputOdd c i v s := ite_eq_right h

theorem getLsbD_inputEven (c : Compression) (i : Index) (v : Words 32) (s : Salt120) (j : Nat) :
    (inputEven c i v s).getLsbD j =
      (s ++ (((((c3pR c v).extractLsb' 192 64 ++ (offset i ++ (c3pR c v).extractLsb' 0 176)) ++ middle v) ++
        ((c3pQ c v).extractLsb' 192 64 ++ (tile i ++ (c3pQ c v).extractLsb' 64 112))))).getLsbD j := rfl

theorem getLsbD_inputOdd (c : Compression) (i : Index) (v : Words 32) (s : Salt120) (j : Nat) :
    (inputOdd c i v s).getLsbD j =
      (((offset i ++ (qDig c i v).extractLsb' 0 176) ++
        (((rDig c i v).extractLsb' 192 64 ++ (tile i ++ (rDig c i v).extractLsb' 0 176)) ++
          middleOdd v)) ++ s).getLsbD j := rfl

theorem tag_inputB (c : Compression) (i : Index) (v : Words 32) (s : Salt120) :
    tagFieldB (!decide (c3pEven i)) (input c i v s) = tag i := by
  unfold tagFieldB tag
  congr 1
  by_cases he : c3pEven i
  · simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, input_even_of he]
    congr 1
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_inputEven]
      simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_append]
      simp only [show 112 + j < 1472 by omega, show 112 + j < 192 by omega,
        show 112 + j < 128 by omega, show ¬(112 + j < 112) by omega, ↓reduceIte,
        show 112 + j - 112 = j by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_inputEven]
      simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_append]
      simp only [show 1392 + j < 1472 by omega, show ¬(1392 + j < 192) by omega,
        show ¬(1392 + j - 192 < 1024) by omega, show 1392 + j - 192 - 1024 < 192 by omega,
        show ¬(1392 + j - 192 - 1024 < 176) by omega, ↓reduceIte,
        show 1392 + j - 192 - 1024 - 176 = j by omega]
  · simp only [he, decide_false, Bool.not_false, ↓reduceIte, input_odd_of he]
    congr 1
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_inputOdd]
      simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_append]
      simp only [show ¬(1328 + j < 128) by omega, show 1328 + j - 128 < 1280 by omega,
        show ¬(1328 + j - 128 < 1024) by omega, show 1328 + j - 128 - 1024 < 192 by omega,
        show ¬(1328 + j - 128 - 1024 < 176) by omega, ↓reduceIte,
        show 1328 + j - 128 - 1024 - 176 = j by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_inputOdd]
      simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_append]
      simp only [show ¬(1584 + j < 128) by omega, show ¬(1584 + j - 128 < 1280) by omega,
        show ¬(1584 + j - 128 - 1280 < 176) by omega, ↓reduceIte,
        show 1584 + j - 128 - 1280 - 176 = j by omega]

theorem salt_inputB (c : Compression) (i : Index) (v : Words 32) (s : Salt120) :
    saltFieldB (!decide (c3pEven i)) (input c i v s) = s := by
  unfold saltFieldB
  by_cases he : c3pEven i
  · simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, input_even_of he]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb', getLsbD_inputEven]
    simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_append]
    simp only [show ¬(1472 + j < 1472) by omega, ↓reduceIte, show 1472 + j - 1472 = j by omega]
  · simp only [he, decide_false, Bool.not_false, ↓reduceIte, input_odd_of he]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb', getLsbD_inputOdd]
    simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_append]
    simp only [hj, ↓reduceIte, Nat.zero_add]

theorem saltFieldB_false_inputOdd (c : Compression) (j : Index) (w : Words 32) (s : Salt120) :
    saltFieldB false (inputOdd c j w s) = crossEvenTarget c j w := by
  unfold crossEvenTarget saltFieldB
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro idx hidx
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', getLsbD_inputOdd, getLsbD_inputOdd]
  simp only [hidx, decide_true, Bool.true_and, BitVec.getLsbD_append,
    show ¬(1472 + idx < 128) by omega, ↓reduceIte]

theorem saltFieldB_true_inputEven (c : Compression) (i : Index) (v : Words 32) (s : Salt120) :
    saltFieldB true (inputEven c i v s) = crossOddTarget c i v := by
  unfold crossOddTarget saltFieldB
  simp only [↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro idx hidx
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', getLsbD_inputEven, getLsbD_inputEven]
  simp only [hidx, decide_true, Bool.true_and, BitVec.getLsbD_append,
    show 0 + idx < 1472 by omega, ↓reduceIte]

theorem cross_parity_eq_salts {c : Compression} {i j : Index} {v w : Words 32} {s t : Salt120}
    (hi : c3pEven i) (hj : ¬c3pEven j) (h : input c i v s = input c j w t) :
    s = crossEvenTarget c j w ∧ t = crossOddTarget c i v := by
  constructor
  · have h1 := congrArg (saltFieldB false) h
    have hs : saltFieldB false (input c i v s) = s := by
      simpa [hi] using salt_inputB c i v s
    rw [hs, input_odd_of hj, saltFieldB_false_inputOdd] at h1
    exact h1
  · have h2 := congrArg (saltFieldB true) h.symm
    have ht : saltFieldB true (input c j w t) = t := by
      simpa [hj] using salt_inputB c j w t
    rw [ht, input_even_of hi, saltFieldB_true_inputEven] at h2
    exact h2

theorem input_injective (c : Compression) (i : Index) (v : Words 32) :
    Function.Injective (input c i v) := by
  intro s t h
  have hs := congrArg (saltFieldB (!decide (c3pEven i))) h
  rwa [salt_inputB, salt_inputB] at hs

theorem input_disjoint_same_parity {c : Compression} {i j : Index} {v w : Words 32} {s t : Salt120}
    (par : c3pEven i ↔ c3pEven j) (ne : i ≠ j) : input c i v s ≠ input c j w t := by
  intro h
  have hb : (!decide (c3pEven i)) = (!decide (c3pEven j)) := by
    by_cases hi : c3pEven i
    · simp [hi, par.mp hi]
    · simp [hi, mt par.mpr hi]
  have ht := congrArg (tagFieldB (!decide (c3pEven i))) h
  rw [tag_inputB] at ht
  rw [hb, tag_inputB] at ht
  exact ne (index_eq i j ht)

/-- Rotations of a 256-bit digest by one 64-bit word. -/
def rotl (x : BitVec 256) : BitVec 256 := x.extractLsb' 0 192 ++ x.extractLsb' 192 64
def rotr (x : BitVec 256) : BitVec 256 := x.extractLsb' 0 64 ++ x.extractLsb' 64 192

theorem rotr_rotl (x : BitVec 256) : rotr (rotl x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [rotr, rotl, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : j < 192
  · simp only [h, ↓reduceIte, Nat.zero_add]
    rw [ite_eq_right (by omega)]
    simp only [show 64 + j - 64 = j by omega, show j < 192 from h, decide_true, Bool.true_and]
  · simp only [h, ↓reduceIte, Nat.zero_add]
    simp only [show j - 192 < 64 by omega, decide_true, Bool.true_and, show 192 + (j-192) = j by omega, ite_true]
theorem rotl_rotr (x : BitVec 256) : rotl (rotr x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [rotr, rotl, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : j < 64
  · simp only [h, ↓reduceIte, Nat.zero_add]
    rw [ite_eq_right (by omega)]
    simp only [show 192 + j - 192 = j by omega, show j < 64 from h, decide_true, Bool.true_and]
  · simp only [h, ↓reduceIte, Nat.zero_add]
    simp only [show j - 64 < 192 by omega, decide_true, Bool.true_and, show 64 + (j-64) = j by omega, ite_true]

def rotE : BitVec 256 ≃ BitVec 256 := ⟨rotl, rotr, rotr_rotl, rotl_rotr⟩

/-- The leaf window, read so that the folded word is its low word: the reply's
digest window for even leaves, that window rotated by one word for odd leaves. -/
def window (i : Index) (y : Block) : BitVec 256 :=
  if c3pEven i then c3pDigestWindow i y else rotl (c3pDigestWindow i y)

/-- Memory order of a leaf digest: even leaves keep the folded word on top. -/
def rot (i : Index) (x : BitVec 256) : BitVec 256 := if c3pEven i then rotr x else x

def rotP (i : Index) : BitVec 256 ≃ BitVec 256 := if c3pEven i then rotE.symm else Equiv.refl _
def winE (i : Index) : BitVec 256 ≃ BitVec 256 := if c3pEven i then Equiv.refl _ else rotE

theorem rotP_apply (i : Index) (x : BitVec 256) : rotP i x = rot i x := by
  unfold rotP rot; split <;> rfl
theorem winE_apply (i : Index) (y : Block) : winE i (c3pDigestWindow i y) = window i y := by
  unfold winE window; split <;> rfl

theorem rot_injective (i : Index) : Function.Injective (rot i) := by
  intro a b h; rw [← rotP_apply, ← rotP_apply] at h; exact (rotP i).injective h

def digest (c : Compression) (p : Block → Block) (i : Index) (v : Words 32) (s : Salt120) :=
  rot i (window i (p (input c i v s)) ^^^ maskB (!decide (c3pEven i)) (qDig c i v))

def twist (d : BitVec 256) : (BitVec 256 × BitVec 1344) ≃ (BitVec 256 × BitVec 1344) where
  toFun z := (z.1 ^^^ d, z.2)
  invFun z := (z.1 ^^^ d, z.2)
  left_inv z := by simp [BitVec.xor_assoc]
  right_inv z := by simp [BitVec.xor_assoc]

def onFirst (e : BitVec 256 ≃ BitVec 256) : (BitVec 256 × BitVec 1344) ≃ (BitVec 256 × BitVec 1344) :=
  Equiv.prodCongr e (Equiv.refl _)

def split (c : Compression) (msg : Message) (i : Index) :
    Block ≃ BitVec 256 × BitVec 1344 :=
  (((c3pSplit i).trans (onFirst (winE i))).trans (twist (maskB (!decide (c3pEven i)) (qDig c i (messageWords msg i))))).trans
    (onFirst (rotP i))

def c18Digest (c : Compression) (msg : Message) (i : Index) (y : Block) : BitVec 256 :=
  (split c msg i y).1

def leafReply (c : Compression) (msg : Message) (i : Index) (d : BitVec 256) (tail : BitVec 1344) :
    Block :=
  (split c msg i).symm (d, tail)

theorem c18Digest_eq (c : Compression) (msg : Message) (i : Index) (y : Block) :
    c18Digest c msg i y = rot i (window i y ^^^ maskB (!decide (c3pEven i)) (qDig c i (messageWords msg i))) := by
  unfold c18Digest split
  simp only [Equiv.trans_apply, onFirst, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, twist,
    Equiv.coe_fn_mk, rotP_apply]
  rw [c3p_split_digest, winE_apply]

theorem c18Digest_reply (c : Compression) (msg : Message) (i : Index)
    (d : BitVec 256) (tail : BitVec 1344) :
    c18Digest c msg i (leafReply c msg i d tail) = d := by
  simp [c18Digest, leafReply]

theorem leafReply_injective (c : Compression) (msg : Message) (i : Index) (d : BitVec 256) :
    Function.Injective (leafReply c msg i d) := by
  intro a b h
  exact (Prod.mk.inj ((split c msg i).symm.injective h)).2

def honestView (build : TranscriptBuilder120) : TranscriptView120 := fun c p msg pos salts =>
  build c pos (fun i => salts i.val)
    (fun i => digest c p.forward i (messageWords msg i) (salts i))

theorem view_eq (build : TranscriptBuilder120) (c : Compression) (p : BiPermutation Block)
    (msg : Message) (pos : Positions) (salts : CompleteSaltTape120) :
    honestView build c p msg pos salts =
      build c pos (fun i => salts i.val)
        (fun i => digest c p.forward i (messageWords msg i) (salts i)) := rfl

end GradedTwoPermutation.Sampling.C18
