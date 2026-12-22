import CommitGolfCandidate.GradedReference.C3PHidingScheme
import CommitGolfCandidate.GradedReference.ProjectedCollisionROM

/-! C18 (120-bit / 15-byte leaf salt). All entries and buffer fields are little endian.
Concatenation puts the left operand in the more significant positions. Byte 239 of the
leaf buffer retains `msg[239]` (`msgByte239`), while bytes 224..238 hold the 120-bit
random salt `s : Salt120`. Only the output window varies with parity. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf GradedParent OracleComp GradedTwoPermutation.RV64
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
def retained (u : BitVec 256) : BitVec 176 := hi 176 64 (low240 u)
def feed (u : BitVec 256) : BitVec 64 := lo 176 64 (low240 u)
def mask (u : BitVec 256) : BitVec 256 := (0 : BitVec 192) ++ feed u
def msgByte239 (v : Words 32) : BitVec 8 := (v ⟨29, by omega⟩).extractLsb' 56 8

def input (c : Compression) (i : Index) (v : Words 32) (s : Salt120) : Block :=
  (msgByte239 v ++ s) ++ (((offset i ++ low240 (c3pR c v)) ++ middle v) ++ (tile i ++ retained (c3pQ c v)))

def tagField (x : Block) : BitVec 64 :=
  let body := lo 128 1472 x
  (0 : BitVec 32) ++ (hi 16 176 (lo 1280 192 body) ++ hi 16 240 (hi 256 1024 (hi 1280 192 body)))

def saltField (x : Block) : Salt120 :=
  lo 8 120 (hi 128 1472 x)

theorem tag_input (c : Compression) (i : Index) (v : Words 32) (s : Salt120) :
    tagField (input c i v s) = tag i := by
  simp only [tagField, input, lo_app, hi_app, tag]

theorem salt_input (c : Compression) (i : Index) (v : Words 32) (s : Salt120) :
    saltField (input c i v s) = s := by
  simp only [saltField, input, hi_app, lo_app]

theorem input_injective (c : Compression) (i : Index) (v : Words 32) :
    Function.Injective (input c i v) := by
  intro s t h
  have hs := congrArg saltField h
  rwa [salt_input, salt_input] at hs

theorem input_disjoint {c : Compression} {i j : Index} {v w : Words 32} {s t : Salt120}
    (ne : i ≠ j) : input c i v s ≠ input c j w t := by
  intro h
  have ht := congrArg tagField h
  rw [tag_input, tag_input] at ht
  exact ne (index_eq i j ht)

/-- Rotations of a 256-bit digest by one 64-bit word. -/
def rotl (x : BitVec 256) : BitVec 256 := x.extractLsb' 0 192 ++ x.extractLsb' 192 64
def rotr (x : BitVec 256) : BitVec 256 := x.extractLsb' 0 64 ++ x.extractLsb' 64 192

theorem rotr_rotl (x : BitVec 256) : rotr (rotl x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [rotr, rotl, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : j < 192
  · simp only [h, ↓reduceIte, Nat.zero_add]
    rw [if_neg (by omega)]
    simp only [show 64 + j - 64 = j by omega, show j < 192 from h, decide_true, Bool.true_and]
  · simp only [h, ↓reduceIte, Nat.zero_add]
    simp only [show j - 192 < 64 by omega, decide_true, Bool.true_and, show 192 + (j-192) = j by omega, ite_true]
theorem rotl_rotr (x : BitVec 256) : rotl (rotr x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [rotr, rotl, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : j < 64
  · simp only [h, ↓reduceIte, Nat.zero_add]
    rw [if_neg (by omega)]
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
  rot i (window i (p (input c i v s)) ^^^ mask (c3pQ c v))

def twist (d : BitVec 256) : (BitVec 256 × BitVec 1344) ≃ (BitVec 256 × BitVec 1344) where
  toFun z := (z.1 ^^^ d, z.2)
  invFun z := (z.1 ^^^ d, z.2)
  left_inv z := by simp [BitVec.xor_assoc]
  right_inv z := by simp [BitVec.xor_assoc]

def onFirst (e : BitVec 256 ≃ BitVec 256) : (BitVec 256 × BitVec 1344) ≃ (BitVec 256 × BitVec 1344) :=
  Equiv.prodCongr e (Equiv.refl _)

def split (c : Compression) (msg : Message) (i : Index) :
    Block ≃ BitVec 256 × BitVec 1344 :=
  (((c3pSplit i).trans (onFirst (winE i))).trans (twist (mask (c3pQ c (messageWords msg i))))).trans
    (onFirst (rotP i))

def c18Digest (c : Compression) (msg : Message) (i : Index) (y : Block) : BitVec 256 :=
  (split c msg i y).1

def leafReply (c : Compression) (msg : Message) (i : Index) (d : BitVec 256) (tail : BitVec 1344) :
    Block :=
  (split c msg i).symm (d, tail)

theorem c18Digest_eq (c : Compression) (msg : Message) (i : Index) (y : Block) :
    c18Digest c msg i y = rot i (window i y ^^^ mask (c3pQ c (messageWords msg i))) := by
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
