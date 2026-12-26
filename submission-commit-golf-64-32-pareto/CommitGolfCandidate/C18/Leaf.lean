import CommitGolfCandidate.GradedReference.C3PHidingScheme
import CommitGolfCandidate.GradedReference.ProjectedCollisionROM

/-! C18 with a pair-merged 128-bit leaf salt. All entries and buffer fields are little endian.
Concatenation puts the left operand in the more significant positions.

Even leaves (unchanged): `retained q` at bytes `[0..22)`, `tile` at `[22..24)`, chunks 1 and 2 raw
at `[24..152)`, `low240 r` at `[152..182)`, `offset` at `[182..184)` (`offset % 16 = 0`), salt at
`[184..200)`; `q = c(chunk0)`, `r = c(chunk3)`, fold word `q[176..240)`.

Odd leaves: salt at bytes `[0..16)`, chunks 0 and 1 raw at `[16..144)`, `low240 r` at
`[144..174)`, `tile` at `[174..176)`, `q[0..48)` at `[176..182)`, `offset` at `[182..184)`
(`offset % 16 = 8`), `q[64..192)` at `[184..200)`; `q = c(chunk3)`, `r = c(chunk2)`, fold word
`q[192..256)`.

Both layouts keep `offset` at bits `[1456..1472)`, and bit 3 of `offset` is the parity of the
position, so the layout of an input can be read from the input (`oddSide`). Only the output
window varies with parity on the reply side. For hiding, fix the challenge *after* the choose
phase. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf GradedParent OracleComp GradedTwoPermutation.RV64
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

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

/-! ### Input side -/

def midA (v : Words 32) : Words 8 := fun k => v ⟨8 + k.val, by omega⟩
def midB (v : Words 32) : Words 8 := fun k => v ⟨16 + k.val, by omega⟩
/-- Even leaves: chunks 1 and 2 are hashed raw. -/
def middle (v : Words 32) : BitVec 1024 := packWords8 (midB v) ++ packWords8 (midA v)
/-- Odd leaves: chunks 0 and 1 are hashed raw. -/
def middleOdd (v : Words 32) : BitVec 1024 := packWords8 (midA v) ++ c3pQInput v

/-- The compression input whose reply is folded into the leaf digest: chunk 0 for even leaves,
chunk 3 for odd leaves. -/
def qInput (i : Index) (v : Words 32) : BitVec 512 :=
  if c3pEven i then c3pQInput v else c3pRInput v
/-- The other compression input: chunk 3 for even leaves, chunk 2 for odd leaves. -/
def rInput (i : Index) (v : Words 32) : BitVec 512 :=
  if c3pEven i then c3pRInput v else packWords8 (midB v)
def qDig (c : Compression) (i : Index) (v : Words 32) : BitVec 256 := c (qInput i v)
def rDig (c : Compression) (i : Index) (v : Words 32) : BitVec 256 := c (rInput i v)

/-- The even-leaf projections of `q` (as before the pair-merged salt). -/
def retained (u : BitVec 256) : BitVec 176 := hi 176 64 (low240 u)
def feed (u : BitVec 256) : BitVec 64 := lo 176 64 (low240 u)
def mask (u : BitVec 256) : BitVec 256 := (0 : BitVec 192) ++ feed u

/-- The 176 bits of `q` kept in the permutation input; `b` is the parity (`true` = odd). -/
def retainedB (b : Bool) (u : BitVec 256) : BitVec 176 :=
  if b then u.extractLsb' 64 128 ++ u.extractLsb' 0 48 else hi 176 64 (low240 u)
/-- The 64 bits of `q` folded into the reply; `b` is the parity (`true` = odd). -/
def feedB (b : Bool) (u : BitVec 256) : BitVec 64 :=
  if b then u.extractLsb' 192 64 else lo 176 64 (low240 u)
def maskB (b : Bool) (u : BitVec 256) : BitVec 256 := (0 : BitVec 192) ++ feedB b u

theorem retainedB_false (u : BitVec 256) : retainedB false u = retained u := rfl
theorem retainedB_true (u : BitVec 256) :
    retainedB true u = u.extractLsb' 64 128 ++ u.extractLsb' 0 48 := rfl
theorem feedB_false (u : BitVec 256) : feedB false u = feed u := rfl
theorem feedB_true (u : BitVec 256) : feedB true u = u.extractLsb' 192 64 := rfl
theorem maskB_false (u : BitVec 256) : maskB false u = mask u := rfl
theorem maskB_true (u : BitVec 256) :
    maskB true u = (0 : BitVec 192) ++ u.extractLsb' 192 64 := rfl

/-- The layout of a permutation input, read from bit 3 of its `offset` field. -/
def oddSide (x : Block) : Bool := x.getLsbD 1459

/-- The even layout (ef59's `input`, unchanged). -/
def inputEven (c : Compression) (i : Index) (v : Words 32) (s : BitVec 128) : Block :=
  s ++ (((offset i ++ low240 (c3pR c v)) ++ middle v) ++ (tile i ++ retained (c3pQ c v)))

/-- The odd layout. -/
def inputOdd (c : Compression) (i : Index) (v : Words 32) (s : BitVec 128) : Block :=
  let q := qDig c i v
  let r := rDig c i v
  (((q.extractLsb' 64 128 ++ offset i) ++ q.extractLsb' 0 48) ++
    ((tile i ++ low240 r) ++ middleOdd v)) ++ s

def input (c : Compression) (i : Index) (v : Words 32) (s : BitVec 128) : Block :=
  if c3pEven i then inputEven c i v s else inputOdd c i v s

def tagField (x : Block) : BitVec 64 :=
  (0 : BitVec 32) ++ ((if oddSide x then x.extractLsb' 1392 16 else x.extractLsb' 176 16) ++
    x.extractLsb' 1456 16)

def saltField (x : Block) : BitVec 128 :=
  if oddSide x then x.extractLsb' 0 128 else x.extractLsb' 1472 128

theorem offset_bit3 (i : Index) : (offset i).getLsbD 3 = !decide (c3pEven i) := by
  have hlt : i.val < 16777216 := i.isLt
  unfold offset c3pEven
  rw [BitVec.getLsbD_ofNat]
  simp only [show (3 : Nat) < 16 by decide, decide_true, Bool.true_and]
  have hmod : (416 * (i.val / 2) + 216 * (i.val % 2)) % 65536 / 8 % 2 = i.val % 2 := by omega
  simp only [Nat.testBit_eq_decide_div_mod_eq, show (2 : Nat) ^ 3 = 8 by decide, hmod]
  by_cases he : i.val % 2 = 0 <;> simp [he] <;> omega

theorem input_even_of {c : Compression} {i : Index} {v : Words 32} {s : BitVec 128} (h : c3pEven i) :
    input c i v s = inputEven c i v s := if_pos h

theorem input_odd_of {c : Compression} {i : Index} {v : Words 32} {s : BitVec 128} (h : ¬c3pEven i) :
    input c i v s = inputOdd c i v s := if_neg h

theorem qInput_even {i : Index} (h : c3pEven i) (v : Words 32) : qInput i v = c3pQInput v := if_pos h
theorem qInput_odd {i : Index} (h : ¬c3pEven i) (v : Words 32) : qInput i v = c3pRInput v := if_neg h
theorem rInput_even {i : Index} (h : c3pEven i) (v : Words 32) : rInput i v = c3pRInput v := if_pos h
theorem rInput_odd {i : Index} (h : ¬c3pEven i) (v : Words 32) :
    rInput i v = packWords8 (midB v) := if_neg h

theorem qDig_even (c : Compression) {i : Index} (h : c3pEven i) (v : Words 32) :
    qDig c i v = c3pQ c v := by unfold qDig c3pQ; rw [qInput_even h]
theorem qDig_odd (c : Compression) {i : Index} (h : ¬c3pEven i) (v : Words 32) :
    qDig c i v = c (c3pRInput v) := by unfold qDig; rw [qInput_odd h]
theorem rDig_even (c : Compression) {i : Index} (h : c3pEven i) (v : Words 32) :
    rDig c i v = c3pR c v := by unfold rDig c3pR; rw [rInput_even h]
theorem rDig_odd (c : Compression) {i : Index} (h : ¬c3pEven i) (v : Words 32) :
    rDig c i v = c (packWords8 (midB v)) := by unfold rDig; rw [rInput_odd h]

theorem parity_even {i : Index} (h : c3pEven i) : (!decide (c3pEven i)) = false := by simp [h]
theorem parity_odd {i : Index} (h : ¬c3pEven i) : (!decide (c3pEven i)) = true := by simp [h]

theorem feedB_even {i : Index} (h : c3pEven i) (u : BitVec 256) :
    feedB (!decide (c3pEven i)) u = feed u := by rw [parity_even h]; rfl
theorem feedB_odd {i : Index} (h : ¬c3pEven i) (u : BitVec 256) :
    feedB (!decide (c3pEven i)) u = u.extractLsb' 192 64 := by rw [parity_odd h]; rfl
theorem maskB_even {i : Index} (h : c3pEven i) (u : BitVec 256) :
    maskB (!decide (c3pEven i)) u = mask u := by rw [parity_even h]; rfl
theorem maskB_odd {i : Index} (h : ¬c3pEven i) (u : BitVec 256) :
    maskB (!decide (c3pEven i)) u = (0 : BitVec 192) ++ u.extractLsb' 192 64 := by
  rw [parity_odd h]; rfl

theorem getLsbD_inputEven (c : Compression) (i : Index) (v : Words 32) (s : BitVec 128) (j : Nat) :
    (inputEven c i v s).getLsbD j =
      (s ++ (((offset i ++ low240 (c3pR c v)) ++ middle v) ++ (tile i ++ retained (c3pQ c v)))).getLsbD j := rfl

theorem getLsbD_inputOdd (c : Compression) (i : Index) (v : Words 32) (s : BitVec 128) (j : Nat) :
    (inputOdd c i v s).getLsbD j =
      ((((qDig c i v).extractLsb' 64 128 ++ offset i) ++ (qDig c i v).extractLsb' 0 48) ++
        ((tile i ++ low240 (rDig c i v)) ++ middleOdd v) ++ s).getLsbD j := rfl

theorem extract_offset_input (c : Compression) (i : Index) (v : Words 32) (s : BitVec 128) :
    (input c i v s).extractLsb' 1456 16 = offset i := by
  by_cases he : c3pEven i
  · rw [input_even_of he]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb', getLsbD_inputEven]
    simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_append]
    simp only [show 1456 + j < 1472 by omega, show ¬(1456 + j < 192) by omega,
      show ¬(1456 + j - 192 < 1024) by omega, show ¬(1456 + j - 192 - 1024 < 240) by omega,
      ↓reduceIte, show 1456 + j - 192 - 1024 - 240 = j by omega]
  · rw [input_odd_of he]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb', getLsbD_inputOdd]
    simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_append]
    simp only [show ¬(1456 + j < 128) by omega, show ¬(1456 + j - 128 < 1280) by omega,
      show ¬(1456 + j - 128 - 1280 < 48) by omega, hj,
      ↓reduceIte, show 1456 + j - 128 - 1280 - 48 = j by omega]

theorem oddSide_input (c : Compression) (i : Index) (v : Words 32) (s : BitVec 128) :
    oddSide (input c i v s) = !decide (c3pEven i) := by
  unfold oddSide
  have := congrArg (fun u : BitVec 16 => u.getLsbD 3) (extract_offset_input c i v s)
  rw [BitVec.getLsbD_extractLsb'] at this
  simp only [show (3 : Nat) < 16 by decide, decide_true, Bool.true_and] at this
  exact this.trans (offset_bit3 i)

theorem tag_input (c : Compression) (i : Index) (v : Words 32) (s : BitVec 128) :
    tagField (input c i v s) = tag i := by
  unfold tagField tag
  rw [oddSide_input, extract_offset_input]
  congr 2
  by_cases he : c3pEven i
  · simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, input_even_of he]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb', getLsbD_inputEven]
    simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_append]
    simp only [show 176 + j < 1472 by omega, show 176 + j < 192 by omega,
      show ¬(176 + j < 176) by omega, ↓reduceIte, show 176 + j - 176 = j by omega]
  · simp only [he, decide_false, Bool.not_false, ↓reduceIte, input_odd_of he]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb', getLsbD_inputOdd]
    simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_append]
    simp only [show ¬(1392 + j < 128) by omega, show 1392 + j - 128 < 1280 by omega,
      show ¬(1392 + j - 128 < 1024) by omega, show ¬(1392 + j - 128 - 1024 < 240) by omega,
      ↓reduceIte, show 1392 + j - 128 - 1024 - 240 = j by omega]

theorem salt_input (c : Compression) (i : Index) (v : Words 32) (s : BitVec 128) :
    saltField (input c i v s) = s := by
  unfold saltField
  rw [oddSide_input]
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

/-- The salt of an even leaf is the top 16 bytes of its input. -/
theorem salt_input_even {c : Compression} {i : Index} (h : c3pEven i) (v : Words 32) (s : BitVec 128) :
    (input c i v s).extractLsb' 1472 128 = s := by
  have e := salt_input c i v s
  unfold saltField at e
  rwa [oddSide_input, parity_even h, if_neg (by decide)] at e

/-- The salt of an odd leaf is the bottom 16 bytes of its input. -/
theorem salt_input_odd {c : Compression} {i : Index} (h : ¬c3pEven i) (v : Words 32) (s : BitVec 128) :
    (input c i v s).extractLsb' 0 128 = s := by
  have e := salt_input c i v s
  unfold saltField at e
  rwa [oddSide_input, parity_odd h, if_pos rfl] at e

theorem input_injective (c : Compression) (i : Index) (v : Words 32) :
    Function.Injective (input c i v) := by
  intro s t h
  have hs := congrArg saltField h
  rwa [salt_input, salt_input] at hs

theorem input_disjoint {c : Compression} {i j : Index} {v w : Words 32} {s t : BitVec 128}
    (ne : i ≠ j) : input c i v s ≠ input c j w t := by
  intro h
  have ht := congrArg tagField h
  rw [tag_input, tag_input] at ht
  exact ne (index_eq i j ht)

/-! ### Output side

No-save fold. The reply stays intact in memory and the folded word is stored beside it.
`window` puts the folded reply word in its low 64 bits (even: reply bytes 168..200; odd: bytes
24..32 below bytes 0..24), and `leafRot` is the fixed byte rotation into memory order. -/
def foldOff (i : Index) : Nat := if c3pEven i then 168 else 24

def window (i : Index) (y : Block) : BitVec 256 :=
  if c3pEven i then c3pEvenDigest y else (outputDigest y).extractLsb' 0 192 ++ (outputDigest y).extractLsb' 192 64

def lift (z : BitVec 256) : BitVec 256 := z.extractLsb' 0 64 ++ z.extractLsb' 64 192
def drop (z : BitVec 256) : BitVec 256 := z.extractLsb' 0 192 ++ z.extractLsb' 192 64

theorem lift_drop (z : BitVec 256) : lift (drop z) = z := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [lift, drop, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases a : j < 192
  · simp [a, hj]
  · simp [a, show j - 192 < 64 by omega]
    congr 1; omega

theorem drop_lift (z : BitVec 256) : drop (lift z) = z := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [lift, drop, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases a : j < 64
  · simp [a, hj]
  · simp [a, show j - 64 < 192 by omega]
    congr 1; omega

def liftE : BitVec 256 ≃ BitVec 256 := ⟨lift, drop, drop_lift, lift_drop⟩
def leafRot (i : Index) : BitVec 256 ≃ BitVec 256 := if c3pEven i then liftE else Equiv.refl _

theorem post_inj (i : Index) {a b : BitVec 256} (h : leafRot i a = leafRot i b) : a = b :=
  (leafRot i).injective h

def wsplit (i : Index) : Block ≃ BitVec 256 × BitVec 1344 :=
  if c3pEven i then c3pEvenSplit else c3pOddSplit.trans (Equiv.prodCongr liftE.symm (Equiv.refl _))

theorem wsplit_fst (i : Index) (y : Block) : (wsplit i y).1 = window i y := by
  unfold wsplit window
  split <;> rfl

/-- The leaf digest: the reply window with the fold word of `q` xored into its low word, in
memory order. The fold word is `feed q` for even leaves and `q[192..256)` for odd leaves. -/
def digest (c : Compression) (p : Block → Block) (i : Index) (v : Words 32) (s : BitVec 128) :=
  leafRot i (window i (p (input c i v s)) ^^^ maskB (!decide (c3pEven i)) (qDig c i v))

/-- The leaf digest in memory order: the 24 kept reply bytes and the folded word `f`. -/
def place (i : Index) (y : Block) (f : BitVec 64) : BitVec 256 :=
  if c3pEven i then f ++ y.extractLsb' 1408 192 else y.extractLsb' 0 192 ++ f

theorem post_place (i : Index) (y : Block) (u : BitVec 64) :
    leafRot i (window i y ^^^ ((0 : BitVec 192) ++ u)) = place i y (y.extractLsb' (8 * foldOff i) 64 ^^^ u) := by
  unfold leafRot window place foldOff
  by_cases e : c3pEven i
  · simp only [if_pos e]
    change lift _ = _
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [lift, c3pEvenDigest, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor]
    by_cases a : j < 192
    · simp [a, hj, show 64 + j < 256 by omega, show j < 1600 by omega, show 1344 + (64 + j) = 1408 + j by omega]
    · simp [a, show j - 192 < 64 by omega, show j - 192 < 256 by omega, show 1344 + (j - 192) = 8 * 168 + (j - 192) by omega]
  · simp only [if_neg e, Equiv.refl_apply]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [outputDigest, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor,
      BitVec.getLsbD_zero]
    by_cases a : j < 64
    · simp [a, hj, show 192 + j < 256 by omega, show 8 * 24 + j = 192 + j by omega]
    · simp [a, show j - 64 < 192 by omega, show j - 64 < 256 by omega]

/-- The leaf digest in memory order, for both parities. -/
theorem digest_place (c : Compression) (p : Block → Block) (i : Index) (v : Words 32) (s : BitVec 128) :
    digest c p i v s = place i (p (input c i v s))
      ((p (input c i v s)).extractLsb' (8 * foldOff i) 64 ^^^ feedB (!decide (c3pEven i)) (qDig c i v)) :=
  post_place i _ _

/-- Even leaves: exactly the statement before the pair-merged salt. -/
theorem digest_place_even (c : Compression) (p : Block → Block) {i : Index} (h : c3pEven i)
    (v : Words 32) (s : BitVec 128) :
    digest c p i v s = place i (p (inputEven c i v s))
      ((p (inputEven c i v s)).extractLsb' (8 * foldOff i) 64 ^^^ feed (c3pQ c v)) := by
  rw [digest_place, input_even_of h, feedB_even h, qDig_even c h]

/-- Odd leaves: the fold word is the top word of `q = c(chunk 3)`. -/
theorem digest_place_odd (c : Compression) (p : Block → Block) {i : Index} (h : ¬c3pEven i)
    (v : Words 32) (s : BitVec 128) :
    digest c p i v s = place i (p (inputOdd c i v s))
      ((p (inputOdd c i v s)).extractLsb' (8 * foldOff i) 64 ^^^ (qDig c i v).extractLsb' 192 64) := by
  rw [digest_place, input_odd_of h, feedB_odd h]

def twist (d : BitVec 256) : (BitVec 256 × BitVec 1344) ≃ (BitVec 256 × BitVec 1344) where
  toFun z := (z.1 ^^^ d, z.2)
  invFun z := (z.1 ^^^ d, z.2)
  left_inv z := by simp [BitVec.xor_assoc]
  right_inv z := by simp [BitVec.xor_assoc]

def fixedLayout (c : Compression) (msg : Message) : Mirror.MirrorLayout where
  input := input
  side := fun _ => false
  tagField := fun _ => tagField
  tag := tag
  saltField := fun side x => if side then 0 else saltField x
  split := fun i => (wsplit i).trans
    ((twist (maskB (!decide (c3pEven i)) (qDig c i (messageWords msg i)))).trans
      (Equiv.prodCongr (leafRot i) (Equiv.refl _)))
  tag_injective i j _ := index_eq i j
  tag_input := by intros; exact tag_input _ _ _ _
  salt_input := by
    intros
    simp only [Bool.false_eq_true, ite_false]
    exact salt_input _ _ _ _
  salt_foreign := by intros; simp only [Bool.not_false, ite_true]

theorem fixedLayout_digest (c : Compression) (msg : Message) (i : Index) (y : Block) :
    (fixedLayout c msg).digest i y =
      leafRot i (window i y ^^^ maskB (!decide (c3pEven i)) (qDig c i (messageWords msg i))) := by
  rw [← wsplit_fst]
  rfl

def honestView (build : TranscriptBuilder) : TranscriptView := fun c p msg pos salts =>
  Mirror.mirrorView (fixedLayout c msg) build c p msg pos salts

theorem view_eq (build : TranscriptBuilder) (c : Compression) (p : BiPermutation Block)
    (msg : Message) (pos : Positions) (salts : CompleteSaltTape) :
    honestView build c p msg pos salts =
      build c pos (fun i => salts i.val) (fun i => digest c p.forward i (messageWords msg i) (salts i)) := by
  unfold honestView Mirror.mirrorView Mirror.fullLeafDigests
  congr 1
  funext i
  rw [fixedLayout_digest]
  rfl

end GradedTwoPermutation.Sampling.C18
