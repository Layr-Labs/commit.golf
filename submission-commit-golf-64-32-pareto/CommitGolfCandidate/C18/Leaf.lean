import CommitGolfCandidate.GradedReference.C3PHidingScheme
import CommitGolfCandidate.GradedReference.ProjectedCollisionROM

/-! C18. All entries and buffer fields are little endian. Concatenation puts
the left operand in the more significant positions. Only the output window
varies with parity. For hiding, fix the challenge *after* the choose phase. -/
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
def offset (i : Index) := BitVec.ofNat 16 (416 * (i.val / 2) + 200 * (i.val % 2))
def tag (i : Index) : BitVec 64 := (0 : BitVec 32) ++ (tile i ++ offset i)
theorem cancel13 (a b t u : Nat) (h : 13 * a + 2048*t = 13*b + 2048*u) :
    a % 2048 = b % 2048 := by
  have d : a + 2048 * (1733 * t + 11 * a) = b + 2048 * (1733 * u + 11 * b) := by
    omega
  have dm := congrArg (· % 2048) d
  simpa only [Nat.add_mul_mod_self_left] using dm

theorem recover (a b t u x y : Nat)
    (h : 416*a + 200*(t%2) + 65536*y = 416*b + 200*(u%2) + 65536*x) :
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
  let m := 416 * (i.val / 2) + 200 * (i.val % 2)
  let n := 416 * (j.val / 2) + 200 * (j.val % 2)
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
def input (c : Compression) (i : Index) (v : Words 32) (s : BitVec 128) : Block :=
  s ++ (((offset i ++ low240 (c3pR c v)) ++ middle v) ++ (tile i ++ retained (c3pQ c v)))
def tagField (x : Block) : BitVec 64 :=
  let body := lo 128 1472 x
  (0 : BitVec 32) ++ (hi 16 176 (lo 1280 192 body) ++ hi 16 240 (hi 256 1024 (hi 1280 192 body)))
def digest (c : Compression) (p : Block → Block) (i : Index) (v : Words 32) (s : BitVec 128) :=
  c3pDigestWindow i (p (input c i v s)) ^^^ mask (c3pQ c v)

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
  saltField := fun side x => if side then 0 else hi 128 1472 x
  split := fun i => (c3pSplit i).trans (twist (mask (c3pQ c (messageWords msg i))))
  tag_injective i j _ := index_eq i j
  tag_input := by intros; simp only [tagField,input,lo_app,hi_app,tag]
  salt_input := by intros; simp only [input,hi_app, Bool.false_eq_true,ite_false]
  salt_foreign := by intros; simp only [Bool.not_false, ite_true]

theorem fixedLayout_digest (c : Compression) (msg : Message) (i : Index) (y : Block) :
    (fixedLayout c msg).digest i y = c3pDigestWindow i y ^^^ mask (c3pQ c (messageWords msg i)) := by
  rw [← c3p_split_digest]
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
