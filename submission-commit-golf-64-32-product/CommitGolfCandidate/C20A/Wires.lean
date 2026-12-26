import CommitGolfCandidate.C20A.Blocks
import CommitGolfCandidate.GradedReference.C7Tag.Formats

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! Local memory reasoning. A frame is a half-open interval of bytes.
The functions below spell out the values before identification with C18. -/
def Frame (m n : Mem) (a b : Nat) : Prop := ∀ k, k < 8*a ∨ 8*b ≤ k → n k = m k

theorem Frame.read {m n : Mem} {a b p w : Nat} (e : Frame m n a b)
    (d : 8*p+w ≤ 8*a ∨ b ≤ p) : rd n p w = rd m p w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj;rw [bit_rd _ _ hj,bit_rd _ _ hj,e _ (by omega)]

theorem Frame.chain {m n z : Mem} {a b : Nat} (e : Frame m n a b)
    (f : Frame n z a b) : Frame m z a b := fun k h => (f k h).trans (e k h)
theorem Frame.grow {m n : Mem} {a b c d : Nat} (e : Frame m n a b) (l : c ≤ a) (r : b ≤ d) :
    Frame m n c d := fun k h => e k (by omega)
theorem Frame.write {m : Mem} {a b p w : Nat} {v : BitVec w}
    (lo : a ≤ p) (hi : 8*p+w ≤ 8*b) : Frame m (put m p v) a b := by
  intro k hk;rw [put,ite_eq_right (by omega)]
theorem Frame.more {m n : Mem} {a b p w : Nat} {v : BitVec w} (e : Frame m n a b)
    (lo : a ≤ p) (hi : 8*p+w ≤ 8*b) : Frame m (put n p v) a b :=
  e.chain (Frame.write lo hi)

theorem part {w l : Nat} {m : Mem} {a : Nat} {v : BitVec w}
    (e : rd m a w = v) (d : Nat) (h : 8*d+l ≤ w) :
    rd m (a+d) l = v.extractLsb' (8*d) l := by rw [←e,slice _ _ _ h]

theorem splitAt {w l : Nat} (m : Mem) (a b : Nat) (v : BitVec w) (u : BitVec l)
    (eq : 8*b = 8*a+l) (x : rd m b w = v) (y : rd m a l = u) : rd m a (w+l) = v ++ u := by
  subst v u
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_rd _ _ hj,BitVec.getLsbD_append]
  split
  · exact (bit_rd _ _ (by omega)).symm
  · rw [bit_rd _ _ (by omega),show 8*b+(j-l)=8*a+j by omega]

abbrev MessageAt := Nat → BitVec 2048
abbrev Dg := BitVec 256
abbrev Reply := BitVec 1600
abbrev Tree := Nat → Dg

def msgAt (n : Nat) := 4096+256*n
def outAt (n : Nat) := 4848615424+416*(n/2)+216*(n%2)+65536*((n+64)/128)
def savedAt (n : Nat) := 4848615624+416*(n/2)+8*(n%2)+65536*((n+64)/128)
/-- The bytes a leaf writes: the even leaf owns pair bytes 0..208, the odd one 208..416.
Each 128-leaf block is split by a 64 KiB hole after its first 64 leaves. -/
def spanAt (n : Nat) := 4848615424+416*(n/2)+208*(n%2)+65536*((n+64)/128)
/-- Heap nodes below height 6 sit at `32*n`; the height-6 root `262144+g` sits in the hole
of block `g/2`, the even one just below the odd one. Written without `if` so that linear
arithmetic sees through it: `32*n - 32*(n-262144)` is `32*min n 262144` and
`(n-262143)-(n-262144)` is the indicator of `262144 ≤ n`. -/
def nodeAt (n : Nat) :=
  4311744512 + (32*n - 32*(n-262144)) + 528528336*((n-262143)-(n-262144)) +
    92160*((n-262144)/2) + 32*((n-262144)%2)
/-- First byte of the block holding leaves `128*m .. 128*m+127`. -/
def blockAt (m : Nat) := 4848615424+92160*m

theorem spanIn (n : Nat) :
    (blockAt (n/128) ≤ spanAt n ∧ spanAt n + 208 ≤ blockAt (n/128) + 13312) ∨
    (blockAt (n/128) + 78848 ≤ spanAt n ∧ spanAt n + 208 ≤ blockAt (n/128) + 92160) := by
  unfold spanAt blockAt
  rcases (show (n+64)/128 = n/128 ∨ (n+64)/128 = n/128+1 by omega) with h|h <;> rw [h] <;> omega
theorem nodeLow {n : Nat} (h : n < 262144) : nodeAt n = 4311744512+32*n := by
  unfold nodeAt; omega
theorem nodeCases (n : Nat) :
    (n < 262144 ∧ nodeAt n = 4311744512+32*n) ∨
    (262144 ≤ n ∧ nodeAt n = 4848661456+92160*((n-262144)/2)+32*(n%2)) := by
  unfold nodeAt; omega
theorem nodeSix (g : Nat) : nodeAt (262144+g) = blockAt (g/2) + 46032 + 32*(g%2) := by
  unfold nodeAt blockAt; omega
/-- No heap node overlaps a leaf's pair bytes: low nodes sit below every block, and the
height-6 roots sit in the hole between a block's two record runs. -/
theorem span_node (j c : Nat) : spanAt j + 208 ≤ nodeAt c ∨ nodeAt c + 32 ≤ spanAt j := by
  rcases nodeCases c with ⟨_,e⟩|⟨_,e⟩
  · rw [e]; unfold spanAt; omega
  · rw [e]
    have s := spanIn j
    unfold blockAt at s
    rcases Nat.lt_trichotomy ((c-262144)/2) (j/128) with h|h|h
    · omega
    · rw [h]; omega
    · omega
theorem span_mono {i l : Nat} (h : i < l) : spanAt i + 208 ≤ spanAt l := by
  have q := Nat.div_le_div_right (c := 128) (show i+64 ≤ l+64 by omega)
  unfold spanAt; omega
def win (n : Nat) := if n%2=0 then 168 else 24

def qWord (b : Ctx) (v : BitVec 2048) (n : Nat) : Dg :=
  b.o.compression (if n%2=0 then v.extractLsb' 0 512 else v.extractLsb' 1536 512)
def rWord (b : Ctx) (v : BitVec 2048) (n : Nat) : Dg :=
  b.o.compression (if n%2=0 then v.extractLsb' 1536 512 else v.extractLsb' 1024 512)
def lowWord (b : Ctx) (v : BitVec 2048) (n : Nat) : Word :=
  if n%2=0 then (qWord b v n).extractLsb' 0 64 else (qWord b v n).extractLsb' 192 64
def wire (b : Ctx) (v : BitVec 2048) (n : Nat) : Reply :=
  if n%2=0 then
    b.w n ++ ((((rWord b v n).extractLsb' 192 64 ++
      (BitVec.ofNat 16 (outAt n) ++ (rWord b v n).extractLsb' 0 176)) ++
      v.extractLsb' 512 1024) ++
      ((qWord b v n).extractLsb' 192 64 ++
        (BitVec.ofNat 16 (n/4096) ++ (qWord b v n).extractLsb' 64 112)))
  else
    ((BitVec.ofNat 16 (outAt n) ++ (qWord b v n).extractLsb' 0 176) ++
      (((rWord b v n).extractLsb' 192 64 ++
        (BitVec.ofNat 16 (n/4096) ++ (rWord b v n).extractLsb' 0 176)) ++
        v.extractLsb' 0 1024)) ++ b.w n

def twistWord (y : Reply) (u : Word) (off : Nat) : Reply :=
  y ^^^ (u.zeroExtend 1600 <<< (8*off))
def reply (b : Ctx) (v : BitVec 2048) (n : Nat) : Reply :=
  b.o.permutation (wire b v n)
/-- The folded word stored beside the reply. -/
def foldWord (b : Ctx) (v : BitVec 2048) (n : Nat) : Word :=
  (reply b v n).extractLsb' (8*win n) 64 ^^^ lowWord b v n
/-- The leaf digest as it sits in memory (pair bytes 176..208 or 208..240). -/
def leafVal (b : Ctx) (v : BitVec 2048) (n : Nat) : Dg :=
  if n%2=0 then foldWord b v n ++ (reply b v n).extractLsb' (8*176) 192
  else (reply b v n).extractLsb' 0 192 ++ foldWord b v n

def keepLow (w : Nat) (v : Dg) : Dg :=
  GradedParent.C2.T.swapW23 (BitVec.ofNat 256 ((GradedParent.C2.T.swapW23 v).toNat % 2^w))

theorem bit_keepLow (w j : Nat) (v : Dg) (hj : j < 256) :
    (keepLow w v).getLsbD j =
      ((if j < 128 then decide (j < w)
        else if j < 192 then decide (j + 64 < w)
        else decide (j - 64 < w)) && v.getLsbD j) := by
  unfold keepLow
  rw [GradedParent.C2.T.swapW23_getLsbD _ j hj]
  by_cases h1 : j < 128
  · simp only [h1, ↓reduceIte, BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and,
      Nat.testBit_mod_two_pow, BitVec.testBit_toNat, GradedParent.C2.T.swapW23_getLsbD _ j hj]
  · by_cases h2 : j < 192
    · simp only [h1, h2, ↓reduceIte, BitVec.getLsbD_ofNat, show j + 64 < 256 by omega,
        decide_true, Bool.true_and, Nat.testBit_mod_two_pow, BitVec.testBit_toNat,
        GradedParent.C2.T.swapW23_getLsbD _ (j + 64) (by omega),
        show ¬(j + 64 < 128) by omega, show ¬(j + 64 < 192) by omega, show j + 64 - 64 = j by omega]
    · simp only [h1, h2, ↓reduceIte, BitVec.getLsbD_ofNat, show j - 64 < 256 by omega,
        decide_true, Bool.true_and, Nat.testBit_mod_two_pow, BitVec.testBit_toNat,
        GradedParent.C2.T.swapW23_getLsbD _ (j - 64) (by omega),
        show ¬(j - 64 < 128) by omega, show j - 64 < 192 by omega, show j - 64 + 64 = j by omega]

def pairHash (b : Ctx) (tree : Tree) (n : Nat) : Dg :=
  b.o.compression (tree (2*n+1) ++ tree (2*n))

def embedTag (tag : BitVec 16) (v : Dg) : Dg :=
  v.extractLsb' 192 64 ++ (tag ++ v.extractLsb' 0 176)

def hardTail (b : Ctx) (tag : BitVec 16) : Nat → Dg → Dg
  | 0,v => v
  | k+1,v => hardTail b tag k (b.o.compression (GradedParent.C2.T.swapW23 (tag ++ (0 : BitVec 240)) ++ v))

def hardValue (b : Ctx) (tree : Tree) (h k w n : Nat) :=
  keepLow w (hardTail b (BitVec.ofNat 16 (h+257)) (k-1)
    (b.o.compression (embedTag (BitVec.ofNat 16 (h+1)) (tree (2*n+1)) ++ tree (2*n))))

def Saved (b : Ctx) (msg : MessageAt) (m : Mem) (n : Nat) : Prop :=
  rd m (outAt n) 1600 = reply b (msg n) n ∧ rd m (savedAt n) 64 = foldWord b (msg n) n
def Node (tree : Tree) (m : Mem) (n : Nat) := rd m (nodeAt n) 256 = tree n
def Literal (msg : MessageAt) (m : Mem) (n : Nat) := rd m (msgAt n) 2048 = msg n
def saltAt (n : Nat) := msgAt (2*(n/2)) + 224 + 16*(n%2)
def Mixed (b : Ctx) (msg : MessageAt) (m : Mem) (n : Nat) : Prop :=
  if n%2=0 then
    rd m (msgAt n+32) 256 = qWord b (msg n) n ∧
    rd m (msgAt n+64) 1024 = (msg n).extractLsb' 512 1024 ∧
    rd m (msgAt n+192) 256 = rWord b (msg n) n
  else
    rd m (msgAt n) 1024 = (msg n).extractLsb' 0 1024 ∧
    rd m (msgAt n+128) 256 = rWord b (msg n) n ∧
    rd m (msgAt n+160) 256 = qWord b (msg n) n
def Salted (b : Ctx) (msg : MessageAt) (m : Mem) (n : Nat) :=
  Mixed b msg m n ∧ rd m (saltAt n) 128 = b.w n

theorem Frame.saved {m m' : Mem} {a z n : Nat} {b : Ctx} {msg : MessageAt}
    (e : Frame m m' a z) (h : Saved b msg m n)
    (dis : spanAt n + 208 ≤ a ∨ z ≤ spanAt n) : Saved b msg m' n := by
  unfold Saved
  unfold spanAt at dis
  unfold savedAt outAt
  rw [e.read (by omega),e.read (by omega)]
  exact h

theorem Frame.node {m m' : Mem} {a z n : Nat} {tree : Tree}
    (e : Frame m m' a z) (h : Node tree m n)
    (dis : nodeAt n + 32 ≤ a ∨ z ≤ nodeAt n) : Node tree m' n := by
  unfold Node; rw [e.read (by omega)];exact h

theorem Frame.literal {m m' : Mem} {a z n : Nat} {msg : MessageAt}
    (e : Frame m m' a z) (h : Literal msg m n)
    (dis : msgAt n + 256 ≤ a ∨ z ≤ msgAt n) : Literal msg m' n := by
  unfold Literal;rw [e.read (by omega)];exact h

theorem Frame.mixed {m m' : Mem} {a z n : Nat} {b : Ctx} {msg : MessageAt}
    (e : Frame m m' a z) (h : Mixed b msg m n)
    (dis : if n%2=0 then msgAt n + 224 ≤ a ∨ z ≤ msgAt n + 32
           else msgAt n + 192 ≤ a ∨ z ≤ msgAt n) : Mixed b msg m' n := by
  unfold Mixed at h ⊢
  by_cases he : n%2=0
  · simp only [he, ↓reduceIte] at h dis ⊢
    rw [e.read (by omega), e.read (by omega), e.read (by omega)]
    exact h
  · simp only [he, ↓reduceIte] at h dis ⊢
    rw [e.read (by omega), e.read (by omega), e.read (by omega)]
    exact h

theorem Frame.salted {m m' : Mem} {a z n : Nat} {b : Ctx} {msg : MessageAt}
    (e : Frame m m' a z) (h : Salted b msg m n)
    (dis : if n%2=0 then msgAt n + 240 ≤ a ∨ z ≤ msgAt n + 32
           else msgAt n + 192 ≤ a ∨ z ≤ msgAt (2*(n/2)) + 240) : Salted b msg m' n := by
  refine ⟨e.mixed h.1 ?_, ?_⟩
  · by_cases he : n%2=0
    · simp only [he, ↓reduceIte] at dis ⊢; omega
    · simp only [he, ↓reduceIte] at dis ⊢; unfold msgAt at dis ⊢; omega
  · rw [e.read (p := saltAt n) (w := 128) (by
      unfold saltAt msgAt
      unfold msgAt at dis
      by_cases he : n%2=0
      · simp only [he, ↓reduceIte] at dis ⊢; omega
      · simp only [he, ↓reduceIte] at dis ⊢; omega)]
    exact h.2

/-- The last height-four pair and the other height-five root survive the last
compression. No extra stores: these are cells of the original lower schedule. -/
def cellBase (g : Nat) := blockAt (g/2) + 45488 + 576*(g%2)
def cell (g i : Nat) := cellBase g + 32*i
def siblingIndex (g : Nat) := 2*(262144+g) + (1-g%2)
def Cached (tree : Tree) (m : Mem) (g : Nat) : Prop :=
  rd m (cell g 8) 256 = tree (2*siblingIndex g) ∧
  rd m (cell g 9) 256 = tree (2*siblingIndex g+1) ∧
  rd m (cell g (16-15*(g%2))) 256 = tree (2*(262144+g)+g%2)

theorem Cached.move {g a z : Nat} {tree : Tree} {m m' : Mem} (c : Cached tree m g)
    (fr : Frame m m' a z) (h : cellBase g+576 ≤ a ∨ z ≤ cellBase g) : Cached tree m' g := by
  unfold Cached
  rw [fr.read (by unfold cell; omega),fr.read (by unfold cell; omega),fr.read (by unfold cell; omega)]
  exact c

end C20A
