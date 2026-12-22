import CommitGolfCandidate.C20A.Blocks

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
def outAt (n : Nat) := 9126805504+416*(n/2)+216*(n%2)
def savedAt (n : Nat) := 9126805704+416*(n/2)+8*(n%2)
/-- The bytes a leaf writes: the even leaf owns pair bytes 0..208, the odd one 208..416. -/
def spanAt (n : Nat) := 9126805504+416*(n/2)+208*(n%2)
def nodeAt (n : Nat) := 8589934592+32*n
def win (n : Nat) := if n%2=0 then 168 else 24

def qWord (b : Ctx) (v : BitVec 2048) : Dg := b.o.compression (v.extractLsb' 0 512)
def rWord (b : Ctx) (v : BitVec 2048) : Dg := b.o.compression (v.extractLsb' 1536 512)
def lowWord (b : Ctx) (v : BitVec 2048) := (qWord b v).extractLsb' 0 64
def wire (b : Ctx) (v : BitVec 2048) (n : Nat) : Reply :=
  (v.extractLsb' 1912 8 ++ b.w n) ++ (((BitVec.ofNat 16 (outAt n) ++ (rWord b v).extractLsb' 0 240) ++
    v.extractLsb' 512 1024) ++ (BitVec.ofNat 16 (n/4096) ++ (qWord b v).extractLsb' 64 176))

def twistWord (y : Reply) (u : Word) (off : Nat) : Reply :=
  y ^^^ (u.zeroExtend 1600 <<< (8*off))
def reply (b : Ctx) (v : BitVec 2048) (n : Nat) : Reply :=
  b.o.permutation (wire b v n)
/-- The folded word stored beside the reply. -/
def foldWord (b : Ctx) (v : BitVec 2048) (n : Nat) : Word :=
  (reply b v n).extractLsb' (8*win n) 64 ^^^ lowWord b v
/-- The leaf digest as it sits in memory (pair bytes 176..208 or 208..240). -/
def leafVal (b : Ctx) (v : BitVec 2048) (n : Nat) : Dg :=
  if n%2=0 then foldWord b v n ++ (reply b v n).extractLsb' (8*176) 192
  else (reply b v n).extractLsb' 0 192 ++ foldWord b v n

def keepLow (w : Nat) (v : Dg) : Dg := BitVec.ofNat 256 (v.toNat % 2^w)
theorem bit_keepLow (w j : Nat) (v : Dg) (hj : j < 256) :
    (keepLow w v).getLsbD j = (decide (j < w) && v.getLsbD j) := by
  simp only [keepLow,BitVec.getLsbD_ofNat,decide_eq_true hj,Bool.true_and,Nat.testBit_mod_two_pow,
    BitVec.testBit_toNat]

def pairHash (b : Ctx) (tree : Tree) (n : Nat) : Dg :=
  b.o.compression (tree (2*n+1) ++ tree (2*n))

def hardTail (b : Ctx) (tag : BitVec 16) : Nat → Dg → Dg
  | 0,v => v
  | k+1,v => hardTail b tag k (b.o.compression ((tag ++ (0 : BitVec 240)) ++ v))

def hardValue (b : Ctx) (tree : Tree) (h k w n : Nat) :=
  keepLow w (hardTail b (BitVec.ofNat 16 (h+257)) (k-1)
    (b.o.compression ((BitVec.ofNat 16 (h+1) ++ (tree (2*n+1)).extractLsb' 0 240) ++ tree (2*n))))

def Saved (b : Ctx) (msg : MessageAt) (m : Mem) (n : Nat) : Prop :=
  rd m (outAt n) 1600 = reply b (msg n) n ∧ rd m (savedAt n) 64 = foldWord b (msg n) n
def Node (tree : Tree) (m : Mem) (n : Nat) := rd m (nodeAt n) 256 = tree n
def Literal (msg : MessageAt) (m : Mem) (n : Nat) := rd m (msgAt n) 2048 = msg n
def Mixed (b : Ctx) (msg : MessageAt) (m : Mem) (n : Nat) :=
  rd m (msgAt n+32) 256 = qWord b (msg n) ∧
  rd m (msgAt n+64) 1024 = (msg n).extractLsb' 512 1024 ∧
  rd m (msgAt n+192) 256 = rWord b (msg n) ∧
  rd m (msgAt n+239) 8 = (msg n).extractLsb' 1912 8
def Salted (b : Ctx) (msg : MessageAt) (m : Mem) (n : Nat) :=
  Mixed b msg m n ∧ rd m (msgAt n+224) 120 = b.w n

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
    (dis : msgAt n + 240 ≤ a ∨ z ≤ msgAt n+32 ∨ (msgAt n + 224 ≤ a ∧ z ≤ msgAt n + 239)) : Mixed b msg m' n := by
  unfold Mixed;rw [e.read (by omega),e.read (by omega),e.read (by omega),e.read (by omega)];exact h

theorem Frame.salted {m m' : Mem} {a z n : Nat} {b : Ctx} {msg : MessageAt}
    (e : Frame m m' a z) (h : Salted b msg m n)
    (dis : msgAt n + 240 ≤ a ∨ z ≤ msgAt n+32) : Salted b msg m' n := by
  refine ⟨e.mixed h.1 (by omega),?_⟩
  rw [e.read (by omega),h.2]

end C20A
