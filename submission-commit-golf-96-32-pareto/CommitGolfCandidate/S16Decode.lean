import CommitGolfCandidate.S5Auth
import CommitGolfCandidate.S16Auth
import CommitGolfCandidate.S4Wire
import CommitGolfCandidate.S5ReadWordsData
namespace CommitGolfCandidate.S16.VerifyAuth
open CommitGolf
open Late (Digest)
set_option Elab.async false
def bits (_ : Nat) := 256
def layerBits (h : Nat) :=192+256*(h+min h 6)
def row (h : Nat) (a b c : Digest) : Late.Block := (if h<6 then c else 0) ++ b ++ a
def compressRow (H : Compression) (_ : Nat) (r : Late.Block) :=H r
def lane (h j : Nat) : S5.Lane :=
  if h<6 then if j%3=0 then .t0 else if j%3=1 then .t1 else .t2 else if j%2=0 then .bl else .br
abbrev View:=S5.Auth.View
def walk (H : Compression) (i : Nat) (v : Digest) (data : Nat→S5.Peers) : Nat→Digest
  | 0=>v
  | h+1=>H (S5.payload (lane h (atLevel i h)) (walk H i v data h) (data h))
def recordAt (H : Compression) (v : View) (r n : Nat) (data : Nat→S5.Peers) :=
  walk H (v.idx r).val (Late.leaf H ((v.idx r).val.testBit 0) (v.salt r) (v.entry r)) data n
def asView (v : View) : S16.Auth.View :=
  ⟨v.idx,v.entry,v.salt,fun r h n=>if n=0 then (v.peers r h).1 else if n=1 then (v.peers r h).2 else 0,v.slot⟩
private theorem payload_eq (h j : Nat) (v : Digest) (p : S5.Peers) :
    S5.payload (lane h j) v p=routeRow h j v p.1 p.2 := by
  by_cases tri:h<6
  · rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with e|e|e <;> simp [lane,tri,e,S5.payload,routeRow,S16.join] <;> rfl
  · by_cases e:j%2=0 <;> simp [lane,tri,e,S5.payload,routeRow,S16.join,Late.parentBlock] <;> rfl
theorem record_eq (H : Compression) (v : View) (r n : Nat) :
    recordAt H v r n (v.peers r)=S16.Auth.recordAt H (asView v) r n ((asView v).siblings r) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change H (S5.payload (lane n _) (recordAt H v r n _) _)=H (routeRow n _ (S16.Auth.recordAt H (asView v) r n _) _ _)
    rw [payload_eq,ih];rfl
def packed (x : CheckInput) :=(S4.proofAt x 0 82560).toNat
abbrev dec := S5Machine.Reader.decoded
def offset (r h : Nat):=888*r+24+32*(h+min h 6)
def bit (r h : Nat):=4800*r+layerBits h
def digit (x : CheckInput) (b : Bool) (r h k : Nat) : Digest :=
  if b then dec (packed x) (bit r h+256*k) 256 else S4.proofAt x (offset r h+32*k) 32
def modeView (b : Bool) (x : CheckInput) : View where
  idx:=S4.recordIndex x.positions
  entry:=S4.recordValue x
  salt r:=if b then BitVec.ofNat 192 (S5Machine.Reader.window (packed x) (4800*r) 192) else S4.proofAt x (888*r) 24
  peers r h:=(digit x b r h 0,if h<6 then digit x b r h 1 else 0)
  slot j:=dec (packed x) (614400+256*j) 256

end CommitGolfCandidate.S16.VerifyAuth
