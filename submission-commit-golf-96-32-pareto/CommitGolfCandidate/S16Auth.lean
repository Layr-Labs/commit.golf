import CommitGolfCandidate.S16ReadSet
namespace CommitGolfCandidate.S16.Auth
open CommitGolf
open Late (Digest)
set_option Elab.async false
set_option maxHeartbeats 360000

structure View where
  idx : Nat→Index
  entry : Nat→Entry
  salt : Nat→Late.Salt
  siblings : Nat→Nat→Nat→Digest
  slot : Nat→Digest

def path (v : View) (r : Nat) (peers : Nat→Nat→Digest) : Witness := ⟨v.entry r,v.salt r,peers⟩
def recordAt (H : Compression) (v : View) (r n : Nat) (peers : Nat→Nat→Digest) :=
  digestAt H (v.idx r) (path v r peers) n
def lower (H : Compression) (v : View) (r : Nat) := recordAt H v r cap (v.siblings r)
def bucket (v : View) (r : Nat) := atLevel (v.idx r).val cap
def select (v : View) (table : Nat→Digest) (u : Nat) :=
  ((List.range 128).find? fun r=>bucket v r==u).map table
def pairAt (H : Compression) (v : View) (values : Nat→Digest) (j : Nat) :=
  let l:=select v values (2*j)
  let r:=select v values (2*j+1)
  let s:=v.slot j
  if l.isNone && r.isNone then s else H (join (l.getD s) (r.getD s) 0)
def upper (H : Compression) (roots : Nat→Digest) : Nat→Nat→Digest
  | 0,i=>if i<180 then roots i else 0
  | h+1,i=>if i<width (14+h) then H (join (upper H roots h (2*i)) (upper H roots h (2*i+1)) 0) else 0
def batchCap (H : Compression) (v : View) := pairAt H v (lower H v)
def batchRoot (H : Compression) (v : View) := upper H (batchCap H v) 8 0
def batchPeers (H : Compression) (v : View) (r h n : Nat) : Digest :=
  if h<cap then v.siblings r h n else
  if n≠0 then 0 else
  let j:=atLevel (v.idx r).val h
  let k:=2*(j/2)+(1-j%2)
  if h=cap then (select v (lower H v) k).getD (v.slot (j/2))
  else upper H (batchCap H v) (h-13) k

def BatchValid (H : Compression) (v : View) (root : Digest) :=
  (∀ r<128,select v (lower H v) (bucket v r)=some (lower H v r)) ∧ batchRoot H v=root

theorem nextIndex (i h : Nat) : atLevel i (h+1) = atLevel i h / radix h := by
  unfold atLevel;rw [span,Nat.div_div_eq_div_mul]
theorem record_congr (H : Compression) (v : View) (r h : Nat) (a b : Nat→Nat→Digest)
    (eq : ∀ j,j<h → a j=b j) : recordAt H v r h a=recordAt H v r h b := by
  induction h with
  | zero=>rfl
  | succ n ih=>
    change H (routeRow n _ (recordAt H v r n a) (a n 0) (a n 1))=H (routeRow n _ (recordAt H v r n b) (b n 0) (b n 1))
    rw [eq n (by omega),ih (fun j hj=>eq j (by omega))]

private theorem lower_eq (H : Compression) (v : View) (r : Nat) :
    recordAt H v r cap (batchPeers H v r)=lower H v r := by
  apply record_congr
  intro j hj;funext n;exact if_pos hj

private theorem capStep (H : Compression) (v : View) (r : Nat)
    (agree : select v (lower H v) (bucket v r)=some (lower H v r)) :
    recordAt H v r 13 (batchPeers H v r)=batchCap H v (atLevel (v.idx r).val 13) := by
  let j:=bucket v r
  let p:=j/2
  have next : atLevel (v.idx r).val 13=p:=nextIndex _ 12
  change H (routeRow 12 j (recordAt H v r cap _) (batchPeers H v r 12 0) (batchPeers H v r 12 1))=_
  rw [lower_eq,next]
  change H (if j%2=0 then join _ ((select v (lower H v) (2*p+(1-j%2))).getD (v.slot p)) 0
    else join ((select v (lower H v) (2*p+(1-j%2))).getD (v.slot p)) _ 0)=_
  change H _=(if (select v (lower H v) (2*p)).isNone && (select v (lower H v) (2*p+1)).isNone then v.slot p else
    H (join ((select v (lower H v) (2*p)).getD (v.slot p)) ((select v (lower H v) (2*p+1)).getD (v.slot p)) 0))
  change select v (lower H v) j=some _ at agree
  by_cases left:j%2=0
  · have same:2*p=j:=by dsimp [p];omega
    simp [left,same,agree]
  · have eq:j%2=1:=by omega
    have same:2*p+1=j:=by dsimp [p];omega
    rw [if_neg left,same,agree];simp [eq]

private theorem binaryStep (table : Nat→Digest) (h j : Nat) (binary : 6≤h) :
    routeRow h j (table j) (table (2*(j/2)+(1-j%2))) 0=join (table (2*(j/2))) (table (2*(j/2)+1)) 0 := by
  unfold routeRow;rw [if_neg (by omega : ¬ h<6)]
  by_cases left:j%2=0
  · rw [if_pos left];simp only [left,Nat.sub_zero];rw [show 2*(j/2)=j by omega]
  · rw [if_neg left];simp only [show j%2=1 by omega,Nat.sub_self,Nat.add_zero];rw [show 2*(j/2)+1=j by omega]

theorem batchImpliesRoot (H : Compression) (v : View) (root : Digest) (good : BatchValid H v root)
    (r : Nat) (inside : r<128) : recordAt H v r top (batchPeers H v r)=root := by
  let i:=(v.idx r).val
  have level (k : Nat) (fit : k≤8) :
      recordAt H v r (13+k) (batchPeers H v r)=upper H (batchCap H v) k (atLevel i (13+k)) := by
    induction k with
    | zero=>
      have bound:=Open.atBound (v.idx r) (13 : Fin 22)
      exact (capStep H v r (good.1 r inside)).trans (if_pos (show atLevel i 13<180 from bound)).symm
    | succ k ih=>
      let j:=atLevel i (13+k)
      have b : 13+(k+1)<22:=by omega
      have bound:=Open.atBound (v.idx r) ⟨13+(k+1),b⟩
      have next : atLevel i (13+(k+1))=j/2:=by
        rw [show 13+(k+1)=(13+k)+1 by omega,nextIndex];change _ /radix (13+k)=_;rw [show radix (13+k)=2 from if_neg (by omega)]
      have peerEq : batchPeers H v r (13+k) 0=upper H (batchCap H v) k (2*(j/2)+(1-j%2)) := by
        simp [batchPeers,cap,j,i,show ¬13+k<12 by omega,show 13+k≠12 by omega]
      have zeroEq : batchPeers H v r (13+k) 1=0:=by simp [batchPeers,cap,show ¬13+k<12 by omega]
      change H (routeRow (13+k) j (recordAt H v r (13+k) _) (batchPeers H v r (13+k) 0) (batchPeers H v r (13+k) 1))=_
      rw [ih (by omega),peerEq,zeroEq,binaryStep _ _ _ (by omega),upper]
      have enough : atLevel i (13+(k+1))<width (14+k):=by simpa only [show 13+(k+1)=14+k by omega] using bound
      erw [if_pos enough];rw [next]
  have bound:=Open.atBound (v.idx r) (21 : Fin 22)
  have zero : atLevel i 21=0:=by change atLevel i 21<1 at bound;omega
  exact (level 8 (by decide)).trans (by change upper H (batchCap H v) 8 (atLevel i 21)=_;rw [zero];exact good.2)
end CommitGolfCandidate.S16.Auth
