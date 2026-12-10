import CommitGolfCandidate.S16Decode
import CommitGolfCandidate.S16Binding
import CommitGolfCandidate.S5ReplayCode
import CommitGolfCandidate.S4Wire
namespace CommitGolfCandidate.S16.Replay
open CommitGolf OracleComp Chained.Replay
open Late (Digest)
open S5.Replay (Code ask widen done tabulate tab_value foreach foreach_mem map_inputs rows)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000

def readView (x : CheckInput) : Auth.View :=
  VerifyAuth.asView (VerifyAuth.modeView (decide (x.positions.card=BATCH)) x)
def wireValid (H : Compression) (x : CheckInput) :=
  let v:=readView x
  if x.positions.card=BATCH then x.proof.length=82560 ∧ Auth.BatchValid H v x.commitment
  else x.proof.length=888*x.positions.card ∧ ∀ r<x.positions.card,Auth.recordAt H v r top (v.siblings r)=x.commitment

def recordCode (i : Index) (w : S16.Witness) : (n : Nat)→Code (4+n) Digest
  | 0 => S5.Replay.join (a:=1) (b:=3) (ask (Late.firstBlock w.value)) fun u=>S5.Replay.join (ask (Late.middleBlock w.value u)) fun a=>
    S5.Replay.join (ask (Late.lastBlock w.value)) fun b=>ask (Late.finalBlock (i.val.testBit 0) w.salt a b)
  | n+1 => S5.Replay.join (a:=4+n) (b:=1) (recordCode i w n) fun d=>ask (routeRow n (atLevel i.val n) d (w.sibling n 0) (w.sibling n 1))
theorem recordSpec (H : Compression) (i : Index) (w : S16.Witness) (n : Nat) :
    (recordCode i w n).value H=digestAt H i w n ∧ (recordCode i w n).inputs H=pathInputs H i w n := by
  induction n with
  | zero=>exact ⟨rfl,by simp only [pathInputs,List.range_zero,List.map_nil,List.append_nil];rfl⟩
  | succ n ih=>
    change H (routeRow n _ ((recordCode i w n).value H) _ _)=_ ∧
      (recordCode i w n).inputs H++([routeRow n _ ((recordCode i w n).value H) _ _] : List Chained.Input)=_
    rw [ih.1,ih.2];constructor
    · rfl
    · simp only [pathInputs,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.append_assoc];rfl

abbrev Table := Nat→Digest
abbrev Tables := Nat→Table
def lowerTable (v : Auth.View) :=tabulate 0 (fun r=>recordCode (v.idx r) (Auth.path v r (v.siblings r)) cap) 128

def pairCode (v : Auth.View) (tab : Table) (j : Nat) : Code 1 Digest :=
  let left:=Auth.select v tab (2*j)
  let right:=Auth.select v tab (2*j+1)
  if left.isNone && right.isNone then widen (done (v.slot j)) (by decide)
  else ask (S16.join (left.getD (v.slot j)) (right.getD (v.slot j)) 0)
theorem pair_value (H : Compression) (v : Auth.View) (tab : Table) (j : Nat) :
    (pairCode v tab j).value H=Auth.pairAt H v tab j:=by
  by_cases e:((Auth.select v tab (2*j)).isNone && (Auth.select v tab (2*j+1)).isNone)=true
  · simp only [pairCode,Auth.pairAt,e,ite_true];rfl
  · simp only [pairCode,Auth.pairAt,e,ite_false];rfl
def firstCap (v : Auth.View) (tab : Table) :=tabulate 0 (pairCode v tab) 180
def upperCell (h : Nat) (pr : Table) (j : Nat) : Code 1 Digest :=
  if j<width (14+h) then ask (S16.join (pr (2*j)) (pr (2*j+1)) 0)
  else widen (done 0) (by decide)
def history (cap : Table) : (k : Nat)→Code (k*180) Tables
  | 0=>widen (done (fun _=>cap)) (by decide)
  | k+1=>widen (S5.Replay.join (history cap k) (fun prev=>S5.Replay.map (fun latest h=>if h=k+1 then latest else prev h)
      (tabulate 0 (upperCell k (prev k)) 180))) (by omega)

attribute [local irreducible] tabulate
private theorem history_succ (H : Compression) (cap : Table) (k h : Nat) :
    (history cap (k+1)).value H h=if h=k+1 then (tabulate 0 (upperCell k ((history cap k).value H k)) 180).value H else (history cap k).value H h := rfl

private theorem history_value (H : Compression) (cap : Table) (k : Nat) (bound : k≤8)
    (zero : ∀ i,180 ≤ i → cap i=0) : ∀ h≤k,∀ i,(history cap k).value H h i=Auth.upper H cap h i := by
  induction k with
  | zero=>
    intro h hh i;have z : h=0:=by omega
    subst h;change cap i=(if i<180 then cap i else 0)
    split <;> first | rfl | exact zero i (by omega)
  | succ k ih=>
    intro h hh i
    have prev:=ih (by omega)
    by_cases last:h=k+1
    · subst h;rw [history_succ,if_pos rfl,tab_value];unfold upperCell
      have lower : width (14+k)≤180:=(by decide +kernel : ∀ j : Fin 8,width (14+j.val)≤180) ⟨k,by omega⟩
      by_cases inside:i<width (14+k)
      · rw [if_pos (by omega : i<180),if_pos inside,Auth.upper];erw [if_pos inside]
        exact congrArg H (congrArg₂ (fun a b=>S16.join a b 0) (prev k le_rfl _) (prev k le_rfl _))
      · rw [if_neg inside,Auth.upper];erw [if_neg inside];split <;> rfl
    · rw [history_succ,if_neg last];exact prev h (by omega) i

def peerMap (v : Auth.View) (lo : Table) (hist : Tables) (r h n : Nat) :=
  if h<cap then v.siblings r h n else if n≠0 then 0 else
  let j:=atLevel (v.idx r).val h
  let peer:=2*(j/2)+(1-j%2)
  if h=cap then (Auth.select v lo peer).getD (v.slot (j/2)) else hist (h-13) peer
def recover (v : Auth.View) : Code (128*16+(180+8*180)) (Nat→Nat→Nat→Digest) :=
  S5.Replay.join (lowerTable v) fun lo=>S5.Replay.join (firstCap v lo) fun roots=>
    S5.Replay.map (peerMap v lo) (history roots 8)

private theorem equivalence (v : Auth.View) (a b : Table) (agree : ∀ r<128,a r=b r) (j : Nat) :
    Auth.select v a j=Auth.select v b j := by
  unfold Auth.select;cases e:(List.range 128).find? (fun r=>Auth.bucket v r==j)
  · rfl
  next r=>exact congrArg some (agree r (List.mem_range.mp (List.mem_of_find?_eq_some e)))

private theorem upperCongr (H : Compression) (a b : Table) (capEq : ∀ i,a i=Auth.upper H b 0 i)
    (k i : Nat) : Auth.upper H a k i=Auth.upper H b k i := by
  induction k generalizing i with
  | zero=>change (if i<180 then a i else 0)=_
          by_cases small:i<180
          · exact (if_pos small).trans (capEq i)
          · exact (if_neg small).trans (if_neg small).symm
  | succ k ih=>
    exact if_congr Iff.rfl (congrArg H (congrArg₂ (fun l r=>S16.join l r 0) (ih (2*i)) (ih (2*i+1)))) rfl

theorem recover_value (H : Compression) (v : Auth.View) (r h n : Nat) (bound : h<top) :
    (recover v).value H r h n=Auth.batchPeers H v r h n := by
  let lo:=(lowerTable v).value H
  let roots:=(firstCap v lo).value H
  have lowEq (j : Nat) (lim : j<128) : lo j=Auth.lower H v j := by
    unfold lo lowerTable;rw [tab_value,if_pos lim];exact (recordSpec ..).1
  have agree (i : Nat) :=equivalence v _ _ lowEq i
  have table (i : Nat) : roots i=Auth.upper H (Auth.batchCap H v) 0 i := by
    unfold roots firstCap;rw [tab_value,Auth.upper];split
    · rw [pair_value];unfold Auth.batchCap Auth.pairAt;rw [agree,agree]
    · rfl
  have outside (i : Nat) (far : 180 ≤ i) : roots i=0 :=(table i).trans (if_neg (by omega))
  have congruent:=upperCongr H roots (Auth.batchCap H v) table
  change peerMap v lo ((history roots 8).value H) r h n=_
  unfold peerMap Auth.batchPeers
  split
  · rfl
  · split
    · rfl
    · split
      · dsimp only;rw [agree]
      · exact (history_value H roots 8 le_rfl outside (h-13) (by unfold top at bound;omega) _).trans (congruent ..)
end CommitGolfCandidate.S16.Replay
