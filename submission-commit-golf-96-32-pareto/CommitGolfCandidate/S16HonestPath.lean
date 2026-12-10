import CommitGolfCandidate.S16HonestFields
import CommitGolfCandidate.S16Tree
import CommitGolfCandidate.S16Replay
namespace CommitGolfCandidate.S16.VerifyAuth
open CommitGolf
open Late (Digest SaltTape Levels node)
set_option Elab.async false
set_option maxHeartbeats 600000
private theorem rotate (h j : Nat) (f : Nat→Digest) :
    (let a:=radix h;let p:=j/a
     routeRow h j (f j) (f (a*p+(j%a+1)%a)) (f (a*p+(j%a+2)%a)))=rowOf h (j/radix h) f := by
  by_cases tri:h<6
  · rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with e|e|e
    all_goals simp [radix,tri,routeRow,e,rowOf,join] <;> congr 3 <;> omega
  · rcases (show j%2=0 ∨ j%2=1 by omega) with e|e
    all_goals simp [radix,tri,routeRow,e,rowOf,join] <;> congr 3 <;> omega

attribute [local irreducible] packed digit
private theorem peerZero (v : View) (r h : Nat) : (asView v).siblings r h 0=(v.peers r h).1:=rfl
private theorem peerOne (v : View) (r h : Nat) : (asView v).siblings r h 1=(v.peers r h).2:=rfl
private theorem modeFirst (b : Bool) (x : CheckInput) (r h : Nat) : ((modeView b x).peers r h).1=digit x b r h 0:=by simp only [modeView]
private theorem modeSecond (b : Bool) (x : CheckInput) (r h : Nat) (tri:h<6) : ((modeView b x).peers r h).2=digit x b r h 1:=by simp only [modeView,if_pos tri]
private theorem readFirst (x : CheckInput) (r h : Nat) :
    (Replay.readView x).siblings r h 0=digit x (decide (x.positions.card=BATCH)) r h 0:=by
  unfold Replay.readView
  exact (peerZero _ r h).trans (modeFirst _ x r h)
private theorem readSecond (x : CheckInput) (r h : Nat) (tri:h<6) :
    (Replay.readView x).siblings r h 1=digit x (decide (x.positions.card=BATCH)) r h 1 := by
  unfold Replay.readView
  exact (peerOne _ r h).trans (modeSecond _ x r h tri)

private theorem siblings (m : Message) (ps : Positions) (tr : Levels) (s : SaltTape) (r h : Nat) (hr:r<ps.card)
    (height:h<(if ps.card=BATCH then cap else top)) :
    let i:=S4.recordIndex ps r
    let v:=Replay.readView (canonical m ps tr s)
    v.siblings r h 0=peer tr i h 0 ∧ (h<6 → v.siblings r h 1=peer tr i h 1) := by
  let x:=canonical m ps tr s
  exact ⟨(readFirst x r h).trans (canonicalDigit m ps tr s r h 0 hr height (by unfold radix;split <;> decide)),
    fun tri=>(readSecond x r h tri).trans (canonicalDigit m ps tr s r h 1 hr height (by simp [radix,tri]))⟩

private theorem recordNodes (H : Compression) (i : Index) (tr : Levels) (v : Auth.View) (r : Nat)
    (start : digestAt H (v.idx r) (Auth.path v r (v.siblings r)) 0=node tr 0 i.val)
    (idEq : v.idx r=i) (d : Nat) (depth : d≤top)
    (par : ∀ h<d, node tr (h+1) (atLevel i.val (h+1))=H (rowOf h (atLevel i.val (h+1)) (node tr h)))
    (peers : ∀ h<d,v.siblings r h 0=peer tr i h 0 ∧ (h<6 → v.siblings r h 1=peer tr i h 1)) :
    Auth.recordAt H v r d (v.siblings r)=node tr d (atLevel i.val d) := by
  induction d with
  | zero=>simpa only [Auth.recordAt,atLevel,span,Nat.div_one] using start
  | succ d ih=>
    have lower:=ih (by omega) (fun h b=>par h (by omega)) (fun h b=>peers h (by omega))
    let j:=atLevel i.val d
    change H (routeRow d (atLevel (v.idx r).val d) (Auth.recordAt H v r d (v.siblings r)) (v.siblings r d 0) (v.siblings r d 1))=_
    rw [idEq,lower,(peers d (by omega)).1,par d (by omega),Auth.nextIndex]
    apply congrArg H
    have rotated:=rotate d j (node tr d)
    by_cases tri:d<6
    · rw [(peers d (by omega)).2 tri];exact rotated
    · unfold routeRow at rotated ⊢;rw [if_neg tri] at rotated ⊢;exact rotated

theorem canonicalPath (H : Compression) (m : Message) (ps : Positions) (tr : Levels) (s : SaltTape) (T : HonestTree H m s tr)
    (r : Nat) (hr:r<ps.card) (d : Nat) (hd:d ≤ (if ps.card=BATCH then cap else top)) :
    let i:=S4.recordIndex ps r
    let v:=Replay.readView (canonical m ps tr s)
    Auth.recordAt H v r d (v.siblings r)=node tr d (atLevel i.val d) := by
  let i:=S4.recordIndex ps r;let v:=Replay.readView (canonical m ps tr s)
  have depth:d≤21:=by split at hd <;> change _≤_ at hd <;> first | exact hd | exact hd.trans (by decide : cap≤top)
  have start : digestAt H (v.idx r) (Auth.path v r (v.siblings r)) 0=node tr 0 i.val :=
    (congrArg₂ (Late.leaf H (i.val.testBit 0)) (canonicalSalt m ps tr s r hr) (canonicalEntry m ps tr s r hr)).trans (T.leaf i).symm
  exact recordNodes H i tr v r start rfl d depth
    (fun h b=>T.parent h (by change h<21;omega) _ (S16.Open.atBound i ⟨h+1,by omega⟩))
    (fun h b=>siblings m ps tr s r h hr (lt_of_lt_of_le b hd))

end CommitGolfCandidate.S16.VerifyAuth
