import CommitGolfCandidate.S16HonestPath
namespace CommitGolfCandidate.S16.VerifyAuth
open CommitGolf
open Late (Digest SaltTape Levels node)
set_option Elab.async false
set_option maxHeartbeats 600000
private theorem upper_honest (H : Compression) (m : Message) (s : SaltTape) (tr : Levels) (T : HonestTree H m s tr)
    (roots : Nat→Digest) (R : ∀ p<180,roots p=node tr 13 p) (d p : Nat) (hd:d≤8) :
    Auth.upper H roots d p=node tr (13+d) p := by
  induction d generalizing p with
  | zero=>
    by_cases e:p<180
    · exact (if_pos e).trans (R p e)
    · exact (if_neg e).trans (T.missing 13 (by decide) p (show 180≤p by omega)).symm
  | succ d ih=>
    rw [Auth.upper]
    have hd':13+d<top:=by change 13+d<21;omega
    have height:13+(d+1)=14+d:=by omega
    have he:13+d+1=14+d:=by omega
    rw [height]
    by_cases e:p<width (14+d)
    · have E:=T.parent (13+d) hd' p (by simpa only [he] using e)
      rw [he] at E
      simp only [rowOf,radix,if_neg (by omega : ¬13+d<6)] at E
      exact (if_pos e).trans (by rw [ih _ (by omega),ih _ (by omega)];exact E.symm)
    · exact (if_neg e).trans (T.missing (14+d) (by change 14+d≤21;omega) p (by omega)).symm

theorem canonicalBatch (H : Compression) (m : Message) (ps : Positions) (s : SaltTape) (tr : Levels) (T : HonestTree H m s tr) (b:ps.card=BATCH) :
    Auth.BatchValid H (Replay.readView (canonical m ps tr s)) (node tr top 0) := by
  let x:=canonical m ps tr s;let v:=Replay.readView x;let xs:=ps.sort (·≤·)
  let marked:=fun u=>xs.any fun i=>atLevel i.val cap==u
  have card:xs.length=128:=(Finset.length_sort ..).trans b
  have low (r : Nat) (hr:r<128) : Auth.lower H v r=node tr cap (Auth.bucket v r):=
    canonicalPath H m ps tr s T r (by rwa [b]) cap (by rw [if_pos b])
  have idAt (r : Nat) (hr:r<xs.length) : v.idx r=xs[r]:=by
    change xs[r]?.getD _=xs[r];rw [List.getElem?_eq_getElem hr];rfl
  have mark_iff (u : Nat) : marked u=true ↔ ∃ r<128,Auth.bucket v r=u := by
    constructor
    · intro a;obtain ⟨i,hi,ok⟩:=List.any_eq_true.mp a
      obtain ⟨r,hr,eq⟩:=List.getElem_of_mem hi
      exact ⟨r,by omega,(congrArg (fun i : Index=>atLevel i.val cap) ((idAt r hr).trans eq)).trans (beq_iff_eq.mp ok)⟩
    · rintro ⟨r,hr,eq⟩
      have en:r<xs.length:=by omega
      exact List.any_eq_true.mpr ⟨xs[r],List.getElem_mem en,beq_iff_eq.mpr ((congrArg (fun i : Index=>atLevel i.val cap) (idAt r en).symm).trans eq)⟩
  have selected (u : Nat) : Auth.select v (Auth.lower H v) u=if marked u then some (node tr cap u) else none := by
    unfold Auth.select
    cases e:(List.range 128).find? (fun r=>Auth.bucket v r==u) with
    | none=>
      have negative:marked u=false:=by
        apply Bool.eq_false_iff.mpr
        intro yes;obtain ⟨r,hr,ok⟩:=(mark_iff u).mp yes
        exact (List.find?_eq_none.mp e r (List.mem_range.mpr hr)) (beq_iff_eq.mpr ok)
      rw [negative];rfl
    | some r=>
      have hr:=List.mem_range.mp (List.mem_of_find?_eq_some e)
      have eq:=beq_iff_eq.mp (List.find?_some (p:=fun r=>Auth.bucket v r==u) e)
      rw [(mark_iff u).mpr ⟨r,hr,eq⟩,Option.map_some,low r hr,eq];rfl
  constructor
  · intro r hr
    rw [selected,(mark_iff _).mpr ⟨r,hr,rfl⟩,low r hr];rfl
  · apply upper_honest H m s tr T _ _ 8 0 (by decide)
    intro p hp
    have sl:v.slot p=slot tr xs p:=by
      change (modeView (decide (ps.card=BATCH)) x).slot p=_
      rw [decide_eq_true b];exact canonicalSlot m ps tr s b p hp
    have par:=T.parent cap (by decide) p hp
    change node tr 13 p=H (join (node tr cap (2*p)) (node tr cap (2*p+1)) 0) at par
    unfold Auth.batchCap Auth.pairAt
    rw [selected,selected,sl]
    change (let l:=if marked (2*p) then some (node tr cap (2*p)) else none
            let r:=if marked (2*p+1) then some (node tr cap (2*p+1)) else none
            let w:=if marked (2*p) || marked (2*p+1) then node tr cap (2*p+(if marked (2*p) && !marked (2*p+1) then 1 else 0)) else node tr 13 p
            if l.isNone && r.isNone then w else H (join (l.getD w) (r.getD w) 0))=_
    cases l:marked (2*p) <;> cases r:marked (2*p+1) <;> simp [par] <;> rfl

theorem canonicalValid (H : Compression) (m : Message) (ps : Positions) (s : SaltTape) :
    let t:=tree H m s
    Replay.wireValid H (canonical m ps t s) := by
  let t:=tree H m s
  let T:=honestTree H m s
  change (if ps.card=BATCH then _ else _)
  by_cases b:ps.card=BATCH
  · rw [if_pos b];exact ⟨(opening_size t s ps).trans (if_pos b),canonicalBatch H m ps s t T b⟩
  · rw [if_neg b]
    refine ⟨((opening_size t s ps).trans (if_neg b)).trans (Nat.mul_comm ..),?_⟩
    intro r hr
    let i:=S4.recordIndex ps r
    have E:=canonicalPath H m ps t s T r hr top (by rw [if_neg b])
    have small:=S16.Open.atBound i ⟨top,by decide⟩
    have zero:atLevel i.val top=0:=by change atLevel i.val top<1 at small;omega
    exact E.trans (congrArg (node t top) zero)

end CommitGolfCandidate.S16.VerifyAuth
