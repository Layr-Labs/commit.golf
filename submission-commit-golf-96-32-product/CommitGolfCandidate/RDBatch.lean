import CommitGolfCandidate.RDReads
import CommitGolfCandidate.RungCRawTree
set_option Elab.async false
set_option maxRecDepth 5000
namespace CommitGolfCandidate.RungD
open CommitGolf
open Late (Levels SaltTape Digest slice node)
open RungA (Rebuilt)
open S4 (radix nodeIndex childPos rowCount)
attribute [local irreducible] S10.rawTree RungC.tree
private theorem rawSibling (td : Late.Trapdoor) (i : Index) (h n : Nat) (bh:h<15) (hz:h≠0) :
    S4.sibling (S10.rawTree td) i.val h n=slice td (S4.Open.siblingAddress i h n) 32 := by
  let p:=nodeIndex i (h+1)
  let k:=(childPos i h+n+1)%radix h
  have bk:k<radix h:=Nat.mod_lt _ (by unfold radix;split <;> decide)
  have bp:p<rowCount h:=by rw [S4.row_width ⟨h,by omega⟩];exact S4.indexInside i _
  have valid : radix h*p+k<radix h*rowCount h:=by
    calc
      _ < radix h*(p+1) := by rw [Nat.mul_succ];omega
      _ ≤ _ := Nat.mul_le_mul_left _ bp
  have a:=(S10.rawStorage td).nodes h (by omega) (radix h*p+k) valid
  change node (S10.rawTree td) h (radix h*p+k)=slice td (Late.unusedSlotAddr h p k) 32
  rw [S10.storeAddr,if_neg hz] at a
  rw [←a,S10.nodeRow h p k bk]
  unfold Late.unusedSlotAddr Late.rowAddress Late.levelOffset S10.rowAddress
  rw [Nat.min_eq_left (by omega : h≤24)];rfl

private theorem rawLeaf (td : Late.Trapdoor) (i : Index) (n : Nat) :
    S4.sibling (S10.rawTree td) i.val 0 n=slice td (cache (3*(i.val/3)+(i.val%3+n+1)%3)) 32 := by
  let p:=nodeIndex i 1
  let k:=(childPos i 0+n+1)%radix 0
  have bk:k<3:=Nat.mod_lt _ (by decide)
  have hi:=i.isLt;change i.val<16777216 at hi
  have valid : radix 0*p+k<radix 0*rowCount 0:=by
    have bp:p<rowCount 0:=by rw [S4.row_width ⟨0,by omega⟩];exact S4.indexInside i _
    change 3*p+k<3*rowCount 0;omega
  have a:=(S10.rawStorage td).nodes 0 (by omega) (radix 0*p+k) valid
  change node (S10.rawTree td) 0 (radix 0*p+k)=_
  rw [←a]
  apply congrArg (fun x=>slice td x 32)
  simp only [S10.storeAddr,ite_true,S10.leafAddr,cache,triple,Late.rowBase,S10.rowBase,k,p,radix,nodeIndex,childPos,S4.span,ite_true]
  omega

private theorem rawCap {o m r after ps} (f : BatchReads o m r after ps)
    (h j : Nat) (lev:h=15 ∨ h=16) (real:j<Late.levelCount h) :
    node (S10.rawTree after) h j=node (tree o m r) h j := by
  have limit : j<radix h*rowCount h:=by
    rcases lev with rfl|rfl
    · exact real
    · exact Nat.lt_of_lt_of_le real (by decide : Late.levelCount 16≤radix 16*rowCount 16)
  have a:=(S10.rawStorage after).nodes h (by omega) j limit
  have physical : S4.nodeAddr h j=Late.nodeAddress h j:=by rcases lev with rfl|rfl <;> rfl
  rw [S10.storeAddr,if_neg (by rcases lev with rfl|rfl <;> decide)] at a
  rw [←a,physical]
  exact f.cap h j lev real

private theorem capEq {o m r after ps} (f : BatchReads o m r after ps)
    (xs : List Index) (j : Nat) (bj:j<171) : S5.slot (S10.rawTree after) xs j=S5.slot (tree o m r) xs j := by
  unfold S5.slot;dsimp only
  split
  · split
    · rw [rawCap f 15 _ (Or.inl rfl) (show 2*j+1<342 by omega)]
    · rw [rawCap f 15 _ (Or.inl rfl) (show 2*j+0<342 by omega)]
  · rw [rawCap f 16 _ (Or.inr rfl) bj]

private theorem batchRecordEq {o m r after ps} (f : BatchReads o m r after ps) (i : Index) (hi : i∈ps) :
    S5.record (S10.rawTree after) (S10.rawSalts after) i true=S5.record (tree o m r) (R4.pairSalts r) i true := by
  have salt : S10.rawSalts after i=R4.pairSalts r i:=by change Late.slice after (Late.sharedSaltAddr i) 24=_;exact f.salts i
  unfold S5.record;rw [salt]
  apply congrArg (List.cons _)
  apply List.flatMap_congr;intro h mem
  have bh:h<15:=List.mem_range.mp mem
  apply List.map_congr_left;intro n hn
  apply congrArg (fun v : Digest=>(if true then S5.bits h else 256,v.toNat))
  by_cases z:h=0
  · subst h
    have hi':=i.isLt;change i.val<16777216 at hi'
    change S4.sibling (S10.rawTree after) i.val 0 n=_
    rw [rawLeaf,f.leaves _ (by change _<16777218;omega)]
    change _=node (tree o m r) 0 (radix 0*nodeIndex i.val 1+(childPos i.val 0+n+1)%radix 0)
    congr 1;simp only [radix,nodeIndex,childPos,S4.span,ite_true];omega
  · exact (rawSibling after i h n bh z).trans (f.sibling i hi h n (by omega) (by omega))

theorem batchBytes {o m r after ps} (f : BatchReads o m r after ps)
    (batch:ps.card=BATCH) : S5.opening (S10.rawTree after) (S10.rawSalts after) ps=S5.opening (tree o m r) (R4.pairSalts r) ps := by
  let xs:=ps.sort (·≤·)
  have records : xs.flatMap (fun i=>S5.record (S10.rawTree after) (S10.rawSalts after) i true)=xs.flatMap (fun i=>S5.record (tree o m r) (R4.pairSalts r) i true):=by
    apply List.flatMap_congr;intro i hi;exact batchRecordEq f i (by simpa only [xs,Finset.mem_sort] using hi)
  have cap : (List.range 171).map (S5.slot (S10.rawTree after) xs)=(List.range 171).map (S5.slot (tree o m r) xs):=by
    apply List.map_congr_left;intro j hj;exact capEq f xs j (List.mem_range.mp hj)
  unfold S5.opening;dsimp only;rw [if_pos batch,if_pos batch,records,cap]
end CommitGolfCandidate.RungD
