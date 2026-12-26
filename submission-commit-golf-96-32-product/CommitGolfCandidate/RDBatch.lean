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
  · exact (rawSibling after i h n bh z).trans (f.sibling i hi h n (by omega) (by omega) (List.mem_range.mp hn))

theorem batchBytes {o m r after ps} (f : BatchReads o m r after ps)
    (batch:ps.card=BATCH) : S5.opening (S10.rawTree after) (S10.rawSalts after) ps=S5.opening (tree o m r) (R4.pairSalts r) ps := by
  let xs:=ps.sort (·≤·)
  have records : xs.flatMap (fun i=>S5.record (S10.rawTree after) (S10.rawSalts after) i true)=xs.flatMap (fun i=>S5.record (tree o m r) (R4.pairSalts r) i true):=by
    apply List.flatMap_congr;intro i hi;exact batchRecordEq f i (by simpa only [xs,Finset.mem_sort] using hi)
  have cap : (List.range 171).map (S5.slot (S10.rawTree after) xs)=(List.range 171).map (S5.slot (tree o m r) xs):=by
    apply List.map_congr_left;intro j hj;exact capEq f xs j (List.mem_range.mp hj)
  unfold S5.opening;dsimp only;rw [if_pos batch,if_pos batch,records,cap]

theorem levelsHead (H : Compression) (n : Nat) (ns : List Digest) : (S5Hiding.levels H n ns)[0]?=some ns := by
  cases n <;> rfl

theorem replyBound (h : Chained.Height) (v : Chained.Output) : (Chained.storeReply h v).toNat<2^(Chained.wireWidth h) := by
  unfold Chained.storeReply;rw [BitVec.toNat_ofNat]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by positivity))

theorem levelsMasked (H : Compression) : ∀ n (ns : List Digest) k L,n≤24 → (S5Hiding.levels H n ns)[k+1]?=some L →
    1≤24-n+k → ∀ x∈L,x.toNat<2^(S5.bits (24-n+k+1)) := by
  intro n
  induction n with
  | zero=>intro ns k L _ h;simp [S5Hiding.levels] at h
  | succ n ih=>
    intro ns k L hn h pos x hx
    change (S5Hiding.levels H n (S5Hiding.parents H (23-n) ns))[k]?=some L at h
    cases k with
    | zero=>
      rw [levelsHead] at h;cases h
      simp only [S5Hiding.parents,List.mem_map] at hx
      obtain ⟨j,_,rfl⟩:=hx
      have nz : 23-n≠0:=by omega
      have e : S5.parentM (M:=Id) H (23-n) ns j=Chained.storeReply (S5.height (23-n))
          (S5.chainM (M:=Id) H (S5.height (23-n)) ((ns[S4.radix (23-n)*j+1]?.getD 0)++(ns[S4.radix (23-n)*j]?.getD 0))
            (Chained.calls (S5.height (23-n))-1)):=by
        simp only [S5.parentM,nz,ite_false];rfl
      rw [e,show 24-(n+1)+0+1=(23-n)+1 by omega];exact replyBound _ _
    | succ k=>
      have:=ih _ k L (by omega) h (by omega) x hx
      rwa [show 24-(n+1)+(k+1)+1=24-n+k+1 by omega]

theorem treeMasked (H : Compression) (m : Message) (s : SaltTape) (d j : Nat) (hd : 2≤d) :
    (node (S5Hiding.tree H m s) d j).toNat<2^(S5.bits d) := by
  unfold node S5Hiding.tree
  cases e:(S5Hiding.levels H 24 (LateHiding.leafLayer H m s))[d]? with
  | none=>simp only [Option.getD_none,List.getElem?_nil];positivity
  | some L=>
    simp only [Option.getD_some]
    cases g:L[j]? with
    | none=>simp only [Option.getD_none,BitVec.toNat_zero];positivity
    | some x=>
      simp only [Option.getD_some]
      have:=levelsMasked H 24 _ (d-1) L le_rfl (by rw [show d-1+1=d by omega];exact e) (by omega) x (List.mem_of_getElem? g)
      rwa [show 24-24+(d-1)+1=d by omega] at this

theorem treeDef (o : Oracle) (m : Message) (r : Tape) : tree o m r=S5Hiding.tree o.compression m (R4.pairSalts r) := by
  show RungC.tree o m r=_;with_unfolding_all rfl

theorem testFalse {w x k : Nat} (h : x<2^w) (hk : w≤k) : x.testBit k=false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hk))

theorem realMasked (o : Oracle) (m : Message) (r : Tape) (i : Index) (q : Nat) (bq : q<17) (k : Nat) (hk : S10.widthAt q≤k) :
    (S10.bitValue (tree o m r) (R4.pairSalts r) i q).testBit k=false := by
  unfold S10.bitValue;rw [treeDef]
  by_cases z:q=0
  · subst q;rw [if_pos rfl];exact testFalse (R4.pairSalts r i).isLt hk
  rw [if_neg z]
  by_cases low:q<4
  · have w : S10.widthAt q=256:=by
      have : q=1 ∨ q=2 ∨ q=3:=by omega
      rcases this with h|h|h <;> subst h <;> decide
    exact testFalse (BitVec.isLt _) (by omega)
  · have:=treeMasked o.compression m (R4.pairSalts r) (q-2) (S10.peerIndex i q) (by omega)
    exact testFalse this (by unfold S10.widthAt at hk;rwa [if_neg z] at hk)

theorem recordMem (ps : Positions) (batch : ps.card=BATCH) (r : Nat) (br : r<128) : S10.recordIndex ps r∈ps := by
  unfold S10.recordIndex
  have len : (ps.sort (·≤·)).length=128:=by rw [Finset.length_sort];exact batch
  rw [List.getElem?_eq_getElem (by omega),Option.getD_some]
  exact (Finset.mem_sort _).mp (List.getElem_mem _)

theorem rawMasked {o m r after ps} (f : BatchReads o m r after ps) (batch : ps.card=BATCH) :
    S10.Masked (S10.rawTree after) (S10.rawSalts after) ps := by
  intro n bn q bq k hk
  have same:=batchRecordEq f _ (recordMem ps batch n bn)
  rw [←S10.fullRecord,←S10.fullRecord] at same
  have part:=congrArg (fun l : List S5.Field=>l[q]?) same
  simp only [S10.recordPrefix,List.getElem?_map,List.getElem?_range bq,Option.map_some,Option.some.injEq] at part
  have v:=congrArg Prod.snd part
  simp only [S10.partField] at v
  rw [v];exact realMasked o m r _ q bq k hk

theorem rawCapMasked {o m r after ps} (f : BatchReads o m r after ps) : S10.CapMasked (S10.rawTree after) ps := by
  intro p bp k hk
  rw [capEq f _ p bp,treeDef]
  unfold S5.slot;dsimp only
  split
  · exact testFalse (treeMasked _ _ _ 15 _ (by decide)) (by rw [show S5.bits 15=231 by decide];exact hk)
  · exact testFalse (treeMasked _ _ _ 16 _ (by decide)) (by rw [show S5.bits 16=231 by decide];exact hk)
end CommitGolfCandidate.RungD
