import CommitGolfCandidate.S5Model
import CommitGolfCandidate.Stage3cRowWitness
namespace CommitGolfCandidate.S5
open CommitGolf Chained Chained.Replay
open Late (Digest Block Salt)
inductive Lane | bl | br | t0 | t1 | t2 deriving DecidableEq,Repr
def lane (h i : Nat) : Lane :=
  if h=0 then if i%3=0 then .t0 else if i%3=1 then .t1 else .t2
  else if i%2=0 then .bl else .br

abbrev Peers := Digest × Digest
def payload (d : Lane) (v : Digest) (p : Peers) : Block :=
  match d with
  | .bl => Late.parentBlock v p.1
  | .br => Late.parentBlock p.1 v
  | .t0 => p.2 ++ p.1 ++ v
  | .t1 => p.1 ++ v ++ p.2
  | .t2 => v ++ p.2 ++ p.1

private theorem appendParts {m n : Nat} {a c : BitVec m} {b d : BitVec n} (e : a++b=c++d) : a=c ∧ b=d := by
  constructor
  · simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (fun x : BitVec (m+n)=>x.extractLsb' n m) e
  · simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (fun x : BitVec (m+n)=>x.extractLsb' 0 n) e
theorem slotInjective (d : Lane) (v w : Digest) (a b : Peers) (e : payload d v a=payload d w b) : v=w := by
  cases d
  · exact (appendParts e).2
  · exact (appendParts (appendParts e).1).2
  · exact (appendParts e).2
  · exact (appendParts (appendParts e).1).2
  · exact (appendParts (appendParts e).1).1


private theorem full_collision {t : Trace} {rows : List PublicRow} {H : Compression} {a b : Input}
    (recorded : ∀ r∈rows,Stored t r) (ha : .compression a (H a)∈rows) (hb : .compression b (H b)∈rows)
    (diff : a≠b) (matchOut : H a=H b) : ¬Good canonicalEncoding t := by
  intro good
  obtain ⟨i,ia,oi⟩:=recorded _ ha
  obtain ⟨j,ib,oj⟩:=recorded _ hb
  have eq:=good.outputs (oi.trans (matchOut.trans oj.symm))
  exact diff (ia.symm.trans ((congrArg t.input eq).trans ib))

set_option exponentiation.threshold 800
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
private theorem append_nat {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat=2^n*x.toNat+y.toNat := by
  rw [BitVec.toNat_append,←Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq,Nat.mul_comm]

private abbrev unitClass : Height := ⟨0,by decide⟩

private theorem other_tag (x : Input) (other : ¬∃ sym,pack sym=x) :
    canonicalEncoding.tag x=some (unitClass,0) := by
  classical
  simp only [canonicalEncoding,taggedEncoding,decodeTag,unpack,dif_neg other]
  rfl

private theorem top_word (x y u v : Nat) (hu : u<2^512) (hv : v<2^512)
    (e : 2^512*x+u=2^512*y+v) : x=y := by omega

/-- Even rows have a zero marker lane. An odd row cannot be a tagged start
    (its upper digest is data) or a continuation (its middle digest is nonzero). -/
private theorem salt_class (odd : Bool) (s : Salt) (a b : Digest)
    (ha : a ∉ tagValues) (hb : b ∉ tagValues) :
    canonicalEncoding.tag (Late.finalBlock odd s a b)=some (unitClass,0) := by
  classical
  have na : a.toNat ≠ 0 := by
    intro e
    apply ha
    exact Finset.mem_image.mpr ⟨unitClass,Finset.mem_univ _,BitVec.eq_of_toNat_eq (by rw [e];rfl)⟩
  have nb (h : Height) : b.toNat ≠ firstTag h := by
    intro e
    apply hb
    refine Finset.mem_image.mpr ⟨h,Finset.mem_univ _,BitVec.eq_of_toNat_eq ?_⟩
    rw [BitVec.toNat_ofNat,←e,Nat.mod_eq_of_lt b.isLt]
  have even : (Late.finalBlock false s a b).toNat =
      2^512*(2^64*s.toNat)+(2^256*b.toNat+a.toNat) := by
    change (((s ++ (0:BitVec 64)) ++ b) ++ a).toNat = _
    rw [append_nat,append_nat,append_nat,show (0:BitVec 64).toNat=0 by rfl];ring
  have oddRow : (Late.finalBlock true s a b).toNat =
      2^192*(2^64*(2^256*b.toNat+a.toNat)+0)+s.toNat := by
    change (((b ++ a) ++ (0:BitVec 64)) ++ s).toNat = _
    rw [append_nat,append_nat,append_nat,show (0:BitVec 64).toNat=0 by rfl]
  have aLim:=a.isLt
  have bLim:=b.isLt
  have sLim:=s.isLt
  have low : 2^256*b.toNat+a.toNat<2^512:=by omega
  by_cases code : ∃ sym,pack sym=Late.finalBlock odd s a b
  · obtain ⟨sym,eq⟩:=code
    have num:=congrArg BitVec.toNat eq
    rw [pack_value] at num
    rcases sym with ⟨h,key⟩|⟨h,j,v⟩
    · have keyLim:=key.isLt
      have hh:=h.isLt
      rw [symbolCode] at num
      have hz : h=unitClass := by
        cases odd
        · have ar:=top_word _ _ _ _ keyLim low (num.trans even)
          apply Fin.ext
          change h.val=0
          unfold firstTag at ar
          split at ar <;> omega
        · have ar:=num.trans oddRow; clear num
          exact False.elim (nb h (by omega))
      rw [←eq,hz]
      exact canonicalEncoding.first_tag unitClass key
    · have hv:=v.isLt
      have hh:=h.isLt
      have hj:=j.isLt
      rw [symbolCode,nextTag] at num
      cases odd
      · have ar:=top_word _ _ _ _ (hv.trans (by decide : 2^256<2^512)) low (num.trans even)
        omega
      · have ar:=num.trans oddRow; clear num; omega
  · exact other_tag _ code

private def finalRow (H : Compression) (odd : Bool) (s : Salt) (v : Entry) :=
  Late.finalBlock odd s (H (Late.middleBlock v (H (Late.firstBlock v)))) (H (Late.lastBlock v))

/-- The salt call is one actual recorded compression, hence one completion. -/
private theorem salt_completion {t : Trace} {rows : List PublicRow} (H : Compression)
    (odd : Bool) (s : Salt) (v : Entry) (good : Good canonicalEncoding t)
    (stored : ∀ r∈rows,Stored t r) (seen : rowReads rows H (Late.inputs H odd s v)) :
    Completed canonicalEncoding calls t (unitClass,finalRow H odd s v) ∧
    finalOutput canonicalEncoding calls t (unitClass,finalRow H odd s v)=Late.leaf H odd s v := by
  obtain ⟨i,ei,oi⟩:=stored _ (seen (finalRow H odd s v)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  obtain ⟨j,_,oj⟩:=stored _ (seen (Late.middleBlock v (H (Late.firstBlock v)))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  obtain ⟨k,_,ok⟩:=stored _ (seen (Late.lastBlock v)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  let e : Evaluation canonicalEncoding calls t := {
    height:=unitClass, seed:=finalRow H odd s v
    classified:=salt_class odd s _ _ (oj ▸ good.data j) (ok ▸ good.data k)
    positive:=by decide, bounded:=by decide, row:=fun _=>i, first:=ei
    next:=by intro l hl;change l+1<1 at hl;omega }
  exact ⟨⟨e,rfl⟩,(finalOutput_of_evaluation e).trans oi⟩

private theorem low_congr (x y : Output) (h : pad30 x=pad30 y) :
    lowBits (width unitClass) x=lowBits (width unitClass) y := by
  change lowBits 238 x=lowBits 238 y
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i<240:=by omega
  have e:=congrArg (fun z : Output=>z.getLsbD i) h
  simpa only [pad30,prefix30,lowBits,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',
    hi,hi',decide_true,Bool.true_and,ite_true,Nat.zero_add] using e

theorem mixed_witness (H : Compression) (rows : List PublicRow) (i : Index) (a b : Salt) (v w : Entry) (ne : v≠w)
    (p q : Peers) (xs ys : List LayerStep)
    (shape : xs.map (fun s=>(s.height,s.right))=ys.map (fun s=>(s.height,s.right)))
    (lv : rowReads rows H (Late.inputs H (i.val.testBit 0) a v))
    (rv : rowReads rows H (Late.inputs H (i.val.testBit 0) b w)) :
    let leafA:=S5.kept H (i.val.testBit 0) a v
    let leafB:=S5.kept H (i.val.testBit 0) b w
    let x:=payload (lane 0 i.val) leafA p
    let y:=payload (lane 0 i.val) leafB q
    .compression x (H x)∈rows → .compression y (H y)∈rows →
    rowPath rows H (H x) xs → rowPath rows H (H y) ys →
    walk H (H x) xs=walk H (H y) ys → Witness rows := by
  dsimp only
  intro hx hy px py root t stored
  by_cases leaves : S5.kept H (i.val.testBit 0) a v=S5.kept H (i.val.testBit 0) b w
  · by_cases good : Good canonicalEncoding t
    · let odd:=i.val.testBit 0
      by_cases eq : finalRow H odd a v=finalRow H odd b w
      · have full : Late.leaf H odd a v=Late.leaf H odd b w:=congrArg H eq
        obtain ⟨x,hx',y,hy',distinct,hit⟩:=Late.leaf_collision H _ a b v w ne full
        exact Or.inr (full_collision stored (lv _ hx') (rv _ hy') distinct hit)
      · obtain ⟨ca,ea⟩:=salt_completion H odd a v good stored lv
        obtain ⟨cb,eb⟩:=salt_completion H odd b w good stored rv
        left
        refine ⟨unitClass,_,_,eq,ca,cb,?_⟩
        rw [ea,eb]
        exact low_congr _ _ leaves
    · exact Or.inr good
  · by_cases bottom : H (payload (lane 0 i.val) (S5.kept H (i.val.testBit 0) a v) p)=
                      H (payload (lane 0 i.val) (S5.kept H (i.val.testBit 0) b w) q)
    · exact Or.inr (full_collision stored hx hy (fun eq=>leaves (slotInjective _ _ _ _ _ eq)) bottom)
    · exact Or.inl (walk_collision t H _ _ xs ys shape (path_stored t rows H _ _ stored px)
        (path_stored t rows H _ _ stored py) bottom root)
end CommitGolfCandidate.S5
