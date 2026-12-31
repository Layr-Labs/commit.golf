import CommitGolfCandidate.RDStateBase
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 450000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
attribute [local irreducible] readBuffer Late.treeNode
private theorem stripeFits (i : Nat) (b:i<16777218) : stripe (i/96+1)≤2^64 := by
  have q:i/96+1≤174764:=by omega
  have m:=Nat.mul_le_mul_left 8832 q
  exact (Nat.add_le_add_left m Late.rowBase).trans (by decide)
theorem fiveNode (t k : Nat) (bk:k<2) : Late.nodeAddress 5 (2*t+k)=fiveRow t+32*k := by
  have e:Late.levelOffset 5=1040187648:=rfl
  simp only [Late.nodeAddress,Late.gapOffset,e,fiveRow];split <;> omega
theorem fiveApart (t j : Nat) (ne:j/2≠t) : Apart (Late.nodeAddress 5 j) 32 (fiveRow t) 64 := by
  have e:Late.levelOffset 5=1040187648:=rfl
  simp only [Apart,Late.nodeAddress,Late.gapOffset,e,fiveRow];split <;> omega
theorem rootLow (t : Nat) : 5351936320≤root t := by
  have e6:Late.levelOffset 6=1056964896:=rfl
  show 5351936320≤4294971424+Late.levelOffset 6+(if 6=0 then 32*t else Late.gapOffset t)
  rw [e6,if_neg (by decide)];omega
theorem finishGroup {o m r t s u} (bt:t≤174762)
    (st:State o m r t s) (kept:Kept t s u)
    (facts:Known o.compression (inputs o m r t) t u (finalFacts (inputs o m r t).count (t%126%84))) :
    State o m r (t+1) u := by
  let d:=inputs o m r t
  have rootValid:t<Late.levelCount 6:=by change t<174763;omega
  have rb:5351936320≤root t ∧ root t+32≤5360324992:=by
    change 5351936320≤5351936320+(96*(t/2)+32*(t%2)) ∧ 5351936320+(96*(t/2)+32*(t%2))+32≤5360324992;omega
  have keptRow (i a n : Nat) (bound:i<LENGTH+2) (outside:i/96≠t)
      (lo:stripe (i/96)≤a) (hi:a+n≤stripe (i/96+1)) : readBuffer u a n=readBuffer s a n := by
    have sep:=otherStripe lo hi outside
    change i<16777218 at bound
    have fit:=hi.trans (stripeFits i bound)
    unfold stripe Late.rowBase at lo hi
    have l:4096≤a:=by clear * - lo;omega
    have after:root t+32≤a:=by clear * - lo rb;omega
    exact kept a n fit l sep (Or.inr after) (Or.inr (by unfold fiveRow;clear * - lo bt;omega))
  have keptMsg (a : Nat) (lo:4096≤a) (hi:a+96≤4294971392) : readBuffer u a 96=readBuffer s a 96 :=
    kept a 96 (by omega) lo (Or.inl (by unfold stripe Late.rowBase;omega)) (Or.inl (by omega)) (Or.inl (by unfold fiveRow;omega))
  have present (j : Nat) (b:j<96) (v:96*t+j<LENGTH) : j∈leavesOf d.count := by
    apply List.mem_range.mpr;change j<min 96 (LENGTH-96*t);omega
  have found (j : Nat) (mem:j∈leavesOf d.count) :
      readBuffer u (cache (96*t+j)) 32=localNode o.compression d 0 j ∧
      readBuffer u (Late.sharedSaltAddr (96*t+j)) 24=d.salt j := by
    change Known o.compression d t u (finalFacts d.count (t%126%84)) at facts
    have field (f : Fact) (e:f∈[Fact.mk ⟨.rows,rowSlot j⟩ (.node 0 j),⟨⟨.rows,saltSlot j⟩,.salt j⟩]) :
        f.trueAt o.compression d t u :=
      facts f (by apply List.mem_append_left;apply List.mem_append_right;apply List.mem_append_left;apply List.mem_append_right;exact List.mem_flatMap.mpr ⟨j,mem,e⟩)
    rw [←rowAt,←saltAt]
    exact ⟨field ⟨⟨.rows,rowSlot j⟩,.node 0 j⟩ (List.mem_cons_self ..),
      field ⟨⟨.rows,saltSlot j⟩,.salt j⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
  have drop (i : Nat) (valid:i/96=t) : 96*t ≤ i ∧ i-96*t<96 := by omega
  constructor
  · intro i;have hi:i.val<16777216:=i.isLt
    exact ⟨(keptMsg (4096+256*i.val+64) (by omega) (by omega)).trans (st.message i).1,
      (keptMsg (4096+256*i.val+160) (by omega) (by omega)).trans (st.message i).2⟩
  · intro i;by_cases eq:i.val/96=t
    · obtain ⟨a,c⟩:=drop i.val eq
      let j:=i.val-96*t
      have v:96*t+j=i.val:=by dsimp [j];omega
      have val:96*t+j<LENGTH:=v ▸ i.isLt
      have got:=(found j (present j c val)).2
      have pos:position t j=i:=Fin.ext ((Nat.mod_eq_of_lt val).trans v)
      rw [v] at got
      exact got.trans (congrArg (pairSalts r) pos)
    · have z:=saltRange i.val
      exact (keptRow _ _ _ (by have:=i.isLt;omega) eq z.1 z.2).trans (st.salts i)
  · intro i lo
    have z:=padRange i.val
    exact (keptRow _ _ _ (by have:=i.isLt;omega) (by omega) z.1 z.2).trans (st.pad i (by omega))
  · intro j l b a ha
    have lo : 4096 ≤ stripe j+a := by unfold stripe Late.rowBase; omega
    have fit : stripe j+a+32 ≤ 2^64 := by unfold stripe Late.rowBase; omega
    refine (kept _ _ fit lo (Or.inr ?_) (Or.inr ?_) (Or.inr ?_)).trans (st.fresh j (by omega) b a ha)
    · unfold stripe; omega
    · unfold stripe Late.rowBase; omega
    · unfold stripe Late.rowBase fiveRow; omega
  · intro h lo hi
    have m:h∈([2,3,4,5,6]:List Nat):=by simp;omega
    have fact:=facts ⟨⟨.mem,128*h+64⟩,.zero32⟩ (by apply List.mem_append_left;apply List.mem_append_right;apply List.mem_append_left;apply List.mem_append_left;exact List.mem_map.mpr ⟨h,m,rfl⟩)
    change readBuffer u (0+(128*h+64)) 32=(0 : BitVec 256) at fact
    rw [Nat.zero_add] at fact;exact fact
  · intro i bound proc
    by_cases eq:i/96=t
    · obtain ⟨a,c⟩:=drop i eq
      let j:=i-96*t
      have v:96*t+j=i:=by dsimp [j];omega
      by_cases real:i<LENGTH
      · have hit:=(found j (present j c (v ▸ real))).1
        have value:=local_ref o m r t 0 j (by decide) (by change j<96;omega)
        change localNode o.compression d 0 j=model o m r 0 (96*t+j) at value
        rw [←v];exact hit.trans value
      · change i<16777218 at bound
        change ¬i<16777216 at real
        have tx:t=174762:=by omega
        rw [tx] at facts
        have absent:=Late.missing_node o.compression (RungA.leafAt o m r) 0 i (by change 16777216 ≤ i;omega)
        rw [show model o m r 0 i=0 from absent]
        have slot (x : Nat) (e:x=64 ∨ x=65): readBuffer u (cache (96*174762+x)) 32=0 := by
          rw [←rowAt]
          exact facts ⟨⟨.rows,rowSlot x⟩,.zero32⟩ (by apply List.mem_append_left;apply List.mem_append_right;apply List.mem_append_right;change _∈[_,_];rcases e with rfl|rfl <;> simp)
        rcases (show i=16777216 ∨ i=16777217 by omega) with rfl|rfl
        · exact slot 64 (Or.inl rfl)
        · exact slot 65 (Or.inr rfl)
    · have z:=cacheRange i
      exact (keptRow _ _ _ bound eq z.1 z.2).trans (st.leaves i bound (by omega))
  · intro j bj
    by_cases e:j=t
    · subst j
      have got:=facts (Fact.mk ⟨.roots,rootSlot (t%126%84)⟩ (.node 6 0)) (by simp [finalFacts])
      change readBuffer u ((Addr.mk .roots (rootSlot (t%126%84))).atTile t) 32=localNode o.compression d 6 0 at got
      rw [rootAt] at got
      have val:=local_ref o m r t 6 0 (by decide) (by decide)
      change localNode o.compression d 6 0=model o m r 6 (1*t+0) at val
      simp only [Nat.one_mul,Nat.add_zero] at val
      exact got.trans val
    · have bj':j<t:=by omega
      have b:=RungA.Upper.bounds 6 j (by decide) (by decide) (bj'.trans rootValid)
      change 5301604576≤root j ∧ root j+32≤5368714368 at b
      have dis:Apart (root j) 32 (root t) 32:=by
        change 5351936320+(96*(j/2)+32*(j%2))+32≤5351936320+(96*(t/2)+32*(t%2)) ∨ _;left;omega
      exact (kept _ _ (by omega) (by omega) (Or.inl (by unfold stripe Late.rowBase;omega)) dis (Or.inr (by have:=rootLow j;unfold fiveRow;omega))).trans (st.roots j bj')
  · intro j bj lj
    by_cases e:j/2=t
    · have k2:j%2<2:=Nat.mod_lt _ (by decide)
      have jx:j=2*t+j%2:=by omega
      have val:=local_ref o m r t 5 (j%2) (by decide) (by change j%2<2;omega)
      change localNode o.compression d 5 (j%2)=model o m r 5 (2*t+j%2) at val
      rw [jx,fiveNode t _ k2,←val]
      rcases (show j%2=0 ∨ j%2=1 by omega) with z|z <;> rw [z]
      · have got:=facts (Fact.mk ⟨.l5,0⟩ (.node 5 0)) (by simp [finalFacts,fiveFacts])
        change readBuffer u ((Addr.mk .l5 0).atTile t) 32=_ at got
        rw [fiveRowAt] at got;exact (congrArg (fun a=>readBuffer u a 32) (by unfold fiveRow;have e:Late.levelOffset 5=1040187648:=rfl;simp only [Late.rowAddress,e];try omega)).trans got
      · have got:=facts (Fact.mk ⟨.l5,32⟩ (.node 5 1)) (by simp [finalFacts,fiveFacts])
        change readBuffer u ((Addr.mk .l5 32).atTile t) 32=_ at got
        rw [fiveRowAt] at got;exact (congrArg (fun a=>readBuffer u a 32) (by unfold fiveRow;have e:Late.levelOffset 5=1040187648:=rfl;simp only [Late.rowAddress,e];try omega)).trans got
    · have bj':j<2*t:=by omega
      have lj':j<349526:=lj
      have lo5:=fiveNode (j/2) (j%2) (Nat.mod_lt _ (by decide))
      rw [show 2*(j/2)+j%2=j by omega] at lo5
      unfold fiveRow at lo5
      have rl:=rootLow t
      exact (kept _ _ (by rw [lo5];omega) (by rw [lo5];omega) (Or.inl (by rw [lo5];unfold stripe Late.rowBase;omega))
        (Or.inl (by rw [lo5];omega)) (fiveApart t j e)).trans (st.fives j bj' lj)
  · intro h lh j hj
    have b:=Late.nodeEnd h j (by omega) hj
    have lim:=Late.levelOffset_mono (a:=h+1) (b:=5) (by omega)
    change Late.levelOffset (h+1)≤1040187648 at lim
    have start : 4096≤Late.nodeAddress h j:=by unfold Late.nodeAddress;omega
    exact (kept _ _ (by omega) start (Or.inl (by unfold stripe Late.rowBase;omega)) (Or.inl (by have:=rootLow t;omega)) (Or.inl (by unfold fiveRow;omega))).trans (st.omitted h lh j hj)
  · intro h p z pad
    have hi:=Late.padValid _ _ _ pad
    change _≤5905584160 at hi
    have start : 4096≤Late.unusedSlotAddr h p z:=by unfold Late.unusedSlotAddr Late.rowAddress;omega
    have p0:=Late.node_pad 5 (2*t+0) h p z (by decide) (by change 2*t+0<349526;omega) pad
    have p1:=Late.node_pad 5 (2*t+1) h p z (by decide) (by change 2*t+1<349526;omega) pad
    rw [fiveNode t 0 (by decide)] at p0;rw [fiveNode t 1 (by decide)] at p1
    exact (kept _ _ (by omega) start (Or.inl (by unfold stripe Late.rowBase;omega))
      (Late.node_pad 6 t h p z (by decide) rootValid pad).symm (by unfold Apart;omega)).trans (st.gaps h p z pad)
  · intro a n lo hi
    exact (kept _ _ (by omega) (by omega) (Or.inl (by unfold stripe Late.rowBase;omega)) (Or.inr (by omega)) (Or.inr (by unfold fiveRow;omega))).trans (st.blank _ _ lo hi)
  · intro a n lo hi
    exact (kept a n (by omega) (by omega) (Or.inr (by unfold stripe Late.rowBase;omega))
      (Or.inr (by omega)) (Or.inr (by unfold fiveRow;omega))).trans (st.pristine a n lo hi)
end CommitGolfCandidate.RungD.Tile
