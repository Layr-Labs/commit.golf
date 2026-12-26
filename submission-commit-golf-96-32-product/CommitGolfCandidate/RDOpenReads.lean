import CommitGolfCandidate.RDOpenCover
import CommitGolfCandidate.RungAUpper
set_option Elab.async false
set_option maxHeartbeats 700000
namespace CommitGolfCandidate.RungD.Opener
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open RungA (tdAddress savedTD savedSlice)
open Late (Trapdoor nodeAddress rowAddress levelCount unusedSlotAddr Digest slice node)
open S4 (radix nodeIndex childPos)
open S4.Machine (W byte indexBase)
open S4.Open (indices initial)
attribute [local irreducible] List.finRange S5Hiding.tree readBuffer
private theorem readOne (s : MachineState) (a : Nat) : readBuffer s a 1=byte s a := by
  exact (show (readBuffer s a 1).extractLsb' (8*0) 8=readBuffer s a 1 from BitVec.extractLsb'_eq_self).symm.trans (read_buffer_byte s a 1 0 (by decide))

private theorem outsideInitial (a : Nat) (ba:a<2^36) (notTD : a<tdAddress ∨ indexBase≤a) (x y : Trapdoor) (ps : Positions) :
    byte (initial x ps) a=byte (initial y ps) a := by
  rw [show byte (initial x ps) a=inputByte Late.submission .opening (x,ps) a from initial_input_byte _ _ _ _ (by omega),
    show byte (initial y ps) a=inputByte Late.submission .opening (y,ps) a from initial_input_byte _ _ _ _ (by omega)]
  let k:=positionsBuffer indexBase ps
  have skip (t : Trapdoor) : ¬((fixedBuffer tdAddress t).address≤a ∧ a<(fixedBuffer tdAddress t).address+(fixedBuffer tdAddress t).length):=by
    change ¬(tdAddress ≤ a ∧ a<tdAddress+3355443200);unfold tdAddress indexBase at *;omega
  unfold inputByte
  change (match ([fixedBuffer tdAddress x,k].find? _) with | some b=>b.byteAt (a-b.address) | none=>_) =
    (match ([fixedBuffer tdAddress y,k].find? _) with | some b=>b.byteAt (a-b.address) | none=>_)
  simp only [List.find?_cons,skip,decide_false,Bool.false_eq_true,ite_false]

theorem savedBytes {o td ps s C} (view : View o td ps C s) (a : Nat) (bound:a<2^36) :
    byte s a=byte (initial (savedTD s) ps) a := by
  by_cases included : tdAddress ≤ a ∧ a < indexBase
  · have lim : a+1 ≤ indexBase:=by omega
    exact (readOne s a).symm.trans ((savedSlice s a 1 included.1 lim).symm.trans
      ((S4.Open.fixed_in (savedTD s) ps a 1 included.1 lim).symm.trans (readOne _ a)))
  · have out : a<tdAddress ∨ indexBase≤a:=by omega
    apply (view.frame a bound ?_).trans (outsideInitial _ bound out td _ ps)
    intro h j sel
    obtain ⟨bh,bj⟩:=view.valid _ _ sel
    have upper:=(bounds bh bj).2
    have lower : tdAddress≤nodeAddress h j:=by unfold nodeAddress tdAddress;omega
    unfold indexBase at out;omega

private theorem siblingGroup (i : Index) (h k : Nat) (lh:h<5) (bk:k<radix h) :
    i.val/48=(radix h*nodeIndex i.val (h+1)+k)/halfSize h := by
  interval_cases h <;> simp [halfSize,radix,nodeIndex,S4.span] at * <;> omega


private theorem siblingNeeded (i : Index) (h n : Nat) (nz : h ≠ 0) (hn : n < radix h - 1) :
    needed i h (radix h * nodeIndex i.val (h+1) + (childPos i.val h+n+1)%radix h) := by
  right;right
  obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero nz
  have next : nodeIndex i.val (d+1+1) = nodeIndex i.val (d+1) / 2 := by
    simp only [nodeIndex,S4.span,pow_succ,Nat.div_div_eq_div_mul,Nat.mul_assoc]
  simp only [childPos, next, radix, if_neg nz] at hn ⊢
  omega

theorem reads {o td ps s m r C} (v:View o td ps C s) (sub:∀ h j,full (indices ps) h j → C h j) (f:Cached 5 o m r td) :
    Reads o m r (savedTD s) ps := by
  have kept (a n : Nat) (lo:5335159072≤a) (hi:a+n ≤ indexBase) :
      slice (savedTD s) a n=slice td a n :=
    (savedSlice s _ _ (by unfold tdAddress;omega) hi).trans (v.afterLow _ _ lo hi)
  have stored (h j : Nat) (low:5≤h) (high:h≤24) (bj:j<levelCount h) :
      slice (savedTD s) (nodeAddress h j) 32=node (tree o m r) h j := by
    have b:=RungA.Upper.bounds h j (by omega) high bj
    have start:=Late.levelOffset_mono (a:=5) (b:=h) low
    change 1040187648≤Late.levelOffset h at start
    exact (kept _ _ (by unfold nodeAddress;omega) (b.2.trans (by decide))).trans (f.stored h low high j bj)
  refine ⟨?_,?_,fun h j e b=>stored h j (by omega) (by omega) b⟩
  · intro i;have b:i.val<16777216:=i.isLt
    exact (kept _ _ (by unfold Late.sharedSaltAddr Late.rowBase;omega) (by unfold Late.sharedSaltAddr Late.rowBase indexBase;omega)).trans (f.salts i)
  · intro i mem h n bh hn
    let p:=nodeIndex i.val (h+1)
    let k:=(childPos i.val h+n+1)%radix h
    let j:=radix h*p+k
    have hk:k<radix h:=Nat.mod_lt _ (by unfold radix;split <;> decide)
    have eqv:nodeAddress h j=unusedSlotAddr h p k:=Late.row_slot _ _ _ hk
    have pp:p<levelCount (h+1):=by unfold levelCount;rw [Nat.min_eq_left (by omega)];exact S4.indexInside i _
    have ix:i∈indices ps:=by simpa [indices] using mem
    change slice (savedTD s) (unusedSlotAddr h p k) 32=node (tree o m r) h j
    have useNode (hit:full (indices ps) h j) : slice (savedTD s) (unusedSlotAddr h p k) 32=node (tree o m r) h j := by
      obtain ⟨hl,jl⟩:=v.valid _ _ (sub _ _ hit)
      have range:=bounds hl jl
      rw [←eqv]
      exact (savedSlice s _ _ range.1 (range.2.trans (by decide))).trans (v.nodes _ _ (sub _ _ hit) m r f)
    by_cases z:h=0
    · subst h;apply useNode;refine Or.inr ⟨i,ix,rfl,?_⟩
      change k<3 at hk;change (3*(i.val/3)+k)/3=i.val/3;omega
    · by_cases real:j<levelCount h
      · by_cases low:h<5
        · exact useNode (Or.inl ⟨i,ix,by omega,siblingNeeded i h n z hn,low,real,(siblingGroup i h k low hk).symm⟩)
        · rw [←eqv];exact stored h j (by omega) bh.le real
      · have gap:Late.Padding h p k:=⟨bh,pp,by rw [S4.radix,if_neg z] at hk;omega,Or.inr (show levelCount h≤j from Nat.le_of_not_gt real)⟩
        have lo:tdAddress≤unusedSlotAddr h p k:=by unfold tdAddress unusedSlotAddr rowAddress;omega
        have hi:unusedSlotAddr h p k+32 ≤ indexBase:=(Late.padValid _ _ _ gap).trans (by decide)
        have nz:¬(8≤h ∧ h<16 ∧ k=2):=by rw [S4.radix,if_neg z] at hk;omega
        rw [savedSlice s _ _ lo hi,v.gap _ _ _ (by omega) gap,f.gaps _ _ _ gap nz,RungC.refNode o m r _ _ bh.le,
          S5Machine.missing_node _ _ _ _ (show levelCount h≤j from Nat.le_of_not_gt real)]

theorem batchReads {o td ps s m r C} (v:View o td ps C s) (sub:∀ h j,seen (indices ps) h j → C h j) (f:Cached 5 o m r td) :
    BatchReads o m r (savedTD s) ps := by
  have kept (a n : Nat) (lo:5335159072≤a) (hi:a+n ≤ indexBase) :
      slice (savedTD s) a n=slice td a n :=
    (savedSlice s _ _ (by unfold tdAddress;omega) hi).trans (v.afterLow _ _ lo hi)
  have stored (h j : Nat) (low:5≤h) (high:h≤24) (bj:j<levelCount h) :
      slice (savedTD s) (nodeAddress h j) 32=node (tree o m r) h j := by
    have b:=RungA.Upper.bounds h j (by omega) high bj
    have start:=Late.levelOffset_mono (a:=5) (b:=h) low
    change 1040187648≤Late.levelOffset h at start
    exact (kept _ _ (by unfold nodeAddress;omega) (b.2.trans (by decide))).trans (f.stored h low high j bj)
  refine ⟨?_,?_,?_,fun h j e b=>stored h j (by omega) (by omega) b⟩
  · intro i;have b:i.val<16777216:=i.isLt
    exact (kept _ _ (by unfold Late.sharedSaltAddr Late.rowBase;omega) (by unfold Late.sharedSaltAddr Late.rowBase indexBase;omega)).trans (f.salts i)
  · intro j b
    have bound:=cache_fit j b
    exact (kept _ _ ((by decide : 5335159072≤Late.rowBase).trans bound.1) (bound.2.trans (by decide))).trans (f.leaves j b)
  · intro i mem h n pos bh hn
    let p:=nodeIndex i.val (h+1)
    let k:=(childPos i.val h+n+1)%radix h
    let j:=radix h*p+k
    have hk:k<radix h:=Nat.mod_lt _ (by unfold radix;split <;> decide)
    have eqv:nodeAddress h j=unusedSlotAddr h p k:=Late.row_slot _ _ _ hk
    have pp:p<levelCount (h+1):=by unfold levelCount;rw [Nat.min_eq_left (by omega)];exact S4.indexInside i _
    have ix:i∈indices ps:=by simpa [indices] using mem
    change slice (savedTD s) (unusedSlotAddr h p k) 32=node (tree o m r) h j
    have useNode (hit:seen (indices ps) h j) : slice (savedTD s) (unusedSlotAddr h p k) 32=node (tree o m r) h j := by
      obtain ⟨hl,jl⟩:=v.valid _ _ (sub _ _ hit)
      have range:=bounds hl jl
      rw [←eqv]
      exact (savedSlice s _ _ range.1 (range.2.trans (by decide))).trans (v.nodes _ _ (sub _ _ hit) m r f)
    have z:h≠0:=by omega
    · by_cases real:j<levelCount h
      · by_cases low:h<5
        · exact useNode ⟨i,ix,by omega,siblingNeeded i h n z hn,low,real,(siblingGroup i h k low hk).symm⟩
        · rw [←eqv];exact stored h j (by omega) bh.le real
      · have gap:Late.Padding h p k:=⟨bh,pp,by rw [S4.radix,if_neg z] at hk;omega,Or.inr (show levelCount h≤j from Nat.le_of_not_gt real)⟩
        have lo:tdAddress≤unusedSlotAddr h p k:=by unfold tdAddress unusedSlotAddr rowAddress;omega
        have hi:unusedSlotAddr h p k+32 ≤ indexBase:=(Late.padValid _ _ _ gap).trans (by decide)
        have nz:¬(8≤h ∧ h<16 ∧ k=2):=by rw [S4.radix,if_neg z] at hk;omega
        rw [savedSlice s _ _ lo hi,v.gap _ _ _ (by omega) gap,f.gaps _ _ _ gap nz,RungC.refNode o m r _ _ bh.le,
          S5Machine.missing_node _ _ _ _ (show levelCount h≤j from Nat.le_of_not_gt real)]
end CommitGolfCandidate.RungD.Opener
