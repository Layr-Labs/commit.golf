import CommitGolfCandidate.W64ReplayScratch
import CommitGolfCandidate.W64Contract
import CommitGolfCandidate.W64Writer
import CommitGolfCandidate.W64Pairs

namespace CommitGolfCandidate.W64
open CommitGolf CommitGolfCandidate TwoPermutationPrototype
open TwoPermutationPrototype.GroupedOpening TwoPermutationPrototype.Sampling
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

def replayHeap (o : Oracle) (td : TD) (xs : List Index) : Nat → BitVec 256 :=
  xs.foldl (fun mem i => ReplayStep.install o td (i.val/256) (i.val/8%32) mem)
    (Opening.trapdoorHeap (s:=GroupedOpening.actual) td)

def packBits {w : Nat} (f : Fin w → Bool) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

private theorem pack_at {w : Nat} (f : Fin w → Bool) (i : Nat) (hi : i<w) :
    (packBits f).getLsbD i=f ⟨i,hi⟩ := by
  simp only [packBits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem _ _ (by simpa using hi : i<(List.ofFn f).length)]
  simp only [List.getElem_ofFn]

/-- Replay has no access to the original message or key. Untouched high cells are
copied directly, including all full quartet replies and the salt generator key. -/
def virtual (o : Oracle) (td : TD) (p : Positions) : TD :=
  packBits fun b => if b.val/256<4194304 then
    (replayHeap o td (p.sort (· ≤ ·)) (b.val/256)).getLsbD (b.val%256)
    else td.getLsbD b.val

theorem virtual_node (o : Oracle) (td : TD) (p : Positions) (n : Nat) (small : n<4194304) :
    (virtual o td p).extractLsb' (256*n) 256 = replayHeap o td (p.sort (· ≤ ·)) n := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hb
  have bound : 256*n+bit<8*W64.actual.sizes.trapdoor := by change _<40802189312;omega
  simp only [Opening.trapdoorHeap,BitVec.getLsbD_extractLsb',hb,decide_true,Bool.true_and,
    virtual,pack_at _ _ bound,Fin.val_mk,show (256*n+bit)/256=n by omega,small,ite_true,
    show (256*n+bit)%256=bit by omega]

private theorem virtual_high (o : Oracle) (td : TD) (p : Positions) (start len : Nat)
    (lo : 256*4194304 ≤ start) (room : start+len ≤ 40802189312) :
    (virtual o td p).extractLsb' start len=td.extractLsb' start len := by
  apply BitVec.eq_of_getLsbD_eq;intro bit hb
  have b : start+bit<8*W64.actual.sizes.trapdoor := by change _<40802189312;omega
  simp only [BitVec.getLsbD_extractLsb',hb,decide_true,Bool.true_and,virtual,
    pack_at _ _ b,Fin.val_mk,ite_eq_right (show ¬(start+bit)/256<4194304 by omega)]

theorem virtual_high_eq (o : Oracle) (td : TD) (p : Positions) (start len : Nat)
    (lo : 256*4194304 ≤ start) (room : start+len≤40802189312) :
    (virtual o td p).extractLsb' start len=td.extractLsb' start len :=
  virtual_high o td p start len lo room

theorem virtual_reply (o : Oracle) (td : TD) (p : Positions) (g : Nat) (h : g<4194304) :
    Grouped.trapdoorGroupReply (virtual o td p) g=Grouped.trapdoorGroupReply td g := by
  apply virtual_high
  all_goals unfold Grouped.groupReplyOffset Grouped.groupReplyWord Grouped.unitBase Grouped.unitFirst Grouped.cellFirst Grouped.unitStride Grouped.trapdoorBase <;> split <;> omega

theorem virtual_key (o : Oracle) (td : TD) (p : Positions) :
    keyOf (virtual o td p)=keyOf td := virtual_high _ _ _ _ _ (by decide) (by decide)
open ReplayRow ReplayStep
attribute [local irreducible] QuartetCommit.physicalHeap


/-- The parent job's ordered scratch pair is the canonical pair, including the
240-bit projection applied at heights 1 through 4, before it can be reused. -/
private theorem physicalValue' {w : Nat} (o : Oracle) (td : BitVec w) (heap : Heap)
    (bridge : ∀ g j, g<65536 → j<2 → bridgeVal td g j=heap (node g 3 j))
    (bank : ∀ g j t, g<65536 → (j=2 ∨ j=4 ∨ j=6) → t<2 → cachedVal td g j t=heap (node g 1 (2*j+t)))
    (leaves : ∀ u, u<2097152 → heap (2097152+u)=o.compression (serializedPair td u))
    (parents : ∀ n, 131072≤n → n<2097152 → heap n=RV64.projectReply (o.compression (heap (2*n+1) ++ heap (2*n))))
    (large : Bool) (g h j : Nat) (hg : g<65536) (hh : h<5) (hj : j<width h) :
    value o td g large h j=heap (node g h j) := by
  induction h generalizing j with
  | zero =>
    change j<32 at hj
    rw [value,show node g 0 j=2097152+(32*g+j) by simp [node,width];omega,leaves _ (by omega)]
  | succ h ih =>
    have small : h<4 := by omega
    have sizes : width h=2*width (h+1) := by interval_cases h <;> decide
    have low:=(range_node hg hh hj).1
    have hi : node g (h+1) j<2097152 := by
      interval_cases h <;> simp [node,width] at hj ⊢ <;> omega
    have eq (n : Nat) : node g h n=2*(width (h+1)*(65536+g))+n := by rw [node,sizes,Nat.mul_assoc]
    rw [value]
    by_cases resident : Stored large (h+1) j
    · rw [ite_eq_left resident,resident.1];apply bridge _ _ hg;unfold Stored at resident;omega
    rw [ite_eq_right resident,parents _ low hi,
      ←show node g h (2*j+1)=2*node g (h+1) j+1 by rw [eq,node];omega,
      ←show node g h (2*j)=2*node g (h+1) j by rw [eq,node];omega]
    apply congrArg (fun z : BitVec 512 => RV64.projectReply (o.compression z))
    by_cases hit : Cached large (h+1) j
    · apply Eq.trans (ite_eq_left hit)
      have he : h=1 := by have := hit.2.1;omega
      subst h
      rw [bank _ _ _ hg hit.2.2 (by decide),bank _ _ _ hg hit.2.2 (by decide)];rfl
    · apply Eq.trans (ite_eq_right hit)
      rw [ih (2*j+1) (by omega) (by omega),ih (2*j) (by omega) (by omega)]

private theorem bankValue (o : Oracle) (m : Message) (k : BitVec 192) (td : TD) (v : Retained o m k td)
    (g j t : Nat) (hg : g<65536) (hj : j=2 ∨ j=4 ∨ j=6) (ht : t<2) :
    cachedVal td g j t=QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) (node g 1 (2*j+t)) := by
  have e:=v.cached (65536+g) (by omega) (by omega) (1+2*(j/2)+t) (by omega)
  have parity : (65536+g)%2=g%2 := by omega
  rcases hj with rfl|rfl|rfl <;> interval_cases t <;>
    simpa [cachedVal,cacheIndex,Slots.indexSlot,Slots.localNode,Slots.indexAt,Slots.stripe,parity,
      node,width,Nat.add_assoc] using e

private theorem bridgeValue (o : Oracle) (m : Message) (k : BitVec 192) (td : TD) (v : Retained o m k td)
    (g j : Nat) (hg : g<65536) (hj : j<2) :
    bridgeVal td g j=QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) (node g 3 j) := by
  have e:=v.cached (65536+g) (by omega) (by omega) (9+j) (by omega)
  have parity : (65536+g)%2=g%2 := by omega
  interval_cases j <;> simpa [bridgeVal,bridgeIndex,Slots.indexSlot,Slots.localNode,Slots.indexAt,
    Slots.bridge,parity,node,width,Nat.add_assoc] using e

private theorem physicalValue (o : Oracle) (m : Message) (k : BitVec 192) (td : TD) (v : Retained o m k td)
    (large : Bool) (g h j : Nat) (hg : g<65536) (hh : h<5) (hj : j<width h) :
    value o td g large h j=QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) (node g h j) := by
  refine physicalValue' o td _ (bridgeValue o m k td v) (bankValue o m k td v) ?_ (QuartetCommit.physical_heap_240 o m (Grouped.chainSalts o k)) large g h j hg hh hj
  intro u cap
  have pair:=pairHeap td o m (Grouped.chainSalts o k) (fun u hu => v.replies u hu) u cap
  rw [pair,Replay.children,QuartetCommit.physical_heap_level21 _ _ _ _ cap,
    show 2*(2097152+u)+1=4194304+(2*u+1) by omega,
    show 2*(2097152+u)=4194304+2*u by omega]

def lands (i : Index) (n : Nat) (a : Job) := decide (a.dst=0 ∧ n=node (i.val/256) a.h a.j)
def touches (n : Nat) (i : Index) := (plan (i.val/8%32)).any (lands i n)

theorem coversSibling (i : Index) (l : Nat) (lo : 1≤l) (hi : l≤5) :
    touches (upperNode i l ^^^ 1) i=true := by
  let v : Fin 32:=⟨i.val/8%32,Nat.mod_lt _ (by decide)⟩
  obtain ⟨a,mem,e⟩:=List.any_eq_true.mp (covers v ⟨l-1,by omega⟩)
  obtain ⟨d,h,j⟩:=of_decide_eq_true e
  refine List.any_eq_true.mpr ⟨a,mem,decide_eq_true ⟨d,?_⟩⟩
  rw [h,j,upper_node_heap_index]
  simp only [sibling,v,node,width,Quartet.xor_one_cases]
  interval_cases l <;> norm_num <;> split_ifs <;> omega

attribute [local irreducible] ReplayRow.plan ReplayStep.value
private theorem installed (o : Oracle) (m : Message) (k : BitVec 192) (td : TD) (v : Retained o m k td)
    (i : Index) (n : Nat) (mem : Heap) :
    install o td (i.val/256) (i.val/8%32) mem n =
      if touches n i then QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) n else mem n := by
  have cap : i.val<16777216:=i.isLt
  let g:=i.val/256
  have hg : g<65536 := by dsimp [g];omega
  suffices gen : ∀ xs t p, valid t p xs=true → ∀ u : Heap,
      xs.foldl (landing o td g) u n =
      if xs.any (lands i n) then QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) n else u n from
    gen _ _ _ (plan_ok ⟨i.val/8%32,Nat.mod_lt _ (by decide)⟩) mem
  intro xs;induction xs with
  | nil => intros;rfl
  | cons a xs ih =>
    intro t p ok u
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.foldl_cons,ih _ _ ok.2,List.any_cons]
    by_cases rest : xs.any (lands i n)=true
    · simp [rest]
    · have r : xs.any (lands i n)=false := by simpa using rest
      simp only [landing,place,lands,r,Bool.or_false,Bool.false_eq_true,ite_false,decide_eq_true_eq,g]
      split
      · rename_i hit;rw [hit.2];exact physicalValue o m k td v _ _ _ _ hg ok.1.1 ok.1.2.1
      · rfl

private theorem all_installed (o : Oracle) (m : Message) (k : BitVec 192) (td : TD) (v : Retained o m k td)
    (n : Nat) (xs : List Index) (u : Heap) :
    xs.foldl (fun mem i => install o td (i.val/256) (i.val/8%32) mem) u n=
    if xs.any (touches n) then QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) n else u n := by
  induction xs generalizing u with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons,ih,List.any_cons,installed o m k td v]
    cases touches n i <;> cases xs.any (touches n) <;> rfl

theorem tagRows (o : Oracle) (m : Message) (k : BitVec 192) (td : TD) (v : Retained o m k td)
    (xs : List Index) (n : Nat) : replayHeap o td xs n=
    if xs.any (touches n) then QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) n else
      Opening.trapdoorHeap (s:=GroupedOpening.actual) td n :=
  all_installed o m k td v n xs (Opening.trapdoorHeap (s:=GroupedOpening.actual) td)

end CommitGolfCandidate.W64
