import CommitGolfCandidate.S16Path
namespace CommitGolfCandidate.S16
open CommitGolf
open Late (Digest SaltTape Levels node)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def rowOf (h p : Nat) (f : Nat→Digest) : Late.Block :=
  let k:=radix h*p
  (if h<6 then f (k+2) else 0) ++ f (k+1) ++ f k

def treeNode (H : Compression) (base : Nat→Digest) : Nat→Nat→Digest
  | 0,j => if j<width 0 then base j else 0
  | h+1,j => if j<width (h+1) then H (rowOf h j (treeNode H base h)) else 0

theorem missing_node (H : Compression) (base : Nat→Digest) (h j : Nat) (outside : width h≤j) :
    treeNode H base h j=0 := by cases h <;> rw [treeNode] <;> exact if_neg (by omega)

attribute [local irreducible] List.finRange treeNode

theorem parentLookup (H : Compression) (base : Nat→Digest) (h : Nat) (xs : List Digest)
    (all : ∀ i,xs[i]?.getD 0=treeNode H base h i) (j : Nat) :
    (parents H h xs)[j]?.getD 0=treeNode H base (h+1) j := by
  by_cases valid : j<width (h+1)
  · have fits : j<(List.range (width (h+1))).length:=by rw [List.length_range];exact valid
    rw [treeNode];erw [if_pos valid]
    simp only [parents,List.getElem?_map,List.getElem?_eq_getElem fits,List.getElem_range,
      Option.map_some,Option.getD_some,parentRow,rowOf,all] <;> rfl
  · rw [missing_node _ _ _ _ (by omega)]
    have e : (List.range (width (h+1))).length≤j := by rw [List.length_range];omega
    simp only [parents,List.getElem?_map,List.getElem?_eq_none e,Option.map_none,Option.getD_none] <;> rfl

private theorem cacheReads (H : Compression) (base : Nat→Digest) (fuel h : Nat) (total : h+fuel=21)
    (xs : List Digest) (frame : ∀ i,xs[i]?.getD 0=treeNode H base h i) (n j : Nat) (bound : n≤fuel) :
    node (levels H fuel xs) n j=treeNode H base (h+n) j := by
  induction fuel generalizing h xs n with
  | zero=>have z : n=0:=by omega
          subst n;exact frame j
  | succ d ih=>
    cases n with
    | zero=>exact frame j
    | succ n=>
      have hh : 20-d=h := by omega
      have sub:=ih (h+1) (by omega) (parents H h xs) (parentLookup H base h xs frame) n (by omega)
      change node (levels H d (parents H (20-d) xs)) n j=_
      rw [hh,show h+(n+1)=(h+1)+n by omega];exact sub

theorem node_eq (H : Compression) (m : Message) (s : SaltTape) (n j : Nat) (bn : n≤top) :
    node (tree H m s) n j=treeNode H (fun k=>(LateHiding.leafLayer H m s)[k]?.getD 0) n j := by
  let xs:=LateHiding.leafLayer H m s
  have len : xs.length=LENGTH := by unfold xs LateHiding.leafLayer;rw [List.length_map,List.length_finRange]
  suffices frame : ∀ i,xs[i]?.getD 0=treeNode H (fun k=>xs[k]?.getD 0) 0 i by
    simpa only [xs,tree,Nat.zero_add] using cacheReads H _ 21 0 (by decide) xs frame n j bn
  intro i
  rw [treeNode]
  by_cases hi : i<width 0
  · rw [if_pos hi]
  · rw [if_neg hi,List.getElem?_eq_none (by rw [len];change ¬i<LENGTH at hi;omega)];rfl

structure HonestTree (H : Compression) (m : Message) (s : SaltTape) (t : Levels) : Prop where
  leaf : ∀ i : Index,node t 0 i.val=Late.leaf H (i.val.testBit 0) (s i) (m i)
  parent : ∀ h<top,∀ j<width (h+1),node t (h+1) j=H (rowOf h j (node t h))
  missing : ∀ h≤top,∀ j,width h≤j → node t h j=0

theorem honestTree (H : Compression) (m : Message) (s : SaltTape) : HonestTree H m s (tree H m s) := by
  constructor
  · intro i
    have x : node (tree H m s) 0 i.val=(LateHiding.leafLayer H m s)[i.val]?.getD 0 :=
      (node_eq H m s _ _ (by decide)).trans (by rw [treeNode];exact if_pos i.isLt)
    apply x.trans
    have finLookup {n : Nat} (f : Fin n→Digest) (j : Fin n) :
        ((List.finRange n).map f)[j.val]?.getD 0=f j := by
      have mem : j.val<(List.finRange n).length:=by simpa only [List.length_finRange] using j.isLt
      simp only [List.getElem?_map,List.getElem?_eq_getElem mem,List.getElem_finRange,Option.map_some,Option.getD_some]
      exact congrArg f (Fin.ext rfl)
    unfold LateHiding.leafLayer
    exact (finLookup (fun j : Index=>LateHiding.leafDigest H (j.val.testBit 0) (s j) (m j)) i).trans
      (LateHiding.leaf_digest_eq ..)
  · intro h bh j bj
    apply (node_eq H m s _ _ (by omega)).trans
    rw [treeNode];erw [if_pos bj]
    apply congrArg H;apply congrArg (rowOf h j);funext k;exact (node_eq H m s h k (by omega)).symm
  · intro h bh j bad;rw [node_eq H m s h j bh];exact missing_node _ _ _ _ bad
end CommitGolfCandidate.S16
