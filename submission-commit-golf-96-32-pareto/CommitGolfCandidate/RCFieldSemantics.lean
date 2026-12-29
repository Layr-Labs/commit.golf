import CommitGolfCandidate.S5Tail
import CommitGolfCandidate.S5CachedTree
namespace CommitGolfCandidate.S5Machine.Open
open CommitGolf
open Late (Levels SaltTape node bytes)
def indices (ps : Positions) := ps.sort (·≤·)
def slotNumber (i : Index) (p : Nat) :=3*(i.val/3)+(i.val%3+p)%3
def indexAbove (i : Index) (l : Nat) := S4.nodeIndex i.val l
def mate (i : Index) (l : Nat) := indexAbove i l ^^^ 1
def recordFields (tree : Levels) (salt : SaltTape) (xs : List Index) := xs.flatMap fun i=>S5.record tree salt i true
theorem record_width_sum (tree : Levels) (salt : SaltTape) (xs : List Index) :
    Writer.widths (recordFields tree salt xs)=3976*xs.length := by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>
    change Writer.widths (S5.record tree salt i true++recordFields tree salt xs)=_
    simp only [Writer.widths,List.map_append,List.sum_append]
    change Writer.widths (S5.record tree salt i true)+Writer.widths (recordFields tree salt xs)=_
    rw [S5.field_width,ih,List.length_cons];omega
def WireFits (t : Levels) := ∀ h≤16,∀ j,(node t h j).toNat<2^(S5.bits h)

theorem honest_fits (H : Compression) (m : Message) (salt : SaltTape) : WireFits (S5Hiding.tree H m salt) := by
  have hashFits (h : Nat) (a b c : Late.Digest) : (nodeHash H h a b c).toNat<2^(S5.bits (h+1)) := by
    cases h with
    | zero=>exact BitVec.isLt _
    | succ d=>
      change (BitVec.ofNat 256 (_%2^Chained.wireWidth (S5.height (d+1)))).toNat<2^Chained.wireWidth (S5.height (d+1))
      exact lt_of_le_of_lt (Nat.mod_le ..) (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro h small j
  rw [fixed_tree_node_all _ _ _ _ _ (show h≤LOG_LENGTH from (show h≤24 by omega))]
  cases h with
  | zero=>
    rw [treeNode];split
    · exact S5.fits30 _
    · exact Nat.two_pow_pos _
  | succ d=>
    rw [treeNode];split
    next present=>exact hashFits ..
    next missing=>exact Nat.two_pow_pos _
def pathBytes (tree : Levels) (i : Index) (l n : Nat) : Proof :=
  (List.range' l n).flatMap fun j=>bytes (n:=32) (node tree j (mate i j))

theorem path_cons (tree : Levels) (i : Index) (l n : Nat) :
    pathBytes tree i l (n+1)=bytes (n:=32) (node tree l (mate i l))++pathBytes tree i (l+1) n := by
  simp only [pathBytes,List.range'_succ,List.flatMap_cons]

theorem path_len (tree : Levels) (i : Index) (l n : Nat) : (pathBytes tree i l n).length=32*n := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>rw [path_cons,List.length_append,ih];simp [bytes];omega

def secondSide (l r : Bool) : Nat := if l && !r then 1 else 0
def slotLevel (l r : Bool) := if l || r then 15 else 16
def slotIndex (p : Nat) (l r : Bool) := if l || r then 2*p+secondSide l r else p
def flags (xs : List Index) (p : Nat) : Bool × Bool :=
  (xs.any fun i=>S4.nodeIndex i.val 15==2*p,xs.any fun i=>S4.nodeIndex i.val 15==2*p+1)
theorem slot_eq (tree : Levels) (xs : List Index) (p : Nat) :
    let l:=(flags xs p).1;let r:=(flags xs p).2
    S5.slot tree xs p=(231,(node tree (slotLevel l r) (slotIndex p l r)).toNat) := by
  dsimp only [S5.slot,flags,slotLevel,slotIndex,secondSide]
  split <;> simp_all
end CommitGolfCandidate.S5Machine.Open
