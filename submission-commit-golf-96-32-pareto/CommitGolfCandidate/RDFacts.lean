import CommitGolfCandidate.RDCachePhysical
import CommitGolfCandidate.RungACore
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 600000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Late (Digest Salt Block)
inductive Space | mem | msg | rows | roots | l5 deriving DecidableEq, Repr
structure Addr where
  space : Space
  off : Nat
  deriving DecidableEq, Repr
def Addr.next (a : Addr) (k : Nat) : Addr:={a with off:=a.off+k}
def Addr.atTile (a : Addr) (t : Nat) := (match a.space with
  | .mem=>0 | .msg=>4096+24576*t | .rows=>5905584160+8832*t | .roots=>5351936320+2016*(t/42) | .l5=>5335159072+96*t)+a.off
def Space.size : Space→Nat | .mem=>4096 | .msg=>24576 | .rows=>8832 | .roots=>2016 | .l5=>96
def Fits (a : Addr) (n : Nat) : Prop := a.off+n≤a.space.size ∧ a.off%8=0
instance (a n) : Decidable (Fits a n) := inferInstanceAs (Decidable (_ ∧ _))
def Disjoint (a : Addr) (n : Nat) (b : Addr) (m : Nat) : Prop := a.space≠b.space ∨ a.off+n≤b.off ∨ b.off+m≤a.off
instance (a n b m) : Decidable (Disjoint a n b m):=inferInstanceAs (Decidable (_ ∨ _ ∨ _))
theorem next_addr (a : Addr) (t k : Nat) : (a.next k).atTile t=a.atTile t+k := by simp [Addr.next,Addr.atTile,Nat.add_assoc]
theorem inMemory (a : Addr) (n t : Nat) (tile:t≤174762) (ok:Fits a n) : a.atTile t+n≤MEMORY_BYTES ∧ a.atTile t%8=0 := by
  rcases a with ⟨z,i⟩
  rcases ok with ⟨b,al⟩
  cases z <;> simp only [Addr.atTile,Space.size,MEMORY_BYTES] at * <;> (constructor <;> omega)
theorem disjoint_actual (a b : Addr) (n m t : Nat) (tile:t≤174762) (af:Fits a n) (bf:Fits b m) (d:Disjoint a n b m) :
    Apart (a.atTile t) n (b.atTile t) m := by
  rcases a with ⟨x,i⟩;rcases b with ⟨y,j⟩
  rcases af with ⟨f,_⟩;rcases bf with ⟨g,_⟩
  cases x <;> cases y <;> simp [Disjoint,Addr.atTile,Apart,Space.size] at * <;> omega

/-- Inputs after 1A. The two prehash inputs are independent of the digest slots. -/
structure Inputs where
  first : Nat→Block
  second : Nat→Block
  salt : Nat→Salt
  count : Nat

def realNode (d : Inputs) (h j : Nat) : Bool := decide (S4.span h*j<d.count)
def localNode (H : Compression) (d : Inputs) : Nat→Nat→Digest
  | 0,i=>if i<d.count then Chained.pad31 (H (Late.finalBlock (i.testBit 0) (d.salt i) (H (d.first i)) (H (d.second i)))) else 0
  | h+1,j=>if realNode d (h+1) j then S4.retained S4.active (h+1)
    (H (S4.row h (localNode H d h (S4.radix h*j)) (localNode H d h (S4.radix h*j+1))
      (localNode H d h (S4.radix h*j+2)))) else 0

inductive Value
 | zero8 | zero32 | salt (i : Nat) | msgA (i : Nat) | msgB (i : Nat)
 | digestA (i : Nat) | digestB (i : Nat) | node (h j : Nat)
 deriving DecidableEq, Repr
def Value.width : Value→Nat | .zero8=>8 | .salt _=>24 | .msgA _ | .msgB _=>96 | _=>32
def Value.eval (H : Compression) (d : Inputs) : (v : Value)→BitVec (8*v.width)
 | .zero8=>0 | .zero32=>0 | .salt i=>d.salt i | .msgA i=>d.first i | .msgB i=>d.second i
 | .digestA i=>H (d.first i) | .digestB i=>H (d.second i) | .node h j=>localNode H d h j
structure Fact where
  addr : Addr
  value : Value
  deriving DecidableEq, Repr
def Fact.trueAt (H : Compression) (d : Inputs) (t : Nat) (s : MachineState) (f : Fact) :=
    readBuffer s (f.addr.atTile t) f.value.width=f.value.eval H d
def Fact.fit (f : Fact) := Fits f.addr f.value.width
inductive Query | first (i : Nat) | second (i : Nat) | leaf (i : Nat) | parent (h j : Nat)
  deriving DecidableEq, Repr
def Query.output : Query→Value | .first i=>.digestA i | .second i=>.digestB i | .leaf i=>.node 0 i | .parent h j=>.node (h+1) j
def Query.short : Query→Bool | .parent (h+1) _=>true | _=>false
def Query.narrow : Query → Bool | .parent (h+1) _=>true | _=>false
def Query.isLeaf : Query→Bool | .leaf _=>true | _=>false
def Query.project (q : Query) (v : Digest) := if q.narrow then Trunc.pad238 v else if q.isLeaf then Chained.pad31 v else RungA.Kernel.mask q.short v
def Query.legal (count : Nat) : Query→Bool | .leaf i=>decide (i<count) | .parent h j=>decide (h<6 ∧ S4.span (h+1)*j<count) | _=>true
def expectedChild (count h j : Nat) : Value := if S4.span h*j<count then .node h j else .zero32
def Query.needs (count : Nat) (a : Addr) : Query→List Fact
 | .first i=>[⟨a,.msgA i⟩] | .second i=>[⟨a,.msgB i⟩]
 | .leaf i=>if i.testBit 0 then [⟨a,.salt i⟩,⟨a.next 24,.zero8⟩,⟨a.next 32,.digestA i⟩,⟨a.next 64,.digestB i⟩]
   else [⟨a,.digestA i⟩,⟨a.next 32,.digestB i⟩,⟨a.next 64,.zero8⟩,⟨a.next 72,.salt i⟩]
 | .parent h j=>let k:=S4.radix h*j
                [⟨a,expectedChild count h k⟩,⟨a.next 32,expectedChild count h (k+1)⟩,
                 ⟨a.next 64,if h=0 then expectedChild count h (k+2) else .zero32⟩]
theorem missing (H : Compression) (d : Inputs) (h j : Nat) (out : d.count≤S4.span h*j) : localNode H d h j=0 := by
  cases h with
  | zero=>change d.count≤1*j at out;simp only [Nat.one_mul] at out;exact if_neg (by omega)
  | succ h=>simp only [localNode,realNode,decide_eq_true_eq,if_neg (Nat.not_lt.mpr out)]
abbrev Known (H : Compression) (d : Inputs) (t : Nat) (s : MachineState) (fs : List Fact) :=
  ∀ f ∈ fs,f.trueAt H d t s
theorem readChild (H : Compression) (d : Inputs) (t : Nat) (s : MachineState) (addr : Addr) (h j : Nat)
    (known : (Fact.mk addr (expectedChild d.count h j)).trueAt H d t s):
    readBuffer s (addr.atTile t) 32=localNode H d h j := by
  unfold expectedChild at known;split at known
  · exact known
  · rename_i bad;exact known.trans (missing H d h j (by omega)).symm
end CommitGolfCandidate.RungD.Tile
