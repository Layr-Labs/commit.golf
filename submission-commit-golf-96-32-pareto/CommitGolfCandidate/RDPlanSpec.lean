import CommitGolfCandidate.RDPlan
set_option Elab.async false
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf R4
def rowSlot (i : Nat) := 552*(i/6)+cacheOffset (i%6)
def saltSlot (i : Nat) := 72+184*(i/2)+16*(i%2)
def padSlot (i : Nat) := 64+184*(i/2)+48*(i%2)
def rootSlot (g : Nat) := 96*(g/2)+32*(g%2)
def required (i : Nat) : List Fact :=
 [⟨⟨.msg,256*i+64⟩,.msgA i⟩,⟨⟨.msg,256*i+160⟩,.msgB i⟩,⟨⟨.rows,saltSlot i⟩,.salt i⟩,⟨⟨.rows,padSlot i⟩,.zero8⟩]
def pads : List Fact := [2,3,4,5,6].map (fun h=>⟨⟨.mem,128*h+64⟩,.zero32⟩)
def leavesOf (n : Nat) := List.range n
def fiveZero : Fact := ⟨⟨.l5,64⟩,.zero32⟩
/-- The full plan uses 2608 and 6440 as blank third lanes. The ragged
    plan still uses 2760. The pairs are consumed before their digest writes. -/
def rowZeros : List Fact := [⟨⟨.rows,2760⟩,.zero32⟩,⟨⟨.rows,6440⟩,.zero32⟩,⟨⟨.rows,2608⟩,.zero32⟩]
/-- Slots 64 and 65 in the partial tile are already zero. Both 32-byte
    reads fall before the first salt of their 184-byte row. -/
def missingSlots (n : Nat) : List Fact :=
  if n=64 then [⟨⟨.rows,5888⟩,.zero32⟩,⟨⟨.rows,5920⟩,.zero32⟩] else []
def initialFacts (n : Nat) := (leavesOf n).flatMap required ++ pads ++ [fiveZero] ++ (rowZeros ++ missingSlots n)
def validFacts (n : Nat) := (leavesOf n).flatMap (fun i=>[Fact.mk ⟨.rows,rowSlot i⟩ (.node 0 i),⟨⟨.rows,saltSlot i⟩,.salt i⟩])
def rootInput (n : Nat) := (Query.parent 5 0).needs n ⟨.l5,0⟩
def fiveFacts : List Fact := [⟨⟨.l5,0⟩,.node 5 0⟩,⟨⟨.l5,32⟩,.node 5 1⟩]
def retained (n : Nat) := pads++validFacts n++
  (if n=64 then [⟨⟨.rows,rowSlot 64⟩,.zero32⟩,⟨⟨.rows,rowSlot 65⟩,.zero32⟩] else [])
def finalFacts (n g : Nat) := ([Fact.mk ⟨.roots,rootSlot g⟩ (.node 6 0)]++retained n)++fiveFacts
def initFrame (n : Nat) : Frame := ⟨none,none,initialFacts n,0⟩
def inArea (g : Nat) (f : Fact) : Bool := match f.addr.space with
 | .mem => decide (f.addr.off+f.value.width≤4096)
 | .rows=> decide (f.addr.off+f.value.width≤8832)
 | .roots=> decide (f.addr.off=rootSlot g ∧ f.value.width=32)
 | .msg=>false
 | .l5=>decide (f.addr.off+f.value.width≤64)
def coreArea (f : Fact) := inArea 0 f && decide (f.addr.space≠.roots)
def CheckCore (n : Nat) (far : Bool) (xs : List Action) : Prop :=
  let out:=finalState (initFrame n) xs
  verify n far (initFrame n) xs=true ∧ Good out.facts (rootInput n++retained n++fiveFacts)=true ∧ (outputs xs).all coreArea=true ∧
  out.src=some ⟨.l5,0⟩ ∧ (instructions 0 xs).length=(if n=64 then 684 else 1003) ∧ queries xs=(if n=64 then 236 else 350) ∧
  out.stage=(if n=64 then 0 else 3) ∧ turns xs=(if n=64 then [] else [0,1,2])
instance (n far xs) : Decidable (CheckCore n far xs) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
theorem coreLength {n far xs} (ok : CheckCore n far xs) (j : Nat) :
    (instructions j xs).length=(if n=64 then 684 else 1003+turnCharge j) := by
  obtain ⟨_,_,_,_,len,_,_,steps⟩:=ok
  rw [instructions_length,len,steps]
  by_cases h:n=64 <;> simp [h,turnBill,turnCharge,Nat.add_assoc]
theorem live_initial {H d t s fs} (init : Known H d t s fs) : Live H d t s fs := by
  intro f fit e
  have member : ∀ log : List Fact,tracks log f=true → f∈log := by
    intro log;induction log with
    | nil=>simp [tracks]
    | cons x xs ih=>
      intro seen
      unfold tracks at seen
      split at seen
      · exact List.mem_cons_of_mem _ (ih seen)
      · exact of_decide_eq_true seen ▸ List.mem_cons_self ..
  exact init f (member fs e)
end CommitGolfCandidate.RungD.Tile
