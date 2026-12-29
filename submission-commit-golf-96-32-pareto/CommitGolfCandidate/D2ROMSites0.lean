import CommitGolfCandidate.D2Chunks
import CommitGolfCandidate.D2FullData
import CommitGolfCandidate.D2BumpSites
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
/-- The first 1,081 instructions contain no level-five displacement.
They depend only on the tile's residue modulo three. -/
def stripeOp : Action → Bool | .ptr5 .. => false | _ => true
private theorem invariant (xs : List Action) (ok : xs.all stripeOp) (j : Nat) :
    instructions j xs = instructions (j%3) xs := by
  apply List.flatMap_congr
  intro a ha
  have stable := List.all_eq_true.mp ok a ha
  cases a <;> simp_all only [stripeOp,Action.ops,entryOp,Nat.mod_mod,Bool.false_eq_true]

def stripeRef (j : Fin 126) : Fin 126 := ⟨j.val%3,by omega⟩
theorem stripeEq (j : Fin 126) : instructions j.val stripeActions = instructions (stripeRef j).val stripeActions :=
  invariant stripeActions (by decide +kernel) j.val
theorem stripeSize (j : Nat) : (instructions j stripeActions).length=1081 :=
  (instructions_length j 0 stripeActions).trans (by decide +kernel)
theorem threeSites (j : Fin 126) : listed (refPC (stripeRef j)) (instructions (stripeRef j).val stripeActions) := by
  have ok : ∀ k : Fin 3, listedFast (refPC ⟨k.val,by omega⟩) (instructions k.val stripeActions) := by decide +kernel
  exact fastSound (ok ⟨j.val%3,by omega⟩)

/-- Compare the actual payloads without crossing a 64-word chunk on either
side. Both range bounds and the total length are checked separately. -/
def runsOf (a b n : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => if n=0 then [] else
    let w := min n (min (64-a%64) (64-b%64))
    w :: runsOf (a+w) (b+w) (n-w) k

def sameStripe (j : Fin 126) : Bool :=
  let a := refPC (stripeRef j)
  let b := refPC j
  let ns := runsOf a b 1081 40
  decide (a+1081≤242673 ∧ b+1081≤242673 ∧ ns.sum=1081) && compareChunks a b ns

theorem transfer {a b : Nat} {xs : List Instr} {ns : List Nat}
    (sz : xs.length=1081) (ok : listed a xs)
    (bounds : a+1081≤242673 ∧ b+1081≤242673 ∧ ns.sum=1081)
    (copied : compareChunks a b ns=true) : listed b xs := by
  apply List.all_eq_true.mpr
  intro i hi
  have here:=List.all_eq_true.mp ok i hi
  have lim:=i.isLt
  have eq := opEq (a:=a+i.val) (b:=b+i.val) (by omega) (by omega) (copiedWords copied i.val (by omega))
  change hasOp (a+i.val) xs[i.val]=true at here
  change hasOp (b+i.val) xs[i.val]=true
  unfold hasOp at here ⊢;rw [←eq]; exact here

theorem catListed {n : Nat} {a b : List Instr} (l : listed n a) (r : listed (n+a.length) b) : listed n (a++b) := by
  apply List.all_eq_true.mpr;intro j _
  by_cases h : j.val<a.length
  · have e:=List.all_eq_true.mp l ⟨j.val,h⟩ (List.mem_finRange ..)
    simpa only [List.getElem_append_left h] using e
  · have fit:j.val-a.length<b.length:=by
      have hj : j.val < a.length + b.length := lt_of_lt_of_eq j.isLt List.length_append
      omega
    have e:=List.all_eq_true.mp r ⟨j.val-a.length,fit⟩ (List.mem_finRange ..)
    simpa only [List.getElem_append_right (Nat.le_of_not_gt h), Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_gt h)] using e
end CommitGolfCandidate.RungD.Tile
