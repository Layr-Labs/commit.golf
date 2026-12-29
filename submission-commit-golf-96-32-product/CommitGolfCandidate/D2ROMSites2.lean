import CommitGolfCandidate.D2Chunks
import CommitGolfCandidate.D2BumpSites
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4

/- Compare packed runs at *both* sets of 64-word boundaries. The sum check
   ensures no gap is possible, even if the cut budget were insufficient. -/
private def cuts (a b n : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => if n=0 then [] else
    let m:=min n (min (64-a%64) (64-b%64))
    m :: cuts (a+m) (b+m) (n-m) k

def Matches (a b n : Nat) : Prop :=
  let ns:=cuts a b n 32
  a+n≤261754 ∧ b+n≤261754 ∧ ns.sum=n ∧ compareChunks a b ns=true
instance (a b n) : Decidable (Matches a b n) := by unfold Matches; infer_instance

theorem frontMatch : ∀ j : Fin 126,
    Matches (refPC j) (refPC ⟨j.val%7,by omega⟩) 862 := by decide +kernel

theorem backMatch : ∀ j : Fin 126,
    Matches (refPC j + 862) (refPC ⟨j.val%42,by omega⟩ + 862) (141 + turnCharge j.val) := by decide +kernel

theorem Matches.transfer {a b n : Nat} {xs : List Instr} (m : Matches a b n) (len : xs.length=n)
    (h : listed b xs = true) : listed a xs = true := by
  obtain ⟨af,bf,span,check⟩:=m
  apply List.all_eq_true.mpr
  intro j mem
  have inside : j.val<n:=len ▸ j.isLt
  have eq := opEq (a:=a+j.val) (b:=b+j.val) (by omega) (by omega)
    (copiedWords check j.val (by rw [span]; exact inside))
  have old:=List.all_eq_true.mp h j mem
  unfold hasOp at old ⊢
  rwa [eq]
end CommitGolfCandidate.RungD.Tile
