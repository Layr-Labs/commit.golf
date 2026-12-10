import CommitGolfCandidate.RDCache
import CommitGolfCandidate.S5LeafWrites
set_option Elab.async false
set_option maxHeartbeats 700000
namespace CommitGolfCandidate.RungD
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S5Machine (store store_read store_away)
attribute [local irreducible] readBuffer store
abbrev Apart (a n b m : Nat) := a+n≤b ∨ b+m≤a
def preAddr (i : Nat) := RungA.finalRowAddress i+32*(i%2)
def padAddr (i : Nat) := Late.rowBase+184*(i/2)+64+48*(i%2)
def preOffset (k : Nat) := 184*(k/2)+120*(k%2)
def padOffset (k : Nat) := 184*(k/2)+64+48*(k%2)
def sequence (k : Nat) := if k<3 then (k+2)%3 else k-3
def earlier (j i : Nat) := j/3≠i/3 ∨ sequence (j%6)<sequence (i%6)
theorem pre_decompose (i : Nat) : preAddr i=Late.rowBase+552*(i/6)+preOffset (i%6) := by
  unfold preAddr RungA.finalRowAddress preOffset;omega
theorem pad_decompose (i : Nat) : padAddr i=Late.rowBase+552*(i/6)+padOffset (i%6) := by
  unfold padAddr padOffset;omega
private theorem bankApart (i j : Nat) (a n b m : Nat) (an:a+n≤552) (bm:b+m≤552)
    (same:i/6=j/6 → Apart a n b m) :
    Apart (Late.rowBase+552*(i/6)+a) n (Late.rowBase+552*(j/6)+b) m := by
  rcases lt_trichotomy (i/6) (j/6) with h|h|h
  · left;omega
  · rcases same h with t|t <;> unfold Apart <;> omega
  · right;omega
private theorem layout : ∀ i j : Fin 6,
    preOffset i+64≤552 ∧ cacheOffset i+32≤552 ∧ saltOffset j+24≤552 ∧ padOffset j+8≤552 ∧
    Apart (preOffset i) 64 (saltOffset j) 24 ∧ Apart (preOffset i) 64 (padOffset j) 8 ∧
    Apart (cacheOffset i) 32 (padOffset j) 8 ∧
    ((j.val/3≠i.val/3 ∨ sequence j<sequence i) → Apart (preOffset i) 64 (cacheOffset j) 32) := by decide
theorem pre_salt (i j : Nat) : Apart (preAddr i) 64 (Late.sharedSaltAddr j) 24 := by
  rw [pre_decompose,indexedSalt]
  have a:=layout ⟨i%6,by omega⟩ ⟨j%6,by omega⟩
  exact bankApart i j _ _ _ _ a.1 a.2.2.1 (fun _=>a.2.2.2.2.1)
theorem pre_pad (i j : Nat) : Apart (preAddr i) 64 (padAddr j) 8 := by
  rw [pre_decompose,pad_decompose]
  have a:=layout ⟨i%6,by omega⟩ ⟨j%6,by omega⟩
  exact bankApart i j _ _ _ _ a.1 a.2.2.2.1 (fun _=>a.2.2.2.2.2.1)
theorem cache_pad (i j : Nat) : Apart (cache i) 32 (padAddr j) 8 := by
  rw [indexedCache,pad_decompose]
  have a:=layout ⟨i%6,by omega⟩ ⟨j%6,by omega⟩
  exact bankApart i j _ _ _ _ a.2.1 a.2.2.2.1 (fun _=>a.2.2.2.2.2.2.1)
theorem pre_earlier (i j : Nat) (ord : earlier j i) : Apart (preAddr i) 64 (cache j) 32 := by
  rw [pre_decompose,indexedCache]
  have a:=layout ⟨i%6,by omega⟩ ⟨j%6,by omega⟩
  have b:=layout ⟨j%6,by omega⟩ ⟨0,by decide⟩
  apply bankApart i j _ _ _ _ a.1 b.2.1
  intro eq
  apply a.2.2.2.2.2.2.2
  change j%6/3≠i%6/3 ∨ sequence (j%6)<sequence (i%6)
  rcases ord with neq|lt
  · left;omega
  · exact Or.inr lt

def twoStores (rev : Bool) (s : MachineState) (p : Nat) (a b : Late.Digest) :=
  if rev then store (store s (p+32) b) p a else store (store s p a) (p+32) b
theorem pairValues (rev : Bool) (s : MachineState) (p : Nat) (a b : Late.Digest) (fit:p+64≤2^64) :
    let u:=twoStores rev s p a b
    readBuffer u p 32=a ∧ readBuffer u (p+32) 32=b ∧
      ∀ x n,x+n≤2^64 → Apart x n p 64 → readBuffer u x n=readBuffer s x n := by
  cases rev <;> dsimp only [twoStores,ite_true,ite_false,Bool.false_eq_true]
  · refine ⟨(store_away (store s p a) (p+32) b p 32 (by omega) (by omega) (Or.inl le_rfl)).trans (store_read ..),store_read ..,?_⟩
    intro x n bd apart
    exact (store_away _ _ _ _ _ (by omega) bd (by unfold Apart at apart;omega)).trans
      (store_away _ _ _ _ _ (by omega) bd (by unfold Apart at apart;omega))
  · refine ⟨store_read ..,(store_away (store s (p+32) b) p a (p+32) 32 (by omega) (by omega) (Or.inr le_rfl)).trans (store_read ..),?_⟩
    intro x n bd apart
    exact (store_away _ _ _ _ _ (by omega) bd (by unfold Apart at apart;omega)).trans
      (store_away _ _ _ _ _ (by omega) bd (by unfold Apart at apart;omega))

theorem finalInput (s : MachineState) (i : Index) (rev : Bool) (a b : Late.Digest) (salt : Late.Salt)
    (hs:readBuffer s (Late.sharedSaltAddr i.val) 24=salt) (hz:readBuffer s (padAddr i.val) 8=0) :
    readBuffer (twoStores rev s (preAddr i.val) a b) (RungA.finalRowAddress i.val) 96=
      Late.finalBlock (i.val.testBit 0) salt a b := by
  have bi : i.val<16777216:=i.isLt
  have fit : preAddr i.val+64≤2^64:=by unfold preAddr RungA.finalRowAddress Late.rowBase;omega
  obtain ⟨left,right,keep⟩:=pairValues rev s (preAddr i.val) a b fit
  have salt' := (keep _ _ (by unfold Late.sharedSaltAddr Late.rowBase;omega) (pre_salt _ _).symm).trans hs
  have zero' := (keep _ _ (by unfold padAddr Late.rowBase;omega) (pre_pad _ _).symm).trans hz
  let u:=twoStores rev s (preAddr i.val) a b
  change readBuffer u (preAddr i.val) 32=a at left
  change readBuffer u (preAddr i.val+32) 32=b at right
  change readBuffer u (padAddr i.val) 8=0 at zero'
  change readBuffer u (Late.sharedSaltAddr i.val) 24=salt at salt'
  change readBuffer u _ 96=_
  by_cases ev:i.val%2=0
  · have eq:i.val.testBit 0=false:=by simp [Nat.testBit_eq_decide_div_mod_eq,ev]
    rw [eq];apply S5Machine.even_row
    · simpa [preAddr,ev] using left
    · simpa [preAddr,ev] using right
    · simpa [RungA.finalRowAddress,padAddr,ev,Nat.add_assoc] using zero'
    · have off : Late.sharedSaltAddr i.val=RungA.finalRowAddress i.val+72:=by unfold Late.sharedSaltAddr RungA.finalRowAddress;omega
      rw [off] at salt'
      exact salt'
  · have odd:i.val%2=1:=by omega
    have eq:i.val.testBit 0=true:=by simp [Nat.testBit_eq_decide_div_mod_eq,odd]
    have a0 : Late.sharedSaltAddr i.val=RungA.finalRowAddress i.val := by unfold Late.sharedSaltAddr RungA.finalRowAddress;omega
    have a1 : padAddr i.val=RungA.finalRowAddress i.val+24 := by unfold padAddr RungA.finalRowAddress;omega
    have a2 : preAddr i.val=RungA.finalRowAddress i.val+32 := by unfold preAddr;omega
    have a3 : preAddr i.val+32=RungA.finalRowAddress i.val+64 := by omega
    rw [a0] at salt'
    rw [a1] at zero'
    rw [a2] at left
    rw [a3] at right
    rw [eq];exact S5Machine.odd_row _ _ _ _ _ salt' zero' left right
end CommitGolfCandidate.RungD
