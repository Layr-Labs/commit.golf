import CommitGolfCandidate.RungCInterface
import CommitGolfCandidate.RungCLow
set_option Elab.async false
namespace CommitGolfCandidate.RungD
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
abbrev Tape := RungA.Tape
abbrev tree := RungC.tree
def triple (p : Nat) := Late.rowBase+552*(p/2)+120+216*(p%2)
def cache (i : Nat) := triple (i/3)+32*(i%3)
theorem slot (p k : Nat) (hk : k<3) : cache (3*p+k)=triple p+32*k := by
  unfold cache; congr 1
  · congr 1; omega
  · omega
theorem cell (i : Nat) : cache i=Late.rowBase+552*(i/6)+
    (if i%6<3 then 120 else 336)+32*(i%3) := by
  unfold cache triple;split <;> omega
theorem cache_align (i : Nat) : cache i%8=0 := by unfold cache triple Late.rowBase;omega
theorem cache_fit (i : Nat) (hi : i<LENGTH+2) :
    Late.rowBase≤cache i ∧ cache i+32≤7650410528 := by
  change i<16777218 at hi
  unfold cache triple Late.rowBase;omega
def cacheOffset (k : Nat) := 120+216*(k/3)+32*(k%3)
def saltOffset (k : Nat) := 72+184*(k/2)+16*(k%2)
theorem indexedCache (i : Nat) : cache i=Late.rowBase+552*(i/6)+cacheOffset (i%6) := by
  unfold cache triple cacheOffset;omega
theorem indexedSalt (i : Nat) : Late.sharedSaltAddr i=Late.rowBase+552*(i/6)+saltOffset (i%6) := by
  unfold Late.sharedSaltAddr saltOffset;omega
private theorem cacheMax : ∀ i : Fin 6,cacheOffset i+32≤552 := by decide
private theorem saltMax : ∀ i : Fin 6,saltOffset i+24≤552 := by decide
private theorem sep0 : ∀ i j : Fin 6,cacheOffset i+32≤saltOffset j ∨ saltOffset j+24≤cacheOffset i := by decide
private theorem sep1 : ∀ i j : Fin 6,i≠j → cacheOffset i+32≤cacheOffset j ∨ cacheOffset j+32≤cacheOffset i := by decide
theorem salt_separate (i j : Nat) :
    cache i+32≤Late.sharedSaltAddr j ∨ Late.sharedSaltAddr j+24≤cache i := by
  rw [indexedCache,indexedSalt]
  let u : Fin 6:=⟨i%6,Nat.mod_lt _ (by decide)⟩
  let v : Fin 6:=⟨j%6,Nat.mod_lt _ (by decide)⟩
  change _+cacheOffset u+32≤_+saltOffset v ∨ _+saltOffset v+24≤_+cacheOffset u
  rcases lt_trichotomy (i/6) (j/6) with h|h|h
  · have :=cacheMax u;left;omega
  · have :=sep0 u v;omega
  · have :=saltMax v;right;omega
theorem cache_injective {i j : Nat} (ne:i≠j) : cache i+32≤cache j ∨ cache j+32≤cache i := by
  rw [indexedCache,indexedCache]
  let u : Fin 6:=⟨i%6,Nat.mod_lt _ (by decide)⟩
  let v : Fin 6:=⟨j%6,Nat.mod_lt _ (by decide)⟩
  change _+cacheOffset u+32≤_+cacheOffset v ∨ _+cacheOffset v+32≤_+cacheOffset u
  rcases lt_trichotomy (i/6) (j/6) with h|h|h
  · have :=cacheMax u;left;omega
  · have eqv:u≠v:=by intro eqv;have a:=congrArg Fin.val eqv;change i%6=j%6 at a;omega
    have :=sep1 u v eqv;omega
  · have :=cacheMax v;right;omega
def publicCalls (depth : Nat) (ps : Positions) := ps.sum fun i=>
  let group:=3*2^(depth-1)
  (Finset.range (depth-1)).sum fun h=>
    let count:=2^(depth-(h+1))
    min count (Late.levelCount (h+1) - (i.val/group)*count)
theorem calls24 (i : Index) :
    (Finset.range 3).sum (fun h=>min (2^(4-(h+1)))
      (Late.levelCount (h+1)-(i.val/24)*(2^(4-(h+1))))) =
      14-(if i.val≥16777200 then 3 else 0) := by
  have hi : i.val<16777216:=i.isLt
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add]
  change min 8 (5592406-i.val/24*8)+min 4 (2796203-i.val/24*4)+min 2 (1398102-i.val/24*2)=_
  split <;> omega
theorem calls96 (i : Index) :
    (Finset.range 5).sum (fun h=>min (2^(6-(h+1)))
      (Late.levelCount (h+1)-(i.val/96)*(2^(6-(h+1))))) =
      62-(if i.val≥16777152 then 18 else 0) := by
  have hi : i.val<16777216:=i.isLt
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add]
  change min 32 (5592406-i.val/96*32)+min 16 (2796203-i.val/96*16)+min 8 (1398102-i.val/96*8)+min 4 (699051-i.val/96*4)+min 2 (349526-i.val/96*2)=_
  split <;> omega
theorem calls48 (i : Index) :
    (Finset.range 4).sum (fun h=>min (2^(5-(h+1)))
      (Late.levelCount (h+1)-(i.val/48)*(2^(5-(h+1))))) =
      30-(if i.val≥16777200 then 18 else 0) := by
  have hi : i.val<16777216:=i.isLt
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add]
  change min 16 (5592406-i.val/48*16)+min 8 (2796203-i.val/48*8)+min 4 (1398102-i.val/48*4)+min 2 (699051-i.val/48*2)=_
  split <;> omega
theorem calls_le (d : Nat) (which : d=4 ∨ d=5 ∨ d=6) (ps : Positions) : publicCalls d ps≤OPEN_BUDGET ps.card := by
  unfold publicCalls; change _≤100*ps.card
  rw [Nat.mul_comm]
  calc
    _ ≤ ps.sum (fun _=>100) := by
      apply Finset.sum_le_sum;intro i _
      rcases which with rfl|rfl|rfl
      · have h:=calls24 i;change (Finset.range 3).sum _≤100;exact h.le.trans (by omega)
      · have h:=calls48 i;change (Finset.range 4).sum _≤100;exact h.le.trans (by omega)
      · have h:=calls96 i;change (Finset.range 5).sum _≤100;exact h.le.trans (by omega)
    _ = _ := by simp [Nat.mul_comm]
structure Cached (d : Nat) (o : Oracle) (m : Message) (r : Tape) (td : Late.Trapdoor) : Prop where
  leaves : ∀ i,i<LENGTH+2 → Late.slice td (cache i) 32=Late.node (tree o m r) 0 i
  salts : ∀ i : Index,Late.slice td (Late.sharedSaltAddr i.val) 24=R4.pairSalts r i
  stored : ∀ h,d≤h → h≤LOG_LENGTH → ∀ j,j<Late.levelCount h →
    Late.slice td (Late.nodeAddress h j) 32=Late.node (tree o m r) h j
  gaps : ∀ h p k,Late.Padding h p k → ¬(8≤h ∧ h<16 ∧ k=2) → Late.slice td (Late.unusedSlotAddr h p k) 32=0
theorem Cached.mono {d e : Nat} {o m r td} (le : d≤e) (c : Cached d o m r td) : Cached e o m r td :=
  ⟨c.leaves,c.salts,fun h l hi j b=>c.stored h (Nat.le_trans le l) hi j b,c.gaps⟩
end CommitGolfCandidate.RungD
