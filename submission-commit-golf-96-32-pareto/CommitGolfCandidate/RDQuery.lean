import CommitGolfCandidate.RDFacts
set_option Elab.async false
set_option maxRecDepth 8000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Late (Digest Block)
open RungA.Kernel (mask)
attribute [local irreducible] readBuffer localNode
theorem joined3 (s : MachineState) (b : Nat) (x y z : Digest)
    (a:readBuffer s b 32=x) (m:readBuffer s (b+32) 32=y) (e:readBuffer s (b+64) 32=z) :
    readBuffer s b 96=z++y++x := by
  have lo:=S5Machine.read_join s b 32 32
  have hi:=S5Machine.read_join s b 64 32
  rw [BitVec.extractLsb'_eq_self,a,m] at lo
  rw [BitVec.extractLsb'_eq_self,e,←lo] at hi
  exact hi.symm.trans (by rw [BitVec.append_assoc];rfl)
theorem parent_mask (h j : Nat) (bh:h<6) (v : Digest) :
    (Query.parent h j).project v=S4.retained S4.active (h+1) v := by
  interval_cases h <;> rfl
theorem queryRead (H : Compression) (d : Inputs) (t : Nat) (s : MachineState) (a : Addr) (q : Query)
    (legal:q.legal d.count=true) (mem:Known H d t s (q.needs d.count a)) :
    (q.output.eval H d).toNat=(q.project (H (readBuffer s (a.atTile t) 96))).toNat := by
  cases q with
  | first i =>
    have x:=mem ⟨a,.msgA i⟩ (by simp [Query.needs])
    change readBuffer s (a.atTile t) 96=d.first i at x
    rw [x];rfl
  | second i =>
    have x:=mem ⟨a,.msgB i⟩ (by simp [Query.needs])
    change readBuffer s (a.atTile t) 96=d.second i at x
    rw [x];rfl
  | leaf i =>
    have ok:i<d.count:=of_decide_eq_true legal
    have eqn : localNode H d 0 i=Chained.pad31 (H (Late.finalBlock (i.testBit 0) (d.salt i) (H (d.first i)) (H (d.second i)))) := by
      unfold localNode;exact if_pos ok
    apply congrArg BitVec.toNat
    refine eqn.trans (congrArg Chained.pad31 (congrArg H (Eq.symm ?_)))
    cases odd:i.testBit 0
    · apply S5Machine.even_row
      · exact mem ⟨a,.digestA i⟩ (by simp [Query.needs,odd])
      · simpa only [Fact.trueAt,Value.width,Value.eval,next_addr] using mem ⟨a.next 32,.digestB i⟩ (by simp [Query.needs,odd])
      · rw [←next_addr];exact mem ⟨a.next 64,.zero8⟩ (by simp [Query.needs,odd])
      · simpa only [Fact.trueAt,Value.width,Value.eval,next_addr] using mem ⟨a.next 72,.salt i⟩ (by simp [Query.needs,odd])
    · apply S5Machine.odd_row
      · exact mem ⟨a,.salt i⟩ (by simp [Query.needs,odd])
      · rw [←next_addr];exact mem ⟨a.next 24,.zero8⟩ (by simp [Query.needs,odd])
      · simpa only [Fact.trueAt,Value.width,Value.eval,next_addr] using mem ⟨a.next 32,.digestA i⟩ (by simp [Query.needs,odd])
      · simpa only [Fact.trueAt,Value.width,Value.eval,next_addr] using mem ⟨a.next 64,.digestB i⟩ (by simp [Query.needs,odd])
  | parent h j =>
    have bounds:h<6 ∧ S4.span (h+1)*j<d.count:=of_decide_eq_true legal
    let k:=S4.radix h*j
    let need:=expectedChild d.count h
    have left:=readChild H d t s a h k (mem _ (List.mem_cons_self ..))
    have right:=readChild H d t s (a.next 32) h (k+1) (mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have third:=mem (Fact.mk (a.next 64) (if h=0 then need (k+2) else .zero32))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rw [next_addr] at right
    have short : (Query.parent h j).short=decide (h≠0):=by cases h <;> rfl
    let input:=S4.row h (localNode H d h k) (localNode H d h (k+1)) (localNode H d h (k+2))
    have eqn : localNode H d (h+1) j=S4.retained S4.active (h+1) (H input) := by
      unfold localNode; exact if_pos (decide_eq_true bounds.2)
    have convertMask (v:Digest) : (Query.parent h j).project v=S4.retained S4.active (h+1) v :=
      parent_mask h j bounds.1 v
    apply congrArg BitVec.toNat
    refine eqn.trans ((congrArg (fun b : Block=>S4.retained S4.active (h+1) (H b)) ?_).trans (convertMask _).symm)
    by_cases zero:h=0
    · rw [if_pos zero] at third
      have u:=readChild H d t s (a.next 64) h (k+2) third
      rw [next_addr] at u
      dsimp only [input,S4.row];rw [if_pos zero];exact (joined3 s _ _ _ _ left right u).symm
    · rw [if_neg zero] at third
      change readBuffer s ((a.next 64).atTile t) 32=0 at third
      rw [next_addr] at third
      dsimp only [input,S4.row];rw [if_neg zero];exact (joined3 s _ _ _ _ left right third).symm
end CommitGolfCandidate.RungD.Tile
