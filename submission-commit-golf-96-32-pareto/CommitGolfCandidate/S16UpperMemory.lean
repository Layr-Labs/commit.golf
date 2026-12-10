import CommitGolfCandidate.S16Group
import CommitGolfCandidate.S16Layout
namespace CommitGolfCandidate.S16.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (Digest pcAt)
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] readBuffer DetRun S16.tree Late.node Fusion.reference

def done (h n : Nat) (u : Slot) := u.real ∧ 3≤u.height.val ∧ (u.height.val<h ∨ u.height.val=h ∧ u.index<n)
instance (h n : Nat) (u : Slot) : Decidable (done h n u) := inferInstanceAs (Decidable (_ ∧ _))
def expected (tr : Late.Levels) (h n : Nat) (u : Slot) := if done h n u then Late.node tr u.height u.index else 0

structure Memory (o : Oracle) (m : Message) (r : RungA.Tape) (h n : Nat) (s : MachineState) : Prop where
  slots : ∀ u : Slot,readBuffer s u.address 32=expected (Fusion.reference o m r) h n u
  rows : ∀ i : Index,readBuffer s (RungA.finalRowAddress i.val) 96=RungA.finalRow o m r i
  salt : ∀ i : Index,readBuffer s (Late.sharedSaltAddr i.val) 24=R4.pairSalts r i

theorem Memory.mem {o m r h n s u} (state : Memory o m r h n s) (mem : u.mem=s.mem) : Memory o m r h n u :=
  ⟨fun x=>(readBuffer_of_mem_eq mem _ _).trans (state.slots x),
   fun i=>(readBuffer_of_mem_eq mem _ _).trans (state.rows i),fun i=>(readBuffer_of_mem_eq mem _ _).trans (state.salt i)⟩

theorem Memory.advance {o m r h s} (state : Memory o m r h (width h) s) : Memory o m r (h+1) 0 s := by
  refine ⟨fun u=>?_,state.rows,state.salt⟩
  rw [state.slots]
  have same : done h (width h) u ↔ done (h+1) 0 u := by
    unfold done Slot.real;constructor <;> rintro ⟨⟨lane,idx⟩,lo,last⟩ <;> refine ⟨⟨lane,idx⟩,lo,?_⟩
    · omega
    · by_cases eq:u.height.val=h
      · right;exact ⟨eq,eq ▸ idx⟩
      · left;omega
  exact if_congr same rfl rfl

theorem Memory.put {o m r h i s t} (before : Memory o m r h i s) (height : Fin 22) (eq : height.val=h)
    (retain : 3≤h) (valid : i<width height)
    (stored : readBuffer t (locate h i) 32=Late.node (Fusion.reference o m r) h i)
    (away : MemPreservedOutside s t (locate h i) (locate h i+32)) : Memory o m r h (i+1) t := by
  subst h
  let target:=indexSlot height i valid
  have hi:=bounds target
  have targetAddr : target.address=locate height i:=rfl
  refine ⟨fun u=>?_,fun a=>?_,fun a=>?_⟩
  · by_cases same:u=target
    · subst u
      have index:=indexSlot_eq valid
      have ready : done height (i+1) target:=⟨indexSlot_real valid,retain,Or.inr ⟨rfl,by change (indexSlot height i valid).index < i+1;omega⟩⟩
      rw [expected,if_pos ready,targetAddr];exact stored.trans (congrArg _ index.symm)
    · have ub:=bounds u
      have old : done height i u ↔ done height (i+1) u := by
        unfold done
        constructor
        · intro ⟨real,lo,last⟩;exact ⟨real,lo,by omega⟩
        · rintro ⟨real,lo,last⟩
          have diff : u.height.val≠height.val ∨ u.index≠i:=by
            by_contra! e;exact same (slot_unique valid u (Fin.ext e.1) real e.2)
          exact ⟨real,lo,by omega⟩
      apply (away.readBuffer_eq (by omega) (by rw [←targetAddr];exact separate u target same)).trans
      rw [before.slots];exact if_congr old rfl rfl
  · have bd : a.val<16777216:=a.isLt
    apply (away.readBuffer_eq ?_ (Or.inr ?_)).trans (before.rows a)
    all_goals rw [targetAddr] at hi;dsimp [RungA.finalRowAddress,Late.rowBase];omega
  · have bd : a.val<16777216:=a.isLt
    apply (away.readBuffer_eq ?_ (Or.inr ?_)).trans (before.salt a)
    all_goals rw [targetAddr] at hi;dsimp [Late.sharedSaltAddr,Late.rowBase];omega

end CommitGolfCandidate.S16.Upper
