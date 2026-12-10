import CommitGolfCandidate.S16ReadSet
import CommitGolfCandidate.S4OpenInput
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (Digest pcAt)
open S4.Machine (W indexBase)
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] readBuffer S16.tree Fusion.reference Late.node

def empty : Cover := fun _ _=>False
def plus (C : Cover) (h j : Nat) : Cover := fun x y=>C x y ∨ (x=h ∧ y=j)
def frontier (C : Cover) (g h n : Nat) : Cover := fun x y=>C x y ∨ inGroup g x y ∧ (x<h ∨ x=h ∧ y%members x<n)
def baseIndex (g h : Nat) := members h*g
def seenList (xs : List Index) : Cover := fun h j=>∃ i∈xs,inGroup (i.val/54) h j
def Frame (ps : Positions) (td : Late.Trapdoor) (s : MachineState) :=
  ∀ a n,a+n≤2^64 → (a+n≤4294971424 ∨ 5070451840≤a) →
    readBuffer s a n=readBuffer (S4.Open.initial td ps) a n
structure View (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover) (s : MachineState) : Prop where
  frame : Frame ps td s
  slots : ∀ m r,FusedTrapdoor o m r td → ∀ u : Slot,readBuffer s u.address 32=layered (Fusion.reference o m r) C u

open Classical in
theorem layered_eq (tr : Late.Levels) (C : Cover) (u : Slot) :
    layered tr C u=if u.real ∧ (3≤u.height.val ∨ C u.height u.index) then Late.node tr u.height u.index else 0 := by
  classical
  unfold layered physical
  by_cases hi : 3≤u.height.val <;> by_cases real:u.real <;> by_cases seen:C u.height u.index <;> simp [hi,real,seen]

theorem View.initial (o td ps) : View o td ps empty (S4.Open.initial td ps) := by
  classical
  refine ⟨fun _ _ _ _=>rfl,fun m r honest u=>?_⟩
  have ub:=bounds u;have h:=u.height.isLt
  apply (S4.Open.fixed_in td ps _ _ ub.1 (by unfold indexBase;omega)).trans
  rw [honest.slots,layered_eq,Upper.expected]
  apply if_congr _ rfl rfl
  simp [Upper.done,empty,show u.height.val<22 from h]

theorem View.ofMem {o td ps C s t} (v : View o td ps C s) (mem : t.mem=s.mem) : View o td ps C t :=
  ⟨fun a n b sep=>(readBuffer_of_mem_eq mem _ _).trans (v.frame a n b sep),
   fun m r eq u=>(readBuffer_of_mem_eq mem _ _).trans (v.slots m r eq u)⟩

theorem View.equiv {o td ps C D s} (v : View o td ps C s) (sub : ∀ h j,C h j↔D h j) : View o td ps D s := by
  have eq : C=D:=funext fun h=>funext fun j=>propext (sub h j)
  exact eq ▸ v

theorem View.put {o td ps C s t} (v : View o td ps C s) (h : Fin 22) (small : h.val<3) (i : Nat) (valid : i<width h)
    (away : MemPreservedOutside s t (locate h i) (locate h i+32))
    (stored : ∀ m r,FusedTrapdoor o m r td → readBuffer t (locate h i) 32=Late.node (Fusion.reference o m r) h i) :
    View o td ps (plus C h i) t := by
  classical
  let x:=indexSlot h i valid
  have addr : x.address=locate h i:=rfl
  have lo:=bounds x
  have hi : x.address+32≤5070451840:=by
    have cutoff : ∀ u : Fin 22,u.val<3 → base u+96*cells u≤5070451840:=by decide +kernel
    have bound:=cutoff h small;have rows:x.row<cells h:=x.fits;have lane:=x.lane.isLt
    change base h+96*x.row+32*x.lane.val+32≤_;omega
  refine ⟨fun a n fit sep=>?_,fun m r honest u=>?_⟩
  · apply (away.readBuffer_eq fit ?_).trans (v.frame a n fit sep)
    rw [←addr];omega
  · by_cases same:u=x
    · subst u
      have index : x.index=i:=indexSlot_eq valid
      rw [layered_eq,if_pos (show x.real ∧ (3≤x.height.val ∨ plus C h i x.height x.index) from
        ⟨indexSlot_real valid,Or.inr (Or.inr ⟨rfl,index⟩)⟩),index]
      exact stored m r honest
    · have ub:=bounds u
      apply (away.readBuffer_eq (by omega) (by rw [←addr];exact separate u x same)).trans
      rw [v.slots m r honest,layered_eq,layered_eq]
      apply if_congr _ rfl rfl
      unfold plus
      constructor
      · rintro ⟨real,old⟩;exact ⟨real,by tauto⟩
      · rintro ⟨real,high|old|⟨ht,ix⟩⟩
        · exact ⟨real,Or.inl high⟩
        · exact ⟨real,Or.inr old⟩
        · exact (same (slot_unique valid u (Fin.ext ht) real ix)).elim

end CommitGolfCandidate.S16.Open
