import CommitGolfCandidate.RDGroup
import CommitGolfCandidate.RungACache
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
abbrev model (o : Oracle) (m : Message) (r : Tape) := Late.treeNode o.compression (RungA.leafAt o m r)
def msgFirst (o : Oracle) (v : Entry) := leafAInput (o.compression (leafUInput v)) v
structure State (o : Oracle) (m : Message) (r : Tape) (k : Nat) (s : MachineState) : Prop where
  message : ∀ i : Index,readBuffer s (4096+256*i.val+64) 96=msgFirst o (m i) ∧ readBuffer s (4096+256*i.val+160) 96=leafBInput (m i)
  salts : ∀ i : Index,readBuffer s (Late.sharedSaltAddr i.val) 24=pairSalts r i
  pad : ∀ i : Index,96*k ≤ i.val → readBuffer s (padAddr i.val) 8=0
  scratch : ∀ h,2≤h → h≤6 → readBuffer s (128*h+64) 32=0
  leaves : ∀ i,i<LENGTH+2 → i<96*k → readBuffer s (cache i) 32=model o m r 0 i
  roots : ∀ j,j<k → readBuffer s (root j) 32=model o m r 6 j
  omitted : ∀ h,h<6 → ∀ j,j<Late.levelCount h → readBuffer s (Late.nodeAddress h j) 32=0
  gaps : Late.Gaps s
  blank : ∀ a n,5360324992≤a → a+n≤5905584160 → readBuffer s a n=0
attribute [local irreducible] readBuffer Late.treeNode
theorem State.same {o m r s u k} (st:State o m r k s) (eqm:u.mem=s.mem) : State o m r k u := by
  have e:=fun a n=>readBuffer_of_mem_eq eqm a n
  constructor
  · intro i;rw [e,e];exact st.message i
  · intro i;exact (e _ _).trans (st.salts i)
  · intro i lo;exact (e _ _).trans (st.pad i lo)
  · intro h l b;exact (e _ _).trans (st.scratch h l b)
  · intro i l b;exact (e _ _).trans (st.leaves i l b)
  · intro j b;exact (e _ _).trans (st.roots j b)
  · intro h l j b;exact (e _ _).trans (st.omitted h l j b)
  · intro h p k a;exact (e _ _).trans (st.gaps h p k a)
  · intro a n lo hi;exact (e _ _).trans (st.blank _ _ lo hi)
theorem startGroup {o m r t s} (st:State o m r t s) :
    Known o.compression (inputs o m r t) t s (initialFacts (inputs o m r t).count) := by
  intro f e
  rcases List.mem_append.mp e with real|scratch
  · obtain ⟨j,mem,field⟩:=List.mem_flatMap.mp real
    have hi:j<min 96 (LENGTH-96*t):=List.mem_range.mp mem
    have valid:96*t+j<LENGTH:=by omega
    have ix:(position t j).val=96*t+j:=Nat.mod_eq_of_lt valid
    have msg:=st.message (position t j)
    have salt:=st.salts (position t j)
    have pad:=st.pad (position t j) (by rw [ix];omega)
    rw [ix] at msg salt pad
    simp only [required,List.mem_cons,List.not_mem_nil,or_false] at field
    rcases field with rfl|rfl|rfl|rfl
    · change readBuffer s (4096+24576*t+(256*j+64)) 96=msgFirst o (m (position t j))
      rw [show 4096+24576*t+(256*j+64)=4096+256*(96*t+j)+64 by omega];exact msg.1
    · change readBuffer s (4096+24576*t+(256*j+160)) 96=leafBInput (m (position t j))
      rw [show 4096+24576*t+(256*j+160)=4096+256*(96*t+j)+160 by omega];exact msg.2
    · change readBuffer s ((Addr.mk .rows (saltSlot j)).atTile t) 24=_
      rw [saltAt];exact salt
    · change readBuffer s ((Addr.mk .rows (padSlot j)).atTile t) 8=_
      rw [padAt];exact pad
  · obtain ⟨h,member,rfl⟩:=List.mem_map.mp scratch
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    change readBuffer s (0+(128*h+64)) 32=(0 : BitVec 256)
    rw [Nat.zero_add]
    exact st.scratch h (by omega) (by omega)
end CommitGolfCandidate.RungD.Tile
