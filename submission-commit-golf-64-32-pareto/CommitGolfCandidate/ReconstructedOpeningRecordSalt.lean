import CommitGolfCandidate.ReconstructedOpeningSaltHigh
import CommitGolfCandidate.ReconstructedOpeningRead

namespace CommitGolfCandidate.Reconstruction.OpeningRecordSalt
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 LeafModel OpeningOps OpeningQuery
open TwoPermutationPrototype.RV64 OpeningPut OpeningCursor OpeningReply
open TwoPermutationPrototype (writeWord writeWindow)
open CommitBlocks (addr)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] ArtifactEncoding.decode execute

/-- The model after the save block and the table read (words 143..156); no oracle call. -/
def answer (_o : Oracle) (m : Model) (ord : Nat) (i : Index) := atTable m ord i

theorem kept (o : Oracle) (m : Model) (ord : Nat) (i : Index) :
    let t := answer o m ord i
    t.reg .x0=m.reg .x0 ∧ t.reg .x6=m.reg .x6 ∧ t.reg .x7=m.reg .x7 ∧
    t.reg .x8=m.reg .x8 ∧ t.reg .x22=m.reg .x22 ∧ t.reg .x25=m.reg .x25 ∧ t.reg .x31=m.reg .x31 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stackPointer (o : Oracle) (m : Model) (ord : Nat) (i : Index) :
    (answer o m ord i).reg .x2=m.reg .x2 := rfl

/-- Model: 9f1819fe `preserved_output` (this file); the table read writes only the two save words. -/
theorem preserved_output (o : Oracle) (m : Model) (ord : Nat) (i : Index) (ent : Entry m ord i) (j : Nat)
    (bound : j<capacity) : (answer o m ord i).mem (base+j)=m.mem (base+j) := by
  have h := (tabled m ord i ent).2.2.2.2.1
  have hi : base+j<savePtr := by unfold base savePtr capacity at *;omega
  have oth : base+j ≠ saveCount := by unfold base saveCount capacity at *;omega
  change (atTable m ord i).mem (base+j)=_
  rw [h]
  simp only [saves,Model.store,writeWord,ne_of_lt hi,oth,ite_false]

def steps (c : Nat) (_i : Index) :=
  14+(4+(if c%64=0 then 1 else 8)+1)+8+OpeningSaltHigh.steps (c+64)

structure Result (o : Oracle) (m t : Model) (k : SaltTable.Key) (ord c : Nat) (i : Index) : Prop where
  memory : t.mem=put (put (answer o m ord i).mem c 64 (SaltTable.word0 k i))
    (c+64) 56 (OpeningSaltHigh.clip (SaltTable.word1 k i))
  position : t.reg .x15=BitVec.ofNat 64 i.val
  cursor : t.reg .x7=W c
  frame : t.reg .x8=m.reg .x8
  tree : t.reg .x22=m.reg .x22
  proofBase : t.reg .x25=m.reg .x25
  zero : t.reg .x0=m.reg .x0
  sp : t.reg .x2=m.reg .x2

/-- Model: 9f1819fe `run` (this file): `OpeningQuery.table_run`, `OpeningSaltLow.run` (words 201..213),
`OpeningSaltHigh.load_run` (214..224) and `OpeningSaltHigh.write_run` (225..236). -/
theorem run (o : Oracle) (m : Model) (ord c : Nat) (i : Index) (k : SaltTable.Key) (ent : Entry m ord i)
    (header : SaltTable.Region m.mem k) (stack : m.reg .x6=wordAddress replyBase) (cursor : m.reg .x7=W c)
    (proof : m.reg .x25=wordAddress base) (room : (c+64)/64<capacity)
    (s : MachineState) (pc : s.pc=addr 143) (fits : Fits s m) :
    ∃ t n, CommitExact.Segment o OpeningStraight.image (steps c i) s t ∧ t.pc=addr 237 ∧
      Fits t n ∧ Result o m n k ord c i := by
  let a := answer o m ord i
  let v := SaltTable.word0 k i
  let w := SaltTable.word1 k i
  have limit : c+64<2^64 := by unfold capacity at room;omega
  have firstRoom : c/64<capacity := by omega
  have small := i.isLt
  simp only [LENGTH, LOG_LENGTH] at small
  obtain ⟨u,ru,pu,hu⟩ := table_run o m ord i ent s pc fits
  obtain ⟨_,t12,t11,t15,tmem,_⟩ := tabled m ord i ent
  obtain ⟨az,_,ac,af,atree,ap,_⟩ := kept o m ord i
  have low : a.reg .x12=v := t12.trans (header i).1
  have m1zero : a.reg .x0=0 := az.trans ent.zero
  have m1cursor : a.reg .x7=W c := ac.trans cursor
  have m1proof : a.reg .x25=wordAddress base := ap.trans proof
  let m₂ := OpeningSaltLow.finish a c
  obtain ⟨p,rp,pp,hp,mem2,r2⟩ := OpeningSaltLow.run o a c firstRoom u pu hu m1zero m1cursor m1proof
  have m2mem : m₂.mem=put a.mem c 64 v := by rw [show m₂.mem=_ from mem2,low]
  have m2frame (r : Reg) (h : r≠.x10 ∧ r≠.x13 ∧ r≠.x12 ∧ r≠.x14 ∧ r≠.x16 ∧ r≠.x17) : m₂.reg r=a.reg r :=
    r2 r h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  have m2slot : m₂.reg .x11=wordAddress (SaltTable.base+2*i.val+15) := (m2frame .x11 (by decide)).trans t11
  let m₃ := OpeningSaltHigh.afterLoad m₂ i
  obtain ⟨q,rq,pq,hq⟩ := OpeningSaltHigh.load_run o m₂ i p pp hp m2slot
  have m2cursor := (m2frame .x7 (by decide)).trans m1cursor
  have m2proof := (m2frame .x25 (by decide)).trans m1proof
  obtain ⟨value,dest,mem3,r3⟩ := OpeningSaltHigh.loaded m₂ c i limit m2cursor m2proof
  have m3zero := (r3 .x0 (by decide) (by decide) (by decide)).trans ((m2frame _ (by decide)).trans m1zero)
  have m3off : m₃.reg .x10=W ((c+64)%64) := by
    rw [show (c+64)%64=c%64 by omega]
    exact (r3 _ (by decide) (by decide) (by decide)).trans
      (OpeningSaltLow.exit_offset a c (by omega) m1cursor m1proof)
  have roomHigh := OpeningSaltLow.room (c+64) room
  let m₄ := OpeningSaltHigh.output m₃ (c+64)
  obtain ⟨endState,last,atEnd,matched⟩ := OpeningSaltHigh.write_run o m₃ (c+64) roomHigh q pq hq m3zero m3off dest
  have tableWord : put a.mem c 64 v (SaltTable.base+2*i.val+1)=w := by
    rw [OpeningPut.keep _ _ _ _ _ (by unfold cell base SaltTable.base;omega) (by unfold cell base SaltTable.base;omega)]
    change (atTable m ord i).mem _=_
    rw [tmem]
    simp only [saves,Model.store,writeWord,savePtr,saveCount,SaltTable.base]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact (header i).2
  have val : m₃.reg .x12=OpeningSaltHigh.clip w := by
    rw [show m₃.reg .x12=_ from value,m2mem,tableWord]
  have pass (r : Reg) (safe : r≠.x10 ∧ r≠.x11 ∧ r≠.x12 ∧ r≠.x13 ∧ r≠.x14 ∧ r≠.x16 ∧ r≠.x17) :
      m₄.reg r=a.reg r := by
    obtain ⟨x,y,z,v,w,b,e⟩ := safe
    exact (OpeningSaltHigh.frame _ _ _ x v w).trans ((r3 _ y z v).trans (m2frame _ ⟨x,v,z,w,b,e⟩))
  refine ⟨endState,m₄,CommitExact.compose (CommitExact.compose (CommitExact.compose ru rp) rq) last,
    atEnd,matched,?_,(pass _ (by decide)).trans t15,(pass _ (by decide)).trans (ac.trans cursor),
    (pass _ (by decide)).trans af,(pass _ (by decide)).trans atree,(pass _ (by decide)).trans ap,
    (pass _ (by decide)).trans az,(pass _ (by decide)).trans (stackPointer o m ord i)⟩
  have result := OpeningSaltHigh.memory m₃ (c+64) m3zero m3off
  rw [result,show m₃.mem=_ from mem3,m2mem,val]

end CommitGolfCandidate.Reconstruction.OpeningRecordSalt
