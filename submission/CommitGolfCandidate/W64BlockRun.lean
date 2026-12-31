import CommitGolfCandidate.W64BlockEntry
import CommitGolfCandidate.W64LaneLoop
import CommitGolfCandidate.W64TileContent
import CommitGolfCandidate.W64Latch

namespace CommitGolfCandidate.W64.Block
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Seg Straight Node Pointers
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

/-- Start at copy 2 for four tiles, then repeat all six copies 170 times. -/
def tilePC (b : Nat) := if b=1024 then wordPC 256438 else wordPC (181075+12560*((b+2)%6))
def tailPrice (b : Nat) := if (b+2)%6=5 then (if b=1023 then 2 else 3) else 0
def nextPC (b : Nat) := tilePC (b+1)
def atEdge (t : MachineState) (b : Nat) := if (b+2)%6=5 then seq t tailOps else t
def tailState (t : MachineState) (b : Nat) := (atEdge t b).setPC (nextPC b)

/-- One tile of the lane loop: the 64 lanes followed directly by the loop edge. -/
def lanes (b : Nat) (s : MachineState) : Trace := do
  let t ← Group.laneTrace (firstG b) 0 64 s
  return tailState t b

def endLanes (o : Oracle) (b : Nat) (s : MachineState) := tailState (Group.laneEnd o (firstG b) 0 64 s) b

structure LAt (s : MachineState) (b : Nat) : Prop where
  entry : Node.Entry s (firstG b) 0 none
  stride : s.getReg .x16=262144
  /-- The odd bank offset, also the scaled cursor limit. -/
  bound : s.getReg .x24=W 142606336
  limit : s.getReg .x15=W 139984896
  pc : s.pc=tilePC b

theorem counted_lanes (o : Oracle) (b : Nat) (s : MachineState) :
    o.run (lanes b s)=Pure.pure (endLanes o b s,4032) := by
  rw [lanes,oracle_run_bind,Group.counted,pure_bind]
  simp only [oracle_run_pure,pure_bind,endLanes]

theorem msg_value (b : Nat) : wordAddress (entryWord (Tile.boundary b))=W (4152+4194304*(b+1)) := by
  have h : Tile.boundary b%4096=0 := by dsimp [Tile.boundary,Tile.first];omega
  have rk : rank (Tile.boundary b)=0 := by unfold rank;rw [h]
  rw [entryWord,ite_eq_left (by omega : rank (Tile.boundary b)≤1)]
  unfold wordAddress W;apply congrArg;dsimp [Tile.boundary,Tile.first,msgWord];omega

private theorem tail_keep (u : MachineState) (b : Nat) (q : Reg) (ne : q≠.x10) :
    (atEdge u b).getReg q=u.getReg q := by
  unfold atEdge;split
  · exact Straight.keep _ _ _ (by simp [tailOps,dest,Ne.symm ne])
  · rfl

/-- The phase repeats at lane 64; no register assignment is necessary. -/
theorem tail_entry (u : MachineState) (b : Nat) (e : Node.Entry u (firstG b+64) 64 none) :
    Node.Entry u (firstG (b+1)) 0 none := by
  rw [show firstG (b+1)=firstG b+64 by unfold firstG;omega]
  refine ⟨?_,e.sel,e.width,e.kind,e.mask,e.low⟩
  intro r v h
  apply e.pointers r v
  cases r <;> exact h

private theorem branch_run (v : MachineState) (b : Nat) (hb : b<1024) (edge : (b+2)%6=5) (pc : v.pc=wordPC 256436)
    (x10 : v.getReg .x10=BitVec.ofNat 64 ((4831905960+4194304*(b+1))/64))
    (x24 : v.getReg .x24=BitVec.ofNat 64 142606336) :
    Runs Group.img v (Pure.pure (v.setPC (nextPC b))) (if b=1023 then 1 else 2) 0 := by
  have op := lane_branch_fetch v pc
  have br := lane_latch v b hb pc x10 x24
  apply deterministic; intro fuel
  by_cases last : b=1023
  · have end_ : b+1=1024 := by omega
    simp only [ite_eq_left last] at br
    simp only [tailPrice,nextPC,tilePC,ite_eq_left edge,ite_eq_left last,ite_eq_left end_]
    rw [Nat.add_comm 1 fuel,execute_ordinary_step Group.img _ v _ _ true op br];rfl
  · simp only [ite_eq_right last] at br
    let u := v.setPC (wordPC 256437)
    have j := lane_back_fetch u rfl
    have k := lane_back_step u rfl
    simp only [tailPrice,nextPC,tilePC,ite_eq_left edge,ite_eq_right last,ite_eq_right (show b+1≠1024 by omega)]
    rw [show (b+1+2)%6=0 by omega]
    rw [show 2+fuel=(fuel+1)+1 by omega,execute_ordinary_step Group.img _ v u _ true op br,
      execute_ordinary_step Group.img _ u _ _ true j k]
    simp only [bind_assoc,pure_bind];apply bind_congr;intro z;apply congrArg Pure.pure
    cases z;simp [Execution.charge,instructionCycles] <;> omega

private theorem edge_run (u : MachineState) (b : Nat) (hb : b<1024)
    (edge : (b+2)%6=5) (pc : u.pc=wordPC 256435)
    (e : Node.Entry u (firstG b+64) 64 none)
    (bound : u.getReg .x24=W 142606336) :
    Runs Group.img u (Pure.pure (tailState u b)) (0+tailPrice b) 0 := by
  have st := Straight.run Group.img u tailOps (pc ▸ tail_site)
  let v := seq u tailOps
  have vpc : v.pc=wordPC 256436 := by rw [seq_pc,pc];rfl
  have ent := tail_entry u b e
  have x14 : u.getReg .x14=BitVec.ofNat 64 (4831905960+4194304*(b+1)) := by
    have h := ent.pointers .x14 ⟨.reply,BitVec.ofNat 64 (replyBias 0)⟩ rfl
    refine h.trans ?_
    change BitVec.ofNat 64 (8*replyStart (firstG (b+1)))+BitVec.ofNat 64 (replyBias 0)=_
    rw [show replyBias 0=63488 by decide,←BitVec.ofNat_add]
    apply congrArg
    unfold replyStart firstG unitBase unitFirst cellFirst unitStride
    omega
  have x10 : v.getReg .x10=BitVec.ofNat 64 ((4831905960+4194304*(b+1))/64) := by
    change u.getReg .x14 >>> (6:Nat)=_
    rw [x14];apply BitVec.eq_of_toNat_eq
    clear edge
    have fit : 4831905960+4194304*(b+1)<2^64 := by omega
    have small : (4831905960+4194304*(b+1))/64<2^64 := by omega
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt small]
  have x24 : v.getReg .x24=BitVec.ofNat 64 142606336 := bound
  have br := branch_run v b hb edge vpc x10 x24
  have all := compose (next:=fun _ => Pure.pure (tailState u b)) st
    (by intro w hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst w;simpa only [tailState,atEdge,ite_eq_left edge] using br)
  unfold tailState atEdge tailPrice
  rw [if_pos edge,if_pos edge]
  by_cases last : b=1023 <;> simpa [last,tailOps,tailState,atEdge,edge] using all

theorem tail_run (u : MachineState) (b : Nat) (hb : b<1024)
    (after : u.pc=wordPC (181075+12560*((b+2)%6)+12560))
    (e : Node.Entry u (firstG b+64) 64 none)
    (bound : u.getReg .x24=W 142606336) :
    Runs Group.img u (Pure.pure (tailState u b)) (0+tailPrice b) 0 := by
  by_cases edge : (b+2)%6=5
  · have pc : u.pc=wordPC 256435 := by rw [after,edge]
    exact edge_run u b hb edge pc e bound
  · have pc : u.pc=nextPC b := by
      rw [after,nextPC,tilePC,ite_eq_right (by omega)]
      congr 1;omega
    have stay : tailState u b=u := by unfold tailState atEdge;rw [if_neg edge,←pc];rfl
    rw [stay,tailPrice,ite_eq_right edge]
    simp [Runs,Execution.charge]

theorem lanes_run (b : Nat) (hb : b<1024) (s : MachineState) (r : LAt s b) :
    Runs Group.img s (lanes b s) (12560+(0+tailPrice b)) 4032 := by
  have lo : 65536≤firstG b := by unfold firstG;omega
  have hi : firstG b+64≤131072 := by unfold firstG;omega
  let copy : Fin 6 := ⟨(b+2)%6,by omega⟩
  have pc0 : s.pc=wordPC (GroupCode.startWord copy 0) := by rw [r.pc,tilePC,ite_eq_right (by omega)];rfl
  have a := Group.lane_run copy (firstG b) 0 64 s lo hi (by decide) r.entry r.stride pc0
  rw [show Group.laneSteps 0 64=12560 by decide,show 63*64=4032 by decide] at a
  change Runs _ _ _ _ (4032+0)
  apply compose a
  intro u hit
  have post := Group.lane_post (firstG b) 0 64 s u lo hi (by decide) r.entry r.stride hit
  have upc : u.pc=wordPC (181075+12560*((b+2)%6)+12560) := by
    rw [post.pc,pc0,wordPC,wordPC,show Group.laneSteps 0 64=12560 by decide]
    unfold Group.W64word;rw [←BitVec.ofNat_add];apply congrArg
    dsimp [GroupCode.startWord,copy];omega
  exact tail_run u b hb upc post.entry
    ((post.regs .x24 (by decide) (by decide) (by decide)).trans r.bound)

private theorem read32 (a b : MachineState) (g : Nat)
    (eq : ∀ j<4, memoryView a (treeWord g+j)=memoryView b (treeWord g+j)) : nodeDigest a g=nodeDigest b g := by
  unfold nodeDigest
  apply aligned_buffer_eq _ _ _ (by decide)
  intro j hj
  rw [eq _ hj]
  have w := read_digest_word b (8*treeWord g) j (by omega) hj
  simpa only [memoryView,wordAddress,Nat.mul_add] using w.symm

structure LanesPost (b : Nat) (s t : MachineState) : Prop where
  next : LAt t (b+1)
  frame : ParentFrame (memoryView s) (memoryView t)
  roots : ∀ n, 65536≤n → n<firstG b → ∀ i, i<11 →
    nodeDigest t (n+Slots.indexSlot n i)=nodeDigest s (n+Slots.indexSlot n i)

theorem lanes_post (b : Nat) (hb : b<1024) (s t : MachineState) (r : LAt s b)
    (hit : t∈support (lanes b s)) : LanesPost b s t := by
  simp only [lanes,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,hit,rfl⟩ := hit
  have lo : 65536≤firstG b := by unfold firstG;omega
  have hi : firstG b+64≤131072 := by unfold firstG;omega
  have gp := Group.lane_post (firstG b) 0 64 s u lo hi (by decide) r.entry r.stride hit
  have keep (q : Reg) (h : q∈[Reg.x16,.x24,.x15]) : u.getReg q=s.getReg q := by
    apply gp.regs <;> (simp at h;rcases h with rfl|rfl|rfl <;> decide)
  have flat : (tailState u b).mem=u.mem := by unfold tailState atEdge;split <;> rfl
  have treg (q : Reg) : (tailState u b).getReg q=(atEdge u b).getReg q := MachineState.getReg_setPC
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · have ent := tail_entry u b gp.entry
    have eq (q : Reg) (h : q≠.x10) := (treg q).trans (tail_keep u b q h)
    refine ⟨?_,(eq _ (by decide)).trans ent.sel,(eq _ (by decide)).trans ent.width,
      (eq _ (by decide)).trans ent.kind,(eq _ (by decide)).trans ent.mask,by rw [eq _ (by decide)];exact ent.low⟩
    intro q x h;exact (eq q (by intro bad;subst q;cases h)).trans (ent.pointers q x h)
  · exact (treg _).trans ((tail_keep u b .x16 (by decide)).trans ((keep .x16 (by simp)).trans r.stride))
  · exact (treg _).trans ((tail_keep u b .x24 (by decide)).trans ((keep .x24 (by simp)).trans r.bound))
  · exact (treg _).trans ((tail_keep u b .x15 (by decide)).trans ((keep .x15 (by simp)).trans r.limit))
  · rfl
  · intro w top low away
    change (tailState u b).mem _=_
    rw [flat]
    change memoryView u w=_
    rw [←read_word,gp.outside _ _ (by omega) (by
      intro j hj d hd;unfold Slots.Space Slots.stripe Slots.bridge at hd
      unfold treeWord firstG at *;omega),read_word]
  · intro n lower upper i hi₁
    rw [nodeDigest,read_buffer_memory_congr _ u flat,gp.outside _ _ (by
      unfold Slots.indexSlot Slots.stripe Slots.bridge treeWord;split_ifs <;> omega)
      (fun j hj => Group.untouched lower (by omega) (by omega) rfl (by unfold firstG;omega) hi₁)]
    rfl

theorem tailState_mem (t : MachineState) (b : Nat) : (tailState t b).mem=t.mem := by
  unfold tailState atEdge;split <;> rfl

theorem lanes_supported (o : Oracle) (b : Nat) (s : MachineState) : endLanes o b s∈support (lanes b s) := by
  apply writer_support (o.world.withAddCost Oracle.callCost) _ (endLanes o b s,(4032:Nat))
  change (_,_)∈support (o.run (lanes b s))
  rw [counted_lanes]
  simp

end CommitGolfCandidate.W64.Block
