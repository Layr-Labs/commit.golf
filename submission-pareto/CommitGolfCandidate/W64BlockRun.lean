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

def tailPrice (b : Nat) := if b%4<3 then 0 else if b=1023 then 1 else 2
def loopWord (b : Nat) := if b=1024 then 231321 else 181079+12560*(b%4)
def nextPC (b : Nat) := wordPC (loopWord (b+1))
def tailState (t : MachineState) (b : Nat) := (seq t tailOps).setPC (nextPC b)

/-- One tile of the lane loop: the 64 lanes followed directly by the loop edge. -/
def lanes (b : Nat) (s : MachineState) : Trace := do
  let t ← Group.laneTrace (firstG b) 0 64 s
  return tailState t b

def endLanes (o : Oracle) (b : Nat) (s : MachineState) := tailState (Group.laneEnd o (firstG b) 0 64 s) b

structure LAt (s : MachineState) (b : Nat) : Prop where
  entry : Node.Entry s (firstG b) 0 none
  stride : s.getReg .x16=262144
  /-- The salt base `wordAddress (qSalt 0)`, which bounds the reply cursor. -/
  bound : s.getReg .x24=W 9126809632
  limit : s.getReg .x15=W 10485760
  pc : s.pc=wordPC (loopWord b)

theorem counted_lanes (o : Oracle) (b : Nat) (s : MachineState) :
    o.run (lanes b s)=Pure.pure (endLanes o b s,4032) := by
  rw [lanes,oracle_run_bind,Group.counted,pure_bind]
  simp only [oracle_run_pure,pure_bind,endLanes]

theorem msg_value (b : Nat) : wordAddress (entryWord (Tile.boundary b))=W (4152+4194304*(b+1)) := by
  have h : Tile.boundary b%4096=0 := by dsimp [Tile.boundary,Tile.first];omega
  have rk : rank (Tile.boundary b)=0 := by unfold rank;rw [h]
  rw [entryWord,ite_eq_left (by omega : rank (Tile.boundary b)≤1)]
  unfold wordAddress W;apply congrArg;dsimp [Tile.boundary,Tile.first,msgWord];omega

private theorem tail_keep (u : MachineState) (q : Reg) (_h14 : q≠.x14) :
    (seq u tailOps).getReg q=u.getReg q := rfl

/-- The phase repeats at lane 64; no register assignment is necessary. -/
theorem tail_entry (u : MachineState) (b : Nat) (e : Node.Entry u (firstG b+64) 64 none) :
    Node.Entry (seq u tailOps) (firstG (b+1)) 0 none := by
  rw [show firstG (b+1)=firstG b+64 by unfold firstG;omega]
  refine ⟨?_,e.sel,e.width,e.kind,e.mask,e.low⟩
  intro r v h
  apply e.pointers r v
  cases r <;> exact h

private theorem branch_run (v : MachineState) (b : Nat) (hb : b<1024) (h3 : ¬(b%4<3)) (pc : v.pc=wordPC 231319)
    (x14 : v.getReg .x14=BitVec.ofNat 64 (4831905960+4194304*(b+1)))
    (x24 : v.getReg .x24=BitVec.ofNat 64 9126809632) :
    Runs Group.img v (Pure.pure (v.setPC (nextPC b))) (tailPrice b) 0 := by
  have op := lane_branch_fetch v pc
  have br := lane_latch v b hb pc x14 x24
  apply deterministic; intro fuel
  by_cases last : b=1023
  · have end_ : b+1=1024 := by omega
    simp only [ite_eq_left last] at br
    have np : nextPC b = wordPC 231321 := by simp [nextPC,loopWord,end_]
    have tp : tailPrice b = 1 := by simp [tailPrice,h3,last]
    rw [np,tp]
    rw [Nat.add_comm 1 fuel,execute_ordinary_step Group.img _ v _ _ true op br];rfl
  · simp only [ite_eq_right last] at br
    let u := v.setPC (wordPC 231320)
    have j := lane_back_fetch u rfl
    have k := lane_back_step u rfl
    have mod0 : (b+1)%4=0 := by omega
    have np : nextPC b = wordPC 181079 := by
      simp [nextPC,loopWord,show b+1≠1024 by omega,mod0]
    have tp : tailPrice b = 2 := by simp [tailPrice,h3,last]
    rw [np,tp]
    rw [show 2+fuel=(fuel+1)+1 by omega,execute_ordinary_step Group.img _ v u _ true op br,
      execute_ordinary_step Group.img _ u _ _ true j k]
    simp only [bind_assoc,pure_bind];apply bind_congr;intro z;apply congrArg Pure.pure
    cases z;simp [Execution.charge,instructionCycles] <;> omega

theorem tail_run (u : MachineState) (b : Nat) (hb : b<1024)
    (pc : u.pc=wordPC (181079+12560*(b%4)+12560))
    (e : Node.Entry u (firstG b+64) 64 none)
    (bound : u.getReg .x24=W 9126809632) :
    Runs Group.img u (Pure.pure (tailState u b)) (0+tailPrice b) 0 := by
  by_cases h3 : b%4<3
  · have tp : tailPrice b = 0 := by simp [tailPrice,h3]
    have nw : 181079+12560*(b%4)+12560 = loopWord (b+1) := by
      unfold loopWord; split_ifs <;> omega
    have ts : tailState u b = u := by
      have pceq : nextPC b = u.pc := by unfold nextPC; rw [←nw,←pc]
      unfold tailState seq tailOps
      rw [List.foldl_nil,pceq]
      cases u; rfl
    rw [tp,ts]
    simp [Runs,Execution.charge]
  · have mod3 : b%4=3 := by omega
    have pc3 : u.pc=wordPC 231319 := by rw [pc,mod3]
    have st := Straight.run Group.img u tailOps (pc3 ▸ tail_site)
    let v := seq u tailOps
    have vpc : v.pc=wordPC 231319 := by rw [seq_pc,pc3];rfl
    have ent := tail_entry u b e
    have x14 : v.getReg .x14=BitVec.ofNat 64 (4831905960+4194304*(b+1)) := by
      have h := ent.pointers .x14 ⟨.reply,BitVec.ofNat 64 (replyBias 0)⟩ rfl
      refine h.trans ?_
      change BitVec.ofNat 64 (8*replyStart (firstG (b+1)))+BitVec.ofNat 64 (replyBias 0)=_
      rw [show replyBias 0=63488 by decide,←BitVec.ofNat_add]
      apply congrArg
      unfold replyStart firstG unitBase unitFirst cellFirst unitStride
      omega
    have x24 : v.getReg .x24=BitVec.ofNat 64 9126809632 := (tail_keep u .x24 (by decide)).trans bound
    have br := branch_run v b hb h3 vpc x14 x24
    have all := compose (next:=fun _ => Pure.pure (tailState u b)) st
      (by intro w hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst w;exact br)
    simpa only [pure_bind,Nat.zero_add,tailOps,List.length_cons,List.length_nil] using all

theorem lanes_run (b : Nat) (hb : b<1024) (s : MachineState) (r : LAt s b) :
    Runs Group.img s (lanes b s) (12560+(0+tailPrice b)) 4032 := by
  have lo : 65536≤firstG b := by unfold firstG;omega
  have hi : firstG b+64≤131072 := by unfold firstG;omega
  let c : Fin 4 := ⟨b%4,Nat.mod_lt b (by decide)⟩
  have pc0 : s.pc=wordPC (GroupCode.startWordCopy c.val 0) := by
    rw [r.pc]
    apply congrArg wordPC
    unfold loopWord GroupCode.startWordCopy
    simp [c,ite_eq_right (show b≠1024 by omega)]
  have a := Group.lane_run_copy c (firstG b) 0 64 s lo hi (by decide) r.entry r.stride pc0
  rw [show Group.laneSteps 0 64=12560 by decide,show 63*64=4032 by decide] at a
  change Runs _ _ _ _ (4032+0)
  apply compose a
  intro u hit
  have post := Group.lane_post (firstG b) 0 64 s u lo hi (by decide) r.entry r.stride hit
  have upc : u.pc=wordPC (181079+12560*(b%4)+12560) := by
    rw [post.pc,pc0]
    change BitVec.ofNat 64 (4096+4*(GroupCode.startWordCopy c.val 0))+BitVec.ofNat 64 (4*Group.laneSteps 0 64) = _
    rw [show Group.laneSteps 0 64=12560 by decide,←BitVec.ofNat_add]
    apply congrArg
    unfold GroupCode.startWordCopy
    dsimp [c]; omega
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
  roots : ∀ n, 65536≤n → n<firstG b → ∀ i, i<9 →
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
  have flat : (tailState u b).mem=u.mem := noStore u tailOps tail_readonly
  have treg (q : Reg) : (tailState u b).getReg q=(seq u tailOps).getReg q := MachineState.getReg_setPC
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · have ent := tail_entry u b gp.entry
    exact ⟨fun q x h => (treg q).trans (ent.pointers q x h),(treg _).trans ent.sel,(treg _).trans ent.width,
      (treg _).trans ent.kind,(treg _).trans ent.mask,by rw [treg];exact ent.low⟩
  · exact (treg _).trans ((tail_keep u .x16 (by decide)).trans ((keep .x16 (by simp)).trans r.stride))
  · exact (treg _).trans ((tail_keep u .x24 (by decide)).trans ((keep .x24 (by simp)).trans r.bound))
  · exact (treg _).trans ((tail_keep u .x15 (by decide)).trans ((keep .x15 (by simp)).trans r.limit))
  · rfl
  · intro w top low away
    change (tailState u b).mem _=_
    rw [flat]
    change memoryView u w=_
    rw [←read_word,gp.outside _ _ (by omega) (by
      intro j hj d hd;unfold Slots.Space Slots.stripe at hd
      unfold treeWord firstG at *;omega),read_word]
  · intro n lower upper i hi₁
    rw [nodeDigest,read_buffer_memory_congr _ u flat,gp.outside _ _ (by
      unfold Slots.indexSlot Slots.stripe treeWord;split <;> omega)
      (fun j hj => Group.untouched lower (by omega) (by omega) rfl (by unfold firstG;omega) hi₁)]
    rfl

theorem tailState_mem (t : MachineState) (b : Nat) : (tailState t b).mem=t.mem := by
  unfold tailState;exact noStore t tailOps tail_readonly

theorem lanes_supported (o : Oracle) (b : Nat) (s : MachineState) : endLanes o b s∈support (lanes b s) := by
  apply writer_support (o.world.withAddCost Oracle.callCost) _ (endLanes o b s,(4032:Nat))
  change (_,_)∈support (o.run (lanes b s))
  rw [counted_lanes]
  simp

end CommitGolfCandidate.W64.Block
