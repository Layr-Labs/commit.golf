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

def tailPrice (b : Nat) := if b=1023 then 1 else 2
def nextPC (b : Nat) := if b+1=1024 then wordPC 193653 else wordPC 181072
def tailState (t : MachineState) (b : Nat) := (seq t tailOps).setPC (nextPC b)

/-- One tile of the lane loop: the 64 lanes, then the cursor advance and the loop edge. -/
def lanes (b : Nat) (s : MachineState) : Trace := do
  let t ← Group.laneTrace (firstG b) 0 64 s
  return tailState t b

def endLanes (o : Oracle) (b : Nat) (s : MachineState) := tailState (Group.laneEnd o (firstG b) 0 64 s) b

structure LAt (s : MachineState) (b : Nat) : Prop where
  entry : Node.Entry s (firstG b) 0 none
  stride : s.getReg .x16=131072
  step : s.getReg .x24=2048
  stop : s.getReg .x28=wordAddress (treeWord (firstG 1024))+2018
  saved : s.getReg .x31=W 4294971448
  pc : s.pc=(if b=1024 then wordPC 193653 else wordPC 181072)

theorem counted_lanes (o : Oracle) (b : Nat) (s : MachineState) :
    o.run (lanes b s)=Pure.pure (endLanes o b s,4032) := by
  rw [lanes,oracle_run_bind,Group.counted,pure_bind]
  simp only [oracle_run_pure,pure_bind,endLanes]

theorem msg_value (b : Nat) : wordAddress (entryWord (Tile.boundary b))=W (4152+4194304*(b+1)) := by
  have h : Tile.boundary b%4096=0 := by dsimp [Tile.boundary,Tile.first];omega
  have rk : rank (Tile.boundary b)=0 := by unfold rank;rw [h]
  rw [entryWord,ite_eq_left (by omega : rank (Tile.boundary b)≤1)]
  unfold wordAddress W;apply congrArg;dsimp [Tile.boundary,Tile.first,msgWord];omega

private theorem tail_keep (u : MachineState) (q : Reg) (h14 : q≠.x14) (h17 : q≠.x17) :
    (seq u tailOps).getReg q=u.getReg q := by
  apply keep
  intro c hc
  simp only [tailOps,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl <;> simp [dest,Ne.symm h14,Ne.symm h17]

theorem tail_entry (u : MachineState) (b : Nat) (e : Node.Entry u (firstG b+64) 64 none)
    (stride : u.getReg .x16=131072) (step : u.getReg .x24=2048) :
    Node.Entry (seq u tailOps) (firstG (b+1)) 0 none := by
  let t := seq u tailOps
  have x14 : t.getReg .x14=u.getReg .x14+u.getReg .x16 :=
    Sym.reg u tailOps .x14 (.plus (.reg .x14) (.reg .x16)) (by decide +kernel)
  have x17 : t.getReg .x17=u.getReg .x17+u.getReg .x24 :=
    Sym.reg u tailOps .x17 (.plus (.reg .x17) (.reg .x24)) (by decide +kernel)
  have next : firstG (b+1)=firstG b+64 := by unfold firstG;omega
  rw [next]
  constructor
  · intro q v hv
    by_cases h17 : q=.x17
    · subst q
      simp only [table,Option.some.injEq] at hv
      subst v
      change t.getReg .x17=wordAddress (treeWord (firstG b+64))+(2018-BitVec.ofNat 64 (32*0))
      have old : u.getReg .x17=wordAddress (treeWord (firstG b+64))+(2018-BitVec.ofNat 64 (32*64)) :=
        e.pointers .x17 ⟨.arena,2018-BitVec.ofNat 64 (32*64)⟩ rfl
      rw [x17,step,old]
      generalize wordAddress (treeWord (firstG b+64))=a
      rw [BitVec.add_assoc];congr 1
    by_cases h14 : q=.x14
    · subst q
      simp only [table,Option.some.injEq] at hv
      subst v
      change t.getReg .x14=wordAddress (replyStart (firstG b+64))+BitVec.ofNat 64 (replyBias 0)
      have old : u.getReg .x14=wordAddress (replyStart (firstG b+64))+BitVec.ofNat 64 (replyBias 64) :=
        e.pointers .x14 ⟨.reply,BitVec.ofNat 64 (replyBias 64)⟩ rfl
      rw [x14,stride,old]
      generalize wordAddress (replyStart (firstG b+64))=a
      rw [BitVec.add_assoc];congr 1
    have num : v.base=.num := by
      cases q <;> first | contradiction | (simp only [table,Option.bind_none,Option.map_none,Option.some.injEq,reduceCtorEq] at hv;subst v;rfl)
    have prev : table 64 none q=some v := by cases q <;> first | contradiction | exact hv
    exact (tail_keep u q h14 h17).trans ((e.pointers q v prev).trans (by simp [Ptr.value,num]))
  · exact (tail_keep u .x5 (by decide) (by decide)).trans e.sel
  · exact (tail_keep u .x11 (by decide) (by decide)).trans e.width
  · exact (tail_keep u .x13 (by decide) (by decide)).trans e.kind
  · exact (tail_keep u .x1 (by decide) (by decide)).trans e.mask

private theorem arena_word (b : Nat) (hb : b≤1024) :
    wordAddress (treeWord (firstG b))+2018=W (8*treeWord (firstG b)+2018) := by
  unfold wordAddress W;rw [BitVec.ofNat_add];rfl

private theorem branch_run (v : MachineState) (b : Nat) (hb : b<1024) (pc : v.pc=wordPC 193649)
    (x17 : v.getReg .x17=wordAddress (treeWord (firstG (b+1)))+2018)
    (x28 : v.getReg .x28=wordAddress (treeWord (firstG 1024))+2018) :
    Runs Group.img v (Pure.pure (v.setPC (nextPC b))) (tailPrice b) 0 := by
  have op := lane_branch_fetch v pc
  apply deterministic; intro fuel
  by_cases last : b=1023
  · subst b
    have br := lane_branch_taken v pc (by rw [x17,x28])
    simp only [tailPrice,nextPC,ite_true]
    rw [Nat.add_comm 1 fuel,execute_ordinary_step Group.img _ v _ _ true op br];rfl
  · have ne : v.getReg .x17≠v.getReg .x28 := by
      rw [x17,x28,arena_word _ (by omega),arena_word _ (by omega)];intro h
      have hv := congrArg BitVec.toNat h
      unfold W at hv
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold treeWord firstG;omega),
        Nat.mod_eq_of_lt (by unfold treeWord firstG;omega)] at hv
      unfold treeWord firstG at hv;omega
    have br := lane_branch_next v pc ne
    let u := v.setPC (wordPC 193650)
    have j := lane_back_fetch u rfl
    have k := lane_back_step u rfl
    simp only [tailPrice,nextPC,ite_eq_right last,ite_eq_right (show b+1≠1024 by omega)]
    rw [show 2+fuel=(fuel+1)+1 by omega,execute_ordinary_step Group.img _ v u _ true op br,
      execute_ordinary_step Group.img _ u _ _ true j k]
    simp only [bind_assoc,pure_bind];apply bind_congr;intro z;apply congrArg Pure.pure
    cases z;simp [Execution.charge,instructionCycles] <;> omega

theorem tail_run (u : MachineState) (b : Nat) (hb : b<1024) (pc : u.pc=wordPC 193647)
    (e : Node.Entry u (firstG b+64) 64 none) (stride : u.getReg .x16=131072) (step : u.getReg .x24=2048)
    (stop : u.getReg .x28=wordAddress (treeWord (firstG 1024))+2018) :
    Runs Group.img u (Pure.pure (tailState u b)) (2+tailPrice b) 0 := by
  have st := Straight.run Group.img u tailOps (pc ▸ tail_site)
  let v := seq u tailOps
  have vpc : v.pc=wordPC 193649 := by rw [seq_pc,pc];rfl
  have ent := tail_entry u b e stride step
  have x17 : v.getReg .x17=wordAddress (treeWord (firstG (b+1)))+2018 := by
    have h := ent.pointers .x17 ⟨.arena,2018-BitVec.ofNat 64 (32*0)⟩ rfl
    exact h.trans (by simp [Ptr.value])
  have x28 : v.getReg .x28=wordAddress (treeWord (firstG 1024))+2018 :=
    (tail_keep u .x28 (by decide) (by decide)).trans stop
  have br := branch_run v b hb vpc x17 x28
  have all := compose (next:=fun _ => Pure.pure (tailState u b)) st
    (by intro w hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst w;exact br)
  simpa only [pure_bind,Nat.zero_add,tailOps,List.length_cons,List.length_nil] using all

theorem lanes_run (b : Nat) (hb : b<1024) (s : MachineState) (r : LAt s b) :
    Runs Group.img s (lanes b s) (12575+(2+tailPrice b)) 4032 := by
  have lo : 65536≤firstG b := by unfold firstG;omega
  have hi : firstG b+64≤131072 := by unfold firstG;omega
  have pc0 : s.pc=wordPC (GroupCode.startWord 0) := by rw [r.pc,ite_eq_right (by omega)];rfl
  have a := Group.lane_run (firstG b) 0 64 s lo hi (by decide) r.entry r.stride pc0
  rw [show Group.laneSteps 0 64=12575 by decide,show 63*64=4032 by decide] at a
  change Runs _ _ _ _ (4032+0)
  apply compose a
  intro u hit
  have post := Group.lane_post (firstG b) 0 64 s u lo hi (by decide) r.entry r.stride hit
  have keep (q : Reg) (h : q∈[Reg.x16,.x24,.x28,.x31]) : u.getReg q=s.getReg q := by
    apply post.regs <;> (simp at h;rcases h with rfl|rfl|rfl|rfl <;> decide)
  have upc : u.pc=wordPC 193647 := by rw [post.pc,pc0];rfl
  exact tail_run u b hb upc post.entry ((keep .x16 (by simp)).trans r.stride)
    ((keep .x24 (by simp)).trans r.step) ((keep .x28 (by simp)).trans r.stop)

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
  roots : ∀ n, 65536≤n → n<firstG b → nodeDigest t n=nodeDigest s n

theorem lanes_post (b : Nat) (hb : b<1024) (s t : MachineState) (r : LAt s b)
    (hit : t∈support (lanes b s)) : LanesPost b s t := by
  simp only [lanes,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,hit,rfl⟩ := hit
  have lo : 65536≤firstG b := by unfold firstG;omega
  have hi : firstG b+64≤131072 := by unfold firstG;omega
  have gp := Group.lane_post (firstG b) 0 64 s u lo hi (by decide) r.entry r.stride hit
  have keep (q : Reg) (h : q∈[Reg.x16,.x24,.x28,.x31]) : u.getReg q=s.getReg q := by
    apply gp.regs <;> (simp at h;rcases h with rfl|rfl|rfl|rfl <;> decide)
  have flat : (tailState u b).mem=u.mem := noStore u tailOps tail_readonly
  have treg (q : Reg) : (tailState u b).getReg q=(seq u tailOps).getReg q := MachineState.getReg_setPC
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · have ent := tail_entry u b gp.entry ((keep .x16 (by simp)).trans r.stride) ((keep .x24 (by simp)).trans r.step)
    exact ⟨fun q x h => (treg q).trans (ent.pointers q x h),(treg _).trans ent.sel,(treg _).trans ent.width,
      (treg _).trans ent.kind,(treg _).trans ent.mask⟩
  · exact (treg _).trans ((tail_keep u .x16 (by decide) (by decide)).trans ((keep .x16 (by simp)).trans r.stride))
  · exact (treg _).trans ((tail_keep u .x24 (by decide) (by decide)).trans ((keep .x24 (by simp)).trans r.step))
  · exact (treg _).trans ((tail_keep u .x28 (by decide) (by decide)).trans ((keep .x28 (by simp)).trans r.stop))
  · exact (treg _).trans ((tail_keep u .x31 (by decide) (by decide)).trans ((keep .x31 (by simp)).trans r.saved))
  · rfl
  · intro w top low away
    change (tailState u b).mem _=_
    rw [flat]
    change memoryView u w=_
    rw [←read_word,gp.outside _ _ (by omega) (by unfold firstG treeWord at *;omega),read_word]
  · intro n lower upper
    rw [nodeDigest,read_buffer_memory_congr _ u flat,gp.outside _ _ (by unfold treeWord firstG at *;omega)
      (Or.inl (by unfold treeWord;omega))]
    rfl

theorem tailState_mem (t : MachineState) (b : Nat) : (tailState t b).mem=t.mem := by
  unfold tailState;exact noStore t tailOps tail_readonly

theorem lanes_supported (o : Oracle) (b : Nat) (s : MachineState) : endLanes o b s∈support (lanes b s) := by
  apply writer_support (o.world.withAddCost Oracle.callCost) _ (endLanes o b s,(4032:Nat))
  change (_,_)∈support (o.run (lanes b s))
  rw [counted_lanes]
  simp

end CommitGolfCandidate.W64.Block
