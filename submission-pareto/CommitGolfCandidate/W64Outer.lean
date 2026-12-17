import CommitGolfCandidate.W64BlockContent
import CommitGolfCandidate.W64Setup

namespace CommitGolfCandidate.W64.Outer
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling TwoPermutationPrototype.Grouped
open Seg Block
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode Grouped.plan Tile.leaves Tile.fixedLeaves Block.endParents QuartetCommit.physicalHeap

def destPC (b : Nat) := if b=1024 then wordPC 193661 else wordPC 38
def price (b : Nat) := if b=1023 then 1 else 2
def atNext (s : MachineState) (b : Nat) := s.setPC (destPC (b+1))
structure At (s : MachineState) (b : Nat) extends PacketRegs s (Tile.first b) where
  pc : s.pc=destPC b
  bias : LowBias s

private theorem toLive (s : MachineState) (b : Nat) (hb : b<1024) (r : At s b) : Live s (Tile.first b) := by
  refine ⟨r.toPacketRegs,?_⟩
  rw [r.pc,destPC,ite_eq_right (by omega),startPC,ite_eq_right (by dsimp [Tile.first,N];omega),
    show Tile.first b%16384=0 by dsimp [Tile.first];omega]
  rfl

private theorem edge_run (s : MachineState) (b : Nat) (hb : b<1024) (pc : s.pc=wordPC 193659)
    (r : PacketRegs s (Tile.boundary b)) :
    Runs Group.img s (Pure.pure (atNext s b)) (price b) 0 := by
  have br := latch s b hb pc (r.msg.trans (msg_value b)) r.limit
  have op := branch_fetch s pc
  apply deterministic; intro fuel
  by_cases last : b=1023
  · have end_ : b+1=1024 := by omega
    simp only [ite_eq_left last] at br
    simp only [price,last,ite_true,atNext,destPC,ite_eq_left end_]
    rw [Nat.add_comm 1 fuel,execute_ordinary_step Group.img _ s _ _ true op br];rfl
  · have next : b+1≠1024 := by omega
    simp only [ite_eq_right last] at br
    let u := s.setPC (wordPC 193660)
    have j := back_fetch u rfl
    have k := back_step u rfl
    simp only [price,ite_eq_right last,atNext,destPC,ite_eq_right next]
    rw [show 2+fuel=(fuel+1)+1 by omega,execute_ordinary_step Group.img _ s u _ true op br,
      execute_ordinary_step Group.img _ u _ _ true j k]
    simp only [bind_assoc,pure_bind];apply bind_congr;intro z;apply congrArg Pure.pure
    cases z;simp [Execution.charge,instructionCycles] <;> omega

def block (b : Nat) (s : MachineState) : Trace := do
  let t ← Tile.leaves b s
  let u ← parents b t
  return atNext u b

def lastState (o : Oracle) (b : Nat) (s : MachineState) := atNext (endParents o b (Tile.fixedLeaves o b s)) b

theorem block_run (s : MachineState) (b : Nat) (hb : b<1024) (r : At s b) :
    Runs Group.img s (block b s) (193621+price b) 42388 := by
  have live := toLive _ _ hb r
  have a : Runs Group.img s (Tile.leaves b s) 181000 38356 := Tile.execute_leaves b hb s live
  rw [show 193621+price b=181000+(12621+price b) by omega]
  change Runs Group.img s (block b s) _ (38356+(4032+0))
  apply compose a;intro t reach
  have pc := Tile.entry_pc b hb s live t reach
  have regs := Tile.final_regs b hb s t live reach
  have tbias : LowBias t := ⟨(Tile.leaves_keep_low b hb s t reach 11 (by decide)).trans r.bias.1,
    (Tile.leaves_keep_low b hb s t reach 12 (by decide)).trans r.bias.2⟩
  apply compose (parents_run b hb t pc regs tbias)
  intro u hit
  have st := post b hb t u pc regs tbias hit
  exact edge_run u b hb st.pc st.regs

theorem block_post (s t : MachineState) (b : Nat) (hb : b<1024) (r : At s b)
    (hit : t∈support (block b s)) : At t (b+1) := by
  simp only [block,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨v,entered,u,ran,rfl⟩:=hit
  have live := toLive _ _ hb r
  have vbias : LowBias v := ⟨(Tile.leaves_keep_low b hb s v entered 11 (by decide)).trans r.bias.1,
    (Tile.leaves_keep_low b hb s v entered 12 (by decide)).trans r.bias.2⟩
  have st := post b hb v u (Tile.entry_pc b hb s live v entered) (Tile.final_regs b hb s v live entered) vbias ran
  have ix : Tile.first (b+1)=Tile.boundary b := by dsimp [Tile.first,Tile.boundary];omega
  refine ⟨?_,rfl,st.bias⟩
  rw [ix]
  have original:=st.regs
  cases original;constructor <;> assumption

theorem counted_block (o : Oracle) (b : Nat) (hb : b<1024) (s : MachineState) :
    o.run (block b s)=pure (lastState o b s,42388) := by
  rw [block,oracle_run_bind,Tile.counted_leaves _ _ hb _,pure_bind];dsimp only
  rw [oracle_run_bind,Block.counted_parents,pure_bind]
  simp only [oracle_run_pure,pure_bind,lastState] <;> rfl

private theorem advance_content (o : Oracle) (msg : Message) (key : Key) (b : Nat) (u : MachineState)
    (h : Good o key msg u.getReg (memoryView u) (Tile.boundary b) ∧ Built o msg key (b+1) u) :
    Good o key msg (atNext u b).getReg (memoryView (atNext u b)) (Tile.first (b+1)) ∧ Built o msg key (b+1) (atNext u b) := by
  have regs : (atNext u b).getReg=u.getReg := funext (fun r => MachineState.getReg_setPC)
  have mem : memoryView (atNext u b)=memoryView u := rfl
  have ix : Tile.first (b+1)=Tile.boundary b := by dsimp [Tile.first,Tile.boundary];omega
  refine ⟨?_,?_⟩
  · rw [ix,regs,mem];exact h.1
  · intro g lo hi
    exact (read_buffer_memory_congr (atNext u b) u rfl _ _).trans (h.2 g lo hi)

theorem block_content (o : Oracle) (msg : Message) (key : Key) (b : Nat) (hb : b<1024) (s : MachineState)
    (r : At s b) (good : Good o key msg s.getReg (memoryView s) (Tile.first b)) (built : Built o msg key b s) :
    let t := lastState o b s
    Good o key msg t.getReg (memoryView t) (Tile.first (b+1)) ∧ Built o msg key (b+1) t := by
  let live := toLive _ _ hb r
  let v := Tile.fixedLeaves o b s
  let u := endParents o b v
  have leafOK := Tile.fixed_supported o b hb s
  have vbias : LowBias v := ⟨(Tile.leaves_keep_low b hb s v leafOK 11 (by decide)).trans r.bias.1,
    (Tile.leaves_keep_low b hb s v leafOK 12 (by decide)).trans r.bias.2⟩
  have content := parent_content o msg key b hb v (Tile.entry_pc b hb s live v leafOK)
    (Tile.final_regs b hb s v live leafOK) vbias (Tile.final_good o msg key b hb s live good)
    (fun g lo hi => (Tile.keep_root o b hb s live g lo (by dsimp [firstG] at hi;omega)).trans (built g lo hi))
  exact advance_content o msg key b u content

def outer (b n : Nat) (s : MachineState) : Trace := match n with
  | 0 => pure s
  | k+1 => block b s >>= outer (b+1) k
def fixedOuter (o : Oracle) (b n : Nat) (s : MachineState) : MachineState := match n with
  | 0 => s
  | k+1 => fixedOuter o (b+1) k (lastState o b s)
def steps (b n : Nat) := 193623*n-(if b+n=1024 ∧ n≠0 then 1 else 0)

private theorem steps_succ (b k : Nat) (hi : b+(k+1)≤1024) :
    steps b (k+1)=(193621+price b)+steps (b+1) k := by
  unfold steps price;split_ifs <;> omega

theorem outer_run (b n : Nat) (s : MachineState) (hi : b+n≤1024) (r : At s b) :
    Runs Group.img s (outer b n s) (steps b n) (42388*n) := by
  induction n generalizing b s with
  | zero => simp [outer,steps,Runs,Execution.charge]
  | succ k ih =>
    rw [steps_succ _ _ hi,outer,show 42388*(k+1)=42388+42388*k by omega]
    apply compose (block_run s b (by omega) r)
    intro t reach;exact ih _ _ (by omega) (block_post s t b (by omega) r reach)

theorem outer_post (b n : Nat) (s t : MachineState) (hi : b+n≤1024) (r : At s b)
    (hit : t∈support (outer b n s)) : At t (b+n) := by
  induction n generalizing b s with
  | zero => simp only [outer,support_pure,Set.mem_singleton_iff] at hit;subst t;exact r
  | succ k ih =>
    rw [outer,mem_support_bind_iff] at hit
    obtain ⟨u,one,more⟩:=hit
    simpa only [Nat.add_assoc,Nat.add_comm 1 k] using ih (b+1) u (by omega) (block_post s u b (by omega) r one) more

theorem counted_outer (o : Oracle) (b n : Nat) (s : MachineState) (hi : b+n≤1024) :
    o.run (outer b n s)=pure (fixedOuter o b n s,42388*n) := by
  induction n generalizing s b with
  | zero => exact oracle_run_pure ..
  | succ k ih =>
    rw [outer,oracle_run_bind,counted_block o b (by omega) s,pure_bind]
    dsimp only;rw [ih (b+1) _ (by omega),pure_bind]
    rw [show 42388*(k+1)=42388+42388*k by omega];rfl

theorem outer_content (o : Oracle) (msg : Message) (key : Key) (b n : Nat) (s : MachineState) (hi : b+n≤1024)
    (r : At s b) (good : Good o key msg s.getReg (memoryView s) (Tile.first b)) (built : Built o msg key b s) :
    let t := fixedOuter o b n s
    Good o key msg t.getReg (memoryView t) (Tile.first (b+n)) ∧ Built o msg key (b+n) t := by
  induction n generalizing b s with
  | zero => exact ⟨good,built⟩
  | succ k ih =>
    have ⟨newGood,newBuilt⟩ := block_content o msg key b (by omega) s r good built
    have support_ : lastState o b s∈support (block b s) := by
      apply writer_support (o.world.withAddCost Oracle.callCost) _ (lastState o b s,(42388:Nat))
      change (_,_)∈support (o.run (block b s));rw [counted_block _ _ (by omega)];simp
    have value := ih (b+1) (lastState o b s) (by omega) (block_post _ _ _ (by omega) r support_) newGood newBuilt
    simpa only [fixedOuter,Nat.add_assoc,Nat.add_comm 1 k] using value

end CommitGolfCandidate.W64.Outer
