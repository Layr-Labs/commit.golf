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
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode Grouped.plan Tile.leaves Tile.fixedLeaves QuartetCommit.physicalHeap

def destPC (b : Nat) := if b=1024 then wordPC 181047 else wordPC 38
def price (b : Nat) := if b=1023 then 1 else 2
def atNext (s : MachineState) (b : Nat) := s.setPC (destPC (b+1))
structure At (s : MachineState) (b : Nat) extends PacketRegs s (Tile.first b) where
  pc : s.pc=destPC b

private theorem toLive (s : MachineState) (b : Nat) (hb : b<1024) (r : At s b) : Live s (Tile.first b) := by
  refine ⟨r.toPacketRegs,?_⟩
  rw [r.pc,destPC,ite_eq_right (by omega),startPC,ite_eq_right (by dsimp [Tile.first,N];omega),
    show Tile.first b%16384=0 by dsimp [Tile.first];omega]
  rfl

private theorem edge_run (s : MachineState) (b : Nat) (hb : b<1024) (pc : s.pc=wordPC 181038)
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
    let u := s.setPC (wordPC 181039)
    have j := back_fetch u rfl
    have k := back_step u rfl
    simp only [price,ite_eq_right last,atNext,destPC,ite_eq_right next]
    rw [show 2+fuel=(fuel+1)+1 by omega,execute_ordinary_step Group.img _ s u _ true op br,
      execute_ordinary_step Group.img _ u _ _ true j k]
    simp only [bind_assoc,pure_bind];apply bind_congr;intro z;apply congrArg Pure.pure
    cases z;simp [Execution.charge,instructionCycles] <;> omega

def block (b : Nat) (s : MachineState) : Trace := do
  let t ← Tile.leaves b s
  return atNext t b

def lastState (o : Oracle) (b : Nat) (s : MachineState) := atNext (Tile.fixedLeaves o b s) b

theorem block_run (s : MachineState) (b : Nat) (hb : b<1024) (r : At s b) :
    Runs Group.img s (block b s) (181000+price b) 38356 := by
  have live := toLive _ _ hb r
  have a : Runs Group.img s (Tile.leaves b s) 181000 38356 := Tile.execute_leaves b hb s live
  change Runs Group.img s (block b s) _ (38356+0)
  apply compose a;intro t reach
  have pc := Tile.entry_pc b hb s live t reach
  have regs := Tile.final_regs b hb s t live reach
  exact edge_run t b hb pc regs

theorem block_post (s t : MachineState) (b : Nat) (hb : b<1024) (r : At s b)
    (hit : t∈support (block b s)) : At t (b+1) := by
  simp only [block,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨v,entered,rfl⟩:=hit
  have live := toLive _ _ hb r
  have regs := Tile.final_regs b hb s v live entered
  have ix : Tile.first (b+1)=Tile.boundary b := by dsimp [Tile.first,Tile.boundary];omega
  refine ⟨?_,rfl⟩
  rw [ix]
  have keep (q : Reg) : (atNext v b).getReg q=v.getReg q := MachineState.getReg_setPC
  cases regs;constructor <;> (rw [keep]; assumption)

theorem counted_block (o : Oracle) (b : Nat) (hb : b<1024) (s : MachineState) :
    o.run (block b s)=pure (lastState o b s,38356) := by
  rw [block,oracle_run_bind,Tile.counted_leaves _ _ hb _,pure_bind]
  simp only [oracle_run_pure,pure_bind,lastState] <;> rfl

theorem block_content (o : Oracle) (msg : Message) (key : Key) (b : Nat) (hb : b<1024) (s : MachineState)
    (r : At s b) (good : Good o key msg s.getReg (memoryView s) (Tile.first b)) :
    let t := lastState o b s
    Good o key msg t.getReg (memoryView t) (Tile.first (b+1)) := by
  intro t
  have live := toLive _ _ hb r
  have g := Tile.final_good o msg key b hb s live good
  have regs : (atNext (Tile.fixedLeaves o b s) b).getReg=(Tile.fixedLeaves o b s).getReg :=
    funext (fun r => MachineState.getReg_setPC)
  have ix : Tile.first (b+1)=Tile.boundary b := by dsimp [Tile.first,Tile.boundary];omega
  change Good o key msg (atNext (Tile.fixedLeaves o b s) b).getReg (memoryView (Tile.fixedLeaves o b s)) _
  rw [ix,regs];exact g

def outer (b n : Nat) (s : MachineState) : Trace := match n with
  | 0 => pure s
  | k+1 => block b s >>= outer (b+1) k
def fixedOuter (o : Oracle) (b n : Nat) (s : MachineState) : MachineState := match n with
  | 0 => s
  | k+1 => fixedOuter o (b+1) k (lastState o b s)
def steps (b n : Nat) := 181002*n-(if b+n=1024 ∧ n≠0 then 1 else 0)

private theorem steps_succ (b k : Nat) (hi : b+(k+1)≤1024) :
    steps b (k+1)=(181000+price b)+steps (b+1) k := by
  unfold steps price;split_ifs <;> omega

theorem outer_run (b n : Nat) (s : MachineState) (hi : b+n≤1024) (r : At s b) :
    Runs Group.img s (outer b n s) (steps b n) (38356*n) := by
  induction n generalizing b s with
  | zero => simp [outer,steps,Runs,Execution.charge]
  | succ k ih =>
    rw [steps_succ _ _ hi,outer,show 38356*(k+1)=38356+38356*k by omega]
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
    o.run (outer b n s)=pure (fixedOuter o b n s,38356*n) := by
  induction n generalizing s b with
  | zero => exact oracle_run_pure ..
  | succ k ih =>
    rw [outer,oracle_run_bind,counted_block o b (by omega) s,pure_bind]
    dsimp only;rw [ih (b+1) _ (by omega),pure_bind]
    rw [show 38356*(k+1)=38356+38356*k by omega];rfl

theorem outer_content (o : Oracle) (msg : Message) (key : Key) (b n : Nat) (s : MachineState) (hi : b+n≤1024)
    (r : At s b) (good : Good o key msg s.getReg (memoryView s) (Tile.first b)) :
    let t := fixedOuter o b n s
    Good o key msg t.getReg (memoryView t) (Tile.first (b+n)) := by
  induction n generalizing b s with
  | zero => exact good
  | succ k ih =>
    have newGood := block_content o msg key b (by omega) s r good
    have support_ : lastState o b s∈support (block b s) := by
      apply writer_support (o.world.withAddCost Oracle.callCost) _ (lastState o b s,(38356:Nat))
      change (_,_)∈support (o.run (block b s));rw [counted_block _ _ (by omega)];simp
    have value := ih (b+1) (lastState o b s) (by omega) (block_post _ _ _ (by omega) r support_) newGood
    simpa only [fixedOuter,Nat.add_assoc,Nat.add_comm 1 k] using value

end CommitGolfCandidate.W64.Outer
