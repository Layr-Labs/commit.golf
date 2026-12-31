import CommitGolfCandidate.W64BlockRun
import CommitGolfCandidate.W64LaneContent

namespace CommitGolfCandidate.W64.Block
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Seg Straight
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000
attribute [local irreducible] QuartetCommit.physicalHeap readBuffer writeBits execute endLanes tailState

def Built (o : Oracle) (msg : Message) (key : Key) (b : Nat) (s : MachineState) : Prop :=
  ∀ g, 65536≤g → g<firstG b → ∀ i, i<11 →
    nodeDigest s (g+Slots.indexSlot g i)=QuartetCommit.physicalHeap o msg (chainSalts o key) (Slots.indexAt g (Slots.localNode i))

theorem lanes_good (o : Oracle) (msg : Message) (key : Key) (b : Nat) (hb : b<1024) (s : MachineState)
    (r : LAt s b) (good : Good o key msg s.getReg (memoryView s) (Tile.first 1024)) :
    Good o key msg (endLanes o b s).getReg (memoryView (endLanes o b s)) (Tile.first 1024) := by
  have atEnd := lanes_post b hb s (endLanes o b s) r (lanes_supported o b s)
  have within : Tile.first 1024≤16777216 := by norm_num [Tile.first]
  have tile : Tile.first 1024%16384=0 := by norm_num [Tile.first]
  exact good_after_parents _ _ _ _ _ _ _ _ within tile good atEnd.frame

theorem lanes_built (o : Oracle) (msg : Message) (key : Key) (b : Nat) (hb : b<1024) (s : MachineState)
    (r : LAt s b) (good : Good o key msg s.getReg (memoryView s) 16777216) (old : Built o msg key b s) :
    Built o msg key (b+1) (endLanes o b s) := by
  have atEnd := lanes_post b hb s (endLanes o b s) r (lanes_supported o b s)
  have new_ := Group.lane_content o msg (chainSalts o key) (firstG b) 0 64 s
    (by unfold firstG;omega) (by unfold firstG;omega) (by decide) r.entry r.stride (by unfold firstG;omega)
    (fun j hj n lo high => completed_inputs o msg key s b j n hb hj lo high _ good (by omega))
  intro g lower upper i hi₁
  by_cases earlier : g<firstG b
  · exact (atEnd.roots g lower earlier i hi₁).trans (old g lower earlier i hi₁)
  · let j:=g-firstG b
    have jh : j<64 := by dsimp [j];unfold firstG at *;omega
    have idx : firstG b+j=g := by dsimp [j];omega
    have value := new_ j jh i hi₁
    rw [idx] at value
    let m := Group.laneEnd o (firstG b) 0 64 s
    have mem : (endLanes o b s).mem=m.mem := by unfold endLanes;exact tailState_mem m b
    exact (read_buffer_memory_congr _ m mem (8*treeWord (g+Slots.indexSlot g i)) 32).trans value

theorem lanes_content (o : Oracle) (msg : Message) (key : Key) (b : Nat) (hb : b<1024) (s : MachineState)
    (r : LAt s b) (good : Good o key msg s.getReg (memoryView s) (Tile.first 1024)) (old : Built o msg key b s) :
    Good o key msg (endLanes o b s).getReg (memoryView (endLanes o b s)) (Tile.first 1024) ∧
      Built o msg key (b+1) (endLanes o b s) := by
  refine ⟨lanes_good o msg key b hb s r good,lanes_built o msg key b hb s r ?_ old⟩
  have all : Tile.first 1024=16777216 := by decide
  rw [all] at good;exact good

def louter (b n : Nat) (s : MachineState) : Trace := match n with
  | 0 => pure s
  | k+1 => lanes b s >>= louter (b+1) k
def fixedLOuter (o : Oracle) (b n : Nat) (s : MachineState) : MachineState := match n with
  | 0 => s
  | k+1 => fixedLOuter o (b+1) k (endLanes o b s)
def lsteps (b n : Nat) := 12560*n+3*((b+n+2)/6-(b+2)/6)-(if b+n=1024 ∧ n≠0 then 1 else 0)

private theorem lsteps_succ (b k : Nat) (hi : b+(k+1)≤1024) :
    lsteps b (k+1)=(12560+(0+tailPrice b))+lsteps (b+1) k := by
  unfold lsteps tailPrice;split_ifs <;> omega

theorem louter_run (b n : Nat) (s : MachineState) (hi : b+n≤1024) (r : LAt s b) :
    Runs Group.img s (louter b n s) (lsteps b n) (4032*n) := by
  induction n generalizing b s with
  | zero => simp [louter,lsteps,Runs,Execution.charge]
  | succ k ih =>
    rw [lsteps_succ _ _ hi,louter,show 4032*(k+1)=4032+4032*k by omega]
    apply compose (lanes_run b (by omega) s r)
    intro t reach;exact ih _ _ (by omega) (lanes_post b (by omega) s t r reach).next

theorem louter_post (b n : Nat) (s t : MachineState) (hi : b+n≤1024) (r : LAt s b)
    (hit : t∈support (louter b n s)) : LAt t (b+n) := by
  induction n generalizing b s with
  | zero => simp only [louter,support_pure,Set.mem_singleton_iff] at hit;subst t;exact r
  | succ k ih =>
    rw [louter,mem_support_bind_iff] at hit
    obtain ⟨u,one,more⟩:=hit
    simpa only [Nat.add_assoc,Nat.add_comm 1 k] using ih (b+1) u (by omega) (lanes_post b (by omega) s u r one).next more

theorem counted_louter (o : Oracle) (b n : Nat) (s : MachineState) :
    o.run (louter b n s)=pure (fixedLOuter o b n s,4032*n) := by
  induction n generalizing s b with
  | zero => exact oracle_run_pure ..
  | succ k ih =>
    rw [louter,oracle_run_bind,counted_lanes o b s,pure_bind]
    dsimp only;rw [ih (b+1) _,pure_bind]
    rw [show 4032*(k+1)=4032+4032*k by omega];rfl

theorem louter_content (o : Oracle) (msg : Message) (key : Key) (b n : Nat) (s : MachineState) (hi : b+n≤1024)
    (r : LAt s b) (good : Good o key msg s.getReg (memoryView s) (Tile.first 1024)) (built : Built o msg key b s) :
    let t := fixedLOuter o b n s
    Good o key msg t.getReg (memoryView t) (Tile.first 1024) ∧ Built o msg key (b+n) t := by
  induction n generalizing b s with
  | zero => exact ⟨good,built⟩
  | succ k ih =>
    have ⟨newGood,newBuilt⟩ := lanes_content o msg key b (by omega) s r good built
    have value := ih (b+1) (endLanes o b s) (by omega)
      (lanes_post b (by omega) s _ r (lanes_supported o b s)).next newGood newBuilt
    simpa only [fixedLOuter,Nat.add_assoc,Nat.add_comm 1 k] using value

end CommitGolfCandidate.W64.Block
