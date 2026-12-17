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
attribute [local irreducible] QuartetCommit.physicalHeap readBuffer writeBits execute

def Built (o : Oracle) (msg : Message) (key : Key) (b : Nat) (s : MachineState) : Prop :=
  ∀ g, 65536≤g → g<firstG b → nodeDigest s g=QuartetCommit.physicalHeap o msg (chainSalts o key) g

theorem parents_supported (o : Oracle) (b : Nat) (s : MachineState) : endParents o b s∈support (parents b s) := by
  apply writer_support (o.world.withAddCost Oracle.callCost) _ (endParents o b s,(4032:Nat))
  change (_,_)∈support (o.run (parents b s));rw [counted_parents];simp

theorem parent_content (o : Oracle) (msg : Message) (key : Key) (b : Nat) (hb : b<1024) (s : MachineState)
    (pc : s.pc=wordPC 181038) (r : PacketRegs s (Tile.boundary b)) (bias : LowBias s)
    (good : Good o key msg s.getReg (memoryView s) (Tile.boundary b)) (old : Built o msg key b s) :
    let t:=endParents o b s
    Good o key msg t.getReg (memoryView t) (Tile.boundary b) ∧ Built o msg key (b+1) t := by
  intro t
  have atEnd := post b hb s t pc r bias (parents_supported o b s)
  have atB : Tile.boundary b≤16777216 := by dsimp [Tile.first,Tile.boundary];omega
  have align : Tile.boundary b%16384=0 := by dsimp [Tile.first,Tile.boundary];omega
  refine ⟨good_after_parents _ _ _ _ _ _ _ _ atB align good atEnd.frame,?_⟩
  let p := start s
  have hand := start_entry s b hb (r.msg.trans (msg_value b)) r.selector bias
  have cleaned : Good o key msg p.getReg (memoryView p) (Tile.boundary b) :=
    good_after_parents _ _ _ _ _ _ _ _ atB align good (fun w top low _ => start_outside s w low top)
  have atLeaf : Tile.boundary b=16384*(b+1) := by dsimp [Tile.first,Tile.boundary];omega
  rw [atLeaf] at cleaned
  have new_ := Group.lane_content o msg (chainSalts o key) (firstG b) 0 64 p
    (by unfold firstG;omega) (by unfold firstG;omega) (by decide) hand.1 hand.2
    (fun j hj n lo high => completed_inputs o msg key p b j n hb hj lo high cleaned)
  intro g lower upper
  by_cases earlier : g<firstG b
  · exact (atEnd.roots g lower earlier).trans (old g lower earlier)
  · let j:=g-firstG b
    have jh : j<64 := by dsimp [j];unfold firstG at *;omega
    have idx : firstG b+j=g := by dsimp [j];omega
    have value := new_ j jh
    rw [idx] at value
    let m := Group.laneEnd o (firstG b) 0 64 p
    have mem : t.mem=m.mem := (noStore (back m) restore restore_readonly).trans (back_mem m)
    exact (read_buffer_memory_congr t m mem (8*treeWord g) 32).trans value

end CommitGolfCandidate.W64.Block
