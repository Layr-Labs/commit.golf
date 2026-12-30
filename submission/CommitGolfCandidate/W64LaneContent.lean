import CommitGolfCandidate.W64LaneLoop
import CommitGolfCandidate.W64BlockPairs

namespace CommitGolfCandidate.W64.Group
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Slots Pointers Seg Node
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode QuartetCommit.physicalHeap

theorem lane_supported (o : Oracle) (g l k : Nat) (s : MachineState) :
    laneEnd o g l k s∈support (laneTrace g l k s) := by
  apply writer_support (o.world.withAddCost Oracle.callCost) _ (laneEnd o g l k s,(63*k:Nat))
  change (_,_)∈support (o.run (laneTrace g l k s));rw [counted];simp

theorem lane_content (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (g l k : Nat) (s : MachineState)
    (lo : 65536≤g) (hi : g+k≤131072) (limit : l+k≤64)
    (r : Entry s g l none) (stride : s.getReg .x16=262144)
    (par : l%2=g%2) (inputs : ∀ j<k, ∀ n, 32≤n → n<64 → readBuffer s (unitAddr (g+j) n) 64 =
      Replay.children (QuartetCommit.physicalHeap o msg salts) (indexAt (g+j) n)) :
    ∀ j<k, ∀ i, i<11 → nodeDigest (laneEnd o g l k s) (g+j+indexSlot (g+j) i)=
      QuartetCommit.physicalHeap o msg salts (indexAt (g+j) (localNode i)) := by
  induction k generalizing g l s with
  | zero => intro j h;omega
  | succ k ih =>
    let u := endState o g l s
    have one := group_post g ⟨l,by omega⟩ s u (by omega) r (supported o g l s)
    have ne := next_entry g l s u lo r stride one (by omega)
    have st := (one.regs .x16 (by decide) (by decide) (by decide)).trans stride
    have pairs (j : Nat) (hj : j<k) (n : Nat) (a : 32≤n) (b : n<64) :
        readBuffer u (unitAddr (g+1+j) n) 64 =
        Replay.children (QuartetCommit.physicalHeap o msg salts) (indexAt (g+1+j) n) := by
      rw [one.outside _ _ (by unfold unitAddr replyStart unitBase unitFirst cellFirst unitStride;omega)
        (above (by omega) (by unfold unitAddr replyStart unitBase unitFirst cellFirst unitStride;omega)),
        show g+1+j=g+(j+1) by omega]
      exact inputs _ (by omega) _ a b
    intro j hj i hi₁
    change nodeDigest (laneEnd o (g+1) (l+1) k u) (g+j+indexSlot (g+j) i)=_
    cases j with
    | zero =>
      simp only [Nat.add_zero]
      have core := group_root o msg salts g ⟨l,by omega⟩ s lo (by omega) r (inputs 0 (by omega)) i hi₁
      rw [show indexSlot g i=indexSlot l i by unfold indexSlot stripe bridge;rw [par]]
      have later := lane_post (g+1) (l+1) k u _ (by omega) (by omega) (by omega) ne st (lane_supported o _ _ _ u)
      exact (later.outside _ 32 (by unfold treeWord indexSlot stripe bridge;split_ifs <;> omega)
        (fun j hj => untouched lo (by omega) (by omega) par (by omega) hi₁)).trans core
    | succ j =>
      rw [show g+(j+1)=g+1+j by omega]
      exact ih (g+1) (l+1) u (by omega) (by omega) (by omega) ne st (by omega) pairs j (by omega) i hi₁

end CommitGolfCandidate.W64.Group
