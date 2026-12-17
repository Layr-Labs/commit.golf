import CommitGolfCandidate.W64Tile
import CommitGolfCandidate.W64LeafFrame
import CommitGolfCandidate.GroupedSeededLeaves
import CommitGolfCandidate.K3CUSerial

namespace CommitGolfCandidate.W64.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.Grouped TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
attribute [local irreducible] readBuffer scan fixedScan fixedLeaf runOps plan

abbrev boundary (b : Nat) := first b + 16384

def fixedLeaves (o : Oracle) (b : Nat) (s : MachineState) :=
  (plan (lastSlot b)).foldl (fixedStep o) (fixedScan o 16383 (first b) s)

theorem counted_leaves (o : Oracle) (b : Nat) (hb : b<1024) (s : MachineState) :
    o.run (leaves b s)=pure (fixedLeaves o b s,38356) := by
  rw [leaves,oracle_run_bind,fixed_scan_run o 16383 (first b) s (by dsimp [first,N];omega),pure_bind]
  dsimp only
  rw [fixed_ops,pure_bind]
  exact congrArg Pure.pure (Prod.ext rfl (cost b hb).2.1)

theorem fixed_supported (o : Oracle) (b : Nat) (hb : b<1024) (s : MachineState) :
    fixedLeaves o b s∈support (leaves b s) := by
  apply writer_support (o.world.withAddCost Oracle.callCost) _ (fixedLeaves o b s,(38356:Nat))
  change (_,_)∈support (o.run (leaves b s))
  rw [counted_leaves _ _ hb];simp

private theorem atPC (t : MachineState) (pc : Word) (i : Nat) (r : PacketRegs (t.setPC pc) i) : PacketRegs t i := by
  cases r
  constructor <;> assumption

theorem final_regs (b : Nat) (hb : b<1024) (s t : MachineState) (r : Live s (first b))
    (reach : t∈support (leaves b s)) : PacketRegs t (boundary b) := by
  rw [leaves, mem_support_bind_iff] at reach
  obtain ⟨u,hit,h⟩ := reach
  have live := scan_post 16383 (first b) s u (by dsimp [first,N];omega) r hit
  let i := lastSlot b
  have tstep : t.setPC (startPC (i+1))∈support (stepTrace u i) := by
    simp only [stepTrace,mem_support_bind_iff,support_pure,Set.mem_singleton_iff]
    exact ⟨t,h,rfl⟩
  have e := step_live u i (by dsimp [i,lastSlot,first,N];omega) live (t.setPC (startPC (i+1))) tstep
  have ix : boundary b=i+1 := (Nat.add_assoc (first b) 16383 1).symm
  exact ix.symm ▸ atPC t (startPC (i+1)) (i+1) e.toPacketRegs

private theorem mid_live (o : Oracle) (b : Nat) (hb : b<1024) (s : MachineState) (r : Live s (first b)) :
    Live (fixedScan o 16383 (first b) s) (lastSlot b) := by
  have bd : first b+16383 ≤ N := by dsimp [first,N];omega
  apply scan_post 16383 (first b) s _ bd r
  apply writer_support (o.world.withAddCost Oracle.callCost) _ (fixedScan o 16383 (first b) s, Q (lastSlot b)-Q (first b))
  change (_,_)∈support (o.run (scan 16383 (first b) s))
  rw [fixed_scan_run _ _ _ _ bd];simp

theorem final_good (o : Oracle) (m : Message) (k : Key) (b : Nat) (hb : b<1024) (s : MachineState)
    (r : Live s (first b)) (good : Good o k m s.getReg (memoryView s) (first b)) :
    let t := fixedLeaves o b s
    Good o k m t.getReg (memoryView t) (boundary b) := by
  have good' := scan_content o k m 16383 (first b) s (by dsimp [first,N];omega) r good
  exact fixed_packet_good o k m _ ⟨lastSlot b,by dsimp [lastSlot,first,LENGTH,LOG_LENGTH];omega⟩
    (mid_live o b hb s r).toPacketRegs good'

theorem keep_root (o : Oracle) (b : Nat) (hb : b<1024) (s : MachineState) (r : Live s (first b))
    (g : Nat) (lo : 65536≤g) (hi : g<131072) : nodeDigest (fixedLeaves o b s) g=nodeDigest s g := by
  unfold nodeDigest
  apply aligned_buffer_eq _ _ _ (by decide)
  intro j hj
  have w : memoryView (fixedLeaves o b s) (treeWord g+j)=memoryView s (treeWord g+j) := by
    let mid := fixedScan o 16383 (first b) s
    have small : 537133572≤treeWord g+j := by unfold treeWord;omega
    have top : treeWord g+j<537395784 := by change j<4 at hj;unfold treeWord;omega
    have f := (fixed_leaf_keeps_arena o mid (lastSlot b) _ (by dsimp [lastSlot,first,N];omega)
      (mid_live o b hb s r).toPacketRegs small top).trans
      (scan_keeps_arena o s 16383 (first b) _ (by dsimp [first,N];omega) r small top)
    simpa only [fixedLeaf,latchReg,memoryView,MachineState.getMem_setPC,fixedLeaves,mid] using f
  rw [w]
  have eq := read_digest_word s (8*treeWord g) j (by omega) (by omega)
  simpa only [memoryView,wordAddress,Nat.mul_add] using eq.symm


theorem leaves_keep_low (b : Nat) (hb : b < 1024) (s t : MachineState)
    (reach : t ∈ support (leaves b s)) (w : Nat) (hw : w < 32) : memoryView t w = memoryView s w := by
  rw [leaves,mem_support_bind_iff] at reach
  obtain ⟨u,hu,ht⟩ := reach
  exact (packet_support_keeps_low (lastSlot b) (by dsimp [lastSlot,first,N];omega) u t ht w hw).trans
    (scan_support_keeps_low 16383 (first b) (by dsimp [first,N];omega) s u hu w hw)

end CommitGolfCandidate.W64.Tile
