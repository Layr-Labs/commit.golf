import CommitGolfCandidate.K3CUSerial

namespace CommitGolfCandidate.W64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 600000
attribute [local irreducible] readBuffer ArtifactEncoding.decode rootPrefix

theorem serializeAux (parents : MachineState) (heap : Nat → BitVec 256)
    (o : Oracle) (d : DigestTape) (k : BitVec 192) (res : Execution)
    (state : res.state=rootPrefix parents 10) (heapReg : parents.getReg .x9=4294971424)
    (outReg : parents.getReg .x8=4294971392)
    (lower : ∀ n, 0<n → n<131072 → nodeDigest parents n=heap n)
    (ready : Grouped.TailReady o d k (memoryView parents)) :
    let out := Grouped.actual.readCommit res
    out.1=heap 1 ∧
    (∀ n, 0<n → n<131072 → Opening.trapdoorHeap (s:=Grouped.actual) out.2 n=heap n) ∧
    (∀ g, g<4194304 → Grouped.trapdoorGroupReply out.2 g=o.permutation (quartetEncode (Quartet.quartetPayload d g))) ∧
    (∀ j : Fin 3, Grouped.savedKey out.2 j=k.extractLsb' (64*j.val) 64) := by
  let complete := fun n => if n<131072 then heap n else nodeDigest parents n
  have content : Grouped.TailContent parents complete (memoryView parents) 0 := by
    constructor
    · intro n pos _
      dsimp only [complete]
      split
      · next h => exact lower n pos h
      · rfl
    · intro _ _ _;rfl
  obtain ⟨commit, nodes, replies, key⟩ := Grouped.k3_serialize parents complete _ o d k res
    state heapReg outReg content ready
  refine ⟨commit,?_,replies,key⟩
  intro n pos small
  simpa only [complete,ite_eq_left small] using nodes n pos (by omega)

end CommitGolfCandidate.W64
