import CommitGolfCandidate.W64Outer
import CommitGolfCandidate.GroupedSeed

namespace CommitGolfCandidate.W64.Commit
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open Grouped (Key chainSalts wordPC)
open Seg Straight
set_option Elab.async false
set_option autoImplicit false
set_option pp.maxSteps 120
set_option maxRecDepth 1800
set_option maxHeartbeats 30000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode QuartetCommit.physicalHeap

private def commitLoader (layout : Layout) (capacity : Nat) (data_ : List Byte) (m : Message) : MachineState :=
  let canonical : Submission := ⟨⟨0,capacity⟩,layout,fun _ => ⟨[],data_⟩,fun _ => 0⟩
  canonical.initialState .commit m

private theorem fields (a : Submission) (m : Message) : a.initialState .commit m=
    commitLoader a.layout a.sizes.proof (a.image .commit).data m := rfl

private theorem loader_congr (a b : Submission) (sz : a.sizes=b.sizes) (lay : a.layout=b.layout)
    (data_ : (a.image .commit).data=(b.image .commit).data) (m : Message) :
    a.initialState .commit m=b.initialState .commit m := by
  rw [fields a m,fields b m,sz,lay,data_]

def loaded (m : Message) := K1Artifact.submission.initialState .commit m
private theorem sizes_eq : Artifact.submission.sizes=K1Artifact.submission.sizes :=
  Eq.trans (b:=(⟨5100273664,8959041024⟩ : Sizes)) rfl rfl
private theorem layout_eq : Artifact.submission.layout=K1Artifact.submission.layout :=
  Eq.trans (b:=⟨4096,4294971392,4294971424,9395245088,9529462880,13824430176⟩) rfl rfl
private theorem data_eq : (Artifact.submission.image .commit).data=(K1Artifact.submission.image .commit).data :=
  congrArg (ArtifactEncoding.decode 8) (show Artifact.commitData=K1Artifact.commitData from rfl)

section
attribute [local irreducible] Submission.initialState
theorem initial_eq (m : Message) : Artifact.submission.initialState .commit m=loaded m := by
  unfold loaded
  exact loader_congr Artifact.submission K1Artifact.submission sizes_eq layout_eq data_eq m
end

private theorem entry_of_layout (s : Submission) (m : Message) (a : s.layout.message=4096)
    (b : s.layout.commitment=4294971392) (c : s.layout.trapdoor=4294971424) :
    CommitEntry (s.initialState .commit m) := by
  refine ⟨rfl,?_,?_,?_⟩
  · change BitVec.ofNat 64 s.layout.message=_;rw [a];rfl
  · change BitVec.ofNat 64 s.layout.commitment=_;rw [b];rfl
  · change BitVec.ofNat 64 s.layout.trapdoor=_;rw [c];rfl

theorem abi (m : Message) : CommitEntry (loaded m) :=
  entry_of_layout K1Artifact.submission m rfl rfl rfl
def start (m : Message) (k : Key) := Grouped.readyState (loaded m) k

private theorem entry_of_live (s : MachineState) (v : Grouped.Live s 0) : Outer.At s 0 := by
  refine ⟨v.toPacketRegs,v.pc.trans ?_⟩
  decide +kernel

attribute [local irreducible] Grouped.readyState

theorem begin_regs (m : Message) (k : Key) : Outer.At (start m k) 0 := by
  exact entry_of_live (Grouped.readyState (loaded m) k) (Grouped.ready_live (loaded m) (abi m) k)

theorem begin_good (o : Oracle) (m : Message) (k : Key) :
    Grouped.Good o k m (start m k).getReg (memoryView (start m k)) (Tile.first 0) :=
  Grouped.initially_good o k m

theorem empty_roots (o : Oracle) (m : Message) (k : Key) (s : MachineState) :
    Block.Built o m k 0 s := by intro g lo hi;change g<65536 at hi;omega

end CommitGolfCandidate.W64.Commit
