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
set_option maxHeartbeats 600000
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
def start (m : Message) (k : Key) := Setup.bootState (loaded m) k

private def packetRegsList : List Reg := [
  .x10,.x20,.x23,.x25,.x26,.x27,.x28,.x29,.x30,.x8,.x9,.x18,.x19,.x21,.x22,.x4,.x7,
  .x1,.x2,.x31,.x6,.x3,.x24,.x5,.x11,.x13,.x15]

private theorem boot_keeps_packet (s : MachineState) (r : Reg) (h : r ∈ packetRegsList) :
    (seq s Setup.biasInitOps).getReg r = s.getReg r :=
  keep s Setup.biasInitOps r ((show ∀ q ∈ packetRegsList, ∀ c ∈ Setup.biasInitOps, dest c ≠ some q by decide +kernel) r h)

private theorem boot_bias (s : MachineState) (lim : s.getReg .x15 = 4294967296) :
    Block.LowBias (seq s Setup.biasInitOps) := by
  have b11 := Sym.low s Setup.biasInitOps 11 (.plus (.val 532744304) (.reg .x15)) (by decide +kernel)
  have b12 := Sym.low s Setup.biasInitOps 12 (.shl (.plus (.val 2101248) (.reg .x15)) 11) (by decide +kernel)
  change memoryView (seq s Setup.biasInitOps) 11 = 532744304 + s.getReg .x15 at b11
  change memoryView (seq s Setup.biasInitOps) 12 = (2101248 + s.getReg .x15) <<< (11:Nat) at b12
  rw [lim] at b11 b12
  exact ⟨b11.trans (by decide), b12.trans (by decide)⟩

private theorem boot_setPC_mem (u : MachineState) (p : Word) (w : Nat) :
    memoryView (u.setPC p) w = memoryView u w := MachineState.getMem_setPC

private theorem boot_setPC_pc (u : MachineState) (p : Word) : (u.setPC p).pc = p := by
  cases u; rfl

attribute [local irreducible] seq Grouped.readyState

private theorem entry_of_live (s : MachineState) (v : Grouped.Live s 0) :
    Outer.At ((seq s Setup.biasInitOps).setPC (wordPC 38)) 0 := by
  let t := (seq s Setup.biasInitOps).setPC (wordPC 38)
  have kp (r : Reg) (h : r ∈ packetRegsList) : t.getReg r = s.getReg r :=
    MachineState.getReg_setPC.trans (boot_keeps_packet s r h)
  have pr : Grouped.PacketRegs t (Tile.first 0) :=
    { msg := (kp .x10 (by decide)).trans v.msg
      s0 := (kp .x20 (by decide)).trans v.s0
      s1 := (kp .x23 (by decide)).trans v.s1
      s2 := (kp .x25 (by decide)).trans v.s2
      s3 := (kp .x26 (by decide)).trans v.s3
      a0 := (kp .x27 (by decide)).trans v.a0
      a1 := (kp .x28 (by decide)).trans v.a1
      a2 := (kp .x29 (by decide)).trans v.a2
      a3 := (kp .x30 (by decide)).trans v.a3
      o0 := (kp .x8 (by decide)).trans v.o0
      o1 := (kp .x9 (by decide)).trans v.o1
      o2 := (kp .x18 (by decide)).trans v.o2
      o3 := (kp .x19 (by decide)).trans v.o3
      b0 := (kp .x21 (by decide)).trans v.b0
      b1 := (kp .x22 (by decide)).trans v.b1
      b2 := (kp .x4 (by decide)).trans v.b2
      b3 := (kp .x7 (by decide)).trans v.b3
      far := (kp .x1 (by decide)).trans v.far
      close := (kp .x2 (by decide)).trans v.close
      farOdd := (kp .x31 (by decide)).trans v.farOdd
      closeOdd := (kp .x6 (by decide)).trans v.closeOdd
      link := (kp .x3 (by decide)).trans v.link
      counter := (kp .x24 (by decide)).trans v.counter
      selector := (kp .x5 (by decide)).trans v.selector
      size := (kp .x11 (by decide)).trans v.size
      primitive := (kp .x13 (by decide)).trans v.primitive
      limit := (kp .x15 (by decide)).trans v.limit }
  have hb0 := boot_bias s v.limit
  have hb : Block.LowBias t :=
    ⟨(boot_setPC_mem _ _ 11).trans hb0.1, (boot_setPC_mem _ _ 12).trans hb0.2⟩
  exact { toPacketRegs := pr, pc := boot_setPC_pc _ _, bias := hb }

theorem begin_regs (m : Message) (k : Key) : Outer.At (start m k) 0 :=
  entry_of_live (Grouped.readyState (loaded m) k) (Grouped.ready_live (loaded m) (abi m) k)

theorem begin_good (o : Oracle) (m : Message) (k : Key) :
    Grouped.Good o k m (start m k).getReg (memoryView (start m k)) (Tile.first 0) :=
  let rdy := Grouped.readyState (loaded m) k
  good_after_parents o k m rdy.getReg (start m k).getReg (memoryView rdy) (memoryView (start m k))
    0 (by decide) rfl (Grouped.initially_good o k m)
    (fun w top low _ => (boot_setPC_mem _ _ w).trans (Straight.outside rdy Setup.biasInitOps w low top))

theorem empty_roots (o : Oracle) (m : Message) (k : Key) (s : MachineState) :
    Block.Built o m k 0 s := by intro g lo hi;change g<65536 at hi;omega

end CommitGolfCandidate.W64.Commit
