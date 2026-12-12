import CommitGolfCandidate.W64BlockEntry
import CommitGolfCandidate.W64LaneLoop
import CommitGolfCandidate.W64TileContent
import CommitGolfCandidate.W64Latch

namespace CommitGolfCandidate.W64.Block
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Seg Straight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

def parents (b : Nat) (s : MachineState) : Trace := do
  let t ← Group.laneTrace (firstG b) 0 64 (prepared s)
  return seq t restore

def endParents (o : Oracle) (b : Nat) (s : MachineState) :=
  seq (Group.laneEnd o (firstG b) 0 64 (prepared s)) restore

theorem counted_parents (o : Oracle) (b : Nat) (s : MachineState) :
    o.run (parents b s)=Pure.pure (endParents o b s,4032) := by
  rw [parents,oracle_run_bind,Group.counted,pure_bind]
  simp only [oracle_run_pure,pure_bind,endParents]

theorem msg_value (b : Nat) : wordAddress (entryWord (Tile.boundary b))=W (4152+4194304*(b+1)) := by
  have h : Tile.boundary b%4096=0 := by dsimp [Tile.boundary,Tile.first];omega
  have rk : rank (Tile.boundary b)=0 := by unfold rank;rw [h]
  rw [entryWord,ite_eq_left (by omega : rank (Tile.boundary b)≤1)]
  unfold wordAddress W;apply congrArg;dsimp [Tile.boundary,Tile.first,msgWord];omega

private theorem start_pc (s : MachineState) :
    (prepared s).pc=wordPC (GroupCode.startWord 0) := by unfold prepared; rw [seq_pc]; rfl

private theorem last_pc (b : Nat) (s t : MachineState)
    (post : Group.ManyPost (firstG b) 64 (prepared s) t) : t.pc=wordPC 193697 := by
  rw [post.pc,start_pc s];rfl

theorem parents_run (b : Nat) (hb : b<1024) (s : MachineState) (pc : s.pc=wordPC 181038)
    (r : PacketRegs s (Tile.boundary b)) : Runs Group.img s (parents b s) 12658 4032 := by
  let t := prepared s
  have ready := prologue_regs (prologueInput s) b hb (r.msg.trans (msg_value b)) r.selector r.s0
  have hi : firstG b+64≤131072 := by unfold firstG;omega
  have lo : 65536≤firstG b := by unfold firstG;omega
  have start := Group.lane_run (firstG b) 0 64 t lo hi (by decide) ready.1 ready.2 (start_pc s)
  have tail (u : MachineState) (hit : u∈support (Group.laneTrace (firstG b) 0 64 t)) :
      Runs Group.img u (Pure.pure (seq u restore)) restore.length 0 := by
    have post := Group.lane_post (firstG b) 0 64 t u lo hi (by decide) ready.1 ready.2 hit
    exact Straight.run _ _ _ ((last_pc b s u post) ▸ restore_site)
  have inner := Seg.compose start tail
  have prep := prepare_run s pc
  have both := Seg.compose (next:=fun u => do let v ← Group.laneTrace (firstG b) 0 64 u;pure (seq v restore))
    prep (by intro u eq;simp only [support_pure,Set.mem_singleton_iff] at eq;subst u;exact inner)
  have cost : (1+prologue.length)+(197*64+restore.length)=12658 := by decide
  simpa only [pure_bind,cost,parents] using both

theorem restore_readonly : ∀ r j, Cmd.save r j ∉ restore := by intro r j;simp [restore,loadOps,saved,nextOps,deriveOps]

structure ParentsPost (b : Nat) (s t : MachineState) : Prop where
  pc : t.pc=wordPC 193713
  regs : PacketRegs t (Tile.boundary b)
  frame : ParentFrame (memoryView s) (memoryView t)
  roots : ∀ n, 65536≤n → n<firstG b → nodeDigest t n=nodeDigest s n

private theorem read32 (a b : MachineState) (g : Nat)
    (eq : ∀ j<4, memoryView a (treeWord g+j)=memoryView b (treeWord g+j)) : nodeDigest a g=nodeDigest b g := by
  unfold nodeDigest
  apply aligned_buffer_eq _ _ _ (by decide)
  intro j hj
  rw [eq _ hj]
  have w := read_digest_word b (8*treeWord g) j (by omega) hj
  simpa only [memoryView,wordAddress,Nat.mul_add] using w.symm

theorem post (b : Nat) (hb : b<1024) (s t : MachineState)
    (r : PacketRegs s (Tile.boundary b)) (hit : t∈support (parents b s)) : ParentsPost b s t := by
  simp only [parents,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,hit,rfl⟩ := hit
  let p := prepared s
  have ready := prologue_regs (prologueInput s) b hb (r.msg.trans (msg_value b)) r.selector r.s0
  have lo : 65536≤firstG b := by unfold firstG;omega
  have hi : firstG b+64≤131072 := by unfold firstG;omega
  have gp := Group.lane_post (firstG b) 0 64 p u lo hi (by decide) ready.1 ready.2 hit
  have flat : (seq u restore).mem=u.mem := noStore u restore restore_readonly
  have restored : Saved s u := by
    intro x hx
    have j := x.2.isLt
    have before := saved_prologue (prologueInput s) x hx
    change memoryView u x.2.val=_
    rw [←read_word,gp.outside _ _ (by omega) (Or.inl (by unfold treeWord;omega)),read_word]
    exact before
  have regs (rr : Reg) (used : rr∈saved.map Prod.fst ∨ rr∈stable) :
      (seq u restore).getReg rr=s.getReg rr := by
    rcases used with h|h
    · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
      exact (restored_saved u x hx).trans (restored x hx)
    · have safe : ∀ rr∈stable, Reg.x10≠rr ∧ Reg.x12≠rr ∧ Reg.x14≠rr := by decide +kernel
      obtain ⟨a,b,c⟩ := safe _ h
      exact (stable_restore u rr h).trans ((gp.regs rr a b c).trans (stable_prologue (prologueInput s) rr h))
  have der (rr : Reg) (c : Word) (h : (Sym.sym restore).reg rr = .plus (.mem 20) (.val c)) :
      (seq u restore).getReg rr = s.getReg .x20 + c := by
    rw [Sym.reg u restore rr _ h]
    have e : u.getMem (wordAddress 20) = s.getReg .x20 := restored (.x20,20) (by decide)
    exact congrArg (· + c) e
  refine ⟨?_,?_,?_,?_⟩
  · rw [seq_pc,last_pc b s u gp];rfl
  · constructor
    · exact (regs .x10 (by decide)).trans r.msg
    · exact (regs .x20 (by decide)).trans r.s0
    · exact (der .x23 (signExtend12 (3872 : BitVec 12)) (by decide +kernel)).trans (by rw [r.s0]; decide +kernel)
    · exact (der .x25 (signExtend12 (3648 : BitVec 12)) (by decide +kernel)).trans (by rw [r.s0]; decide +kernel)
    · exact (der .x26 (signExtend12 (3424 : BitVec 12)) (by decide +kernel)).trans (by rw [r.s0]; decide +kernel)
    · exact (der .x27 (signExtend12 (112 : BitVec 12)) (by decide +kernel)).trans (by rw [r.s0]; decide +kernel)
    · exact (regs .x28 (by decide)).trans r.a1
    · exact (regs .x29 (by decide)).trans r.a2
    · exact (regs .x30 (by decide)).trans r.a3
    · exact (der .x8 (signExtend12 (2872 : BitVec 12)) (by decide +kernel)).trans (by rw [r.s0]; decide +kernel)
    · exact (der .x9 (signExtend12 (2648 : BitVec 12)) (by decide +kernel)).trans (by rw [r.s0]; decide +kernel)
    · exact (der .x18 (signExtend12 (2424 : BitVec 12)) (by decide +kernel)).trans (by rw [r.s0]; decide +kernel)
    · exact (der .x19 (signExtend12 (2200 : BitVec 12)) (by decide +kernel)).trans (by rw [r.s0]; decide +kernel)
    · exact (der .x21 (signExtend12 (2984 : BitVec 12)) (by decide +kernel)).trans (by rw [r.s0]; decide +kernel)
    · exact (der .x22 (signExtend12 (2760 : BitVec 12)) (by decide +kernel)).trans (by rw [r.s0]; decide +kernel)
    · exact (regs .x4 (by decide)).trans r.b2
    · exact (regs .x7 (by decide)).trans r.b3
    · exact (regs .x1 (by decide)).trans r.far
    · exact (regs .x2 (by decide)).trans r.close
    · exact (regs .x31 (by decide)).trans r.farOdd
    · exact (regs .x6 (by decide)).trans r.closeOdd
    · exact (regs .x3 (by decide)).trans r.link
    · exact (regs .x24 (by decide)).trans r.counter
    · exact (regs .x5 (by decide)).trans r.selector
    · exact Sym.reg u restore .x11 (.val 200) (by decide +kernel)
    · exact Sym.reg u restore .x13 (.val 1) (by decide +kernel)
    · exact (regs .x15 (by decide)).trans r.limit
  · intro w top low away
    change (seq u restore).mem _=_
    rw [flat]
    change memoryView u w=_
    rw [←read_word,gp.outside _ _ (by omega) (by unfold firstG treeWord at *;omega),read_word]
    exact outside (prologueInput s) prologue w low top
  · intro n lower upper
    rw [nodeDigest,read_buffer_memory_congr _ u flat,gp.outside _ _ (by unfold treeWord firstG at *;omega)
      (Or.inl (by unfold treeWord;omega))]
    apply read32 p s n
    intro j hj;exact outside (prologueInput s) prologue _ (by unfold treeWord;omega) (by unfold treeWord firstG at *;omega)

end CommitGolfCandidate.W64.Block
