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

/-- The prologue falls into a jump to the relocated lanes at word 236900. -/
def start (s : MachineState) := (seq s prologue).setPC (wordPC 236900)
/-- The last relocated lane jumps back to the restore block at word 193697. -/
def back (t : MachineState) := t.setPC (wordPC 193697)

def parents (b : Nat) (s : MachineState) : Trace := do
  let t ← Group.laneTrace (firstG b) 0 64 (start s)
  return seq (back t) restore

def endParents (o : Oracle) (b : Nat) (s : MachineState) :=
  seq (back (Group.laneEnd o (firstG b) 0 64 (start s))) restore

private theorem decodeBaseOf (w : BitVec 32) (op : Instr) (h : Manifest.decodeBase w=some op) :
    decodeInstruction w=some (.base op) := by
  unfold Manifest.decodeBase at h
  cases e : decodeInstruction w with
  | none => simp [e] at h
  | some v => cases v <;> simp_all

private theorem hop_fetch (s : MachineState) (pc : s.pc=wordPC 181089) :
    fetch Group.img s=some (.base (.JAL .x0 223244)) := by
  have word : Manifest.decodeBase (Artifact.commitCode.get 32 ⟨181089,by decide⟩) = some (.JAL .x0 223244) := by decide +kernel
  exact (W64.fetched Group.img Artifact.commitCode rfl s 181089 (by decide) (by decide) pc).trans (decodeBaseOf _ _ word)

private theorem ret_fetch (s : MachineState) (pc : s.pc=wordPC 251556) :
    fetch Group.img s=some (.base (.JAL .x0 1865716)) := by
  have word : Manifest.decodeBase (Artifact.commitCode.get 32 ⟨251556,by decide⟩) = some (.JAL .x0 1865716) := by decide +kernel
  exact (W64.fetched Group.img Artifact.commitCode rfl s 251556 (by decide) (by decide) pc).trans (decodeBaseOf _ _ word)

private theorem hop_run (s : MachineState) (pc : s.pc=wordPC 181089) :
    Runs Group.img s (Pure.pure (s.setPC (wordPC 236900))) 1 0 := by
  intro fuel
  have step : ordinaryStep s (.base (.JAL .x0 223244))=some (s.setPC (wordPC 236900)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pc];rfl
  rw [Nat.add_comm,execute_ordinary_step _ _ _ _ _ _ (hop_fetch s pc) step]
  simp [instructionCycles,Execution.charge]

private theorem ret_run (s : MachineState) (pc : s.pc=wordPC 251556) :
    Runs Group.img s (Pure.pure (back s)) 1 0 := by
  intro fuel
  have step : ordinaryStep s (.base (.JAL .x0 1865716))=some (back s) := by
    simp [back,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pc];rfl
  rw [Nat.add_comm,execute_ordinary_step _ _ _ _ _ _ (ret_fetch s pc) step]
  simp [instructionCycles,Execution.charge]

theorem back_mem (t : MachineState) : (back t).mem=t.mem := rfl

theorem start_reg (s : MachineState) (q : Reg) : (start s).getReg q=(seq s prologue).getReg q := by
  unfold start;simp only [MachineState.getReg_setPC]

theorem start_view (s : MachineState) (w : Nat) : memoryView (start s) w=memoryView (seq s prologue) w := by
  unfold start memoryView;exact MachineState.getMem_setPC

theorem start_entry (s : MachineState) (b : Nat) (hb : b<1024)
    (msg : s.getReg .x10=W (4152+4194304*(b+1))) (sel : s.getReg .x5=0) :
    Node.Entry (start s) (firstG b) 0 none ∧ (start s).getReg .x16=65536 := by
  have h := prologue_regs s b hb msg sel
  have key : ∀ q, (start s).getReg q=(seq s prologue).getReg q := start_reg s
  exact ⟨⟨fun r x e => (key r).trans (h.1.pointers r x e),(key _).trans h.1.sel,(key _).trans h.1.width,
    (key _).trans h.1.kind,(key _).trans h.1.mask⟩,(key _).trans h.2⟩

theorem counted_parents (o : Oracle) (b : Nat) (s : MachineState) :
    o.run (parents b s)=Pure.pure (endParents o b s,4032) := by
  rw [parents,oracle_run_bind,Group.counted,pure_bind]
  simp only [oracle_run_pure,pure_bind,endParents]

theorem msg_value (b : Nat) : wordAddress (entryWord (Tile.boundary b))=W (4152+4194304*(b+1)) := by
  have h : Tile.boundary b%4096=0 := by dsimp [Tile.boundary,Tile.first];omega
  have rk : rank (Tile.boundary b)=0 := by unfold rank;rw [h]
  rw [entryWord,ite_eq_left (by omega : rank (Tile.boundary b)≤1)]
  unfold wordAddress W;apply congrArg;dsimp [Tile.boundary,Tile.first,msgWord];omega

private theorem prologue_pc (s : MachineState) (pc : s.pc=wordPC 181038) :
    (seq s prologue).pc=wordPC 181089 := by rw [seq_pc,pc];rfl

private theorem start_pc (s : MachineState) :
    (start s).pc=wordPC (GroupCode.startWord 0) := rfl

private theorem last_pc (b : Nat) (s t : MachineState)
    (post : Group.ManyPost (firstG b) 64 (start s) t) : t.pc=wordPC 251556 := by
  rw [post.pc,start_pc s];rfl

theorem parents_run (b : Nat) (hb : b<1024) (s : MachineState) (pc : s.pc=wordPC 181038)
    (r : PacketRegs s (Tile.boundary b)) : Runs Group.img s (parents b s) 14726 4032 := by
  let t := start s
  have ready := start_entry s b hb (r.msg.trans (msg_value b)) r.selector
  have hi : firstG b+64≤131072 := by unfold firstG;omega
  have lo : 65536≤firstG b := by unfold firstG;omega
  have lanes := Group.lane_run (firstG b) 0 64 t lo hi (by decide) ready.1 ready.2 (start_pc s)
  have tail (u : MachineState) (hit : u∈support (Group.laneTrace (firstG b) 0 64 t)) :
      Runs Group.img u (Pure.pure (seq (back u) restore)) (1+restore.length) 0 := by
    have post := Group.lane_post (firstG b) 0 64 t u lo hi (by decide) ready.1 ready.2 hit
    have c := Seg.compose (next:=fun v => Pure.pure (seq v restore)) (ret_run u (last_pc b s u post))
      (by intro v eq;simp only [support_pure,Set.mem_singleton_iff] at eq;subst v
          have bp : (back u).pc=wordPC 193697 := by unfold back MachineState.setPC;rfl
          exact Straight.run _ _ _ (bp ▸ restore_site))
    simpa only [pure_bind,Nat.zero_add] using c
  have inner := Seg.compose lanes tail
  have prep := Straight.run _ s prologue (pc ▸ prologue_site)
  have hop := Seg.compose prep (next:=fun u => Pure.pure (u.setPC (wordPC 236900)))
    (by intro u eq;simp only [support_pure,Set.mem_singleton_iff] at eq;subst u;exact hop_run _ (prologue_pc s pc))
  rw [pure_bind] at hop
  have both := Seg.compose (next:=fun u => Group.laneTrace (firstG b) 0 64 u >>= fun v => Pure.pure (seq (back v) restore))
    hop (by intro u eq;simp only [support_pure,Set.mem_singleton_iff] at eq;subst u;exact inner)
  rw [pure_bind] at both
  have cost : prologue.length+1+(229*64+(1+restore.length))=14726 := by decide
  rw [cost] at both
  exact both

theorem restore_readonly : ∀ r j, Cmd.save r j ∉ restore := by intro r j;simp [restore,loadOps,saved,nextOps]

structure ParentsPost (b : Nat) (s t : MachineState) : Prop where
  pc : t.pc=wordPC 193714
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

theorem post (b : Nat) (hb : b<1024) (s t : MachineState) (pc : s.pc=wordPC 181038)
    (r : PacketRegs s (Tile.boundary b)) (hit : t∈support (parents b s)) : ParentsPost b s t := by
  simp only [parents,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,hit,rfl⟩ := hit
  let p := start s
  have ready := start_entry s b hb (r.msg.trans (msg_value b)) r.selector
  have lo : 65536≤firstG b := by unfold firstG;omega
  have hi : firstG b+64≤131072 := by unfold firstG;omega
  have gp := Group.lane_post (firstG b) 0 64 p u lo hi (by decide) ready.1 ready.2 hit
  have flat : (seq (back u) restore).mem=u.mem := noStore (back u) restore restore_readonly
  have restored : Saved s u := by
    intro x hx
    have j := x.2.isLt
    have before := saved_prologue s x hx
    change memoryView u x.2.val=_
    rw [←read_word,gp.outside _ _ (by omega) (Or.inl (by unfold treeWord;omega)),read_word]
    exact (start_view s _).trans before
  have regs (rr : Reg) (used : rr∈saved.map Prod.fst ∨ rr∈stable) :
      (seq (back u) restore).getReg rr=s.getReg rr := by
    rcases used with h|h
    · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
      exact (restored_saved (back u) x hx).trans (restored x hx)
    · have safe : ∀ rr∈stable, Reg.x10≠rr ∧ Reg.x12≠rr ∧ Reg.x14≠rr := by decide +kernel
      obtain ⟨a,b,c⟩ := safe _ h
      exact (stable_restore (back u) rr h).trans ((gp.regs rr a b c).trans ((start_reg s rr).trans (stable_prologue s rr h)))
  refine ⟨?_,?_,?_,?_⟩
  · rw [seq_pc];rfl
  · constructor
    · exact (regs .x10 (by decide)).trans r.msg
    · exact (regs .x20 (by decide)).trans r.s0
    · exact (regs .x23 (by decide)).trans r.s1
    · exact (regs .x25 (by decide)).trans r.s2
    · exact (regs .x26 (by decide)).trans r.s3
    · exact (regs .x27 (by decide)).trans r.a0
    · exact (regs .x28 (by decide)).trans r.a1
    · exact (regs .x29 (by decide)).trans r.a2
    · exact (regs .x30 (by decide)).trans r.a3
    · exact (regs .x8 (by decide)).trans r.o0
    · exact (regs .x9 (by decide)).trans r.o1
    · exact (regs .x18 (by decide)).trans r.o2
    · exact (regs .x19 (by decide)).trans r.o3
    · exact (regs .x21 (by decide)).trans r.b0
    · exact (regs .x22 (by decide)).trans r.b1
    · exact (regs .x4 (by decide)).trans r.b2
    · exact (regs .x7 (by decide)).trans r.b3
    · exact (regs .x1 (by decide)).trans r.far
    · exact (regs .x2 (by decide)).trans r.close
    · exact (regs .x31 (by decide)).trans r.farOdd
    · exact (regs .x6 (by decide)).trans r.closeOdd
    · exact (regs .x3 (by decide)).trans r.link
    · exact (regs .x24 (by decide)).trans r.counter
    · exact (regs .x5 (by decide)).trans r.selector
    · exact Sym.reg (back u) restore .x11 (.val 200) (by decide +kernel)
    · exact Sym.reg (back u) restore .x13 (.val 1) (by decide +kernel)
    · exact (regs .x15 (by decide)).trans r.limit
  · intro w top low away
    change (seq (back u) restore).mem _=_
    rw [flat]
    change memoryView u w=_
    rw [←read_word,gp.outside _ _ (by omega) (by unfold firstG treeWord at *;omega),read_word]
    exact (start_view s w).trans (outside s prologue w low top)
  · intro n lower upper
    rw [nodeDigest,read_buffer_memory_congr _ u flat,gp.outside _ _ (by unfold treeWord firstG at *;omega)
      (Or.inl (by unfold treeWord;omega))]
    apply read32 p s n
    intro j hj;exact (start_view s _).trans (outside s prologue _ (by unfold treeWord;omega) (by unfold treeWord firstG at *;omega))

end CommitGolfCandidate.W64.Block
