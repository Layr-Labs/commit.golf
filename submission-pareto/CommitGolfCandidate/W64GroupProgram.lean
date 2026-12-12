import CommitGolfCandidate.W64GroupValue

namespace CommitGolfCandidate.W64.Group
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Slots Pointers Seg Node Cells
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

abbrev img := Artifact.submission.image .commit
def advance (s : MachineState) := execInstrBr s (.ADD .x14 .x14 .x16)
def groupTrace (g lane : Nat) (s : MachineState) : Trace := do
  let t ← walk g lane none schedule s
  return advance t

def endState (o : Oracle) (g lane : Nat) (s : MachineState) :=
  advance (fixed o g lane none schedule s)

theorem fixed_group (o : Oracle) (g lane : Nat) (s : MachineState) :
    o.run (groupTrace g lane s)=Pure.pure (endState o g lane s,63) := by
  rw [groupTrace,oracle_run_bind,fixed_walk,pure_bind]
  simp only [oracle_run_pure,pure_bind,Slots.call_count,Nat.add_zero,endState]

theorem supported (o : Oracle) (g lane : Nat) (s : MachineState) :
    endState o g lane s∈support (groupTrace g lane s) := by
  apply writer_support (o.world.withAddCost Oracle.callCost) _ (endState o g lane s,(63:Nat))
  change (_,_)∈support (o.run (groupTrace g lane s))
  rw [fixed_group];simp

theorem body_length : ∀ l : Fin 64, (body l.val none schedule).length=196 := by decide +kernel

theorem execute_group (g : Nat) (l : Fin 64) (s : MachineState) (hi : g<131072)
    (entry : Entry s g l.val none) (pc : s.pc=wordPC (GroupCode.startWord l.val)) :
    Runs img s (groupTrace g l.val s) 197 63 := by
  have code := listed_schedule l
  rw [instructions_split,←pc] at code
  have both := listed_append code
  have a := walk_run img g l.val none schedule s hi bounds entry (live_addresses l) both.1
  have segment : Runs img s (groupTrace g l.val s) ((body l.val none schedule).length+1) (schedule.length+0) := by
    apply compose a
    intro t h
    have e := walk_effect g l.val none schedule s t hi bounds entry (live_addresses l) h
    exact Seg.move t e.pc (.regs .x14 .x16 false) .x14 (listed_cons both.2).1
  simpa only [body_length,Slots.call_count] using segment

structure Post (g : Nat) (s t : MachineState) : Prop where
  pc : t.pc=s.pc+788
  regs : ∀ r : Reg, Reg.x10≠r → Reg.x12≠r → Reg.x14≠r → t.getReg r=s.getReg r
  reply : t.getReg .x14=s.getReg .x14+s.getReg .x16
  outside : ∀ a n, a+n≤2^64 → (a+n≤8*treeWord g ∨ 8*(treeWord g+72)≤a) →
    readBuffer t a n=readBuffer s a n

theorem group_post (g : Nat) (l : Fin 64) (s t : MachineState) (hi : g<131072) (r : Entry s g l.val none)
    (hit : t∈support (groupTrace g l.val s)) : Post g s t := by
  simp only [groupTrace,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,h,rfl⟩ := hit
  have e := walk_effect g l.val none schedule s u hi bounds r (live_addresses l) h
  constructor
  · change u.pc+4=_
    rw [e.pc,body_length,BitVec.add_assoc];rfl
  · intro q a b c
    exact (move_keep u (.regs .x14 .x16 false) .x14 q c).trans (e.regs q a b)
  · change u.getReg .x14+u.getReg .x16=_
    rw [e.regs .x14 (by decide) (by decide),e.regs .x16 (by decide) (by decide)]
  · intro a n bound away
    exact (read_buffer_memory_congr (advance u) u rfl a n).trans (e.outside a n bound away)

theorem group_root (o : Oracle) (msg : Message) (salts : CompleteSaltTape)
    (g : Nat) (l : Fin 64) (s : MachineState) (lo : 65536≤g) (hi : g<131072) (r : Entry s g l.val none)
    (pairs : ∀ n, 32≤n → n<64 → readBuffer s (unitAddr g n) 64 =
      Replay.children (QuartetCommit.physicalHeap o msg salts) (indexAt g n)) :
    nodeDigest (endState o g l.val s) g=QuartetCommit.physicalHeap o msg salts g := by
  let bank := fun j => readBuffer s (cellAddr (arena g) j) 32
  let inp := fun n => readBuffer s (unitAddr g n) 64
  have v : View s g inp bank := ⟨⟨by unfold arena treeWord;omega,fun _ _ => rfl⟩,fun _ _ _ => rfl⟩
  have view := walk_view o g l.val none schedule s inp bank lo hi r (live_addresses l) bounds v
  let t := fixed o g l.val none schedule s
  have root := view.cells.live 0 (by decide)
  have physical := physical_root o msg salts g lo hi bank inp pairs
  have loc : cellAddr (arena g) 0=8*treeWord g := by simp [cellAddr,arena]
  unfold nodeDigest
  rw [read_buffer_memory_congr (endState o g l.val s) t rfl,←loc]
  exact root.trans physical

end CommitGolfCandidate.W64.Group
