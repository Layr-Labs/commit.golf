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
def advance (lane : Nat) (s : MachineState) :=
  if GroupCode.bump lane=0 then s else execInstrBr s (.ADD .x14 .x14 .x16)

private theorem advance_mem (lane : Nat) (s : MachineState) : (advance lane s).mem=s.mem := by
  unfold advance
  split <;> rfl

private theorem advance_run (lane : Nat) (t : MachineState) (pc : Word) (atPC : t.pc=pc)
    (code : Listed img pc (trailer lane)) :
    Runs img t (pure (advance lane t)) (GroupCode.bump lane) 0 := by
  by_cases even : GroupCode.bump lane=0
  · rw [advance,if_pos even,even]
    simp [Runs,Execution.charge]
  · rw [trailer,if_neg even] at code
    rw [advance,if_neg even,GroupCode.bump_one lane even]
    exact Seg.move t atPC (.regs .x14 .x16 false) .x14 (listed_cons code).1

def groupTrace (g lane : Nat) (s : MachineState) : Trace := do
  let t ← walk g lane none (schedule lane) s
  return advance lane t

def endState (o : Oracle) (g lane : Nat) (s : MachineState) :=
  advance lane (fixed o g lane none (schedule lane) s)

theorem fixed_group (o : Oracle) (g lane : Nat) (s : MachineState) :
    o.run (groupTrace g lane s)=Pure.pure (endState o g lane s,63) := by
  rw [groupTrace,oracle_run_bind,fixed_walk,pure_bind]
  simp only [oracle_run_pure,pure_bind,Slots.call_count,Nat.add_zero,endState]

theorem supported (o : Oracle) (g lane : Nat) (s : MachineState) :
    endState o g lane s∈support (groupTrace g lane s) := by
  apply writer_support (o.world.withAddCost Oracle.callCost) _ (endState o g lane s,(63:Nat))
  change (_,_)∈support (o.run (groupTrace g lane s))
  rw [fixed_group];simp

theorem body_length : ∀ l : Fin 64, (body l.val none (schedule l.val)).length=196 := by decide +kernel

theorem execute_group_copy (c : Fin 4) (g : Nat) (l : Fin 64) (s : MachineState) (hi : g<131072)
    (entry : Entry s g l.val none) (pc : s.pc=wordPC (GroupCode.startWordCopy c.val l.val)) :
    Runs img s (groupTrace g l.val s) (GroupCode.width l.val) 63 := by
  have code := listed_schedule_copy c l
  rw [instructions_split,←pc] at code
  have both := listed_append code
  have a := walk_run img g l.val none (schedule l.val) s hi (bounds l.val) entry (live_addresses l) both.1
  have segment : Runs img s (groupTrace g l.val s) ((body l.val none (schedule l.val)).length+GroupCode.bump l.val) ((schedule l.val).length+0) := by
    apply compose a
    intro t h
    have e := walk_effect g l.val none (schedule l.val) s t hi (bounds l.val) entry (spread l.val) (live_addresses l) h
    exact advance_run l.val t _ e.pc both.2
  simpa only [body_length,Slots.call_count,GroupCode.width] using segment

theorem execute_group (g : Nat) (l : Fin 64) (s : MachineState) (hi : g<131072)
    (entry : Entry s g l.val none) (pc : s.pc=wordPC (GroupCode.startWord l.val)) :
    Runs img s (groupTrace g l.val s) (GroupCode.width l.val) 63 :=
  execute_group_copy ⟨0,by decide⟩ g l s hi entry pc

structure Post (g lane : Nat) (s t : MachineState) : Prop where
  pc : t.pc=s.pc+BitVec.ofNat 64 (4*GroupCode.width lane)
  regs : ∀ r : Reg, Reg.x10≠r → Reg.x12≠r → Reg.x14≠r → t.getReg r=s.getReg r
  reply : t.getReg .x14=s.getReg .x14+(if GroupCode.bump lane=0 then 0 else s.getReg .x16)
  outside : ∀ a n, a+n≤2^64 → Apart g lane a n →
    readBuffer t a n=readBuffer s a n
  /-- The lane ends with `x12` at its root, slot 0. -/
  root : t.getReg .x12=wordAddress (treeWord g)

theorem last_op (l : Nat) : lastOr none (schedule l)=some (.parent 1 0 0) := rfl

theorem group_post (g : Nat) (l : Fin 64) (s t : MachineState) (hi : g<131072) (r : Entry s g l.val none)
    (hit : t∈support (groupTrace g l.val s)) : Post g l.val s t := by
  simp only [groupTrace,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,h,rfl⟩ := hit
  have e := walk_effect g l.val none (schedule l.val) s u hi (bounds l.val) r (spread l.val) (live_addresses l) h
  constructor
  · by_cases even : GroupCode.bump l.val=0
    · rw [advance,if_pos even,e.pc,body_length,GroupCode.width,even] <;> rfl
    · rw [advance,if_neg even,GroupCode.width,GroupCode.bump_one l.val even]
      change u.pc+4=_
      rw [e.pc,body_length,BitVec.add_assoc] <;> rfl
  · intro q a b c
    unfold advance
    split
    · exact e.regs q a b
    · exact (move_keep u (.regs .x14 .x16 false) .x14 q c).trans (e.regs q a b)
  · by_cases even : GroupCode.bump l.val=0
    · simp only [advance, if_pos even, e.regs .x14 (by decide) (by decide)]
      exact (BitVec.add_zero _).symm
    · simp only [advance,if_neg even]
      change u.getReg .x14+u.getReg .x16=_
      rw [e.regs .x14 (by decide) (by decide),e.regs .x16 (by decide) (by decide)]
  · intro a n bound away
    exact (read_buffer_memory_congr (advance l.val u) u (advance_mem l.val u) a n).trans (e.outside a n bound away)
  · have ent := walk_entry g l.val none (schedule l.val) s u r (live_addresses l) h
    rw [last_op] at ent
    have x12 := ent.pointers .x12 (output (.parent 1 0 0)) rfl
    have keep12 : (advance l.val u).getReg .x12=u.getReg .x12 := by
      unfold advance
      split
      · rfl
      · exact move_keep u (.regs .x14 .x16 false) .x14 .x12 (by decide)
    rw [keep12,x12]
    show wordAddress (treeWord g)+BitVec.ofNat 64 (32*0)=wordAddress (treeWord g)
    simp

theorem group_root (o : Oracle) (msg : Message) (salts : CompleteSaltTape)
    (g : Nat) (l : Fin 64) (s : MachineState) (lo : 65536≤g) (hi : g<131072) (r : Entry s g l.val none)
    (pairs : ∀ n, 32≤n → n<64 → readBuffer s (unitAddr g n) 64 =
      Replay.children (QuartetCommit.physicalHeap o msg salts) (indexAt g n)) :
    ∀ i, i<9 → nodeDigest (endState o g l.val s) (g+indexSlot l.val i)=
      QuartetCommit.physicalHeap o msg salts (indexAt g (localNode i)) := by
  intro i hi₁
  let bank := fun j => readBuffer s (cellAddr (arena g) j) 32
  let inp := fun n => readBuffer s (unitAddr g n) 64
  have v : View s g inp bank := ⟨⟨by unfold arena treeWord;omega,fun _ _ => rfl⟩,fun _ _ _ => rfl⟩
  have view := walk_view o g l.val none (schedule l.val) s inp bank lo hi r (live_addresses l) (bounds l.val) (spread l.val) v
  let t := fixed o g l.val none (schedule l.val) s
  have root := view.cells.live (indexSlot l.val i) (by unfold indexSlot stripe;split <;> omega)
  have physical := physical_root l.val i hi₁ o msg salts g lo hi bank inp pairs
  have loc : cellAddr (arena g) (indexSlot l.val i)=8*treeWord (g+indexSlot l.val i) := by unfold cellAddr arena treeWord;omega
  unfold nodeDigest
  rw [read_buffer_memory_congr (endState o g l.val s) t (advance_mem l.val t),←loc]
  exact root.trans physical

end CommitGolfCandidate.W64.Group
