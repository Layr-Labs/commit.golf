import CommitGolfCandidate.W64CommitBoundary
import CommitGolfCandidate.W64UpperLevels
import CommitGolfCandidate.W64RootCopy

namespace CommitGolfCandidate.W64.Commit
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open Grouped (Key chainSalts wordPC)
open Seg Straight
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 5000
set_option pp.maxSteps 150
set_option maxHeartbeats 202048
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode QuartetCommit.physicalHeap
attribute [local irreducible] Outer.outer Outer.fixedOuter Block.louter Block.fixedLOuter Upper.levels Upper.finalState Grouped.readyState rootPrefix

/-- Enter the six-copy loop at copy two, leaving four tiles in the initial pass. -/
def laneStart (s : MachineState) := (seq s Block.initOps).setPC (wordPC 206195)

def lanePhase (s : MachineState) : Trace := Block.louter 0 1024 (laneStart s)
def phase (s : MachineState) := Upper.levels 16 (upperStart s)
def body (m : Message) (k : Key) : Trace := Outer.outer 0 1024 (start m k) >>= fun s => lanePhase s >>= phase
def mid (o : Oracle) (m : Message) (k : Key) := Outer.fixedOuter o 0 1024 (start m k)
def stage (o : Oracle) (m : Message) (k : Key) := Block.fixedLOuter o 0 1024 (laneStart (mid o m k))
def terminal (o : Oracle) (m : Message) (k : Key) := Upper.finalState o 16 (upperStart (stage o m k))
def output (s : MachineState) : Execution := ⟨.success,rootPrefix s 10,502897370,43470847⟩

theorem init_lat (s : MachineState) (r : Outer.At s 1024) : Block.LAt (laneStart s) 0 := by
  have slot : s.getReg .x20=Block.W 4831838256 := r.s0
  have h := Block.init_regs s slot r.selector r.limit r.counter
  have keep (q : Reg) : (laneStart s).getReg q=(seq s Block.initOps).getReg q :=
    MachineState.getReg_setPC
  refine ⟨?_,(keep _).trans h.2.1,(keep _).trans h.2.2.1,(keep _).trans h.2.2.2,rfl⟩
  have e := h.1
  refine ⟨?_,(keep _).trans e.sel,(keep _).trans e.width,(keep _).trans e.kind,
    (keep _).trans e.mask,by rw [keep];exact e.low⟩
  intro q x hx
  exact (keep q).trans (e.pointers q x hx)

private theorem lane_enter (s : MachineState) (pc : s.pc=wordPC 181073) :
    Runs Group.img s (Pure.pure (s.setPC (wordPC 206195))) 1 0 := by
  have code := W64.lane_enter_fetch s pc
  have step : ordinaryStep s (.base (.JAL .x0 100488))=some (s.setPC (wordPC 206195)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pc] <;> rfl
  apply deterministic
  intro fuel
  rw [Nat.add_comm 1 fuel,execute_ordinary_step Group.img _ s _ _ true code step] <;> rfl

theorem init_run (s : MachineState) (r : Outer.At s 1024) :
    Runs Group.img s (Pure.pure (laneStart s)) 34 0 := by
  have pc : s.pc=wordPC 181040 := by rw [r.pc];rfl
  have setup : Runs Group.img s (Pure.pure (seq s Block.initOps)) 33 0 :=
    Straight.run Group.img s Block.initOps (show Listed Group.img s.pc (ops Block.initOps) from pc ▸ Block.init_site)
  have jump := lane_enter (seq s Block.initOps) (by rw [seq_pc,pc];rfl)
  have all := compose (n:=1) (q:=0) (next:=fun _ => Pure.pure (laneStart s)) setup (by
    intro u h;simp only [support_pure,Set.mem_singleton_iff] at h;subst u;exact jump)
  simpa only [pure_bind] using all

private theorem phase_run (s : MachineState) (r : Block.LAt s 1024) :
    Runs Group.img s (phase s) (5+Upper.stepTotal 16) (Upper.callTotal 16) := by
  have b := Upper.run_all 16 (upperStart s) (by decide) (upper_regs s r) (fun _ => upper_cursor s r) (upper_pc s r)
  have c := compose (next:=Upper.levels 16) (run_init s r) (by
    intro u h;simp only [support_pure,Set.mem_singleton_iff] at h;subst u;exact b)
  simpa only [Nat.zero_add,pure_bind,phase] using c

private theorem lanes_phase_run (s : MachineState) (r : Outer.At s 1024) :
    Runs Group.img s (lanePhase s >>= phase) (34+Block.lsteps 0 1024+(5+Upper.stepTotal 16))
      (4032*1024+Upper.callTotal 16) := by
  have i := init_run s r
  have l := Block.louter_run 0 1024 (laneStart s) (by decide) (init_lat s r)
  have il := compose (next:=Block.louter 0 1024) i (by
    intro u h;simp only [support_pure,Set.mem_singleton_iff] at h;subst u;exact l)
  rw [pure_bind,Nat.zero_add] at il
  exact compose il (fun t h => phase_run t (Block.louter_post 0 1024 _ t (by decide) (init_lat s r) h))

theorem body_run (m : Message) (k : Key) :
    Runs Group.img (start m k) (body m k) 198601389 43470847 := by
  have a:=Outer.outer_run 0 1024 (start m k) (by decide) (begin_regs m k)
  have b := compose a (fun t h => lanes_phase_run t (Outer.outer_post 0 1024 (start m k) t (by decide) (begin_regs m k) h))
  rw [Upper.totals.1,Upper.totals.2,show Outer.steps 0 1024=185346047 by decide,
    show Block.lsteps 0 1024=12861952 by decide] at b
  exact b

theorem body_post (m : Message) (k : Key) (t : MachineState) (hit : t∈support (body m k)) :
    Upper.BaseRegs t ∧ t.pc=wordPC 261995 := by
  rw [body,mem_support_bind_iff] at hit
  obtain ⟨s,hs,h⟩:=hit
  have r:=Outer.outer_post 0 1024 (start m k) s (by decide) (begin_regs m k) hs
  rw [mem_support_bind_iff] at h
  obtain ⟨u,hu,h⟩:=h
  have ru := Block.louter_post 0 1024 _ u (by decide) (init_lat s r) (by
    simpa only [lanePhase] using hu)
  exact Upper.post_all 16 (upperStart u) t (by decide) (upper_regs u ru) (fun _ => upper_cursor u ru) (upper_pc u ru) h

theorem counted_body (o : Oracle) (m : Message) (k : Key) :
    o.run (body m k)=pure (terminal o m k,43470847) := by
  rw [body,oracle_run_bind,Outer.counted_outer _ _ _ _ (by decide),pure_bind]
  dsimp only [lanePhase,phase]
  rw [oracle_run_bind,Block.counted_louter,pure_bind]
  dsimp only [phase]
  rw [Upper.counted_all o 16 _ (by decide),pure_bind,Upper.totals.2]
  simp only [pure_bind]
  apply congrArg Pure.pure
  apply Prod.ext
  · simp only [terminal,stage,mid]
  · simp only [Nat.reduceMul,Nat.reduceAdd]

end CommitGolfCandidate.W64.Commit
