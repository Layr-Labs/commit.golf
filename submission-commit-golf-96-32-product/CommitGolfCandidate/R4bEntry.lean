import CommitGolfCandidate.R4bRows
import CommitGolfCandidate.R4bImage
import CommitGolfCandidate.S4BranchRun
namespace CommitGolfCandidate.R4b
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate.S4
open Open (initial resumeState setup)
open Machine (W Runs proofBase indexBase byte)
open Late (pcAt)

private theorem entryJump : Machine.directs .opening 16373 16377 := by decide +kernel

attribute [local irreducible] Machine.Sym.evaluated setup

theorem enter (td : Late.Trapdoor) (ps : Positions) (batch : ps.card=128) (start : MachineState) (ready : Open.ReadyAtOne td ps start) :
    ∃ s,Runs .opening start s 21 21 ∧ s.pc=pcAt 16377 ∧ Frame td ps 0 0 s := by
  have at0 : start.pc=pcAt (Open.entrySite true):=by simpa [Open.entrySite,batch] using ready.pc
  obtain ⟨run,atEnd,same,ptr,three,ix,buf,flags,_⟩:=Open.entrySetup true start at0
  let w:=setup true start
  have wb : w.getReg .x15=W proofBase:=buf.trans (by exact (ready.regs .x15 (by simp)).trans rfl)
  have wo : w.getReg .x19=W proofBase:=ptr.trans (by exact (ready.regs .x15 (by simp)).trans rfl)
  have wi : w.getReg .x13=W indexBase:=ix.trans (by exact (ready.regs .x13 (by simp)).trans rfl)
  obtain ⟨flag,one⟩:=flags rfl
  obtain ⟨code,nz,noReads,len,cycles⟩:=initValid
  obtain ⟨steps,spec,memEnd,endPC⟩:=Machine.evalMath .opening initOps 16357 16373 w atEnd code
    (fun op h=>bne_iff_ne.mp (List.all_eq_true.mp nz op h)) (by intro a ha;rw [noReads] at ha;cases ha)
  let u:=Machine.Sym.evaluated initOps w
  let t:=u.setPC (pcAt 16377)
  have jump : Runs .opening u t 1 1 := Machine.jump .opening 16373 16377 u endPC entryJump
  have get (r : Reg) : t.getReg r=(setupValue r).eval w := by
    change (u.setPC (pcAt 16377)).getReg r = _
    rw [MachineState.getReg_setPC, spec r, initRegs r]
  have memEq : t.mem=start.mem := by
    change u.mem=start.mem
    exact memEnd.trans same
  have consts : Agree (fixed 0) t:=by
    intro r n h;rw [get];cases r <;> simp only [fixed,Option.some.injEq,reduceCtorEq] at h
    all_goals subst n;first | rfl | exact wi | exact three
  have source : Open.Sources td ps t := ready.sources.sameMem memEq
  have eqByte (a : Nat) : byte t a = byte start a:=by simp only [byte,MachineState.getByte,MachineState.getMem,memEq]
  have mk : Open.Marked ps 0 t:=fun j h=>(eqByte _).trans ((ready.bytes _ (by omega)).trans (Open.initialFlags td ps j h))
  rw [len,cycles] at steps
  refine ⟨t,(run.trans steps).trans jump,rfl,⟨consts,(get _).trans wo,get .x9,(get _).trans flag,
     (get _).trans one,(get _).trans wb,source,tableOfBytes (initialTable td ps) (fun a _ hi=>(eqByte a).trans (ready.bytes a (by unfold tableBase at hi;omega))),mk,?_⟩⟩
  exact ⟨fun j h=>by change j<0 at h;omega,fun h=>False.elim (h rfl)⟩
end CommitGolfCandidate.R4b
