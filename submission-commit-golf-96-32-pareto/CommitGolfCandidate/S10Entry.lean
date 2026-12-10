import CommitGolfCandidate.S10BootCode
import CommitGolfCandidate.S10Rows
import CommitGolfCandidate.S4OpenEntry
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Machine (W Runs proofBase indexBase byte)
open Late (Levels SaltTape)
private theorem samePC (s : MachineState) (f : HMap) (p : Word) (h : HAgree f s) : HAgree f (s.setPC p) :=
  fun r w eq=>MachineState.getReg_setPC.trans (h _ _ eq)

theorem runHeader (p n : Nat) (s : MachineState) (map : HMap) (ops : List HOp) (pc : s.pc=pcAt p) (ag : HAgree map s)
    (h : hValid map ops ∧ scan p (ops.map HOp.code) ∧ (ops.map HOp.code).length=n ∧ clocks (ops.map HOp.code)=n)
    (bound : p+n≤Machine.Code.opening.count) :
    ∃ t,Runs .opening s t n n ∧ t.pc=pcAt (p+n) ∧ HAgree (hFinal map ops) t ∧ ScratchOnly s t ∧
      ∀ r,some r∉ops.map HOp.dst → t.getReg r=s.getReg r := by
  obtain ⟨ok,rom,len,cy⟩:=h
  obtain ⟨t,path,post,frame,keep⟩:=headerRun s ops map ag ok
  obtain ⟨run,ip⟩:=path.exec p pc (by omega) (scanSound _ _ rom)
  rw [len,cy] at run;rw [len] at ip;exact ⟨t,run,ip,post,frame,keep⟩

theorem initialFlags (td : Trapdoor) (ps : Positions) : Marked ps 0 (initial td ps) := by
  intro u bu;change byte (initial td ps) (512+u)=0
  apply (initial_input_byte Artifact.submission .opening (td,ps) (512+u) (by omega)).trans
  let f:=fixedBuffer tdBase td;let p:=positionsBuffer indexBase ps
  have miss (b : InputBuffer) (lo : 1024≤b.address) : ¬(b.address≤512+u ∧ 512+u<b.address+b.length):=by omega
  have absent : [f,p].find? (fun b=>decide (b.address≤512+u ∧ 512+u<b.address+b.length))=none:=by
    simp [List.find?_cons,miss f (show 1024≤4294971424 by decide),miss p (show 1024≤7650414624 by decide)]
  unfold inputByte
  change (match [f,p].find? _ with | some b=>b.byteAt _ | none=>_) = _
  rw [absent,openingDataBase];exact if_neg (by omega)

theorem enter (td : Trapdoor) (ps : Positions) (batch : ps.card=128) (tree : Levels) (salt : SaltTape)
    (s0 : MachineState) (ready : S4.Open.ReadyAtOne td ps s0) :
    ∃ s,Runs .opening s0 s 159 159 ∧ s.pc=pcAt 1036 ∧ Frame td ps tree salt 0 0 s := by
  have count : s0.getReg .x16=W 128:=(ready.regs .x16).trans (congrArg W batch)
  let u:=s0.setPC (Late.pcAt 3)
  have first : S4.Machine.Runs .opening s0 u 1 1:=by
    have r:=S4.Open.resumeMode ps s0 ready.pc ((ready.regs .x16).trans rfl) ((ready.regs .x6).trans rfl)
    simpa only [S4.Open.resumeState,S4.Open.modePC,S4.Open.resumeSteps,batch,ite_true,if_pos rfl] using r
  let s3:=s0.setPC (pcAt 8)
  have gate : Runs .opening s0 s3 2 2:=first.trans (S4.Machine.jump .opening 3 18197 u rfl (by decide))
  have start : HAgree abiRegs s3:=by
    intro r w h
    have haveReg : s3.getReg r=((initial td ps).setReg .x6 128).getReg r:=ready.regs r
    cases r <;> simp only [abiRegs,Option.some.injEq,reduceCtorEq] at h
    all_goals subst w;first | exact count | exact haveReg
  obtain ⟨s4,r1,end1,v1,m1,_⟩:=runHeader 8 13 s3 abiRegs legacySetup rfl start legacySetupFacts (by decide)
  have j1:=Machine.jump .opening 21 43 s4 end1 (by decide)
  let s5:=s4.setPC (pcAt 43)
  obtain ⟨s6,r2,end2,v2,m2,_⟩:=runHeader 43 101 s5 _ legacyTable rfl (samePC _ _ _ v1) legacyTableFacts (by decide)
  have j2:=Machine.jump .opening 144 995 s6 end2 (by decide)
  let s7:=s6.setPC (pcAt 995)
  obtain ⟨z,r3,ip,v3,m3,_⟩:=runHeader 995 41 s7 _ fastSetup rfl (samePC _ _ _ v2) fastSetupFacts (by decide)
  have get (r : Reg) (v : Word) (h : expected r=some v) :=v3 r v (bootKnown r v h)
  have oldByte : ScratchOnly s0 z:=
    fun q h out=>(m3 _ h out).trans ((m2 _ h out).trans (m1 _ h out))
  have ag : Agree (fixed 0) z:=by
    intro r n h;cases r <;> simp only [fixed,Option.some.injEq,reduceCtorEq] at h
    all_goals subst n;exact get _ _ rfl
  have src : Sources td ps z:=fun q lo hi=>(oldByte q (by unfold Machine.valueBase at hi;omega) (Or.inr (by unfold tdBase at lo;omega))).trans (ready.bytes q (by unfold Machine.valueBase at hi;omega))
  have tm:=tableOfBytes (initialTable td ps) (s:=initial td ps) (t:=z) (fun q lo hi=>(oldByte q (by unfold capBase tableBase at hi;omega) (Or.inr (by unfold capBase tableBase at lo;omega))).trans (ready.bytes q (by unfold capBase tableBase at hi;omega)))
  have mk : Marked ps 0 z:=fun q h=>(oldByte _ (by omega) (Or.inl (by omega))).trans ((ready.bytes _ (by omega)).trans (initialFlags td ps q h))
  refine ⟨z,(((((gate.trans r1).trans j1).trans r2).trans j2).trans r3),ip,
    ⟨ag,get _ _ rfl,get _ _ rfl,get _ _ rfl,get _ _ rfl,get _ _ rfl,src,tm,mk,?_⟩⟩
  exact ⟨fun j h=>by change j<0 at h;omega,fun h=>False.elim (h rfl)⟩
end CommitGolfCandidate.S10
