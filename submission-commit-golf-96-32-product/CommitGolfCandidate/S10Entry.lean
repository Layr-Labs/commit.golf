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
    ∃ s,Runs .opening s0 s 146 146 ∧ s.pc=pcAt 20021 ∧ Frame td ps tree salt 0 0 s := by
  have count : s0.getReg .x16=W 128:=(ready.regs .x16 (by simp)).trans (congrArg W batch)
  have at8 : s0.pc=pcAt 8:=by
    have h:=ready.pc;rw [if_pos batch] at h;exact h.trans rfl
  have start : HAgree abiRegs s0:=by
    intro r w h
    cases r <;> simp only [abiRegs,Option.some.injEq,reduceCtorEq] at h
    all_goals subst w;first | exact count | rfl | exact ready.regs _ (by simp)
  obtain ⟨s4,r1,end1,v1,m1,_⟩:=runHeader 8 13 s0 abiRegs legacySetup at8 start legacySetupFacts (by decide)
  have j1:=Machine.jump .opening 21 43 s4 end1 (by decide)
  let s5:=s4.setPC (pcAt 43)
  obtain ⟨s6,r2,end2,v2,m2,_⟩:=runHeader 43 101 s5 _ legacyTable rfl (samePC _ _ _ v1) legacyTableFacts (by decide)
  have j2:=Machine.jump .opening 144 19991 s6 end2 (by decide)
  let s7:=s6.setPC (pcAt 19991)
  obtain ⟨z,r3,ip,v3,m3,_⟩:=runHeader 19991 30 s7 _ fastSetup rfl (samePC _ _ _ v2) fastSetupFacts (by decide)
  have get (r : Reg) (v : Word) (h : expected r=some v) :=v3 r v (bootKnown r v h)
  have oldByte : ScratchOnly s0 z:=
    fun q h out=>(m3 _ h out).trans ((m2 _ h out).trans (m1 _ h out))
  have ag : Agree (fixed 0) z:=by
    intro r n h;cases r <;> simp only [fixed,Option.some.injEq,reduceCtorEq] at h
    all_goals subst n;exact get _ _ rfl
  have src : Sources td ps z:=fun q lo hi=>(oldByte q (by unfold Machine.valueBase at hi;omega) (Or.inr (by unfold tdBase at lo;omega))).trans (ready.bytes q (by unfold Machine.valueBase at hi;omega))
  have tm:=tableOfBytes (initialTable td ps) (s:=initial td ps) (t:=z) (fun q lo hi=>(oldByte q (by unfold capBase tableBase at hi;omega) (Or.inr (by unfold capBase tableBase at lo;omega))).trans (ready.bytes q (by unfold capBase tableBase at hi;omega)))
  have mk : Marked ps 0 z:=fun q h=>(oldByte _ (by omega) (Or.inl (by omega))).trans ((ready.bytes _ (by omega)).trans (initialFlags td ps q h))
  refine ⟨z,((((r1.trans j1).trans r2).trans j2).trans r3),ip,
    ⟨ag,get _ _ rfl,get _ _ rfl,get _ _ rfl,get _ _ rfl,get _ _ rfl,src,tm,mk,?_⟩⟩
  exact ⟨fun j h=>by change j<0 at h;omega,fun h=>False.elim (h rfl)⟩
end CommitGolfCandidate.S10
