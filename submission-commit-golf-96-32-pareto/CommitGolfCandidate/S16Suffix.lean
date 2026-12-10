import CommitGolfCandidate.S16UpperLoop
namespace CommitGolfCandidate.S16.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 RungA.Setup
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 500000
attribute [local irreducible] readBuffer DetRun S16.tree Late.node Fusion.reference
def phase (n : Nat) : Fin 18 := ⟨n%18,Nat.mod_lt _ (by decide)⟩
def stagePC (n : Nat) := if n<18 then entry (phase n) else 162477
def bill (f : Fin 18→Nat) : Nat→Nat | 0=>0 | k+1=>bill f k+f (phase k)
theorem onEdge (d : Fin 18) : endPC d=stagePC (d.val+1) := by revert d;decide +kernel
private theorem prices :
    bill layerSteps 18=970147 ∧ bill count 18=322205 := by decide +kernel

theorem chain {o m r} (s : MachineState) (p : s.pc=pcAt (stagePC 0))
    (env : Env s) (cache : Memory o m r 4 0 s) (k : Nat) (fit : k≤18) :
    ∃ t,MRun o s (bill layerSteps k) t (bill layerSteps k+7*bill count k) (bill count k) ∧ t.pc=pcAt (stagePC k) ∧
      Env t ∧ Memory o m r (4+k) 0 t := by
  induction k with
  | zero=>exact ⟨s,DetRun.refl o (R4.submission.image .commit) s,p,env,cache⟩
  | succ k ih=>
    obtain ⟨u,pre,up,ue,mu⟩:=ih (by omega)
    let d:=phase k
    have below : k<18:=by omega
    have dv : d.val=k:=Nat.mod_eq_of_lt below
    have dsrc : source d+1=4+k:=by dsimp [source];omega
    rw [stagePC,if_pos below] at up
    obtain ⟨v,step,ip,ve,mv⟩:=layer d u up ue (dsrc.symm ▸ mu)
    have edge : endPC d=stagePC (k+1):=by rw [onEdge,dv]
    have level : source d+2=4+(k+1):=by omega
    rw [edge] at ip;rw [level] at mv
    have run:=pre.trans step
    refine ⟨v,?_,ip,ve,mv⟩
    change MRun o s _ v (bill layerSteps k+layerSteps d+7*(bill count k+count d)) _
    exact (congrArg (fun c=>MRun o s (bill layerSteps k+layerSteps d) v c (bill count k+count d))
      (by omega : bill layerSteps k+7*bill count k+(layerSteps d+7*count d)=_)).mp run

def setupOps := Fusion.opsAt 151796 5
theorem upperRun {o m r} (s : MachineState) (p : s.pc=pcAt 151796) (env : Env s) (cache : Memory o m r 4 0 s) :
    ∃ t,MRun o s 970152 t 3225587 322205 ∧ t.pc=pcAt 162477 ∧ Env t ∧ Memory o m r 22 0 t := by
  have spec : setupOps.all setupOp=true ∧ listed 151796 setupOps=true ∧ setupOps.length=5 ∧
      (setupOps.foldl knownStep Fusion.envRegs .x5)=some 0 ∧ (setupOps.foldl knownStep Fusion.envRegs .x11)=some 96 ∧
      (setupOps.foldl knownStep Fusion.envRegs .x13)=some 0 ∧ (setupOps.foldl knownStep Fusion.envRegs .x26)=some 4294971392 := by decide +kernel
  obtain ⟨safe,enc,len,mode,width,kind,root⟩:=spec
  obtain ⟨head,mem,up⟩:=Fusion.runSetup _ setupOps o s p safe enc
  have reg:=known_header setupOps _ s (List.all_eq_true.mp safe) (Fusion.envOk env)
  rw [len] at head up
  obtain ⟨v,steps,ip,env',out⟩:=chain _ up ⟨reg _ _ mode,reg _ _ kind,reg _ _ width,reg _ _ root⟩ (cache.mem mem) 18 le_rfl
  rw [prices.1,prices.2] at steps
  exact ⟨v,head.trans steps,ip,env',out⟩
end CommitGolfCandidate.S16.Upper
