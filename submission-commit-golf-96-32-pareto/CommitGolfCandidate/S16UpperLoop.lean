import CommitGolfCandidate.S16UpperStep
import CommitGolfCandidate.S16UpperROM
import CommitGolfCandidate.S16Branch
namespace CommitGolfCandidate.S16.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 RungA.Setup
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 450000
attribute [local irreducible] execute readBuffer DetRun R4.submission

private theorem recost {o s k u c q k' c' q'} (r : MRun o s k u c q) (a : k=k') (b : c=c') (f : q=q') :
    MRun o s k' u c' q' := by subst k';subst c';subst q';exact r

theorem head {o m r} (d : Fin 18) (s : MachineState) (e : Env s) (pc : s.pc=pcAt (entry d))
    (cache : Memory o m r (source d+1) 0 s) :
    ∃ t,MRun o s (headOps d).length t (headOps d).length 0 ∧ t.pc=pcAt (bodyPC d) ∧ Cursor d 0 t ∧ Memory o m r (source d+1) 0 t := by
  obtain ⟨valid,enc,len,mode,width,kind,root,a,b,stop⟩:=headFacts d
  obtain ⟨go,mem,ip⟩:=Fusion.runSetup _ _ o s pc valid enc
  have ready:=known_header (headOps d) Fusion.envRegs s (List.all_eq_true.mp valid) (Fusion.envOk e)
  rw [len] at ip
  refine ⟨_,go,ip,⟨⟨ready _ _ mode,ready _ _ kind,ready _ _ width,ready _ _ root⟩,?_,?_,fun big=>ready _ _ (stop big)⟩,cache.mem mem⟩
  · simpa only [Nat.mul_zero,Nat.add_zero] using ready _ _ a
  · simpa [locate,rawSlot] using ready _ _ b

theorem bank {o m r} (d : Fin 18) (p b max : Nat) (space : b+max≤count d)
    (ops : ∀ j,j<max → listed (p+3*j) (step d (b+j)))
    (s : MachineState) (entry : s.pc=pcAt p) (cur : Cursor d b s) (cache : Memory o m r (source d+1) b s)
    (k : Nat) (fit : k≤max) :
    ∃ t,MRun o s (3*k) t (10*k) k ∧ t.pc=pcAt (p+3*k) ∧ Cursor d (b+k) t ∧ Memory o m r (source d+1) (b+k) t := by
  induction k with
  | zero=>exact ⟨s,DetRun.refl o (R4.submission.image .commit) s,entry,cur,cache⟩
  | succ k ih=>
    obtain ⟨u,pre,up,uc,mu⟩:=ih (by omega)
    obtain ⟨t,go,ip,tc,mt⟩:=stepRun d _ _ (by omega) u up uc mu (ops k (by omega))
    exact ⟨t,recost (pre.trans go) (by omega) (by omega) rfl,ip.trans (congrArg pcAt (by omega)),tc,mt⟩

private theorem sameStep (d : Fin 18) (b j : Nat) : step d (192*b+j)=step d j := by
  simp only [step,dstDelta,show (192*b+j)%2=j%2 by omega]

def repeatPC (d : Fin 18) (b : Nat) := if b<tiles d then bodyPC d else tailPC d
def repeatSteps (d : Fin 18) (b : Nat) := 578*b - if b=tiles d ∧ 0<b then 1 else 0

private theorem deltaJump (d : Fin 18) (pos : tiles d>0) :
    pcAt (latchPC d+1)+signExtend21 (BitVec.ofInt 21 (4*((bodyPC d : Int)-((latchPC d : Int)+1))))=pcAt (bodyPC d) := by
  revert d;decide +kernel

private theorem testCounter (a count trips b : Nat) (bounded : a+96*count<2^64)
    (size : 192*trips≤count) (more : b<trips) :
    (Z (a+96*(192*b+192))≠Z (a+192*trips*96)) ↔ decide (b+1<trips)=true := by
  have ba : a+96*(192*b+192)<2^64:=by omega
  have bb : a+192*trips*96<2^64:=by omega
  rw [decide_eq_true_eq]
  constructor
  · intro ne;by_contra! high;apply ne;apply congrArg Z;omega
  · intro low e;have eq:=congrArg BitVec.toNat e
    have natEq : a+96*(192*b+192)=a+192*trips*96:=by
      simpa only [Z,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ba,Nat.mod_eq_of_lt bb] using eq
    omega

theorem repeatBank {o m r} (d : Fin 18) (s : MachineState) (entry : s.pc=pcAt (bodyPC d))
    (cur : Cursor d 0 s) (cache : Memory o m r (source d+1) 0 s) (b : Nat) (bound : b≤tiles d) :
    ∃ t,MRun o s (repeatSteps d b) t (repeatSteps d b+7*(192*b)) (192*b) ∧ t.pc=pcAt (repeatPC d b) ∧
      Cursor d (192*b) t ∧ Memory o m r (source d+1) (192*b) t := by
  induction b with
  | zero=>
    have start : repeatPC d 0=bodyPC d:=by
      unfold repeatPC;split
      · rfl
      · exact (ctrlFacts d).2.1 (by omega)
    exact ⟨s,by simpa [repeatSteps] using DetRun.refl o (R4.submission.image .commit) s,by rw [start];exact entry,cur,cache⟩
  | succ b ih=>
    obtain ⟨u,pre,ip,uc,mc⟩:=ih (by omega)
    have more : b<tiles d:=by omega
    rw [repeatPC,if_pos more] at ip
    have nonzero : 0<tiles d:=by omega
    obtain ⟨cmp,jump,lpc,epc⟩:=(ctrlFacts d).1 nonzero
    have room : 192*b+192≤count d:=by unfold tiles at more;omega
    have sites (j : Nat) (fit : j<192) : listed (bodyPC d+3*j) (step d (192*b+j)) := by
      rw [sameStep];exact (bodyFacts d ⟨j,fit⟩).1 nonzero
    obtain ⟨v,inner,vp,vc,mv⟩:=bank d _ _ _ room sites u ip uc mc 192 le_rfl
    rw [←lpc] at vp
    have decision : (v.getReg .x10≠v.getReg .x20) ↔ decide (b+1<tiles d)=true := by
      rw [vc.input,vc.stop nonzero]
      apply testCounter _ (count d) _ _ _ _ more
      · exact (by decide +kernel : ∀ k : Fin 18,base (source k)+96*count k<2^64) d
      · unfold tiles;omega
    obtain ⟨t,br,tp,tm,ts⟩:=S16.farBranch o v (latchPC d) (bodyPC d) .x10 .x20 _ vp (hasOp_sound cmp)
      (hasOp_sound jump) (deltaJump d nonzero) _ decision
    have last : 192*b+192=192*(b+1):=by omega
    have ct : Cursor d (192*(b+1)) t:=by
      rw [←last];exact ⟨⟨(ts _).trans vc.env.mode,(ts _).trans vc.env.kind,(ts _).trans vc.env.width,(ts _).trans vc.env.root⟩,
        (ts _).trans vc.input,(ts _).trans vc.target,fun big=>(ts _).trans (vc.stop big)⟩
    rw [last] at mv
    have joined:=(pre.trans inner).trans br
    have cost : repeatSteps d b=578*b:=by unfold repeatSteps;rw [if_neg (by omega : ¬(b=tiles d ∧ 0<b)),Nat.sub_zero]
    rw [cost] at joined
    refine ⟨t,?_,by simpa only [repeatPC,decide_eq_true_eq,←epc] using tp,ct,mv.mem tm⟩
    by_cases again:b+1<tiles d
    · simp only [decide_eq_true again,ite_true] at joined
      unfold repeatSteps;rw [if_neg (by omega : ¬(b+1=tiles d ∧ 0<b+1)),Nat.sub_zero]
      exact recost joined (by omega) (by omega) (by omega)
    · simp only [decide_eq_false again,Bool.false_eq_true,ite_false] at joined
      unfold repeatSteps;rw [if_pos (by omega : b+1=tiles d ∧ 0<b+1)]
      exact recost joined (by omega) (by omega) (by omega)

def layerSteps (d : Fin 18) := (headOps d).length+repeatSteps d (tiles d)+3*residue d
theorem layer {o m r} (d : Fin 18) (s : MachineState) (pc : s.pc=pcAt (entry d))
    (e : Env s) (early : Memory o m r (source d+1) 0 s) :
    ∃ t,MRun o s (layerSteps d) t (layerSteps d+7*count d) (count d) ∧ t.pc=pcAt (endPC d) ∧ Env t ∧ Memory o m r (source d+2) 0 t := by
  obtain ⟨u,headRun,up,uc,mu⟩:=head d s e pc early
  obtain ⟨v,full,vp,vc,mv⟩:=repeatBank d u up uc mu (tiles d) le_rfl
  rw [repeatPC,if_neg (Nat.lt_irrefl _)] at vp
  have sum : 192*tiles d+residue d=count d:=by unfold tiles residue;omega
  have enc (j : Nat) (fit : j<residue d) : listed (tailPC d+3*j) (step d (192*tiles d+j)) := by
    rw [sameStep];exact (bodyFacts d ⟨j,by unfold residue at fit;omega⟩).2 fit
  obtain ⟨t,tail,ip,tc,mt⟩:=bank d _ _ _ sum.le enc v vp vc mv (residue d) le_rfl
  have fin:=mt;rw [sum] at fin
  refine ⟨t,?_,ip.trans (congrArg pcAt (ctrlFacts d).2.2.symm),tc.env,fin.advance⟩
  unfold layerSteps;exact recost ((headRun.trans full).trans tail) rfl (by omega) (by omega)
end CommitGolfCandidate.S16.Upper
