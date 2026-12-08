import CommitGolfCandidate.R4ParentLane
import CommitGolfCandidate.RungAKnown

set_option Elab.async false
namespace CommitGolfCandidate.R4
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Late (pcAt rowAddress nodeAddress)
open RungA.Setup
/-- Upper headers jump over padding; the first four (unused by Rung A) retain fallthrough. -/
def headerALULength (d : Width) :=
  if d.val < 4 then bodyPC d-stagePC d else if d.val=4 then 7 else if d.val<18 then 4 else if d.val=18 then 3 else 1
def header (d : Width) :=
  (List.range (headerALULength d)).map fun j=>match getOp (stagePC d+j) with | some (.base i)=>i | _=>Instr.EBREAK
def postALU (d : Width) := stagePC d+(header d).length
def headerSteps (d : Width) := (header d).length+(if d.val<4 then 0 else 1)
def headerJump (d : Width) : BitVec 21 := BitVec.ofNat 21 (4*(bodyPC d-postALU d))
/-- A completed layer consumes exactly the rows up to the next layer base. -/
theorem nextSource (d : Width) : rowAddress d (nodes d)=rowAddress (d.val+1) 0 := by
  have h : d.val<23+1 := d.isLt
  simp only [rowAddress, nodes, Late.level_adjacent d.val h, Nat.mul_zero, Nat.add_zero, Nat.add_assoc]

def seed (d : Width) : KnownRegs
  | .x0 | .x5 | .x13=>some 0
  | .x10=>if 4<d.val then some (Z (rowAddress d 0)) else none
  | .x11=>some 96
  | .x26=>some 4294971392
  | .x28=>if d.val=0 then none else some 16383
  | _=>none
def EnterFacts (d : Width) : Prop :=
  let ops:=header d
  let r:=ops.foldl knownStep (seed d)
  (ops.all setupOp=true) ∧ listed (stagePC d) ops ∧
    (if d.val<4 then postALU d=bodyPC d else
      hasOp (postALU d) (.JAL .x0 (headerJump d))=true ∧
      pcAt (postALU d)+signExtend21 (headerJump d)=pcAt (bodyPC d)) ∧
    r .x10=some (Z (rowAddress d 0)) ∧ r .x12=some (Z (nodeAddress (d.val+1) 0)) ∧
    r .x5=some 0 ∧ r .x13=some 0 ∧ r .x11=some 96 ∧ r .x26=some 4294971392 ∧
    r .x28=some 16383 ∧ (0<bulkCount d → r .x19=some (Z (rowAddress d (bulkCount d))))
instance (d : Width) : Decidable (EnterFacts d) := inferInstanceAs (Decidable (_ ∧ _))
set_option maxRecDepth 10000 in
private theorem facts : ∀ d : Width,EnterFacts d:=by decide +kernel
theorem plusPC (p k : Nat) : pcAt p+Z (4*k)=pcAt (p+k) := by unfold pcAt;rw [←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);omega
attribute [local irreducible] header DetRun execute

theorem enter (o : Oracle) (d : Width) (s : MachineState) (pc : s.pc=pcAt (stagePC d)) (env : Env s)
    (mask : d.val≠0 → s.getReg .x28=16383)
    (carry : 4<d.val → s.getReg .x10=Z (rowAddress d 0)) :
    ∃ t,MRun o s (headerSteps d) t (headerSteps d) 0 ∧ t.mem=s.mem ∧ t.pc=pcAt (bodyPC d) ∧
      Pointers d 0 t ∧ (0<bulkCount d → t.getReg .x19=Z (rowAddress d (bulkCount d))) := by
  obtain ⟨safe,code,last,a,b,c,k,w,rt,m,lim⟩:=facts d
  let ops:=header d
  let u:=ops.foldl execInstrBr s
  have all (x : Instr) (hx : x∈ops) : setupOp x:=List.all_eq_true.mp safe x hx
  have seeds : Agrees (seed d) s:=by
    intro r v e
    cases r <;> simp only [seed,Option.some.injEq,reduceCtorEq] at e
    case x10 => split at e <;> simp_all
    case x28 => split at e <;> simp_all
    all_goals subst v;first | rfl | exact env.mode | exact env.kind | exact env.width | exact env.root
  have known:=known_header ops (seed d) s all seeds
  have props:=header_properties ops s all
  have ip : u.pc=pcAt (postALU d) := by rw [props.2,pc,plusPC]; rfl
  have aluRun : MRun o s ops.length u ops.length 0 := by
    apply exec_alu_list
    intro i hi
    have pre:=header_properties (ops.take i) s (fun x hx=>all x (List.mem_of_mem_take hx))
    have next := pre.2
    rw [pc,List.length_take_of_le (Nat.le_of_lt hi),plusPC] at next
    refine ⟨listHere code i hi _ next,?_⟩
    have valid:=all ops[i] (List.getElem_mem hi)
    generalize e : ops[i]=ins at valid ⊢
    cases ins <;> simp [setupOp] at valid <;> exact ⟨rfl,rfl⟩
  have inv : Pointers d 0 u := ⟨⟨known _ _ c,known _ _ k,known _ _ w,known _ _ rt⟩,
    known _ _ a,known _ _ b,known _ _ m⟩
  have stopAt (h : 0<bulkCount d): u.getReg .x19=Z (rowAddress d (bulkCount d)) := known _ _ (lim h)
  by_cases early : d.val<4
  · rw [if_pos early] at last
    refine ⟨u,?_,props.1,ip.trans (congrArg pcAt last),inv,stopAt⟩
    simpa only [headerSteps,if_pos early,Nat.add_zero] using aluRun
  · rw [if_neg early] at last
    let t:=u.setPC (pcAt (bodyPC d))
    have jump : MRun o u 1 t 1 0 := by
      apply DetRun.step1 (hasOp_sound last.1 u ip)
      change some (u.setPC (u.pc+signExtend21 (headerJump d))) = some t
      rw [ip,last.2]
    have atBody : Pointers d 0 t := by
      obtain ⟨⟨eMode,eKind,eWidth,eRoot⟩,src,dst,tmpMask⟩:=inv
      exact ⟨⟨eMode,eKind,eWidth,eRoot⟩,src,dst,tmpMask⟩
    refine ⟨t,?_,props.1,rfl,atBody,stopAt⟩
    simpa only [headerSteps,if_neg early] using aluRun.trans jump
end CommitGolfCandidate.R4
