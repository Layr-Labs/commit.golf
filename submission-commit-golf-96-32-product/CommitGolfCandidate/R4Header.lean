import CommitGolfCandidate.R4ParentLane
import CommitGolfCandidate.R4Known

set_option Elab.async false
namespace CommitGolfCandidate.R4
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Late (pcAt rowAddress nodeAddress)
/-- Stage 7 enters with a jump over ten words: stage 6 leaves `x10`/`x12` at stage 7's start.
    Stage 6 enters with a jump over four words and forms `x10`/`x12` from `x26` in 3 words each. -/
def hop (d : Width) := if d.val=7 then 10 else if d.val=6 then 8 else 0
def hopSteps (d : Width) := if d.val=7 ∨ d.val=6 then 1 else 0
def header (d : Width) :=
  (List.range (bodyPC d-stagePC d-hop d)).map fun j=>match getOp (stagePC d+hop d+j) with | some (.base i)=>i | _=>Instr.EBREAK
def seed (d : Width) : Late.KnownRegs
  | .x0 | .x5 | .x13=>some 0
  | .x11=>some 96
  | .x26=>some 4294971392
  | .x28=>if d.val=0 then none else some 16383
  | .x10=>if d.val=7 then some (Z (rowAddress d 0)) else if d.val=6 then some (Z 5351936224) else none
  | .x12=>if d.val=7 then some (Z (nodeAddress (d.val+1) 0)) else if d.val=6 then some (Z 5360324896) else none
  | _=>none
def EnterFacts (d : Width) : Prop :=
  let ops:=header d
  let r:=ops.foldl Late.knownStep (seed d)
  (ops.all Late.setupOp=true) ∧ listed (stagePC d+hop d) ops ∧ stagePC d+hop d+ops.length=bodyPC d ∧
    (d.val=7 → hasOp (stagePC d) (.JAL .x0 40)=true ∧ pcAt (stagePC d)+signExtend21 40=pcAt (stagePC d+hop d)) ∧
    (d.val=6 → hasOp (stagePC d) (.JAL .x0 32)=true ∧ pcAt (stagePC d)+signExtend21 32=pcAt (stagePC d+hop d)) ∧
    r .x10=some (Z (rowAddress d 0)) ∧ r .x12=some (Z (nodeAddress (d.val+1) 0)) ∧
    r .x5=some 0 ∧ r .x13=some 0 ∧ r .x11=some 96 ∧ r .x26=some 4294971392 ∧
    r .x28=some 16383 ∧ (0<bulkCount d → r .x19=some (Z (rowAddress d (bulkCount d))))
instance (d : Width) : Decidable (EnterFacts d) := inferInstanceAs (Decidable (_ ∧ _))
set_option maxRecDepth 10000 in
private theorem facts (d : Width) (hd : 6≤d.val ∧ d.val<8) : EnterFacts d:=by
  match h : d.val with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => rw [widthOfVal d 6 (by decide) h]; decide +kernel
  | 7 => rw [widthOfVal d 7 (by decide) h]; decide +kernel
  | n + 8 => omega
theorem plusPC (p k : Nat) : pcAt p+Z (4*k)=pcAt (p+k) := by unfold pcAt;rw [←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);omega
theorem enter (o : Oracle) (d : Width) (hd : 6≤d.val ∧ d.val<8) (s0 : MachineState) (pc0 : s0.pc=pcAt (stagePC d)) (env : Env s0)
    (mask : d.val≠0 → s0.getReg .x28=16383)
    (carry : d.val=7 → s0.getReg .x10=Z (rowAddress d 0) ∧ s0.getReg .x12=Z (nodeAddress (d.val+1) 0))
    (carry6 : d.val=6 → s0.getReg .x10=Z 5351936224 ∧ s0.getReg .x12=Z 5360324896) :
    ∃ t,MRun o s0 (hopSteps d+(header d).length) t (hopSteps d+(header d).length) 0 ∧ t.mem=s0.mem ∧ t.pc=pcAt (bodyPC d) ∧
      Pointers d 0 t ∧ (0<bulkCount d → t.getReg .x19=Z (rowAddress d (bulkCount d))) := by
  obtain ⟨safe,code,last,jmp7,jmp6,a,b,c,k,w,rt,m,lim⟩:=facts d hd
  obtain ⟨s,hopRun,pc,regs,smem⟩ : ∃ s,MRun o s0 (hopSteps d) s (hopSteps d) 0 ∧ s.pc=pcAt (stagePC d+hop d) ∧
      (∀ r,s.getReg r=s0.getReg r) ∧ s.mem=s0.mem := by
    by_cases h7 : d.val=7
    · refine ⟨s0.setPC (pcAt (stagePC d+hop d)),?_,rfl,fun _=>rfl,rfl⟩
      have j:=jmp7 h7
      rw [hopSteps,if_pos (Or.inl h7)]
      apply DetRun.step1 (hasOp_sound j.1 s0 pc0)
      change some (s0.setPC (s0.pc+signExtend21 40))=_
      rw [pc0,j.2]
    · have h6 : d.val=6 := by omega
      refine ⟨s0.setPC (pcAt (stagePC d+hop d)),?_,rfl,fun _=>rfl,rfl⟩
      have j:=jmp6 h6
      rw [hopSteps,if_pos (Or.inr h6)]
      apply DetRun.step1 (hasOp_sound j.1 s0 pc0)
      change some (s0.setPC (s0.pc+signExtend21 32))=_
      rw [pc0,j.2]
  let ops:=header d
  let t:=ops.foldl execInstrBr s
  have all (x : Instr) (hx : x∈ops) : Late.setupOp x:=List.all_eq_true.mp safe x hx
  have seeds : Late.Agrees (seed d) s:=by
    intro r v e
    rw [regs r]
    cases r <;> simp only [seed,Option.some.injEq,reduceCtorEq] at e
    case x28 => split at e <;> simp_all
    case x10 =>
      split at e
      · rename_i h7;simp only [Option.some.injEq] at e;subst e;exact (carry h7).1
      · split at e
        · rename_i h6;simp only [Option.some.injEq] at e;subst e;exact (carry6 h6).1
        · simp at e
    case x12 =>
      split at e
      · rename_i h7;simp only [Option.some.injEq] at e;subst e;exact (carry h7).2
      · split at e
        · rename_i h6;simp only [Option.some.injEq] at e;subst e;exact (carry6 h6).2
        · simp at e
    all_goals subst v;first | rfl | exact env.mode | exact env.kind | exact env.width | exact env.root
  have known:=Late.known_header ops (seed d) s all seeds
  have props:=Late.header_properties ops s all
  refine ⟨t,?_,props.1.trans smem,props.2.trans ?_,⟨⟨known _ _ c,known _ _ k,known _ _ w,known _ _ rt⟩,
    known _ _ a,known _ _ b,known _ _ m⟩,fun h=>known _ _ (lim h)⟩
  · have run : MRun o s ops.length t ops.length 0 := by
      apply exec_alu_list
      intro i hi
      have pre:=Late.header_properties (ops.take i) s (fun x hx=>all x (List.mem_of_mem_take hx))
      have ip := pre.2
      rw [pc,List.length_take_of_le (Nat.le_of_lt hi),plusPC] at ip
      refine ⟨listHere code i hi _ ip,?_⟩
      have valid:=all ops[i] (List.getElem_mem hi)
      generalize e : ops[i]=ins at valid ⊢
      cases ins <;> simp [Late.setupOp] at valid <;> exact ⟨rfl,rfl⟩
    simpa only [Nat.add_zero] using hopRun.trans run
  · rw [pc,plusPC,last]
end CommitGolfCandidate.R4
