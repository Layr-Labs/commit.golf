import CommitGolfCandidate.S16CapPay
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (W wordAt proofBase)
open Machine.Open (flags)
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] readBuffer RungA.DetRun
def capEnterOps : List Machine.Open.Calc := [.ld .x14 .x3 96,.ld .x15 .x3 104,.addi .x22 .x0 0,.addi .x9 .x0 180]

theorem capEnter {o : Oracle} {ps : Positions} {start s : MachineState} (xs : List Index) (p : Proof)
    (regs : StreamRegs true ps.card 0 p.length s) (content : Output start s p xs 22) (pc : s.pc=pcAt 924) :
    ∃ t,RungA.DetRun o RungA.image s 4 t 4 0 ∧ CapRegs 0 p.length t ∧ Output start t p xs 22 := by
  let t:=Machine.Open.evaluated capEnterOps s
  obtain ⟨run,reg,mem,ip⟩:=Machine.Open.evaluate_block capEnterOps 924 s s Machine.Open.original (fun q=>by cases q <;> rfl) rfl pc
    (by decide) (fun c m=>bne_iff_ne.mp (List.all_eq_true.mp (by decide : capEnterOps.all (fun c=>c.dst != .x0)) c m))
    (by change ∀ a∈[Machine.Open.Expr.op .add (.reg .x3) (.lit (signExtend12 96)),.op .add (.reg .x3) (.lit (signExtend12 104))],_
        intro a ha;rcases List.mem_cons.mp ha with rfl|ha
        · change accessValid (s.getReg .x3+signExtend12 96) 8=true;rw [regs.table];decide
        · obtain rfl:=List.mem_singleton.mp ha
          change accessValid (s.getReg .x3+signExtend12 104) 8=true;rw [regs.table];decide)
    (fun j hj=>by have layout:∀ j : Fin 4,decodeInstruction (Machine.Open.openWord (924+j.val))=some (.base (capEnterOps[j.val]?.getD (.addi .x0 .x0 0)).instr):=by decide +kernel
                  simpa only [List.getElem?_eq_getElem hj,Option.getD_some] using layout ⟨j,hj⟩)
  have keep (q : Reg) (ne : q∉([.x14,.x15,.x22,.x9] : List Reg)) : t.getReg q=s.getReg q:=by
    apply (reg q).trans;cases q <;> first | rfl | (exfalso;apply ne;decide)
  have lb:=reg .x14;have ub:=reg .x15
  change t.getReg .x14=s.getMem (s.getReg .x3+signExtend12 96) at lb
  change t.getReg .x15=s.getMem (s.getReg .x3+signExtend12 104) at ub
  rw [regs.table] at lb ub
  exact ⟨t,liftCalc o run,⟨ip,lb.trans (content.table 12 (by decide)),ub.trans (content.table 13 (by decide)),
    (keep _ (by decide)).trans (regs.batch rfl).1,reg .x22,reg .x9,(keep _ (by decide)).trans regs.cursor,(keep _ (by decide)).trans regs.start,
    (keep _ (by decide)).trans (regs.batch rfl).2.2.1,(keep _ (by decide)).trans (regs.batch rfl).2.2.2.1,
    (keep _ (by decide)).trans (regs.batch rfl).2.2.2.2⟩,content.mem mem⟩

theorem capLoop (o : Oracle) (start s : MachineState) (xs : List Index) (p : Proof) (length : p.length=76800)
    (regs : CapRegs 0 p.length s) (content : Output start s p xs 22) (n : Nat) (bound : n≤180) :
    let payload:=p++capFields start xs n
    ∃ t,RungA.DetRun o RungA.image s (paid xs n) t (paid xs n) 0 ∧ CapRegs n payload.length t ∧ Output start t payload xs 22 := by
  induction n with
  | zero=>exact ⟨s,RungA.DetRun.refl o RungA.image s,by simpa [capFields] using regs,by simpa [capFields] using content⟩
  | succ n ih=>
    obtain ⟨u,prev,r,env⟩:=ih (by omega)
    let old:=p++capFields start xs n
    have L:old.length=76800+32*n:=by rw [List.length_append,capLength,length]
    have enough:proofBase+old.length+32≤MEMORY_BYTES:=by dsimp [proofBase,MEMORY_BYTES];omega
    obtain ⟨t,it,reg,done_⟩:=capStep (o:=o) xs n (by omega) old env r enough (by omega)
    have next : old++Late.bytes (n:=32) (readBuffer start (capAddr xs n) 32)=p++capFields start xs (n+1):=by
      simp only [old,capFields,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    rw [next] at reg done_
    exact ⟨t,prev.trans it,reg,done_⟩

theorem capPrice (xs : List Index) (non:xs≠[]) : paid xs 180≤15298 := by
  obtain ⟨i,inside⟩:=List.exists_mem_of_ne_nil xs non
  let j:=atLevel i.val cap;let target:=j/2
  have small:j<360:=atBound i (12:Fin 22)
  have mark:(flags xs target).1 || (flags xs target).2 :=by
    by_cases even:j%2=0
    · apply Bool.or_eq_true_iff.mpr;left;apply List.any_eq_true.mpr
      exact ⟨i,inside,beq_iff_eq.mpr (by change j=2*(j/2);omega)⟩
    · apply Bool.or_eq_true_iff.mpr;right;apply List.any_eq_true.mpr
      exact ⟨i,inside,beq_iff_eq.mpr (by change j=2*(j/2)+1;omega)⟩
  have lim (k : Nat) : priceCap xs k≤85:=by unfold priceCap Machine.Writer.capCost;split <;> split <;> decide
  have saved : priceCap xs target≤83:=by
    unfold priceCap Machine.Writer.capCost;generalize (flags xs target).1=left at mark ⊢;generalize (flags xs target).2=right at mark ⊢
    cases left <;> cases right <;> simp_all
  have tight (n : Nat):paid xs n+(if target<n then 2 else 0)≤85*n := by
    induction n with
    | zero=>simp [paid]
    | succ n ih=>
      rw [paid]
      have bound:=lim n
      by_cases eq:n=target
      · subst n;simp only [Nat.lt_irrefl,ite_false,Nat.lt_succ_self,ite_true] at ih ⊢;omega
      · by_cases before:target<n
        · rw [if_pos before] at ih;rw [if_pos (by omega : target<n+1)];omega
        · rw [if_neg before] at ih;rw [if_neg (by omega : ¬target<n+1)];omega
  have last:=tight 180;rw [if_pos (by dsimp [target];omega)] at last;omega
end CommitGolfCandidate.S16.Open
