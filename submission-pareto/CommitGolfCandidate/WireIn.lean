import CommitGolfCandidate.WireProgram
namespace CommitGolfCandidate.Wire
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CapB
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
attribute [local irreducible] execute ArtifactEncoding.decode

structure Incoming (k n : Nat) (s t : MachineState) : Prop where
  mem : if cut k (n+256) then Cells true n 256 s t else t.mem=s.mem
  length : t.getReg .x17=addr (if cut k (n+256) then n+256 else n)
  reg : ∀ r,r≠.x6 → r≠.x7 → r≠.x17 → t.getReg r=s.getReg r

private theorem finish {s t : MachineState} {k n h : Nat} (p : t.pc=pc 1278) (old : Incoming k n s t)
    (bill : h≤990) (r : Run C s t h h) :
    ∃ u j,j≤1000 ∧ Run C s u j j ∧ u.pc=pc 1156 ∧ Incoming k n s u := by
  obtain ⟨a,ra,pa,ma,ha⟩:=assign .x6 0 p (by decide) (inAt (op:=.ADDI .x6 .x0 0) (by decide) (by decide +kernel)) rfl rfl rfl (by decide)
  obtain ⟨b,rb,pb,mb,hb⟩:=assign .x7 0 pa (by decide) (inAt (op:=.ADDI .x7 .x0 0) (by decide) (by decide +kernel)) rfl rfl rfl (by decide)
  obtain ⟨u,ru,pu,mu,hu⟩:=jump (pc 1156) pb (by decide) (inAt (op:=.JAL .x0 2096656) (by decide) (by decide +kernel))
    rfl rfl (by change b.setPC (b.pc+signExtend21 2096656)=_;rw [pb];rfl)
  refine ⟨u,_,by omega,((r.thenDo ra).thenDo rb).thenDo ru,pu,?_,?_,?_⟩
  · have m:=old.mem;have mt:=mu.trans (mb.trans ma);by_cases yes : cut k (n+256) <;> simp only [yes,ite_true,ite_false] at m ⊢
    · exact m.move mt
    · exact mt.trans m
  · simpa only [hu,hb,ha,ite_eq_right (by decide : Reg.x7≠.x17),ite_eq_right (by decide : Reg.x6≠.x17)] using old.length
  · intro i a6 a7 a17;rw [hu,hb,ite_eq_right (Ne.symm a7),ha,ite_eq_right (Ne.symm a6),old.reg i a6 a7 a17]

private theorem pass {s t : MachineState} {k n h : Nat} (p : t.pc=pc 1278) (miss : ¬cut k (n+256))
    (len : s.getReg .x17=addr n) (same : t.mem=s.mem) (regs : ∀ i,i≠.x6 → i≠.x7 → t.getReg i=s.getReg i)
    (bill : h≤990) (r : Run C s t h h) :
    ∃ u j,j≤1000 ∧ Run C s u j j ∧ u.pc=pc 1156 ∧ Incoming k n s u := by
  apply finish p _ bill r
  exact ⟨by rwa [ite_eq_right miss],by rw [ite_eq_right miss,regs _ (by decide) (by decide),len],fun i a b _=>regs i a b⟩

theorem receive (s : MachineState) (k n : Nat) (hk : k<2^64) (hn : n<2^64)
    (here : s.pc=pc 0) (ptr : s.getReg .x15=addr base) (count : s.getReg .x16=addr k)
    (len : s.getReg .x17=addr n) (z28 : s.getReg .x28=0) (z29 : s.getReg .x29=0) :
    ∃ u j,j≤1000 ∧ Run C s u j j ∧ u.pc=pc 1156 ∧ Incoming k n s u := by
  obtain ⟨a,ra,pa,ma,ha⟩:=jump (pc 1221) here (by decide) (inAt (op:=.JAL .x0 4884) (by decide) (by decide +kernel))
    rfl rfl (by change s.setPC (s.pc+signExtend21 4884)=_;rw [here];rfl)
  obtain ⟨b,rb,pb,mb,hb⟩:=assign .x6 (addr 128) pa (by decide) (inAt (op:=.ADDI .x6 .x0 128) (by decide) (by decide +kernel)) rfl rfl rfl (by decide)
  have flag : (b.getReg .x16 != b.getReg .x6)=decide (k≠128) := by
    rw [hb,ite_eq_right (by decide),ha,count,hb,ite_eq_left rfl];apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne,ne_eq,addrEq hk (by decide : 128<2^64),decide_eq_true_eq]
  obtain ⟨c,rc,pc_,mc,hc⟩:=jump (if k≠128 then pc 1278 else pc 1223) pb (by decide)
    (inAt (op:=.BNE .x16 .x6 224) (by decide) (by decide +kernel)) rfl rfl (by simp only [execInstrBr,pb,flag,decide_eq_true_eq];split <;> rfl)
  have rc0:= (ra.thenDo rb).thenDo rc
  have same (i : Reg) (a6 : i≠.x6) : c.getReg i=s.getReg i := by rw [hc,hb,ite_eq_right (Ne.symm a6),ha]
  by_cases yes : k=128
  · rw [ite_eq_right (not_not.mpr yes)] at pc_
    obtain ⟨d,rd,pd,md,hd⟩:=assign .x6 73728 pc_ (by decide) (inAt (op:=.LUI .x6 18) (by decide) (by decide +kernel)) rfl rfl rfl (by decide)
    obtain ⟨e,re,pe,me,he⟩:=assign .x6 (top true) pd (by decide) (inAt (op:=.ADDI .x6 .x6 3840) (by decide) (by decide +kernel))
      rfl rfl (by simp only [execInstrBr,hd,ite_true];rw [show (73728 : Word)+signExtend12 3840=top true by decide]) (by decide)
    obtain ⟨f,h,limit,rf,pf,mf,hf⟩:=dispatch inGuard hn e pe (by change e.getReg .x17=_;simp [he,hd,same _ (by decide : Reg.x17≠.x6),len]) (by simp [he])
    have regs (i : Reg) (a6 : i≠.x6) (a7 : i≠.x7) : f.getReg i=s.getReg i := by
      rw [hf i a7,he,ite_eq_right (Ne.symm a6),hd,ite_eq_right (Ne.symm a6),same i a6]
    have run := ((rc0.thenDo rd).thenDo re).thenDo rf
    have m : f.mem=s.mem:=mf.trans (me.trans (md.trans (mc.trans (mb.trans ma))))
    change f.pc=(if long (n+256) then pc 1244 else pc 1278) at pf
    by_cases hit : long (n+256)
    · rw [ite_eq_left hit] at pf
      have cutHere : cut k (n+256) := ⟨yes,hit⟩
      have lim:=range_long hit
      obtain ⟨t,rt,pt,ct,ht⟩:=exchange (back:=true) (l:=n) pf ((regs _ (by decide) (by decide)).trans ptr)
        ((regs _ (by decide) (by decide)).trans len) (by omega) (by omega)
      have end29 : t.getReg .x29=0 := by
        -- The counted loop exits with its cursor exhausted.
        exact ht.2
      have keep (i : Reg) (free : Scratch i) : t.getReg i=s.getReg i := (ht.1 i free).trans (regs i free.1 free.2.1)
      obtain ⟨u,ru,pu,mu,hu⟩:=assign .x17 (addr (n+256)) pt (by decide) (inAt (op:=.ADDI .x17 .x17 256) (by decide) (by decide +kernel))
        rfl rfl (by simp only [execInstrBr,keep _ (by unfold Scratch;decide : Scratch .x17),len,BitVec.ofNat_add];rfl) (by decide)
      obtain ⟨v,rv,pv,mv,hv⟩:=assign .x28 0 pu (by decide) (inAt (op:=.ADDI .x28 .x0 0) (by decide) (by decide +kernel)) rfl rfl rfl (by decide)
      apply finish pv _ (by change 5+h+931+1+1≤990;omega) (((run.thenDo rt).thenDo ru).thenDo rv)
      constructor
      · rw [ite_eq_left cutHere]
        have efs : atP f=atP s:=funext (fun i=>memByte m (base+i))
        exact Cells.move (t:=t) ⟨fun i hi=>(ct.byte i hi).trans (by rw [efs]),fun q fit sep=>(ct.outer q fit sep).trans (memByte m q)⟩ (mv.trans mu)
      · rw [ite_eq_left cutHere,hv,ite_eq_right (by decide),hu,ite_eq_left rfl]
      · intro i a6 a7 a17;by_cases a28 : i=.x28
        · subst i;rw [hv,ite_eq_left rfl,z28]
        rw [hv,ite_eq_right (Ne.symm a28),hu,ite_eq_right (Ne.symm a17)]
        by_cases a29 : i=.x29
        · subst i;rw [end29,z29]
        exact keep _ ⟨a6,a7,a28,a29⟩
    · rw [ite_eq_right hit] at pf
      exact pass pf (fun a=>hit a.2) len m regs (by omega) run
  · rw [ite_eq_left yes] at pc_
    exact pass pc_ (fun a=>yes a.1) len (mc.trans (mb.trans ma)) (fun i h _=>same i h) (by decide) rc0
end CommitGolfCandidate.Wire
