import CommitGolfCandidate.WireProgram
namespace CommitGolfCandidate.Wire
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CapB
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
attribute [local irreducible] execute ArtifactEncoding.decode

def payload (s : MachineState) : Proof := (List.range (s.getReg .x11).toNat).map (atP s)
structure Sent (k : Nat) (s t : MachineState) : Prop where
  length : (t.getReg .x11).toNat=limit k (s.getReg .x11).toNat
  bytes : payload t=pack k (payload s)

theorem Sent.le {k s t} (h : Sent k s t) : (t.getReg .x11).toNat≤(s.getReg .x11).toNat := by
  rw [h.length];unfold limit;split <;> omega

theorem Sent.pre {k s t u} (h : Sent k t u) (m : t.mem=s.mem) (a : t.getReg .x11=s.getReg .x11) : Sent k s u := by
  have e : payload t=payload s := by
    unfold payload;rw [a];exact congrArg (List.map · _) (funext (fun i=>memByte m (base+i)))
  exact ⟨h.length.trans (by rw [a]),h.bytes.trans (by rw [e])⟩

private theorem skipped (k : Nat) (s : MachineState) (miss : ¬cut k (s.getReg .x11).toNat) : Sent k s s := by
  constructor
  · simp [limit,miss]
  · have len : (payload s).length=(s.getReg .x11).toNat := by simp [payload]
    simp [pack,len,miss]

private theorem moved {k n : Nat} {s u : MachineState} (len : (s.getReg .x11).toNat=n)
    (hit : cut k n) (short : u.getReg .x11=addr (n-256)) (c : Cells false (n-256) 256 s u) : Sent k s u := by
  have range:=range_long hit.2
  have sh : (u.getReg .x11).toNat=n-256 := by rw [short,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [sh,len,limit,ite_eq_left hit],?_⟩
  have plen : (payload s).length=n := by simp [payload,len]
  have get (j : Nat) (hj : j<n) : view (payload s) j=atP s j := by simp [view,payload,len,hj]
  rw [pack,plen,ite_eq_left hit]
  unfold emit
  change (List.range _).map (atP u)=(List.range (n-256)).map _
  rw [sh];apply List.map_congr_left
  intro j hj;rw [List.mem_range] at hj
  rw [c.byte _ (by omega)]
  simp only [frame,Bool.false_eq_true,false_and,ite_false,prefixByte]
  split
  · exact (get _ (by omega)).symm
  · exact (get _ (by omega)).symm

private theorem outHalt (s : MachineState) (p : s.pc=pc 13208) (x5 : s.getReg .x5=1) (x10 : s.getReg .x10=0) :
    ∀ fuel,execute O (1+fuel) s true=pure ⟨.success,s,1,0⟩ := by
  have f:=wide_image_fetch O s 13208 .ECALL (by decide) p (outAt (by decide) (by decide +kernel))
  intro fuel;rw [Nat.add_comm 1,execute,f];simp [x5,x10]

private theorem finish {s t : MachineState} {h : Nat} (run : Run O s t h h) (p : t.pc=pc 13208)
    (x5 : t.getReg .x5=1) (x10 : t.getReg .x10=0) :
    ∀ fuel,execute O (h+1+fuel) s true=pure ⟨.success,t,h+1,0⟩ := by
  intro fuel;rw [Nat.add_assoc,run,outHalt t p x5 x10];simp [Execution.charge,Nat.add_comm]

/-- The aligned writer path alone can have a long batch. -/
theorem squeeze (s : MachineState) (k f : Nat) (hf : f≤128)
    (here : s.pc=pc 12328) (x5 : s.getReg .x5=1) (x10 : s.getReg .x10=0)
    (ptr : s.getReg .x20=addr base) (len : (s.getReg .x11).toNat=size k f)
    (phase : s.getReg .x14=0 ↔ k%4=0) :
    ∃ t h,h≤700 ∧ (∀ fuel,execute O (h+fuel) s true=pure ⟨.success,t,h,0⟩) ∧ Sent k s t := by
  let n:=(s.getReg .x11).toNat
  have eq : s.getReg .x11=addr n := by simp [n,addr]
  obtain ⟨a,ra,pa,ma,ha⟩:=jump (pc 13162) here (by decide) (outAt (op:=.JAL .x0 3336) (by decide) (by decide +kernel))
    rfl rfl (by change s.setPC (s.pc+signExtend21 3336)=_;rw [here];rfl)
  obtain ⟨b,rb,pb,mb,hb⟩:=jump (if a.getReg .x14 != a.getReg .x0 then pc 13208 else pc 13163)
    pa (by decide) (outAt (op:=.BNE .x14 .x0 184) (by decide) (by decide +kernel)) rfl rfl (by
      simp only [execInstrBr,pa];split <;> rfl)
  by_cases ph : k%4=0
  · have no : (a.getReg .x14 != a.getReg .x0)=false := by rw [ha,phase.mpr ph];rfl
    rw [no] at pb;simp only [Bool.false_eq_true,ite_false] at pb
    obtain ⟨c,rc,pc_,mc,hc⟩:=assign .x6 (top false) pb (by decide) (outAt (op:=.LUI .x6 18) (by decide) (by decide +kernel)) rfl rfl rfl (by decide)
    obtain ⟨d,h,hmax,rd,pd,md,hd⟩:=dispatch outGuard (show n<2^64 from (s.getReg .x11).isLt) c pc_
      (by change c.getReg .x11=_;simp [hc,hb,ha];exact eq) (by simp [hc])
    have r:Run O s d (3+h) (3+h):=((ra.thenDo rb).thenDo rc).thenDo rd
    have m : d.mem=s.mem:=md.trans (mc.trans (mb.trans ma))
    have reg (i : Reg) (i6 : i≠.x6) (i7 : i≠.x7) : d.getReg i=s.getReg i := by rw [hd _ i7,hc,ite_eq_right (Ne.symm i6),hb,ha]
    change d.pc=(if long n then pc 13183 else pc 13208) at pd
    by_cases hit : long n
    · rw [ite_eq_left hit] at pd
      have yes : cut k n := ⟨aligned k f hf ph (by rwa [←len]),hit⟩
      have lim:=range_long hit
      obtain ⟨e,re,pe,me,he⟩:=assign .x11 (addr (n-256)) pd (by decide) (outAt (op:=.ADDI .x11 .x11 3840) (by decide) (by decide +kernel))
        rfl rfl (by
          have z : d.getReg .x11+signExtend12 3840=addr (n-256) := by
            rw [reg _ (by decide) (by decide),eq,show signExtend12 3840=addr 18446744073709551360 by decide,←BitVec.ofNat_add]
            apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
          simp only [execInstrBr,z]) (by decide)
      obtain ⟨t,rt,pt,ct,ht⟩:=exchange (back:=false) (l:=n-256) pe
        (by change e.getReg .x20=_;rw [he,ite_eq_right (by decide),reg _ (by decide) (by decide),ptr])
        (by change e.getReg .x11=_;rw [he,ite_eq_left rfl]) (by omega) (by omega)
      have save (i : Reg) (hi : Scratch i) (ne : i≠.x11) : t.getReg i=s.getReg i := by
        rw [ht.1 i hi,he,ite_eq_right (Ne.symm ne),reg _ hi.1 hi.2.1]
      have cm : Cells false (n-256) 256 s t := by
        have old := me.trans m
        have mem : atP e=atP s := funext (fun i=>memByte old (base+i))
        exact ⟨fun i h=>(ct.byte i h).trans (by rw [mem]),fun q h sep=>(ct.outer q h sep).trans (memByte old q)⟩
      exact ⟨t,_,by change 3+h+1+675+1≤700;omega,finish ((r.thenDo re).thenDo rt) pt
        ((save _ (by unfold Scratch;decide) (by decide)).trans x5) ((save _ (by unfold Scratch;decide) (by decide)).trans x10),
        moved rfl yes (by rw [ht.1 _ (by unfold Scratch;decide),he,ite_eq_left rfl]) cm⟩
    · rw [ite_eq_right hit] at pd
      exact ⟨d,_,by omega,finish r pd ((reg _ (by decide) (by decide)).trans x5) ((reg _ (by decide) (by decide)).trans x10),
        (skipped k d (by rw [reg _ (by decide) (by decide)];exact fun h=>hit h.2)).pre m (reg _ (by decide) (by decide))⟩
  · have yes : (a.getReg .x14 != a.getReg .x0)=true := by
      rw [ha,show a.getReg .x0=0 from rfl];exact bne_iff_ne.mpr (fun h=>ph (phase.mp h))
    rw [yes,ite_eq_left rfl] at pb
    have miss : ¬cut k (s.getReg .x11).toNat := fun h=>ph (by rw [h.1])
    exact ⟨b,3,by decide,finish (ra.thenDo rb) pb (by rw [hb,ha,x5]) (by rw [hb,ha,x10]),
      (skipped k b (by rwa [hb,ha])).pre (mb.trans ma) (by rw [hb,ha])⟩
end CommitGolfCandidate.Wire
