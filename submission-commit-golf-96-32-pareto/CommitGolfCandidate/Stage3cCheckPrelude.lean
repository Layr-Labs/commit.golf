import CommitGolfCandidate.Stage3cCheckTag
import CommitGolfCandidate.Stage3cCheckAdvance
set_option Elab.async false
namespace CommitGolfCandidate.Chained.BinaryMachine.Check
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Open (W Outside)

def preludeA : List Sym.Calc := [.lui .x10 32,.addi .x10 .x10 64]
def preludeB : List Sym.Calc := [.ld .x6 .x10 0,.ld .x7 .x9 0,.srli .x7 .x7 1,.addi .x28 .x0 184,.mul .x7 .x7 .x28,.sub .x6 .x6 .x7]
private theorem preludeA_listed : Sym.Listed preludeA 2151 := by decide +kernel
private theorem preludeB_listed : Sym.Listed preludeB 2155 := by decide +kernel
private theorem preludeA_req : Sym.requirements Sym.original preludeA=[] := by decide +kernel
private theorem preludeB_req : Sym.requirements Sym.original preludeB=
    [(Sym.Expr.op .add (.reg .x10) (.lit 0),8),(Sym.Expr.op .add (.reg .x9) (.lit 0),8)] := by decide +kernel

attribute [local irreducible] Pw.packedInput readBuffer in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- Words 2151..2162: read the base tag, store `tagBase x` at saltBuf+64, enter the record loop at 232. -/
theorem tag_prelude (o : Oracle) (x : CheckInput) (s : MachineState) (n : Nat) (entry : Dispatched o x s true true n)
    (match_ : x.proof.length=66408) (card : x.positions.card=128) :
    ∃ t steps,steps≤448 ∧ Flow o s t steps 0 ∧ t.pc=pcAt 232 ∧ RecordRegs true x 0 t ∧ Outside s t (saltBuf+64) 32 := by
  have pc : s.pc=pcAt 2151 := entry.pc
  have c0:=dispatch_cursor o x s n entry match_
  obtain ⟨f1,r1,m1,p1⟩:=Sym.compiled o preludeA 2151 s pc preludeA_listed (by rw [preludeA_req];intro e he;cases he)
  obtain ⟨u1,hu1⟩ : ∃ u,u=Sym.evaluated preludeA s := ⟨_,rfl⟩
  rw [←hu1] at f1 m1 p1 r1
  have x10 : u1.getReg .x10=W (saltBuf+64) := by
    have h:=r1 .x10
    change u1.getReg .x10=W 131136 at h
    exact h
  have k1 (q : Reg) (h10 : q≠.x10) : u1.getReg q=s.getReg q := by
    apply (r1 q).trans;cases q <;> first | rfl | exact absurd rfl h10
  have c1:=c0.same m1 (k1 _ (by decide)) (k1 _ (by decide)) (k1 _ (by decide)) (k1 _ (by decide))
  obtain ⟨u2,n2,lim2,f2,p2,c2,d2,o2,k2⟩:=packed_call o x u1 2153 (saltBuf+64) 0 0 64 p1 x10 c1 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have keep2 (q : Reg) (h : Reader.fieldKeep q) (a : q≠.x11) (b : q≠.x1) (h10 : q≠.x10) : u2.getReg q=s.getReg q:=
    (k2 q h a b).trans (k1 q h10)
  have x10' : u2.getReg .x10=W (saltBuf+64) := (k2 _ (by simp [Reader.fieldKeep,Reader.readKeep]) (by decide) (by decide)).trans x10
  have x9 : u2.getReg .x9=W indexBase :=
    (keep2 _ (by simp [Reader.fieldKeep,Reader.readKeep]) (by decide) (by decide) (by decide)).trans entry.ix
  have baseWord : u2.getMem (W (saltBuf+64))=W (Reader.window (Pw.packedInput x) 0 64) := by
    have w:=word_of_read u2 (saltBuf+64) _ (by decide) d2 0 (by decide)
    simp only [Nat.mul_zero,Nat.add_zero] at w
    exact w.trans (low_bits _ 64 (by decide))
  have i0lt : (Pw.recordIndex x.positions 0).val<16777216 := (Pw.recordIndex x.positions 0).isLt
  have firstIdx : u2.getMem (W indexBase)=W (Pw.recordIndex x.positions 0).val := by
    have l:=loaded_index x 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at l
    have far : Open.wordAt u2 indexBase=Open.wordAt u1 indexBase := o2 indexBase (by decide) (by decide) (Or.inr (by decide))
    exact far.trans ((show Open.wordAt u1 indexBase=Open.wordAt s indexBase from congrFun m1 _).trans
      ((show Open.wordAt s indexBase=Open.wordAt (initial x) indexBase from congrFun entry.mem _).trans l))
  obtain ⟨f3,r3,m3,p3⟩:=Sym.compiled o preludeB 2155 u2 p2 preludeB_listed (by
    rw [preludeB_req];intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl
    · change accessValid (u2.getReg .x10+0#64) 8=true;rw [x10',BitVec.add_zero];exact access_ok _ 8 (by decide) (by decide) (by decide)
    · change accessValid (u2.getReg .x9+0#64) 8=true;rw [x9,BitVec.add_zero];exact access_ok _ 8 (by decide) (by decide) (by decide))
  obtain ⟨u3,hu3⟩ : ∃ u,u=Sym.evaluated preludeB u2 := ⟨_,rfl⟩
  rw [←hu3] at f3 m3 p3 r3
  have x6 : u3.getReg .x6=tagBase x := by
    have h:=r3 .x6
    change u3.getReg .x6=u2.getMem (u2.getReg .x10+0#64)-(u2.getMem (u2.getReg .x9+0#64) >>> (1:Nat))*184#64 at h
    rw [h,x10',x9,BitVec.add_zero,BitVec.add_zero,baseWord,firstIdx,half_word _ (by omega)]
    unfold tagBase
    congr 1
    change BitVec.ofNat 64 (_/2)*BitVec.ofNat 64 184=_
    rw [←BitVec.ofNat_mul,Nat.mul_comm];rfl
  have k3 (q : Reg) (h6 : q≠.x6) (h7 : q≠.x7) (h28 : q≠.x28) : u3.getReg q=u2.getReg q := by
    apply (r3 q).trans;cases q <;> first | rfl | exact absurd rfl h6 | exact absurd rfl h7 | exact absurd rfl h28
  have st:=store_step o u3 2161 .x10 .x6 0 (saltBuf+64) (tagBase x) p3 (known (by decide +kernel))
    (by rw [k3 _ (by decide) (by decide) (by decide),x10'];exact BitVec.add_zero _) x6 (by decide) (by decide)
  let u4:=(store u3 (saltBuf+64) (tagBase x)).setPC (pcAt (2161+1))
  have jp : JumpSite 2162 232 .x0 := by decide +kernel
  have leap:=jump o u4 2162 232 .x0 jp rfl
  let t:=(u4.setReg .x0 (pcAt (2162+1))).setPC (pcAt 232)
  have kt (q : Reg) : t.getReg q=u3.getReg q :=
    (jump_keep u4 (pcAt (2162+1)) (pcAt 232) q).trans (store_keep u3 (saltBuf+64) (tagBase x) (pcAt (2161+1)) q)
  have far:=store_far u3 (saltBuf+64) (tagBase x) (by decide)
  have tw (q : Nat) : Open.wordAt t q=Open.wordAt (store u3 (saltBuf+64) (tagBase x)) q := rfl
  have frame : Outside s t (saltBuf+64) 32 := by
    intro q hq al away
    rw [tw]
    apply (far q hq al (by omega)).trans
    apply (show Open.wordAt u3 q=Open.wordAt u2 q from congrFun m3 _).trans
    apply (o2 q hq al away).trans
    exact congrFun m1 _
  have regs (q : Reg) (h : q∈rowRegs) : t.getReg q=s.getReg q := by
    apply (kt q).trans
    have f : Reader.fieldKeep q ∧ q≠.x11 ∧ q≠.x1 ∧ q≠.x6 ∧ q≠.x7 ∧ q≠.x10 ∧ q≠.x28 := by
      cases q <;> simp_all [rowRegs,Reader.fieldKeep,Reader.readKeep]
    obtain ⟨fk,a11,a1,a6,a7,a10,a28⟩:=f
    exact (k3 q a6 a7 a28).trans (keep2 q fk a11 a1 a10)
  have c3:=c2.same m3 (k3 _ (by decide) (by decide) (by decide)) (k3 _ (by decide) (by decide) (by decide))
      (k3 _ (by decide) (by decide) (by decide)) (k3 _ (by decide) (by decide) (by decide))
  have ct:=c3.frame (t:=t) (a:=saltBuf+64) (n:=8) (fun q h al away=>(tw q).trans (far q h al away))
      (by decide) (by decide) (by decide) (kt _) (kt _) (kt _) (kt _)
  refine ⟨t,2+n2+6+1+1,by omega,(((f1.trans f2).trans f3).trans st).trans leap,rfl,?_,frame⟩
  refine ⟨(regs _ (by decide)).trans entry.root,(regs _ (by decide)).trans (by simpa using entry.ix),
    (regs _ (by decide)).trans (by simpa using entry.value),(regs _ (by decide)).trans (by simpa only [Nat.sub_zero] using entry.num),
    (regs _ (by decide)).trans entry.leaf,⟨(regs _ (by decide)).trans entry.radix,(regs _ (by decide)).trans entry.row,
    (regs _ (by decide)).trans entry.chain,(regs _ (by decide)).trans entry.digest⟩,ct,?_,fun _=>?_⟩
  · intro q e b al
    apply (frame q b al (Or.inr (by unfold rootBase at e;unfold saltBuf;omega))).trans
    exact congrFun entry.mem _
  · rw [tw];exact store_word_read u3 (saltBuf+64) (tagBase x)
end CommitGolfCandidate.Chained.BinaryMachine.Check
