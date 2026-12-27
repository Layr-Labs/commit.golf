import CommitGolfCandidate.Stage3cCheckRecordInput
import CommitGolfCandidate.Stage3cCheckPeerRead
import CommitGolfCandidate.Stage3cCheckStore
set_option Elab.async false
macro "bvxt" : tactic => `(tactic| (apply BitVec.eq_of_getLsbD_eq; intro k hk; simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast]; try split_ifs; all_goals (try (exfalso; omega)); all_goals (try simp (disch := omega) only [_root_.decide_eq_true, Bool.true_and]); all_goals (first | exact congrArg _ (by omega) | rfl)))

namespace CommitGolfCandidate.Chained.BinaryMachine.Check
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Open (W Outside)

/-! The PG checker's two added blocks: the batch prelude (words 2151..2162) reads the 64-bit base tag and
stores `tagBase x` at saltBuf+64; each record's block (words 2163..2180) reads the 128-bit private salt into
saltBuf+8*odd and stores the pair's tag at saltBuf+16*(1-odd), so saltBuf holds the leaf's 24-byte window. -/

/-- A reader call (`addi x11,x0,width; jal x1,21`) that keeps every register the field reader keeps. -/
theorem packed_call (o : Oracle) (x : CheckInput) (s : MachineState) (n dst bit off width : Nat) (pc : s.pc=pcAt n)
    (ptr : s.getReg .x10=W dst) (cur : WireCursor true x s bit off) (sm : width≤256) (enough : bit+width≤8*66408)
    (low : dst+32≤proofBase) (al : dst%8=0) (back : n+2<2181)
    (imm : signExtend12 (BitVec.ofNat 12 width)=W width)
    (sizeOp : matchesWord .check (n,.ADDI .x11 .x0 (BitVec.ofNat 12 width))) (call : JumpSite (n+1) 21 .x1) :
    ∃ t steps,steps≤438 ∧ Flow o s t steps 0 ∧ t.pc=pcAt (n+2) ∧ WireCursor true x t (bit+width) (off+32) ∧
      readBuffer t dst 32=Reader.decoded (Pw.packedInput x) bit width ∧ Outside s t dst 32 ∧
      ∀ q,Reader.fieldKeep q → q≠.x11 → q≠.x1 → t.getReg q=s.getReg q := by
  obtain ⟨k,kmax,queue⟩:=cur
  let u:=(s.setReg .x11 (W width)).setPC (pcAt (n+1))
  let z:=(u.setReg .x1 (pcAt (n+2))).setPC (pcAt 21)
  have set:=imm_step o s n .x11 .x0 _ (W width) pc (known sizeOp) ((BitVec.zero_add _).trans imm)
  have jump_:=jump o u (n+1) 21 .x1 call rfl
  have keep (q : Reg) (ne : q≠.x11) (ra : q≠.x1) : z.getReg q=s.getReg q:=
    MachineState.getReg_setPC.trans ((MachineState.getReg_setReg_ne _ _ _ _ ra.symm).trans
      (MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ ne.symm)))
  have cz:=queue.same (show z.mem=s.mem from rfl) (keep _ (by decide) (by decide)) (keep _ (by decide) (by decide))
    (keep _ (by decide) (by decide)) (keep _ (by decide) (by decide))
  obtain ⟨t,a,rem,atMost,small,run,ep,c,data,frame,same⟩:=Reader.read_field o z proofBase 66408 (Pw.packedInput x) bit k width dst (n+2)
    sm (by decide) enough low al kmax rfl rfl back rfl ((keep _ (by decide) (by decide)).trans ptr) cz
  refine ⟨t,2+a,by omega,(set.trans jump_).trans run,ep,⟨rem,small,c⟩,data,frame,?_⟩
  intro q h q11 q1;exact (same q h).trans (keep q q11 q1)

theorem word_of_read (s : MachineState) (a : Nat) (D : BitVec 256) (al : a%8=0) (h : readBuffer s a 32=D)
    (k : Nat) (hk : k<4) : Open.wordAt s (a+8*k)=D.extractLsb' (64*k) 64 := by
  rw [←h,read_digest_word s a k al hk];rfl

theorem read_salt24 (s : MachineState) : readBuffer s saltBuf 24 =
    (Open.wordAt s (saltBuf+16) ++ Open.wordAt s (saltBuf+8)) ++ Open.wordAt s saltBuf := by
  have sl:=read_buffer_slice s saltBuf 32 0 24 (by decide)
  rw [read_digest_words s saltBuf (by decide)] at sl
  simp only [Nat.mul_zero,Nat.add_zero] at sl
  rw [←sl]
  unfold Open.wordAt
  change (((s.getMem (BitVec.ofNat 64 (saltBuf+24)) ++ s.getMem (BitVec.ofNat 64 (saltBuf+16))) ++
    s.getMem (BitVec.ofNat 64 (saltBuf+8))) ++ s.getMem (BitVec.ofNat 64 saltBuf)).extractLsb' 0 (8*24)=
    (s.getMem (BitVec.ofNat 64 (saltBuf+16)) ++ s.getMem (BitVec.ofNat 64 (saltBuf+8))) ++ s.getMem (BitVec.ofNat 64 saltBuf)
  generalize s.getMem (BitVec.ofNat 64 (saltBuf+24))=a
  generalize s.getMem (BitVec.ofNat 64 (saltBuf+16))=b
  generalize s.getMem (BitVec.ofNat 64 (saltBuf+8))=c
  generalize s.getMem (BitVec.ofNat 64 saltBuf)=d
  bvxt

theorem low_bits (n w : Nat) (h : w≤256) : (BitVec.ofNat 256 n).extractLsb' 0 w=BitVec.ofNat w n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.shiftRight_zero]
  exact Nat.mod_mod_of_dvd n (pow_dvd_pow 2 h)

theorem half_word (i : Nat) (h : i<2^64) : W i >>> 1=W (i/2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [W,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt h,pow_one]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem parity_word (i : Nat) : W i &&& 1#64=W (i%2) := by
  change BitVec.ofNat 64 i &&& BitVec.ofNat 64 (2^1-1)=_
  rw [←BitVec.ofNat_and,Nat.and_two_pow_sub_one_eq_mod];rfl

theorem tag_value (base i i0 : Nat) (hi : i<2^64) (hi0 : i0<2^64) :
    (W base - W (184*(i0/2))) + (W i >>> 1)*184#64=Pw.tagFor base i i0 := by
  rw [half_word i hi]
  unfold Pw.tagFor
  have m : W (i/2)*184#64=BitVec.ofNat 64 (184*(i/2)) := by
    change BitVec.ofNat 64 (i/2)*BitVec.ofNat 64 184=_
    rw [←BitVec.ofNat_mul,Nat.mul_comm]
  rw [m]
  change (BitVec.ofNat 64 base - BitVec.ofNat 64 (184*(i0/2)))+BitVec.ofNat 64 (184*(i/2))=_
  generalize BitVec.ofNat 64 base=a
  generalize BitVec.ofNat 64 (184*(i0/2))=b
  generalize BitVec.ofNat 64 (184*(i/2))=c
  simp only [BitVec.sub_eq_add_neg]; ac_rfl

def parityCalc : List Sym.Calc := [.andi .x6 .x14 1,.slli .x6 .x6 3,.lui .x10 32,.add .x10 .x10 .x6]
def tagCalc : List Sym.Calc := [.lui .x10 32,.ld .x6 .x10 64,.srli .x7 .x14 1,.addi .x28 .x0 184,.mul .x7 .x7 .x28,
  .add .x6 .x6 .x7,.andi .x7 .x14 1,.xori .x7 .x7 1,.slli .x7 .x7 4,.add .x7 .x10 .x7]

private theorem parity_listed : Sym.Listed parityCalc 2163 := by decide +kernel
private theorem tag_listed : Sym.Listed tagCalc 2169 := by decide +kernel
private theorem parity_req : Sym.requirements Sym.original parityCalc=[] := by decide +kernel
private theorem tag_req : Sym.requirements Sym.original tagCalc=[(Sym.Expr.lit (W (saltBuf+64)),8)] := by decide +kernel

private theorem record_salt (odd : Bool) (D : BitVec 256) (tag : Word) (n : Nat) (hD : D=BitVec.ofNat 256 n) :
    (if odd then (D.extractLsb' 64 64 ++ D.extractLsb' 0 64) ++ tag else (tag ++ D.extractLsb' 64 64) ++ D.extractLsb' 0 64)=
      Pw.joinSalt odd (BitVec.ofNat 128 n) tag := by
  rw [←low_bits n 128 (by decide),←hD]
  unfold Pw.joinSalt
  generalize D=d
  cases odd <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> bvxt

theorem jump_keep (w : MachineState) (v p : Word) (q : Reg) : ((w.setReg .x0 v).setPC p).getReg q=w.getReg q := by
  rw [MachineState.getReg_setPC];cases q <;> rfl
theorem store_keep (u : MachineState) (a : Nat) (w : Word) (p : Word) (q : Reg) : ((store u a w).setPC p).getReg q=u.getReg q := by
  rw [MachineState.getReg_setPC];rfl

attribute [local irreducible] Pw.packedInput readBuffer in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
theorem tag_record (o : Oracle) (x : CheckInput) (s : MachineState) (r : Nat) (hr : r<x.positions.card)
    (pc : s.pc=pcAt 2163) (idx : s.getReg .x14=W (Pw.recordIndex x.positions r).val)
    (stored : Open.wordAt s (saltBuf+64)=tagBase x) (size : x.positions.card=128)
    (c : WireCursor true x s (64+3690*r) (792*r)) :
    ∃ t steps,steps≤454 ∧ Flow o s t steps 0 ∧ t.pc=pcAt 237 ∧
      readBuffer t saltBuf 24=(view true x).salt r ∧ Outside s t saltBuf 64 ∧
      WireCursor true x t (64+3690*r+128) (792*r+32) ∧ ∀ q,peerKeep q→t.getReg q=s.getReg q := by
  obtain ⟨i,hiq⟩ : ∃ i,i=(Pw.recordIndex x.positions r).val := ⟨_,rfl⟩
  rw [←hiq] at idx
  let i0:=(Pw.recordIndex x.positions 0).val
  have hi : i<16777216:=hiq ▸ (Pw.recordIndex x.positions r).isLt
  have hi0 : i0<16777216:=(Pw.recordIndex x.positions 0).isLt
  let v:=Pw.packedInput x
  let dst:=saltBuf+8*(i%2)
  -- parity offset into x10
  obtain ⟨f1,r1,m1,p1⟩:=Sym.compiled o parityCalc 2163 s pc parity_listed (by rw [parity_req];intro e he;cases he)
  obtain ⟨u1,hu1⟩ : ∃ u,u=Sym.evaluated parityCalc s := ⟨_,rfl⟩
  rw [←hu1] at f1 m1 p1 r1
  have x10 : u1.getReg .x10=W dst := by
    have h:=r1 .x10
    change u1.getReg .x10=W 131072+((s.getReg .x14 &&& 1#64) <<< (3:Nat)) at h
    rw [h,idx,parity_word]
    rcases Nat.mod_two_eq_zero_or_one i with e|e <;> (simp only [dst,e];decide)
  have k1 (q : Reg) (h6 : q≠.x6) (h10 : q≠.x10) : u1.getReg q=s.getReg q := by
    apply (r1 q).trans;cases q <;> first | rfl | exact absurd rfl h6 | exact absurd rfl h10
  have c1:=c.same m1 (k1 _ (by decide) (by decide)) (k1 _ (by decide) (by decide)) (k1 _ (by decide) (by decide)) (k1 _ (by decide) (by decide))
  -- the 128-bit private salt
  have bitRoom : 64+3690*r+128≤8*66408 := by omega
  obtain ⟨u2,n2,lim2,f2,p2,c2,d2,o2,k2⟩:=packed_call o x u1 2167 dst (64+3690*r) (792*r) 128 p1 x10 c1 (by decide) bitRoom
    (by dsimp [dst,saltBuf,proofBase];omega) (by dsimp [dst,saltBuf];omega) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have keep2 (q : Reg) (h : Reader.fieldKeep q) (a : q≠.x11) (b : q≠.x1) (h6 : q≠.x6) (h10 : q≠.x10) : u2.getReg q=s.getReg q:=
    (k2 q h a b).trans (k1 q h6 h10)
  have i2 : u2.getReg .x14=W i:=(keep2 _ (by simp [Reader.fieldKeep,Reader.readKeep]) (by decide) (by decide) (by decide) (by decide)).trans idx
  have kept : Open.wordAt u2 (saltBuf+64)=tagBase x :=
    (o2 (saltBuf+64) (by decide) (by decide) (Or.inr (by dsimp [dst];omega))).trans ((congrFun m1 _).trans stored)
  -- tag and its address
  obtain ⟨f3,r3,m3,p3⟩:=Sym.compiled o tagCalc 2169 u2 p2 tag_listed (by
    rw [tag_req];intro e he;obtain rfl:=List.mem_singleton.mp he
    exact access_ok (saltBuf+64) 8 (by decide) (by decide) (by decide))
  obtain ⟨u3,hu3⟩ : ∃ u,u=Sym.evaluated tagCalc u2 := ⟨_,rfl⟩
  rw [←hu3] at f3 m3 p3 r3
  let tag:=Pw.tagFor (Reader.window v 0 64) i i0
  let a:=saltBuf+16*(1-i%2)
  have x6 : u3.getReg .x6=tag := by
    have h:=r3 .x6
    change u3.getReg .x6=u2.getMem (W 131136)+(u2.getReg .x14 >>> (1:Nat))*184#64 at h
    rw [h,i2]
    have kv : u2.getMem (W 131136)=tagBase x:=kept
    rw [kv];unfold tagBase;exact tag_value _ i i0 (by omega) (by omega)
  have x7 : u3.getReg .x7=W a := by
    have h:=r3 .x7
    change u3.getReg .x7=W 131072+(((u2.getReg .x14 &&& 1#64) ^^^ 1#64) <<< (4:Nat)) at h
    rw [h,i2,parity_word]
    rcases Nat.mod_two_eq_zero_or_one i with e|e <;> (simp only [a,e];decide)
  have k3 (q : Reg) (h6 : q≠.x6) (h7 : q≠.x7) (h10 : q≠.x10) (h28 : q≠.x28) : u3.getReg q=u2.getReg q := by
    apply (r3 q).trans;cases q <;> first | rfl | exact absurd rfl h6 | exact absurd rfl h7 | exact absurd rfl h10 | exact absurd rfl h28
  -- store the tag
  have st:=store_step o u3 2179 .x7 .x6 0 a tag p3 (known (by decide +kernel))
    (by rw [x7];exact BitVec.add_zero _) x6 (by dsimp [a,saltBuf,MEMORY_BYTES];omega) (by dsimp [a,saltBuf];omega)
  let u4:=(store u3 a tag).setPC (pcAt (2179+1))
  have jp : JumpSite 2180 237 .x0 := by decide +kernel
  have leap:=jump o u4 2180 237 .x0 jp rfl
  let t:=(u4.setReg .x0 (pcAt (2180+1))).setPC (pcAt 237)
  have tm : t.mem=(store u3 a tag).mem := rfl
  have kt (q : Reg) : t.getReg q=u3.getReg q :=
    (jump_keep u4 (pcAt (2180+1)) (pcAt 237) q).trans (store_keep u3 a tag (pcAt (2179+1)) q)
  have far:=store_far u3 a tag (by dsimp [a,saltBuf,MEMORY_BYTES];omega)
  have tw (q : Nat) : Open.wordAt t q=Open.wordAt (store u3 a tag) q := rfl
  refine ⟨t,4+n2+10+1+1,by omega,(((f1.trans f2).trans f3).trans st).trans leap,rfl,?_,?_,?_,?_⟩
  · -- the 24-byte window
    rw [read_salt24]
    have w (k : Nat) (hk : k<2) : Open.wordAt t (dst+8*k)=(Reader.decoded v (64+3690*r) 128).extractLsb' (64*k) 64 := by
      rw [tw]
      rw [far (dst+8*k) (by dsimp [dst,saltBuf,MEMORY_BYTES];omega) (by dsimp [dst,saltBuf];omega) (by dsimp [dst,a];omega)]
      exact (congrFun m3 _).trans (word_of_read u2 dst _ (by dsimp [dst,saltBuf];omega) d2 k (by omega))
    have wt : Open.wordAt t a=tag := by rw [tw];exact store_word_read u3 a tag
    have target : (view true x).salt r=Pw.joinSalt ((Pw.recordIndex x.positions r).val.testBit 0)
        (BitVec.ofNat 128 (Reader.window v (64+3690*r) 128))
        (Pw.tagFor (Reader.window v 0 64) (Pw.recordIndex x.positions r).val i0) := rfl
    rw [←hiq] at target
    rw [target]
    rcases Nat.mod_two_eq_zero_or_one i with e|e
    · have odd : i.testBit 0=false := by rw [Nat.testBit_zero];simp [e]
      have d0 : dst=saltBuf := by dsimp [dst];omega
      have a0 : a=saltBuf+16 := by dsimp [a];omega
      have w0:=w 0 (by decide);have w1:=w 1 (by decide)
      rw [d0] at w0 w1;rw [a0] at wt
      simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at w0 w1
      rw [w0,w1,wt,odd]
      have := record_salt false (Reader.decoded v (64+3690*r) 128) tag (Reader.window v (64+3690*r) 128) rfl
      simpa only [Bool.false_eq_true,ite_false] using this
    · have odd : i.testBit 0=true := by rw [Nat.testBit_zero];simp [e]
      have d1 : dst=saltBuf+8 := by dsimp [dst];omega
      have a1 : a=saltBuf := by dsimp [a];omega
      have w0:=w 0 (by decide);have w1:=w 1 (by decide)
      rw [d1] at w0 w1;rw [a1] at wt
      simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.add_assoc] at w0 w1
      rw [w0,w1,wt,odd]
      have := record_salt true (Reader.decoded v (64+3690*r) 128) tag (Reader.window v (64+3690*r) 128) rfl
      simpa only [ite_true] using this
  · intro q hq al away
    rw [tw]
    apply (far q hq al (by dsimp [a];omega)).trans
    apply (congrFun m3 _).trans
    apply (o2 q hq al (by dsimp [dst];omega)).trans
    exact congrFun m1 _
  · have c3:=c2.same m3 (k3 _ (by decide) (by decide) (by decide) (by decide)) (k3 _ (by decide) (by decide) (by decide) (by decide))
      (k3 _ (by decide) (by decide) (by decide) (by decide)) (k3 _ (by decide) (by decide) (by decide) (by decide))
    exact c3.frame (t:=t) (a:=a) (n:=8) (fun q h al away=>(tw q).trans (far q h al away))
      (by dsimp [a,saltBuf,proofBase];omega) (by dsimp [a,saltBuf];omega) (by decide) (kt _) (kt _) (kt _) (kt _)
  · intro q h
    have f : Reader.fieldKeep q ∧ q≠.x11 ∧ q≠.x1 ∧ q≠.x6 ∧ q≠.x7 ∧ q≠.x10 ∧ q≠.x28 := by
      cases q <;> simp_all [peerKeep,rowRegs,Reader.fieldKeep,Reader.readKeep]
    obtain ⟨fk,a11,a1,a6,a7,a10,a28⟩:=f
    exact (kt q).trans ((k3 q a6 a7 a10 a28).trans (keep2 q fk a11 a1 a6 a10))

end CommitGolfCandidate.Chained.BinaryMachine.Check
