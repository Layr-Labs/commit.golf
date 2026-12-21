import CommitGolfCandidate.Stage3cCheckSaltValue
import CommitGolfCandidate.Stage3cTagStore
import CommitGolfCandidate.Stage3cMemory
set_option Elab.async false
namespace CommitGolfCandidate.Chained.BinaryMachine.Check
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Open (W Outside)
def saltTagOps : List Sym.Calc := [.srli .x6 .x14 1,.slli .x11 .x6 7,.slli .x6 .x6 6,.add .x6 .x6 .x11,
  .lui .x11 393218,.addi .x11 .x11 72,.add .x6 .x6 .x11,.lui .x11 32]

set_option maxRecDepth 20000 in
theorem tag_compute (o : Oracle) (s : MachineState) (i : Nat) (hi : i<2^24) (pc : s.pc=pcAt 2147)
    (idx : s.getReg .x14=W i) :
    let t:=Sym.evaluated saltTagOps s
    Flow o s t 8 0 ∧ t.pc=pcAt 2155 ∧ t.mem=s.mem ∧ t.getReg .x6=W (1610621000+192*(i/2)) ∧
      t.getReg .x11=W saltBuf ∧ ∀ q,q≠.x6 → q≠.x11 → t.getReg q=s.getReg q := by
  obtain ⟨flow,regs,mem,ip⟩:=Sym.compiled o saltTagOps 2147 s pc (by decide +kernel) (by intro a h;rw [show Sym.requirements Sym.original saltTagOps=[] from rfl] at h;simp at h)
  refine ⟨flow,ip,mem,?_,?_,?_⟩
  · have e:=regs .x6
    let S : Sym.Expr:=.op .shr (.reg .x14) (.lit (W 1))
    rw [show List.foldl Sym.bump Sym.original saltTagOps .x6=
        .op .add (.op .add (.op .shl S (.lit (W 6))) (.op .shl S (.lit (W 7)))) (.lit (W 1610621000)) by decide] at e
    simp only [S,Sym.Expr.eval,Sym.Bin.apply,idx] at e
    rw [e,show (W 1).toNat=1 from rfl,show (W 6).toNat=6 from rfl,show (W 7).toNat=7 from rfl]
    unfold W
    rw [Open.shr i 1 (by omega),Open.shifted,Open.shifted,←BitVec.ofNat_add,←BitVec.ofNat_add]
    congr 1;omega
  · exact (regs .x11).trans rfl
  · intro q a b;apply (regs q).trans;cases q <;> first | contradiction | rfl

attribute [local irreducible] Pw.packedInput Pw.atProof Reader.window readBuffer
set_option maxRecDepth 20000
theorem load_salt (o : Oracle) (x : CheckInput) (s : MachineState) (r : Nat) (b : Bool) (hr : r<x.positions.card)
    (mode : b=decide (x.positions.card=BATCH)) (pc : s.pc=pcAt (recordBegin b+3)) (ptr : s.getReg (peerTarget b)=W saltBuf)
    (c : WireCursor b x s (3687*r) (792*r)) (high : HighInput x s)
    (idx : s.getReg .x14=W (Pw.recordIndex x.positions r).val) : ∃ t steps,steps≤saltCost b ∧ SaltGot o x s t b r steps := by
  cases b
  · let a:=proofBase+792*r
    have cap : x.positions.card≤LENGTH:=by simpa using Finset.card_le_univ x.positions
    change x.positions.card≤16777216 at cap
    have room : a+24≤MEMORY_BYTES:=by dsimp [a,proofBase,MEMORY_BYTES];omega
    have al : a%8=0:=by dsimp [a,proofBase];omega
    have sp : s.getReg .x19=W a:=c
    obtain ⟨u,copy⟩:=copy_words o s 1110 a saltBuf 3 normalCopy (by unfold CopySites;decide +kernel) (by decide) (by decide) pc sp ptr ⟨al,room⟩
      ⟨by decide,by decide⟩ (Or.inr (by change saltBuf+24≤a;dsimp [a,saltBuf,proofBase];omega))
    let t:=(u.setReg .x19 (W (a+24))).setPC (pcAt 1117)
    have update:=imm_step o u 1116 .x19 .x19 24 (W (a+24)) copy.pc (known (by decide +kernel))
      ((congrArg (·+signExtend12 24) ((copy.keep _ (by decide)).trans sp)).trans (BitVec.ofNat_add ..).symm)
    have value : readBuffer t saltBuf 24=readBuffer (initial x) a 24:=(read_buffer_memory_congr t u rfl _ _).trans
      ((copied_read (a:=a) (b:=saltBuf) (n:=3) copy.data al (by decide)).trans (high.read a 24 (by dsimp [a,rootBase,proofBase];omega) room))
    have payload : readBuffer t saltBuf 24=(view false x).salt r:=by
      simp only [view,Bool.false_eq_true,ite_false,Pw.plainView,Pw.atProof];exact value
    refine ⟨t,7,le_rfl,⟨copy.run.trans update,rfl,payload,fun q h aq sep=>copy.data.outside q h aq (by change q<saltBuf ∨ saltBuf+24≤q;omega),?_,?_,fun h=>nomatch h⟩⟩
    · change W (a+24)=W (proofBase+peerOffset r 0);apply congrArg W;dsimp [a,peerOffset];omega
    · intro q hv
      apply MachineState.getReg_setPC.trans;apply Eq.trans (MachineState.getReg_setReg_ne _ _ _ _ ?_) (copy.keep q ?_)
      all_goals cases q <;> simp_all [peerKeep,rowRegs,normalCopy]
  · have size : x.positions.card=128:=of_decide_eq_true mode.symm
    let i:=Pw.recordIndex x.positions r
    obtain ⟨u,a,lim,get⟩:=peer_packed o x s 235 saltBuf (3687*r) (792*r) 152 pc ptr c (by decide) (by omega) (by decide) (by decide) (by decide) rfl
      (by decide +kernel) (by decide +kernel)
    let u1:=(u.setReg .x1 (pcAt (237+1))).setPC (pcAt 2147)
    have j1:=jump o u 237 2147 .x1 (by decide +kernel) get.pc
    have k1 (q : Reg) (ne : q≠.x1) : u1.getReg q=u.getReg q:=
      MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ ne.symm)
    have ix1 : u1.getReg .x14=W i.val:=(k1 _ (by decide)).trans ((get.keep _ (Or.inr (Or.inr rfl))).trans idx)
    obtain ⟨tf,tpc,tmem,t6,t11,tkeep⟩:=tag_compute o u1 i.val i.isLt rfl ix1
    let u2:=Sym.evaluated saltTagOps u1
    let t:=execInstrBr u2 (.SW .x11 .x6 20)
    have addr : u2.getReg .x11+signExtend12 20=W (saltBuf+20):=by rw [t11];rfl
    have ok : ordinaryStep u2 (.base (.SW .x11 .x6 20))=some t:=by
      change (if accessValid (u2.getReg .x11+signExtend12 20) 4 then some t else none)=_
      rw [addr,show accessValid (W (saltBuf+20)) 4=true from
        access_ok _ _ (by unfold saltBuf MEMORY_BYTES;omega) (by unfold saltBuf;omega) (by unfold saltBuf;omega)];rfl
    have st:=one_flow o tpc (known (by decide +kernel)) ok
    let tag:=Late.tagOf (i.val/2)
    have trunc : (u2.getReg .x6).truncate 32=tag:=by
      rw [t6];apply BitVec.eq_of_toNat_eq
      simp only [W,tag,Late.tagOf,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
      exact Nat.mod_mod_of_dvd _ (by decide)
    have tmem' : t.mem=(u2.setWord32 (W (saltBuf+20)) tag).mem:=by
      change (u2.setWord32 (u2.getReg .x11+signExtend12 20) ((u2.getReg .x6).truncate 32)).mem=_
      rw [addr,trunc]
    have same21 : u2.mem=u.mem:=tmem
    have byte (q : Word) : t.getByte q=(u2.setWord32 (W (saltBuf+20)) tag).getByte q:=by
      unfold MachineState.getByte MachineState.getMem;rw [tmem']
    have byte2 (q : Word) : u2.getByte q=u.getByte q:=by
      unfold MachineState.getByte MachineState.getMem;rw [same21]
    have readU : readBuffer u saltBuf 32=Reader.decoded (Pw.packedInput x) (3687*r) 152:=get.data
    have data : readBuffer t saltBuf 24=(view true x).salt r:=by
      change _=Late.tagPad (i.val/2) ++ BitVec.ofNat 152 (Reader.window (Pw.packedInput x) (3687*r) 152)
      unfold Late.tagPad
      suffices key : readBuffer t saltBuf 24=(tag ++ (0 : BitVec 8) ++ BitVec.ofNat 152 (Reader.window (Pw.packedInput x) (3687*r) 152)).extractLsb' (8*0) (8*24) by
        rw [key];exact BitVec.extractLsb'_eq_self
      apply read_serialized_slice (value:=tag ++ (0 : BitVec 8) ++ BitVec.ofNat 152 (Reader.window (Pw.packedInput x) (3687*r) 152)) (offset:=0)
      intro j hj
      rw [Nat.zero_add,salt_byte _ _ j hj,byte]
      by_cases lowPart : j<20
      · unfold W
        rw [sw_byte _ _ _ _ (by unfold saltBuf;omega) (by unfold saltBuf;omega) (by unfold saltBuf;omega),
          if_neg (by omega),byte2,←read_buffer_byte u saltBuf 32 j (by omega),readU]
        by_cases c : j<19
        · rw [if_pos c]
          apply BitVec.eq_of_getLsbD_eq;intro k hk
          simp only [Reader.decoded,BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and,BitVec.getLsbD_ofNat]
          have a1 : 8*j+k<256:=by omega
          have a2 : 8*j+k<152:=by omega
          simp [a1,a2]
        · rw [if_neg c,if_pos (by omega)]
          apply BitVec.eq_of_getLsbD_eq;intro k hk
          simp only [Reader.decoded,BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and,BitVec.getLsbD_ofNat,
            BitVec.getLsbD_zero]
          have small : Reader.window (Pw.packedInput x) (3687*r) 152<2^(8*j+k):=
            lt_of_lt_of_le (show Reader.window (Pw.packedInput x) (3687*r) 152<2^152 by
              unfold Reader.window;exact Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
          simp [Nat.testBit_eq_false_of_lt small]
      · rw [if_neg (by omega),if_neg (by omega)]
        unfold W
        rw [sw_byte _ _ _ _ (by unfold saltBuf;omega) (by unfold saltBuf;omega) (by unfold saltBuf;omega),
          if_pos (by unfold saltBuf;omega)]
        rw [show saltBuf+j-(saltBuf+20)=j-20 by omega]
    have outside : Outside u t saltBuf 32:=by
      intro q inside aq sep
      have ne : W q≠alignToDword (W (saltBuf+20)):=by
        rw [show alignToDword (W (saltBuf+20))=W (saltBuf+16) by unfold W saltBuf;rw [align_nat _ (by omega)]]
        intro e;have h:=congrArg BitVec.toNat e
        change q<2^36 at inside
        simp only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show q<2^64 by omega),
          Nat.mod_eq_of_lt (show saltBuf+16<2^64 by unfold saltBuf;omega)] at h
        unfold saltBuf at h sep;omega
      change t.mem (W q)=u.mem (W q)
      rw [tmem',show (u2.setWord32 (W (saltBuf+20)) tag).mem (W q)=u2.mem (W q) from MachineState.getMem_setMem_ne ne,same21]
    have regT (q : Reg) (n6 : q≠.x6) (n11 : q≠.x11) (n1 : q≠.x1) : t.getReg q=u.getReg q:=
      (MachineState.getReg_setPC.trans rfl).trans ((tkeep q n6 n11).trans (k1 q n1))
    refine ⟨t,a+1+8+1,by change a+1+8+1≤448;omega,⟨((get.run.trans j1).trans tf).trans st,?_,data,
      fun q h aq sep=>(outside q h aq sep).trans (get.mem q h aq sep),?_,?_,?_⟩⟩
    · change u2.pc+4=_;rw [tpc];rfl
    · exact get.cursor.frame outside (by decide) (by decide) (by decide) (regT _ (by decide) (by decide) (by decide))
        (regT _ (by decide) (by decide) (by decide)) (regT _ (by decide) (by decide) (by decide)) (regT _ (by decide) (by decide) (by decide))
    · intro q hv
      have n6 : q≠.x6:=by intro e;subst e;simp [peerKeep,rowRegs] at hv
      have n11 : q≠.x11:=by intro e;subst e;simp [peerKeep,rowRegs] at hv
      have n1 : q≠.x1:=by intro e;subst e;simp [peerKeep,rowRegs] at hv
      exact (regT q n6 n11 n1).trans (get.keep q hv)
    · intro _;exact (MachineState.getReg_setPC.trans rfl).trans ((tkeep _ (by decide) (by decide)).trans
        (MachineState.getReg_setPC.trans (MachineState.getReg_setReg_eq (by decide))))
end CommitGolfCandidate.Chained.BinaryMachine.Check
