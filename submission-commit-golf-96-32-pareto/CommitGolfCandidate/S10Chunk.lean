import CommitGolfCandidate.S10Bits
import CommitGolfCandidate.S10ALU
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Machine (W Safe Wrote byte)
def joinOps (r : Nat) : List Instr := if r=0 then [] else [.SLLI .x7 .x6 (imm6 r),.OR .x7 .x7 .x20]
def dataReg (r : Nat) := if r=0 then Reg.x6 else .x7
theorem doJoin (s : MachineState) (r : Nat) (small : r<64) :
    ∃ t, Straight s (joinOps r) t ∧ t.mem=s.mem ∧
      t.getReg (dataReg r)=mergeWord r (s.getReg .x6) (s.getReg .x20) ∧
      ∀ k, k≠.x7 → t.getReg k=s.getReg k := by
  by_cases z:r=0
  · subst r;exact ⟨s,.nil _,rfl,rfl,fun _ _=>rfl⟩
  let u:=alu s .x7 (s.getReg .x6 <<< r)
  let t:=alu u .x7 (u.getReg .x7 ||| u.getReg .x20)
  have a:=shiftL s .x7 .x6 r (by omega)
  have b : Straight u [.OR .x7 .x7 .x20] t:=.one rfl rfl
  rw [joinOps,if_neg z]
  refine ⟨t,a.append b,rfl,?_,fun k ne=>(aluKeep _ _ _ _ ne.symm).trans (aluKeep _ _ _ _ ne.symm)⟩
  simp only [dataReg,mergeWord,if_neg z];change t.getReg .x7=_
  rw [show t.getReg .x7=u.getReg .x7 ||| u.getReg .x20 from aluGet _ _ _ (by decide),
    show u.getReg .x7=_ from aluGet _ _ _ (by decide),show u.getReg .x20=_ from aluKeep _ _ _ _ (by decide)]

def shiftPair (reg : Reg) (a b : Nat) : List Instr := [.SLLI .x20 reg (imm6 a),.SRLI .x20 .x20 (imm6 b)]
theorem doPair (s : MachineState) (reg : Reg) (a b : Nat) (ha : a<64) (hb : b<64) :
    ∃ t,Straight s (shiftPair reg a b) t ∧ t.mem=s.mem ∧ t.getReg .x20=(s.getReg reg <<< a) >>> b ∧
      ∀ k,k≠.x20 → t.getReg k=s.getReg k := by
  let u:=alu s .x20 (s.getReg reg <<< a)
  let t:=alu u .x20 (u.getReg .x20 >>> b)
  refine ⟨t,(shiftL _ _ _ _ ha).append (shiftR _ _ _ _ hb),rfl,?_,
    fun k ne=>(aluKeep _ _ _ _ ne.symm).trans (aluKeep _ _ _ _ ne.symm)⟩
  exact (aluGet u .x20 (u.getReg .x20 >>> b) (by decide)).trans (congrArg (fun x : Word=> x >>> b) (aluGet s .x20 _ (by decide)))

def restOps (r n : Nat) : List Instr :=
  if (r+n)%64=0 then [] else [.SRLI .x20 .x6 (imm6 (64-r))]
theorem doRest (s : MachineState) (r n : Nat) (r64 : r<64) (hn : 0<n ∧ n≤64) (big : 64≤r+n) :
    ∃ t,Straight s (restOps r n) t ∧ t.mem=s.mem ∧
      ((∀ k,n≤k → k<64 → (s.getReg .x6).getLsbD k=false) → (r+n)%64≠0 → ∀ m : Word,t.getReg .x20=restWord r n (s.getReg .x6) m) ∧
      ∀ k,k≠.x20 → t.getReg k=s.getReg k := by
  unfold restOps
  split
  next z=>exact ⟨s,.nil _,rfl,fun _ h=>False.elim (h z),fun _ _=>rfl⟩
  next nz=>
    let t:=alu s .x20 (s.getReg .x6 >>> (64-r))
    refine ⟨t,shiftR _ _ _ _ (by omega),rfl,fun hv _ m=>?_,fun k ne=>aluKeep _ _ _ _ ne.symm⟩
    rw [show t.getReg .x20=s.getReg .x6 >>> (64-r) from aluGet _ _ _ (by decide)]
    apply BitVec.eq_of_getLsbD_eq;intro j hj
    rw [bitRest r n j (s.getReg .x6) m r64 hn hj nz,BitVec.getLsbD_ushiftRight]
    by_cases yes:j<(r+n)%64
    · rw [if_pos yes,if_neg (show ¬r+n<64 by omega)]
    · rw [if_neg yes]
      by_cases in64:64-r+j<64
      · exact hv _ (by omega) in64
      · exact BitVec.getLsbD_of_ge _ _ (by omega)

def storeOps (r n off : Nat) : List Instr := if 64≤r+n then [.SD .x19 (dataReg r) (imm12 off)] else []
def chunkOps (r n so off : Nat) : List Instr :=
  if r+n<64 then (if r=0 then [.LD .x20 .x12 (imm12 so)] else [.LD .x6 .x12 (imm12 so),.SLLI .x7 .x6 (imm6 r),.OR .x20 .x7 .x20])
  else [.LD .x6 .x12 (imm12 so)] ++ joinOps r ++ storeOps r n off ++ restOps r n

theorem doChunk (s : MachineState) (r n so off src dst : Nat) (r8 : r<64) (n8 : 0<n ∧ n≤64)
    (srcPtr : s.getReg .x12+signExtend12 (imm12 so)=W src)
    (dstPtr : s.getReg .x19+signExtend12 (imm12 off)=W dst) (ss : Safe src 8) (ds : Safe dst 8) :
    let v:=s.getMem (W src)
    ∃ t,Straight s (chunkOps r n so off) t ∧
      (∀ k,k≠.x6 → k≠.x7 → k≠.x20 → t.getReg k=s.getReg k) ∧
      ((∀ k,n≤k → k<64 → v.getLsbD k=false) → (r≠0 → ∀ k,r≤k → k<64 → (s.getReg .x20).getLsbD k=false) →
        (r+n)%64≠0 → t.getReg .x20=restWord r n v (mergeWord r v (s.getReg .x20))) ∧
      (if 64≤r+n then Wrote s t dst 8 (extractByte (mergeWord r v (s.getReg .x20))) else t.mem=s.mem) := by
  let v:=s.getMem (W src)
  by_cases low:r+n<64
  · by_cases z:r=0
    · subst r
      let u:=(s.setReg .x20 v).setPC (s.pc+4)
      have load : Straight s [.LD .x20 .x12 (imm12 so)] u:=justLoad _ _ _ _ _ srcPtr ss
      refine ⟨u,by rw [chunkOps,if_pos low,if_pos rfl];exact load,
        fun k _ _ c=>MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ c.symm),fun hv _ nz=>?_,
        by rw [if_neg (by omega)];rfl⟩
      rw [show u.getReg .x20=v from MachineState.getReg_setPC.trans (MachineState.getReg_setReg_eq (by decide))]
      apply BitVec.eq_of_getLsbD_eq;intro j hj
      rw [bitRest 0 n j v _ (by omega) n8 hj nz,if_pos low,bitMerge v _ hj (fun _ h=>absurd rfl h)]
      by_cases yes:j<(0+n)%64
      · simp only [if_pos yes,Nat.not_lt_zero,if_false,Nat.sub_zero]
      · rw [if_neg yes];exact hv j (by omega) hj
    · let u:=(s.setReg .x6 v).setPC (s.pc+4)
      have load : Straight s [.LD .x6 .x12 (imm12 so)] u:=justLoad _ _ _ _ _ srcPtr ss
      let w:=alu u .x7 (u.getReg .x6 <<< r)
      let t:=alu w .x20 (w.getReg .x7 ||| w.getReg .x20)
      have a:=shiftL u .x7 .x6 r (by omega)
      have b : Straight w [.OR .x20 .x7 .x20] t:=.one rfl rfl
      have u6 : u.getReg .x6=v:=MachineState.getReg_setPC.trans (MachineState.getReg_setReg_eq (by decide))
      have u20 : u.getReg .x20=s.getReg .x20:=MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ (by decide))
      have val : t.getReg .x20=mergeWord r v (s.getReg .x20):=by
        rw [show t.getReg .x20=_ from aluGet _ _ _ (by decide),show w.getReg .x7=_ from aluGet _ _ _ (by decide),
          show w.getReg .x20=_ from aluKeep _ _ _ _ (by decide),u6,u20,mergeWord,if_neg z]
      refine ⟨t,by simpa only [chunkOps,if_pos low,if_neg z,List.cons_append,List.nil_append] using load.append (a.append b),
        fun k a6 a7 a20=>(aluKeep _ _ _ _ a20.symm).trans ((aluKeep _ _ _ _ a7.symm).trans
          (MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ a6.symm))),fun hv hp nz=>?_,
        by rw [if_neg (by omega)];rfl⟩
      rw [val];apply BitVec.eq_of_getLsbD_eq;intro j hj
      rw [bitRest r n j v _ r8 n8 hj nz,if_pos low]
      by_cases yes:j<(r+n)%64
      · rw [if_pos yes]
      · rw [if_neg yes,bitMerge v _ hj (fun a b=>hp b j a hj)]
        rw [if_neg (show ¬j<r by omega)];exact hv _ (by omega) (by omega)
  have load : Straight s [.LD .x6 .x12 (imm12 so)] (alu s .x6 v):=justLoad _ _ _ _ _ srcPtr ss
  let u:=alu s .x6 v
  obtain ⟨m,join,memJ,regJ,keepJ⟩:=doJoin u r r8
  have six : u.getReg .x6=v:=aluGet _ _ _ (by decide)
  have saved : m.getReg .x6=v:=(keepJ _ (by decide)).trans six
  have prev : u.getReg .x20=s.getReg .x20:=aluKeep _ _ _ _ (by decide)
  rw [six,prev] at regJ
  have out := (keepJ .x19 (by decide)).trans (aluKeep s .x6 v .x19 (by decide))
  let value := mergeWord r v (s.getReg .x20)
  have flush : 64≤r+n:=by omega
  have store : ∃ w,Straight m (storeOps r n off) w ∧ (∀ k,w.getReg k=m.getReg k) ∧
      Wrote s w dst 8 (extractByte value) := by
    obtain ⟨x,wr⟩:=writeWord m .x19 (dataReg r) off dst (by rw [out];exact dstPtr) ds
    simp only [storeOps,if_pos flush]
    refine ⟨_,x,fun k=>by cases k <;> rfl,?_⟩
    intro a ba;rw [wr a ba,regJ];change _=if _ then _ else byte s a
    have eqB : byte m a=byte s a:=by simp only [byte,MachineState.getByte,MachineState.getMem,memJ];rfl
    rw [eqB]
  obtain ⟨w,wr,keepW,result⟩:=store
  have w6 : w.getReg .x6=v:=(keepW _).trans saved
  obtain ⟨t,rest,memT,tail,keepT⟩:=doRest w r n r8 n8 flush
  refine ⟨t,by simpa only [chunkOps,if_neg low] using ((load.append join).append wr).append rest,fun k a b c=>(keepT k c).trans
    ((keepW k).trans ((keepJ k b).trans (aluKeep s .x6 v k a.symm))),fun hv _ h=>by rw [tail (by rw [w6];exact hv) h,w6],?_⟩
  simp only [if_pos flush] at result ⊢;exact result.mem memT
end CommitGolfCandidate.S10
