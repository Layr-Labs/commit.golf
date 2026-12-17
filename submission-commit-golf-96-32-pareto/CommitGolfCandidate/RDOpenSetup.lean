import CommitGolfCandidate.RungAProgram
import CommitGolfCandidate.RDOpenCopy
import CommitGolfCandidate.RDOpenCover
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
namespace CommitGolfCandidate.RungD.Opener
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open R4b (Agree NRegs number)
open S4.Machine (W Code indexBase valueBase proofBase)
open Late (rowBase nodeAddress levelCount pcAt)
def beforeParity (k r i : Nat) : NRegs := fun q=>match q with
  | .x22=>some (i/3) | .x20=>some (rowBase+552*(i/3/2)) | _=>loaded k r i q
def afterParity (k r i : Nat) : NRegs := fun q=>if q=.x6 then some (i/3%2) else beforeParity k r i q
def quotientRegs (k r i : Nat) : NRegs := fun q=>if q=.x22 then some (i/3) else loaded k r i q
def copyRegs (k r i : Nat) : NRegs := fun q=>match q with
  | .x22=>some (i/3) | .x20=>some (triple (i/3)-120) | .x21=>some (tdAddress+96*(i/3)) | _=>loaded k r i q
def endOnes (k r g : Nat) : NRegs := fun q=>match q with
  | .x22=>some (32*g) | .x19=>some (96*g) | _=>baseRegs k r q
def onesRegs (k r g n : Nat) : NRegs := fun q=>match q with
  | .x20=>some (triple (32*g+n)-120) | .x21=>some (nodeAddress 1 (32*g+n)) | .x6=>some (levelCount 1) | _=>endOnes k r g q
def copyIndex : List Op := [.pos .x6 .x0 3, .div .x22 .x19 .x6, .shr .x7 .x22 1, .pos .x28 .x0 552, .mul .x7 .x7 .x28, .add .x20 .x24 .x7]
theorem copyIndexSite : Site 37366 copyIndex 6 12 := by decide +kernel
theorem copyIndexFacts (k r i : Nat) (bi:i<16777216) (bk:k≤16777216) :
    okList (loaded k r i) copyIndex ∧ Includes (beforeParity k r i) (finalRegs (loaded k r i) copyIndex) := by
  constructor
  · simp [copyIndex,okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,baseRegs,zeroRegs,loaded,tdAddress,indexBase,proofBase,valueBase,rowBase, beforeParity,afterParity,copyRegs,onesRegs,endOnes,triple, Late.levelOffset,nodeAddress,levelCount,Late.gapOffset,S4.layerOffset,S4.rowCount,S4.radix,S4.width,S4.span,LENGTH,LOG_LENGTH] <;> omega
  · intro q v e;cases q <;> simp [copyIndex,okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,baseRegs,zeroRegs,loaded,tdAddress,indexBase,proofBase,valueBase,rowBase, beforeParity,afterParity,copyRegs,onesRegs,endOnes,triple, Late.levelOffset,nodeAddress,levelCount,Late.gapOffset,S4.layerOffset,S4.rowCount,S4.radix,S4.width,S4.span,LENGTH,LOG_LENGTH] at e ⊢ <;> omega
def copyPointers : List Op := [.mul .x6 .x6 .x25, .add .x20 .x20 .x6, .shl .x6 .x22 5, .shl .x7 .x22 6, .add .x7 .x6 .x7, .add .x21 .x8 .x7]
theorem copyPointersSite : Site 37373 copyPointers 6 9 := by decide +kernel
theorem copyPointersFacts (k r i : Nat) (bi:i<16777216) (bk:k≤16777216) :
    okList (afterParity k r i) copyPointers ∧ Includes (copyRegs k r i) (finalRegs (afterParity k r i) copyPointers) := by
  constructor
  · simp [copyPointers,okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,baseRegs,zeroRegs,loaded,tdAddress,indexBase,proofBase,valueBase,rowBase, beforeParity,afterParity,copyRegs,onesRegs,endOnes,triple, Late.levelOffset,nodeAddress,levelCount,Late.gapOffset,S4.layerOffset,S4.rowCount,S4.radix,S4.width,S4.span,LENGTH,LOG_LENGTH] <;> omega
  · intro q v e;cases q <;> simp [copyPointers,okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,baseRegs,zeroRegs,loaded,tdAddress,indexBase,proofBase,valueBase,rowBase, beforeParity,afterParity,copyRegs,onesRegs,endOnes,triple, Late.levelOffset,nodeAddress,levelCount,Late.gapOffset,S4.layerOffset,S4.rowCount,S4.radix,S4.width,S4.span,LENGTH,LOG_LENGTH] at e ⊢ <;> omega
def oneHead : List Op := [.shr .x19 .x22 5, .shl .x22 .x19 5, .shl .x7 .x22 2, .sub .x19 .x7 .x22, .shl .x6 .x7 2, .add .x6 .x6 .x7, .shl .x7 .x7 6, .add .x6 .x6 .x7, .add .x20 .x24 .x6, .shl .x7 .x19 4, .hi .x6 131072, .pos .x6 .x6 64, .add .x6 .x8 .x6, .add .x21 .x6 .x7, .hi .x6 1365, .pos .x6 .x6 1366]
theorem oneHeadSite : Site 37403 oneHead 16 16 := by decide +kernel
theorem oneHeadFacts (k r i : Nat) (bi:i<16777216) (bk:k≤16777216) :
    okList (quotientRegs k r i) oneHead ∧ Includes (onesRegs k r (i/96) 0) (finalRegs (quotientRegs k r i) oneHead) := by
  constructor
  · simp [oneHead,quotientRegs,okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,baseRegs,zeroRegs,loaded,tdAddress,indexBase,proofBase,valueBase,rowBase, beforeParity,afterParity,copyRegs,onesRegs,endOnes,triple, Late.levelOffset,nodeAddress,levelCount,Late.gapOffset,S4.layerOffset,S4.rowCount,S4.radix,S4.width,S4.span,LENGTH,LOG_LENGTH] <;> omega
  · intro q v e;cases q <;> simp [oneHead,quotientRegs,okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,baseRegs,zeroRegs,loaded,tdAddress,indexBase,proofBase,valueBase,rowBase, beforeParity,afterParity,copyRegs,onesRegs,endOnes,triple, Late.levelOffset,nodeAddress,levelCount,Late.gapOffset,S4.layerOffset,S4.rowCount,S4.radix,S4.width,S4.span,LENGTH,LOG_LENGTH] at e ⊢ <;> omega

theorem parity (o : Oracle) (s : MachineState) (k r i : Nat) (pc:s.pc=pcAt 37372) (a:Agree (beforeParity k r i) s) :
    ∃ t,DetRun o image s 1 t 1 0 ∧ t.pc=pcAt 37373 ∧ t.mem=s.mem ∧ Agree (afterParity k r i) t := by
  let t:=R4b.alu s .x6 (W (i/3%2))
  have mask (n : Nat) : (W n &&& 1#64)=W (n%2) := by
    change (BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2^1-1))=_
    rw [←BitVec.ofNat_and,Nat.and_two_pow_sub_one_eq_mod]
  have first : DetRun o image s 1 t 1 0:=by
    apply DetRun.step1 ((S4.Machine.fetched .opening 37372 (by decide) s pc).trans (S4.Machine.stood (by decide : S4.Machine.stands .opening 37372 (.ANDI .x6 .x22 1))))
    change some (R4b.alu s .x6 (s.getReg .x22 &&& 1#64))=some t
    rw [a .x22 _ rfl,mask]
  refine ⟨t,first,(congrArg (·+4) pc).trans (Late.pc_succ _).symm,rfl,?_⟩
  intro q v h;unfold afterParity at h;split at h
  next eq=>subst q;cases h;exact R4b.aluGet _ _ _ (by decide)
  next neq=>exact (R4b.aluKeep _ _ _ _ (Ne.symm neq)).trans (a _ _ h)
theorem copyHead (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (i : Index) (C : Cover) (r : Nat)
    (s : MachineState) (pc:s.pc=pcAt 37366) (ag:Agree (loaded ps.card r i.val) s) (v:Opener.View o td ps C s) :
    ∃ u,DetRun o image s 37 u 46 0 ∧ u.pc=pcAt 37403 ∧ Agree (quotientRegs ps.card r i.val) u ∧ Opener.View o td ps (Opener.copied C i) u := by
  have bk:ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  obtain ⟨ok,form⟩:=copyIndexFacts ps.card r i.val i.isLt bk
  obtain ⟨a,x,pa,ma,ra,_⟩:=arithRun o _ _ _ _ _ s pc ag ok copyIndexSite
  obtain ⟨b,y,pb,mb,rb⟩:=parity o a ps.card r i.val pa (Agree.weaken ra form)
  obtain ⟨ok',form'⟩:=copyPointersFacts ps.card r i.val i.isLt bk
  obtain ⟨c,z,pc',mc,rc,_⟩:=arithRun o _ _ _ _ _ b pb rb ok' copyPointersSite
  have cc:=Agree.weaken rc form'
  obtain ⟨u,move,ip,regs,m⟩:=copyRun o c i pc' (cc .x20 _ rfl) (cc .x21 _ rfl)
  refine ⟨u,((x.trans y).trans z).trans move,ip,?_,((v.same (mc.trans (mb.trans ma))).copied i m)⟩
  intro q n h
  have ne:q≠.x29:=by rintro rfl;cases h
  apply (regs _ ne).trans
  apply cc
  cases q <;> first | exact h | contradiction
end CommitGolfCandidate.RungD.Opener
