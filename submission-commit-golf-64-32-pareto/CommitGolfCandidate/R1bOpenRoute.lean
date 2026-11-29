import CommitGolfCandidate.R1bRoutes
import CommitGolfCandidate.ProjectedHalfword

namespace CommitGolfCandidate.R1b.Opening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Machine
open R1bPC (pcAt)
set_option maxRecDepth 16384

def packNow (n len : Nat) : Bool := decide (n=128 ∧ 67616<len)
def extra (n len : Nat) : Nat := if n≠128 then 5 else if len≤67616 then 8 else if len=67840 then 4491 else 4495
def returnPC := pcAt 12624

private theorem relative (i j : Nat) (d : BitVec 21) (s : MachineState)
    (bound : i<12697) (here : s.pc=pcAt i) (word : stands .opening i (.JAL .x0 d))
    (target : pcAt i+signExtend21 d=pcAt j) : Runs .opening s (s.setPC (pcAt j)) 1 1 := by
  apply one bound here _ (stood word)
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,here,target]

private def step (s : MachineState) (i : Instr) := execInstrBr s i

structure Routed (n len : Nat) (s t : MachineState) : Prop where
  run : Runs .opening s t (if n≠128 then 4 else if packNow n len then 6 else 7)
    (if n≠128 then 4 else if packNow n len then 6 else 7)
  pc : t.pc=if packNow n len then pcAt 1442 else returnPC
  packet : packNow n len=true → Codec.Input false t
  length : t.getReg .x11=s.getReg .x11
  memory : t.mem=s.mem

theorem route (n len : Nat) (s : MachineState) (atPC : s.pc=pcAt 664)
    (nReg : s.getReg .x16=W n) (nBound : n<2^64) (lReg : s.getReg .x11=W len) (lBound : len<2^64)
    (base : s.getReg .x20=W proofBase) : ∃ t,Routed n len s t := by
  let a:=s.setPC (pcAt 1435)
  let b:=step a (.ADDI .x6 .x0 128)
  have oneA:=Codec.openEnter s atPC
  have oneB:=one (c:=.opening) (n:=1435) (by decide) (show a.pc=pcAt 1435 from rfl)
    (.ADDI .x6 .x0 128) (by apply stood; decide) (show ordinaryStep a _=some b from rfl)
  have test : b.getReg .x16=b.getReg .x6 ↔ n=128 := by
    change s.getReg .x16=128 ↔ _;rw [nReg]
    constructor
    · intro h;exact wordNumber nBound (by decide : 128<2^64) h
    · rintro rfl;rfl
  by_cases batch : n=128
  · let c:=b.setPC (pcAt 1438)
    have oneC:=one (c:=.opening) (n:=1436) (by decide) (show b.pc=pcAt 1436 from rfl)
      (.BEQ .x16 .x6 8) (by apply stood; decide) (show ordinaryStep b _=some c by
        simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,c,test.mpr batch,show b.pc=pcAt 1436 from rfl,pcAt,signExtend13])
    let d:=step c (.LUI .x6 17)
    let e:=step d (.ADDI .x6 .x6 2080)
    have oneD:=one (c:=.opening) (n:=1438) (by decide) (show c.pc=pcAt 1438 from rfl)
      (.LUI .x6 17) (by apply stood; decide) (show ordinaryStep c _=some d from rfl)
    have oneE:=one (c:=.opening) (n:=1439) (by decide) (show d.pc=pcAt 1439 from rfl)
      (.ADDI .x6 .x6 2080) (by apply stood; decide) (show ordinaryStep d _=some e from rfl)
    have cmp : (e.getReg .x6).ult (e.getReg .x11)=decide (67616<len) := by
      have lim : e.getReg .x6=67616#64 := by change 69632#64+signExtend12 2080=_;decide
      have old : e.getReg .x11=s.getReg .x11 := rfl
      have natural : (W len).toNat=len := by rw [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lBound]
      change decide ((e.getReg .x6).toNat < (e.getReg .x11).toNat)=_
      rw [lim,old,lReg,natural,show (67616#64).toNat=67616 by decide]
    have ran:=(oneA.trans oneB |>.trans oneC |>.trans oneD |>.trans oneE)
    by_cases long : 67616<len
    · let f:=e.setPC (pcAt 1442)
      have oneF:=one (c:=.opening) (n:=1440) (by decide) (show e.pc=pcAt 1440 from rfl)
        (.BLTU .x6 .x11 8) (by apply stood; decide) (show ordinaryStep e _=some f by
          simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,cmp,long,show e.pc=pcAt 1440 from rfl,f,pcAt,signExtend13])
      refine ⟨f,⟨by simpa [packNow,batch,instructionCycles,long] using ran.trans oneF,?_,?_,rfl,rfl⟩⟩
      · simp [packNow,batch,long,f,MachineState.setPC]
      · intro _
        exact ⟨base, by change (69632#64 + signExtend12 2080) = W 67616; decide⟩
    · let f:=e.setPC (pcAt 1441)
      have oneF:=one (c:=.opening) (n:=1440) (by decide) (show e.pc=pcAt 1440 from rfl)
        (.BLTU .x6 .x11 8) (by apply stood; decide) (show ordinaryStep e _=some f by
          simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,cmp,long,show e.pc=pcAt 1440 from rfl,f,pcAt,signExtend13])
      have last:=relative 1441 12624 44732 f (by decide) rfl (by decide) (by decide)
      exact ⟨f.setPC (pcAt 12624),⟨by simpa [batch,instructionCycles,packNow,long] using (ran.trans oneF).trans last,
        by simp [packNow,long,returnPC,MachineState.setPC],by simp [packNow,long],rfl,rfl⟩⟩
  · let c:=b.setPC (pcAt 1437)
    have oneC:=one (c:=.opening) (n:=1436) (by decide) (show b.pc=pcAt 1436 from rfl)
      (.BEQ .x16 .x6 8) (by apply stood; decide) (show ordinaryStep b _=some c by
        simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,c,mt test.mp batch,show b.pc=pcAt 1436 from rfl,pcAt])
    have last:=relative 1437 12624 44748 c (by decide) rfl (by decide) (by decide)
    exact ⟨c.setPC (pcAt 12624),⟨by simpa [batch,instructionCycles] using ((oneA.trans oneB).trans oneC).trans last,
      by simp [packNow,batch,returnPC,MachineState.setPC],by simp [packNow,batch],rfl,rfl⟩⟩

def tagOffset (len : Nat) := if len=67840 then 67616 else 67614
def lowLength (len : Nat) : Word := if len=67840 then signExtend12 2080 else signExtend12 2079
def prepareCost (len : Nat) := if len=67840 then 5 else 9

structure Prepared (len : Nat) (s t : MachineState) (spent : Nat := 0) : Prop where
  run : Runs .opening s t (prepareCost len - spent) (prepareCost len - spent)
  pc : t.pc=pcAt (Codec.entry false)
  packet : Codec.Input false t
  length : t.getReg .x11=s.getReg .x11
  tag : t.getReg .x18=W (proofBase+tagOffset len)
  low : t.getReg .x19=lowLength len
  bytes : ∀ i, i<67840 → Codec.original t i =
    if len=67840 then Codec.original s i else Carry.partialSource (Codec.original s) i

private theorem copiedPrefix (s : MachineState) (i : Nat) (hi : i<67840) :
    let a:=W (proofBase+67614)
    let b:=W (proofBase+67836)
    let t:=s.setHalfword b (s.getHalfword a)
    Codec.original t i=Carry.partialSource (Codec.original s) i := by
  let a:=W (proofBase+67614)
  let b:=W (proofBase+67836)
  let t:=s.setHalfword b (s.getHalfword a)
  obtain ⟨left,right⟩:=ProjectedHalfword.copy_bytes s a b (by decide) (by decide)
  change t.getByte (W (proofBase+i))=_
  by_cases first : i=67836
  · subst i;exact left
  by_cases second : i=67837
  · subst i;exact right
  rw [Carry.partialSource,if_neg first,if_neg second]
  apply ProjectedHalfword.store_outside _ _ _ _ (by decide)
  constructor
  · intro eq;apply first
    have := wordNumber (by unfold proofBase;omega) (by decide) eq
    omega
  · intro eq;apply second
    change W (proofBase+i)=W (proofBase+67837) at eq
    have := wordNumber (by unfold proofBase;omega) (by decide) eq
    omega

private theorem prepareFromBranch (c : MachineState) (len : Nat) (cp : c.pc=pcAt 1445)
    (args : Codec.Input false c) (address : c.getReg .x18=W (proofBase+67616))
    (low : c.getReg .x19=signExtend12 2080) (eq : c.getReg .x11=c.getReg .x9 ↔ len=67840) :
    ∃ t, Prepared len c t 3 := by
  obtain ⟨base,offset⟩:=args
  by_cases full : len=67840
  · let d:=c.setPC (pcAt 1450)
    have branch:=one (c:=.opening) (n:=1445) (by decide) cp (.BEQ .x11 .x9 20) (stood (by decide))
      (show ordinaryStep c _=some d by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        eq.mpr full,cp,d,pcAt,signExtend13])
    let t:=d.setPC (pcAt (Codec.entry false))
    have last:=relative 1450 (Codec.entry false) 26764 d (by decide) rfl (by decide) (by decide)
    refine ⟨t,⟨by simpa [prepareCost,full,instructionCycles] using branch.trans last,
      rfl,⟨by change c.getReg .x20=_;exact base,by change c.getReg .x6=_;exact offset⟩,rfl,by rw [tagOffset,if_pos full];change c.getReg .x18=_;exact address,
      by rw [lowLength,if_pos full];change c.getReg .x19=_;exact low,?_⟩⟩
    intro i _
    simp only [if_pos full];rfl
  · let d:=c.setPC (pcAt 1446)
    have branch:=one (c:=.opening) (n:=1445) (by decide) cp (.BEQ .x11 .x9 20) (stood (by decide))
      (show ordinaryStep c _=some d by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        mt eq.mp full,cp,d,pcAt])
    let e:=execInstrBr d (.LHU .x8 .x18 4094)
    let f:=execInstrBr e (.SH .x18 .x8 220)
    let g:=execInstrBr f (.ADDI .x18 .x18 4094)
    let h:=execInstrBr g (.ADDI .x19 .x19 4095)
    have ep : e.pc=pcAt 1447:=rfl
    have fp : f.pc=pcAt 1448:=rfl
    have gp : g.pc=pcAt 1449:=rfl
    have hp : h.pc=pcAt 1450:=rfl
    have source : d.getReg .x18+signExtend12 4094=W (proofBase+67614) := by change c.getReg .x18+_=_;rw [address];rfl
    have dest : e.getReg .x18+signExtend12 220=W (proofBase+67836) := by change c.getReg .x18+_=_;rw [address];rfl
    have validRead : accessValid (d.getReg .x18+signExtend12 4094) 2=true := by rw [source];decide
    have validWrite : accessValid (e.getReg .x18+signExtend12 220) 2=true := by rw [dest];decide
    have readRun:=one (c:=.opening) (n:=1446) (by decide) (show d.pc=pcAt 1446 from rfl)
      (.LHU .x8 .x18 4094) (stood (by decide)) (show ordinaryStep d _=some e by
        change (if accessValid _ 2 then some _ else none)=_;rw [validRead];rfl)
    have writeRun:=one (c:=.opening) (n:=1447) (by decide) ep
      (.SH .x18 .x8 220) (stood (by decide)) (show ordinaryStep e _=some f by
        change (if accessValid _ 2 then some _ else none)=_;rw [validWrite];rfl)
    have move:=stepAdd .opening f 1448 .x18 .x18 4094 (by decide) fp (stood (by decide))
    have dec:=stepAdd .opening g 1449 .x19 .x19 4095 (by decide) gp (stood (by decide))
    let t:=h.setPC (pcAt (Codec.entry false))
    have last:=relative 1450 (Codec.entry false) 26764 h (by decide) hp (by decide) (by decide)
    refine ⟨t,⟨by simpa [prepareCost,full,instructionCycles] using ((((branch.trans readRun).trans writeRun).trans move).trans dec).trans last,
      rfl,⟨by change c.getReg .x20=_;exact base,by change c.getReg .x6=_;exact offset⟩,rfl,by rw [tagOffset,if_neg full];change d.getReg .x18+signExtend12 4094=_;exact source,
      by rw [lowLength,if_neg full];change g.getReg .x19+signExtend12 4095=_
         have old : g.getReg .x19=c.getReg .x19 := rfl
         rw [old,low];decide,?_⟩⟩
    intro i hi
    rw [if_neg full]
    have eqmem : t.mem=(c.setHalfword (W (proofBase+67836)) (c.getHalfword (W (proofBase+67614)))).mem := by
      have v : ((e.getReg .x8).truncate 16)=c.getHalfword (W (proofBase+67614)) := by
        change ((d.getHalfword (d.getReg .x18+signExtend12 4094)).zeroExtend 64).truncate 16=_
        rw [source]
        exact (BitVec.setWidth_setWidth_of_le _ (by decide : 16≤64)).trans rfl
      change (e.setHalfword (e.getReg .x18+signExtend12 220) ((e.getReg .x8).truncate 16)).mem=_
      rw [dest,v];rfl
    simpa only [Codec.original,byte,MachineState.getByte,MachineState.getMem,eqmem] using copiedPrefix c i hi


/-- The shorter packet saves the final halfword of the retained prefix in the unused
suffix of the absent last frontier digest. Both routes use the same carrier program. -/
theorem prepare (s : MachineState) (len : Nat) (pc : s.pc=pcAt 1442) (args : Codec.Input false s)
    (length : s.getReg .x11=W len) (small : len<2^64) :
    ∃ t,Prepared len s t := by
  obtain ⟨base,offset⟩:=args
  let a:=execInstrBr s (.ADD .x18 .x20 .x6)
  let b:=execInstrBr a (.ADDI .x9 .x6 224)
  let c:=execInstrBr b (.ADDI .x19 .x0 2080)
  have aRun:=one (c:=.opening) (n:=1442) (by decide) pc (.ADD .x18 .x20 .x6) (stood (by decide))
    (show ordinaryStep s _=some a from rfl)
  have ap : a.pc=pcAt 1443:=by change s.pc+4=_;rw [pc];rfl
  have bp : b.pc=pcAt 1444:=addPC .x9 .x6 224 ap
  have cp : c.pc=pcAt 1445:=addPC .x19 .x0 2080 bp
  have bRun:=stepAdd .opening a 1443 .x9 .x6 224 (by decide) ap (stood (by decide))
  have cRun:=stepAdd .opening b 1444 .x19 .x0 2080 (by decide) bp (stood (by decide))
  have run:=((aRun.trans bRun).trans cRun)
  have address : c.getReg .x18=W (proofBase+67616) := by change s.getReg .x20+s.getReg .x6=_;rw [base,offset];rfl
  have eq : c.getReg .x11=c.getReg .x9 ↔ len=67840 := by
    have v : c.getReg .x9=W 67840:=by change s.getReg .x6+signExtend12 224=_;rw [offset];rfl
    rw [v,show c.getReg .x11=s.getReg .x11 from rfl,length]
    exact ⟨wordNumber small (by decide),fun h=>h ▸ rfl⟩
  have low : c.getReg .x19=signExtend12 2080 := by
    change (0 : Word) + signExtend12 2080 = _
    exact BitVec.zero_add _
  obtain ⟨t,tail⟩ := prepareFromBranch c len cp ⟨base,offset⟩ address low eq
  refine ⟨t,⟨?_,tail.pc,tail.packet,tail.length,tail.tag,tail.low,tail.bytes⟩⟩
  have time : 3+(prepareCost len-3)=prepareCost len := by unfold prepareCost;split <;> decide
  simpa only [instructionCycles,time,Nat.sub_zero] using run.trans tail.run

end CommitGolfCandidate.R1b.Opening
