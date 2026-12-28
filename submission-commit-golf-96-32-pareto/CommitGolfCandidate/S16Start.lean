import CommitGolfCandidate.S16Tables
import CommitGolfCandidate.S16WriterLoop
import CommitGolfCandidate.S16Prelude
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open R4b (NRegs Agree alu aluGet aluKeep)
open S4.Machine (W byte proofBase valueBase indexBase)
open S4.Open (initial tdBase)
open Late (pcAt Trapdoor)
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000
attribute [local irreducible] readBuffer RungA.DetRun

theorem emptyMark (td : Trapdoor) (ps : Positions) (j : Nat) (hj:j<360) : byte (initial td ps) (1024+j)=0 := by
  apply (initial_input_byte Artifact.submission .opening (td,ps) (1024+j) (by omega)).trans
  unfold inputByte
  change (match [fixedBuffer tdBase td,positionsBuffer indexBase ps].find? _ with
      | some b=>b.byteAt (1024+j-b.address)
      | none=>if MEMORY_BYTES≤1024+j then _ else _)=_
  have h₁ : ¬tdBase≤1024+j:=by unfold tdBase;omega
  have h₂ : ¬indexBase≤1024+j:=by unfold indexBase;omega
  have h₃ : ¬MEMORY_BYTES≤1024+j:=by unfold MEMORY_BYTES;omega
  simp [List.find?_cons,fixedBuffer,positionsBuffer,h₁,h₂,h₃]

private theorem oneByte (s : MachineState) (a : Nat) : readBuffer s a 1=byte s a :=
  (show (readBuffer s a 1).extractLsb' (8*0) 8=readBuffer s a 1 from BitVec.extractLsb'_eq_self).symm.trans (read_buffer_byte s a 1 0 (by decide))

theorem emptyOutput {o ps td start} (v : View o td ps (seen ps) start) : Output start start [] [] 0 := by
  refine ⟨fun _ _ _=>rfl,fun _ impossible=>False.elim (Nat.not_lt_zero _ impossible),?_,S4.Open.containsEmpty _ _⟩
  intro j hj
  have mem:=v.frame (1024+j) 1 (by omega) (Or.inl (by omega))
  rw [oneByte,oneByte] at mem
  exact mem.trans (emptyMark td ps j hj)

def testedAbi (k : Nat) : NRegs := fun q=>if q=.x6 then some 128 else abi k q
def preGP (b : Bool) (k : Nat) : NRegs
  | .x0=>some 0 | .x8=>some 4294971424 | .x9=>some indexBase | .x18|.x19=>some proofBase
  | .x20=>some (Late.rowBase+72) | .x22=>some (if b then 0 else k) | .x25=>some 3
  | .x21=>if b then some 1024 else none | .x26=>if b then some 1 else none | .x27=>if b then some 64 else none
  | .x23|.x24=>if b then some 0 else none | _=>none
def readyGP (b : Bool) (k : Nat) : NRegs := fun q=>if q=.x3 then some 2048 else preGP b k q

private theorem completeGP (k : Nat) : okList (preGP true k) gpSetup ∧ Includes (readyGP true k) (finalRegs (preGP true k) gpSetup) := by
  constructor
  · simp [okList,Op.ok,Op.dst,Op.inputs,Op.put,Op.val,R4b.number,preGP,gpSetup] <;> decide
  · intro q val eq;cases q <;> simp [readyGP,preGP,gpSetup,finalRegs,Op.put,Op.dst,Op.val,R4b.number] at eq ⊢ <;> omega

private theorem baseSetup (b : Bool) (k : Nat) :
    let ops:=if b then batchSetup else normalSetup
    okList (testedAbi k) ops ∧ Includes (if b then preGP true k else readyGP false k) (finalRegs (testedAbi k) ops) := by
  cases b <;> constructor
  all_goals first | (intro q val eq;cases q <;> simp [testedAbi,abi,keptRegs,preGP,readyGP,normalSetup,batchSetup,finalRegs,Op.put,Op.dst,Op.val,R4b.number,Late.rowBase,indexBase,proofBase] at eq ⊢ <;> omega) |
    (simp [testedAbi,abi,keptRegs,preGP,readyGP,normalSetup,batchSetup,okList,Op.ok,Op.inputs,Op.put,Op.dst,Op.val,R4b.number] <;> decide)

theorem firstBranch (o : Oracle) (k : Nat) (s : MachineState) (fit:k≤16777216) (abiOk:Agree (abi k) s) (pc:s.pc=pcAt 566) :
    let t:=s.setPC (pcAt (if k=0 then 567 else 571))
    RungA.DetRun o RungA.image s 1 t 1 0 := by
  have go:=S4.Machine.branch .opening 566 571 .x16 .x0 false (by decide +kernel) s pc
  have e:((s.getReg .x16==s.getReg .x0)==false)=decide (k≠0):=by
    rw [abiOk .x16 k rfl];change ((W k==W 0)==false)=_
    rw [S4.Machine.eqNatural _ _ (by omega) (by decide)];by_cases h:k=0 <;> simp [h]
  rw [e] at go;apply RungA.liftRun;by_cases h:k=0 <;> simpa [h] using go

private theorem setup (o : Oracle) (s : MachineState) (k : Nat) (non:0<k) (fit:k≤16777216) (pc:s.pc=pcAt 566)
    (regs:Agree (abi k) s) :
    let b:=decide (k=128)
    ∃ t,RungA.DetRun o RungA.image s (if b then 19 else 15) t (if b then 19 else 15) 0 ∧
      t.pc=pcAt (tableAt b 0) ∧ t.mem=s.mem ∧ Agree (readyGP b k) t := by
  have st:=firstBranch o k s fit regs pc
  rw [if_neg (by omega : k≠0)] at st
  let u:=s.setPC (pcAt 571)
  let v:=alu u .x6 (W 128)
  obtain ⟨im,ip⟩:=addI o u 571 .x6 .x0 128 (W 128) (by decide) rfl (by decide +kernel) rfl
  have recorded : Agree (testedAbi k) v:=by
    intro q n e;unfold testedAbi at e;split at e
    next same=>subst q;cases e;exact aluGet _ _ _ (by decide)
    next ne=>exact (aluKeep _ _ _ _ (Ne.symm ne)).trans (regs _ _ e)
  let b:=decide (k=128)
  have choice:=S4.Machine.alternate .opening 572 574 968 .x16 .x6 true (by decide +kernel) (by decide +kernel) rfl v ip
  have cmp : ((v.getReg .x16==v.getReg .x6)==true)=b:=by
    rw [recorded .x16 k rfl,recorded .x6 128 rfl,S4.Machine.eqNatural _ _ (by omega) (by decide)];simp [b]
  rw [cmp] at choice
  change ∃ t,RungA.DetRun o RungA.image s (if b then 19 else 15) t (if b then 19 else 15) 0 ∧ t.pc=pcAt (tableAt b 0) ∧ t.mem=s.mem ∧ Agree (readyGP b k) t
  by_cases batch:b=true
  · rw [batch] at choice ⊢
    let w:=v.setPC (pcAt 574)
    have edge : RungA.DetRun o RungA.image v 1 w 1 0:=RungA.liftRun o choice
    obtain ⟨a,init,ap,am,regs',_⟩:=arithRun o 574 13 13 batchSetup _ w rfl recorded (baseSetup true k).1 batchSetupSite
    let z:=a.setPC (pcAt 609)
    have jump : RungA.DetRun o RungA.image a 1 z 1 0:=RungA.liftRun o (S4.Machine.jump .opening 587 609 a ap (by decide +kernel))
    obtain ⟨t,gp,tp,tm,all,_⟩:=arithRun o 609 2 2 gpSetup _ z rfl (forget regs' (baseSetup true k).2) (completeGP k).1 gpSetupSite
    exact ⟨t,((((st.trans im).trans edge).trans init).trans jump).trans gp,tp,tm.trans am,forget all (completeGP k).2⟩
  · have no:b=false:=Bool.eq_false_iff.mpr batch
    rw [no] at choice ⊢
    let w:=v.setPC (pcAt 968)
    have edge : RungA.DetRun o RungA.image v 2 w 2 0:=RungA.liftRun o choice
    obtain ⟨t,init,tp,tm,all,_⟩:=arithRun o 968 11 11 normalSetup _ w rfl recorded (baseSetup false k).1 normalSetupSite
    exact ⟨t,((st.trans im).trans edge).trans init,tp,tm,forget all (baseSetup false k).2⟩

theorem writerStart {o td ps} (s : MachineState) (pc:s.pc=pcAt 566) (regs:Agree (abi ps.card) s) (v:View o td ps (seen ps) s) (non:0<ps.card) :
    let b:=decide (ps.card=BATCH)
    ∃ t,RungA.DetRun o RungA.image s (if b then 106 else 101) t (if b then 106 else 101) 0 ∧
      t.pc=pcAt (Machine.Open.recordPC b) ∧ StreamRegs b 0 ps.card 0 t ∧ Output s t [] [] 22 := by
  let k:=ps.card;let b:=decide (k=128)
  have limit:k≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  obtain ⟨u,head,up,mem,ready⟩:=setup o s k non limit pc regs
  obtain ⟨w,_,run,wp,values,keep⟩:=tableRun o b s u [] ((emptyOutput v).mem mem) up (ready .x8 _ (by cases b <;> rfl)) (ready .x3 _ rfl) 22 le_rfl
  have wr : Agree (readyGP b k) w := by
    intro q n eq;by_cases same:q=.x6
    · subst q;cases b <;> contradiction
    · exact (keep q same).trans (ready q n eq)
  change RungA.DetRun o RungA.image s (if b then 19 else 15) u (if b then 19 else 15) 0 at head
  change ∃ t,RungA.DetRun o RungA.image s (if b then 106 else 101) t (if b then 106 else 101) 0 ∧ t.pc=pcAt (Machine.Open.recordPC b) ∧ StreamRegs b 0 k 0 t ∧ Output s t [] [] 22
  by_cases batch : b=true
  · have eq:k=128:=of_decide_eq_true batch
    rw [batch] at wp run wr head
    let t:=alu w .x22 (W 128)
    obtain ⟨inc,tp⟩:=addI o w 697 .x22 .x0 128 (W 128) (by decide) wp (by decide +kernel) rfl
    have out : StreamRegs true 0 k 0 t:=by
      constructor
      all_goals first | (intro _;refine ⟨?_,?_,?_,?_,?_⟩ <;> exact (aluKeep w _ _ _ (by decide)).trans (wr _ _ rfl)) |
        exact (aluKeep w _ _ _ (by decide)).trans (wr _ _ rfl) | (rw [eq];exact aluGet _ _ _ (by decide))
    rw [batch];exact ⟨t,(head.trans run).trans inc,tp,out,values.mem rfl⟩
  · have no:b=false:=Bool.eq_false_iff.mpr batch
    rw [no] at wp run wr head
    have out : StreamRegs false 0 k 0 w:=by
      constructor <;> first | exact wr _ _ rfl | simp
    rw [no];exact ⟨w,head.trans run,wp,out,values⟩
end CommitGolfCandidate.S16.Open
