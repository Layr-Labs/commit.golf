import CommitGolfCandidate.R1bCheckRepair
import CommitGolfCandidate.TwoPermutationPackedCheckerExit
namespace TwoPermutationPrototype.Packed.Checker
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.R1b
open R1bPC (pcAt)
open Machine (W Runs one)
open RV64 (wordAddress memoryView)
set_option maxRecDepth 8192

structure Header (x : CheckInput) (s : MachineState) extends DecoderFrame s x : Prop where
  pc : s.pc=4100
  factor : s.getReg .x6=500
  root : s.getReg .x11=4294971392
  indices : s.getReg .x13=8187289632
  values : s.getReg .x14=8321507424
  proof : s.getReg .x15=12616474720
  count : s.getReg .x16=W x.positions.card
  length : s.getReg .x17=W x.proof.length

def bad (x : CheckInput) := Route.ofInput x=.low ∨ Route.ofInput x=.high

private def returnHeader (s : MachineState) := (execInstrBr s (.ADDI .x6 .x0 500)).setPC (pcAt 1)

private theorem finishRoute (s : MachineState) (pc : s.pc=pcAt 10624) :
    Runs .check s (returnHeader s) 2 2 := by
  let t:=execInstrBr s (.ADDI .x6 .x0 500)
  have first:=one (c:=.check) (n:=10624) (by decide) pc _ (show decodeInstruction (Machine.Code.word .check 10624)=some (.base (.ADDI .x6 .x0 500)) from Machine.stood (by decide))
    (by rfl : ordinaryStep s _=some t)
  have ip : t.pc=pcAt 10625:=by change s.pc+4=_;rw [pc] <;> rfl
  exact first.trans (checkJump t 10625 1 (BitVec.ofInt 21 (-42496)) (by decide) ip (by decide) (by decide))

theorem front (x : CheckInput) (fits : x.proof.length≤8388615680) (ok : ¬bad x) :
    ∃ s steps cycles,steps≤10200 ∧ Runs .check (initial x) s steps cycles ∧ Header (wideInput x) s := by
  obtain ⟨t,run,ip,mem,length,ptr,keep⟩:=routeRun x fits
  have prev : ByteImage t x := by intro a _;simp only [Machine.byte,MachineState.getByte,MachineState.getMem,mem]
  have make (u : MachineState) (f : DecoderFrame u (wideInput x)) (atPC : u.pc=pcAt 10624)
      (len : u.getReg .x17=W (wideInput x).proof.length)
      (saved : ∀ reg,reg∈[Reg.x11,.x13,.x14,.x15,.x16] → u.getReg reg=(initial x).getReg reg) :
      Header (wideInput x) (returnHeader u) := by
    refine ⟨⟨?_,f.marks⟩,rfl,rfl,?_,?_,?_,?_,?_,len⟩
    · rcases f.input with ⟨tail,size,frame⟩;exact ⟨tail,size,frame⟩
    · exact saved .x11 (by decide)
    · exact saved .x13 (by decide)
    · exact saved .x14 (by decide)
    · exact saved .x15 (by decide)
    · exact saved .x16 (by decide)
  have partialFacts (eq : Route.ofInput x=.packed) :
      x.positions.card=BATCH ∧ x.proof.length=67487 ∧ 117≤frontierCount x ∧ frontierCount x≤127 := by
    unfold Route.ofInput at eq;split_ifs at eq <;> try contradiction
    exact ⟨by change _=128;omega,by omega,by omega,by omega⟩
  have fullFacts (eq : Route.ofInput x=.full) : x.positions.card=BATCH ∧ x.proof.length=67488 := by
    unfold Route.ofInput at eq;split_ifs at eq <;> try contradiction
    exact ⟨by change _=128;omega,by omega⟩
  by_cases packing : Route.ofInput x=.packed ∨ Route.ofInput x=.full
  · have size : x.proof.length=67488 ∨ x.proof.length=67487 :=
      packing.elim (fun h => Or.inr (partialFacts h).2.1) (fun h => Or.inl (fullFacts h).2)
    have batch := packing.elim (fun h => (partialFacts h).1) (fun h => (fullFacts h).1)
    have here : t.pc=pcAt 396 := by rcases packing with h|h <;> rw [ip,h] <;> rfl
    obtain ⟨u,cm,done,body⟩ := Codec.realCodec true t here (ptr packing)
    have width : t.getReg .x17=W (64000+30*Carry.frontierCount x.proof) := by
      rcases packing with h|h
      · have neq : x.proof.length≠67488 := by have := (partialFacts h).2.1;omega
        simpa [h,Carry.frontierCount,neq,frontierCount] using length
      · simpa [h,Carry.frontierCount,(fullFacts h).2] using length
    have bounded : Carry.frontierCount x.proof≤128 := by
      rcases packing with h|h
      · have facts:=partialFacts h
        simpa [Carry.frontierCount,show x.proof.length≠67488 by omega,frontierCount] using
          (show frontierCount x≤128 by omega)
      · simp [Carry.frontierCount,(fullFacts h).2]
    have actualLen : (wideInput x).proof.length=64000+30*Carry.frontierCount x.proof := by
      simp [wideInput,Hybrid.wideProof,batch,Carry.batchDecode,size,List.length_take,
        Carry.decodedWide_length,Nat.min_eq_left (show 64000+30*Carry.frontierCount x.proof≤67840 by omega)]
    have fullWidth : u.getReg .x17=67840 ↔ x.proof.length=67488 := by
      rw [cm.keep .x17 (by decide),width]
      rcases packing with h|h
      · have facts:=partialFacts h
        have neq : x.proof.length≠67488 := by omega
        simp only [Carry.frontierCount,if_neg neq]
        change W (64000+30*frontierCount x)=W 67840 ↔ _
        constructor
        · intro eq
          have := Machine.wordNumber (by omega : 64000+30*frontierCount x<2^64) (by decide : 67840<2^64) eq
          omega
        · exact fun impossible => (neq impossible).elim
      · simp [Carry.frontierCount,(fullFacts h).2,W]
    obtain ⟨v,n,nMax,fixed,pcV,imageV,regsV⟩ := repairPacket x u size done cm.tail fullWidth
      (decodedImage x t u prev size cm.memory)
    have decoded := decodedFrame x v batch size imageV
    refine ⟨_,_,_,?_,((run.trans body).trans fixed).trans (finishRoute v pcV),make v decoded pcV ?_ ?_⟩
    · change (Route.ofInput x).code.length+10129+n+2≤10200
      rcases packing with h|h <;> rw [h] <;> change _+n+2≤10200 <;> simp [Route.code] <;> omega
    · rw [regsV _ (by decide),cm.keep _ (by decide),width,actualLen]
    · intro reg hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl <;>
        exact (regsV _ (by decide)).trans ((cm.keep _ (by decide)).trans (keep _ (by decide)))
  · have skip : Route.ofInput x=.count ∨ Route.ofInput x=.length := by
      cases e:Route.ofInput x with
      | count => exact Or.inl rfl
      | length => exact Or.inr rfl
      | low => exact False.elim (ok (Or.inl e))
      | high => exact False.elim (ok (Or.inr e))
      | packed => exact False.elim (packing (Or.inl e))
      | full => exact False.elim (packing (Or.inr e))
    have enter : t.pc=pcAt 10624 := by rcases skip with eq|eq <;> rw [ip,eq] <;> rfl
    have same : wideInput x=x := by
      rcases skip with eq|eq <;> unfold Route.ofInput at eq <;> split_ifs at eq <;> try contradiction
      all_goals simp_all [wideInput,Hybrid.wideProof,Carry.batchDecode,BATCH]
    have dec : DecoderFrame t (wideInput x) := by
      rw [same]
      refine ⟨⟨[],by change _≤8858378240;simp;omega,?_⟩,?_⟩
      · simp only [List.append_nil];intro w hw _;exact prev.word w hw
      · intro n hn;exact (prev.word _ (by omega)).trans (TwoPermutationPrototype.Checker.check_mark_zero x n hn)
    refine ⟨_,_,_,?_,run.trans (finishRoute t enter),make t dec enter ?_ keep⟩
    · change (Route.ofInput x).code.length+2≤10200;rcases skip with e|e <;> rw [e] <;> decide
    · rw [length,if_neg (fun h => packing (Or.inl h)),if_neg (fun h => packing (Or.inr h)),same]

theorem badRun (x : CheckInput) (fits : x.proof.length≤8388615680) (invalid : bad x) :
    ∃ result : Execution,execute packedImage 34628239360 (initial x) false=pure result ∧ result.exit=.failure := by
  obtain ⟨t,run,ip,_,_,_,_⟩:=routeRun x fits
  rcases invalid with e|e
  all_goals
    have here : t.pc=pcAt 10527 := by rw [ip,e] <;> rfl
    have skip:=Codec.rejectTag t here
    let n:=(Route.ofInput x).code.length+1
    have fits : n+3≤34628239360 := by dsimp [n];rw [e];decide
    let fuel:=34628239360-n-3
    have eq : 34628239360=(3+fuel)+n := by dsimp [fuel];omega
    have chain:=(run.trans skip) (3+fuel) false
    change execute (Artifact.submission.image .check) ((3+fuel)+n) _ false=_ at chain
    simp only [Machine.Code.image,delivered_check_image] at chain
    rw [execute_header_reject (t.setPC (pcAt 364)) rfl fuel] at chain
    simp only [pure_bind] at chain
    rw [eq]
    exact ⟨_,chain,rfl⟩
end TwoPermutationPrototype.Packed.Checker
