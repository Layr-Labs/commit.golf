import CommitGolfCandidate.S10Cap
import CommitGolfCandidate.S10Entry
set_option Elab.async false
set_option maxRecDepth 5000
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Machine (W byte proofBase Safe Runs)
open Late (Levels SaltTape)

private theorem lowBits (old v : Word) (j : Nat) (h : j<32) :
    (replaceWord32 old 0 (v.truncate 32)).getLsbD j=v.getLsbD j := by
  interval_cases j <;> simp (config:={decide:=true}) [replaceWord32]

theorem flush (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (s : MachineState)
    (ip : s.pc=pcAt 49189) (frame : CapFrame td ps tree salt 171 s) :
    ∃ z,Runs .opening s z 1 1 ∧ z.pc=pcAt 49190 ∧
      (Good tree salt ps → ∀ j,j<554824 → outBit z j=tape tree salt ps j) := by
  let a:=proofBase+69352
  have hsum : (proofBase+capOut 171)+896=proofBase+69352:=by unfold proofBase capOut;decide
  have addr : s.getReg .x19+signExtend12 896=W a:=by
    rw [frame.out]
    change W (proofBase+capOut 171)+signExtend12 896=W (proofBase+69352)
    rw [show signExtend12 896=BitVec.ofNat 64 896 by decide,←BitVec.ofNat_add]
    exact congrArg W hsum
  have valid : memoryArgumentsValid s (.SW .x19 .x20 896)=true:=by
    change accessValid _ 4=true;rw [addr];decide
  let z:=execInstrBr s (.SW .x19 .x20 896)
  have step:=Machine.one (c:=.opening) (by decide : 49189<Machine.Code.opening.count) ip (.SW .x19 .x20 896)
    (Machine.stood (by decide : Machine.stands .opening 49189 (.SW .x19 .x20 896))) (show ordinaryStep s (.base (.SW .x19 .x20 896))=some z by simp only [ordinaryStep,if_pos valid];rfl)
  let newWord:=replaceWord32 (s.getMem (W a)) 0 ((s.getReg .x20).truncate 32)
  have mem : z.mem=(s.setMem (W a) newWord).mem:=by
    simp only [z,execInstrBr,addr,MachineState.setWord32,show alignToDword (W a)=W a by decide +kernel,show byteOffset (W a)/4=0 by decide +kernel];rfl
  refine ⟨z,step,(congrArg (·+4) ip).trans (pc_succ 49189).symm,?_⟩
  intro g j lim
  have cur : Cursor (tape tree salt ps) 554829 s:=frame.cursor g
  by_cases first:j<554816
  · have same : outBit z j=outBit s j:=by
      unfold outBit;rw [Machine.byteWord,Machine.byteWord s]
      have ne : W (8*((proofBase+j/8)/8))≠W a:=by
        intro e;have h:=Machine.wordNumber (by unfold proofBase;omega) (by dsimp [a,proofBase];decide) e
        dsimp [a,proofBase] at h;omega
      have equal : z.getMem (W (8*((proofBase+j/8)/8)))=s.getMem (W (8*((proofBase+j/8)/8))):=
        (congrFun mem _).trans (MachineState.getMem_setMem_ne ne)
      rw [equal]
    exact same.trans (cur.filled j first)
  · unfold outBit
    rw [Machine.byteWord,show 8*((proofBase+j/8)/8)=a by dsimp [a,proofBase];omega]
    have eqv : z.getMem (W a)=newWord:=(congrFun mem _).trans MachineState.getMem_setMem_eq
    rw [eqv,bitOfByte _ _ _ (Nat.mod_lt _ (by decide))]
    have bit : 8*((proofBase+j/8)%8)+j%8=j-554816:=by unfold proofBase;omega
    rw [bit,show newWord.getLsbD (j-554816)=(s.getReg .x20).getLsbD (j-554816) from lowBits _ _ _ (by omega)]
    rw [cur.pending (by decide) _ (by omega),if_pos (by change j-554816<13;omega)]
    exact congrArg (tape tree salt ps) (show 554816+(j-554816)=j by omega)

private theorem halt {s : MachineState} {n : Nat} (small : n<Machine.Code.opening.count) (ip : s.pc=pcAt n)
    (enc : decodeInstruction (Machine.Code.opening.word n)=some (.base .ECALL)) (mode : s.getReg .x5=1)
    (value : s.getReg .x10=0) (fuel : Nat) :
    execute Machine.Code.opening.image (fuel+1) s true=pure ⟨.success,s,1,0⟩:=by
  rw [execute,(Machine.fetched _ _ small _ ip).trans enc,mode,value];rfl

theorem finish (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (batch : ps.card=128) (s : MachineState)
    (ip : s.pc=pcAt 49189) (frame : CapFrame td ps tree salt 171 s) (fuel : Nat) :
    ∃ z,execute Machine.Code.opening.image (fuel+6) s true=pure ⟨.success,z,6,0⟩ ∧ z.getReg .x11=W 69353 ∧
      (Good tree salt ps → ∀ j,j<69353 → byte z (proofBase+j)=BitVec.ofNat 8 (wire tree salt ps/2^(8*j))) := by
  obtain ⟨u,sw,after,bits⟩:=flush td ps tree salt s ip frame
  have ag : HAgree emptyRegs u:=by intro r v h;cases r <;> cases h;rfl
  obtain ⟨z,footer,last,regs,frameEnd,_⟩:=runHeader 49190 4 u _ exitRegs after ag exitRegsFacts (by decide)
  obtain ⟨a,b,c⟩:=exitKnown
  have stop:=halt (by decide : 49194<Machine.Code.opening.count) last (Machine.stood (by decide : Machine.stands .opening 49194 .ECALL)) (regs _ _ a) (regs _ _ b) fuel
  refine ⟨z,?_,regs _ _ c,?_⟩
  · have run:=(sw.trans footer) (fuel+1) true
    rw [show fuel+6=(fuel+1)+(1+4) by omega,run,stop,pure_bind];rfl
  · intro g j hj
    rw [frameEnd _ (by unfold proofBase;omega) (Or.inr (by unfold proofBase;omega))]
    apply BitVec.eq_of_getLsbD_eq;intro b hb
    have e:=bits g (8*j+b) (by omega)
    simp only [outBit,tape,show (8*j+b)/8=j by omega,show (8*j+b)%8=b by omega] at e
    rw [e,BitVec.getLsbD_ofNat,decide_eq_true hb,Bool.true_and,Nat.testBit_div_two_pow,Nat.add_comm b]

theorem returned (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (batch : ps.card=128)
    (z : MachineState) (len : z.getReg .x11=W 69353) (cy : Nat)
    (mem : ∀ j,j<69353 → byte z (proofBase+j)=BitVec.ofNat 8 (wire tree salt ps/2^(8*j))) :
    Artifact.submission.readProof ⟨.success,z,cy,0⟩=S5.opening tree salt ps := by
  have num : (z.getReg .x11).toNat=69353:=by rw [len];rfl
  have success : Artifact.submission.openingSucceeded ⟨.success,z,cy,0⟩=true:=by
    change (true && decide ((z.getReg .x11).toNat≤17179869184))=true;rw [num];decide
  have small:(indices ps).length≤128:=(Finset.length_sort ..).trans_le batch.le
  unfold Submission.readProof
  rw [if_pos success];change (List.range (z.getReg .x11).toNat).map _=_
  rw [num];unfold S5.opening;dsimp only;rw [if_pos (show ps.card=BATCH from batch)]
  apply List.ext_getElem
  · simp
  · intro j a b;simp only [List.getElem_map,List.getElem_range]
    have bound:j<69353:=by simpa using a
    have e:=mem j bound
    unfold wire records caps at e
    rw [List.take_of_length_le small] at e
    exact e
end CommitGolfCandidate.S10
