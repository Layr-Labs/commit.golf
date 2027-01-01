import CommitGolfCandidate.W64UpperCode
import CommitGolfCandidate.K3CUBands
import CommitGolfCandidate.W64UpperMask

namespace CommitGolfCandidate.W64.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.Grouped
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] execute ArtifactEncoding.decode

def after (s : MachineState) (n : Nat) (answer : BitVec 256) :=
  execInstrBr (execInstrBr (u238Mask s n answer) (.ADDI .x10 .x10 4032)) (.ADDI .x12 .x12 4064)

structure WordsAt (image : Image) (pc : Word) : Prop where
  call : ∀ s : MachineState, s.pc=pc → fetch image s=some (.base .ECALL)
  load : ∀ s : MachineState, s.pc=pc+4 → fetch image s=some (.base (.LHU .x31 .x12 28))
  mask : ∀ s : MachineState, s.pc=pc+8 → fetch image s=some (.base (.AND .x31 .x31 .x1))
  store : ∀ s : MachineState, s.pc=pc+12 → fetch image s=some (.base (.SW .x12 .x31 28))
  source : ∀ s : MachineState, s.pc=pc+16 → fetch image s=some (.base (.ADDI .x10 .x10 4032))
  target : ∀ s : MachineState, s.pc=pc+20 → fetch image s=some (.base (.ADDI .x12 .x12 4064))

private theorem decode_site (d : Fin 16) (hu : d.val = 15 ∨ d.val ≤ 7) (j : Nat) (hj : j<width d.val) (k : Fin 6) :
    Manifest.decodeBase (raw (head d.val+(6*j+k.val))) = some (body[k.val]?.getD .EBREAK) := by
  have h := body_sites d hu (6*j+k.val) (by have := k.isLt;omega)
  change raw _ = (match (6*j+k.val)%6 with
    | 0 => (0x73:BitVec 32) | 1 => 0x01c65f83 | 2 => 0x001fffb3 | 3 => 0x01f62e23 | 4 => 0xfc050513 | _ => 0xfe060613) at h
  rw [h,show (6*j+k.val)%6=k.val by have := k.isLt;omega]
  have b:=k.isLt
  generalize k.val=x at *
  interval_cases x <;> decide +kernel

private theorem fetch_row_word (d : Fin 16) (hu : d.val = 15 ∨ d.val ≤ 7) (j : Nat) (hj : j<width d.val) (k : Fin 6)
    (s : MachineState) (pc : s.pc=wordPC (head d.val+6*j)+BitVec.ofNat 64 (4*k.val)) :
    fetch (Artifact.submission.image .commit) s=some (.base (body[k.val]?.getD .EBREAK)) := by
  have span : ∀ t : Fin 16, head t.val+6*width t.val≤261252 := by decide +kernel
  let ix := head d.val+(6*j+k.val)
  have fit : ix<261375 := by have := k.isLt;have := span d;dsimp [ix];omega
  have atIx : s.pc=wordPC ix := by
    rw [pc,wordPC,wordPC,←BitVec.ofNat_add]
    apply congrArg;dsimp [ix];omega
  rw [W64.fetched (Artifact.submission.image .commit) Artifact.commitCode rfl s ix fit (by omega) atIx]
  have dec := decode_site d hu j hj k
  change Manifest.decodeBase (raw ix)=_ at dec
  simp only [raw,dite_eq_left fit,Manifest.decodeBase] at dec
  cases e : decodeInstruction (Artifact.commitCode.get 32 ⟨ix,fit⟩) with
  | none => simp [e] at dec
  | some op => cases op <;> simp_all

theorem delivered_row (d : Fin 16) (hu : d.val = 15 ∨ d.val ≤ 7) (j : Nat) (hj : j<width d.val) :
    WordsAt (Artifact.submission.image .commit) (wordPC (head d.val+6*j)) := by
  constructor
  · intro s pc;exact fetch_row_word d hu j hj ⟨0,by decide⟩ s (by simpa using pc)
  · exact fetch_row_word d hu j hj ⟨1,by decide⟩
  · exact fetch_row_word d hu j hj ⟨2,by decide⟩
  · exact fetch_row_word d hu j hj ⟨3,by decide⟩
  · exact fetch_row_word d hu j hj ⟨4,by decide⟩
  · exact fetch_row_word d hu j hj ⟨5,by decide⟩

theorem row_execution (image : Image) (s : MachineState) (n fuel : Nat) (pc : Word)
    (here : s.pc=pc) (bound : n<2^24) (regs : ParentRegs s n) (maskReg : s.getReg .x1=16383)
    (fetched : WordsAt image pc) :
    execute image (6+fuel) s true =
      (do let answer ← (liftM (World.query (.inr (.inl (parentInput s n)))) : OracleComp World (BitVec 256))
          let result ← execute image fuel (after s n answer) true
          return result.charge 13 1) := by
  rw [show 6+fuel=(fuel+5)+1 by omega,band_call_at image s n _ bound regs (fetched.call s here)]
  apply bind_congr_of_forall_mem_support
  intro answer _
  let t := parentWritten s n answer
  let u := execInstrBr t (.LHU .x31 .x12 28)
  let v := execInstrBr u (.AND .x31 .x31 .x1)
  let w := execInstrBr v (.SW .x12 .x31 28)
  let y := execInstrBr w (.ADDI .x10 .x10 4032)
  have tpc : t.pc=pc+4 := by simp only [t,parentWritten,written_pc,here]
  have upc : u.pc=pc+8 := by change t.pc+4=_; rw [tpc,BitVec.add_assoc]; rfl
  have vpc : v.pc=pc+12 := by change u.pc+4=_; rw [upc,BitVec.add_assoc]; rfl
  have wpc : w.pc=pc+16 := by change v.pc+4=_; rw [vpc,BitVec.add_assoc]; rfl
  have ypc : y.pc=pc+20 := by change w.pc+4=_; rw [wpc,BitVec.add_assoc]; rfl
  have tx12 := t238_x12 s n answer regs
  have vx12 : v.getReg .x12=wordAddress (treeWord n) := by
    change ((u.setReg .x31 _).setPC _).getReg .x12=_
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    change ((t.setReg .x31 _).setPC _).getReg .x12=_
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    exact tx12
  have loadAddr := node_address t n 28 28 rfl tx12
  have storeAddr := node_address v n 28 28 rfl vx12
  have loadValid := node_valid n 28 2 bound (by decide) (by decide) (by decide)
  have storeValid := node_valid n 28 4 bound (by decide) (by decide) (by decide)
  have load : ordinaryStep t (.base (.LHU .x31 .x12 28))=some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,loadAddr,loadValid,↓reduceIte]
    rfl
  have store : ordinaryStep v (.base (.SW .x12 .x31 28))=some w := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,storeAddr,storeValid,↓reduceIte]
    rfl
  rw [CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetched.load t tpc) load,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetched.mask u upc) (show ordinaryStep u _=some v from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetched.store v vpc) store,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetched.source w wpc) (show ordinaryStep w _=some y from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetched.target y ypc)
      (show ordinaryStep y _=some (after s n answer) from rfl)]
  simp [instructionCycles,Execution.charge,←Nat.add_assoc]


theorem row_memory (s : MachineState) (n : Nat) (answer : BitVec 256) (r : ParentRegs s n)
    (m : s.getReg .x1=16383) (bound : n<2^24) :
    (after s n answer).mem=(parentWritten s n (pad238 answer)).mem := u238_mask_memory _ _ _ r.target m bound

end CommitGolfCandidate.W64.Upper
