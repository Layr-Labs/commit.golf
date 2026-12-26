import CommitGolfCandidate.W64CommonCode
import CommitGolfCandidate.W64Straight
import CommitGolfCandidate.GroupedSeed

/-! # Commitment boot

Words 0..37 of the commitment image hold the 38 setup instructions `Grouped.setupOps`
(thirteen register moves, the 24-byte key draw, and twenty-four more moves). The last one
falls through into the leaf stream at word 38, so the boot takes 38 steps and 41 cycles:
37 ordinary instructions and one `RANDOM` call priced `1 + 24/8 = 4`. -/

namespace CommitGolfCandidate.W64.Setup
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped
open TwoPermutationPrototype.QuartetCommit (qSource qSalt)
open Straight
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
private abbrev candidate := Artifact.submission.image .commit

attribute [local irreducible] execute writeBits ArtifactEncoding.decode

def bootState (s : MachineState) (key : Key) : MachineState :=
  (TwoPermutationPrototype.Grouped.readyState s key).setPC (wordPC 38)

private theorem decodeBaseOf (w : BitVec 32) (op : Instr) (h : Manifest.decodeBase w=some op) :
    decodeInstruction w=some (.base op) := by
  unfold Manifest.decodeBase at h
  cases e : decodeInstruction w with
  | none => simp [e] at h
  | some v => cases v <;> simp_all

/-- The delivered words 0..37 are the setup instructions. -/
private theorem boot_setup_words : ∀ i : Fin 38,
    Manifest.decodeBase (Artifact.commitCode.get 32 ⟨0+i.val,by have:=i.isLt;omega⟩) =
      some ((setupOps[i.val]?).getD .EBREAK) := by decide +kernel

private theorem fetchBootSetup (s : MachineState) (i : Fin 38) (pc : s.pc=wordPC (0+i.val)) :
    fetch candidate s=some (.base ((setupOps[i.val]?).getD .EBREAK)) :=
  (W64.fetched candidate Artifact.commitCode rfl s (0+i.val) (by have:=i.isLt;omega) (by have:=i.isLt;omega) pc).trans
    (decodeBaseOf _ _ (boot_setup_words i))

/-- Words 0..12: thirteen one-cycle register moves. -/
private theorem pre_run (s : MachineState) (pc : s.pc=wordPC 0) (fuel : Nat) :
    execute candidate (13+fuel) s true = (do
      let e ← execute candidate fuel (prePrefix s 13) true; return e.charge 13 0) := by
  apply CommitGolfCandidate.execute_unit_steps (states := prePrefix s)
  intro i hi
  refine ⟨.base ((setupOps[i]?).getD .EBREAK),?_,?_,?_⟩
  · have here : (prePrefix s i).pc=wordPC (0+i) := by
      interval_cases i <;> simp only [prePrefix,setupOps,List.take,List.foldl,execInstrBr,MachineState.setPC,pc] <;> rfl
    have cell := fetchBootSetup (prePrefix s i) ⟨i,by omega⟩ here
    interval_cases i <;> exact cell
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

/-- Words 14..37: twenty-four one-cycle register moves after the key draw. -/
private theorem post_run (s : MachineState) (pc : s.pc=wordPC 14) (fuel : Nat) :
    execute candidate (24+fuel) s true = (do
      let e ← execute candidate fuel (postPrefix s 24) true; return e.charge 24 0) := by
  apply CommitGolfCandidate.execute_unit_steps (states := postPrefix s)
  intro i hi
  refine ⟨.base ((postOps[i]?).getD .EBREAK),?_,?_,?_⟩
  · have here : (postPrefix s i).pc=wordPC (14+i) := by
      interval_cases i <;> simp only [postPrefix,postOps,setupOps,List.drop,List.take,List.foldl,execInstrBr,MachineState.setPC,pc] <;> rfl
    have cell := fetchBootSetup (postPrefix s i) ⟨14+i,by omega⟩ (by simpa only [Nat.zero_add] using here)
    interval_cases i <;> exact cell
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

/-- Word 13: the 24-byte private key draw, priced `1 + 24/8 = 4` cycles. -/
private theorem draw_run (pre : MachineState) (r : SeedRegs pre) (n : Nat) :
    execute candidate (1+n) pre true = (do
      let k ← liftM ($ᵗ Key : ProbComp Key)
      let z ← execute candidate n (writeBits pre (wordAddress (qSalt 0)+8) k) true
      return z.charge 4 0) := by
  have src : pre.getReg .x10=wordAddress (qSalt 0)+8 := r.target
  have valid : randomArgumentsValid pre=true := by rw [randomArgumentsValid,src,r.size];decide
  have cell : fetch candidate pre=some (.base .ECALL) := fetchBootSetup pre ⟨13,by decide⟩ r.pc
  have raw : execute candidate (1+n) pre true = (do
      let k ← liftM ($ᵗ BitVec (8*(pre.getReg .x11).toNat) : ProbComp (BitVec (8*(pre.getReg .x11).toNat)))
      let z ← execute candidate n (writeBits pre (pre.getReg .x10) k) true
      return z.charge (1+((pre.getReg .x11).toNat+7)/8) 0) := by
    rw [Nat.add_comm 1 n,execute,cell]
    simp only [r.selector,valid];rfl
  rw [r.size,src] at raw;exact raw

private theorem setPC_self (u : MachineState) : u.setPC u.pc=u := by
  cases u; rfl

/-- The twenty-four moves after the draw end at word 38. -/
private theorem post_pc (w : MachineState) (pc : w.pc=wordPC 14) : (postPrefix w 24).pc=wordPC 38 := by
  simp only [postPrefix,postOps,setupOps,List.drop,List.take,List.foldl,execInstrBr,MachineState.setPC,pc] <;> rfl

/-- The fall-through boot already ends at word 38, so `bootState` is the ready state itself. -/
private theorem boot_eq (s : MachineState) (e : CommitEntry s) (key : Key) :
    postPrefix (writeBits (prePrefix s 13) (wordAddress (qSalt 0)+8) key) 24=bootState s key := by
  have r := seed_registers s e
  have w_pc : (writeBits (prePrefix s 13) (wordAddress (qSalt 0)+8) key).pc=wordPC 14 := by
    rw [written_pc,r.pc];rfl
  unfold bootState TwoPermutationPrototype.Grouped.readyState
  rw [← post_pc _ w_pc,setPC_self]

theorem setup_run (s : MachineState) (e : CommitEntry s) (fuel : Nat) :
    execute candidate (38+fuel) s true = (do
      let key ← liftM ($ᵗ Key : ProbComp Key)
      let z ← execute candidate fuel (bootState s key) true
      return z.charge 41 0) := by
  have r := seed_registers s e
  rw [show 38+fuel=13+(1+(24+fuel)) by omega,pre_run s e.pc,draw_run _ r]
  simp only [bind_assoc];apply bind_congr;intro k
  rw [post_run _ (by rw [written_pc,r.pc];rfl),boot_eq s e k]
  simp only [bind_assoc,pure_bind,Execution.charge]
  apply bind_congr;intro z;cases z;simp [Nat.add_assoc] <;> omega

end CommitGolfCandidate.W64.Setup
