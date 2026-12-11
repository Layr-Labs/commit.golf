import CommitGolfCandidate.GradedFusion.FusionPassWords
import CommitGolfCandidate.F64BPassOne

/- The oracle runner counts public queries independently of the machine. Preserve
   both counts and the entire machine state through the two trampoline jumps. -/
namespace GradedFusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open Relocate (Plain Listed shift move)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
attribute [local irreducible] execute ArtifactEncoding.decode
deriving instance DecidableEq for CommitGolf.Riscv.Instruction

abbrev trialCommit : Image := CommitGolf.Artifact.submission.image .commit
abbrev donorCommit : Image := F64BImage.submission.image .commit

def trialWord (i : Nat) : BitVec 32 :=
  if h : i < 262071 then CommitGolf.Artifact.commitCode.get 32 ⟨i,h⟩ else 0

theorem trialFetch {i : Nat} {s : MachineState} (hi : i < 262071) (pc : s.pc = cpc i) :
    fetch trialCommit s = decodeInstruction (trialWord i) := by
  rw [trialWord, dite_eq_left hi]
  exact BSites.fetchedAt _ _ rfl hi s pc (by decide)

def passOp (i : Nat) : Plain :=
  if i = 0 then .addi .x10 .x10 192 else BLeaf.pat1 (i % 16)

def passOps : List Plain := List.ofFn fun i : Fin 65536 => passOp i.val

theorem passLength : passOps.length = 65536 := List.length_ofFn

private theorem oldHead : ∀ i : Fin 16, decodeInstruction (BSites.actual (10295 + i.val)) =
    some (.base (passOp i.val).instr) := by decide +kernel

private theorem newHead : ∀ i : Fin 16, decodeInstruction (trialWord (160000 + i.val)) =
    some (.base (passOp i.val).instr) := by decide +kernel

private theorem periodic : ∀ i : Fin 16, decodeInstruction (BLeafSites.p1 i.val) =
    some (.base (BLeaf.pat1 i.val).instr) := by decide +kernel

theorem donorOp (i : Nat) (hi : i < 65536) :
    decodeInstruction (BSites.actual (10295+i)) = some (.base (passOp i).instr) := by
  by_cases head : i < 16
  · exact oldHead ⟨i,head⟩
  · rw [BLeafSites.word1 _ (by omega) (by omega)]
    simpa [passOp, show i ≠ 0 by omega] using periodic ⟨i%16, by omega⟩

theorem trialOp (i : Nat) (hi : i < 65536) :
    decodeInstruction (trialWord (160000+i)) = some (.base (passOp i).instr) := by
  by_cases head : i < 16
  · exact newHead ⟨i,head⟩
  · have fit : 160000 + i < 262071 := by omega
    rw [trialWord, dite_eq_left fit]
    have word := passWords ⟨160000+i,fit⟩ (by change 160000+16 ≤ 0+(160000+i); omega)
      (by change 0+(160000+i) < 225536; omega)
    rw [word]
    simpa [passOp, show i ≠ 0 by omega] using periodic ⟨i%16, by omega⟩

theorem cpc_offset (base i : Nat) : cpc base + BitVec.ofNat 64 (4*i) = cpc (base+i) := by
  unfold cpc; rw [← BitVec.ofNat_add]; congr 1; omega

theorem donorListed : Listed donorCommit (cpc 10295) passOps := by
  intro i hi s pc
  have fit : i < 65536 := passLength ▸ hi
  rw [BSites.fetched (n:=10295+i) (by omega) (pc.trans (cpc_offset ..)), donorOp i fit]
  simp only [passOps, List.getElem_ofFn]

theorem trialListed : Listed trialCommit (cpc 160000) passOps := by
  intro i hi s pc
  have fit : i < 65536 := passLength ▸ hi
  rw [trialFetch (i:=160000+i) (by omega) (pc.trans (cpc_offset ..)), trialOp i fit]
  simp only [passOps, List.getElem_ofFn]

theorem detCut {o im s n t cy q} (h : DetRun o im s n t cy q) :
    o.run (execute im n s true) = pure (⟨.unfinished,t,cy,q⟩,q) := by
  have eq := h 0
  simpa only [Nat.add_zero, execute, oracle_run_pure, map_pure, Execution.charge] using eq

theorem detFromCut {o : Oracle} {im s n t cy q}
    (h : o.run (execute im n s true) = pure (⟨.unfinished,t,cy,q⟩,q)) :
    DetRun o im s n t cy q := by
  intro extra
  rw [execute_add, oracle_run_bind, h, pure_bind]
  have charged : (do let e ← execute im extra t true; pure (e.charge cy q)) =
      (fun e : Execution => e.charge cy q) <$> execute im extra t true := by
    rw [map_eq_bind_pure_comp]; rfl
  change (do let (e,n) ← o.run (do let e ← execute im extra t true; pure (e.charge cy q))
             pure (e,q+n)) = _
  rw [charged, oracle_run_map, bind_map_left, map_eq_bind_pure_comp]
  rfl

theorem relocateDet {o old newImage s t cy q} (ops : List Plain) (d : Word)
    (src : Listed old s.pc ops) (dst : Listed newImage (s.pc+d) ops)
    (h : DetRun o old s ops.length t cy q) :
    DetRun o newImage (shift d s) ops.length (shift d t) cy q := by
  apply detFromCut
  rw [Relocate.prefixRun old newImage d true ops s src dst, oracle_run_map, detCut h, map_pure]
  rfl

def passShift : Word := cpc 160000 - cpc 10295
def passJump (a b : Nat) : Instr := .JAL .x0 (BitVec.ofInt 21 (4 * ((b : Int) - a)))

private theorem entryWord : decodeInstruction (trialWord 10295) = some (.base (passJump 10295 160000)) := by decide +kernel
private theorem returnWord : decodeInstruction (trialWord 225536) = some (.base (passJump 225536 75831)) := by decide +kernel

theorem enterPass (o : Oracle) (s : MachineState) (pc : s.pc = cpc 10295) :
    DetRun o trialCommit s 1 (shift passShift s) 1 0 := by
  apply DetRun.step1 (instr := .base (passJump 10295 160000))
  · exact (trialFetch (by decide) pc).trans entryWord
  · change some (s.setPC _) = some (s.setPC _)
    rw [pc]; rfl

theorem returnFromPass (o : Oracle) (t : MachineState) (pc : t.pc = cpc 75831) :
    DetRun o trialCommit (shift passShift t) 1 t 1 0 := by
  have atReturn : (shift passShift t).pc = cpc 225536 := by change t.pc + passShift = _; rw [pc]; rfl
  apply DetRun.step1 (instr := .base (passJump 225536 75831))
  · exact (trialFetch (by decide) atReturn).trans returnWord
  · have back : (Relocate.shift passShift t).pc + signExtend21 (BitVec.ofInt 21 (4*(75831-225536 : Int))) = t.pc := by
      rw [atReturn,pc]; rfl
    have actual : ordinaryStep (Relocate.shift passShift t) (.base (passJump 225536 75831)) =
        some ((Relocate.shift passShift t).setPC
          ((Relocate.shift passShift t).pc + signExtend21 (BitVec.ofInt 21 (4*(75831-225536 : Int))))) := rfl
    rw [actual,back]; cases t; rfl

/-- Every one of the 2,048 macroblocks returns from the relocated first pass with
    the donor's full state, for every fixed oracle and arbitrary continuation. -/
theorem fusedPassRun (o : Oracle) (m : Nat) (hm : m < 2048) (s : MachineState)
    (pc : s.pc = cpc 10295) (x10 : s.getReg .x10 = wordAddress (E0 (4*m)))
    (x5 : s.getReg .x5 = 0) (x11 : s.getReg .x11 = 64) (x13 : s.getReg .x13 = 0) :
    DetRun o trialCommit s 65538 (BFirstPairs.pass1Det4 o.compression m s) 237570 24576 := by
  let t := BFirstPairs.pass1Det4 o.compression m s
  have old := BFirstPairs.runPass1Full o m hm s pc x10 x5 x11 x13
  have body : DetRun o donorCommit s passOps.length t 237568 24576 := by rw [passLength]; exact old
  have relocated := relocateDet passOps passShift (by rw [pc]; exact donorListed)
    (by rw [pc]; exact trialListed) body
  rw [passLength] at relocated
  exact ((enterPass o s pc).trans relocated).trans (returnFromPass o t rfl)

end GradedFusion
