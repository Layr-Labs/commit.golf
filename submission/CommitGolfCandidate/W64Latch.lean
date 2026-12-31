import CommitGolfCandidate.W64CommonCode
import CommitGolfCandidate.GroupedSetup

namespace CommitGolfCandidate.W64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 1600
set_option Elab.async false
attribute [local irreducible] ArtifactEncoding.decode execute
private abbrev ci := Artifact.submission.image .commit
private theorem decodeBaseOf (w : BitVec 32) (op : Instr) (h : Manifest.decodeBase w=some op) :
    decodeInstruction w=some (.base op) := by
  unfold Manifest.decodeBase at h
  cases e : decodeInstruction w with
  | none => simp [e] at h
  | some v => cases v <;> simp_all

theorem branch_fetch (s : MachineState) (pc : s.pc=wordPC 181038) :
    fetch ci s=some (.base (.BGEU .x10 .x15 8)) := by
  have word : Manifest.decodeBase (Artifact.commitCode.get 32 ⟨181038,by decide⟩) = some (.BGEU .x10 .x15 8) := by decide +kernel
  exact (W64.fetched ci Artifact.commitCode rfl s 181038 (by decide) (by decide) pc).trans (decodeBaseOf _ _ word)

theorem back_fetch (s : MachineState) (pc : s.pc=wordPC 181039) :
    fetch ci s=some (.base (.JAL .x0 1373148)) := by
  have word : Manifest.decodeBase (Artifact.commitCode.get 32 ⟨181039,by decide⟩) = some (.JAL .x0 1373148) := by decide +kernel
  exact (W64.fetched ci Artifact.commitCode rfl s 181039 (by decide) (by decide) pc).trans (decodeBaseOf _ _ word)

private theorem ultNat (x y : Nat) (hx : x<2^64) (hy : y<2^64) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = decide (x<y) := by
  rw [BitVec.ult_eq_decide]
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

private theorem block_guard (b : Nat) (hb : b<1024) :
    (BitVec.ofNat 64 (4152+4194304*(b+1))).ult 4294967296 = decide (b≠1023) := by
  have fit : 4152+4194304*(b+1)<2^64 := by omega
  change (BitVec.ofNat 64 _).ult (BitVec.ofNat 64 4294967296)=_
  rw [ultNat _ _ fit (by decide)]
  by_cases q : b=1023
  · subst b;decide
  · have h : 4152+4194304*(b+1)<4294967296 := by omega
    simp [q,h]

private theorem branch_next (s : MachineState) (pc : s.pc=wordPC 181038) :
    ordinaryStep s (.base (.BGEU .x10 .x15 8)) =
      some (s.setPC (if (s.getReg .x10).ult (s.getReg .x15)=false then wordPC 181040 else wordPC 181039)) := by
  cases g : (s.getReg .x10).ult (s.getReg .x15) <;>
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,g,pc,wordPC,signExtend13]

/-- The last tile takes the forward exit. Every earlier tile falls through to the back jump. -/
theorem latch (s : MachineState) (b : Nat) (bound : b<1024) (pc : s.pc=wordPC 181038)
    (msg : s.getReg .x10=BitVec.ofNat 64 (4152+4194304*(b+1)))
    (limit : s.getReg .x15=4294967296) :
    ordinaryStep s (.base (.BGEU .x10 .x15 8)) =
      some (s.setPC (if b=1023 then wordPC 181040 else wordPC 181039)) := by
  rw [branch_next s pc,msg,limit,block_guard b bound]
  by_cases finalBlock : b=1023 <;> simp [finalBlock]

theorem back_step (s : MachineState) (pc : s.pc=wordPC 181039) :
    ordinaryStep s (.base (.JAL .x0 1373148))=some (s.setPC (wordPC 38)) := by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pc];rfl

/-- The initial partial turn skips the first two tiles. -/
theorem lane_enter_fetch (s : MachineState) (pc : s.pc=wordPC 181073) :
    fetch ci s=some (.base (.JAL .x0 100488)) := by
  have word : Manifest.decodeBase (Artifact.commitCode.get 32 ⟨181073,by decide⟩) = some (.JAL .x0 100488) := by decide +kernel
  exact (W64.fetched ci Artifact.commitCode rfl s 181073 (by decide) (by decide) pc).trans (decodeBaseOf _ _ word)

theorem lane_branch_fetch (s : MachineState) (pc : s.pc=wordPC 256436) :
    fetch ci s=some (.base (.BGEU .x10 .x24 8)) := by
  have word : Manifest.decodeBase (Artifact.commitCode.get 32 ⟨256436,by decide⟩) = some (.BGEU .x10 .x24 8) := by decide +kernel
  exact (W64.fetched ci Artifact.commitCode rfl s 256436 (by decide) (by decide) pc).trans (decodeBaseOf _ _ word)

theorem lane_back_fetch (s : MachineState) (pc : s.pc=wordPC 256437) :
    fetch ci s=some (.base (.JAL .x0 1795704)) := by
  have word : Manifest.decodeBase (Artifact.commitCode.get 32 ⟨256437,by decide⟩) = some (.JAL .x0 1795704) := by decide +kernel
  exact (W64.fetched ci Artifact.commitCode rfl s 256437 (by decide) (by decide) pc).trans (decodeBaseOf _ _ word)

theorem lane_back_step (s : MachineState) (pc : s.pc=wordPC 256437) :
    ordinaryStep s (.base (.JAL .x0 1795704))=some (s.setPC (wordPC 181075)) := by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pc];rfl

/-- The odd bridge displacement is the lane limit in 64-byte units. -/
private theorem lane_guard (b : Nat) (hb : b<1024) :
    (BitVec.ofNat 64 ((4831905960+4194304*(b+1))/64)).ult (BitVec.ofNat 64 142606336) = decide (b≠1023) := by
  rw [ultNat _ _ (by omega) (by decide)]
  apply decide_eq_decide.mpr;omega

private theorem lane_branch_next (s : MachineState) (pc : s.pc=wordPC 256436) :
    ordinaryStep s (.base (.BGEU .x10 .x24 8)) =
      some (s.setPC (if (s.getReg .x10).ult (s.getReg .x24)=false then wordPC 256438 else wordPC 256437)) := by
  cases g : (s.getReg .x10).ult (s.getReg .x24) <;>
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,g,pc,wordPC,signExtend13]

/-- The last tile leaves the lane loop. Every earlier tile falls through to the back jump. -/
theorem lane_latch (s : MachineState) (b : Nat) (bound : b<1024) (pc : s.pc=wordPC 256436)
    (reply : s.getReg .x10=BitVec.ofNat 64 ((4831905960+4194304*(b+1))/64))
    (counter : s.getReg .x24=BitVec.ofNat 64 142606336) :
    ordinaryStep s (.base (.BGEU .x10 .x24 8)) =
      some (s.setPC (if b=1023 then wordPC 256438 else wordPC 256437)) := by
  rw [lane_branch_next s pc,reply,counter,lane_guard b bound]
  by_cases finalBlock : b=1023 <;> simp [finalBlock]

end CommitGolfCandidate.W64
