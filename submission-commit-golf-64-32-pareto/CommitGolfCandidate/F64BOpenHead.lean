import CommitGolfCandidate.F64BSuffix
import CommitGolfCandidate.F64Boundary
import CommitGolfCandidate.C3POpenRun

namespace CommitGolfCandidate.F64.BOpen
open CommitGolf CommitGolf.Riscv OracleComp RiscvZkvm.Rv64
open TwoPermutationPrototype TwoPermutationPrototype.PackedOpening TwoPermutationPrototype.RV64
open Prepass
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 800000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode
attribute [local simp] Opening.getReg_setReg Opening.getReg_setMem setup_pc_setPC setup_zero

private theorem sameWord (i : Nat) (h : i<12) : old i=newWord i := by
  interval_cases i <;> decide +kernel

private theorem first (s : MachineState) (i : Nat) (lo : i<12) (hpc : BSites.site i s) :
    fetch (F64BImage.submission.image .opening) s = fetch openingImage s := by
  rw [←delivered_opening_image]
  rw [fetchedNew (by omega) hpc,fetchedOld (by omega) hpc, sameWord i lo]

theorem head12 (s : MachineState) (start : s.pc=0x1000) (fuel : Nat) (k : s.getReg .x16≠0#64) :
    execute (F64BImage.submission.image .opening) (12+fuel) s true =
    (do let r ← execute (F64BImage.submission.image .opening) fuel (setupPrefix s 12) true
        pure (r.charge 12 0)) := by
  apply execute_unit_steps (states:=setupPrefix s)
  intro i hi
  refine ⟨.base ((setupInstructions[i]?).getD .EBREAK),?_,?_,?_⟩
  · have ip : BSites.site i (setupPrefix s i) := by
      interval_cases i <;> simp [BSites.site,setupPrefix,setupInstructions,Opening.setupInstructions,execInstrBr,start,beq_iff_eq,k]
    rw [first _ i hi ip]
    apply packed_fetch_base _ i _ (by omega) ip
    interval_cases i <;> rfl
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

theorem head3 (im : Image) (s : MachineState) (spc : s.pc=0x1000) (fuel : Nat)
    (code : ∀ i<3, ∀ t, BSites.site i t → fetch im t=fetch openingImage t) :
    execute im (3+fuel) s true = (do let e ← execute im fuel (setupPrefix s 3) true; pure (e.charge 3 0)) := by
  apply execute_unit_steps (states:=setupPrefix s)
  intro i hi
  refine ⟨.base ((setupInstructions[i]?).getD .EBREAK),?_,?_,?_⟩
  · have ip : BSites.site i (setupPrefix s i) := by
      interval_cases i <;> simp [BSites.site,setupPrefix,setupInstructions,Opening.setupInstructions,execInstrBr,spc]
    rw [code i hi _ ip]
    apply packed_fetch_base _ i _ (by omega) ip
    interval_cases i <;> rfl
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

theorem emptyEq (s : MachineState) (spc : s.pc=0x1000) (k : s.getReg .x16=0#64) (fuel : Nat) :
    execute (F64BImage.submission.image .opening) (3+fuel) s true=execute openingImage (3+fuel) s true := by
  have eq : (setupPrefix s 3).pc=0x1a5c := by
    simp [setupPrefix,setupInstructions,Opening.setupInstructions,execInstrBr,signExtend13,spc,beq_iff_eq,k]
  rw [head3 _ s spc fuel (fun i hi t h=>first t i (by omega) h),
      head3 openingImage s spc fuel (fun _ _ _ _=>rfl),
      suffix fuel _ (by rw [eq];decide),delivered_opening_image]

theorem enterRebuild (s : MachineState) (spc : s.pc=0x1000) (k : s.getReg .x16≠0#64) (fuel : Nat) :
    execute (F64BImage.submission.image .opening) (13+fuel) s true =
      (do let e ← execute (F64BImage.submission.image .opening) fuel
                      ((setupPrefix s 12).setPC (pc 12697)) true
          pure (e.charge 13 0)) := by
  let q:=setupPrefix s 12
  have p : q.pc=pc 12 := setup_pc12 s spc k
  have f : fetch (F64BImage.submission.image .opening) q=some (.base (.JAL .x0 50740)) := by
    rw [fetchedNew (n:=12) (by decide) p]
    rfl
  have j : ordinaryStep q (.base (.JAL .x0 50740))=some (q.setPC (pc 12697)) := by
    change some (q.setPC (q.pc+signExtend21 50740))=_
    rw [p];rfl
  rw [show 13+fuel=12+(fuel+1) by omega,head12 s spc _ k]
  change (do let r ← execute (F64BImage.submission.image .opening) (fuel+1) q true; pure (r.charge 12 0))=_
  rw [execute_ordinary_step _ _ _ _ _ _ f j]
  simp only [bind_assoc,pure_bind,instructionCycles,Prepass.charge_charge,Nat.reduceAdd,q]

end CommitGolfCandidate.F64.BOpen
