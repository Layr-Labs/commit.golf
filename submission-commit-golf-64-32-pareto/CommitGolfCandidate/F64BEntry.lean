import CommitGolfCandidate.F64Entry
import CommitGolfCandidate.F64BTemplate

namespace CommitGolfCandidate.F64.BEntry
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.RV64
open TwoPermutationPrototype.RV64.C3P (cpc)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
attribute [local irreducible] execute ArtifactEncoding.decode

private theorem codeAt (n : Nat) (small : n<262071) (u : MachineState) (op : Instr)
    (p : u.pc=cpc n) (word : Manifest.decodeBase (BSites.actual n)=some op) :
    fetch (F64BImage.submission.image .commit) u=some (.base op) := by
  rw [BSites.fetched small p]
  unfold Manifest.decodeBase at word
  cases e : decodeInstruction (BSites.actual n) with
  | none => simp [e] at word
  | some i => cases i <;> simp_all

private theorem listed : ∀ i : Fin 19, Manifest.decodeBase (BSites.actual (10272+i.val)) =
    some (Entry.ops[i.val]?.getD .EBREAK) := by decide +kernel

theorem headerSource : Entry.Source (F64BImage.submission.image .commit) 10272 := by
  intro j hj u ip
  have v:=listed ⟨j,hj⟩
  rw [List.getElem?_eq_getElem hj] at v
  exact codeAt _ (by change j<19 at hj;omega) u _ ip v

theorem jump (s : MachineState) (hp : s.pc=cpc 0) (fuel : Nat) :
    execute (F64BImage.submission.image .commit) (1+fuel) s true =
      (do let e ← execute (F64BImage.submission.image .commit) fuel (s.setPC (cpc 10272)) true
          return e.charge 1 0) := by
  rw [Nat.add_comm 1 fuel]
  apply execute_ordinary_step _ (.base (.JAL .x0 41088)) s _ _ _ (codeAt _ (by decide) _ _ hp (by decide))
  change some ((s.setReg .x0 _).setPC (s.pc+signExtend21 41088))=_
  rw [hp]
  rfl

theorem executeSetup (s : MachineState) (hp : s.pc=cpc 0) (fuel : Nat) :
    execute (F64BImage.submission.image .commit) (20+fuel) s true =
      (do let e ← execute (F64BImage.submission.image .commit) fuel
                    (Entry.runOpsC (s.setPC (cpc 10272)) Entry.ops) true
          return e.charge 20 0) := by
  rw [show 20+fuel=1+(19+fuel) by omega,jump s hp,
      Entry.executeHeader _ 10272 _ rfl headerSource]
  simp only [bind_assoc,pure_bind,C3P.charge_charge,Nat.reduceAdd]

end CommitGolfCandidate.F64.BEntry
