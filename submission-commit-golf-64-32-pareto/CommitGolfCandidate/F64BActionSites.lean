import CommitGolfCandidate.F64Actions
import CommitGolfCandidate.F64RowMachine
import CommitGolfCandidate.F64BFetch

namespace CommitGolfCandidate.F64.Fused
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
def tested (l : Nat) := ∀ j : Fin 196, Manifest.decodeBase (BSites.opWord l j.val) =
    some (((groupOps l)[j.val]?).getD .EBREAK)
instance {l} : Decidable (tested l) := by unfold tested;infer_instance
private theorem test0 : tested 0 := by decide +kernel
private theorem test1 : tested 1 := by decide +kernel
private theorem test2 : tested 2 := by decide +kernel
private theorem test3 : tested 3 := by decide +kernel
private theorem test4 : tested 4 := by decide +kernel
private theorem test5 : tested 5 := by decide +kernel
private theorem test6 : tested 6 := by decide +kernel
private theorem test7 : tested 7 := by decide +kernel
private theorem test8 : tested 8 := by decide +kernel
private theorem test9 : tested 9 := by decide +kernel
private theorem test10 : tested 10 := by decide +kernel
private theorem test11 : tested 11 := by decide +kernel
private theorem test12 : tested 12 := by decide +kernel
private theorem test13 : tested 13 := by decide +kernel
private theorem test14 : tested 14 := by decide +kernel
private theorem test15 : tested 15 := by decide +kernel
private theorem test16 : tested 16 := by decide +kernel
private theorem test17 : tested 17 := by decide +kernel
private theorem test18 : tested 18 := by decide +kernel
private theorem test19 : tested 19 := by decide +kernel
private theorem test20 : tested 20 := by decide +kernel
private theorem test21 : tested 21 := by decide +kernel
private theorem test22 : tested 22 := by decide +kernel
private theorem test23 : tested 23 := by decide +kernel
private theorem test24 : tested 24 := by decide +kernel
private theorem test25 : tested 25 := by decide +kernel
private theorem test26 : tested 26 := by decide +kernel
private theorem test27 : tested 27 := by decide +kernel
private theorem test28 : tested 28 := by decide +kernel
private theorem test29 : tested 29 := by decide +kernel
private theorem test30 : tested 30 := by decide +kernel
private theorem test31 : tested 31 := by decide +kernel
theorem checked (l : Nat) (b : l<32) : tested l := by
  interval_cases l
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5
  · exact test6
  · exact test7
  · exact test8
  · exact test9
  · exact test10
  · exact test11
  · exact test12
  · exact test13
  · exact test14
  · exact test15
  · exact test16
  · exact test17
  · exact test18
  · exact test19
  · exact test20
  · exact test21
  · exact test22
  · exact test23
  · exact test24
  · exact test25
  · exact test26
  · exact test27
  · exact test28
  · exact test29
  · exact test30
  · exact test31
theorem listedGroup (g : Nat) (bound : g<128) :
    Listed (F64BImage.submission.image .commit) (BSites.groupStart g) (groupOps (g%32)) := by
  intro j hj s pc
  have jl : j<196 := by rw [←groupLength ⟨g%32,by omega⟩]; exact hj
  rw [BSites.groupFetch g j bound jl s pc]
  have h:=checked (g%32) (by omega) ⟨j,jl⟩
  rw [List.getElem?_eq_getElem hj] at h
  unfold Manifest.decodeBase at h
  cases eq : decodeInstruction (BSites.opWord (g%32) j) with
  | none => simp [eq] at h
  | some op => cases op <;> simp_all
end CommitGolfCandidate.F64.Fused
