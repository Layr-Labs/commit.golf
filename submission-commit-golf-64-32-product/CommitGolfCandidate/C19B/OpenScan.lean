import CommitGolfCandidate.C19B.OpenTree
import CommitGolfCandidate.C19B.OpenMarkLoop

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The completed prefix reaches the length calculation with exact counters.
Marked and unmarked roots are both covered. -/
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18 GradedParent.C4

structure Caps (f l : Nat) : Prop where
  count : f ≤ 128
  subset : l ≤ f
  bits : 238*f ≤ 30016 + 7*l

theorem caps (g : List Nat) :
    let a := picked g 2 7
    let b := picked g 3 7
    Caps (a.length + b.length) (leaves16 a + leaves16 b) := by
  have h := frontier_count_le g
  have bits := frontier_bits_le g
  have wts := node_sums (capFrontierNodes g 1 8)
  have eq : capFrontierNodes g 1 8 =
      if capIsMarked g 1 8 then capFrontierNodes g 2 7 ++ capFrontierNodes g 3 7 else [1] := by
    rw [show (8:Nat) = 7+1 by rfl,capFrontierNodes]
  dsimp only [picked]
  by_cases ok : capIsMarked g 1 8 = true
  · rw [eq,ite_eq_left ok] at h bits wts
    change Caps ((if capIsMarked g 1 8 then capFrontierNodes g 2 7 else []).length +
      (if capIsMarked g 1 8 then capFrontierNodes g 3 7 else []).length) _
    simp only [List.length_append,leaves16,List.filter_append] at h wts
    simp only [show 2/2 = (1:Nat) by rfl,ok,↓reduceIte,leaves16]
    constructor <;> omega
  · simp only [show 2/2 = (1:Nat) by rfl,ok,Bool.false_eq_true,↓reduceIte]
    constructor <;> decide

def Total (k : Nat) (s : MachineState) :=
  ∃ gs f l, Scan k gs f l s ∧ Caps f l

theorem scan_init {s : MachineState} {k : Nat} {gs : List Nat}
    (pc : At 34 s) (base : Base k s) (h : Marks s gs) :
    Seg s 4 0 (fun v => At 38 v ∧ Scan k gs 0 0 v) := by
  have ok : linearOK s startScan := by
    simp only [startScan,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  apply (straight pc start_code ok).imp
  rintro _ ⟨a,rfl⟩
  exact ⟨a,⟨⟨base.trap,base.out,base.size,base.start,base.loaded⟩,h,rfl,rfl,rfl,rfl⟩⟩

theorem left_len : (dfs 2 7).length = 2168 := by decide +kernel
theorem right_len : (dfs 3 7).length = 2168 := by decide +kernel

theorem scanned {s : MachineState} {k : Nat} {gs : List Nat}
    (pc : At 38 s) (lim : k ≤ 16777216) (h : Scan k gs 0 0 s) :
    Seg s 4336 0 (fun v => At 4374 v ∧ Total k v) := by
  have u := scan_count 7 pc left_code h lim (by rw [left_len]; decide)
    (by decide) (by unfold lvl; decide)
  rw [left_len] at u
  refine u.bind (a := 2168) (b := 0) ?_
  rintro t ⟨pt,ht,lt⟩
  have v := scan_count 7 (show At 2206 t from pt) right_code ht lim (by rw [right_len]; omega)
    (by decide) (by unfold lvl; decide)
  rw [right_len] at v
  apply v.imp
  rintro z ⟨pz,hz,_⟩
  simp only [zero_add] at hz
  exact ⟨pz,gs,_,_,hz,caps gs⟩

theorem prefix_run (d : TD) (p : Positions) (pos : 0 < p.card) :
    Seg (init d p) (4347 + 23*p.card) 0 (fun v => At 4374 v ∧ Total p.card v) := by
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  rw [show 4347+23*p.card = (7+23*p.card) + (4+4336) by omega]
  refine (marked d p pos lim).bind (a:=4+4336) (b:=0) ?_
  rintro n ⟨pn,h,gs,g⟩
  refine (scan_init pn h g).bind (a:=4336) (b:=0) ?_
  rintro v ⟨pv,hv⟩
  exact scanned pv lim hv

end C19B.Op
