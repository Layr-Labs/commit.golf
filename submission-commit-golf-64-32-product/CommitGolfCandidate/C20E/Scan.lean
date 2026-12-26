import CommitGolfCandidate.C20E.Honest
import CommitGolfCandidate.C20B.DFS
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open C19B.Op (Marks high lvl lvl_lt scanStep dfs picked)
set_option maxHeartbeats 4000000

theorem linear {s : MachineState} {l : List Instr} (ok : C19B.Op.linearOK s l) :
    linearOK s l := by
  induction l generalizing s with
  | nil => trivial
  | cons i l ih =>
    rw [C19B.Op.linearOK] at ok
    rw [linearOK]
    exact ⟨ok.1,ok.2.1,ok.2.2.1,ih ok.2.2.2.2⟩

def EmptyFlags (s : MachineState) := ∀ n, n < 512 → s.getByte (bv (512+n)) = 0

/-- Only the opener's unrelated x9 base differs. No slot reads it.
The original C20B queue and mark invariant therefore applies directly. -/
def shadow (s : MachineState) := s.setReg .x9 4311744512

structure ScanState (k len : Nat) (g ns : List Nat) (s : MachineState) : Prop where
  core : C20B.Scanning k g ns (shadow s)
  root : s.getReg .x8 = bv 4294971392
  base : s.getReg .x9 = bv 16384
  values : s.getReg .x14 = bv 17314086912
  size : s.getReg .x17 = bv len
  empty : EmptyFlags s
  marks : C19B.Op.Marks (shadow s) g

theorem scan_slot (o : Oracle) {s : MachineState} {k len p d n : Nat} {g ns : List Nat}
    (pc : At p s) (code : covers p (scanStep n) = true)
    (h : ScanState k len g ns s) (lim : k ≤ 16777216)
    (size : ns.length ≤ 1000) (hd : d < 9) (b : lvl d n) :
    Reach o s (seq s (scanStep n)) [] ∧ At (p+(scanStep n).length) (seq s (scanStep n)) ∧
    ScanState k len g (ns ++ C20B.selectedNodes g n d) (seq s (scanStep n)) ∧
    high s (seq s (scanStep n)) := by
  have lt := lvl_lt b
  have ok := linear (C19B.Op.slot_ok (s := s) lt size h.core.regs.endPtr)
  obtain ⟨run,pc'⟩ := straight (o := o) pc code ok
  obtain ⟨v,m⟩ := C20B.slot_values h.core h.marks lim size hd b
  have eq : (seq s (scanStep n)).mem = (C19B.Op.seq (shadow s) (scanStep n)).mem := by
    unfold C19B.Op.scanStep;split <;> rfl
  have zero : EmptyFlags (seq s (scanStep n)) := by
    intro j hj
    have store := C20B.slot_store h.core lt
    have e : (seq s (scanStep n)).getByte (bv (512+j)) =
        ((shadow s).setHalfword (bv (8192+2*ns.length)) (BitVec.ofNat 16 n)).getByte (bv (512+j)) := by
      unfold MachineState.getByte MachineState.getMem
      rw [eq,store]
    rw [e,byte_setHalfword _ _ (by omega) (by omega) (by omega)]
    simp only [show ¬ 512+j=8192+2*ns.length by omega, show ¬ 512+j=8192+2*ns.length+1 by omega,↓reduceIte]
    exact h.empty j hj
  have full : C19B.Op.Marks (shadow (seq s (scanStep n))) g := by
    intro d' m' hd' b'
    have t := C20B.slot_marks h.core h.marks size lt d' m' hd' b'
    have sm : (shadow (seq s (scanStep n))).mem = (C19B.Op.seq (shadow s) (scanStep n)).mem := eq
    simpa only [C19B.Op.flag,C19B.mb,MachineState.getByte,MachineState.getMem,sm] using t
  refine ⟨run,pc',⟨?_,?_,?_,?_,?_,zero,full⟩,fun a ha => (congrFun eq a).trans (m a ha)⟩
  · have u := v.regs
    have q := v.values.congr (t := shadow (seq s (scanStep n))) eq
    by_cases hb : 256 ≤ n <;> simp only [C19B.Op.scanStep,hb,↓reduceIte] at u q ⊢ <;>
      exact ⟨⟨⟨rfl,u.out,u.size,u.start,u.loaded⟩,u.flags,u.begin,u.endPtr,u.count,u.lower⟩,q⟩
  · unfold C19B.Op.scanStep;split <;> exact h.root
  · unfold C19B.Op.scanStep;split <;> exact h.base
  · unfold C19B.Op.scanStep;split <;> exact h.values
  · unfold C19B.Op.scanStep;split <;> exact h.size

end C20E
