import CommitGolfCandidate.C20B.Halfwords

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem Queue.congr {s t : MachineState} {a : Nat} {ns : List Nat}
    (h : Queue s a ns) (eq : t.mem = s.mem) : Queue t a ns := by
  induction ns generalizing a with
  | nil => trivial
  | cons n ns ih =>
    rw [Queue] at h ⊢
    refine ⟨?_,ih h.2⟩
    unfold MachineState.getHalfword MachineState.getMem
    rw [eq]
    exact h.1

def selectedNodes (g : List Nat) (n d : Nat) :=
  if capIsMarked g (n/2) (d+1) && !capIsMarked g n d then [n] else []

theorem selected_length (g : List Nat) (n d : Nat) :
    (selectedNodes g n d).length = addSlot g n d ∧
    leaves16 (selectedNodes g n d) = extra n (addSlot g n d) := by
  unfold selectedNodes addSlot
  split <;> by_cases lo : 256 ≤ n <;> simp [leaves16,extra,lo]

theorem leaves_append (xs ys : List Nat) :
    leaves16 (xs++ys) = leaves16 xs + leaves16 ys := by simp [leaves16]

structure Scanning (k : Nat) (g ns : List Nat) (s : MachineState) : Prop where
  regs : Scan k g ns.length (leaves16 ns) s
  values : Queue s 8192 ns

theorem slot_store {s : MachineState} {k n : Nat} {g ns : List Nat}
    (h : Scanning k g ns s) (hn : n < 1024) :
    (seq s (C19B.Op.scanStep n)).mem =
      (s.setHalfword (bv (8192+2*ns.length)) (BitVec.ofNat 16 n)).mem := by
  have addr : s.getReg .x21 + signExtend12 0 = bv (8192+2*ns.length) := by
    rw [h.regs.endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
  have val : (s.getReg .x0 + signExtend12 (BitVec.ofNat 12 n)).truncate 16 = BitVec.ofNat 16 n := by
    rw [smallOff (by omega),show s.getReg .x0=0#64 by rfl,BitVec.zero_add]
    simp [bv,BitVec.truncate]
  rw [← addr,← val]
  unfold C19B.Op.scanStep
  split <;> rfl

theorem slot_values {s : MachineState} {k n d : Nat} {g ns : List Nat} (h : Scanning k g ns s)
    (lim : k ≤ 16777216) (size : ns.length ≤ 1000) (hd : d < 9) (b : lvl d n) :
    Scanning k g (ns ++ selectedNodes g n d) (seq s (C19B.Op.scanStep n)) ∧
      high s (seq s (C19B.Op.scanStep n)) := by
  have lt := lvl_lt b
  have eq := slot_store h lt
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [List.length_append,leaves_append,(selected_length g n d).1,(selected_length g n d).2]
    exact slot_effect h.regs lim size (pulse_eq h.regs.flags hd b) (by unfold addSlot;split <;> decide)
  · exact (queue_store h.values (by omega) lt _).congr eq
  · intro x hx
    rw [eq,MachineState.setHalfword]
    apply memFar
    intro e
    rw [e,align_toNat,bv,BitVec.toNat_ofNat] at hx
    omega

theorem scan_slot (o : Oracle) {s : MachineState} {k n d p : Nat} {g ns : List Nat}
    (pc : At p s) (cov : covers p (C19B.Op.scanStep n) = true)
    (h : Scanning k g ns s) (lim : k ≤ 16777216) (size : ns.length ≤ 1000)
    (hd : d < 9) (b : lvl d n) :
    Reaches o s (fun v => At (p+(C19B.Op.scanStep n).length) v ∧
      Scanning k g (ns ++ selectedNodes g n d) v ∧ high s v) := by
  apply (fixedStraight pc cov (slot_ok (lvl_lt b) size h.regs.endPtr)).reaches.imp
  rintro _ ⟨pv,rfl⟩
  exact ⟨pv,slot_values h lim size hd b⟩

end C20B
