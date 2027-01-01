import CommitGolfCandidate.C20B.Emit
import CommitGolfCandidate.C20B.Recovery

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


/-- Ordered halfword indices written by DFS, including duplicates if present. -/
def Queue (s : MachineState) : Nat → List Nat → Prop
  | _, [] => True
  | a, n::ns => (s.getHalfword (bv a)).toNat = n ∧ Queue s (a+2) ns

theorem Queue.move {s t : MachineState} {a : Nat} {ns : List Nat}
    (h : Queue s a ns) (lo : 8192 ≤ a) (hi : a+2*ns.length ≤ 8704)
    (mem : ∀ z : Word, 8192 ≤ z.toNat → z.toNat < proofBase → t.mem z = s.mem z) :
    Queue t a ns := by
  induction ns generalizing a with
  | nil => trivial
  | cons n ns ih =>
    rw [Queue] at h ⊢
    rw [List.length_cons] at hi
    refine ⟨?_,ih h.2 (by omega) (by omega)⟩
    have m := mem (alignToDword (bv a)) (by rw [align_toNat,bv,BitVec.toNat_ofNat];omega)
      (by rw [align_toNat,bv,BitVec.toNat_ofNat];unfold proofBase;omega)
    unfold MachineState.getHalfword MachineState.getMem
    rw [m]
    exact h.1

structure Front (td : TD) (b len a : Nat) (fs : Fields) (ns : List Nat) (s : MachineState) : Prop where
  stored : Stored td s
  stream : Streams s b fs
  trap : s.getReg .x9 = 4311744512
  start : s.getReg .x20 = bv a
  last : s.getReg .x21 = bv (a+2*ns.length)
  reported : s.getReg .x25 = bv len
  data : Queue s a ns

theorem Front.pc {td : TD} {b len a : Nat} {fs : Fields} {ns : List Nat} {s : MachineState}
    (h : Front td b len a fs ns s) (w : Word) : Front td b len a fs ns (s.setPC w) := by
  have hx : Queue (s.setPC w) a ns := by
    have move : ∀ x ys, Queue s x ys → Queue (s.setPC w) x ys := by
      intro x ys
      induction ys generalizing x with
      | nil => intro; trivial
      | cons _ _ ih =>
        rw [Queue,Queue]
        exact fun k => ⟨k.1,ih _ k.2⟩
    exact move _ _ h.data
  have c := h.stream.cursor
  exact ⟨h.stored,⟨h.stream.fast,h.stream.slow,h.stream.carry,c.fast,c.slow,c.used⟩,
    h.trap,h.start,h.last,h.reported,hx⟩

end C20B
