import CommitGolfCandidate.C20B.Emit
import CommitGolfCandidate.C20B.Layout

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
    (h : Queue s a ns) (lo : 8192 ≤ a) (hi : a+2*ns.length ≤ 8448)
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
  trap : s.getReg .x9 = 8589934592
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

theorem front_load (o : Oracle) {td : TD} {b len a n : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4863 s) (h : Front td b len a fs (n::ns) s)
    (even : a%2=0) (lo : 8192 ≤ a) (lim : a+2*(ns.length+1) ≤ 8448) :
    Reaches o s (fun t => At 4868 t ∧ Front td b len a fs (n::ns) t ∧
      (t.getReg .x26).toNat = n ∧ t.getReg .x1 = 256 ∧
      t.getReg .x27 = bv (8589934592+32*n)) := by
  have ne : s.getReg .x20 ≠ s.getReg .x21 := by
    rw [h.start,h.last,List.length_cons]
    exact address_ne (by omega) (by omega) (by omega)
  let t := s.setPC (s.pc+4)
  have branch : FixedCut o s 1 1 0 (fun v => v=t) := fixedOrd (i := .BEQ .x20 .x21 204)
    pc rfl (by simp) (t := t) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,beq_iff_eq,ne,↓reduceIte,t])
  have pt : At 4864 t := pc_next pc (by decide)
  have ht := h.pc (s.pc+4)
  have ptr : t.getReg .x20 + signExtend12 0 = bv a := by
    rw [show t.getReg .x20 = bv a from ht.start,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
  have ok : accessValid (t.getReg .x20 + signExtend12 0) 2 = true := by
    rw [ptr]
    simp [accessValid,rangeValid,bv,MEMORY_BYTES,BitVec.toNat_ofNat];omega
  have valid : linearOK t frLoad := by
    simp only [frLoad,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ok,
      pcSet,instructionCycles,↓reduceIte]; simp
  refine branch.reaches.bind ?_
  rintro _ rfl
  apply (fixedStraight pt frLoad_code valid).reaches.imp
  rintro _ ⟨p,rfl⟩
  let x := (t.getHalfword (t.getReg .x20+signExtend12 0)).zeroExtend 64
  have val : x.toNat = n := by
    unfold x;rw [BitVec.toNat_setWidth_of_le (by decide),ptr]
    have z := ht.data
    rw [Queue] at z
    exact z.1
  have c := h.stream.cursor
  refine ⟨p,⟨h.stored,⟨h.stream.fast,h.stream.slow,h.stream.carry,c.fast,c.slow,c.used⟩,
    h.trap,h.start,h.last,h.reported,h.data.move lo lim (fun _ _ _ => rfl)⟩,val,rfl,?_⟩
  change t.getReg .x9 + (x <<< (5 : Nat)) = _
  rw [show t.getReg .x9 = bv 8589934592 from ht.trap,shift5,val]
  exact BitVec.ofNat_add_ofNat _ _

end C20B
