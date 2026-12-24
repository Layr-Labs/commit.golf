import CommitGolfCandidate.C20E.Length

/-! The checker's split-stream length guard for arbitrary proof bytes. -/
namespace C20F
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C C20E GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (proofBase)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open CommitGolf.C18 (wire tailBits)
open C19B.Op (origin mulA mulB)

/-- The lengths depend only on the set of positions. -/
abbrev expected (p : Positions) :=
  wire p.card (frontier p).length (leaves16 (frontier p))

abbrev bitStart (p : Positions) := 8 * origin p.card (frontier p).length

structure Registers (p : Positions) (s : MachineState) : Prop where
  pc : At 4398 s
  common : Common s proofBase (bitStart p)
  x14 : s.getReg .x14 = bv (valptr 0)
  x18 : s.getReg .x18 = bv (ix 0)
  x16 : s.getReg .x16 = bv p.card
  x20 : s.getReg .x20 = bv 8192
  x21 : s.getReg .x21 = bv (8192+2*(frontier p).length)

/-- E's successful path uses only the field widths. Instantiate the widths with
zero fields and rewrite the scalar length and origin. No proof bytes are replaced. -/
theorem length_pass (o : Oracle) {p : Positions} {s : MachineState} (pc : At 4376 s)
    (h : ScanState p.card (expected p) (sortedGroups p) (frontier p) s) :
    ∃ t, Reach o s t [] ∧ t.mem = s.mem ∧ Registers p t := by
  let f : Nat → Digest := fun _ => 0
  let z : CompleteSaltTape120 := fun _ => 0
  obtain ⟨fast,slow⟩ := split_widths f p z
  have len : (encodeFields (payload f p z)).length = expected p := by
    rw [encode_len,fast]
    unfold expected wire tailBits
    omega
  have base : 8*C20B.slowBase (payload f p z) = bitStart p := by
    unfold C20B.slowBase bitStart origin proofBase
    rw [fast]
    omega
  rw [← len] at h
  obtain ⟨t,r,a,m,c,y14,y18,y16,y20,y21⟩ := C20E.lengths o pc h
  rw [base] at c
  exact ⟨t,r,m,a,c,y14,y18,y16,y20,y21⟩

/-- If the lengths differ, the equality branch falls through to the reject jump.
Both natural numbers are in range, so there is no equality by 64-bit wraparound. -/
theorem length_fail (o : Oracle) {p : Positions} {s : MachineState} {len : Nat}
    (pc : At 4376 s) (h : ScanState p.card len (sortedGroups p) (frontier p) s)
    (bound : len ≤ candidate.sizes.proof) (bad : len ≠ expected p) :
    ∃ t, Reach o s t [] ∧ At 5313 t := by
  have lim := card_bound p
  have cap : C19B.Op.Caps (frontier p).length (leaves16 (frontier p)) := C20B.actual_caps p
  have ok : linearOK s arithmetic := by
    simp only [arithmetic,C19B.Op.lengths,List.take_succ_cons,List.take_zero,linearOK,
      ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,↓reduceIte,C19B.Op.pcPut];simp
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 4376 arithmetic = true by decide +kernel) ok
  let u := seq s arithmetic
  have computed : u.getReg .x25 = bv (expected p) := by
    change s.getReg .x16 * bv 392 + s.getReg .x26 * bv 24 +
      ((s.getReg .x16 * bv 578 + s.getReg .x26 * bv 47 - s.getReg .x27 * bv 8 + bv 7) >>> (3 : Nat)) = _
    have count : s.getReg .x26 = bv (frontier p).length := h.core.regs.count
    have lower : s.getReg .x27 = bv (leaves16 (frontier p)) := h.core.regs.lower
    have size : s.getReg .x16 = bv p.card := h.core.regs.size
    rw [size,count,lower,mulA,mulB _ _ _ lim cap]
    exact bv_add _ _
  have ne : u.getReg .x25 ≠ u.getReg .x17 := by
    have b := front_limit p
    change len ≤ 8589934592 at bound
    have small : expected p < W64 := by unfold expected wire tailBits; omega
    have val : u.getReg .x17 = bv len := h.size
    rw [computed,val,Ne,bv_inj small (by omega)]
    exact Ne.symm bad
  have op : instr 4393 = some (.BEQ .x25 .x17 (BitVec.ofNat 13 (4*2))) := by decide +kernel
  obtain ⟨v,rv,av,_⟩ := beq_to (o := o) 2 (show At 4393 u from a) op
    (by decide) (by decide) (by decide)
  rw [ite_eq_right ne] at av
  obtain ⟨t,rt,at',_⟩ := jal_to (o := o) 5313 (show At 4394 v from av)
    (by decide +kernel) (by decide) (by decide)
  exact ⟨t,(r.trans rv).trans rt,at'⟩

end C20F
