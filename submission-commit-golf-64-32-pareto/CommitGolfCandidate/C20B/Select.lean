import CommitGolfCandidate.C20B.Recovery
import CommitGolfCandidate.C20B.Full

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


/-- Seven instructions load the index and form both the mirrored offset and the
tagged element pointer. The stride adds bit 63 exactly when the index is odd. -/
theorem head_values (o : Oracle) {s : MachineState} {idx : Nat} {i : Index} (pc : At 3014 s)
    (source : s.getReg .x18 = bv idx) (valid : Readable idx)
    (load : wordAt s idx = bv i.val) (k : Consts s) :
    FixedCut o s 7 10 0 (fun v => At 3021 v ∧ v.mem = s.mem ∧ v.getReg .x19 = bv i.val ∧
      HoleOffset v ∧ v.getReg .x27 = bv (4311744512+pairAt i+176+9223372036854776016*(i.val%2)) ∧
      ∀ r : Reg, r ∉ [Reg.x6, .x19, .x27] → v.getReg r = s.getReg r) := by
  have limit : i.val < 16777216 := i.isLt
  have rd := offset8 (i := 0) (x := 0) source rfl (by have := valid.1; omega) valid.2 (by decide)
  have ok : linearOK s headPre := by
    simp only [headPre,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet,rd];simp
  let t := seq s headPre
  have loaded : s.getMem (s.getReg .x18 + signExtend12 0) = bv i.val := by
    rw [source, show signExtend12 0 = 0#64 by decide, BitVec.add_zero]
    exact load
  have x : t.getReg .x19 = bv i.val := loaded
  have hz : (bv i.val : Word).toNat = i.val := by
    rw [bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2^64)]
  have ptr : t.getReg .x27 = bv (4311744512+pairAt i+176+9223372036854776016*(i.val%2)) := by
    change s.getMem (s.getReg .x18 + signExtend12 0) * s.getReg .x29 +
      (s.getReg .x31 + (((s.getMem (s.getReg .x18 + signExtend12 0) + signExtend12 64) >>> (7 : Nat)) <<< (16 : Nat))) = _
    rw [loaded, k.x29, k.x31, holeOff (by rw [hz]; omega), ← BitVec.add_assoc,
      times208 (by rw [hz]; omega), hz]
    congr 1
    unfold pairAt
    omega
  apply (fixedStraight pc headPre_code ok).imp
  rintro _ ⟨pt,rfl⟩
  have bound : (s.getMem (s.getReg .x18 + signExtend12 0)).toNat < 16777216 := by
    rw [loaded,hz]
    exact limit
  have off : HoleOffset t := by
    change s.getReg .x31 + (((s.getMem (s.getReg .x18 + signExtend12 0) + signExtend12 64) >>> (7 : Nat)) <<< (16 : Nat)) =
      4848615600#64 + bv (65536*(((s.getMem (s.getReg .x18 + signExtend12 0)).toNat+64)/128))
    rw [k.x31,holeOff bound]
  refine ⟨pt, rfl, x, off, ptr, ?_⟩
  intro r hr
  cases r <;> first | (simp at hr; done) | rfl

/-- The even arm: the element is the pair's first, so its reply is at `x27 - 176`. -/
theorem prefE_cut (o : Oracle) {s : MachineState} {i : Index} (pc : At 3022 s) (even : i.val%2 = 0)
    (ptr : s.getReg .x27 = bv (4311744512+pairAt i+176)) :
    FixedCut o s 1 1 0 (fun v => At 3023 v ∧ v.mem = s.mem ∧
      v.getReg .x10 = bv (4311744512+replyAt i) ∧
      ∀ r : Reg, r ∉ [Reg.x10] → v.getReg r = s.getReg r) := by
  have ok : linearOK s armE := by
    simp only [armE,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have src : (seq s armE).getReg .x10 = bv (4311744512+replyAt i) := by
    change s.getReg .x27 + signExtend12 3920 = _
    rw [ptr,biased_even]
    unfold replyAt
    congr 1
    omega
  apply (fixedStraight pc armE_code ok).imp
  rintro _ ⟨pv,rfl⟩
  refine ⟨pv, rfl, src, ?_⟩
  intro r hr
  cases r <;> first | (simp at hr; done) | rfl

/-- On the odd arm, subtracting the tagged bias yields the inverse source.
The buddy pointer is 72 bytes below that untagged address. -/
theorem prefO_cut (o : Oracle) {s : MachineState} {i : Index} (pc : At 3037 s) (odd : i.val%2 = 1)
    (bias : s.getReg .x28 = 9223372036854775976#64)
    (ptr : s.getReg .x27 = bv (4311744512+pairAt i+176+9223372036854776016)) :
    FixedCut o s 2 2 0 (fun v => At 3039 v ∧ v.mem = s.mem ∧
      v.getReg .x27 = bv (4311744512+pairAt i+176-32) ∧ v.getReg .x10 = bv (4311744512+replyAt i) ∧
      ∀ r : Reg, r ∉ [Reg.x10, .x27] → v.getReg r = s.getReg r) := by
  have ok : linearOK s armO := by
    simp only [armO,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have low : s.getReg .x27 - s.getReg .x28 + signExtend12 4024 = bv (4311744512+pairAt i+176-32) := by
    rw [ptr,bias,biased_odd,biased_buddy]
  have rep : s.getReg .x27 - s.getReg .x28 = bv (4311744512+replyAt i) := by
    rw [ptr,bias,biased_odd]
    congr 1
    unfold replyAt
    omega
  apply (fixedStraight pc armO_code ok).imp
  rintro _ ⟨pv,rfl⟩
  refine ⟨pv, rfl, low, rep, ?_⟩
  intro r hr
  cases r <;> first | (simp at hr; done) | rfl

end C20B
