import CommitGolfCandidate.C20B.Recovery
import CommitGolfCandidate.C20B.Full

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem side_bit {i : Index} {z : Word} (h : z = bv i.val) :
    z &&& signExtend12 1 = bv (i.val%2) := by
  have bound : i.val < 16777216 := i.isLt
  subst z
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i.val < 2^64), Nat.mod_eq_of_lt (by omega : i.val%2 < 2^64)]
  exact Nat.and_two_pow_sub_one_eq_mod i.val 1

/-- The first eight instructions load the index, compute the mirrored offset,
select the element and set the parity bit. Keep the offset for height one. -/
theorem head_values (o : Oracle) {s : MachineState} {idx : Nat} {i : Index} (pc : At 3013 s)
    (pairs : s.getReg .x28 = 4848615424) (source : s.getReg .x18 = bv idx) (valid : Readable idx)
    (load : wordAt s idx = bv i.val) (k : Consts s) :
    FixedCut o s 8 11 0 (fun v => At 3021 v ∧ v.mem = s.mem ∧ v.getReg .x19 = bv i.val ∧
      HoleOffset v ∧ v.getReg .x1 = bv (i.val%2) ∧ v.getReg .x27 = bv (4311744512+pairAt i+208*(i.val%2)) ∧
      ∀ r : Reg, r ∉ [Reg.x1, .x6, .x19, .x27] → v.getReg r = s.getReg r) := by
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
  have side : t.getReg .x1 = bv (i.val%2) := by
    change s.getMem (s.getReg .x18 + signExtend12 0) &&& signExtend12 1 = _
    exact side_bit loaded
  have hz : (bv i.val : Word).toNat = i.val := by
    rw [bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2^64)]
  have ptr : t.getReg .x27 = bv (4311744512+pairAt i+208*(i.val%2)) := by
    change s.getMem (s.getReg .x18 + signExtend12 0) * s.getReg .x29 + s.getReg .x28 +
      (((s.getMem (s.getReg .x18 + signExtend12 0) + signExtend12 64) >>> (7 : Nat)) <<< (16 : Nat)) = _
    rw [loaded, k.x29, show s.getReg .x28 = 4848615424#64 from pairs, holeOff (by rw [hz]; omega),
      times208 (by rw [hz]; omega), hz]
    congr 1
    unfold pairAt
    omega
  apply (fixedStraight pc headPre_code ok).imp
  rintro _ ⟨pt,rfl⟩
  have bound : (s.getMem (s.getReg .x18 + signExtend12 0)).toNat < 16777216 := by
    rw [loaded,hz]
    exact limit
  refine ⟨pt, rfl, x, holeOff bound, side, ptr, ?_⟩
  intro r hr
  cases r <;> first | (simp at hr; done) | rfl

/-- The even arm: the element is the pair's first, so its reply is at `x27`. -/
theorem prefE_cut (o : Oracle) {s : MachineState} {i : Index} (pc : At 3022 s) (even : i.val%2 = 0)
    (ptr : s.getReg .x27 = bv (4311744512+pairAt i)) :
    FixedCut o s 1 1 0 (fun v => At 3023 v ∧ v.mem = s.mem ∧
      v.getReg .x10 = bv (4311744512+replyAt i) ∧
      ∀ r : Reg, r ∉ [Reg.x10] → v.getReg r = s.getReg r) := by
  have ok : linearOK s armE := by
    simp only [armE,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have src : (seq s armE).getReg .x10 = bv (4311744512+replyAt i) := by
    change s.getReg .x27 + signExtend12 0 = _
    rw [ptr, show signExtend12 0 = 0#64 by decide, BitVec.add_zero]
    unfold replyAt
    congr 1
    omega
  apply (fixedStraight pc armE_code ok).imp
  rintro _ ⟨pv,rfl⟩
  refine ⟨pv, rfl, src, ?_⟩
  intro r hr
  cases r <;> first | (simp at hr; done) | rfl

/-- The odd arm's two pointer adjustments: the reply 8 bytes on and the buddy's base minus 32. -/
theorem prefO_cut (o : Oracle) {s : MachineState} {i : Index} (pc : At 3033 s) (odd : i.val%2 = 1)
    (ptr : s.getReg .x27 = bv (4311744512+pairAt i+208)) :
    FixedCut o s 2 2 0 (fun v => At 3035 v ∧ v.mem = s.mem ∧
      v.getReg .x27 = bv (4311744512+pairAt i-32) ∧ v.getReg .x10 = bv (4311744512+replyAt i) ∧
      ∀ r : Reg, r ∉ [Reg.x10, .x27] → v.getReg r = s.getReg r) := by
  have limit : i.val < 16777216 := i.isLt
  have ok : linearOK s armO := by
    simp only [armO,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have low : s.getReg .x27 + signExtend12 3856 = bv (4311744512+pairAt i-32) := by
    rw [ptr]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      show (signExtend12 3856).toNat = 18446744073709551376 by decide,two_pow_64]
    unfold pairAt
    omega
  have rep : s.getReg .x27 + signExtend12 8 = bv (4311744512+replyAt i) := by
    rw [ptr, show signExtend12 8 = BitVec.ofNat 64 8 by rfl]
    refine (BitVec.ofNat_add_ofNat _ _).trans (congrArg (BitVec.ofNat 64) ?_)
    unfold replyAt
    omega
  apply (fixedStraight pc armO_code ok).imp
  rintro _ ⟨pv,rfl⟩
  refine ⟨pv, rfl, low, rep, ?_⟩
  intro r hr
  cases r <;> first | (simp at hr; done) | rfl

end C20B
