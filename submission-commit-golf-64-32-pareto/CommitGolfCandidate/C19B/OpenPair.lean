import CommitGolfCandidate.C19B.OpenFirst

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Address calculation for the selected pair. The separate 400-byte
reply area and the two saved words both fit below the index buffer. -/

def Start (s : MachineState) : Prop :=
  s.getReg .x5 = 0 ∧ s.getReg .x9 = 4311744512 ∧ s.getReg .x28 = 9223372036854775976#64 ∧
    (∃ i, s.getReg .x18 = bv i ∧ Readable i) ∧ (s.getMem (s.getReg .x18)).toNat < 16777216

structure Pair (y : Nat) (s : MachineState) : Prop where
  idx : WithIndex s
  hole : HoleOffset s
  al : y%8=0
  lim : y+416 ≤ 17179869184

theorem Pair.move {s t : MachineState} {y : Nat} (g : Pair y s) (r : Rest s t)
    (same : t.getReg .x19 = s.getReg .x19) (keep : t.getReg .x6 = s.getReg .x6) :
    Pair y t := ⟨g.idx.move r same,g.hole.move same keep,g.al,g.lim⟩

theorem bit1 (v : Word) : ∃ n, v &&& signExtend12 1 = bv n ∧ n < 2 := by
  refine ⟨(v &&& signExtend12 1).toNat,?_,?_⟩
  · rw [bv,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [BitVec.toNat_and]; exact Nat.and_le_right.trans_lt (by decide)

theorem sh3 (x : Word) : x <<< (3 : Nat) = bv (8*x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,bv,BitVec.toNat_ofNat,Nat.mul_comm]

theorem bvSmall {n : Nat} (h : n < 2) : (bv n).toNat = n := by
  rw [bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]

/-- The top bit of the stride tags odd indices during the address multiply. -/
def headPre : List Instr := [.LD .x19 .x18 0, .ADDI .x6 .x19 64, .SRLI .x6 .x6 7, .SLLI .x6 .x6 16,
  .MUL .x27 .x19 .x29, .ADD .x6 .x31 .x6, .ADD .x27 .x27 .x6]
theorem headPre_code : covers 3014 headPre = true := by decide +kernel

/-- Two tagged strides wrap to 416. Only the unpaired stride keeps the tag. -/
theorem times208 {z : Word} (_iz : z.toNat < 16777216) :
    z * 9223372036854776016#64 + 4848615600#64 + bv (65536*((z.toNat+64)/128)) =
      bv (4848615424 + z.toNat / 2 * 416 + 65536*((z.toNat+64)/128) + 176 + 9223372036854776016 * (z.toNat % 2)) := by
  have splitZ : z = bv (z.toNat / 2) * 2#64 + bv (z.toNat % 2) := by
    unfold bv
    rw [BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat,
      show z.toNat / 2 * 2 + z.toNat % 2 = z.toNat by omega,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have prod := congrArg (fun w => w * 9223372036854776016#64) splitZ
  rw [prod, BitVec.add_mul, BitVec.mul_assoc,
    show 2#64 * 9223372036854776016#64 = 416#64 by decide]
  unfold bv
  simp only [BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat]
  congr 1
  omega

theorem tagged_even (y : Nat) (lim : y+416 ≤ 17179869184) :
    (bv (y+176)).ult (9223372036854776016#64) = true := by
  rw [BitVec.ult_iff_toNat_lt, bv, BitVec.toNat_ofNat,
    show (9223372036854776016#64).toNat = 9223372036854776016 from rfl, two_pow_64]
  omega

theorem tagged_odd (y : Nat) (lim : y+416 ≤ 17179869184) :
    (bv (y+176+9223372036854776016)).ult (9223372036854776016#64) = false := by
  rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt, bv, BitVec.toNat_ofNat,
    show (9223372036854776016#64).toNat = 9223372036854776016 from rfl, two_pow_64]
  omega

theorem and1 {z : Word} {n : Nat} (h : z &&& signExtend12 1 = bv n) (lt : n < 2) : n = z.toNat % 2 := by
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_and,show (signExtend12 1).toNat = 2^1-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
    bv,BitVec.toNat_ofNat] at e
  have : z.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

theorem headPre_run {s : MachineState} {a b u : Nat} (pc : At 3014 s)
    (g : Start s) (k : Consts s) (cur : Cursor a b u s) :
    Seg s 10 0 (fun v => At 3021 v ∧ Rest s v ∧ Cursor a b u v ∧
      ∃ y n, Pair y v ∧ n < 2 ∧ (v.getReg .x27).ult (v.getReg .x29) = decide (n = 0) ∧ v.getReg .x27 = bv (y+176+9223372036854776016*n) ∧ 32 ≤ y ∧
        v.getReg .x19 = s.getMem (s.getReg .x18) ∧
        y = 4848615424 + (v.getReg .x19).toNat / 2 * 416 + 65536*(((v.getReg .x19).toNat+64)/128) ∧
        n = (v.getReg .x19).toNat % 2) := by
  obtain ⟨tag,trap,pairs,⟨i,hi,hb,al⟩,idx⟩ := g
  have load := offset8 (i := 0) (x := 0) hi rfl (by omega) al (by decide)
  have ok : linearOK s headPre := by
    simp only [headPre,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet,load];simp
  let z := s.getMem (s.getReg .x18 + signExtend12 0)
  have iz : z.toNat < 16777216 := by
    unfold z;rw [show signExtend12 0 = 0#64 by rfl,BitVec.add_zero];exact idx
  let y := 4848615424 + z.toNat / 2 * 416 + 65536*((z.toNat+64)/128)
  obtain ⟨n,hn,lt⟩ := bit1 z
  have nz := and1 hn lt
  have off : s.getReg .x31 + (((z + signExtend12 64) >>> (7 : Nat)) <<< (16 : Nat)) =
      4848615600#64 + bv (65536*((z.toNat+64)/128)) := by
    rw [k.x31,holeOff iz]
  have ptr : z * s.getReg .x29 +
      (s.getReg .x31 + (((z + signExtend12 64) >>> (7 : Nat)) <<< (16 : Nat))) = bv (y+176+9223372036854776016*n) := by
    rw [k.x29,off,← BitVec.add_assoc,times208 iz,nz]
  have bound : y+416 ≤ 17179869184 := by unfold y; omega
  have sel : ((seq s headPre).getReg .x27).ult ((seq s headPre).getReg .x29) = decide (n = 0) := by
    change (z * s.getReg .x29 +
      (s.getReg .x31 + (((z + signExtend12 64) >>> (7 : Nat)) <<< (16 : Nat)))).ult (s.getReg .x29) = _
    rw [ptr, k.x29]
    interval_cases n
    · exact tagged_even y bound
    · exact tagged_odd y bound
  apply (straight pc headPre_code ok).imp
  rintro _ ⟨pt,rfl⟩
  have h19 : (seq s headPre).getReg .x19 = z := rfl
  exact ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨cur.fast,cur.slow,cur.used⟩,y,n,
    ⟨⟨tag,trap,pairs,iz⟩,off,by unfold y;omega,bound⟩,lt,sel,ptr,by unfold y;omega,
    by change s.getMem (s.getReg .x18 + signExtend12 0) = _; rw [show signExtend12 0 = 0#64 by rfl, BitVec.add_zero],
    by rw [h19], by rw [h19]; exact nz⟩

/-- The even arm removes the bias directly. The odd arm subtracts
the tagged correction and derives its buddy pointer from the reply address. -/
theorem biased_even (y : Nat) :
    bv (y+176) + signExtend12 3920 = bv y := by
  unfold bv
  rw [← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
    show 176#64 + signExtend12 3920 = 0#64 by decide,BitVec.add_zero]

theorem biased_odd (y : Nat) :
    bv (y+176+9223372036854776016) - 9223372036854775976#64 = bv (y+216) := by
  unfold bv
  rw [show y+176+9223372036854776016 = y+9223372036854776192 by omega,
    ← BitVec.ofNat_add_ofNat, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    show 9223372036854776192#64 + -9223372036854775976#64 = 216#64 by decide, BitVec.ofNat_add_ofNat]

theorem biased_buddy (y : Nat) :
    bv (y+216) + signExtend12 4024 = bv (y+176-32) := by
  unfold bv
  rw [show y+176-32 = y+144 by omega, ← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
    show 216#64 + signExtend12 4024 = 144#64 by decide,BitVec.ofNat_add_ofNat]

end C19B.Op
