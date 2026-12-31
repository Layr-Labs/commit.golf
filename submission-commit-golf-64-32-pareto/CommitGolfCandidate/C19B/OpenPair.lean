import CommitGolfCandidate.C19B.OpenFirst

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Address calculation for the selected pair. The separate 400-byte
reply area and the two saved words both fit below the index buffer. -/

def Start (s : MachineState) : Prop :=
  s.getReg .x5 = 0 ∧ s.getReg .x9 = 4311744512 ∧ s.getReg .x28 = 4848615424 ∧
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

/-- The biased pair base plus `208·n` (`n = i mod 2`) in one multiply by the stride constant. -/
def headPre : List Instr := [.LD .x19 .x18 0, .ADDI .x6 .x19 64, .SRLI .x6 .x6 7, .SLLI .x6 .x6 16,
  .MUL .x27 .x19 .x29, .ADD .x6 .x31 .x6, .ADD .x27 .x27 .x6, .ANDI .x1 .x19 1]
theorem headPre_code : covers 3013 headPre = true := by decide +kernel

theorem times208 {z : Word} (iz : z.toNat < 16777216) :
    z * 208#64 + 4848615600#64 + bv (65536*((z.toNat+64)/128)) =
      bv (4848615424 + z.toNat / 2 * 416 + 65536*((z.toNat+64)/128) + 176 + 208 * (z.toNat % 2)) := by
  have q : (z.toNat+64)/128 ≤ 131072 := by omega
  have h1 : (z * 208#64).toNat = z.toNat * 208 := by
    rw [BitVec.toNat_mul,show (208#64).toNat = 208 from rfl,two_pow_64,Nat.mod_eq_of_lt (by omega)]
  have m : z.toNat / 2 * 416 + 208 * (z.toNat % 2) = z.toNat * 208 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_add,h1,show (4848615600#64).toNat = 4848615600 from rfl,bv,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,two_pow_64]
  omega

theorem and1 {z : Word} {n : Nat} (h : z &&& signExtend12 1 = bv n) (lt : n < 2) : n = z.toNat % 2 := by
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_and,show (signExtend12 1).toNat = 2^1-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
    bv,BitVec.toNat_ofNat] at e
  have : z.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

theorem headPre_run {s : MachineState} {a b u : Nat} (pc : At 3013 s)
    (g : Start s) (k : Consts s) (cur : Cursor a b u s) :
    Seg s 11 0 (fun v => At 3021 v ∧ Rest s v ∧ Cursor a b u v ∧
      ∃ y n, Pair y v ∧ n < 2 ∧ v.getReg .x1 = bv n ∧ v.getReg .x27 = bv (y+176+208*n) ∧ 32 ≤ y ∧
        v.getReg .x19 = s.getMem (s.getReg .x18)) := by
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
      (s.getReg .x31 + (((z + signExtend12 64) >>> (7 : Nat)) <<< (16 : Nat))) = bv (y+176+208*n) := by
    rw [k.x29,off,← BitVec.add_assoc,times208 iz,nz]
  apply (straight pc headPre_code ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨cur.fast,cur.slow,cur.used⟩,y,n,
    ⟨⟨tag,trap,pairs,iz⟩,off,by unfold y;omega,by unfold y;omega⟩,lt,hn,ptr,by unfold y;omega,
    by change s.getMem (s.getReg .x18 + signExtend12 0) = _; rw [show signExtend12 0 = 0#64 by rfl, BitVec.add_zero]⟩

/-- The two inverse-source immediates undo the bias. For odd indices the buddy pointer
is adjusted by 240 so both branches use a 32-byte load displacement. -/
theorem biased_even (y : Nat) :
    bv (y+176) + signExtend12 3920 = bv y := by
  unfold bv
  rw [← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
    show 176#64 + signExtend12 3920 = 0#64 by decide,BitVec.add_zero]

theorem biased_odd (y : Nat) :
    bv (y+176+208) + signExtend12 3928 = bv (y+216) := by
  unfold bv
  rw [show y+176+208 = y+384 by omega,← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
    show 384#64 + signExtend12 3928 = 216#64 by decide,BitVec.ofNat_add_ofNat]

theorem biased_buddy (y : Nat) :
    bv (y+176+208) + signExtend12 3856 = bv (y+176-32) := by
  unfold bv
  rw [show y+176+208 = y+384 by omega,show y+176-32 = y+144 by omega,
    ← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
    show 384#64 + signExtend12 3856 = 144#64 by decide,BitVec.ofNat_add_ofNat]

end C19B.Op
