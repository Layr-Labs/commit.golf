import CommitGolfCandidate.C19B.OpenLower
import CommitGolfCandidate.C19B.OpenCopy

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 2400000

/-! The height-one loop reads 16 strided pairs and returns to the
consecutive scratch layout used at higher levels. -/
structure WithIndex (s : MachineState) : Prop where
  tag : s.getReg .x5 = 0
  trap : s.getReg .x9 = 4311744512
  pairs : s.getReg .x28 = 9223372036854775976#64
  idx : (s.getReg .x19).toNat < 16777216

theorem WithIndex.move {s t : MachineState} (h : WithIndex s) (r : Rest s t)
    (same : t.getReg .x19 = s.getReg .x19) : WithIndex t :=
  ⟨r.x5.trans h.tag,r.x9.trans h.trap,r.x28.trans h.pairs,by rw [same];exact h.idx⟩
theorem WithIndex.stable {s t : MachineState} (h : WithIndex s) (r : Stable s t) : WithIndex t :=
  h.move r.rest r.x19

/-- The shared row base in x6 includes x31 and the hole offset.
The writer is free to reuse x6 once the row source is formed. -/
def HoleOffset (s : MachineState) : Prop :=
  s.getReg .x6 = 4848615600#64 + bv (65536 * (((s.getReg .x19).toNat + 64) / 128))

theorem HoleOffset.move {s v : MachineState} (h : HoleOffset s)
    (idx : v.getReg .x19 = s.getReg .x19) (keep : v.getReg .x6 = s.getReg .x6) :
    HoleOffset v := by
  unfold HoleOffset
  rw [keep, idx]
  exact h

/-- Form the row source `x31 + (i & ~31)·208 + 65536·((i+64) >> 7)`
and reuse the inverse destination in x12 as the first scratch row. -/
def configureJ : List Instr := [
  .ANDI .x10 .x19 4064, .MUL .x10 .x10 .x29, .ADD .x10 .x10 .x6,
  .ADDI .x11 .x0 64, .ADDI .x13 .x0 0]
/-- The copied sibling is immediately followed by row setup. -/
theorem configure_code : covers 3055 configureJ = true := by decide +kernel

theorem shifted_small {x : Word} (i : Nat) (bnd : x.toNat < 16777216) :
    x >>> i = bv (x.toNat / 2^i) := by
  apply BitVec.eq_of_toNat_eq
  have sz := Nat.div_le_self x.toNat (2^i)
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,bv,BitVec.toNat_ofNat,two_pow_64,
    Nat.mod_eq_of_lt (by omega)]

theorem mask32 (z : Word) : z &&& signExtend12 4064 = (z >>> (5 : Nat)) <<< (5 : Nat) := by
  have hc : signExtend12 4064 = 18446744073709551584#64 := by decide
  rw [hc]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_ofNat]
  interval_cases j <;> simp <;> exact fun _ => by decide

/-- The hole offset of leaf `z`: 64 KiB for each hole before its pair, `((z+64) >> 7) << 16`. -/
theorem holeOff {z : Word} (iz : z.toNat < 16777216) :
    ((z + signExtend12 64) >>> (7 : Nat)) <<< (16 : Nat) = bv (65536*((z.toNat+64)/128)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,BitVec.toNat_add,
    show (signExtend12 64).toNat = 64 by decide,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,bv,
    BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega : z.toNat+64 < 18446744073709551616)]
  have e7 : (2:Nat)^7 = 128 := rfl
  have e16 : (2:Nat)^16 = 65536 := rfl
  rw [e7,e16]
  have q : (z.toNat+64)/128 ≤ 131072 := by omega
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

/-- The stride includes a parity bit. Multiplying it by a multiple of 32
discards that bit modulo 2^64 and leaves the ordinary 6656-byte row stride. -/
theorem rowSource {z : Word} (bnd : z.toNat < 16777216) :
    (z &&& signExtend12 4064) * 9223372036854776016#64 + 4848615600#64 + bv (65536*((z.toNat+64)/128)) =
      bv (4848615424 + z.toNat / 32 * 6656 + 65536*((z.toNat+64)/128) + 176) := by
  rw [mask32, shifted_small 5 bnd, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc,
    show BitVec.twoPow 64 5 * 9223372036854776016#64 = 6656#64 by decide]
  unfold bv
  rw [BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
  congr 1
  omega

theorem setup_first {s : MachineState} {a b u : Nat} (pc : At 3055 s)
    (g : WithIndex s) (hole : HoleOffset s) (dst : s.getReg .x12 = bv 1024) (k : Consts s) (c : Cursor a b u s) :
    Seg s 8 0 (fun v => At 3060 v ∧ Rest s v ∧ Ready 0 1024 v ∧ Cursor a b u v ∧
      v.getReg .x19 = s.getReg .x19 ∧
      ∃ x, Row x 1024 (v.getReg .x6).toNat v ∧ x%8=0 ∧ x+416*16 ≤ 68719476736) := by
  have ok : linearOK s configureJ := by
    simp only [configureJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let x := 4848615424 + ((s.getReg .x19).toNat / 32)*6656 + 65536*(((s.getReg .x19).toNat+64)/128) + 176
  have hi := g.idx
  let v := seq s configureJ
  have srcv : v.getReg .x10 = bv x := by
    change (s.getReg .x19 &&& signExtend12 4064) * s.getReg .x29 + s.getReg .x6 = _
    unfold HoleOffset at hole
    rw [k.x29,hole,← BitVec.add_assoc]
    exact rowSource hi
  have run := straight pc configure_code ok
  rw [show price configureJ = 8 from rfl] at run
  apply run.imp
  rintro _ ⟨pt,rfl⟩
  have tagv : v.getReg .x5 = 0 := g.tag
  refine ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨g.tag,g.trap,g.idx,rfl,rfl,rfl,dst⟩,
    ⟨c.fast,c.slow,c.used⟩,rfl,x,row_any x 1024 (s := v) tagv srcv rfl dst rfl,by unfold x;omega,by unfold x;omega⟩

/-- The height-one sibling locator stays in `x27`: derive the starts of the
height-two through height-four sibling subtrees from it. -/
def Keyed (s : MachineState) : Prop := ∃ a, a < 32 ∧ s.getReg .x27 = bv (1024+32*(a ^^^ 1))
def ReadyK (w : Nat) (s : MachineState) : Prop := Ready 0 w s ∧ Keyed s

/-- The immediate 1056 combines the scratch base 1024 and the 32-byte sibling flip.
The masked offset uses bits 5 to 8, so its high bits cannot change the base. -/
def locOne : List Instr :=
  [.SLLI .x1 .x19 4, .ANDI .x1 .x1 480, .XORI .x27 .x1 1056]

theorem locOne_ok (s : MachineState) : linearOK s locOne := by
  simp only [locOne,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp

theorem locOne_stable (s : MachineState) : Stable s (seq s locOne) :=
  ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 65536 in
theorem locOne_bits (x : Word) :
    ((x <<< (4:Nat)) &&& BitVec.ofNat 64 480) ^^^ BitVec.ofNat 64 1056 =
      BitVec.ofNat 64 1024 +
        ((((x >>> (1:Nat)) &&& BitVec.ofNat 64 15) ^^^ BitVec.ofNat 64 1) <<< (5:Nat)) := by
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases j <;> simp
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases j <;> simp

theorem locOne_ptr (s : MachineState) (_base : s.getReg .x0 = bv 0) :
    (seq s locOne).getReg .x27 = bv (1024+32*((((s.getReg .x19).toNat >>> 1) &&& 15) ^^^ 1)) := by
  change ((s.getReg .x19 <<< (4:Nat)) &&& signExtend12 480) ^^^ signExtend12 1056 = _
  rw [show signExtend12 480 = BitVec.ofNat 64 480 from rfl,
      show signExtend12 1056 = BitVec.ofNat 64 1056 from rfl]
  unfold bv
  rw [locOne_bits,shift5,BitVec.toNat_xor,BitVec.toNat_and,BitVec.toNat_ushiftRight]
  exact BitVec.ofNat_add_ofNat _ _

theorem scratchK {s : MachineState} {p a b u : Nat} (pc : At p s)
    (cov : covers p locOne = true) (base : s.getReg .x0 = bv 0) (cur : Cursor a b u s) :
    Seg s 3 0 (fun v => At (p+3) v ∧ Stable s v ∧ Cursor a b u v ∧
      ∃ c, c < 32 ∧ v.getReg .x27 = bv (1024+32*(c ^^^ 1))) := by
  apply (straight pc cov (locOne_ok s)).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,locOne_stable s,⟨cur.fast,cur.slow,cur.used⟩,((s.getReg .x19).toNat >>> 1) &&& 15,
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide),locOne_ptr s base⟩

theorem write_protectP {n : Nat} (s : MachineState) (a : Word) (v : BitVec n)
    (lo : 34359738368 ≤ a.toNat) (hi : a.toNat + 200 ≤ 18446744073709551616)
    (cap : (n+7)/8 ≤ 200) : Protect s (writeBits s a v) := by
  have aux (l : List Nat) (t : MachineState) (lim : ∀ i ∈ l, i < 200) :
      Protect t (l.foldl (fun state i => state.setByte (a + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (v.toNat / 2 ^ (8*i)))) t) := by
    induction l generalizing t with
    | nil => exact Protect.refl _
    | cons i l ih =>
      rw [List.foldl_cons]
      refine Protect.trans ?_ (ih _ (fun j h => lim j (by simp [h])))
      intro x _ hx
      have b := lim i (by simp)
      have ne : x ≠ alignToDword (a + BitVec.ofNat 64 i) := by
        intro eq
        rw [eq,align_toNat,BitVec.toNat_add,BitVec.toNat_ofNat,two_pow_64,
          Nat.mod_eq_of_lt (by omega : i < 18446744073709551616),
          Nat.mod_eq_of_lt (by omega : a.toNat + i < 18446744073709551616)] at hx
        omega
      simp [MachineState.setByte,MachineState.setMem,ne]
  exact aux _ s (fun i hi => lt_of_lt_of_le (List.mem_range.mp hi) cap)

theorem askP {s : MachineState} {p cost : Nat} (pc : At p s) (op : atWord p = some .ECALL)
    (tag : s.getReg .x5 = 0) (lo : 34359738368 ≤ (s.getReg .x12).toNat)
    (hi : (s.getReg .x12).toNat + 200 ≤ 18446744073709551616)
    (arg : ∃ q, oracleInput s = some q ∧ oracleCycles q = cost) :
    Seg s cost 1 (fun v => At (p+1) v ∧ SameRegs s v) := by
  obtain ⟨q,hq,rfl⟩ := arg
  have pos : 0 < oracleCycles q := by cases q <;> simp [oracleCycles,COMPRESSION_CYCLES,PERMUTATION_CYCLES]
  have bound : p < 22080 := by by_contra h; simp [atWord,h] at op
  have fetch := fetchO pc op
  intro enable f hf e he
  cases f with
  | zero => omega
  | succ f =>
    simp only [execute,fetch,tag,↓reduceIte,hq,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at he
    obtain ⟨v,_,z,hz,rfl⟩ := he
    obtain ⟨pp,rg⟩ := Prover.after_reply s (s.getReg .x12) q v
    refine ⟨_,f,z,⟨?_,?_,rg⟩,by omega,hz,rfl⟩
    · unfold At; rw [pp]; exact pc_next pc (by omega)
    · rcases q with _|_|_ <;> exact write_protectP _ _ _ lo hi (by decide)

/-- A compression whose output lands in the proof area. -/
theorem compressP {s : MachineState} {p x y : Nat} (pc : At p s) (op : atWord p = some .ECALL)
    (tag : s.getReg .x5 = 0) (src : s.getReg .x10 = bv x) (bytes : s.getReg .x11 = 64)
    (dst : s.getReg .x12 = bv y) (kind : s.getReg .x13 = 0)
    (xa : x%8=0) (ya : y%8=0) (xb : x+64 ≤ 68719476736)
    (ylo : 34359738368 ≤ y) (yb : y+40 ≤ 68719476736) :
    Seg s 8 1 (fun v => At (p+1) v ∧ SameRegs s v) := by
  have X : regs s .x10 = x := by
    rw [regs,src,bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]
  have Y : regs s .x12 = y := by
    rw [regs,dst,bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]
  refine askP pc op tag (by unfold regs at Y; omega) (by unfold regs at Y; omega) ?_
  exact Prover.oracle_ok (k := 0) (by rw [regs,kind];rfl) (by decide)
    (by rw [regs,bytes];rfl) (X.symm ▸ xa) (Y.symm ▸ ya) (by rw [X];exact xb) (by rw [Y];simp;omega)

/-! The level-one node above the opened leaf is never read: the record needs its sibling
and the rebuilt siblings at heights two to four, none of which contains it. Index bits one
to four select one of sixteen straight-line variants at words `21872 - 256q`; variant `q`
hashes the fifteen other pairs, the height-one sibling straight into the record. -/
def selJ : List Instr := [.ANDI .x1 .x19 30, .SLLI .x1 .x1 9, .SUB .x1 .x4 .x1]
theorem sel_code : covers 3060 selJ = true := by decide +kernel
theorem sel_jump : atWord 3063 = some (.JALR .x0 .x1 3520) := by decide +kernel

def hopJ (a b : Nat) : List Instr :=
  [.ADDI .x10 .x10 (BitVec.ofNat 12 a), .ADDI .x12 .x12 (BitVec.ofNat 12 b)]
def keyJ (q : Nat) : List Instr := [.ADDI .x27 .x0 (BitVec.ofNat 12 (1024+32*(q ^^^ 1)))]
def padJ (q : Nat) : List Instr := .ADDI .x0 .x0 0 :: keyJ q
/-- The hash of the height-one sibling writes straight into the record: source row, then
`x12 := x15+48`. -/
def sibJ (d : Nat) : List Instr :=
  [.ADDI .x10 .x10 (BitVec.ofNat 12 d), .ADDI .x12 .x15 (BitVec.ofNat 12 48)]
/-- Back to the scratch rows: next source row and its constant destination. -/
def gapJ (d c : Nat) : List Instr :=
  [.ADDI .x10 .x10 (BitVec.ofNat 12 d), .ADDI .x12 .x0 (BitVec.ofNat 12 c)]
def lenA (q : Nat) : Nat := if q/2 = 0 then 0 else 6*(q/2)-1
def rowsA (q : Nat) : List Instr := if q/2 = 0 then [] else rowsU 416 0 (2*(q/2)-1)
def sibOff (q : Nat) : Nat := if q/2 = 0 then 416*(q ^^^ 1) else 416*((q ^^^ 1)+1-2*(q/2))
def gapOff (q : Nat) : Nat := if q/2 = 7 then 0 else 416*(2*(q/2)+2-(q ^^^ 1))
def gapDst (q : Nat) : Nat := 1024+32*(2*(q/2)+2)
def rowsB (q : Nat) : List Instr := if q/2 = 7 then [] else rowsU 416 0 (13-2*(q/2))
def tailJ (q : Nat) : List Instr := if q/2 = 0 ∨ q/2 = 7 then keyJ q else padJ q
/-- Variant `q`: the rows below the pair of `q`, the sibling hashed into the record, the rows
above the pair, the locator constant. Row `q` itself is never hashed. -/
def variantJ (q : Nat) : List Instr :=
  rowsA q ++ (sibJ (sibOff q) ++ (.ECALL :: (gapJ (gapOff q) (gapDst q) ++ (rowsB q ++ tailJ q))))
def variantAt (q : Nat) := 21872 - 256*q

theorem variant_code (q : Nat) (h : q < 16) : covers (variantAt q) (variantJ q) = true := by
  interval_cases q <;> decide +kernel
theorem a_code (q : Nat) (h : q < 16) : covers (variantAt q) (rowsA q) = true := by
  interval_cases q <;> decide +kernel
theorem sib_code (q : Nat) (h : q < 16) : covers (variantAt q + lenA q) (sibJ (sibOff q)) = true := by
  interval_cases q <;> decide +kernel
theorem sib_op (q : Nat) (h : q < 16) : atWord (variantAt q + lenA q + 2) = some .ECALL := by
  interval_cases q <;> decide +kernel
theorem gap_code (q : Nat) (h : q < 16) :
    covers (variantAt q + lenA q + 3) (gapJ (gapOff q) (gapDst q)) = true := by
  interval_cases q <;> decide +kernel
theorem b_code (q : Nat) (h : q < 16) : covers (variantAt q + lenA q + 5) (rowsB q) = true := by
  interval_cases q <;> decide +kernel
theorem tail_code (q : Nat) (h : q < 16) :
    covers (variantAt q + 47 - (tailJ q).length) (tailJ q) = true := by
  interval_cases q <;> decide +kernel
/-- After the rows each variant loads the source of the height-three sibling. -/
def quadJ (q : Nat) : List Instr := [.ADDI .x10 .x0 (BitVec.ofNat 12 (1024+128*((q/4) ^^^ 1)))]
theorem quad_code (q : Nat) (h : q < 16) : covers (variantAt q + 47) (quadJ q) = true := by
  interval_cases q <;> decide +kernel

theorem xorOneQ (q : Nat) (h : q < 16) : (q%2 = 0 ∧ q ^^^ 1 = q+1) ∨ (q%2 = 1 ∧ q ^^^ 1 = q-1) := by
  interval_cases q <;> decide

theorem Seg.cast {s : MachineState} {c c' n n' : Nat} {P : MachineState → Prop}
    (h : Seg s c n P) (hc : c = c') (hn : n = n') : Seg s c' n' P := by
  subst hc hn; exact h

theorem rowsU_len0 (d n : Nat) : (rowsU d 0 n).length = 3*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rowsU,List.length_append,rowU_len (by decide),ih]; omega

/-- Index bits one to four, scaled to the 1024-byte variant pitch. -/
theorem selMask (x : Word) :
    (x &&& signExtend12 30) <<< (9:Nat) = bv (1024*(x.toNat/2%16)) := by
  have bits : (x &&& signExtend12 30) <<< (9:Nat) = ((x >>> (1:Nat)) &&& 15#64) <<< (10:Nat) := by
    rw [show signExtend12 30 = 30#64 by decide]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_ofNat]
    interval_cases j <;> simp [Nat.testBit]
  rw [bits]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_and,
    show (15#64).toNat = 2^4-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,bv,BitVec.toNat_ofNat]
  simp only [Nat.reducePow]
  omega

private theorem sel_step (s : MachineState) (q : Nat) (hq : q < 16)
    (sel : s.getReg .x1 = 92160#64 - bv (1024*q)) :
    ∃ w : Word, ordinaryStep s (.base (.JALR .x0 .x1 3520)) = some (s.setPC w) ∧
      w.toNat = 4096 + 4*variantAt q := by
  interval_cases q
  · have e : s.getReg .x1 = 92160#64 := by rw [sel]; decide
    exact ⟨91584#64,by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,e] <;> rfl,by decide⟩
  · have e : s.getReg .x1 = 91136#64 := by rw [sel]; decide
    exact ⟨90560#64,by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,e] <;> rfl,by decide⟩
  · have e : s.getReg .x1 = 90112#64 := by rw [sel]; decide
    exact ⟨89536#64,by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,e] <;> rfl,by decide⟩
  · have e : s.getReg .x1 = 89088#64 := by rw [sel]; decide
    exact ⟨88512#64,by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,e] <;> rfl,by decide⟩
  · have e : s.getReg .x1 = 88064#64 := by rw [sel]; decide
    exact ⟨87488#64,by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,e] <;> rfl,by decide⟩
  · have e : s.getReg .x1 = 87040#64 := by rw [sel]; decide
    exact ⟨86464#64,by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,e] <;> rfl,by decide⟩
  · have e : s.getReg .x1 = 86016#64 := by rw [sel]; decide
    exact ⟨85440#64,by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,e] <;> rfl,by decide⟩
  · have e : s.getReg .x1 = 84992#64 := by rw [sel]; decide
    exact ⟨84416#64,by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,e] <;> rfl,by decide⟩
  · have e : s.getReg .x1 = 83968#64 := by rw [sel]; decide
    exact ⟨83392#64,by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,e] <;> rfl,by decide⟩
  · have e : s.getReg .x1 = 82944#64 := by rw [sel]; decide
    exact ⟨82368#64,by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,e] <;> rfl,by decide⟩
  · have e : s.getReg .x1 = 81920#64 := by rw [sel]; decide
    exact ⟨81344#64,by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,e] <;> rfl,by decide⟩
  · have e : s.getReg .x1 = 80896#64 := by rw [sel]; decide
    exact ⟨80320#64,by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,e] <;> rfl,by decide⟩
  · have e : s.getReg .x1 = 79872#64 := by rw [sel]; decide
    exact ⟨79296#64,by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,e] <;> rfl,by decide⟩
  · have e : s.getReg .x1 = 78848#64 := by rw [sel]; decide
    exact ⟨78272#64,by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,e] <;> rfl,by decide⟩
  · have e : s.getReg .x1 = 77824#64 := by rw [sel]; decide
    exact ⟨77248#64,by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,e] <;> rfl,by decide⟩
  · have e : s.getReg .x1 = 76800#64 := by rw [sel]; decide
    exact ⟨76224#64,by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,e] <;> rfl,by decide⟩
/-- The indirect jump changes only `x1` and the program counter. -/
structure Sel (s v : MachineState) : Prop where
  stable : Stable s v
  mem : v.mem = s.mem
  x6 : v.getReg .x6 = s.getReg .x6
  x10 : v.getReg .x10 = s.getReg .x10
  x15 : v.getReg .x15 = s.getReg .x15
  x22 : v.getReg .x22 = s.getReg .x22
  x23 : v.getReg .x23 = s.getReg .x23
  x24 : v.getReg .x24 = s.getReg .x24

theorem selJ_ok (s : MachineState) : linearOK s selJ := by
  simp only [selJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp

/-- State after the indirect jump: the selector code followed by the new program counter. -/
theorem sel_state (s : MachineState) (x4 : s.getReg .x4 = 92160#64) :
    ∃ w : Word, ordinaryStep (seq s selJ) (.base (.JALR .x0 .x1 3520)) = some ((seq s selJ).setPC w) ∧
      At (variantAt ((s.getReg .x19).toNat/2%16)) ((seq s selJ).setPC w) ∧
      Sel s ((seq s selJ).setPC w) := by
  have hq : (s.getReg .x19).toNat/2%16 < 16 := Nat.mod_lt _ (by decide)
  have x1 : (seq s selJ).getReg .x1 = 92160#64 - bv (1024*((s.getReg .x19).toNat/2%16)) := by
    change s.getReg .x4 - ((s.getReg .x19 &&& signExtend12 30) <<< (9:Nat)) = _
    rw [x4,selMask]
  obtain ⟨w,step,hw⟩ := sel_step (seq s selJ) _ hq x1
  exact ⟨w,step,hw,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem select_run {s : MachineState} (pc : At 3060 s) (k : Consts s) :
    Seg s 4 0 (fun v => At (variantAt ((s.getReg .x19).toNat/2%16)) v ∧ Sel s v) := by
  have run := straight pc sel_code (selJ_ok s)
  rw [show price selJ = 3 from rfl] at run
  refine run.bind (a := 1) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  obtain ⟨w,step,pw,sw⟩ := sel_state s k.x4
  exact ord pt sel_jump (by simp) step rfl (by decide) ⟨pw,sw⟩

theorem hop_run {s : MachineState} {p a b x y c e f u : Nat} (pc : At p s)
    (cov : covers p (hopJ a b) = true) (ha : a < 2048) (hb : b < 2048)
    (row : Row x y c s) (cur : Cursor e f u s) :
    Seg s 2 0 (fun v => At (p+2) v ∧ Save s v ∧ Row (x+a) (y+b) c v ∧ Cursor e f u v) := by
  have ok : linearOK s (hopJ a b) := by
    simp only [hopJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have sx : s.getReg .x10 + signExtend12 (BitVec.ofNat 12 a) = bv (x+a) := by
    rw [row.source,smallOff ha]; exact BitVec.ofNat_add_ofNat _ _
  have sy : s.getReg .x12 + signExtend12 (BitVec.ofNat 12 b) = bv (y+b) := by
    rw [row.dst,smallOff hb]; exact BitVec.ofNat_add_ofNat _ _
  apply (straight pc cov ok).imp
  rintro _ ⟨pv,rfl⟩
  exact ⟨pv,⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,
    ⟨row.tag,sx,row.bytes,sy,row.kind,row.count⟩,cur.fast,cur.slow,cur.used⟩

theorem run_rows {p n x y c a b u : Nat} {s : MachineState} (cov : covers p (rowsU 416 0 n) = true)
    (pc : At p s) (cur : Cursor a b u s) (row : Row x y c s) (xa : x%8=0) (ya : y%8=0)
    (xb : x+416*n+64 ≤ 68719476736) (yb : y+32*(n+1) ≤ 8192) :
    Seg s (10*n+9) (n+1) (fun v => At (p+(3*n+2)) v ∧ Save s v ∧
      Row (x+416*n) (y+32*(n+1)) (v.getReg .x6).toNat v ∧ Cursor a b u v) := by
  have h := rebuildU (e := 0) (d := 416) (by decide) (by decide) (by decide) n cov pc cur row xa ya xb yb
  refine (h.cast (by omega) rfl).imp ?_
  rintro v ⟨pv,sv,dv,cv,xv,-⟩
  exact ⟨by rw [show p+(3*n+2) = p+(3+0)*n+(2+0) by omega]; exact pv,sv,
    row_any _ _ (sv.rest.x5.trans row.tag) xv (sv.x11.trans row.bytes) dv (sv.x13.trans row.kind),cv⟩

theorem key_value (s : MachineState) (q : Nat) (hq : q < 16) :
    s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+32*(q ^^^ 1))) = bv (1024+32*(q ^^^ 1)) := by
  have cl : q ^^^ 1 < 16 := Nat.xor_lt_two_pow (n := 4) hq (by decide)
  rw [smallOff (by omega),show s.getReg .x0 = 0#64 from rfl,BitVec.zero_add]

theorem key_run {s : MachineState} {p q a b u : Nat} (hq : q < 16) (pc : At p s)
    (cov : covers p (keyJ q) = true) (cur : Cursor a b u s) :
    Seg s 1 0 (fun v => At (p+1) v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x27 = bv (1024+32*(q ^^^ 1))) := by
  have ok : linearOK s (keyJ q) := by
    simp only [keyJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  apply (straight pc cov ok).imp
  rintro _ ⟨pv,rfl⟩
  exact ⟨pv,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨cur.fast,cur.slow,cur.used⟩,key_value s q hq⟩

theorem pad_run {s : MachineState} {p q a b u : Nat} (hq : q < 16) (pc : At p s)
    (cov : covers p (padJ q) = true) (cur : Cursor a b u s) :
    Seg s 2 0 (fun v => At (p+2) v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x27 = bv (1024+32*(q ^^^ 1))) := by
  have ok : linearOK s (padJ q) := by
    simp only [padJ,keyJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  apply (straight pc cov ok).imp
  rintro _ ⟨pv,rfl⟩
  exact ⟨pv,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨cur.fast,cur.slow,cur.used⟩,key_value _ q hq⟩

theorem sibgap_run {s : MachineState} {p a b u x y n d d' c : Nat} (pc : At p s)
    (c1 : covers p (sibJ d) = true) (op : atWord (p+2) = some .ECALL)
    (c2 : covers (p+3) (gapJ d' c) = true) (hd : d < 2048) (hd' : d' < 2048) (hc : c < 2048)
    (row : Row x y n s) (cur : Cursor a b u s) (xa : (x+d)%8=0) (xb : x+d+64 ≤ 68719476736)
    (aw : Window (a+48)) :
    Seg s 12 1 (fun v => At (p+5) v ∧ Save s v ∧ Row (x+d+d') c n v ∧ Cursor a b u v) := by
  obtain ⟨wlo,whi,wal⟩ := aw
  have ok1 : linearOK s (sibJ d) := by
    simp only [sibJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have sx : s.getReg .x10 + signExtend12 (BitVec.ofNat 12 d) = bv (x+d) := by
    rw [row.source,smallOff hd]; exact BitVec.ofNat_add_ofNat _ _
  have sy : s.getReg .x15 + signExtend12 (BitVec.ofNat 12 48) = bv (a+48) := by
    rw [cur.fast,smallOff (by decide)]; exact BitVec.ofNat_add_ofNat _ _
  have run1 := straight pc c1 ok1
  rw [show price (sibJ d) = 2 from rfl] at run1
  refine run1.bind (a := 8+2) (b := 1+0) ?_
  rintro _ ⟨pt,rfl⟩
  have pt' : At (p+2) (seq s (sibJ d)) := by simpa [sibJ] using pt
  have e10 : (seq s (sibJ d)).getReg .x10 = bv (x+d) := sx
  have e12 : (seq s (sibJ d)).getReg .x12 = bv (a+48) := sy
  refine (compressP (x := x+d) (y := a+48) pt' op row.tag e10 row.bytes e12 row.kind xa wal xb
    wlo whi).bind (a := 2) (b := 0) ?_
  rintro t ⟨pt2,g⟩
  have pt3 : At (p+3) t := pt2
  have ok2 : linearOK t (gapJ d' c) := by
    simp only [gapJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have r10 : t.getReg .x10 = bv (x+d) := (g.reg _).trans e10
  have f10 : t.getReg .x10 + signExtend12 (BitVec.ofNat 12 d') = bv (x+d+d') := by
    rw [r10,smallOff hd']; exact BitVec.ofNat_add_ofNat _ _
  have f12 : t.getReg .x0 + signExtend12 (BitVec.ofNat 12 c) = bv c := by
    rw [smallOff hc,show t.getReg .x0 = 0#64 from rfl,BitVec.zero_add]
  have run2 := straight pt3 c2 ok2
  rw [show price (gapJ d' c) = 2 from rfl] at run2
  apply run2.imp
  rintro _ ⟨pv,rfl⟩
  have sv1 : Save s (seq s (sibJ d)) :=
    ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  have sv3 : Save t (seq t (gapJ d' c)) :=
    ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  have m5 : (seq s (sibJ d)).getReg .x5 = 0 := row.tag
  have m11 : (seq s (sibJ d)).getReg .x11 = 64 := row.bytes
  have m13 : (seq s (sibJ d)).getReg .x13 = 0 := row.kind
  have m6 : (seq s (sibJ d)).getReg .x6 = bv n := row.count
  have m15 : (seq s (sibJ d)).getReg .x15 = bv a := cur.fast
  have m22 : (seq s (sibJ d)).getReg .x22 = bv b := cur.slow
  have m23 : (seq s (sibJ d)).getReg .x23 = bv u := cur.used
  exact ⟨by simpa [gapJ] using pv,(sv1.trans g.stable.save).trans sv3,
    ⟨(g.reg _).trans m5,f10,(g.reg _).trans m11,f12,(g.reg _).trans m13,(g.reg _).trans m6⟩,
    (g.reg _).trans m15,(g.reg _).trans m22,(g.reg _).trans m23⟩

/-- One variant: fifteen pair hashes around the skipped row, one of them into the record,
then the locator constant. -/
theorem variant_run {s : MachineState} {q x c a b u : Nat} (hq : q < 16) (pc : At (variantAt q) s)
    (cur : Cursor a b u s) (row : Row x 1024 c s) (al : x%8=0) (sz : x+416*16 ≤ 68719476736)
    (aw : Window (a+48)) :
    Seg s 152 15 (fun v => At (variantAt q + 47) v ∧ Save s v ∧ v.getReg .x12 = bv 1536 ∧
      Cursor a b u v ∧ v.getReg .x27 = bv (1024+32*(q ^^^ 1))) := by
  rcases (show q = 0 ∨ q = 1 ∨ q = 14 ∨ q = 15 ∨ (2 ≤ q ∧ q < 14) by omega) with
    rfl|rfl|rfl|rfl|⟨lo,hi⟩
  · have c1 : covers 21872 (sibJ 416) = true := sib_code 0 (by decide)
    have op : atWord (21872+2) = some .ECALL := sib_op 0 (by decide)
    have c2 : covers (21872+3) (gapJ 416 1088) = true := gap_code 0 (by decide)
    have c3 : covers 21877 (rowsU 416 0 13) = true := b_code 0 (by decide)
    have c4 : covers 21918 (keyJ 0) = true := tail_code 0 (by decide)
    have pc0 : At 21872 s := pc
    refine (sibgap_run pc0 c1 op c2 (by decide) (by decide) (by decide) row cur (by omega)
      (by omega) aw).bind (a := 139+1) (b := 14+0) ?_
    rintro v ⟨pv,sv,rv,cv⟩
    refine (run_rows (n := 13) c3 pv cv rv (by omega) (by decide) (by omega) (by decide)).bind
      (a := 1) (b := 0) ?_
    rintro t ⟨pt,st,rt,ct⟩
    apply (key_run (q := 0) hq (p := 21918) pt c4 ct).imp
    rintro z ⟨pz,sz',cz,kz⟩
    exact ⟨pz,(sv.trans st).trans sz'.save,sz'.x12.trans rt.dst,cz,kz⟩
  · have c1 : covers 21616 (sibJ 0) = true := sib_code 1 (by decide)
    have op : atWord (21616+2) = some .ECALL := sib_op 1 (by decide)
    have c2 : covers (21616+3) (gapJ 832 1088) = true := gap_code 1 (by decide)
    have c3 : covers 21621 (rowsU 416 0 13) = true := b_code 1 (by decide)
    have c4 : covers 21662 (keyJ 1) = true := tail_code 1 (by decide)
    have pc0 : At 21616 s := pc
    refine (sibgap_run pc0 c1 op c2 (by decide) (by decide) (by decide) row cur (by omega)
      (by omega) aw).bind (a := 139+1) (b := 14+0) ?_
    rintro v ⟨pv,sv,rv,cv⟩
    refine (run_rows (n := 13) c3 pv cv rv (by omega) (by decide) (by omega) (by decide)).bind
      (a := 1) (b := 0) ?_
    rintro t ⟨pt,st,rt,ct⟩
    apply (key_run (q := 1) hq (p := 21662) pt c4 ct).imp
    rintro z ⟨pz,sz',cz,kz⟩
    exact ⟨pz,(sv.trans st).trans sz'.save,sz'.x12.trans rt.dst,cz,kz⟩
  · have c0 : covers 18288 (rowsU 416 0 13) = true := a_code 14 (by decide)
    have c1 : covers 18329 (sibJ 832) = true := sib_code 14 (by decide)
    have op : atWord (18329+2) = some .ECALL := sib_op 14 (by decide)
    have c2 : covers (18329+3) (gapJ 0 1536) = true := gap_code 14 (by decide)
    have c4 : covers 18334 (keyJ 14) = true := tail_code 14 (by decide)
    have pc0 : At 18288 s := pc
    refine (run_rows (n := 13) c0 pc0 cur row al (by decide) (by omega) (by decide)).bind
      (a := 12+1) (b := 1+0) ?_
    rintro v ⟨pv,sv,rv,cv⟩
    refine (sibgap_run (p := 18329) pv c1 op c2 (by decide) (by decide) (by decide) rv cv (by omega)
      (by omega) aw).bind (a := 1) (b := 0) ?_
    rintro t ⟨pt,st,rt,ct⟩
    apply (key_run (q := 14) hq (p := 18334) pt c4 ct).imp
    rintro z ⟨pz,sz',cz,kz⟩
    exact ⟨pz,(sv.trans st).trans sz'.save,sz'.x12.trans rt.dst,cz,kz⟩
  · have c0 : covers 18032 (rowsU 416 0 13) = true := a_code 15 (by decide)
    have c1 : covers 18073 (sibJ 416) = true := sib_code 15 (by decide)
    have op : atWord (18073+2) = some .ECALL := sib_op 15 (by decide)
    have c2 : covers (18073+3) (gapJ 0 1536) = true := gap_code 15 (by decide)
    have c4 : covers 18078 (keyJ 15) = true := tail_code 15 (by decide)
    have pc0 : At 18032 s := pc
    refine (run_rows (n := 13) c0 pc0 cur row al (by decide) (by omega) (by decide)).bind
      (a := 12+1) (b := 1+0) ?_
    rintro v ⟨pv,sv,rv,cv⟩
    refine (sibgap_run (p := 18073) pv c1 op c2 (by decide) (by decide) (by decide) rv cv (by omega)
      (by omega) aw).bind (a := 1) (b := 0) ?_
    rintro t ⟨pt,st,rt,ct⟩
    apply (key_run (q := 15) hq (p := 18078) pt c4 ct).imp
    rintro z ⟨pz,sz',cz,kz⟩
    exact ⟨pz,(sv.trans st).trans sz'.save,sz'.x12.trans rt.dst,cz,kz⟩
  · obtain ⟨m,hm⟩ : ∃ m, m = q/2 := ⟨_,rfl⟩
    have px := xorOneQ q hq
    have hA : lenA q = 6*m-1 := by unfold lenA; rw [if_neg (by omega),hm]
    have c1 : covers (variantAt q) (rowsU 416 0 (2*m-1)) = true := by
      have h := a_code q hq
      unfold rowsA at h; rw [if_neg (by omega),← hm] at h; exact h
    have c2 := sib_code q hq
    have op := sib_op q hq
    have c3 := gap_code q hq
    have c4 : covers (variantAt q + lenA q + 5) (rowsU 416 0 (13-2*m)) = true := by
      have h := b_code q hq
      unfold rowsB at h; rw [if_neg (by omega),← hm] at h; exact h
    have c5 : covers (variantAt q + 47 - 2) (padJ q) = true := by
      have h := tail_code q hq
      unfold tailJ at h; rw [if_neg (by omega)] at h; exact h
    have so : sibOff q = 416*((q ^^^ 1)+1-2*m) := by unfold sibOff; rw [if_neg (by omega),hm]
    have go : gapOff q = 416*(2*m+2-(q ^^^ 1)) := by unfold gapOff; rw [if_neg (by omega),hm]
    have gd : gapDst q = 1024+32*(2*m+2) := by unfold gapDst; rw [hm]
    rw [so] at c2
    rw [go,gd] at c3
    have total : Seg s ((10*(2*m-1)+9)+(12+((10*(13-2*m)+9)+2))) ((2*m-1+1)+(1+((13-2*m+1)+0)))
        (fun v => At (variantAt q + 47) v ∧ Save s v ∧ v.getReg .x12 = bv 1536 ∧
          Cursor a b u v ∧ v.getReg .x27 = bv (1024+32*(q ^^^ 1))) := by
      refine (run_rows (n := 2*m-1) c1 pc cur row al (by decide) (by omega) (by omega)).bind ?_
      rintro v ⟨pv,sv,rv,cv⟩
      have pv' : At (variantAt q + lenA q) v := by
        rw [hA,show variantAt q + (6*m-1) = variantAt q + (3*(2*m-1)+2) by omega]; exact pv
      refine (sibgap_run pv' c2 op c3 (by omega) (by omega) (by omega) rv cv (by omega) (by omega)
        aw).bind ?_
      rintro t ⟨pt,st,rt,ct⟩
      have rt' : Row (x+416*(2*m+2)) (1024+32*(2*m+2)) (v.getReg .x6).toNat t := by
        have h := rt
        rwa [show x+416*(2*m-1)+416*((q ^^^ 1)+1-2*m)+416*(2*m+2-(q ^^^ 1)) = x+416*(2*m+2)
          by omega] at h
      refine (run_rows (n := 13-2*m) c4 pt ct rt' (by omega) (by omega) (by omega) (by omega)).bind ?_
      rintro w ⟨pw,sw,rw',cw⟩
      have pw' : At (variantAt q + 47 - 2) w := by
        rw [show variantAt q + 47 - 2 = variantAt q + lenA q + 5 + (3*(13-2*m)+2) by omega]
        exact pw
      apply (pad_run hq pw' c5 cw).imp
      rintro z ⟨pz,sz',cz,kz⟩
      refine ⟨?_,((sv.trans st).trans sw).trans sz'.save,?_,cz,kz⟩
      · rw [show variantAt q + 47 = variantAt q + 47 - 2 + 2 by omega]; exact pz
      · rw [sz'.x12,rw'.dst]; congr 1; omega
    exact total.cast (by omega) (by omega)

theorem quad_value (s : MachineState) (q : Nat) (hq : q < 16) :
    s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+128*((q/4) ^^^ 1))) =
      bv (1024+128*((q/4) ^^^ 1)) := by
  have cl : (q/4) ^^^ 1 < 4 := Nat.xor_lt_two_pow (n := 2) (by omega) (by decide)
  rw [smallOff (by omega),show s.getReg .x0 = 0#64 from rfl,BitVec.zero_add]

theorem quad_run {s : MachineState} {p q a b u : Nat} (hq : q < 16) (pc : At p s)
    (cov : covers p (quadJ q) = true) (cur : Cursor a b u s) :
    Seg s 1 0 (fun v => At (p+1) v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x27 = s.getReg .x27 ∧ v.getReg .x10 = bv (1024+128*((q/4) ^^^ 1))) := by
  have ok : linearOK s (quadJ q) := by
    simp only [quadJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  apply (straight pc cov ok).imp
  rintro _ ⟨pv,rfl⟩
  exact ⟨pv,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨cur.fast,cur.slow,cur.used⟩,rfl,quad_value s q hq⟩

/-- Ready at 1536 with an aligned source in `x10` (the later `SrcK 1536`). -/
def SrcQ (s : MachineState) : Prop :=
  (Ready 0 1536 s ∧ ∃ x, s.getReg .x10 = bv x ∧ x%8=0 ∧ x ≤ 8192) ∧ Keyed s

theorem first_level (q : Nat) : Piece (fun s => (WithIndex s ∧ HoleOffset s ∧ s.getReg .x12 = bv 1024 ∧ Consts s) ∧
      (s.getReg .x19).toNat/2%16 = q) (fun s => SrcQ s ∧ Consts s) 3055 (variantAt q + 48) 0 165 15 := by
  intro s a b u pc ⟨⟨g,hole,invDst,k⟩,hq⟩ cur hu aw _
  subst hq
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  have ql : (s.getReg .x19).toNat/2%16 < 16 := Nat.mod_lt _ (by decide)
  have h : Seg s 165 (0+(0+(15+0))) (fun v => At (variantAt ((s.getReg .x19).toNat/2%16) + 48) v ∧
      SrcQ v ∧ Rest s v ∧ Cursor a b u v) := by
    refine (setup_first pc g hole invDst k cur).bind (a := 4+(152+1)) (b := 0+(15+0)) ?_
    rintro v ⟨pv,rv,gv,cv,x19v,x,row,al,sz⟩
    refine (select_run pv (k.move rv)).bind (a := 152+1) (b := 15+0) ?_
    rintro w ⟨pw,sw⟩
    rw [x19v] at pw
    have roww : Row x 1024 (v.getReg .x6).toNat w :=
      ⟨sw.stable.x5.trans row.tag,sw.x10.trans row.source,sw.stable.x11.trans row.bytes,
        sw.stable.x12.trans row.dst,sw.stable.x13.trans row.kind,sw.x6.trans row.count⟩
    have cw : Cursor a b u w := ⟨sw.x15.trans cv.fast,sw.x22.trans cv.slow,sw.x23.trans cv.used⟩
    refine (variant_run ql pw cw roww al sz (aw.next 48 40 (by decide) (by decide)).front).bind
      (a := 1) (b := 0) ?_
    rintro t ⟨pt,st,dt,ct,key⟩
    have cl : ((s.getReg .x19).toNat/2%16) ^^^ 1 < 16 := Nat.xor_lt_two_pow (n := 4) ql (by decide)
    have c4 : (((s.getReg .x19).toNat/2%16)/4) ^^^ 1 < 4 :=
      Nat.xor_lt_two_pow (n := 2) (by omega) (by decide)
    apply (quad_run ql pt (quad_code _ ql) ct).imp
    rintro m ⟨pm,sm,cm,km,xm⟩
    have pm' : At (variantAt ((s.getReg .x19).toNat/2%16) + 48) m := by
      rw [show variantAt ((s.getReg .x19).toNat/2%16) + 48 =
        variantAt ((s.getReg .x19).toNat/2%16) + 47 + 1 by omega]
      exact pm
    have save : Save v m := (sw.stable.save.trans st).trans sm.save
    have keym : m.getReg .x27 = bv (1024+32*(((s.getReg .x19).toNat/2%16) ^^^ 1)) :=
      km.trans key
    have dm : m.getReg .x12 = bv 1536 := sm.x12.trans dt
    exact ⟨pm',⟨⟨gv.saved save dm,_,xm,by omega,by omega⟩,_,by omega,keym⟩,
      rv.trans save.rest,cm⟩
  have h' : Seg s 165 (0+(0+(15+0))) (fun v => At (variantAt ((s.getReg .x19).toNat/2%16) + 48) v ∧
      (SrcQ v ∧ Consts v) ∧ Rest s v ∧ Cursor a b u v) :=
    h.imp (fun v ⟨pv,rk,rv,cv⟩ => ⟨pv,⟨rk,k.move rv⟩,rv,cv⟩)
  simpa using h'

end C19B.Op
