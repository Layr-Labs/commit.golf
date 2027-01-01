import CommitGolfCandidate.C19B.OpenLower
import CommitGolfCandidate.C19B.OpenCopy

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The height-one loop hashes the height-one sibling straight into the record and the
other 14 strided pairs into consecutive scratch slots, deriving every pointer directly from `x27`. -/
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

/-- Set compression length (64) and kind (0); the variant derives row pointers from x27 directly. -/
def configureJ : List Instr := [.ADDI .x11 .x0 64, .ADDI .x13 .x0 0]
/-- The copied sibling is immediately followed by compression argument setup. -/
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
    (g : WithIndex s) (dst : s.getReg .x12 = bv 1024) (c : Cursor a b u s) :
    Seg s 2 0 (fun v => At 3057 v ∧ Rest s v ∧ Ready 0 1024 v ∧ Cursor a b u v ∧
      v.getReg .x19 = s.getReg .x19 ∧ v.getReg .x27 = s.getReg .x27) := by
  have ok : linearOK s configureJ := by
    simp only [configureJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have run := straight pc configure_code ok
  rw [show price configureJ = 2 from rfl] at run
  apply run.imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨g.tag,g.trap,g.idx,rfl,rfl,rfl,dst⟩,⟨c.fast,c.slow,c.used⟩,rfl,rfl⟩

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
  have bound : p < 38464 := by by_contra h; simp [atWord,h] at op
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

/-! Index bits zero to four select one of 32 straight-line variants at words `21760 - 256r`
(`r = 2q + p`, 256-word pitch), hashing the height-one sibling `q^1` straight into record
slot `x15 + 48`, then the other 14 pairs outside `{2m, 2m+1}` directly from `x27 = rowBase + 416*q - 32*p`. -/
def selJ : List Instr := [.ANDI .x1 .x19 31, .SLLI .x1 .x1 10, .SUB .x1 .x4 .x1]
theorem sel_code : covers 3057 selJ = true := by decide +kernel
theorem sel_jump : atWord 3060 = some (.JALR .x0 .x1 3072) := by decide +kernel

/-- Address height-1 sibling `q^1` directly from `x27` and set destination `x12 := x15 + 48`. -/
def sibJ (q p : Nat) : List Instr :=
  [.ADDI .x10 .x27 (BitVec.ofNat 12 (if q%2 = 0 then 416 + 32*p else 3680 + 32*p)),
   .ADDI .x12 .x15 (BitVec.ofNat 12 48)]
/-- Start an upward scan `k ∈ {1, 2}` rows above `q` from `x27`. -/
def startUpOff (k p y : Nat) : List Instr :=
  [.ADDI .x10 .x27 (BitVec.ofNat 12 (416*k + 32*p)), .ADDI .x12 .x0 (BitVec.ofNat 12 y)]
/-- Start a downward scan `k ∈ {1, 2}` rows below `q` from `x27`. -/
def startDownOff (k p y : Nat) : List Instr :=
  [.ADDI .x10 .x27 (BitVec.ofNat 12 (4096 - 416*k + 32*p)), .ADDI .x12 .x0 (BitVec.ofNat 12 y)]

def variantJ (r : Nat) : List Instr :=
  let q := r / 2
  let p := r % 2
  let m := q / 2
  let rest :=
    if m = 0 then startUpOff (2 - q) p 1088 ++ rowsU 416 0 13
    else if m = 7 then startDownOff (q - 13) p 1440 ++ rowsDown 13
    else startUpOff (2*m + 2 - q) p (1024 + 32*(2*m + 2)) ++
      (rowsUN 416 0 (13 - 2*m) ++
        (startDownOff (q - (2*m - 1)) p (1024 + 32*(2*m - 1)) ++ rowsDown (2*m - 1)))
  sibJ q p ++ (.ECALL :: rest)

def variantAt (r : Nat) := 21760 - 256*r

theorem variant_code (r : Nat) (h : r < 32) : covers (variantAt r) (variantJ r) = true := by
  interval_cases r <;> decide +kernel

/-- After the 15 level-one hashes each variant loads the source of the height-three sibling. -/
def quadJ (q : Nat) : List Instr := [.ADDI .x10 .x0 (BitVec.ofNat 12 (1024+128*((q/4) ^^^ 1)))]
theorem quad_code (r : Nat) (h : r < 32) : covers (variantAt r + 46) (quadJ (r/2)) = true := by
  interval_cases r <;> decide +kernel

theorem xorOneQ (q : Nat) (h : q < 16) : (q%2 = 0 ∧ q ^^^ 1 = q+1) ∨ (q%2 = 1 ∧ q ^^^ 1 = q-1) := by
  interval_cases q <;> decide

theorem Seg.cast {s : MachineState} {c c' n n' : Nat} {P : MachineState → Prop}
    (h : Seg s c n P) (hc : c = c') (hn : n = n') : Seg s c' n' P := by
  subst hc hn; exact h

theorem rowsU_len0 (d n : Nat) : (rowsU d 0 n).length = 3*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rowsU,List.length_append,rowU_len (by decide),ih]; omega

theorem rowsUN_len0 (d n : Nat) : (rowsUN d 0 n).length = 3*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rowsUN,List.length_append,rowU_len (by decide),ih]; omega

theorem rowsDown_len (n : Nat) : (rowsDown n).length = 3*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rowsDown,List.length_append,rowDown_len,ih]; omega

/-- Index bits zero to four, scaled to the 1024-byte variant pitch. -/
theorem selMask (x : Word) :
    (x &&& signExtend12 31) <<< (10:Nat) = bv (1024*(x.toNat%32)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_and,
    show (signExtend12 31).toNat = 2^5-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
    bv,BitVec.toNat_ofNat]
  simp only [Nat.reducePow]
  omega

private theorem sel_step (s : MachineState) (r : Nat) (hr : r < 32)
    (sel : s.getReg .x1 = 92160#64 - bv (1024*r)) :
    ∃ w : Word, ordinaryStep s (.base (.JALR .x0 .x1 3072)) = some (s.setPC w) ∧
      w.toNat = 4096 + 4*variantAt r := by
  have eq1 : s.getReg .x1 + signExtend12 3072 = bv (4096 + 4*variantAt r) := by
    rw [sel]; interval_cases r <;> decide
  have eq2 : (bv (4096 + 4*variantAt r) &&& (18446744073709551614#64 : Word)) = bv (4096 + 4*variantAt r) := by
    interval_cases r <;> decide
  refine ⟨bv (4096 + 4*variantAt r), ?_, by rw [bv,BitVec.toNat_ofNat,two_pow_64]; unfold variantAt; omega⟩
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,eq1]
  have e : (bv (4096 + 4*variantAt r) &&& ~~~(1#64 : Word)) = bv (4096 + 4*variantAt r) := eq2
  rw [e]
  rfl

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
  x27 : v.getReg .x27 = s.getReg .x27

theorem selJ_ok (s : MachineState) : linearOK s selJ := by
  simp only [selJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp

/-- State after the indirect jump: the selector code followed by the new program counter. -/
theorem sel_state (s : MachineState) (x4 : s.getReg .x4 = 92160#64) :
    ∃ w : Word, ordinaryStep (seq s selJ) (.base (.JALR .x0 .x1 3072)) = some ((seq s selJ).setPC w) ∧
      At (variantAt ((s.getReg .x19).toNat%32)) ((seq s selJ).setPC w) ∧
      Sel s ((seq s selJ).setPC w) := by
  have hr : (s.getReg .x19).toNat%32 < 32 := Nat.mod_lt _ (by decide)
  have x1 : (seq s selJ).getReg .x1 = 92160#64 - bv (1024*((s.getReg .x19).toNat%32)) := by
    change s.getReg .x4 - ((s.getReg .x19 &&& signExtend12 31) <<< (10:Nat)) = _
    rw [x4,selMask]
  obtain ⟨w,step,hw⟩ := sel_step (seq s selJ) _ hr x1
  exact ⟨w,step,hw,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem select_run {s : MachineState} (pc : At 3057 s) (k : Consts s) :
    Seg s 4 0 (fun v => At (variantAt ((s.getReg .x19).toNat%32)) v ∧ Sel s v) := by
  have run := straight pc sel_code (selJ_ok s)
  rw [show price selJ = 3 from rfl] at run
  refine run.bind (a := 1) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  obtain ⟨w,step,pw,sw⟩ := sel_state s k.x4
  exact ord pt sel_jump (by simp) step rfl (by decide) ⟨pw,sw⟩

theorem startUpOff_addr (x0 q k p : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hp : p < 2)
    (hbig : 32*p ≤ x0 + 416*q) :
    bv (x0 + 416*q - 32*p) + signExtend12 (BitVec.ofNat 12 (416*k + 32*p)) = bv (x0 + 416*(q + k)) := by
  rw [smallOff (by omega)]; unfold bv; rw [BitVec.ofNat_add_ofNat]
  congr 1; omega

theorem startDownOff_addr (x0 q k p : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hp : p < 2)
    (hq : k ≤ q) (hbig : 32*p ≤ x0 + 416*q) :
    bv (x0 + 416*q - 32*p) + signExtend12 (BitVec.ofNat 12 (4096 - 416*k + 32*p)) = bv (x0 + 416*(q - k)) := by
  have he : signExtend12 (BitVec.ofNat 12 (4096 - 416*k + 32*p)) = BitVec.ofNat 64 (2^64 - (416*k - 32*p)) := by
    interval_cases k <;> interval_cases p <;> decide
  rw [he,sub_bv (x0 + 416*q - 32*p) (416*k - 32*p) (by omega) (by omega)]
  congr 1; omega

theorem sib_addr (x0 q p : Nat) (hq : q < 16) (hp : p < 2) (hbig : 32*p ≤ x0 + 416*q) :
    bv (x0 + 416*q - 32*p) + signExtend12 (BitVec.ofNat 12 (if q%2 = 0 then 416 + 32*p else 3680 + 32*p)) =
      bv (x0 + 416*(q ^^^ 1)) := by
  rcases xorOneQ q hq with ⟨he,hx⟩|⟨ho,hx⟩
  · rw [if_pos he,hx]
    simpa using startUpOff_addr x0 q 1 p (by decide) (by decide) hp hbig
  · rw [if_neg (by omega),hx]
    simpa using startDownOff_addr x0 q 1 p (by decide) (by decide) hp (by omega) hbig

theorem sib_run {s : MachineState} {pc0 x0 q p a b u : Nat} (pc : At pc0 s)
    (c1 : covers pc0 (sibJ q p) = true) (op : atWord (pc0+2) = some .ECALL)
    (hq : q < 16) (hp : p < 2) (hbig : 32*p ≤ x0 + 416*q)
    (tag : s.getReg .x5 = 0) (bytes : s.getReg .x11 = 64) (kind : s.getReg .x13 = 0)
    (k27 : s.getReg .x27 = bv (x0 + 416*q - 32*p)) (cur : Cursor a b u s)
    (al : x0%8=0) (sz : x0+416*16 ≤ 68719476736) (aw : Window (a+48)) :
    Seg s 10 1 (fun v => At (pc0+3) v ∧ Save s v ∧ Cursor a b u v ∧ v.getReg .x27 = s.getReg .x27) := by
  obtain ⟨wlo,whi,wal⟩ := aw
  have ok1 : linearOK s (sibJ q p) := by
    simp only [sibJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have sx : s.getReg .x27 + signExtend12 (BitVec.ofNat 12 (if q%2 = 0 then 416 + 32*p else 3680 + 32*p)) =
      bv (x0 + 416*(q ^^^ 1)) := by
    rw [k27]; exact sib_addr x0 q p hq hp hbig
  have sy : s.getReg .x15 + signExtend12 (BitVec.ofNat 12 48) = bv (a+48) := by
    rw [cur.fast,smallOff (by decide)]; exact BitVec.ofNat_add_ofNat _ _
  have cl : q ^^^ 1 < 16 := Nat.xor_lt_two_pow (n := 4) hq (by decide)
  have run1 := straight pc c1 ok1
  rw [show price (sibJ q p) = 2 from rfl] at run1
  refine run1.bind (a := 8) (b := 1) ?_
  rintro _ ⟨pt,rfl⟩
  have pt' : At (pc0+2) (seq s (sibJ q p)) := by simpa [sibJ] using pt
  have e10 : (seq s (sibJ q p)).getReg .x10 = bv (x0 + 416*(q ^^^ 1)) := sx
  have e12 : (seq s (sibJ q p)).getReg .x12 = bv (a+48) := sy
  apply (compressP (x := x0 + 416*(q ^^^ 1)) (y := a+48) pt' op tag e10 bytes e12 kind
    (by omega) wal (by omega) wlo whi).imp
  rintro t ⟨pt2,g⟩
  have sv1 : Save s (seq s (sibJ q p)) :=
    ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  exact ⟨pt2,sv1.trans g.stable.save,
    ⟨(g.reg _).trans cur.fast,(g.reg _).trans cur.slow,(g.reg _).trans cur.used⟩,
    g.reg .x27⟩

theorem startUpOff_run {s : MachineState} {pc0 x0 q k p y a b u : Nat} (pc : At pc0 s)
    (cov : covers pc0 (startUpOff k p y) = true) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hp : p < 2)
    (hy : y < 2048) (hbig : 32*p ≤ x0 + 416*q)
    (tag : s.getReg .x5 = 0) (bytes : s.getReg .x11 = 64) (kind : s.getReg .x13 = 0)
    (k27 : s.getReg .x27 = bv (x0 + 416*q - 32*p)) (cur : Cursor a b u s) :
    Seg s 2 0 (fun v => At (pc0+2) v ∧ Save s v ∧
      Row (x0 + 416*(q+k)) y (v.getReg .x6).toNat v ∧ Cursor a b u v ∧ v.getReg .x27 = s.getReg .x27) := by
  have ok : linearOK s (startUpOff k p y) := by
    simp only [startUpOff,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have sx : s.getReg .x27 + signExtend12 (BitVec.ofNat 12 (416*k + 32*p)) = bv (x0 + 416*(q+k)) := by
    rw [k27]; exact startUpOff_addr x0 q k p hk1 hk2 hp hbig
  have sy : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 y) = bv y := by
    rw [smallOff hy,show s.getReg .x0 = 0#64 from rfl,BitVec.zero_add]
  apply (straight pc cov ok).imp
  rintro _ ⟨pv,rfl⟩
  exact ⟨pv,⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,
    row_any _ _ tag sx bytes sy kind,⟨cur.fast,cur.slow,cur.used⟩,rfl⟩

theorem startDownOff_run {s : MachineState} {pc0 x0 q k p y a b u : Nat} (pc : At pc0 s)
    (cov : covers pc0 (startDownOff k p y) = true) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hp : p < 2)
    (hq : k ≤ q) (hy : y < 2048) (hbig : 32*p ≤ x0 + 416*q)
    (tag : s.getReg .x5 = 0) (bytes : s.getReg .x11 = 64) (kind : s.getReg .x13 = 0)
    (k27 : s.getReg .x27 = bv (x0 + 416*q - 32*p)) (cur : Cursor a b u s) :
    Seg s 2 0 (fun v => At (pc0+2) v ∧ Save s v ∧
      Row (x0 + 416*(q-k)) y (v.getReg .x6).toNat v ∧ Cursor a b u v ∧ v.getReg .x27 = s.getReg .x27) := by
  have ok : linearOK s (startDownOff k p y) := by
    simp only [startDownOff,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have sx : s.getReg .x27 + signExtend12 (BitVec.ofNat 12 (4096 - 416*k + 32*p)) = bv (x0 + 416*(q-k)) := by
    rw [k27]; exact startDownOff_addr x0 q k p hk1 hk2 hp hq hbig
  have sy : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 y) = bv y := by
    rw [smallOff hy,show s.getReg .x0 = 0#64 from rfl,BitVec.zero_add]
  apply (straight pc cov ok).imp
  rintro _ ⟨pv,rfl⟩
  exact ⟨pv,⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,
    row_any _ _ tag sx bytes sy kind,⟨cur.fast,cur.slow,cur.used⟩,rfl⟩

theorem run_rows {p n x y c a b u : Nat} {s : MachineState} (cov : covers p (rowsU 416 0 n) = true)
    (pc : At p s) (cur : Cursor a b u s) (row : Row x y c s) (xa : x%8=0) (ya : y%8=0)
    (xb : x+416*n+64 ≤ 68719476736) (yb : y+32*(n+1) ≤ 8192) :
    Seg s (10*n+9) (n+1) (fun v => At (p+(3*n+2)) v ∧ Save s v ∧
      Row (x+416*n) (y+32*(n+1)) (v.getReg .x6).toNat v ∧ Cursor a b u v ∧ v.getReg .x27 = s.getReg .x27) := by
  have h := rebuildU (e := 0) (d := 416) (by decide) (by decide) (by decide) n cov pc cur row xa ya xb yb
  refine (h.cast (by omega) rfl).imp ?_
  rintro v ⟨pv,sv,dv,cv,xv,kv⟩
  exact ⟨by rw [show p+(3*n+2) = p+(3+0)*n+(2+0) by omega]; exact pv,sv,
    row_any _ _ (sv.rest.x5.trans row.tag) xv (sv.x11.trans row.bytes) dv (sv.x13.trans row.kind),cv,kv⟩

theorem run_rowsUN {p n x y c a b u : Nat} {s : MachineState} (cov : covers p (rowsUN 416 0 n) = true)
    (pc : At p s) (cur : Cursor a b u s) (row : Row x y c s) (xa : x%8=0) (ya : y%8=0)
    (xb : x+416*n+64 ≤ 68719476736) (yb : y+32*(n+1) ≤ 8192) :
    Seg s (10*n+8) (n+1) (fun v => At (p+(3*n+1)) v ∧ Save s v ∧
      Cursor a b u v ∧ v.getReg .x27 = s.getReg .x27) := by
  have h := rebuildUN (e := 0) (d := 416) (by decide) (by decide) (by decide) n cov pc cur row xa ya xb yb
  refine (h.cast (by omega) rfl).imp ?_
  rintro v ⟨pv,sv,cv,-,kv⟩
  exact ⟨by rw [show p+(3*n+1) = p+(3+0)*n+(1+0) by omega]; exact pv,sv,cv,kv⟩

/-- One variant: hash sibling `q^1` directly into `x15 + 48`, then the other 14 pairs
outside `{2m, 2m+1}` walking outward from `x27 = x0 + 416*q - 32*p`. -/
theorem variant_run {s : MachineState} {r x0 a b u : Nat} (hr : r < 32) (pc : At (variantAt r) s)
    (cur : Cursor a b u s) (tag : s.getReg .x5 = 0) (bytes : s.getReg .x11 = 64) (kind : s.getReg .x13 = 0)
    (k27 : s.getReg .x27 = bv (x0 + 416*(r/2) - 32*(r%2)))
    (al : x0%8=0) (lo0 : 32 ≤ x0) (sz : x0+416*16 ≤ 68719476736) (aw : Window (a+48)) :
    Seg s 151 15 (fun v => At (variantAt r + 46) v ∧ Save s v ∧ v.getReg .x12 = bv 1536 ∧
      Cursor a b u v) := by
  have code := variant_code r hr
  set q := r / 2
  set p := r % 2
  set m := q / 2
  have hp : p < 2 := Nat.mod_lt _ (by decide)
  have hq : q < 16 := by omega
  have hm : m < 8 := by omega
  unfold variantJ at code
  simp only [show r/2 = q from rfl, show r%2 = p from rfl, show q/2 = m from rfl,
    covers_append, show (sibJ q p).length = 2 from rfl, covers, Bool.and_eq_true, decide_eq_true_eq] at code
  obtain ⟨csib, op, crest⟩ := code
  have rw1 : (151:Nat) = 10 + 141 := rfl
  have rw2 : (15:Nat) = 1 + 14 := rfl
  rw [rw1, rw2]
  refine (sib_run (x0 := x0) (q := q) (p := p) pc csib op hq hp (by omega) tag bytes kind k27 cur al sz aw).bind ?_
  rintro u1 ⟨pu1,su1,cu1,ku1⟩
  have tag1 : u1.getReg .x5 = 0 := su1.rest.x5.trans tag
  have bytes1 : u1.getReg .x11 = 64 := su1.x11.trans bytes
  have kind1 : u1.getReg .x13 = 0 := su1.x13.trans kind
  have k271 : u1.getReg .x27 = bv (x0 + 416*q - 32*p) := ku1.trans k27
  have pu1' : At (variantAt r + 2 + 1) u1 := pu1
  rcases (show m = 0 ∨ m = 7 ∨ (0 < m ∧ m < 7) by omega) with eq0|eq7|⟨lo,hi⟩
  · simp only [eq0, ↓reduceIte, covers_append, show (startUpOff (2 - q) p 1088).length = 2 from rfl] at crest
    obtain ⟨c1,c2⟩ := crest
    rw [show (141:Nat) = 2 + 139 by rfl, show (14:Nat) = 0 + 14 by rfl]
    refine (startUpOff_run (x0 := x0) (q := q) (k := 2 - q) pu1' c1 (by omega) (by omega) hp
      (by decide) (by omega) tag1 bytes1 kind1 k271 cu1).bind ?_
    rintro v ⟨pv,sv,rv,cv,-⟩
    have rv' : Row (x0 + 416*2) 1088 (v.getReg .x6).toNat v := by
      rwa [show q + (2 - q) = 2 by omega] at rv
    apply (run_rows (n := 13) c2 pv cv rv' (by omega) (by decide) (by omega) (by decide)).imp
    rintro t ⟨pt,st,rt,ct,-⟩
    refine ⟨by rw [show variantAt r + 46 = variantAt r + 2 + 1 + 2 + (3*13+2) by omega]; exact pt,
      su1.trans (sv.trans st), rt.dst, ct⟩
  · simp only [eq7, show ¬(7 = 0) by decide, ↓reduceIte, covers_append,
      show (startDownOff (q - 13) p 1440).length = 2 from rfl] at crest
    obtain ⟨c1,c2⟩ := crest
    rw [show (141:Nat) = 2 + 139 by rfl, show (14:Nat) = 0 + 14 by rfl]
    refine (startDownOff_run (x0 := x0) (q := q) (k := q - 13) pu1' c1 (by omega) (by omega) hp
      (by omega) (by decide) (by omega) tag1 bytes1 kind1 k271 cu1).bind ?_
    rintro v ⟨pv,sv,rv,cv,-⟩
    have rv' : Row (x0 + 416*13) 1440 (v.getReg .x6).toNat v := by
      rwa [show q - (q - 13) = 13 by omega] at rv
    apply (rebuildDown 13 c2 pv cv rv' (by omega) (by decide) (by omega) (by decide) (by omega) (by decide)).imp
    rintro t ⟨pt,st,dt,ct,-⟩
    refine ⟨by rw [show variantAt r + 46 = variantAt r + 2 + 1 + 2 + (3*13+2) by omega]; exact pt,
      su1.trans (sv.trans st), dt, ct⟩
  · simp only [show ¬(m = 0) by omega, show ¬(m = 7) by omega, ↓reduceIte,
      covers_append, rowsUN_len0, show (startUpOff _ p _).length = 2 from rfl,
      show (startDownOff _ p _).length = 2 from rfl] at crest
    obtain ⟨c1,c2,c3,c4⟩ := crest
    have total : Seg u1 (2 + ((10*(13-2*m)+8) + (2 + (10*(2*m-1)+9)))) (0 + ((13-2*m+1) + (0 + (2*m-1+1))))
        (fun v => At (variantAt r + 46) v ∧ Save s v ∧ v.getReg .x12 = bv 1536 ∧ Cursor a b u v) := by
      refine (startUpOff_run (x0 := x0) (q := q) (k := 2*m + 2 - q) pu1' c1 (by omega) (by omega) hp
        (by omega) (by omega) tag1 bytes1 kind1 k271 cu1).bind ?_
      rintro v ⟨pv,sv,rv,cv,kv⟩
      have rv' : Row (x0 + 416*(2*m+2)) (1024+32*(2*m+2)) (v.getReg .x6).toNat v := by
        rwa [show q + (2*m + 2 - q) = 2*m + 2 by omega] at rv
      refine (run_rowsUN (n := 13-2*m) c2 pv cv rv' (by omega) (by omega) (by omega) (by omega)).bind ?_
      rintro t ⟨pt,st,ct,kt⟩
      have svt := sv.trans st
      refine (startDownOff_run (x0 := x0) (q := q) (k := q - (2*m - 1)) pt c3 (by omega) (by omega) hp
        (by omega) (by omega) (by omega)
        (svt.rest.x5.trans tag1) (svt.x11.trans bytes1) (svt.x13.trans kind1)
        ((kt.trans kv).trans k271) ct).bind ?_
      rintro w ⟨pw,sw,rw',cw,-⟩
      have rw'' : Row (x0 + 416*(2*m-1)) (1024+32*(2*m-1)) (w.getReg .x6).toNat w := by
        rwa [show q - (q - (2*m - 1)) = 2*m - 1 by omega] at rw'
      apply (rebuildDown (2*m-1) c4 pw cw rw'' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).imp
      rintro z ⟨pz,sz',dz,cz,-⟩
      refine ⟨?_,su1.trans ((svt.trans sw).trans sz'),dz,cz⟩
      rw [show variantAt r + 46 = variantAt r + 2 + 1 + 2 + (3*(13-2*m)+1) + 2 + (3*(2*m-1)+2) by omega]
      exact pz
    exact total.cast (by omega) (by omega)

theorem quad_value (s : MachineState) (q : Nat) (hq : q < 16) :
    s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+128*((q/4) ^^^ 1))) =
      bv (1024+128*((q/4) ^^^ 1)) := by
  have cl : (q/4) ^^^ 1 < 4 := Nat.xor_lt_two_pow (n := 2) (by omega) (by decide)
  rw [smallOff (by omega),show s.getReg .x0 = 0#64 from rfl,BitVec.zero_add]

theorem quad_run {s : MachineState} {p q a b u : Nat} (hq : q < 16) (pc : At p s)
    (cov : covers p (quadJ q) = true) (cur : Cursor a b u s) :
    Seg s 1 0 (fun v => At (p+1) v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x10 = bv (1024+128*((q/4) ^^^ 1))) := by
  have ok : linearOK s (quadJ q) := by
    simp only [quadJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  apply (straight pc cov ok).imp
  rintro _ ⟨pv,rfl⟩
  exact ⟨pv,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨cur.fast,cur.slow,cur.used⟩,quad_value s q hq⟩

/-- Ready at 1536 with an aligned source in `x10` (no `x27` key needed). -/
def SrcQ' (s : MachineState) : Prop :=
  Ready 0 1536 s ∧ ∃ x, s.getReg .x10 = bv x ∧ x%8=0 ∧ x ≤ 8192

theorem first_level (r : Nat) : Piece (fun s => (WithIndex s ∧
      s.getReg .x27 = bv (4848615424 + (s.getReg .x19).toNat / 2 * 416 +
        65536*(((s.getReg .x19).toNat+64)/128) + 176 - 32*((s.getReg .x19).toNat%2)) ∧
      s.getReg .x12 = bv 1024 ∧ Consts s) ∧
      (s.getReg .x19).toNat%32 = r) (fun s => SrcQ' s ∧ Consts s) 3055 (variantAt r + 47) 0 158 15 := by
  intro s a b u pc ⟨⟨g,k27,invDst,k⟩,hr⟩ cur hu aw _
  subst hr
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  set i := (s.getReg .x19).toNat
  have hi : i < 16777216 := g.idx
  have rl : i%32 < 32 := Nat.mod_lt _ (by decide)
  have ql : (i%32)/2 < 16 := by omega
  let x0 := 4848615424 + (i / 32)*6656 + 65536*((i+64)/128) + 176
  have xeq : 4848615424 + i / 2 * 416 + 65536*((i+64)/128) + 176 - 32*(i%2) =
      x0 + 416*((i%32)/2) - 32*((i%32)%2) := by unfold x0; omega
  have h : Seg s 158 (0+(0+(15+0))) (fun v => At (variantAt (i%32) + 47) v ∧
      SrcQ' v ∧ Rest s v ∧ Cursor a b u v) := by
    refine (setup_first pc g invDst cur).bind (a := 4+(151+1)) (b := 0+(15+0)) ?_
    rintro v ⟨pv,rv,gv,cv,x19v,x27v⟩
    refine (select_run pv (k.move rv)).bind (a := 151+1) (b := 15+0) ?_
    rintro w ⟨pw,sw⟩
    rw [x19v] at pw
    have cw : Cursor a b u w := ⟨sw.x15.trans cv.fast,sw.x22.trans cv.slow,sw.x23.trans cv.used⟩
    have k27w : w.getReg .x27 = bv (x0 + 416*((i%32)/2) - 32*((i%32)%2)) :=
      sw.x27.trans (x27v.trans (k27.trans (congrArg bv xeq)))
    refine (variant_run rl pw cw (sw.stable.x5.trans gv.tag) (sw.stable.x11.trans gv.bytes)
      (sw.stable.x13.trans gv.kind) k27w (by unfold x0; omega) (by unfold x0; omega)
      (by unfold x0; omega) (aw.next 48 40 (by decide) (by decide)).front).bind
      (a := 1) (b := 0) ?_
    rintro t ⟨pt,st,dt,ct⟩
    have c4 : (((i%32)/2)/4) ^^^ 1 < 4 := Nat.xor_lt_two_pow (n := 2) (by omega) (by decide)
    apply (quad_run ql pt (quad_code _ rl) ct).imp
    rintro m ⟨pm,sm,cm,xm⟩
    have pm' : At (variantAt (i%32) + 47) m := by
      rw [show variantAt (i%32) + 47 = variantAt (i%32) + 46 + 1 by omega]
      exact pm
    have save : Save v m := (sw.stable.save.trans st).trans sm.save
    have dm : m.getReg .x12 = bv 1536 := sm.x12.trans dt
    exact ⟨pm',⟨gv.saved save dm,_,xm,by omega,by omega⟩,rv.trans save.rest,cm⟩
  have h' : Seg s 158 (0+(0+(15+0))) (fun v => At (variantAt (i%32) + 47) v ∧
      (SrcQ' v ∧ Consts v) ∧ Rest s v ∧ Cursor a b u v) :=
    h.imp (fun v ⟨pv,rk,rv,cv⟩ => ⟨pv,⟨rk,k.move rv⟩,rv,cv⟩)
  simpa using h'

end C19B.Op
