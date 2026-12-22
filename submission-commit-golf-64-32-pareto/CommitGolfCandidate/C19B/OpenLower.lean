import CommitGolfCandidate.C19B.OpenUnroll

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The local path. The sibling index is bounded by its five-bit mask.
For resource safety we need no constraint on the bytes being packed. -/
def scratchAt (i : BitVec 6) (m : Nat) : List Instr :=
  [.SRLI .x1 .x19 i,.ANDI .x1 .x1 (BitVec.ofNat 12 m),.XORI .x1 .x1 1,
   .SLLI .x1 .x1 5,.ADD .x27 .x26 .x1]

theorem scratch {s : MachineState} {p x m a b u : Nat} {i : BitVec 6}
    (pc : At p s) (cov : covers p (scratchAt i m) = true)
    (mask : m < 32) (base : s.getReg .x26 = bv x) (sz : x ≤ 8192) (al : x%8=0)
    (cur : Cursor a b u s) :
    Seg s 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ Cursor a b u v ∧
      ∃ y, v.getReg .x27 = bv y ∧ Readable y) := by
  have ok : linearOK s (scratchAt i m) := by
    simp only [scratchAt,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let z := ((s.getReg .x19 >>> i.toNat) &&& signExtend12 (BitVec.ofNat 12 m)) ^^^ signExtend12 1
  have bound : z.toNat < 33554432 := by
    unfold z;rw [BitVec.toNat_xor,BitVec.toNat_and,smallOff (by omega),bv,BitVec.toNat_ofNat,two_pow_64]
    exact Nat.xor_lt_two_pow (n := 25) (Nat.and_le_right.trans_lt (by omega)) (by decide)
  obtain ⟨t,e,r⟩ := ix32 base bound (by omega) al
  apply (straight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨cur.fast,cur.slow,cur.used⟩,t,e,r⟩

/-! Shift-and-mask locators. For a rebuilt level at height `h` with `2^k` nodes
(`h + k = 6`) the sibling's offset `32·(((idx >> h) & (2^k−1)) ^ 1)` is
`((idx << (5−h)) & ((2^k−1)·32)) ^ 32`; at height 5 the shift vanishes. -/
structure LocCode (code : List Instr) (i : BitVec 6) (m : Nat) : Prop where
  ok : ∀ s, linearOK s code
  stable : ∀ s, Stable s (seq s code)
  mem : ∀ s, (seq s code).mem = s.mem
  x15 : ∀ s, (seq s code).getReg .x15 = s.getReg .x15
  x22 : ∀ s, (seq s code).getReg .x22 = s.getReg .x22
  x23 : ∀ s, (seq s code).getReg .x23 = s.getReg .x23
  x24 : ∀ s, (seq s code).getReg .x24 = s.getReg .x24
  ptr : ∀ s : MachineState, (seq s code).getReg .x27 = s.getReg .x26 +
    ((((s.getReg .x19 >>> i.toNat) &&& signExtend12 (BitVec.ofNat 12 m)) ^^^ signExtend12 1) <<< (5:Nat))

def locH (sh : BitVec 6) (mm : Nat) : List Instr :=
  [.SLLI .x1 .x19 sh, .ANDI .x1 .x1 (BitVec.ofNat 12 mm), .XORI .x1 .x1 32, .ADD .x27 .x26 .x1]
def loc5 : List Instr := [.ANDI .x1 .x19 32, .XORI .x1 .x1 32, .ADD .x27 .x26 .x1]

section bits
set_option maxRecDepth 65536
private theorem se (n : Nat) (h : n < 2048) : signExtend12 (BitVec.ofNat 12 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [smallOff h]

theorem bits1 (x : Word) : ((x <<< (4:Nat)) &&& BitVec.ofNat 64 992) ^^^ BitVec.ofNat 64 32 =
    (((x >>> (1:Nat)) &&& BitVec.ofNat 64 31) ^^^ BitVec.ofNat 64 1) <<< (5 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases j <;> simp
theorem bits2 (x : Word) : ((x <<< (3:Nat)) &&& BitVec.ofNat 64 480) ^^^ BitVec.ofNat 64 32 =
    (((x >>> (2:Nat)) &&& BitVec.ofNat 64 15) ^^^ BitVec.ofNat 64 1) <<< (5 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases j <;> simp
theorem bits3 (x : Word) : ((x <<< (2:Nat)) &&& BitVec.ofNat 64 224) ^^^ BitVec.ofNat 64 32 =
    (((x >>> (3:Nat)) &&& BitVec.ofNat 64 7) ^^^ BitVec.ofNat 64 1) <<< (5 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases j <;> simp
theorem bits4 (x : Word) : ((x <<< (1:Nat)) &&& BitVec.ofNat 64 96) ^^^ BitVec.ofNat 64 32 =
    (((x >>> (4:Nat)) &&& BitVec.ofNat 64 3) ^^^ BitVec.ofNat 64 1) <<< (5 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases j <;> simp
theorem bits5 (x : Word) : (x &&& BitVec.ofNat 64 32) ^^^ BitVec.ofNat 64 32 =
    (((x >>> (5:Nat)) &&& BitVec.ofNat 64 1) ^^^ BitVec.ofNat 64 1) <<< (5 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases j <;> simp
end bits

theorem locH_code {sh : BitVec 6} {mm : Nat} {i : BitVec 6} {m : Nat}
    (hm : mm < 2048) (hm' : m < 2048)
    (bits : ∀ x : Word, ((x <<< sh.toNat) &&& BitVec.ofNat 64 mm) ^^^ BitVec.ofNat 64 32 =
      (((x >>> i.toNat) &&& BitVec.ofNat 64 m) ^^^ BitVec.ofNat 64 1) <<< (5 : Nat)) :
    LocCode (locH sh mm) i m := by
  refine ⟨fun s => ?_,fun s => ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun s => ?_⟩
  · simp only [locH,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  · change s.getReg .x26 + (((s.getReg .x19 <<< sh.toNat) &&& signExtend12 (BitVec.ofNat 12 mm)) ^^^
      signExtend12 32) = _
    rw [se mm hm,se m hm',show signExtend12 32 = BitVec.ofNat 64 32 from rfl,
      show signExtend12 1 = BitVec.ofNat 64 1 from rfl,bits]

theorem loc1c : LocCode (locH 4 992) 1 31 := locH_code (by decide) (by decide) bits1
theorem loc2c : LocCode (locH 3 480) 2 15 := locH_code (by decide) (by decide) bits2
theorem loc3c : LocCode (locH 2 224) 3 7 := locH_code (by decide) (by decide) bits3
theorem loc4c : LocCode (locH 1 96) 4 3 := locH_code (by decide) (by decide) bits4
theorem loc5c : LocCode loc5 5 1 := by
  refine ⟨fun s => ?_,fun s => ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun s => ?_⟩
  · simp only [loc5,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  · change s.getReg .x26 + ((s.getReg .x19 &&& signExtend12 32) ^^^ signExtend12 32) = _
    rw [se 1 (by decide),show signExtend12 32 = BitVec.ofNat 64 32 from rfl,
      show signExtend12 1 = BitVec.ofNat 64 1 from rfl,bits5]
    rfl

theorem scratchL {s : MachineState} {p x m a b u L : Nat} {i : BitVec 6} {code : List Instr}
    (lc : LocCode code i m) (ln : code.length = L) (pr : price code = L)
    (pc : At p s) (cov : covers p code = true)
    (mask : m < 32) (base : s.getReg .x26 = bv x) (sz : x ≤ 8192) (al : x%8=0)
    (cur : Cursor a b u s) :
    Seg s L 0 (fun v => At (p+L) v ∧ Stable s v ∧ Cursor a b u v ∧
      ∃ y, v.getReg .x27 = bv y ∧ Readable y) := by
  let z := ((s.getReg .x19 >>> i.toNat) &&& signExtend12 (BitVec.ofNat 12 m)) ^^^ signExtend12 1
  have bound : z.toNat < 33554432 := by
    unfold z;rw [BitVec.toNat_xor,BitVec.toNat_and,smallOff (by omega),bv,BitVec.toNat_ofNat,two_pow_64]
    exact Nat.xor_lt_two_pow (n := 25) (Nat.and_le_right.trans_lt (by omega)) (by decide)
  obtain ⟨t,e,r⟩ := ix32 base bound (by omega) al
  have run := straight pc cov (lc.ok s)
  rw [pr] at run
  apply run.imp
  rintro _ ⟨pt,rfl⟩
  rw [ln] at pt
  exact ⟨pt,lc.stable s,⟨(lc.x15 s).trans cur.fast,(lc.x22 s).trans cur.slow,(lc.x23 s).trans cur.used⟩,
    t,(lc.ptr s).trans e,r⟩

/-! Locators relative to a later level's base. When all rows of two levels are built
first, `x26` holds the upper level's base `x + d`; the lower level's sibling is
`x + 32·j`, and `−d` folds into the `xori` constant because its bits are disjoint from
the masked index bits. Locators also keep `x2`, which carries a paired field's count. -/
structure LocOff (code : List Instr) (i : BitVec 6) (m d : Nat) : Prop where
  ok : ∀ s, linearOK s code
  stable : ∀ s, Stable s (seq s code)
  mem : ∀ s, (seq s code).mem = s.mem
  x2 : ∀ s, (seq s code).getReg .x2 = s.getReg .x2
  x15 : ∀ s, (seq s code).getReg .x15 = s.getReg .x15
  x22 : ∀ s, (seq s code).getReg .x22 = s.getReg .x22
  x23 : ∀ s, (seq s code).getReg .x23 = s.getReg .x23
  x24 : ∀ s, (seq s code).getReg .x24 = s.getReg .x24
  ptr : ∀ (s : MachineState) (x : Nat), s.getReg .x26 = bv (x+d) → (seq s code).getReg .x27 = bv x +
    ((((s.getReg .x19 >>> i.toNat) &&& signExtend12 (BitVec.ofNat 12 m)) ^^^ signExtend12 1) <<< (5:Nat))

theorem LocCode.off {code : List Instr} {i : BitVec 6} {m : Nat} (lc : LocCode code i m)
    (x2 : ∀ s, (seq s code).getReg .x2 = s.getReg .x2) : LocOff code i m 0 :=
  ⟨lc.ok,lc.stable,lc.mem,x2,lc.x15,lc.x22,lc.x23,lc.x24,fun s x h => by rw [lc.ptr s,h,Nat.add_zero]⟩

def locX (sh : BitVec 6) (mm c : Nat) : List Instr :=
  [.SLLI .x1 .x19 sh, .ANDI .x1 .x1 (BitVec.ofNat 12 mm), .XORI .x1 .x1 (BitVec.ofNat 12 c), .ADD .x27 .x26 .x1]

section bits
set_option maxRecDepth 65536
theorem offbits2 (x : Word) :
    ((x <<< (3:Nat)) &&& BitVec.ofNat 64 480) ^^^ BitVec.ofNat 64 (2^64-480) =
      BitVec.ofNat 64 (2^64-512) + ((((x >>> (2:Nat)) &&& BitVec.ofNat 64 15) ^^^ BitVec.ofNat 64 1) <<< (5 : Nat)) := by
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases j <;> simp
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases j <;> simp
theorem offbits4 (x : Word) :
    ((x <<< (1:Nat)) &&& BitVec.ofNat 64 96) ^^^ BitVec.ofNat 64 (2^64-96) =
      BitVec.ofNat 64 (2^64-128) + ((((x >>> (4:Nat)) &&& BitVec.ofNat 64 3) ^^^ BitVec.ofNat 64 1) <<< (5 : Nat)) := by
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases j <;> simp
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases j <;> simp
end bits

theorem back_off (x d : Nat) (h : d ≤ 2^64) :
    bv (x+d) + BitVec.ofNat 64 (2^64-d) = bv x := by
  apply BitVec.eq_of_toNat_eq
  simp only [bv,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem locX_code {sh : BitVec 6} {mm c : Nat} {i : BitVec 6} {m d : Nat}
    (hm : mm < 2048) (hm' : m < 2048) (hd : d ≤ 2^64)
    (hc : signExtend12 (BitVec.ofNat 12 c) = BitVec.ofNat 64 (2^64-(d-32)))
    (bits : ∀ x : Word, ((x <<< sh.toNat) &&& BitVec.ofNat 64 mm) ^^^ BitVec.ofNat 64 (2^64-(d-32)) =
      BitVec.ofNat 64 (2^64-d) + ((((x >>> i.toNat) &&& BitVec.ofNat 64 m) ^^^ BitVec.ofNat 64 1) <<< (5 : Nat))) :
    LocOff (locX sh mm c) i m d := by
  refine ⟨fun s => ?_,fun s => ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun s x hx => ?_⟩
  · simp only [locX,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  · change s.getReg .x26 + (((s.getReg .x19 <<< sh.toNat) &&& signExtend12 (BitVec.ofNat 12 mm)) ^^^
      signExtend12 (BitVec.ofNat 12 c)) = _
    rw [se mm hm,se m hm',hc,show signExtend12 1 = BitVec.ofNat 64 1 from rfl,bits,hx,
      ← BitVec.add_assoc,back_off x d hd]

theorem offA2 : LocOff (locX 3 480 3616) 2 15 512 :=
  locX_code (by decide) (by decide) (by decide) (by decide) offbits2
theorem offA4 : LocOff (locX 1 96 4000) 4 3 128 :=
  locX_code (by decide) (by decide) (by decide) (by decide) offbits4
theorem offB3 : LocOff (locH 2 224) 3 7 0 := loc3c.off (fun _ => rfl)
theorem offB5 : LocOff loc5 5 1 0 := loc5c.off (fun _ => rfl)

theorem scratchO {s : MachineState} {p x d m L : Nat} {i : BitVec 6} {code : List Instr}
    (lc : LocOff code i m d) (ln : code.length = L) (pr : price code = L)
    (pc : At p s) (cov : covers p code = true)
    (mask : m < 32) (base : s.getReg .x26 = bv (x+d)) (sz : x ≤ 8192) (al : x%8=0) :
    Seg s L 0 (fun v => At (p+L) v ∧ Stable s v ∧ v.getReg .x2 = s.getReg .x2 ∧
      v.getReg .x15 = s.getReg .x15 ∧ v.getReg .x22 = s.getReg .x22 ∧
      v.getReg .x23 = s.getReg .x23 ∧ ∃ y, v.getReg .x27 = bv y ∧ Readable y) := by
  let z := ((s.getReg .x19 >>> i.toNat) &&& signExtend12 (BitVec.ofNat 12 m)) ^^^ signExtend12 1
  have bound : z.toNat < 33554432 := by
    unfold z;rw [BitVec.toNat_xor,BitVec.toNat_and,smallOff (by omega),bv,BitVec.toNat_ofNat,two_pow_64]
    exact Nat.xor_lt_two_pow (n := 25) (Nat.and_le_right.trans_lt (by omega)) (by decide)
  obtain ⟨t,e,r⟩ := ix32 (v := bv x) rfl bound (by omega) al
  have run := straight pc cov (lc.ok s)
  rw [pr] at run
  apply run.imp
  rintro _ ⟨pt,rfl⟩
  rw [ln] at pt
  exact ⟨pt,lc.stable s,lc.x2 s,lc.x15 s,lc.x22 s,lc.x23 s,t,(lc.ptr s x base).trans e,r⟩

def prep (n : Nat) : List Instr :=
  [.ADDI .x10 .x26 0,.ADDI .x26 .x12 0,.ADDI .x6 .x0 (BitVec.ofNat 12 n)]

theorem prepare_row {s : MachineState} {x y p n a b u : Nat}
    (pc : At p s) (cov : covers p (prep n) = true) (size : n ≤ 32) (h : Ready x y s)
    (cur : Cursor a b u s) :
    Seg s 3 0 (fun v => At (p+3) v ∧ Rest s v ∧ Ready y y v ∧ Row x y n v ∧ Cursor a b u v) := by
  have ok : linearOK s (prep n) := by
    simp only [prep,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have X : s.getReg .x26 + signExtend12 0 = bv x := by rw [show signExtend12 0=0#64 by rfl,BitVec.add_zero,h.base]
  have Y : s.getReg .x12 + signExtend12 0 = bv y := by rw [show signExtend12 0=0#64 by rfl,BitVec.add_zero,h.dst]
  have N : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 n) = bv n := by
    rw [smallOff (by omega),show s.getReg .x0 = 0#64 by rfl,BitVec.zero_add]
  apply (straight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨h.tag,h.trap,h.idx,h.bytes,h.kind,Y,h.dst⟩,
    ⟨h.tag,X,h.bytes,h.dst,h.kind,N⟩,cur.fast,cur.slow,cur.used⟩

theorem Ready.saved {x y z : Nat} {s t : MachineState} (a : Ready x y s)
    (h : Save s t) (new : t.getReg .x12 = bv z) : Ready x z t :=
  ⟨h.rest.x5.trans a.tag,h.rest.x9.trans a.trap,by rw [h.x19];exact a.idx,
    h.x11.trans a.bytes,h.x13.trans a.kind,h.x26.trans a.base,new⟩

def prepJ : List Instr := [.ADDI .x10 .x26 0,.ADDI .x26 .x12 0]

theorem prepare_rowJ {s : MachineState} {x y p a b u : Nat}
    (pc : At p s) (cov : covers p prepJ = true) (h : Ready x y s)
    (cur : Cursor a b u s) :
    Seg s 2 0 (fun v => At (p+2) v ∧ Rest s v ∧ Ready y y v ∧ Row x y (v.getReg .x6).toNat v ∧
      Cursor a b u v) := by
  have ok : linearOK s prepJ := by
    simp only [prepJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have X : s.getReg .x26 + signExtend12 0 = bv x := by rw [show signExtend12 0=0#64 by rfl,BitVec.add_zero,h.base]
  have Y : s.getReg .x12 + signExtend12 0 = bv y := by rw [show signExtend12 0=0#64 by rfl,BitVec.add_zero,h.dst]
  apply (straight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨h.tag,h.trap,h.idx,h.bytes,h.kind,Y,h.dst⟩,
    row_any x y h.tag X h.bytes h.dst h.kind,cur.fast,cur.slow,cur.used⟩

theorem lower {p q n m x y : Nat} {i : BitVec 6} {offA offB : BitVec 21}
    (initOp : covers p prepJ = true)
    (toBlock : atWord (p+2) = some (.JAL .x0 offA))
    (destA : tgt (p+2) (signExtend21 offA).toNat = some q)
    (block : covers q (rowsU 64 1 n) = true)
    (back : atWord (q+4*n+3) = some (.JAL .x0 offB))
    (destB : tgt (q+4*n+3) (signExtend21 offB).toNat = some (p+9))
    (source : covers (p+9) (scratchAt i m) = true)
    (code : covers (p+14) (field 48) = true)
    (bd : p+35 ≤ 4937) (mask : m < 32) (size : n < 32)
    (sx : x ≤ 8192) (al : x%8=0) (lim : y+32*(n+1) ≤ 8192) (ya : y%8=0) :
    Piece (Ready x y) (Ready y (y+32*(n+1))) p (p+35) 24 48 (35+11*n) (n+1) := by
  intro s a b u pc g cur hu aw bw
  rw [show 35+11*n+5*((u+48)/64)=2+(1+((11*n+10)+(1+(5+(16+5*((u+48)/64)))))) by omega]
  have hr := prepare_rowJ pc initOp g cur
  conv => arg 3; rw [← Nat.zero_add (n+1),← Nat.zero_add (0+(n+1))]
  refine hr.bind (a := 1+((11*n+10)+(1+(5+(16+5*((u+48)/64)))))) (b := 0+(n+1+(0+(0+0)))) ?_
  rintro v ⟨pv,rv,gv,row,cv⟩
  refine (jumpR pv toBlock destA).bind (a := (11*n+10)+(1+(5+(16+5*((u+48)/64))))) (b := n+1+(0+(0+0))) ?_
  rintro v1 ⟨p1,j1⟩
  have built := rebuildU (by decide) (by decide) (by decide) n block p1 (j1.cursor cv)
    (row.move j1) al ya (by omega) lim
  rw [show (10+1)*n+(9+1) = 11*n+10 by ring,show q+(3+1)*n+(2+1) = q+4*n+3 by ring] at built
  refine built.bind (a := 1+(5+(16+5*((u+48)/64)))) (b := 0+(0+0)) ?_
  rintro t0 ⟨pt0,st0,dst0,ct0,-,-⟩
  refine (jumpR pt0 back destB).bind (a := 5+(16+5*((u+48)/64))) (b := 0+0) ?_
  rintro t ⟨pt,j2⟩
  have st : Save v t := (j1.stable.save.trans st0).trans j2.stable.save
  have dst : t.getReg .x12 = bv (y+32*(n+1)) := (j2.reg _).trans dst0
  have ct := j2.cursor ct0
  have ht := gv.saved st dst
  refine (scratch (p := p+9) pt source mask ht.base (by omega) ya ct).bind (a := 16+5*((u+48)/64)) (b := 0) ?_
  rintro z ⟨pz,sz,cz,w,src,r⟩
  apply (field_step (p := p+14) pz code bd hu (by decide) cz src aw.front bw.front r).imp
  rintro v' ⟨pv',sv',cv'⟩
  have keep := sz.trans sv'
  exact ⟨pv',ht.saved keep.save (keep.x12.trans dst),rv.trans (st.rest.trans keep.rest),cv'⟩

end C19B.Op
