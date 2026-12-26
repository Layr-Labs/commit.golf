import CommitGolfCandidate.C19B.OpenLower
import CommitGolfCandidate.C19B.OpenUpper
import CommitGolfCandidate.C19B.OpenFieldK
import CommitGolfCandidate.C19B.OpenFieldM
import CommitGolfCandidate.C19B.OpenRoot
import CommitGolfCandidate.C19B.OpenCache

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

/-! The remaining four rebuild levels and all fourteen split fields, laid out
straight-line in opening words 3091..3419 and followed by the record loop tail
(3417..3423: both cursor advances, `bne` back to the record head, exit jump). The
rebuilt nodes are already trimmed to 240 bits, so the lower fields are unmasked. The upper fields are unmasked too:
the retained nodes of an honest trapdoor already fit their widths. -/

/-- The record's upper-path setup: the leaf heap index. The two path constants
(`Consts`) are set once, before the record loop. -/
def tagPathC : List Instr := [.ADD .x26 .x30 .x19]

def highX (i : BitVec 6) : List Instr :=
  [.SRLI .x1 .x26 i,.SLLI .x1 .x1 5,.XOR .x27 .x1 .x17]

/-- The upper fields also need the length constant and the two path constants. -/
def TallK (s : MachineState) : Prop :=
  Tall s ∧ s.getReg .x11 = 64 ∧ s.getReg .x17 = 4311744544 ∧ s.getReg .x14 = 281474976710655 ∧
    s.getReg .x7 = 26#64

theorem Stable.tallK {s t : MachineState} (h : Stable s t) (g : TallK s) : TallK t :=
  ⟨h.tall g.1,h.x11.trans g.2.1,h.x17.trans g.2.2.1,h.x14.trans g.2.2.2.1,
    (congrArg (fun h : Word × Word × Word × Word × Word × Word => h.2.2.2.2.2) h.hi).trans g.2.2.2.2⟩

theorem highX_ok (s : MachineState) (i : BitVec 6) : linearOK s (highX i) := by
  simp only [highX,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp

/-- The XOR form of the sibling address equals base plus 32 times the flipped index. The
trapdoor base `2^32 + 2^24` has no bit below 2^24, and a heap node above height 6 has
`m < 2^18`, so `32*m` and `base + 32` share no bit except the flipped one. -/
theorem xor_slot (m : Nat) (h : m < 262144) :
    (bv m <<< (5 : Nat)) ^^^ (4311744544 : Word) = bv (4311744512+32*(m ^^^ 1)) := by
  apply BitVec.eq_of_toNat_eq
  have small : m ^^^ 1 < 262144 := Nat.xor_lt_two_pow (n := 18) h (by decide)
  have e1 : (bv m <<< (5 : Nat)).toNat = m*32 := by
    rw [BitVec.toNat_shiftLeft,bv,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : m < 2^64),Nat.mod_eq_of_lt (by omega : m*2^5 < 2^64)]
    omega
  rw [BitVec.toNat_xor,e1,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    show (4311744544 : Word).toNat = 2^32 ||| (2^24 ||| 2^5*2^0) by decide,
    show 4311744512+32*(m ^^^ 1) = 2^32 ||| (2^24 ||| 2^5*(m ^^^ 2^0)) by
      have a := Nat.two_pow_add_eq_or_of_lt (i := 24) (b := 2^5*(m ^^^ 1)) (by omega) 1
      rw [Nat.mul_one] at a
      have b := Nat.two_pow_add_eq_or_of_lt (i := 32) (b := 2^24 ||| 2^5*(m ^^^ 1))
        (by rw [← a]; omega) 1
      rw [Nat.mul_one] at b
      rw [Nat.pow_zero, ← b, ← a]; omega,
    show m*32 = 2^5*m by omega]
  apply Nat.eq_of_testBit_eq
  intro j
  have hm : ∀ i, 18 ≤ i → m.testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0 < 2) hi))
  simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_mul,Nat.testBit_two_pow]
  by_cases h32 : j = 32
  · subst j; simp [hm 27 (by decide)]
  · by_cases h24 : j = 24
    · subst j; simp [hm 19 (by decide)]
    · have n32 : ¬ (32 = j) := by omega
      have n24 : ¬ (24 = j) := by omega
      by_cases h5 : 5 ≤ j
      · simp [n32,n24,h5]
      · simp [n32,n24,h5]

/-- For the cycle count only the readability of the sibling slot matters. -/
theorem xor_readable (x : Word) (h : x.toNat < 33554432) :
    ∃ y, (x <<< (5 : Nat)) ^^^ (4311744544 : Word) = bv y ∧ Readable y := by
  have shift5 : x <<< (5 : Nat) = bv (32*x.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,bv,BitVec.toNat_ofNat,Nat.mul_comm]
  refine ⟨((x <<< (5 : Nat)) ^^^ (4311744544 : Word)).toNat,
    by generalize (x <<< (5 : Nat)) ^^^ (4311744544 : Word) = y; unfold bv; simp,?_,?_⟩
  · have e : (x <<< (5 : Nat)).toNat = 32*x.toNat := by
      rw [shift5,bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_xor,e]
    have lt : 32*x.toNat ^^^ (4311744544 : Word).toNat < 2^33 :=
      Nat.xor_lt_two_pow (by omega) (by decide)
    omega
  · have e : (x <<< (5 : Nat)).toNat = 32*x.toNat := by
      rw [shift5,bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_xor,e,show (8:Nat) = 2^3 from rfl,Nat.xor_mod_two_pow,
      show 32*x.toNat % 2^3 = 0 by omega,show (4311744544 : Word).toNat % 2^3 = 0 by decide]
    rfl

theorem high_locate {s : MachineState} {p : Nat} {i : BitVec 6} (pc : At p s) (g : TallK s)
    (loc : covers p (highX i) = true) :
    Seg s 3 0 (fun v => At (p+3) v ∧ Stable s v ∧ v.getReg .x2 = s.getReg .x2 ∧
      v.getReg .x15 = s.getReg .x15 ∧ v.getReg .x22 = s.getReg .x22 ∧
      v.getReg .x23 = s.getReg .x23 ∧ ∃ y, v.getReg .x27 = bv y ∧ Readable y) := by
  let x := s.getReg .x26 >>> i.toNat
  have bound : x.toNat < 33554432 := (shifted _ i).trans_lt g.1.idx
  have eq : x = bv x.toNat := by unfold bv; simp
  obtain ⟨y,val0,yr⟩ := xor_readable x bound
  have val : (seq s (highX i)).getReg .x27 = bv y := by
    change (x <<< (5 : Nat)) ^^^ s.getReg .x17 = _
    rw [g.2.2.1]; exact val0
  apply (straight pc loc (highX_ok s i)).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,
    _,val,yr⟩

/-- The height-6 sibling is not a heap slot: both height-6 roots of a 128-leaf block sit in the
block's hole, the even group's root 32 bytes below the odd group's. The locator lives in a
patch block (`3247: jal 3441`, six instructions, `3447: jal 3250`). -/
def sixLoc : List Instr := [.SRLI .x1 .x19 7, .MUL .x1 .x1 .x4, .ADD .x1 .x1 .x8,
  .SRLI .x3 .x19 1, .ANDI .x3 .x3 32, .SUB .x27 .x1 .x3]
theorem sixLoc_code : covers 3441 sixLoc = true := by decide +kernel

def Six (s : MachineState) : Prop :=
  (s.getReg .x19).toNat < 16777216 ∧ s.getReg .x4 = 92160#64 ∧ s.getReg .x8 = 4848661488#64

theorem shift5p (x : Word) : x <<< (5 : Nat) = bv (32*x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,bv,BitVec.toNat_ofNat,Nat.mul_comm]

/-- Bit six of the index is needed at bit five, not at bit zero. -/
theorem six_bit (z : Word) :
    ((z >>> (1 : Nat)) &&& signExtend12 32) =
      (((z >>> (6 : Nat)) &&& signExtend12 1) <<< (5 : Nat)) := by
  rw [show signExtend12 32 = 32#64 by decide,show signExtend12 1 = 1#64 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_ofNat]
  interval_cases j <;> simp [Nat.testBit]

theorem six_addr {z : Word} (iz : z.toNat < 16777216) :
    ((z >>> (7 : Nat)) * 92160#64 + 4848661488#64) -
        ((z >>> (1 : Nat)) &&& signExtend12 32) =
      bv (4848661488 + 92160*(z.toNat/128) - 32*(z.toNat/64%2)) := by
  rw [six_bit]
  obtain ⟨n,hn,lt⟩ := bit1 (z >>> (6 : Nat))
  have nz := and1 hn lt
  have e7 : (z >>> (7 : Nat)).toNat = z.toNat/128 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have e6 : (z >>> (6 : Nat)).toNat = z.toNat/64 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have h3 : (((z >>> (6 : Nat)) &&& signExtend12 1) <<< (5 : Nat)).toNat = 32*(z.toNat/64%2) := by
    rw [hn,shift5p,bvSmall lt,bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega),nz,e6]
  have q : z.toNat/128 ≤ 131072 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub,h3,BitVec.toNat_add,BitVec.toNat_mul,e7,show (92160#64).toNat = 92160 from rfl,
    show (4848661488#64).toNat = 4848661488 from rfl,bv,BitVec.toNat_ofNat,two_pow_64]
  omega

theorem six_locate {s : MachineState} (pc : At 3247 s) (x : Six s) :
    Seg s 11 0 (fun v => At 3250 v ∧ Stable s v ∧ v.getReg .x2 = s.getReg .x2 ∧
      v.getReg .x15 = s.getReg .x15 ∧ v.getReg .x22 = s.getReg .x22 ∧
      v.getReg .x23 = s.getReg .x23 ∧ ∃ y, v.getReg .x27 = bv y ∧ Readable y) := by
  obtain ⟨iz,x4,x8⟩ := x
  refine (jump0 (q := 3441) (off := 776) pc (by decide +kernel) (by decide +kernel)).bind
    (a := 10) (b := 0) ?_
  rintro _ ⟨p1,rfl⟩
  have ok : linearOK (s.setPC (s.pc + signExtend21 776)) sixLoc := by
    simp only [sixLoc,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have val : ((seq (s.setPC (s.pc + signExtend21 776)) sixLoc).setPC
      ((seq (s.setPC (s.pc + signExtend21 776)) sixLoc).pc + signExtend21 2096364)).getReg .x27 =
      bv (4848661488 + 92160*((s.getReg .x19).toNat/128) - 32*((s.getReg .x19).toNat/64%2)) := by
    change ((s.getReg .x19 >>> (7 : Nat)) * s.getReg .x4 + s.getReg .x8) -
      ((s.getReg .x19 >>> (1 : Nat)) &&& signExtend12 32) = _
    rw [x4,x8]; exact six_addr iz
  have run := straight p1 sixLoc_code ok
  rw [show price sixLoc = 9 from rfl] at run
  refine run.bind (a := 1) (b := 0) ?_
  rintro _ ⟨p2,rfl⟩
  apply (jump0 (q := 3250) (off := 2096364) p2 (by decide +kernel) (by decide +kernel)).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,
    _,val,by omega,by omega⟩

theorem start_pathK :
    Piece (fun s => Low s ∧ Consts s) (fun s => TallK s ∧ Six s ∧ s.getReg .x5 = 0 ∧ s.getReg .x13 = 0) 3246 3247 0 1 0 := by
  intro s a b u pc g cur hu _ _
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  have ok : linearOK s tagPathC := by
    simp only [tagPathC,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have code : covers 3246 tagPathC = true := by decide +kernel
  apply (straight pc code ok).imp
  rintro _ ⟨p,rfl⟩
  obtain ⟨g,k⟩ := g
  refine ⟨p,⟨⟨⟨g.trap,?_⟩,g.bytes,k.1,k.2.1,k.x7⟩,⟨g.idx,k.x4,k.x8⟩,g.tag,g.kind⟩,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,cur.fast,cur.slow,cur.used⟩
  change (s.getReg .x30 + s.getReg .x19).toNat < _
  rw [BitVec.toNat_add,k.x30,BitVec.toNat_ofNat,two_pow_64]
  have := g.idx;omega

/-- Single masked retained height. -/
theorem high_pieceM {p r d : Nat} {i : BitVec 6} (loc : covers p (highX i) = true)
    (code : covers (p+3) (fieldM d r) = true) (bd : p+21 ≤ 4937)
    (dd : d+24 ≤ 392) (dal : d%8=0) (sm : r < 64) :
    Piece TallK TallK p (p+21) r 16 0 := by
  intro s a b u pc g cur hu aw bw
  rw [show 16+5*((u+r)/64) = 3+(13+5*((u+r)/64)) by omega]
  refine (high_locate pc g loc).bind (a := 13+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨pt,st,_,f1,l1,u1,y,hy,yr⟩
  have ct : Cursor a b u t := ⟨f1.trans cur.fast,l1.trans cur.slow,u1.trans cur.used⟩
  have gt := st.tallK g
  apply (field_stepM (p := p+3) pt code (by omega) hu sm gt.2.1 ct hy (aw.field dd dal) dal (by omega) bw.front yr).imp
  rintro v ⟨pv,sv,cv⟩
  rw [show p+3+18 = p+21 by omega] at pv
  have stv := st.trans sv
  exact ⟨pv,stv.tallK g,stv.rest,cv⟩

/-- Two retained heights: the first field leaves its bit count in `x2`, the second returns it to `x23`. -/
theorem pair_pieceN {p d r1 r2 : Nat} {i j : BitVec 6} (loc1 : covers p (highX i) = true)
    (code1 : covers (p+3) (fieldA d r1) = true) (loc2 : covers (p+19) (highX j) = true)
    (code2 : covers (p+22) (fieldB (d+24) r2) = true) (bd : p+38 ≤ 4937)
    (dd : d+48 ≤ 392) (dal : d%8=0) (s1 : r1 < 64) (s2 : r2 < 64) :
    Piece TallK TallK p (p+38) (r1+r2) 28 0 := by
  intro s a b u pc g cur hu aw bw
  have sum : (u+r1)/64 + ((u+r1)%64+r2)/64 = (u+(r1+r2))/64 := by omega
  have rem : ((u+r1)%64+r2)%64 = (u+(r1+r2))%64 := by omega
  rw [show 28+5*((u+(r1+r2))/64) =
    3+((11+5*((u+r1)/64))+(3+(11+5*(((u+r1)%64+r2)/64)))) by omega]
  refine (high_locate pc g loc1).bind (a := (11+5*((u+r1)/64))+(3+(11+5*(((u+r1)%64+r2)/64))))
    (b := 0) ?_
  rintro t ⟨pt,st,_,f1,l1,u1,y,hy,yr⟩
  have ct : Cursor a b u t := ⟨f1.trans cur.fast,l1.trans cur.slow,u1.trans cur.used⟩
  have gt : TallK t := st.tallK g
  have bw1 : Window (b+8*((u+r1)/64)) :=
    (bw.next (8*((u+r1)/64)) (8*(((u+r1)%64+r2)/64)) (by omega) (by omega)).front
  refine (field_stepA pt code1 (by omega) hu s1 gt.2.1 ct hy (aw.field (by omega) dal) dal (by omega) bw.front yr).bind
    (a := 3+(11+5*(((u+r1)%64+r2)/64))) (b := 0) ?_
  rintro v ⟨pv,sv,cv⟩
  rw [show p+3+16 = p+19 by omega] at pv
  have gv : TallK v := sv.tallK gt
  refine (high_locate pv gv loc2).bind (a := 11+5*(((u+r1)%64+r2)/64)) (b := 0) ?_
  rintro w ⟨pw,sw,x2w,f2,l2,_,y2,hy2,yr2⟩
  have cw : CursorX a (b+8*((u+r1)/64)) ((u+r1)%64) w :=
    ⟨f2.trans cv.fast,l2.trans cv.slow,x2w.trans cv.used⟩
  have gw : TallK w := sw.tallK gv
  apply (field_stepB (p := p+19+3) pw code2 (by omega) (by omega) s2 gw.2.1 cw hy2
    (aw.field (by omega) (by omega)) (by omega) (by omega) bw1 yr2).imp
  rintro z ⟨pz,sz,cz⟩
  rw [show p+19+3+16 = p+38 by omega] at pz
  have stz := st.trans (sv.trans (sw.trans sz))
  refine ⟨pz,stz.tallK g,stz.rest,?_⟩
  rw [← rem,
    show b+8*((u+(r1+r2))/64) = b+8*((u+r1)/64)+8*(((u+r1)%64+r2)/64) by omega]
  exact cz

/-- The same pair with the tag mask. -/
theorem pair_pieceM {p d r1 r2 : Nat} {i j : BitVec 6} (loc1 : covers p (highX i) = true)
    (code1 : covers (p+3) (fieldAM d r1) = true) (loc2 : covers (p+20) (highX j) = true)
    (code2 : covers (p+23) (fieldBM (d+24) r2) = true) (bd : p+40 ≤ 4937)
    (dd : d+48 ≤ 392) (dal : d%8=0) (s1 : r1 < 64) (s2 : r2 < 64) :
    Piece TallK TallK p (p+40) (r1+r2) 30 0 := by
  intro s a b u pc g cur hu aw bw
  have sum : (u+r1)/64 + ((u+r1)%64+r2)/64 = (u+(r1+r2))/64 := by omega
  have rem : ((u+r1)%64+r2)%64 = (u+(r1+r2))%64 := by omega
  rw [show 30+5*((u+(r1+r2))/64) =
    3+((12+5*((u+r1)/64))+(3+(12+5*(((u+r1)%64+r2)/64)))) by omega]
  refine (high_locate pc g loc1).bind (a := (12+5*((u+r1)/64))+(3+(12+5*(((u+r1)%64+r2)/64))))
    (b := 0) ?_
  rintro t ⟨pt,st,_,f1,l1,u1,y,hy,yr⟩
  have ct : Cursor a b u t := ⟨f1.trans cur.fast,l1.trans cur.slow,u1.trans cur.used⟩
  have gt : TallK t := st.tallK g
  have bw1 : Window (b+8*((u+r1)/64)) :=
    (bw.next (8*((u+r1)/64)) (8*(((u+r1)%64+r2)/64)) (by omega) (by omega)).front
  refine (field_stepAM pt code1 (by omega) hu s1 gt.2.1 ct hy (aw.field (by omega) dal) dal (by omega) bw.front yr).bind
    (a := 3+(12+5*(((u+r1)%64+r2)/64))) (b := 0) ?_
  rintro v ⟨pv,sv,cv⟩
  rw [show p+3+17 = p+20 by omega] at pv
  have gv : TallK v := sv.tallK gt
  refine (high_locate pv gv loc2).bind (a := 12+5*(((u+r1)%64+r2)/64)) (b := 0) ?_
  rintro w ⟨pw,sw,x2w,f2,l2,_,y2,hy2,yr2⟩
  have cw : CursorX a (b+8*((u+r1)/64)) ((u+r1)%64) w :=
    ⟨f2.trans cv.fast,l2.trans cv.slow,x2w.trans cv.used⟩
  have gw : TallK w := sw.tallK gv
  apply (field_stepBM (p := p+20+3) pw code2 (by omega) (by omega) s2 gw.2.1 cw hy2
    (aw.field (by omega) (by omega)) (by omega) (by omega) bw1 yr2).imp
  rintro z ⟨pz,sz,cz⟩
  rw [show p+20+3+17 = p+40 by omega] at pz
  have stz := st.trans (sv.trans (sw.trans sz))
  refine ⟨pz,stz.tallK g,stz.rest,?_⟩
  rw [← rem,
    show b+8*((u+(r1+r2))/64) = b+8*((u+r1)/64)+8*(((u+r1)%64+r2)/64) by omega]
  exact cz

theorem afterJump (s : MachineState) (x : Word) : SameRegs s (s.setPC x) :=
  ⟨Protect.refl _,fun _ => rfl⟩

theorem seven_run {s : MachineState} (pc : At 3266 s) (g : TallK s) (ix : Six s)
    (tag : s.getReg .x5 = 0) (kind : s.getReg .x13 = 0) :
    Seg s 24 1 (fun t => At 3269 t ∧ TallK t ∧ Rest s t ∧ t.getReg .x27 = bv 0 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x15 = s.getReg .x15 ∧ t.getReg .x22 = s.getReg .x22) := by
  refine (jump0 (q:=3590) (off:=1296) pc (by decide +kernel) (by decide +kernel)).bind (a:=23) (b:=1) ?_
  rintro _ ⟨p,rfl⟩
  let j := s.setPC (s.pc+signExtend21 1296)
  refine (straight p seven_code (seven_ok _)).bind (a:=13) (b:=1) ?_
  rintro _ ⟨pt,rfl⟩
  have rr := seven_row (s:=j) tag g.2.1 kind ix.2.1 ix.2.2
  have lt : (j.getReg .x19).toNat < 16777216 := ix.1
  have half := (xor_parts ((j.getReg .x19).toNat/128)).1
  refine (compress pt (by decide +kernel) rr (by unfold sevenX;omega) (by decide)
    (by unfold sevenX;omega) (by decide)).bind (a:=5) (b:=0) ?_
  rintro v ⟨pv,keep⟩
  have dst := (keep.reg _).trans rr.dst
  refine (straight pv seven_mask (seven_mask_ok dst)).bind (a:=1) (b:=0) ?_
  rintro _ ⟨pw,rfl⟩
  refine (jump0 (q:=3269) (off:=2095820) pw (by decide +kernel) (by decide +kernel)).imp ?_
  rintro z ⟨pz,ez⟩
  have tail : SameRegs (seq v sevenMask) z := by rw [ez];exact afterJump _ _
  have h := (keep.stable.trans (sevenMaskStable dst)).trans tail.stable
  have g0 : TallK (seq j sevenCode) := ⟨⟨g.1.trap,g.1.idx⟩,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2⟩
  have r0 : Rest s (seq j sevenCode) := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨pz,h.tallK g0,r0.trans h.rest,(tail.reg _).trans (keep.reg .x27),
    (tail.reg _).trans (keep.reg .x2),(tail.reg _).trans (keep.reg .x15),(tail.reg _).trans (keep.reg .x22)⟩

/-- Height six is retained; height seven is reconstructed from the opposite block. -/
theorem pathP6 : Piece (fun s => TallK s ∧ Six s ∧ s.getReg .x5 = 0 ∧ s.getReg .x13 = 0) TallK 3247 3285 (46+46) 57 1 := by
  have code1 : covers 3250 (fieldA 176 46) = true := by decide +kernel
  have code2 : covers 3269 (fieldB (176+24) 46) = true := by decide +kernel
  intro s a b u pc gx cur hu aw bw
  obtain ⟨g,six,tag,kind⟩ := gx
  have sum : (u+46)/64 + ((u+46)%64+46)/64 = (u+(46+46))/64 := by omega
  have rem : ((u+46)%64+46)%64 = (u+(46+46))%64 := by omega
  rw [show 57+5*((u+(46+46))/64) =
    11+((11+5*((u+46)/64))+(24+(11+5*(((u+46)%64+46)/64)))) by omega]
  refine (six_locate pc six).bind (a := (11+5*((u+46)/64))+(24+(11+5*(((u+46)%64+46)/64))))
    (b := 1) ?_
  rintro t ⟨pt,st,_,f1,l1,u1,y,hy,yr⟩
  have ct : Cursor a b u t := ⟨f1.trans cur.fast,l1.trans cur.slow,u1.trans cur.used⟩
  have gt : TallK t := st.tallK g
  have bw1 : Window (b+8*((u+46)/64)) :=
    (bw.next (8*((u+46)/64)) (8*(((u+46)%64+46)/64)) (by omega) (by omega)).front
  refine (field_stepA (p := 3250) (d := 176) pt code1 (by omega) hu (by decide) gt.2.1 ct hy
    (aw.field (by omega) (by decide)) (by decide) (by omega) bw.front yr).bind
    (a := 24+(11+5*(((u+46)%64+46)/64))) (b := 1) ?_
  rintro v ⟨pv,sv,cv⟩
  have pv : At 3266 v := pv
  have gv : TallK v := sv.tallK gt
  have both := st.trans sv
  have ix : Six v := ⟨by rw [both.x19]; exact six.1,
    (congrArg (fun w : Word × Word × Word × Word × Word × Word => w.1) both.hi).trans six.2.1,
    (congrArg (fun w : Word × Word × Word × Word × Word × Word => w.2.2.2.1) both.hi).trans six.2.2⟩
  refine (seven_run pv gv ix (both.x5.trans tag) (both.x13.trans kind)).bind
    (a:=11+5*(((u+46)%64+46)/64)) (b:=0) ?_
  rintro w ⟨pw,gw,rw',hy2,x2w,f2,l2⟩
  have yr2 : Readable 0 := by constructor <;> decide
  have cw : CursorX a (b+8*((u+46)/64)) ((u+46)%64) w :=
    ⟨f2.trans cv.fast,l2.trans cv.slow,x2w.trans cv.used⟩
  apply (field_stepB (p := 3266+3) (d := 176+24) pw code2 (by omega) (by omega) (by decide) gw.2.1 cw hy2
    (aw.field (by omega) (by omega)) (by omega) (by omega) bw1 yr2).imp
  rintro z ⟨pz,sz,cz⟩
  have pz : At 3285 z := pz
  refine ⟨pz,sz.tallK gw,both.rest.trans (rw'.trans sz.rest),?_⟩
  rw [← rem,
    show b+8*((u+(46+46))/64) = b+8*((u+46)/64)+8*(((u+46)%64+46)/64) by omega]
  exact cz
theorem pathM8 : Piece TallK TallK 3285 3325 (46+43) 30 0 :=
  pair_pieceM (d := 224) (i := 8) (j := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem pathM10 : Piece TallK TallK 3325 3365 (43+41) 30 0 :=
  pair_pieceM (d := 272) (i := 10) (j := 11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem pathM12 : Piece TallK TallK 3365 3405 (41+39) 30 0 :=
  pair_pieceM (d := 320) (i := 12) (j := 13) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
/-- The last retained height: `fieldMZ` needs no closing `mv`; `x7 = 64 - 38` from `TallK`. -/
theorem high_pieceMZ {p d : Nat} {i : BitVec 6} (loc : covers p (highX i) = true)
    (code : covers (p+3) (fieldMZ d 38) = true) (bd : p+20 ≤ 4937)
    (dd : d+24 ≤ 392) (dal : d%8=0) :
    Piece TallK TallK p (p+20) 38 15 0 := by
  intro s a b u pc g cur hu aw bw
  rw [show 15+5*((u+38)/64) = 3+(12+5*((u+38)/64)) by omega]
  refine (high_locate pc g loc).bind (a := 12+5*((u+38)/64)) (b := 0) ?_
  rintro t ⟨pt,st,_,f1,l1,u1,y,hy,yr⟩
  have ct : Cursor a b u t := ⟨f1.trans cur.fast,l1.trans cur.slow,u1.trans cur.used⟩
  have gt := st.tallK g
  apply (field_stepMZ (p := p+3) pt code (by omega) hu (by decide) gt.2.2.2.2 ct hy (aw.field dd dal) dal (by omega) bw.front yr).imp
  rintro v ⟨pv,sv,cv⟩
  rw [show p+3+17 = p+20 by omega] at pv
  have stv := st.trans sv
  exact ⟨pv,stv.tallK g,stv.rest,cv⟩

theorem pathM14 : Piece TallK TallK 3405 3425 38 15 0 :=
  high_pieceMZ (d := 368) (i := 14) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)

theorem path_tailN : Piece (fun s => TallK s ∧ Six s ∧ s.getReg .x5 = 0 ∧ s.getReg .x13 = 0) TallK 3247 3425 383 162 1 :=
  pathP6.join (pathM8.join (pathM10.join (pathM12.join pathM14)))

section sub
private theorem n128 : signExtend12 (BitVec.ofNat 12 3968) = BitVec.ofNat 64 (2^64-128) := by decide
private theorem n256 : signExtend12 (BitVec.ofNat 12 3840) = BitVec.ofNat 64 (2^64-256) := by decide

/-! The sibling subtrees at heights three to five build their rows below the root into
scratch (3072..3776); the four roots are then compressed into their proof slots. -/
theorem s3a : Piece (ReadyK 3072) (SrcK 3072) 3091 3093 0 2 0 :=
  chainP (p := 3091) chain3 rfl rfl (by decide +kernel) (by decide) (by decide)
theorem s3b : Piece (SrcK 3072) (ReadyK 3136) 3093 3100 0 21 2 :=
  levelPK (p := 3093) (n := 1) (w := 3072) (by decide +kernel) (by decide) (by decide)
theorem sub3 : Piece (ReadyK 3072) (ReadyK 3136) 3091 3100 0 23 2 :=
  s3a.join s3b
theorem s4a : Piece (ReadyK 3136) (SrcK 3136) 3100 3102 0 2 0 :=
  chainP (p := 3100) chain4 rfl rfl (by decide +kernel) (by decide) (by decide)
theorem s4b : Piece (SrcK 3136) (ReadyK 3264) 3102 3117 0 43 4 :=
  levelPK (p := 3102) (n := 3) (w := 3136) (by decide +kernel) (by decide) (by decide)
theorem s4c : Piece (ReadyK 3264) (SrcK 3264) 3117 3118 0 1 0 :=
  contPK (p := 3117) (w := 3264) (k := 128) (by decide +kernel) n128 (by decide) (by decide) (by decide) (by decide)
theorem s4d : Piece (SrcK 3264) (ReadyK 3328) 3118 3125 0 21 2 :=
  levelPK (p := 3118) (n := 1) (w := 3264) (by decide +kernel) (by decide) (by decide)
theorem sub4 : Piece (ReadyK 3136) (ReadyK 3328) 3100 3125 0 67 6 :=
  s4a.join (s4b.join (s4c.join s4d))
theorem sub5 : Piece (ReadyK 3328) (fun s => Low s ∧ Keyed s) 3125 3181 0 1 0 := by
  intro s a b u pc g cur hu aw bw
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  apply (jump0 (q:=3181) (off:=224) pc (by decide +kernel) (by decide +kernel)).imp
  rintro _ ⟨p,rfl⟩
  obtain ⟨h,j,hj,key⟩ := g
  exact ⟨p,⟨⟨h.tag,h.trap,h.idx,h.bytes,h.kind,h.base⟩,j,hj,key⟩,
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,cur.fast,cur.slow,cur.used⟩
theorem root2 : Piece (fun s => Low s ∧ Keyed s) (fun s => Low s ∧ ∃ x, RootIn x s) 3181 3183 0 2 0 :=
  chainRootPN (by decide +kernel)
theorem pair23 : Piece (fun s => Low s ∧ ∃ x, RootIn x s) Low 3183 3214 (48+48) 35 2 :=
  rootPairP (d := 80) (c := 1024) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
theorem root4 : Piece Low (fun s => Low s ∧ ∃ x, RootIn x s) 3214 3215 0 1 0 :=
  setRootP (c := 1216) (by decide +kernel) (by decide) (by decide) (by decide)
theorem five_run {s : MachineState} (pc : At 3230 s) (lo : Low s) (k : Consts s) :
    Seg s 31 1 (fun t => At 3570 t ∧ Keep s t ∧ t.getReg .x27 = bv (fiveY (s.getReg .x19).toNat) ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x15 = s.getReg .x15 ∧ t.getReg .x22 = s.getReg .x22) := by
  refine (jump0 (q:=3550) (off:=1280) pc (by decide +kernel) (by decide +kernel)).bind (a:=30) (b:=1) ?_
  rintro _ ⟨p,rfl⟩
  let j := s.setPC (s.pc+signExtend21 1280)
  refine (straight p five_code (five_ok _)).bind (a:=9) (b:=1) ?_
  rintro _ ⟨pt,rfl⟩
  have rr := five_row (s:=j) ⟨lo.tag,lo.trap,lo.idx,lo.bytes,lo.kind,lo.base⟩ (k.pc _)
  have lt : (j.getReg .x19).toNat < 16777216 := lo.idx
  refine (compress pt (by decide +kernel) rr (by unfold fiveX;omega) (by decide)
    (by unfold fiveX;omega) (by decide)).bind (a:=1) (b:=0) ?_
  rintro v ⟨pv,keep⟩
  apply (trim (extra:=1) pv (Or.inr ⟨rfl,by decide +kernel⟩) ((keep.reg _).trans rr.dst) (by decide) (by decide)).imp
  rintro w ⟨pw,h⟩
  have r0 : Keep s (seq j fiveCode) := ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl⟩,rfl⟩
  have f := keep.trans h
  exact ⟨pw,r0.trans f.keepR,(f.reg _).trans (y_five (s:=j) k.x4 k.x8),f.reg _,f.reg _,f.reg _⟩

theorem pair45 : Piece (fun s => (Low s ∧ ∃ x, RootIn x s) ∧ Consts s)
    (fun s => Low s ∧ Consts s) 3215 3246 (48+48) 60 2 := by
  intro s a b u pc pre cur hu aw bw
  obtain ⟨⟨lo,x,inp⟩,k⟩ := pre
  rw [show 60+5*((u+(48+48))/64) = (17+5*((u+48)/64))+(31+((11+5*(((u+48)%64+48)/64))+1)) by omega,
    show (2:Nat) = 1+(1+(0+0)) from rfl]
  have bw1 : Window (b+8*((u+48)/64)) :=
    (bw.next (8*((u+48)/64)) (8*(((u+48)%64+48)/64)) (by omega) (by omega)).front
  refine (rootA_seg (d:=128) (r:=48) pc (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) hu (by decide) cur inp
    (aw.field (by decide) (by decide)) (by decide) bw.front).bind ?_
  rintro t ⟨pt,kt,ct⟩
  have lt := lo.keep kt
  refine (five_run pt lt (k.move kt.save.rest)).bind ?_
  rintro v ⟨pv,kv,vy,v2,v15,v22⟩
  have yw : Readable (fiveY (t.getReg .x19).toNat) := by
    have := lt.idx;unfold fiveY Readable;split <;> constructor <;> omega
  have cv : CursorX a (b+8*((u+48)/64)) ((u+48)%64) v :=
    ⟨v15.trans ct.fast,v22.trans ct.slow,v2.trans ct.used⟩
  refine (field_stepB (d:=152) (r:=48) pv (by decide +kernel) (by decide) (by omega) (by decide)
    (kv.save.x11.trans lt.bytes) cv vy (aw.field (by decide) (by decide)) (by decide) (by decide) bw1 yw).bind ?_
  rintro w ⟨pw,sw,cw⟩
  refine (jump0 (q:=3246) (off:=2095792) pw (by decide +kernel) (by decide +kernel)).imp ?_
  rintro z ⟨pz,ez⟩
  have tail : SameRegs w z := by rw [ez]; exact afterJump _ _
  have h := ((kt.trans kv).trans sw.keepR).trans tail.keepR
  rw [show b+8*((u+(48+48))/64) = b+8*((u+48)/64)+8*(((u+48)%64+48)/64) by omega,
    show (u+(48+48))%64=((u+48)%64+48)%64 by omega]
  exact ⟨pz,⟨lo.keep h,k.move h.save.rest⟩,h.save.rest,tail.cursor cw⟩
end sub

/-- Retain the first three sibling root stages; skip the 14 interior calls of the last one. -/
theorem lowerPath : Piece (fun s => ReadyK 3072 s ∧ Consts s) (fun s => Low s ∧ Consts s) 3091 3246 192 189 12 :=
  Piece.join (Piece.keep (sub3.join (sub4.join (sub5.join (root2.join (pair23.join root4)))))) pair45

/-- The retained path. -/
theorem upperPath : Piece (fun s => Low s ∧ Consts s) TallK 3246 3425 383 163 1 :=
  Piece.join start_pathK path_tailN

end C19B.Op
