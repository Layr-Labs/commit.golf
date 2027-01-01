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

/-! The lower rebuild, inline block locators and paired writers precede
both cursor advances at 3422. Heights eight through fourteen mask the tag. -/

/-- The record's upper-path setup: the leaf heap index. The two path constants
(`Consts`) are set once, before the record loop. -/
def tagPathC : List Instr := [.ADD .x26 .x30 .x19]

def highX (i : BitVec 6) : List Instr :=
  [.SRLI .x1 .x26 i,.SLLI .x1 .x1 5,.XOR .x27 .x1 .x17]

/-- The upper fields also need the length constant and the two path constants. -/
def TallK (s : MachineState) : Prop :=
  Tall s ∧ s.getReg .x11 = 64 ∧ s.getReg .x17 = 4311744544 ∧ s.getReg .x14 = 70368744177663 ∧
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

/-- The height-five branch prepares the height-six source and the block
cursor. Neither depends on the result of compression. -/
def Six (s : MachineState) : Prop :=
  (s.getReg .x19).toNat < 16777216 ∧ s.getReg .x4 = 92160#64 ∧ s.getReg .x8 = 4848661456#64

theorem start_pathK :
    Piece (fun s => (Low s ∧ Consts s) ∧ CachedCursors s) (fun s => TallK s ∧ Six s ∧ CachedCursors s ∧ s.getReg .x5 = 0 ∧ s.getReg .x13 = 0) 3251 3252 0 1 0 := by
  intro s a b u pc g cur hu _ _
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  have ok : linearOK s tagPathC := by
    simp only [tagPathC,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have code : covers 3251 tagPathC = true := by decide +kernel
  apply (straight pc code ok).imp
  rintro _ ⟨p,rfl⟩
  obtain ⟨⟨g,k⟩,base⟩ := g
  refine ⟨p,⟨⟨⟨g.trap,?_⟩,g.bytes,k.1,k.2.1,k.x7⟩,⟨g.idx,k.x4,k.x8⟩,base,g.tag,g.kind⟩,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,cur.fast,cur.slow,cur.used⟩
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

/-- Two masked retained heights. -/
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

theorem seven_run {s : MachineState} {a : Nat} (pc : At 3268 s) (g : TallK s) (ix : Six s) (base : BlockCursor s)
    (tag : s.getReg .x5 = 0) (kind : s.getReg .x13 = 0)
    (h15 : s.getReg .x15 = bv a) (aw : Window (a+200)) :
    Seg s 8 1 (fun t => At 3269 t ∧ TallK t ∧ Rest s t ∧ t.getReg .x0 = bv 0 ∧
      t.getReg .x12 = bv (a+200) ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x15 = s.getReg .x15 ∧ t.getReg .x22 = s.getReg .x22) := by
  have rr := seven_row h15 base tag g.2.1 kind ix.2.1 ix.2.2
  have lt : (s.getReg .x19).toNat < 16777216 := ix.1
  have half := (xor_parts ((s.getReg .x19).toNat/128)).1
  apply (compressP pc (by decide +kernel) rr.tag rr.source rr.bytes rr.dst rr.kind
    (by unfold sevenX;omega) aw.2.2 (by unfold sevenX;omega) aw.1 aw.2.1).imp
  rintro v ⟨pv,keep⟩
  have h := keep.stable
  exact ⟨pv,h.tallK g,h.rest,rfl,(keep.reg .x12).trans rr.dst,
    (keep.reg .x2),(keep.reg .x15),(keep.reg .x22)⟩

/-- Height six is retained; height seven is reconstructed from the opposite block. -/
theorem pathP6 : Piece (fun s => TallK s ∧ Six s ∧ CachedCursors s ∧ s.getReg .x5 = 0 ∧ s.getReg .x13 = 0) TallK 3252 3282 (46+46) 27 1 := by
  have code1 : covers 3252 (fieldA32 176 46) = true := by decide +kernel
  have code2 : covers 3269 (fieldBT (176+24) 46) = true := by decide +kernel
  intro s a b u pc gx cur hu aw bw
  obtain ⟨g,six,base,tag,kind⟩ := gx
  have sum : (u+46)/64 + ((u+46)%64+46)/64 = (u+(46+46))/64 := by omega
  have rem : ((u+46)%64+46)%64 = (u+(46+46))%64 := by omega
  rw [show 27+5*((u+(46+46))/64) =
    (11+5*((u+46)/64))+(8+(8+5*(((u+46)%64+46)/64))) by omega]
  have yr : Readable (sixPtr (s.getReg .x19).toNat + 32) := by
    have lim := six.1
    unfold sixPtr Readable
    constructor <;> omega
  have bw1 : Window (b+8*((u+46)/64)) :=
    (bw.next (8*((u+46)/64)) (8*(((u+46)%64+46)/64)) (by omega) (by omega)).front
  refine (field_stepA32 (p := 3252) (d := 176) pc code1 (by omega) hu (by decide) g.2.1 cur base.2
    (aw.field (by omega) (by decide)) (by decide) (by omega) bw.front yr).bind
    (a := 8+(8+5*(((u+46)%64+46)/64))) (b := 1) ?_
  rintro v ⟨pv,⟨both,x6⟩,cv⟩
  have pv : At 3268 v := pv
  have gv : TallK v := both.tallK g
  have ix : Six v := ⟨by rw [both.x19]; exact six.1,
    (congrArg (fun w : Word × Word × Word × Word × Word × Word => w.1) both.hi).trans six.2.1,
    (congrArg (fun w : Word × Word × Word × Word × Word × Word => w.2.2.2.1) both.hi).trans six.2.2⟩
  have alo := aw.1
  have ahi := aw.2.1
  have aal := aw.2.2
  have aw200 : Window (a+200) := ⟨by omega,by omega,by omega⟩
  refine (seven_run pv gv ix (base.1.move both x6 (cv.fast.trans cur.fast.symm)) (both.x5.trans tag) (both.x13.trans kind) cv.fast aw200).bind
    (a:=8+5*(((u+46)%64+46)/64)) (b:=0) ?_
  rintro w ⟨pw,gw,rw',h0w,h12w,x2w,f2,l2⟩
  have cw : CursorX a (b+8*((u+46)/64)) ((u+46)%64) w :=
    ⟨f2.trans cv.fast,l2.trans cv.slow,x2w.trans cv.used⟩
  apply (field_stepBT (p := 3269) (d := 176+24) pw code2 (by omega) (by omega) (by decide) gw.2.1 cw h12w
    aw200 bw1).imp
  rintro z ⟨pz,sz,cz⟩
  have pz : At 3282 z := pz
  refine ⟨pz,sz.tallK gw,both.rest.trans (rw'.trans sz.rest),?_⟩
  rw [← rem,
    show b+8*((u+(46+46))/64) = b+8*((u+46)/64)+8*(((u+46)%64+46)/64) by omega]
  exact cz
theorem pathM8 : Piece TallK TallK 3282 3322 (46+43) 30 0 :=
  pair_pieceM (d := 224) (i := 8) (j := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem pathM10 : Piece TallK TallK 3322 3362 (43+41) 30 0 :=
  pair_pieceM (d := 272) (i := 10) (j := 11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem pathM12 : Piece TallK TallK 3362 3402 (41+39) 30 0 :=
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

theorem pathM14 : Piece TallK TallK 3402 3422 38 15 0 :=
  high_pieceMZ (d := 368) (i := 14) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)

theorem path_tailN : Piece (fun s => TallK s ∧ Six s ∧ CachedCursors s ∧ s.getReg .x5 = 0 ∧ s.getReg .x13 = 0) TallK 3252 3422 383 132 1 :=
  pathP6.join (pathM8.join (pathM10.join (pathM12.join pathM14)))

section sub
private theorem n128 : signExtend12 (BitVec.ofNat 12 3968) = BitVec.ofNat 64 (2^64-128) := by decide
private theorem n256 : signExtend12 (BitVec.ofNat 12 3840) = BitVec.ofNat 64 (2^64-256) := by decide

/-! Rebuild only the selected 32-leaf half. The opposite half uses `pair45`. -/
theorem s3a : Piece (ReadyK 1536) (SrcK 1536) 3118 3120 0 2 0 :=
  chainP (p := 3118) chain3 rfl rfl (by decide +kernel) (by decide) (by decide)
theorem s3b : Piece (SrcK 1536) (ReadyK 1600) 3120 3127 0 21 2 :=
  levelPK (p := 3120) (n := 1) (w := 1536) (by decide +kernel) (by decide) (by decide)
theorem sub3 : Piece (ReadyK 1536) (ReadyK 1600) 3118 3127 0 23 2 :=
  s3a.join s3b
theorem s4a : Piece (ReadyK 1600) (SrcK 1600) 3127 3129 0 2 0 :=
  chainP (p := 3127) chain4 rfl rfl (by decide +kernel) (by decide) (by decide)
theorem s4b : Piece (SrcK 1600) (ReadyK 1728) 3129 3144 0 43 4 :=
  levelPK (p := 3129) (n := 3) (w := 1600) (by decide +kernel) (by decide) (by decide)
theorem s4c : Piece (ReadyK 1728) (SrcK 1728) 3144 3145 0 1 0 :=
  contPK (p := 3144) (w := 1728) (k := 128) (by decide +kernel) n128 (by decide) (by decide) (by decide) (by decide)
/-- Stop after the last trim: the root locator uses the key, not the scratch destination. -/
theorem s4d : Piece (SrcK 1728) (fun s => Low s ∧ Keyed s) 3145 3151 0 20 2 :=
  levelPKN (p := 3145) (n := 1) (w := 1728) (by decide +kernel) (by decide) (by decide)
theorem sub4 : Piece (ReadyK 1600) (fun s => Low s ∧ Keyed s) 3127 3151 0 66 6 :=
  s4a.join (s4b.join (s4c.join s4d))
theorem root2 : Piece (fun s => Low s ∧ Keyed s) (fun s => Low s ∧ ∃ x, RootIn x s) 3151 3153 0 2 0 :=
  chainRootPN (by decide +kernel)
theorem pair23 : Piece (fun s => Low s ∧ ∃ x, RootIn x s) Low 3153 3184 (48+48) 35 2 :=
  rootPairP (d := 80) (c := 1536) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
theorem root4 : Piece Low (fun s => Low s ∧ ∃ x, RootIn x s) 3184 3185 0 1 0 :=
  setRootP (c := 1728) (by decide +kernel) (by decide) (by decide) (by decide)
end sub

/-! The rest of a level-one variant: height-three and height-four hashes, height-two
source, and the inlined 54-word suffix (`pair23`, `root4`, `root_emitA`, `cacheCode`) at `postAt r`. -/
section variants
private theorem n128v : signExtend12 (BitVec.ofNat 12 3968) = BitVec.ofNat 64 (2^64-128) := by decide

def SrcP (w : Nat) (s : MachineState) : Prop :=
  Ready 0 w s ∧ ∃ x, s.getReg .x10 = bv x ∧ x%8=0 ∧ x ≤ 8192

theorem levelP0 {p n w : Nat} (block : covers p (rowsU 64 1 n) = true)
    (wa : w%8=0) (lim : w+32*(n+1) ≤ 8192) :
    Piece (SrcP w) (Ready 0 (w+32*(n+1))) p (p+4*n+3) 0 (11*n+10) (n+1) := by
  intro s a b u pc g cur hu aw bw
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.mul_zero,Nat.add_zero]
  obtain ⟨r,x,hx,xa,xb⟩ := g
  have built := rebuildU (by decide) (by decide) (by decide) n block pc cur
    (row_any x w r.tag hx r.bytes r.dst r.kind) xa wa (by omega) lim
  rw [show (10+1)*n+(9+1) = 11*n+10 by ring,show p+(3+1)*n+(2+1) = p+4*n+3 by ring] at built
  apply built.imp
  rintro t ⟨pt,st,dst,ct,-,-⟩
  exact ⟨pt,r.saved st dst,st.rest,ct⟩

theorem contP0 {p w k c : Nat} (cov : covers p (contJ c) = true)
    (hc : signExtend12 (BitVec.ofNat 12 c) = BitVec.ofNat 64 (2^64-k))
    (le : k ≤ w) (ka : k%8=0) (wa : w%8=0) (lim : w ≤ 8192) :
    Piece (Ready 0 w) (SrcP w) p (p+1) 0 1 0 := by
  intro s a b u pc g cur hu aw bw
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.mul_zero,Nat.add_zero]
  have ok : linearOK s (contJ c) := by
    simp only [contJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have run := straight pc cov ok
  apply run.imp
  rintro _ ⟨pt,rfl⟩
  have st : Stable s (seq s (contJ c)) := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have v : (seq s (contJ c)).getReg .x10 = bv (w-k) := by
    change s.getReg .x12 + signExtend12 (BitVec.ofNat 12 c) = _
    rw [g.dst,hc,show w = (w-k)+k by omega,back_off _ _ (by omega),Nat.add_sub_cancel]
  exact ⟨pt,⟨g.saved st.save (st.x12.trans g.dst),w-k,v,by omega,by omega⟩,st.rest,
    cur.fast,cur.slow,cur.used⟩

theorem levelPN {p n w : Nat} (block : covers p (rowsUN 64 1 n) = true)
    (wa : w%8=0) (lim : w+32*(n+1) ≤ 8192) :
    Piece (SrcP w) Low p (p+4*n+2) 0 (11*n+9) (n+1) := by
  intro s a b u pc g cur hu aw bw
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.mul_zero,Nat.add_zero]
  obtain ⟨r,x,hx,xa,xb⟩ := g
  have built := rebuildUN (by decide) (by decide) (by decide) n block pc cur
    (row_any x w r.tag hx r.bytes r.dst r.kind) xa wa (by omega) lim
  rw [show (10+1)*n+(8+1) = 11*n+9 by ring,show p+(3+1)*n+(1+1) = p+4*n+2 by ring] at built
  apply built.imp
  rintro t ⟨pt,st,ct,-,-⟩
  exact ⟨pt,r.low.keep ⟨st,st.rest.x5⟩,st.rest,ct⟩

theorem v3_code (r : Nat) (h : r < 32) {p : Nat} (hp : p = variantAt r + 47) :
    covers p (rowsU 64 1 1) = true := by
  subst hp; interval_cases r <;> decide +kernel
theorem voct_code (r : Nat) (h : r < 32) {p : Nat} (hp : p = variantAt r + 54) :
    covers p (setX (1024+256*(((r/2)/8) ^^^ 1))) = true := by
  subst hp; interval_cases r <;> decide +kernel
theorem v4b_code (r : Nat) (h : r < 32) {p : Nat} (hp : p = variantAt r + 55) :
    covers p (rowsU 64 1 3) = true := by
  subst hp; interval_cases r <;> decide +kernel
theorem v4c_code (r : Nat) (h : r < 32) {p : Nat} (hp : p = variantAt r + 70) :
    covers p (contJ 3968) = true := by
  subst hp; interval_cases r <;> decide +kernel
theorem v4d_code (r : Nat) (h : r < 32) {p : Nat} (hp : p = variantAt r + 71) :
    covers p (rowsUN 64 1 1) = true := by
  subst hp; interval_cases r <;> decide +kernel
theorem vpair_code (r : Nat) (h : r < 32) {p : Nat} (hp : p = variantAt r + 77) :
    covers p (setX (1024+64*(((r/2)/2) ^^^ 1))) = true := by
  subst hp; interval_cases r <;> decide +kernel

def postAt (r : Nat) := variantAt r + 78
def cacheAt (r : Nat) := postAt r + 47

theorem post_c1 (r : Nat) (h : r < 32) : covers (postAt r) (slotA 80) = true := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem post_op1 (r : Nat) (h : r < 32) : atWord (postAt r+1) = some .ECALL := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem post_tr1 (r : Nat) (h : r < 32) : atWord (postAt r+2) = some (.SH .x12 .x0 22) := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem post_c2 (r : Nat) (h : r < 32) : covers (postAt r+3) (topA 48) = true := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem post_c3 (r : Nat) (h : r < 32) : covers (postAt r+9) tailA = true := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem post_c4 (r : Nat) (h : r < 32) : covers (postAt r+15) (slotB 1536 104) = true := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem post_op2 (r : Nat) (h : r < 32) : atWord (postAt r+17) = some .ECALL := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem post_tr2 (r : Nat) (h : r < 32) : atWord (postAt r+18) = some (.SH .x12 .x0 22) := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem post_c5 (r : Nat) (h : r < 32) : covers (postAt r+19) (topB 48) = true := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem post_c6 (r : Nat) (h : r < 32) : covers (postAt r+25) tailB = true := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem post_root4 (r : Nat) (h : r < 32) : covers (postAt r+31) (setX 1728) = true := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem post_rootA1 (r : Nat) (h : r < 32) : covers (postAt r+32) (slotA 128) = true := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem post_rootAop (r : Nat) (h : r < 32) : atWord (postAt r+33) = some .ECALL := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem post_rootAtr (r : Nat) (h : r < 32) : atWord (postAt r+34) = some (.SH .x12 .x0 22) := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem post_rootA2 (r : Nat) (h : r < 32) : covers (postAt r+35) (topA 48) = true := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem post_rootA3 (r : Nat) (h : r < 32) : covers (postAt r+41) tailA = true := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem cacheAt_code (r : Nat) (h : r < 32) : covers (cacheAt r) cacheCode = true := by
  unfold cacheAt postAt variantAt; interval_cases r <;> decide +kernel
theorem cacheAt_jump (r : Nat) (h : r < 32) : atWord (cacheAt r+6) = some (.JALR .x0 .x1 0) := by
  unfold cacheAt postAt variantAt; interval_cases r <;> decide +kernel

/-- A source address loaded as a constant. -/
theorem setSrcPlain {p c w : Nat} (cov : covers p (setX c) = true) (cs : c%8=0) (cl : c < 2048) :
    Piece (Ready 0 w) (SrcP w) p (p+1) 0 1 0 := by
  intro s a b u pc g cur hu aw bw
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.mul_zero,Nat.add_zero]
  have ok : linearOK s (setX c) := by
    simp only [setX,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have run := straight pc cov ok
  apply run.imp
  rintro _ ⟨pt,rfl⟩
  have st : Stable s (seq s (setX c)) := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have v : (seq s (setX c)).getReg .x10 = bv c := by
    change s.getReg .x0 + signExtend12 (BitVec.ofNat 12 c) = _
    rw [smallOff cl,show s.getReg .x0 = 0#64 from rfl,BitVec.zero_add]
  exact ⟨pt,⟨g.saved st.save (st.x12.trans g.dst),c,v,cs,by omega⟩,st.rest,
    cur.fast,cur.slow,cur.used⟩

theorem oct_lt (q : Nat) (hq : q < 16) : (q/8) ^^^ 1 < 2 :=
  Nat.xor_lt_two_pow (n := 1) (by omega) (by decide)
theorem pair_lt (q : Nat) (hq : q < 16) : (q/2) ^^^ 1 < 8 :=
  Nat.xor_lt_two_pow (n := 3) (by omega) (by decide)

theorem v3b (r : Nat) (hr : r < 32) : Piece (SrcP 1536) (Ready 0 1600) (variantAt r + 47) (variantAt r + 47 + 4*1 + 3) 0 21 2 :=
  levelP0 (p := variantAt r + 47) (n := 1) (w := 1536) (v3_code r hr rfl) (by decide) (by decide)
theorem voct (r : Nat) (hr : r < 32) : Piece (Ready 0 1600) (SrcP 1600) (variantAt r + 47 + 4*1 + 3) (variantAt r + 47 + 4*1 + 3 + 1) 0 1 0 :=
  setSrcPlain (voct_code r hr (by omega)) (by omega) (by have := oct_lt (r/2) (by omega); omega)
theorem v4b (r : Nat) (hr : r < 32) : Piece (SrcP 1600) (Ready 0 1728) (variantAt r + 47 + 4*1 + 3 + 1) (variantAt r + 47 + 4*1 + 3 + 1 + 4*3 + 3) 0 43 4 :=
  levelP0 (p := variantAt r + 47 + 4*1 + 3 + 1) (n := 3) (w := 1600) (v4b_code r hr (by omega)) (by decide) (by decide)
theorem v4c (r : Nat) (hr : r < 32) : Piece (Ready 0 1728) (SrcP 1728) (variantAt r + 47 + 4*1 + 3 + 1 + 4*3 + 3) (variantAt r + 47 + 4*1 + 3 + 1 + 4*3 + 3 + 1) 0 1 0 :=
  contP0 (p := variantAt r + 47 + 4*1 + 3 + 1 + 4*3 + 3) (w := 1728) (k := 128) (v4c_code r hr (by omega)) n128v (by decide) (by decide) (by decide) (by decide)
theorem v4d (r : Nat) (hr : r < 32) : Piece (SrcP 1728) Low (variantAt r + 47 + 4*1 + 3 + 1 + 4*3 + 3 + 1) (variantAt r + 47 + 4*1 + 3 + 1 + 4*3 + 3 + 1 + 4*1 + 2) 0 20 2 :=
  levelPN (p := variantAt r + 47 + 4*1 + 3 + 1 + 4*3 + 3 + 1) (n := 1) (w := 1728) (v4d_code r hr (by omega)) (by decide) (by decide)
theorem vpair (r : Nat) (hr : r < 32) : Piece Low (fun s => Low s ∧ ∃ x, RootIn x s)
    (variantAt r + 47 + 4*1 + 3 + 1 + 4*3 + 3 + 1 + 4*1 + 2) (postAt r) 0 1 0 :=
  setRootP (p := variantAt r + 47 + 4*1 + 3 + 1 + 4*3 + 3 + 1 + 4*1 + 2) (vpair_code r hr (by omega)) (by omega) (by have := pair_lt (r/2) (by omega); omega)
    (by have := pair_lt (r/2) (by omega); omega)

theorem pair23At (r : Nat) (hr : r < 32) :
    Piece (fun s => Low s ∧ ∃ x, RootIn x s) Low (postAt r) (postAt r+31) (48+48) 35 2 :=
  rootPairP (p := postAt r) (d := 80) (c := 1536)
    (post_c1 r hr) (post_op1 r hr) (post_tr1 r hr) (post_c2 r hr) (post_c3 r hr)
    (post_c4 r hr) (post_op2 r hr) (post_tr2 r hr) (post_c5 r hr) (post_c6 r hr)
    (by unfold postAt variantAt; omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem root4At (r : Nat) (hr : r < 32) :
    Piece Low (fun s => Low s ∧ ∃ x, RootIn x s) (postAt r+31) (postAt r+32) 0 1 0 :=
  setRootP (p := postAt r+31) (c := 1728) (post_root4 r hr) (by decide) (by decide) (by decide)

theorem variantPath (r : Nat) (hr : r < 32) :
    Piece SrcQ' (fun s => Low s ∧ ∃ x, RootIn x s) (variantAt r + 47) (postAt r) 0 87 8 :=
  Piece.join (v3b r hr) (Piece.join (voct r hr) (Piece.join (v4b r hr) (Piece.join (v4c r hr)
    (Piece.join (v4d r hr) (vpair r hr)))))
end variants

/-- All four lower fields, including the cached height-five sibling, inlined per variant. -/
theorem lowerPath (r : Nat) (hr : r < 32) :
    Piece (fun s => SrcQ' s ∧ Consts s) (fun s => (Low s ∧ Consts s) ∧ CachedCursors s)
    (variantAt r + 47) 3251 192 175 12 :=
  Piece.join (Piece.keep (Piece.join (variantPath r hr) (Piece.join (pair23At r hr) (root4At r hr))))
    (pair45 (post_rootA1 r hr) (post_rootAop r hr) (post_rootAtr r hr)
      (post_rootA2 r hr) (post_rootA3 r hr) (by unfold postAt variantAt; omega)
      (cacheAt_code r hr) (cacheAt_jump r hr))

/-- The retained path. -/
theorem upperPath : Piece (fun s => (Low s ∧ Consts s) ∧ CachedCursors s) TallK 3251 3422 383 133 1 :=
  Piece.join start_pathK path_tailN

end C19B.Op
