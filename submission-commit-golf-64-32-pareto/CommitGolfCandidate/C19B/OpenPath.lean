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
set_option maxHeartbeats 4000000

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

theorem variantPath (r : Nat) (hr : r < 32) :
    Piece SrcQ' (fun s => Low s ∧ ∃ x, RootIn x s) (variantAt r + 47) (postAt r) 0 87 8 :=
  Piece.join (v3b r hr) (Piece.join (voct r hr) (Piece.join (v4b r hr) (Piece.join (v4c r hr)
    (Piece.join (v4d r hr) (vpair r hr)))))
end variants

/-! ### The position-specialised record suffix

The slow-stream bit position at the end of the level-one variant equals the position at the
record start, so `x23` selects one of 64 regions at words `22080 + 256u`. Inside a region every
shift is an immediate, a spill is present exactly when the field crosses a word boundary, and
`x23` is rewritten once at the end. -/

structure CursorS (a b : Nat) (s : MachineState) : Prop where
  fast : s.getReg .x15 = bv a
  slow : s.getReg .x22 = bv b

def putS (u : Nat) : List Instr := [.SLLI .x2 .x1 (BitVec.ofNat 6 u), .OR .x24 .x24 .x2]
def spillS (u k : Nat) : List Instr :=
  [.SD .x22 .x24 (BitVec.ofNat 12 (8*k)), .SRLI .x24 .x1 (BitVec.ofNat 6 (64-u))]
def slotS (u r k : Nat) : List Instr := if u + r < 64 then [] else spillS u k
def loadA (d : Nat) : List Instr :=
  [.LD .x1 .x27 32, .SD .x15 .x1 (BitVec.ofNat 12 d), .LD .x1 .x27 40, .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x27 56, .SD .x15 .x1 (BitVec.ofNat 12 (d+16)), .LD .x1 .x27 48]
def loadT : List Instr := [.LD .x1 .x12 16, .LD .x3 .x12 24, .SD .x12 .x3 16, .AND .x1 .x1 .x14]
def loadM (d : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 (BitVec.ofNat 12 d), .LD .x1 .x27 8, .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x27 24, .SD .x15 .x1 (BitVec.ofNat 12 (d+16)), .LD .x1 .x27 16, .AND .x1 .x1 .x14]

theorem spill_runS {s : MachineState} {p b u k : Nat} (pc : At p s) (code : covers p (spillS u k) = true)
    (sl : s.getReg .x22 = bv b) (bw : Window (b+8*k)) (bl : 34359738368 ≤ b) (hk : k ≤ 9) :
    Seg s 2 0 (fun v => At (p+2) v ∧ Stable s v ∧ v.getReg .x15 = s.getReg .x15 ∧
      v.getReg .x10 = s.getReg .x10 ∧ v.getReg .x22 = bv b ∧
      v.getReg .x2 = s.getReg .x2 ∧ v.getReg .x27 = s.getReg .x27) := by
  obtain ⟨lo,hi,al⟩ := bw
  have ok := offset8 (i := BitVec.ofNat 12 (8*k)) (x := 8*k) sl (smallOff (by omega)) (by omega) (by omega) (by omega)
  have valid : linearOK s (spillS u k) := by
    simp (disch := decide) only [spillS,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,ok,↓reduceIte]
    simp
  apply (straight pc code valid).imp
  rintro _ ⟨hp,rfl⟩
  have st : Protect s (s.setMem (s.getReg .x22 + signExtend12 (BitVec.ofNat 12 (8*k))) (s.getReg .x24)) :=
    store8 (x := 8*k) (i := BitVec.ofNat 12 (8*k)) sl (smallOff (by omega)) (by omega) (by omega) _
  exact ⟨hp,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,sl,rfl,rfl⟩

/-- The static deposit: shift by the known position, and spill when the word fills. -/
theorem put_runS {s : MachineState} {p b u r k : Nat} (pc : At p s)
    (cov : covers p (putS u ++ slotS u r k) = true) (hu : u < 64) (hr : r < 64)
    (sl : s.getReg .x22 = bv b) (bw : Window (b+8*(k+(u+r)/64))) (bl : 34359738368 ≤ b) (hk : k ≤ 9) :
    Seg s (2+2*((u+r)/64)) 0 (fun v => At (p+2+2*((u+r)/64)) v ∧ Stable s v ∧
      v.getReg .x15 = s.getReg .x15 ∧ v.getReg .x10 = s.getReg .x10 ∧
      v.getReg .x22 = bv b) := by
  rw [covers_append] at cov
  have ok : linearOK s (putS u) := by
    simp only [putS,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have run := straight pc cov.1 ok
  rw [show price (putS u) = 2 from rfl] at run
  refine run.bind (a := 2*((u+r)/64)) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  have pt : At (p+2) (seq s (putS u)) := pt
  have st : Stable s (seq s (putS u)) :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have sl' : (seq s (putS u)).getReg .x22 = bv b := sl
  by_cases lt : u + r < 64
  · simp only [Nat.div_eq_of_lt lt,Nat.mul_zero,Nat.add_zero]
    exact .refl ⟨pt,st,rfl,rfl,sl'⟩
  · have one : (u+r)/64 = 1 := by omega
    simp only [one,Nat.mul_one]
    have cs : covers (p+2) (spillS u k) = true := by
      have c2 := cov.2
      rw [slotS,if_neg lt] at c2
      exact c2
    have bw' : Window (b+8*k) := ⟨by have := bw.1;omega,by have := bw.2.1;omega,by simpa only [Nat.add_mul_mod_self_left] using bw.2.2⟩
    apply (spill_runS pt cs sl' bw' bl hk).imp
    rintro v ⟨pv,sv,v15,v10,v22,_,_⟩
    exact ⟨pv,st.trans sv,v15,v10,v22⟩

/-- A static field: a loader that leaves the payload in `x1`, then the deposit. -/
theorem field_runS {s : MachineState} {p b u r n k : Nat} {load : List Instr}
    (pc : At p s) (cov : covers p (load ++ (putS u ++ slotS u r k)) = true)
    (len : load.length = n) (cost : price load = n) (ok : linearOK s load)
    (st : Stable s (seq s load)) (k15 : (seq s load).getReg .x15 = s.getReg .x15)
    (k10 : (seq s load).getReg .x10 = s.getReg .x10)
    (k22 : (seq s load).getReg .x22 = s.getReg .x22)
    (hu : u < 64) (hr : r < 64) (sl : s.getReg .x22 = bv b) (bw : Window (b+8*(k+(u+r)/64))) (bl : 34359738368 ≤ b) (hk : k ≤ 9) :
    Seg s (n+(2+2*((u+r)/64))) 0 (fun v => At (p+n+2+2*((u+r)/64)) v ∧ Stable s v ∧
      v.getReg .x15 = s.getReg .x15 ∧ v.getReg .x10 = s.getReg .x10 ∧
      v.getReg .x22 = bv b) := by
  rw [covers_append,len] at cov
  have run := straight pc cov.1 ok
  rw [cost,len] at run
  refine run.bind (a := 2+2*((u+r)/64)) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (put_runS pt cov.2 hu hr (k22.trans sl) bw bl hk).imp
  rintro v ⟨pv,sv,v15,v10,v22⟩
  exact ⟨pv,st.trans sv,v15.trans k15,v10.trans k10,v22⟩

theorem loadA_ok {s : MachineState} {a d y : Nat} (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable (y+32)) :
    linearOK s (loadA d) := by
  obtain ⟨hl,yl⟩ := yw
  have hy8 : y % 8 = 0 := by omega
  have r32 := offset8 (i := 32) (x := 32) hy rfl (by omega) hy8 (by decide)
  have r40 := offset8 (i := 40) (x := 40) hy rfl (by omega) hy8 (by decide)
  have r56 := offset8 (i := 56) (x := 56) hy rfl (by omega) hy8 (by decide)
  have r48 := offset8 (i := 48) (x := 48) hy rfl (by omega) hy8 (by decide)
  have w0 : accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d)) 8 = true :=
    fastOk (k := 0) h aw dal ds (by decide) (by decide)
  have w8 := fastOk (k := 8) h aw dal ds (by decide) (by decide)
  have w16 := fastOk (k := 16) h aw dal ds (by decide) (by decide)
  simp (disch := decide) only [loadA,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r32,r40,r56,r48,w0,w8,w16,↓reduceIte]
  simp

theorem frameLA {s : MachineState} {a d : Nat} (h : s.getReg .x15 = bv a)
    (aw : Window (a+d)) (ds : d+24 < 2048) : Protect s (seq s (loadA d)) := by
  intro p _ u
  have ne0 : p ≠ s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d) :=
    fastNe (k := 0) h aw ds (by decide) u
  have ne8 := fastNe (k := 8) h aw ds (by decide) u
  have ne16 := fastNe (k := 16) h aw ds (by decide) u
  simp (disch := decide) only [seq,loadA,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem loadM_ok {s : MachineState} {a d y : Nat} (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable y) :
    linearOK s (loadM d) := by
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 : accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d)) 8 = true :=
    fastOk (k := 0) h aw dal ds (by decide) (by decide)
  have w8 := fastOk (k := 8) h aw dal ds (by decide) (by decide)
  have w16 := fastOk (k := 16) h aw dal ds (by decide) (by decide)
  simp (disch := decide) only [loadM,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem frameLM {s : MachineState} {a d : Nat} (h : s.getReg .x15 = bv a)
    (aw : Window (a+d)) (ds : d+24 < 2048) : Protect s (seq s (loadM d)) := by
  intro p _ u
  have ne0 : p ≠ s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d) :=
    fastNe (k := 0) h aw ds (by decide) u
  have ne8 := fastNe (k := 8) h aw ds (by decide) u
  have ne16 := fastNe (k := 16) h aw ds (by decide) u
  simp (disch := decide) only [seq,loadM,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem loadT_ok {s : MachineState} {A : Nat} (dst : s.getReg .x12 = bv A) (aw : Window A) :
    linearOK s loadT := by
  obtain ⟨_, hi, al⟩ := aw
  have r16 := offset8 (i := 16) (x := 16) dst rfl (by omega) al (by decide)
  have r24 := offset8 (i := 24) (x := 24) dst rfl (by omega) al (by decide)
  simp (disch := decide) only [loadT,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r16,r24,↓reduceIte]
  simp

theorem frameLT {s : MachineState} {A : Nat} (dst : s.getReg .x12 = bv A) (aw : Window A) :
    Protect s (seq s loadT) := by
  intro p lo hi
  have hlo : 34359738368 ≤ A := aw.1
  have hhi : A + 40 ≤ 68719476736 := aw.2.1
  have add16 : bv A + signExtend12 (BitVec.ofNat 12 16) = bv (A+16) := by
    rw [smallOff (by decide)]; exact BitVec.ofNat_add_ofNat _ _
  have ne : p ≠ s.getReg .x12 + signExtend12 (BitVec.ofNat 12 16) := by
    intro e
    rw [dst,add16] at e
    have h := congrArg BitVec.toNat e
    simp only [bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : A+16 < 2^64)] at h
    omega
  simp (disch := decide) only [seq,loadT,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  exact memFar _ _ ne

theorem field_stepSA {p a d b u y r k : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (loadA d ++ (putS u ++ slotS u r k)) = true)
    (hu : u < 64) (small : r < 64) (c : CursorS a b s) (hy : s.getReg .x27 = bv y)
    (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window (b+8*(k+(u+r)/64))) (yw : Readable (y+32)) (bl : 34359738368 ≤ b) (hk : k ≤ 9) :
    Seg s (9+2*((u+r)/64)) 0 (fun v => At (p+9+2*((u+r)/64)) v ∧ Stable s v ∧
      v.getReg .x10 = s.getReg .x10 ∧ CursorS a b v) := by
  refine ((field_runS (n := 7) pc cov rfl rfl (loadA_ok c.fast hy aw dal ds yw)
    ⟨frameLA c.fast aw ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl rfl rfl hu small c.slow bw bl hk).cast (by omega) rfl).imp ?_
  rintro v ⟨pv,sv,v15,v10,v22⟩
  exact ⟨pv,sv,v10,v15.trans c.fast,v22⟩

theorem field_stepSM {p a d b u y r k : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (loadM d ++ (putS u ++ slotS u r k)) = true)
    (hu : u < 64) (small : r < 64) (c : CursorS a b s) (hy : s.getReg .x27 = bv y)
    (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window (b+8*(k+(u+r)/64))) (yw : Readable y) (bl : 34359738368 ≤ b) (hk : k ≤ 9) :
    Seg s (10+2*((u+r)/64)) 0 (fun v => At (p+10+2*((u+r)/64)) v ∧ Stable s v ∧
      v.getReg .x10 = s.getReg .x10 ∧ CursorS a b v) := by
  refine ((field_runS (n := 8) pc cov rfl rfl (loadM_ok c.fast hy aw dal ds yw)
    ⟨frameLM c.fast aw ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl rfl rfl hu small c.slow bw bl hk).cast (by omega) rfl).imp ?_
  rintro v ⟨pv,sv,v15,v10,v22⟩
  exact ⟨pv,sv,v10,v15.trans c.fast,v22⟩

theorem field_stepST {p a d b u r k : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (loadT ++ (putS u ++ slotS u r k)) = true)
    (hu : u < 64) (small : r < 64) (c : CursorS a b s) (dst : s.getReg .x12 = bv (a+d))
    (aw : Window (a+d)) (bw : Window (b+8*(k+(u+r)/64))) (bl : 34359738368 ≤ b) (hk : k ≤ 9) :
    Seg s (6+2*((u+r)/64)) 0 (fun v => At (p+6+2*((u+r)/64)) v ∧ Stable s v ∧
      CursorS a b v) := by
  refine ((field_runS (n := 4) pc cov rfl rfl (loadT_ok dst aw)
    ⟨frameLT dst aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl rfl rfl hu small c.slow bw bl hk).cast (by omega) rfl).imp ?_
  rintro v ⟨pv,sv,v15,_,v22⟩
  exact ⟨pv,sv,v15.trans c.fast,v22⟩

theorem seven_runS {s : MachineState} {p a : Nat} (pc : At p s) (op : atWord p = some .ECALL)
    (g : TallK s) (ix : Six s) (base : BlockCursor s)
    (tag : s.getReg .x5 = 0) (kind : s.getReg .x13 = 0)
    (h15 : s.getReg .x15 = bv a) (aw : Window (a+200)) :
    Seg s 8 1 (fun t => At (p+1) t ∧ TallK t ∧ Stable s t ∧ t.getReg .x12 = bv (a+200) ∧
      t.getReg .x15 = s.getReg .x15 ∧ t.getReg .x22 = s.getReg .x22) := by
  have rr := seven_row h15 base tag g.2.1 kind ix.2.1 ix.2.2
  have lt : (s.getReg .x19).toNat < 16777216 := ix.1
  have half := (xor_parts ((s.getReg .x19).toNat/128)).1
  apply (compressP pc op rr.tag rr.source rr.bytes rr.dst rr.kind
    (by unfold sevenX;omega) aw.2.2 (by unfold sevenX;omega) aw.1 aw.2.1).imp
  rintro v ⟨pv,keep⟩
  have h := keep.stable
  exact ⟨pv,h.tallK g,h,(keep.reg .x12).trans rr.dst,keep.reg .x15,keep.reg .x22⟩

/-- A part of a specialised tail. `n` is the number of slow bits written since the record
start plus the entry position; the code depends on `n % 64`. -/
def PieceS (P Q : MachineState → Prop) (p q n bits cost calls : Nat) : Prop :=
  ∀ {s : MachineState} {a b : Nat}, At p s → P s → CursorS a b s →
   Space a 392 → Space b (8*(n/64+(n%64+bits)/64)) →
   Seg s (cost+2*((n%64+bits)/64)) calls (fun v => At q v ∧ Q v ∧ Rest s v ∧
     CursorS a b v)

theorem PieceS.join {P Q R : MachineState → Prop} {p q r n x y c d g h : Nat}
    (left : PieceS P Q p q n x c g) (right : PieceS Q R q r (n+x) y d h) :
    PieceS P R p r n (x+y) (c+d) (g+h) := by
  intro s a b pc pre cur aw bw
  have t : (n%64+(x+y))/64 = (n%64+x)/64+((n+x)%64+y)/64 := by omega
  have bl : Space b (8*(n/64+(n%64+x)/64)) := ⟨bw.1,by have := bw.2.1;omega,bw.2.2⟩
  have br : Space b (8*((n+x)/64+((n+x)%64+y)/64)) := by
    have e : n/64+(n%64+(x+y))/64 = (n+x)/64+((n+x)%64+y)/64 := by omega
    rw [← e]; exact bw
  have l := left pc pre cur aw bl
  rw [show c+d+2*((n%64+(x+y))/64)=c+2*((n%64+x)/64)+(d+2*(((n+x)%64+y)/64)) by omega]
  refine l.bind ?_
  rintro v ⟨pv,qv,rv,cv⟩
  apply (right pv qv cv aw br).imp
  rintro z ⟨pz,rz,keep,cz⟩
  exact ⟨pz,rz,rv.trans keep,cz⟩

/-- One masked retained height of a specialised tail. -/
theorem high_pieceS {p q n d r : Nat} {i : BitVec 6}
    (code : covers p (highX i ++ (loadM d ++ (putS (n%64) ++ slotS (n%64) r (n/64)))) = true)
    (hq : q = p+13+2*((n%64+r)/64)) (dd : d+24 ≤ 392) (dal : d%8=0) (sm : r < 64) (hn : n ≤ 638) :
    PieceS TallK TallK p q n r 13 0 := by
  intro s a b pc g cur aw bw
  subst hq
  rw [covers_append] at code
  rw [show 13+2*((n%64+r)/64) = 3+(10+2*((n%64+r)/64)) by omega]
  refine (high_locate pc g code.1).bind (a := 10+2*((n%64+r)/64)) (b := 0) ?_
  rintro t ⟨pt,st,_,f1,l1,_,y,hy,yr⟩
  have ct : CursorS a b t := ⟨f1.trans cur.fast,l1.trans cur.slow⟩
  have bw' : Window (b+8*(n/64+(n%64+r)/64)) := ⟨by have := bw.1;omega,by have := bw.2.1;omega,by simpa only [Nat.add_mul_mod_self_left] using bw.2.2⟩
  apply (field_stepSM (p := p+3) pt code.2 (Nat.mod_lt _ (by decide)) sm ct hy (aw.field dd dal)
    dal (by omega) bw' yr bw.1 (by omega)).imp
  rintro v ⟨pv,sv,_,cv⟩
  have stv := st.trans sv
  refine ⟨?_,stv.tallK g,stv.rest,cv⟩
  rw [show p+13+2*((n%64+r)/64) = p+3+10+2*((n%64+r)/64) by omega]
  exact pv

/-- Word `m` (counted without spills) of the tail for position `u`, after `B` slow bits of
the tail. The tail follows the cached field and the heap index of its region. -/
def tailAt (u m B : Nat) :=
  22090 + 256*u + 2*(((u+144)%64+48)/64) + m + 2*((u+B)/64)

theorem tail6_code (u : Nat) (h : u < 64) :
    covers (tailAt u 0 0) (loadA 176 ++ (putS ((u+192)%64) ++ slotS ((u+192)%64) 46 ((u+192)/64))) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail7_call (u : Nat) (h : u < 64) : atWord (tailAt u 9 46) = some .ECALL := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail7_code (u : Nat) (h : u < 64) :
    covers (tailAt u 10 46) (loadT ++ (putS ((u+192+46)%64) ++ slotS ((u+192+46)%64) 46 ((u+192+46)/64))) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail8_code (u : Nat) (h : u < 64) :
    covers (tailAt u 16 92) (highX 8 ++ (loadM 224 ++ (putS ((u+192+(46+46))%64) ++ slotS ((u+192+(46+46))%64) 46 ((u+192+(46+46))/64)))) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail9_code (u : Nat) (h : u < 64) :
    covers (tailAt u 29 138) (highX 9 ++ (loadM 248 ++ (putS ((u+192+(46+46)+46)%64) ++ slotS ((u+192+(46+46)+46)%64) 43 ((u+192+(46+46)+46)/64)))) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail10_code (u : Nat) (h : u < 64) :
    covers (tailAt u 42 181) (highX 10 ++ (loadM 272 ++ (putS ((u+192+(46+46)+46+43)%64) ++ slotS ((u+192+(46+46)+46+43)%64) 43 ((u+192+(46+46)+46+43)/64)))) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail11_code (u : Nat) (h : u < 64) :
    covers (tailAt u 55 224) (highX 11 ++ (loadM 296 ++ (putS ((u+192+(46+46)+46+43+43)%64) ++ slotS ((u+192+(46+46)+46+43+43)%64) 41 ((u+192+(46+46)+46+43+43)/64)))) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail12_code (u : Nat) (h : u < 64) :
    covers (tailAt u 68 265) (highX 12 ++ (loadM 320 ++ (putS ((u+192+(46+46)+46+43+43+41)%64) ++ slotS ((u+192+(46+46)+46+43+43+41)%64) 41 ((u+192+(46+46)+46+43+43+41)/64)))) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail13_code (u : Nat) (h : u < 64) :
    covers (tailAt u 81 306) (highX 13 ++ (loadM 344 ++ (putS ((u+192+(46+46)+46+43+43+41+41)%64) ++ slotS ((u+192+(46+46)+46+43+43+41+41)%64) 39 ((u+192+(46+46)+46+43+43+41+41)/64)))) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail14_code (u : Nat) (h : u < 64) :
    covers (tailAt u 94 345) (highX 14 ++ (loadM 368 ++ (putS ((u+192+(46+46)+46+43+43+41+41+39)%64) ++ slotS ((u+192+(46+46)+46+43+43+41+41+39)%64) 38 ((u+192+(46+46)+46+43+43+41+41+39)/64)))) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tailEnd_code (u : Nat) (h : u < 64) :
    atWord (tailAt u 108 383) = some (.ADDI .x23 .x0 (BitVec.ofNat 12 ((u+383)%64))) := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tailEnd_jump (u : Nat) (h : u < 64) :
    atWord (tailAt u 109 383) =
      some (.JAL .x0 (BitVec.ofNat 21 (2097152 + 13688 - 4*tailAt u 109 383))) := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tailEnd_dest (u : Nat) (h : u < 64) :
    tgt (tailAt u 109 383)
      (signExtend21 (BitVec.ofNat 21 (2097152 + 13688 - 4*tailAt u 109 383))).toNat = some 3422 := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tailEnd_destB (u : Nat) (h : u < 64) :
    (bv (4096 + 4*tailAt u 109 383) +
      signExtend21 (BitVec.ofNat 21 (2097152 + 13688 - 4*tailAt u 109 383))).toNat = 4096 + 4*3422 := by
  unfold tailAt; interval_cases u <;> decide +kernel

/-- Height six is retained; height seven is reconstructed from the opposite block. -/
theorem pathS6 (u : Nat) (hu : u < 64) :
    PieceS (fun s => TallK s ∧ Six s ∧ CachedCursors s ∧ s.getReg .x5 = 0 ∧ s.getReg .x13 = 0) TallK
      (tailAt u 0 0) (tailAt u 16 92) (u+192) (46+46) 23 1 := by
  have code1 := tail6_code u hu
  have op := tail7_call u hu
  have code2 := tail7_code u hu
  intro s a b pc gx cur aw bw
  obtain ⟨g,six,base,tag,kind⟩ := gx
  have um : u%64 = u := Nat.mod_eq_of_lt hu
  rw [show (u+192)%64 = u by omega] at code1
  rw [show (u+192+46)%64 = (u+46)%64 by omega] at code2
  rw [show 23+2*(((u+192)%64+(46+46))/64) =
    (9+2*((u+46)/64))+(8+(6+2*(((u+46)%64+46)/64))) by omega]
  have yr : Readable (sixPtr (s.getReg .x19).toNat + 32) := by
    have lim := six.1
    unfold sixPtr Readable
    constructor <;> omega
  have bw0 : Window (b+8*((u+192)/64+(u+46)/64)) := ⟨by have := bw.1;omega,by have := bw.2.1;omega,by simpa only [Nat.add_mul_mod_self_left] using bw.2.2⟩
  have bw1 : Window (b+8*((u+192+46)/64+(((u+46)%64+46)/64))) :=
    ⟨by have := bw.1;omega,by have := bw.2.1;omega,by simpa only [Nat.add_mul_mod_self_left] using bw.2.2⟩
  refine (field_stepSA (d := 176) pc code1 hu (by decide) cur base.2
    (aw.field (by omega) (by decide)) (by decide) (by omega) bw0 yr bw.1 (by omega)).bind
    (a := 8+(6+2*(((u+46)%64+46)/64))) (b := 1) ?_
  rintro v ⟨pv,both,x10,cv⟩
  have pv : At (tailAt u 9 46) v := by
    rw [show tailAt u 9 46 = tailAt u 0 0 + 9 + 2*((u+46)/64) by unfold tailAt; omega]; exact pv
  have gv : TallK v := both.tallK g
  have ix : Six v := ⟨by rw [both.x19]; exact six.1,
    (congrArg (fun w : Word × Word × Word × Word × Word × Word => w.1) both.hi).trans six.2.1,
    (congrArg (fun w : Word × Word × Word × Word × Word × Word => w.2.2.2.1) both.hi).trans six.2.2⟩
  have alo := aw.1
  have ahi := aw.2.1
  have aal := aw.2.2
  have aw200 : Window (a+200) := ⟨by omega,by omega,by omega⟩
  refine (seven_runS pv op gv ix (base.1.move both x10 (cv.fast.trans cur.fast.symm))
    (both.x5.trans tag) (both.x13.trans kind) cv.fast aw200).bind
    (a := 6+2*(((u+46)%64+46)/64)) (b := 0) ?_
  rintro w ⟨pw,gw,sw,h12w,f2,l2⟩
  have cw : CursorS a b w := ⟨f2.trans cv.fast,l2.trans cv.slow⟩
  have pw : At (tailAt u 10 46) w := by
    rw [show tailAt u 10 46 = tailAt u 9 46 + 1 by unfold tailAt; omega]; exact pw
  apply (field_stepST (d := 200) pw code2 (Nat.mod_lt _ (by decide)) (by decide) cw h12w aw200 bw1 bw.1 (by omega)).imp
  rintro z ⟨pz,sz,cz⟩
  refine ⟨?_,sz.tallK gw,both.rest.trans (sw.rest.trans sz.rest),cz⟩
  rw [show tailAt u 16 92 = tailAt u 10 46 + 6 + 2*(((u+46)%64+46)/64) by unfold tailAt; omega]
  exact pz

theorem tailS8 (u : Nat) (hu : u < 64) :
    PieceS TallK TallK (tailAt u 16 92) (tailAt u 29 138) (u+192+(46+46)) 46 13 0 :=
  high_pieceS (d := 224) (i := 8) (tail8_code u hu) (by unfold tailAt; omega) (by decide) (by decide) (by decide) (by omega)
theorem tailS9 (u : Nat) (hu : u < 64) :
    PieceS TallK TallK (tailAt u 29 138) (tailAt u 42 181) (u+192+(46+46)+46) 43 13 0 :=
  high_pieceS (d := 248) (i := 9) (tail9_code u hu) (by unfold tailAt; omega) (by decide) (by decide) (by decide) (by omega)
theorem tailS10 (u : Nat) (hu : u < 64) :
    PieceS TallK TallK (tailAt u 42 181) (tailAt u 55 224) (u+192+(46+46)+46+43) 43 13 0 :=
  high_pieceS (d := 272) (i := 10) (tail10_code u hu) (by unfold tailAt; omega) (by decide) (by decide) (by decide) (by omega)
theorem tailS11 (u : Nat) (hu : u < 64) :
    PieceS TallK TallK (tailAt u 55 224) (tailAt u 68 265) (u+192+(46+46)+46+43+43) 41 13 0 :=
  high_pieceS (d := 296) (i := 11) (tail11_code u hu) (by unfold tailAt; omega) (by decide) (by decide) (by decide) (by omega)
theorem tailS12 (u : Nat) (hu : u < 64) :
    PieceS TallK TallK (tailAt u 68 265) (tailAt u 81 306) (u+192+(46+46)+46+43+43+41) 41 13 0 :=
  high_pieceS (d := 320) (i := 12) (tail12_code u hu) (by unfold tailAt; omega) (by decide) (by decide) (by decide) (by omega)
theorem tailS13 (u : Nat) (hu : u < 64) :
    PieceS TallK TallK (tailAt u 81 306) (tailAt u 94 345) (u+192+(46+46)+46+43+43+41+41) 39 13 0 :=
  high_pieceS (d := 344) (i := 13) (tail13_code u hu) (by unfold tailAt; omega) (by decide) (by decide) (by decide) (by omega)
theorem tailS14 (u : Nat) (hu : u < 64) :
    PieceS TallK TallK (tailAt u 94 345) (tailAt u 107 383) (u+192+(46+46)+46+43+43+41+41+39) 38 13 0 :=
  high_pieceS (d := 368) (i := 14) (tail14_code u hu) (by unfold tailAt; omega) (by decide) (by decide) (by decide) (by omega)
/-- The nine retained heights of the tail for position `u`. -/
theorem tailS (u : Nat) (hu : u < 64) :
    PieceS (fun s => TallK s ∧ Six s ∧ CachedCursors s ∧ s.getReg .x5 = 0 ∧ s.getReg .x13 = 0) TallK
      (tailAt u 0 0) (tailAt u 107 383) (u+192) 383 114 1 :=
  PieceS.join (pathS6 u hu) (PieceS.join (tailS8 u hu) (PieceS.join (tailS9 u hu)
    (PieceS.join (tailS10 u hu) (PieceS.join (tailS11 u hu) (PieceS.join (tailS12 u hu)
      (PieceS.join (tailS13 u hu) (tailS14 u hu)))))))

/-- One aggregate cursor addition replaces every specialized spill pointer increment. -/
def ptrS (u : Nat) : Instr := .ADDI .x22 .x22 (BitVec.ofNat 12 (8*((u+575)/64)))
theorem tailPtr_code (u : Nat) (h : u < 64) : atWord (tailAt u 107 383) = some (ptrS u) := by
  unfold tailAt ptrS; interval_cases u <;> decide +kernel

/-- The closing position constant and the jump back to the shared record end. -/
def endS (u : Nat) : Instr := .ADDI .x23 .x0 (BitVec.ofNat 12 ((u+383)%64))

theorem endS_x23 (s : MachineState) (u : Nat) :
    (execInstrBr s (endS u)).getReg .x23 = bv ((u+383)%64) := by
  change s.getReg .x0 + signExtend12 (BitVec.ofNat 12 ((u+383)%64)) = _
  rw [smallOff (by omega),show s.getReg .x0 = 0#64 from rfl,BitVec.zero_add]

theorem endS_stable (s : MachineState) (u : Nat) : Stable s (execInstrBr s (endS u)) :=
  ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ptrS_stable (s : MachineState) (u : Nat) : Stable s (execInstrBr s (ptrS u)) :=
  ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem tail_ptrS {s : MachineState} {u a b : Nat} (hu : u < 64) (pc : At (tailAt u 107 383) s)
    (c : CursorS a b s) :
    Seg s 1 0 (fun v => At (tailAt u 108 383) v ∧ Stable s v ∧ CursorS a (b+8*((u+575)/64)) v) := by
  let t := execInstrBr s (ptrS u)
  apply (ord pc (tailPtr_code u hu) (by simp [ptrS]) (t := t) rfl rfl (by simp [ptrS,instructionCycles]) rfl).imp
  rintro v rfl
  have next : At (tailAt u 108 383) t := by
    have nx : At (tailAt u 107 383 + 1) t := pc_next pc (by unfold tailAt; omega)
    rw [show tailAt u 108 383 = tailAt u 107 383 + 1 by unfold tailAt; omega]; exact nx
  refine ⟨next,ptrS_stable s u,c.fast,?_⟩
  change s.getReg .x22 + signExtend12 (BitVec.ofNat 12 (8*((u+575)/64))) = bv _
  rw [c.slow,smallOff (by omega)]
  exact BitVec.ofNat_add_ofNat _ _

theorem tail_endS {s : MachineState} {u a b : Nat} (hu : u < 64) (pc : At (tailAt u 108 383) s)
    (c : CursorS a b s) :
    Seg s 2 0 (fun v => At 3422 v ∧ Stable s v ∧ Cursor a b ((u+383)%64) v) := by
  let t := execInstrBr s (endS u)
  have set : Seg s 1 0 (fun v => v = t) :=
    ord pc (tailEnd_code u hu) (by simp) (t := t) rfl rfl (by simp [ptrS,instructionCycles]) rfl
  refine set.bind (a := 1) (b := 0) ?_
  rintro _ rfl
  have pt : At (tailAt u 109 383) t := by
    have nx : At (tailAt u 108 383 + 1) t := pc_next pc (by unfold tailAt; omega)
    rw [show tailAt u 109 383 = tailAt u 108 383 + 1 by unfold tailAt; omega]; exact nx
  apply (jumpR pt (tailEnd_jump u hu) (tailEnd_dest u hu)).imp
  rintro v ⟨pv,same⟩
  have m15 : t.getReg .x15 = bv a := c.fast
  have m22 : t.getReg .x22 = bv b := c.slow
  exact ⟨pv,(endS_stable s u).trans same.stable,(same.reg .x15).trans m15,(same.reg .x22).trans m22,
    (same.reg .x23).trans (endS_x23 s u)⟩

/-! ### The position-specialised lower fields

The dispatch on the slow position happens once, at the end of the level-one variant. The three
rebuilt roots (heights two to four) and the cached height-five field are then deposited with
immediate shifts as well. `x2` keeps the base of the selected region until the cache arm has
returned, so the roots use `x3` as their shift temporary. -/

/-- The top-word reader of a root and its static deposit. -/
def topT (u : Nat) : List Instr :=
  [.LD .x1 .x12 16, .LD .x3 .x12 24, .SD .x12 .x3 16,
   .SLLI .x3 .x1 (BitVec.ofNat 6 u), .OR .x24 .x24 .x3]
/-- The copy of the cached height-five node and its static deposit. -/
def topC (d u : Nat) : List Instr :=
  [.LD .x1 .x3 0, .SD .x15 .x1 (BitVec.ofNat 12 d), .LD .x1 .x3 8, .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x3 24, .SD .x15 .x1 (BitVec.ofNat 12 (d+16)), .LD .x1 .x3 16,
   .SLLI .x2 .x1 (BitVec.ofNat 6 u), .OR .x24 .x24 .x2]

/-- A static field: a straight part that stores the fast words and deposits the payload held
in `x1`, then the spill when the slow word fills. -/
theorem field_runG {s : MachineState} {p b u r n k : Nat} {top : List Instr}
    (pc : At p s) (cov : covers p (top ++ slotS u r k) = true)
    (len : top.length = n) (cost : price top = n) (ok : linearOK s top)
    (st : Stable s (seq s top)) (hu : u < 64) (hr : r < 64)
    (sl : (seq s top).getReg .x22 = bv b) (bw : Window (b+8*(k+(u+r)/64))) (bl : 34359738368 ≤ b) (hk : k ≤ 9) :
    Seg s (n+2*((u+r)/64)) 0 (fun v => At (p+n+2*((u+r)/64)) v ∧ Stable s v ∧
      v.getReg .x15 = (seq s top).getReg .x15 ∧ v.getReg .x10 = (seq s top).getReg .x10 ∧
      v.getReg .x2 = (seq s top).getReg .x2 ∧ v.getReg .x27 = (seq s top).getReg .x27 ∧
      v.getReg .x22 = bv b) := by
  rw [covers_append,len] at cov
  have run := straight pc cov.1 ok
  rw [cost,len] at run
  refine run.bind (a := 2*((u+r)/64)) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  by_cases lt : u + r < 64
  · simp only [Nat.div_eq_of_lt lt,Nat.mul_zero,Nat.add_zero]
    exact .refl ⟨pt,st,rfl,rfl,rfl,rfl,sl⟩
  · have one : (u+r)/64 = 1 := by omega
    simp only [one,Nat.mul_one]
    have cs : covers (p+n) (spillS u k) = true := by
      have c2 := cov.2
      rw [slotS,if_neg lt] at c2
      exact c2
    apply (spill_runS pt cs sl (by exact ⟨by omega,by have := bw.2.1;omega,by simpa only [Nat.add_mul_mod_self_left] using bw.2.2⟩) bl hk).imp
    rintro v ⟨pv,sv,v15,v10,v22,v2,v27⟩
    exact ⟨pv,st.trans sv,v15,v10,v2,v27,v22⟩

theorem topT_ok {s : MachineState} {y : Nat} (u : Nat) (dst : s.getReg .x12 = bv y)
    (yw : Window y) : linearOK s (topT u) := by
  obtain ⟨_,hi,al⟩ := yw
  have r16 := offset8 (i := 16) (x := 16) dst rfl (by omega) al (by decide)
  have r24 := offset8 (i := 24) (x := 24) dst rfl (by omega) al (by decide)
  simp (disch := decide) only [topT,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r16,r24,↓reduceIte]
  simp

theorem topT_frame {s : MachineState} {y : Nat} (u : Nat) (dst : s.getReg .x12 = bv y)
    (yw : Window y) : Protect s (seq s (topT u)) := by
  obtain ⟨lo,hi,_⟩ := yw
  have st : Protect s (s.setMem (s.getReg .x12 + signExtend12 16) (s.getMem (s.getReg .x12 + signExtend12 24))) :=
    store8 (x := 16) dst rfl (by omega) (by omega) _
  intro p l h
  simp (disch := decide) only [seq,topT,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  exact st p l h

theorem topC_ok {s : MachineState} {a d y : Nat} (u : Nat) (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x3 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable y) :
    linearOK s (topC d u) := by
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 : accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d)) 8 = true :=
    fastOk (k := 0) h aw dal ds (by decide) (by decide)
  have w8 := fastOk (k := 8) h aw dal ds (by decide) (by decide)
  have w16 := fastOk (k := 16) h aw dal ds (by decide) (by decide)
  simp (disch := decide) only [topC,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem topC_frame {s : MachineState} {a d : Nat} (u : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window (a+d)) (ds : d+24 < 2048) : Protect s (seq s (topC d u)) := by
  intro p _ lt
  have ne0 : p ≠ s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d) :=
    fastNe (k := 0) h aw ds (by decide) lt
  have ne8 := fastNe (k := 8) h aw ds (by decide) lt
  have ne16 := fastNe (k := 16) h aw ds (by decide) lt
  simp (disch := decide) only [seq,topC,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

/-- A root in a specialised suffix: the slot, the compression, its trim, the top-word reader
and the static deposit. -/
theorem rootS_seg {s : MachineState} {p a b v d x k : Nat}
    (pc : At p s) (c1 : covers p (slotA d) = true) (op : atWord (p+1) = some .ECALL)
    (tr : atWord (p+2) = some (.SH .x12 .x0 22))
    (c2 : covers (p+3) (topT v ++ slotS v 48 k) = true)
    (hv : v < 64) (cur : CursorS a b s) (inp : RootIn x s)
    (aw : Window (a+d)) (ds : d < 2048) (bw : Window (b+8*(k+(v+48)/64))) (bl : 34359738368 ≤ b) (hk : k ≤ 9) :
    Seg s (15+2*((v+48)/64)) 1 (fun t => At (p+8+2*((v+48)/64)) t ∧ Keep s t ∧
      t.getReg .x2 = s.getReg .x2 ∧ CursorS a b t) := by
  have ok1 : linearOK s (slotA d) := by
    simp only [slotA,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  refine ((straight pc c1 ok1).bind (a := 8+(1+(5+2*((v+48)/64)))) (b := 1+(0+0)) ?_).cast
    (by rw [show price (slotA d) = 1 from rfl]; omega) rfl
  rintro t ⟨pt,rfl⟩
  have y12 : (seq s (slotA d)).getReg .x12 = bv (a+d) := slot_value cur.fast ds
  obtain ⟨wlo,whi,wal⟩ := aw
  refine (compressP (y := a+d) pt op inp.tag inp.src inp.bytes y12 inp.kind inp.xa wal
    (by have := inp.xb; omega) wlo (by omega)).bind (a := 1+(5+2*((v+48)/64))) (b := 0+0) ?_
  rintro t' ⟨pt',g1⟩
  have y12' : t'.getReg .x12 = bv (a+d) := (g1.reg _).trans y12
  refine (trimP pt' tr y12' wal wlo (by omega)).bind (a := 5+2*((v+48)/64)) (b := 0) ?_
  rintro t'' ⟨pt'',g2⟩
  have g := g1.trans g2
  have y12'' : t''.getReg .x12 = bv (a+d) := (g.reg _).trans y12
  have k3 : Stable t'' (seq t'' (topT v)) :=
    ⟨topT_frame v y12'' ⟨wlo,whi,wal⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have sl : (seq t'' (topT v)).getReg .x22 = bv b := (g.reg .x22).trans cur.slow
  apply (field_runG (n := 5) pt'' c2 rfl rfl (topT_ok v y12'' ⟨wlo,whi,wal⟩) k3 hv (by decide)
    sl bw bl hk).imp
  rintro w ⟨pw,sw,w15,_,w2,_,w22⟩
  have k1 : Keep s (seq s (slotA d)) :=
    ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
  refine ⟨?_,k1.trans (g.keepR.trans sw.keepR),w2.trans (g.reg .x2),
    w15.trans ((g.reg .x15).trans cur.fast),w22⟩
  rw [show p+8+2*((v+48)/64) = p+3+5+2*((v+48)/64) by omega]
  exact pw

/-- The source address of the next root, a constant scratch offset. -/
theorem setS_seg {s : MachineState} {p a b c : Nat} (pc : At p s) (cov : covers p (setX c) = true)
    (lo : Low s) (cur : CursorS a b s) (cs : c%8=0) (cb : 0+c+64 ≤ 8192) (cl : c < 2048) :
    Seg s 1 0 (fun t => At (p+1) t ∧ Keep s t ∧ t.getReg .x2 = s.getReg .x2 ∧ CursorS a b t ∧
      RootIn (0+c) t) := by
  have ok : linearOK s (setX c) := by
    simp only [setX,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  apply (straight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  have st : Stable s (seq s (setX c)) :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have x10 : (seq s (setX c)).getReg .x10 = bv (0+c) := by
    change s.getReg .x0 + signExtend12 (BitVec.ofNat 12 c) = _
    rw [lo.base,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  exact ⟨pt,st.keepR,rfl,⟨cur.fast,cur.slow⟩,st.x5.trans lo.tag,x10,st.x11.trans lo.bytes,
    st.x13.trans lo.kind,by omega,by omega⟩

/-- The cache dispatch, the selected arm with its hash and trim, and the return to the
continuation of slow position `u`. -/
theorem cachedS {s : MachineState} {a b u p : Nat} (pc : At p s)
    (code : covers p cacheCode = true) (jump : atWord (p+6) = some (.JALR .x0 .x1 0))
    (lo : Low s) (k : Consts s) (cur : CursorS a b s) (hu : u < 64)
    (x2 : s.getReg .x2 = (bv u <<< (10:Nat)) + 92160#64) (aw : Space a 392) :
    Seg s 24 1 (fun t => At (contAt u) t ∧ Keep s t ∧ CachedCursors t ∧ CursorS a b t ∧
      t.getReg .x3 = bv (chosenAt (a+200) (s.getReg .x19).toNat)) := by
  let i := (s.getReg .x19).toNat
  let t := cacheState s
  have hi : i < 16777216 := lo.idx
  obtain ⟨x,y,r⟩ := cache_regs lo k cur.fast
  have alo := aw.1
  have ahi := aw.2.1
  have aal := aw.2.2
  have row : Row (twins (i/64)) (a+200) (t.getReg .x6).toNat t := row_any _ _ lo.tag x lo.bytes y lo.kind
  have dispatch := cache_seg pc code jump k.x4
  refine (dispatch.bind (a := 8+(1+2)) (b := 1+(0+0)) ?_).cast rfl rfl
  rintro _ rfl
  have pt : At (armHash i) t := cache_at s
  refine (compressP (p := armHash i) pt (arm_hash i) row.tag row.source row.bytes row.dst row.kind
    (by unfold twins;omega) (by omega) (by unfold twins;omega) (by omega) (by omega)).bind
    (a := 1+2) (b := 0+0) ?_
  rintro v ⟨pv,kv⟩
  refine (trimP pv (arm_sh i) (row.move kv).dst (by omega) (by omega) (by omega)).bind
    (a := 2) (b := 0) ?_
  rintro w ⟨pw,kw⟩
  have keep := kv.trans kw
  have e19 : w.getReg .x19 = s.getReg .x19 := keep.reg .x19
  have pw' : At (armHash (w.getReg .x19).toNat + 2) w := by rw [e19]; exact pw
  have x2w : w.getReg .x2 = (bv u <<< (10:Nat)) + 92160#64 := (keep.reg .x2).trans x2
  apply (arm_tail hu pw' x2w).seg.imp
  rintro _ rfl
  have pj : At (contAt u) (sevenRoute (contAt u) w) :=
    sevenRoute_at _ (by unfold contAt; omega) w
  have kr : Keep w (sevenRoute (contAt u) w) :=
    ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
  have stR : Stable (sevenRoute (contAt u) w) (sevenRoute (contAt u) w) :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨pj,(cache_keep s).trans (keep.keepR.trans kr),
    cached_cursors lo k keep stR rfl rfl rfl,
    ⟨(keep.reg .x15).trans cur.fast,(keep.reg .x22).trans cur.slow⟩,(keep.reg .x3).trans r⟩

/-- The cached height-five field: three words copied through `x3`, then the static deposit. -/
theorem writerS {s : MachineState} {p a b u y k : Nat} (pc : At p s)
    (cov : covers p (topC 152 u ++ slotS u 48 k) = true) (hu : u < 64) (cur : CursorS a b s)
    (hy : s.getReg .x3 = bv y) (aw : Space a 392) (bw : Window (b+8*(k+(u+48)/64))) (yw : Readable y) (bl : 34359738368 ≤ b) (hk : k ≤ 9) :
    Seg s (9+2*((u+48)/64)) 0 (fun v => At (p+9+2*((u+48)/64)) v ∧ Stable s v ∧
      v.getReg .x10 = s.getReg .x10 ∧ v.getReg .x27 = s.getReg .x27 ∧
      CursorS a b v) := by
  have awd : Window (a+152) := aw.field (by decide) (by decide)
  have st : Stable s (seq s (topC 152 u)) :=
    ⟨topC_frame u cur.fast awd (by decide),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have sl : (seq s (topC 152 u)).getReg .x22 = bv b := cur.slow
  apply (field_runG (n := 9) pc cov rfl rfl
    (topC_ok u cur.fast hy awd (by decide) (by decide) yw) st hu (by decide) sl bw bl hk).imp
  rintro v ⟨pv,sv,v15,v10,_,v27,v22⟩
  exact ⟨pv,sv,v10,v27,v15.trans cur.fast,v22⟩

/-- The heap index of the leaf, at the position-specific word before a tail. -/
theorem tagS {s : MachineState} {p : Nat} (pc : At p s) (code : covers p tagPathC = true)
    (g : (Low s ∧ Consts s) ∧ CachedCursors s) :
    Seg s 1 0 (fun v => At (p+1) v ∧
      (TallK v ∧ Six v ∧ CachedCursors v ∧ v.getReg .x5 = 0 ∧ v.getReg .x13 = 0) ∧
      Rest s v ∧ v.getReg .x15 = s.getReg .x15 ∧ v.getReg .x22 = s.getReg .x22) := by
  have ok : linearOK s tagPathC := by
    simp only [tagPathC,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  apply (straight pc code ok).imp
  rintro _ ⟨pt,rfl⟩
  obtain ⟨⟨g,k⟩,base⟩ := g
  refine ⟨pt,⟨⟨⟨g.trap,?_⟩,g.bytes,k.1,k.2.1,k.x7⟩,⟨g.idx,k.x4,k.x8⟩,base,g.tag,g.kind⟩,
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  change (s.getReg .x30 + s.getReg .x19).toNat < _
  rw [BitVec.toNat_add,k.x30,BitVec.toNat_ofNat,two_pow_64]
  have := g.idx;omega

/-! Words of a region. The three roots and the cache dispatch start at `suffAt u 0 0`; the
cached field, the heap index and the tail start at `contAt u`. `B` counts the slow bits
written since the record start. -/
def suffAt (u m B : Nat) := 22240 + 256*u + m + 2*((u+B)/64)
def tagAt (u : Nat) := 22089 + 256*u + 2*(((u+144)%64+48)/64)

theorem suff1_slot (u : Nat) (h : u < 64) : covers (suffAt u 0 0) (slotA 80) = true := by
  unfold suffAt; interval_cases u <;> decide +kernel
theorem suff1_call (u : Nat) (h : u < 64) : atWord (suffAt u 0 0 + 1) = some .ECALL := by
  unfold suffAt; interval_cases u <;> decide +kernel
theorem suff1_trim (u : Nat) (h : u < 64) :
    atWord (suffAt u 0 0 + 2) = some (.SH .x12 .x0 22) := by
  unfold suffAt; interval_cases u <;> decide +kernel
theorem suff1_top (u : Nat) (h : u < 64) :
    covers (suffAt u 0 0 + 3) (topT (u%64) ++ slotS (u%64) 48 (u/64)) = true := by
  unfold suffAt; interval_cases u <;> decide +kernel
theorem suff2_set (u : Nat) (h : u < 64) : covers (suffAt u 8 48) (setX 1536) = true := by
  unfold suffAt; interval_cases u <;> decide +kernel
theorem suff2_slot (u : Nat) (h : u < 64) : covers (suffAt u 9 48) (slotA 104) = true := by
  unfold suffAt; interval_cases u <;> decide +kernel
theorem suff2_call (u : Nat) (h : u < 64) : atWord (suffAt u 9 48 + 1) = some .ECALL := by
  unfold suffAt; interval_cases u <;> decide +kernel
theorem suff2_trim (u : Nat) (h : u < 64) :
    atWord (suffAt u 9 48 + 2) = some (.SH .x12 .x0 22) := by
  unfold suffAt; interval_cases u <;> decide +kernel
theorem suff2_top (u : Nat) (h : u < 64) :
    covers (suffAt u 9 48 + 3) (topT ((u+48)%64) ++ slotS ((u+48)%64) 48 ((u+48)/64)) = true := by
  unfold suffAt; interval_cases u <;> decide +kernel
theorem suff3_set (u : Nat) (h : u < 64) : covers (suffAt u 17 96) (setX 1728) = true := by
  unfold suffAt; interval_cases u <;> decide +kernel
theorem suff3_slot (u : Nat) (h : u < 64) : covers (suffAt u 18 96) (slotA 128) = true := by
  unfold suffAt; interval_cases u <;> decide +kernel
theorem suff3_call (u : Nat) (h : u < 64) : atWord (suffAt u 18 96 + 1) = some .ECALL := by
  unfold suffAt; interval_cases u <;> decide +kernel
theorem suff3_trim (u : Nat) (h : u < 64) :
    atWord (suffAt u 18 96 + 2) = some (.SH .x12 .x0 22) := by
  unfold suffAt; interval_cases u <;> decide +kernel
theorem suff3_top (u : Nat) (h : u < 64) :
    covers (suffAt u 18 96 + 3) (topT ((u+96)%64) ++ slotS ((u+96)%64) 48 ((u+96)/64)) = true := by
  unfold suffAt; interval_cases u <;> decide +kernel
theorem suffC_code (u : Nat) (h : u < 64) : covers (suffAt u 26 144) cacheCode = true := by
  unfold suffAt; interval_cases u <;> decide +kernel
theorem suffC_jump (u : Nat) (h : u < 64) :
    atWord (suffAt u 26 144 + 6) = some (.JALR .x0 .x1 0) := by
  unfold suffAt; interval_cases u <;> decide +kernel
theorem cont_code (u : Nat) (h : u < 64) :
    covers (contAt u) (topC 152 ((u+144)%64) ++ slotS ((u+144)%64) 48 ((u+144)/64)) = true := by
  unfold contAt; interval_cases u <;> decide +kernel
theorem tag_code (u : Nat) (h : u < 64) : covers (tagAt u) tagPathC = true := by
  unfold tagAt; interval_cases u <;> decide +kernel

/-- Inside a suffix `x2` holds the base of the region selected by the slow position. -/
def BaseU (u : Nat) (s : MachineState) : Prop :=
  s.getReg .x2 = (bv u <<< (10:Nat)) + 92160#64
def RootU (u : Nat) (s : MachineState) : Prop :=
  ((Low s ∧ ∃ x, RootIn x s) ∧ Consts s) ∧ BaseU u s
def LowU (u : Nat) (s : MachineState) : Prop := (Low s ∧ Consts s) ∧ BaseU u s
/-- After the arm: the cursors of the cached writers and the source of the height-five field. -/
def CachedU (s : MachineState) : Prop :=
  ((Low s ∧ Consts s) ∧ CachedCursors s) ∧ ∃ y, s.getReg .x3 = bv y ∧ Readable y

theorem PieceS.shift {P Q : MachineState → Prop} {p q n m bits cost calls : Nat}
    (h : PieceS P Q p q n bits cost calls) (e : m = n) :
    PieceS P Q p q m bits cost calls := by
  intro s a b pc pre cur aw bw
  subst m
  exact h pc pre cur aw bw

/-- A rebuilt root of a suffix as a piece. -/
theorem rootPS {u p q n v d : Nat}
    (c1 : covers p (slotA d) = true) (op : atWord (p+1) = some .ECALL)
    (tr : atWord (p+2) = some (.SH .x12 .x0 22))
    (c2 : covers (p+3) (topT v ++ slotS v 48 (n/64)) = true)
    (hn : n%64 = v) (hq : q = p+8+2*((v+48)/64)) (dd : d+24 ≤ 392) (dal : d%8=0) (hn' : n ≤ 638) :
    PieceS (RootU u) (LowU u) p q n 48 15 1 := by
  intro s a b pc g cur aw bw
  obtain ⟨⟨⟨lo,x,inp⟩,k⟩,base⟩ := g
  subst hq
  rw [hn] at bw ⊢
  have hv : v < 64 := by rw [← hn]; exact Nat.mod_lt _ (by decide)
  apply (rootS_seg pc c1 op tr c2 hv cur inp (aw.field dd dal) (by omega) ⟨by have := bw.1;omega,by have := bw.2.1;omega,by simpa only [Nat.add_mul_mod_self_left] using bw.2.2⟩ bw.1 (by omega)).imp
  rintro t ⟨pt,kt,x2,ct⟩
  exact ⟨pt,⟨⟨lo.keep kt,k.move kt.save.rest⟩,x2.trans base⟩,kt.save.rest,ct⟩

/-- A constant source address as a piece. -/
theorem setPS {u p n c : Nat} (cov : covers p (setX c) = true) (cs : c%8=0)
    (cb : 0+c+64 ≤ 8192) (cl : c < 2048) :
    PieceS (LowU u) (RootU u) p (p+1) n 0 1 0 := by
  intro s a b pc g cur aw bw
  obtain ⟨⟨lo,k⟩,base⟩ := g
  have z : n%64/64 = 0 := by omega
  simp only [Nat.add_zero,z,Nat.mul_zero]
  apply (setS_seg pc cov lo cur cs cb cl).imp
  rintro t ⟨pt,kt,x2,ct,inp⟩
  exact ⟨pt,⟨⟨⟨lo.keep kt,_,inp⟩,k.move kt.save.rest⟩,x2.trans base⟩,kt.save.rest,ct⟩

/-- The cache dispatch and the arm as a piece ending at the continuation. -/
theorem cachedPS {u p n : Nat} (hu : u < 64) (code : covers p cacheCode = true)
    (jump : atWord (p+6) = some (.JALR .x0 .x1 0)) :
    PieceS (LowU u) CachedU p (contAt u) n 0 24 1 := by
  intro s a b pc g cur aw bw
  obtain ⟨⟨lo,k⟩,base⟩ := g
  have z : n%64/64 = 0 := by omega
  simp only [Nat.add_zero,z,Nat.mul_zero]
  have hi : (s.getReg .x19).toNat < 16777216 := lo.idx
  have alo := aw.1
  have ahi := aw.2.1
  have aal := aw.2.2
  have read : Readable (chosenAt (a+200) (s.getReg .x19).toNat) := by
    unfold chosenAt Readable spare; split <;> constructor <;> omega
  apply (cachedS pc code jump lo k cur hu base aw).imp
  rintro t ⟨pt,kt,cc,ct,x3⟩
  exact ⟨pt,⟨⟨⟨lo.keep kt,k.move kt.save.rest⟩,cc⟩,_,x3,read⟩,kt.save.rest,ct⟩

/-- The cached height-five field as a piece. -/
theorem writerPS {u n : Nat} (hu : u < 64) (hn : n = u+144) :
    PieceS CachedU (fun s => (Low s ∧ Consts s) ∧ CachedCursors s) (contAt u) (tagAt u) n 48 9 0 := by
  intro s a b pc g cur aw bw
  obtain ⟨⟨⟨lo,k⟩,base⟩,y,hy,yr⟩ := g
  subst n
  apply (writerS pc (cont_code u hu) (Nat.mod_lt _ (by decide)) cur hy aw ⟨by have := bw.1;omega,by have := bw.2.1;omega,by simpa only [Nat.add_mul_mod_self_left] using bw.2.2⟩ yr bw.1 (by omega)).imp
  rintro v ⟨pv,sv,v10,v27,cv⟩
  refine ⟨?_,⟨⟨lo.keep sv.keepR,k.move sv.rest⟩,
    ⟨base.1.move sv v10 (cv.fast.trans cur.fast.symm),by rw [v27,sv.x19]; exact base.2⟩⟩,
    sv.rest,cv⟩
  rw [show tagAt u = contAt u + 9 + 2*(((u+144)%64+48)/64) by unfold tagAt contAt; omega]
  exact pv

/-- The heap index as a piece. -/
theorem tagPS {u n : Nat} (hu : u < 64) :
    PieceS (fun s => (Low s ∧ Consts s) ∧ CachedCursors s)
      (fun s => TallK s ∧ Six s ∧ CachedCursors s ∧ s.getReg .x5 = 0 ∧ s.getReg .x13 = 0)
      (tagAt u) (tagAt u + 1) n 0 1 0 := by
  intro s a b pc g cur aw bw
  have z : n%64/64 = 0 := by omega
  simp only [Nat.add_zero,z,Nat.mul_zero]
  apply (tagS pc (tag_code u hu) g).imp
  rintro v ⟨pv,gv,rv,v15,v22⟩
  exact ⟨pv,gv,rv,v15.trans cur.fast,v22.trans cur.slow⟩

theorem PieceS.to {P Q : MachineState → Prop} {p q q' n bits cost calls : Nat}
    (h : PieceS P Q p q n bits cost calls) (e : q = q') : PieceS P Q p q' n bits cost calls :=
  e ▸ h

/-- The whole record suffix for slow position `u`: three rebuilt roots, the cached field, the
heap index and the nine retained heights, every deposit with an immediate shift. -/
theorem suffixS (u : Nat) (hu : u < 64) :
    PieceS (RootU u) TallK (suffAt u 0 0) (tailAt u 107 383) u 575 195 5 :=
  PieceS.join (rootPS (u := u) (p := suffAt u 0 0) (q := suffAt u 8 48) (n := u) (v := u%64) (d := 80)
      (suff1_slot u hu) (suff1_call u hu) (suff1_trim u hu) (suff1_top u hu)
      rfl (by unfold suffAt; omega) (by decide) (by decide) (by omega))
  (PieceS.join (PieceS.to (setPS (u := u) (p := suffAt u 8 48) (n := u+48) (c := 1536) (suff2_set u hu)
      (by decide) (by decide) (by decide)) (show suffAt u 8 48 + 1 = suffAt u 9 48 by unfold suffAt; omega))
  (PieceS.join (rootPS (u := u) (p := suffAt u 9 48) (q := suffAt u 17 96) (n := u+48+0)
      (v := (u+48)%64) (d := 104)
      (suff2_slot u hu) (suff2_call u hu) (suff2_trim u hu) (suff2_top u hu)
      (by omega) (by unfold suffAt; omega) (by decide) (by decide) (by omega))
  (PieceS.join (PieceS.to (setPS (u := u) (p := suffAt u 17 96) (n := u+48+0+48) (c := 1728) (suff3_set u hu)
      (by decide) (by decide) (by decide)) (show suffAt u 17 96 + 1 = suffAt u 18 96 by unfold suffAt; omega))
  (PieceS.join (rootPS (u := u) (p := suffAt u 18 96) (q := suffAt u 26 144) (n := u+48+0+48+0)
      (v := (u+96)%64) (d := 128)
      (suff3_slot u hu) (suff3_call u hu) (suff3_trim u hu) (suff3_top u hu)
      (by omega) (by unfold suffAt; omega) (by decide) (by decide) (by omega))
  (PieceS.join (cachedPS (n := u+48+0+48+0+48) hu (suffC_code u hu) (suffC_jump u hu))
  (PieceS.join (writerPS (n := u+48+0+48+0+48+0) hu (by omega))
  (PieceS.join (PieceS.to (tagPS (u := u) (n := u+48+0+48+0+48+0+48) hu)
      (show tagAt u + 1 = tailAt u 0 0 by unfold tagAt tailAt; omega))
    (PieceS.shift (m := u+48+0+48+0+48+0+48+0) (tailS u hu) (by omega)))))))))

/-- The dispatch at the end of a level-one variant: `x2` becomes the base of the region for
the slow position and stays there until the cache arm has returned. -/
def selU : List Instr := [.SLLI .x2 .x23 10, .ADD .x2 .x2 .x4]
theorem selU_code (r : Nat) (h : r < 32) : covers (postAt r) selU = true := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel
theorem selU_jump (r : Nat) (h : r < 32) : atWord (postAt r + 2) = some (.JALR .x0 .x2 896) := by
  unfold postAt variantAt; interval_cases r <;> decide +kernel

theorem selU_ok (s : MachineState) : linearOK s selU := by
  simp only [selU,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp

theorem selU_step (s : MachineState) (u : Nat) (hu : u < 64)
    (sel : s.getReg .x2 = (bv u <<< (10:Nat)) + 92160#64) :
    ∃ w : Word, ordinaryStep s (.base (.JALR .x0 .x2 896)) = some (s.setPC w) ∧
      w.toNat = 4096 + 4*(22240+256*u) := by
  have eq1 : s.getReg .x2 + signExtend12 896 = bv (4096 + 4*(22240+256*u)) := by
    rw [sel]; interval_cases u <;> decide
  have eq2 : (bv (4096 + 4*(22240+256*u)) &&& (18446744073709551614#64 : Word)) =
      bv (4096 + 4*(22240+256*u)) := by
    interval_cases u <;> decide
  refine ⟨bv (4096 + 4*(22240+256*u)), ?_, by rw [bv,BitVec.toNat_ofNat,two_pow_64]; omega⟩
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,eq1]
  have e : (bv (4096 + 4*(22240+256*u)) &&& ~~~(1#64 : Word)) = bv (4096 + 4*(22240+256*u)) := eq2
  rw [e]
  rfl

/-- What the dispatch keeps. -/
structure SelU (u : Nat) (s v : MachineState) : Prop where
  keep : Keep s v
  x10 : v.getReg .x10 = s.getReg .x10
  x15 : v.getReg .x15 = s.getReg .x15
  x22 : v.getReg .x22 = s.getReg .x22
  base : BaseU u v

theorem selU_state (s : MachineState) {u : Nat} (hu : u < 64) (x23 : s.getReg .x23 = bv u)
    (x4 : s.getReg .x4 = 92160#64) :
    ∃ w : Word, ordinaryStep (seq s selU) (.base (.JALR .x0 .x2 896)) = some ((seq s selU).setPC w) ∧
      At (suffAt u 0 0) ((seq s selU).setPC w) ∧ SelU u s ((seq s selU).setPC w) := by
  have x2 : (seq s selU).getReg .x2 = (bv u <<< (10:Nat)) + 92160#64 := by
    change (s.getReg .x23 <<< (10:Nat)) + s.getReg .x4 = _
    rw [x23,x4]
  obtain ⟨w,step,hw⟩ := selU_step (seq s selU) u hu x2
  have pw : At (suffAt u 0 0) ((seq s selU).setPC w) := by
    rw [show suffAt u 0 0 = 22240+256*u by unfold suffAt; omega]; exact hw
  exact ⟨w,step,pw,
    ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩,
    rfl,rfl,rfl,x2⟩

theorem selectU_run {s : MachineState} {u r : Nat} (hr : r < 32) (pc : At (postAt r) s)
    (hu : u < 64) (x23 : s.getReg .x23 = bv u) (x4 : s.getReg .x4 = 92160#64) :
    Seg s 3 0 (fun v => At (suffAt u 0 0) v ∧ SelU u s v) := by
  have run := straight pc (selU_code r hr) (selU_ok s)
  rw [show price selU = 2 from rfl] at run
  refine run.bind (a := 1) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  obtain ⟨w,step,pw,sw⟩ := selU_state s hu x23 x4
  exact ord pt (selU_jump r hr) (by simp) step rfl (by decide) ⟨pw,sw⟩

/-- Everything after the level-one variant: the dispatch on the slow position, the suffix for
that position and the closing position constant. -/
theorem upperPathW {s : MachineState} {a b u r : Nat} (hr : r < 32) (pc : At (postAt r) s)
    (g : (Low s ∧ ∃ x, RootIn x s) ∧ Consts s) (cur : Cursor a b u s) (hu : u < 64)
    (aw : Space a 392) (bw : Space b (8*((u+575)/64))) :
    Seg s (201+2*((u+575)/64)) 5 (fun v => At 3422 v ∧ TallK v ∧ Rest s v ∧
      Cursor a (b+8*((u+575)/64)) ((u+575)%64) v) := by
  have um : u%64 = u := Nat.mod_eq_of_lt hu
  obtain ⟨⟨lo,x,inp⟩,k⟩ := g
  refine ((selectU_run hr pc hu cur.used k.x4).bind (a := (195+2*((u%64+575)/64))+3) (b := 5+0) ?_).cast
    (by omega) rfl
  rintro v ⟨pv,sel⟩
  have kv := sel.keep
  have gv : RootU u v :=
    ⟨⟨⟨lo.keep kv,x,⟨kv.x5.trans inp.tag,sel.x10.trans inp.src,kv.save.x11.trans inp.bytes,
      kv.save.x13.trans inp.kind,inp.xa,inp.xb⟩⟩,k.move kv.save.rest⟩,sel.base⟩
  have cv : CursorS a b v := ⟨sel.x15.trans cur.fast,sel.x22.trans cur.slow⟩
  refine (suffixS u hu pv gv cv aw (by simpa [Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu] using bw)).bind (a := 3) (b := 0) ?_
  rintro w ⟨pw,gw,rw',cw⟩
  refine (tail_ptrS hu pw cw).bind (a := 2) (b := 0) ?_
  rintro w2 ⟨pw2,stw,cw2⟩
  apply (tail_endS hu pw2 cw2).imp
  rintro z ⟨pz,sz,cz⟩
  refine ⟨pz,sz.tallK (stw.tallK gw),kv.save.rest.trans (rw'.trans (stw.rest.trans sz.rest)),?_⟩
  rw [show (u+575)%64 = (u+383)%64 by omega]
  exact cz

end C19B.Op
