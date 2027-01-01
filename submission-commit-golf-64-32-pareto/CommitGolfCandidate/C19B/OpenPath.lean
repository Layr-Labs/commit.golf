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

/-! ### The position-specialised record tail

The slow-stream bit position at word 3251 equals the position at the record start (the four
lower fields add 192 bits), so `x23` selects one of 64 straight-line tails at words
`22080 + 128u`. Inside a tail every shift is an immediate, a spill is present exactly when the
field crosses a word boundary, and `x23` is rewritten once at the end. -/

structure CursorS (a b : Nat) (s : MachineState) : Prop where
  fast : s.getReg .x15 = bv a
  slow : s.getReg .x22 = bv b

def putS (u : Nat) : List Instr := [.SLLI .x2 .x1 (BitVec.ofNat 6 u), .OR .x24 .x24 .x2]
def spillS (u : Nat) : List Instr :=
  [.SD .x22 .x24 0, .SRLI .x24 .x1 (BitVec.ofNat 6 (64-u)), .ADDI .x22 .x22 8]
def slotS (u r : Nat) : List Instr := if u + r < 64 then [] else spillS u
def loadA (d : Nat) : List Instr :=
  [.LD .x1 .x27 32, .SD .x15 .x1 (BitVec.ofNat 12 d), .LD .x1 .x27 40, .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x27 56, .SD .x15 .x1 (BitVec.ofNat 12 (d+16)), .LD .x1 .x27 48]
def loadT : List Instr := [.LD .x1 .x12 16, .LD .x3 .x12 24, .SD .x12 .x3 16, .AND .x1 .x1 .x14]
def loadM (d : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 (BitVec.ofNat 12 d), .LD .x1 .x27 8, .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x27 24, .SD .x15 .x1 (BitVec.ofNat 12 (d+16)), .LD .x1 .x27 16, .AND .x1 .x1 .x14]

theorem spill_runS {s : MachineState} {p b u : Nat} (pc : At p s) (code : covers p (spillS u) = true)
    (sl : s.getReg .x22 = bv b) (bw : Window b) :
    Seg s 3 0 (fun v => At (p+3) v ∧ Stable s v ∧ v.getReg .x15 = s.getReg .x15 ∧
      v.getReg .x10 = s.getReg .x10 ∧ v.getReg .x22 = bv (b+8)) := by
  obtain ⟨lo,hi,al⟩ := bw
  have ok := offset8 (i := 0) (x := 0) sl rfl (by omega) al (by decide)
  have valid : linearOK s (spillS u) := by
    simp (disch := decide) only [spillS,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,ok,↓reduceIte]
    simp
  apply (straight pc code valid).imp
  rintro _ ⟨hp,rfl⟩
  have st : Protect s (s.setMem (s.getReg .x22 + signExtend12 0) (s.getReg .x24)) :=
    store8 (x := 0) sl rfl (by omega) (by omega) _
  have add : s.getReg .x22 + signExtend12 8 = bv (b+8) := by
    rw [sl]; exact BitVec.ofNat_add_ofNat b 8
  exact ⟨hp,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,add⟩

/-- The static deposit: shift by the known position, and spill when the word fills. -/
theorem put_runS {s : MachineState} {p b u r : Nat} (pc : At p s)
    (cov : covers p (putS u ++ slotS u r) = true) (hu : u < 64) (hr : r < 64)
    (sl : s.getReg .x22 = bv b) (bw : Window b) :
    Seg s (2+3*((u+r)/64)) 0 (fun v => At (p+2+3*((u+r)/64)) v ∧ Stable s v ∧
      v.getReg .x15 = s.getReg .x15 ∧ v.getReg .x10 = s.getReg .x10 ∧
      v.getReg .x22 = bv (b+8*((u+r)/64))) := by
  rw [covers_append] at cov
  have ok : linearOK s (putS u) := by
    simp only [putS,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have run := straight pc cov.1 ok
  rw [show price (putS u) = 2 from rfl] at run
  refine run.bind (a := 3*((u+r)/64)) (b := 0) ?_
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
    have cs : covers (p+2) (spillS u) = true := by
      have c2 := cov.2
      rw [slotS,if_neg lt] at c2
      exact c2
    apply (spill_runS pt cs sl' bw).imp
    rintro v ⟨pv,sv,v15,v10,v22⟩
    exact ⟨pv,st.trans sv,v15,v10,v22⟩

/-- A static field: a loader that leaves the payload in `x1`, then the deposit. -/
theorem field_runS {s : MachineState} {p b u r n : Nat} {load : List Instr}
    (pc : At p s) (cov : covers p (load ++ (putS u ++ slotS u r)) = true)
    (len : load.length = n) (cost : price load = n) (ok : linearOK s load)
    (st : Stable s (seq s load)) (k15 : (seq s load).getReg .x15 = s.getReg .x15)
    (k10 : (seq s load).getReg .x10 = s.getReg .x10)
    (k22 : (seq s load).getReg .x22 = s.getReg .x22)
    (hu : u < 64) (hr : r < 64) (sl : s.getReg .x22 = bv b) (bw : Window b) :
    Seg s (n+(2+3*((u+r)/64))) 0 (fun v => At (p+n+2+3*((u+r)/64)) v ∧ Stable s v ∧
      v.getReg .x15 = s.getReg .x15 ∧ v.getReg .x10 = s.getReg .x10 ∧
      v.getReg .x22 = bv (b+8*((u+r)/64))) := by
  rw [covers_append,len] at cov
  have run := straight pc cov.1 ok
  rw [cost,len] at run
  refine run.bind (a := 2+3*((u+r)/64)) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (put_runS pt cov.2 hu hr (k22.trans sl) bw).imp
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

theorem field_stepSA {p a d b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (loadA d ++ (putS u ++ slotS u r)) = true)
    (hu : u < 64) (small : r < 64) (c : CursorS a b s) (hy : s.getReg .x27 = bv y)
    (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window b) (yw : Readable (y+32)) :
    Seg s (9+3*((u+r)/64)) 0 (fun v => At (p+9+3*((u+r)/64)) v ∧ Stable s v ∧
      v.getReg .x10 = s.getReg .x10 ∧ CursorS a (b+8*((u+r)/64)) v) := by
  refine ((field_runS (n := 7) pc cov rfl rfl (loadA_ok c.fast hy aw dal ds yw)
    ⟨frameLA c.fast aw ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl rfl rfl hu small c.slow bw).cast (by omega) rfl).imp ?_
  rintro v ⟨pv,sv,v15,v10,v22⟩
  exact ⟨pv,sv,v10,v15.trans c.fast,v22⟩

theorem field_stepSM {p a d b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (loadM d ++ (putS u ++ slotS u r)) = true)
    (hu : u < 64) (small : r < 64) (c : CursorS a b s) (hy : s.getReg .x27 = bv y)
    (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window b) (yw : Readable y) :
    Seg s (10+3*((u+r)/64)) 0 (fun v => At (p+10+3*((u+r)/64)) v ∧ Stable s v ∧
      v.getReg .x10 = s.getReg .x10 ∧ CursorS a (b+8*((u+r)/64)) v) := by
  refine ((field_runS (n := 8) pc cov rfl rfl (loadM_ok c.fast hy aw dal ds yw)
    ⟨frameLM c.fast aw ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl rfl rfl hu small c.slow bw).cast (by omega) rfl).imp ?_
  rintro v ⟨pv,sv,v15,v10,v22⟩
  exact ⟨pv,sv,v10,v15.trans c.fast,v22⟩

theorem field_stepST {p a d b u r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (loadT ++ (putS u ++ slotS u r)) = true)
    (hu : u < 64) (small : r < 64) (c : CursorS a b s) (dst : s.getReg .x12 = bv (a+d))
    (aw : Window (a+d)) (bw : Window b) :
    Seg s (6+3*((u+r)/64)) 0 (fun v => At (p+6+3*((u+r)/64)) v ∧ Stable s v ∧
      CursorS a (b+8*((u+r)/64)) v) := by
  refine ((field_runS (n := 4) pc cov rfl rfl (loadT_ok dst aw)
    ⟨frameLT dst aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl rfl rfl hu small c.slow bw).cast (by omega) rfl).imp ?_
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
   Space a 392 → Space b (8*((n%64+bits)/64)) →
   Seg s (cost+3*((n%64+bits)/64)) calls (fun v => At q v ∧ Q v ∧ Rest s v ∧
     CursorS a (b+8*((n%64+bits)/64)) v)

theorem PieceS.join {P Q R : MachineState → Prop} {p q r n x y c d g h : Nat}
    (left : PieceS P Q p q n x c g) (right : PieceS Q R q r (n+x) y d h) :
    PieceS P R p r n (x+y) (c+d) (g+h) := by
  intro s a b pc pre cur aw bw
  have t : (n%64+(x+y))/64 = (n%64+x)/64+((n+x)%64+y)/64 := by omega
  have l := left pc pre cur aw ⟨bw.1,by have := bw.2.1;omega,bw.2.2⟩
  rw [show c+d+3*((n%64+(x+y))/64)=c+3*((n%64+x)/64)+(d+3*(((n+x)%64+y)/64)) by omega]
  refine l.bind ?_
  rintro v ⟨pv,qv,rv,cv⟩
  apply (right pv qv cv aw (bw.next _ _ (by omega) (by omega))).imp
  rintro z ⟨pz,rz,keep,cz⟩
  refine ⟨pz,rz,rv.trans keep,?_⟩
  rw [show b+8*((n%64+(x+y))/64)=b+8*((n%64+x)/64)+8*(((n+x)%64+y)/64) by omega]
  exact cz

/-- One masked retained height of a specialised tail. -/
theorem high_pieceS {p q n d r : Nat} {i : BitVec 6}
    (code : covers p (highX i ++ (loadM d ++ (putS (n%64) ++ slotS (n%64) r))) = true)
    (hq : q = p+13+3*((n%64+r)/64)) (dd : d+24 ≤ 392) (dal : d%8=0) (sm : r < 64) :
    PieceS TallK TallK p q n r 13 0 := by
  intro s a b pc g cur aw bw
  subst hq
  rw [covers_append] at code
  rw [show 13+3*((n%64+r)/64) = 3+(10+3*((n%64+r)/64)) by omega]
  refine (high_locate pc g code.1).bind (a := 10+3*((n%64+r)/64)) (b := 0) ?_
  rintro t ⟨pt,st,_,f1,l1,_,y,hy,yr⟩
  have ct : CursorS a b t := ⟨f1.trans cur.fast,l1.trans cur.slow⟩
  apply (field_stepSM (p := p+3) pt code.2 (Nat.mod_lt _ (by decide)) sm ct hy (aw.field dd dal)
    dal (by omega) bw.front yr).imp
  rintro v ⟨pv,sv,_,cv⟩
  have stv := st.trans sv
  refine ⟨?_,stv.tallK g,stv.rest,cv⟩
  rw [show p+13+3*((n%64+r)/64) = p+3+10+3*((n%64+r)/64) by omega]
  exact pv

/-- Word `m` (counted without spills) of the tail for position `u`, after `B` slow bits. -/
def tailAt (u m B : Nat) := 22080 + 128*u + m + 3*((u+B)/64)

theorem tail6_code (u : Nat) (h : u < 64) :
    covers (tailAt u 0 0) (loadA 176 ++ (putS (u%64) ++ slotS (u%64) 46)) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail7_call (u : Nat) (h : u < 64) : atWord (tailAt u 9 46) = some .ECALL := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail7_code (u : Nat) (h : u < 64) :
    covers (tailAt u 10 46) (loadT ++ (putS ((u+46)%64) ++ slotS ((u+46)%64) 46)) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail8_code (u : Nat) (h : u < 64) :
    covers (tailAt u 16 92) (highX 8 ++ (loadM 224 ++ (putS ((u+(46+46))%64) ++ slotS ((u+(46+46))%64) 46))) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail9_code (u : Nat) (h : u < 64) :
    covers (tailAt u 29 138) (highX 9 ++ (loadM 248 ++ (putS ((u+(46+46)+46)%64) ++ slotS ((u+(46+46)+46)%64) 43))) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail10_code (u : Nat) (h : u < 64) :
    covers (tailAt u 42 181) (highX 10 ++ (loadM 272 ++ (putS ((u+(46+46)+46+43)%64) ++ slotS ((u+(46+46)+46+43)%64) 43))) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail11_code (u : Nat) (h : u < 64) :
    covers (tailAt u 55 224) (highX 11 ++ (loadM 296 ++ (putS ((u+(46+46)+46+43+43)%64) ++ slotS ((u+(46+46)+46+43+43)%64) 41))) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail12_code (u : Nat) (h : u < 64) :
    covers (tailAt u 68 265) (highX 12 ++ (loadM 320 ++ (putS ((u+(46+46)+46+43+43+41)%64) ++ slotS ((u+(46+46)+46+43+43+41)%64) 41))) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail13_code (u : Nat) (h : u < 64) :
    covers (tailAt u 81 306) (highX 13 ++ (loadM 344 ++ (putS ((u+(46+46)+46+43+43+41+41)%64) ++ slotS ((u+(46+46)+46+43+43+41+41)%64) 39))) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tail14_code (u : Nat) (h : u < 64) :
    covers (tailAt u 94 345) (highX 14 ++ (loadM 368 ++ (putS ((u+(46+46)+46+43+43+41+41+39)%64) ++ slotS ((u+(46+46)+46+43+43+41+41+39)%64) 38))) = true := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tailEnd_code (u : Nat) (h : u < 64) :
    atWord (tailAt u 107 383) = some (.ADDI .x23 .x0 (BitVec.ofNat 12 ((u+383)%64))) := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tailEnd_jump (u : Nat) (h : u < 64) :
    atWord (tailAt u 108 383) =
      some (.JAL .x0 (BitVec.ofNat 21 (2097152 + 13688 - 4*tailAt u 108 383))) := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tailEnd_dest (u : Nat) (h : u < 64) :
    tgt (tailAt u 108 383)
      (signExtend21 (BitVec.ofNat 21 (2097152 + 13688 - 4*tailAt u 108 383))).toNat = some 3422 := by
  unfold tailAt; interval_cases u <;> decide +kernel
theorem tailEnd_destB (u : Nat) (h : u < 64) :
    (bv (4096 + 4*tailAt u 108 383) +
      signExtend21 (BitVec.ofNat 21 (2097152 + 13688 - 4*tailAt u 108 383))).toNat = 4096 + 4*3422 := by
  unfold tailAt; interval_cases u <;> decide +kernel

/-- Height six is retained; height seven is reconstructed from the opposite block. -/
theorem pathS6 (u : Nat) (hu : u < 64) :
    PieceS (fun s => TallK s ∧ Six s ∧ CachedCursors s ∧ s.getReg .x5 = 0 ∧ s.getReg .x13 = 0) TallK
      (tailAt u 0 0) (tailAt u 16 92) u (46+46) 23 1 := by
  have code1 := tail6_code u hu
  have op := tail7_call u hu
  have code2 := tail7_code u hu
  intro s a b pc gx cur aw bw
  obtain ⟨g,six,base,tag,kind⟩ := gx
  have um : u%64 = u := Nat.mod_eq_of_lt hu
  rw [um] at code1 bw ⊢
  rw [show 23+3*((u+(46+46))/64) =
    (9+3*((u+46)/64))+(8+(6+3*(((u+46)%64+46)/64))) by omega]
  have yr : Readable (sixPtr (s.getReg .x19).toNat + 32) := by
    have lim := six.1
    unfold sixPtr Readable
    constructor <;> omega
  have bw1 : Window (b+8*((u+46)/64)) :=
    (bw.next (8*((u+46)/64)) (8*(((u+46)%64+46)/64)) (by omega) (by omega)).front
  refine (field_stepSA (d := 176) pc code1 hu (by decide) cur base.2
    (aw.field (by omega) (by decide)) (by decide) (by omega) bw.front yr).bind
    (a := 8+(6+3*(((u+46)%64+46)/64))) (b := 1) ?_
  rintro v ⟨pv,both,x10,cv⟩
  have pv : At (tailAt u 9 46) v := by
    rw [show tailAt u 9 46 = tailAt u 0 0 + 9 + 3*((u+46)/64) by unfold tailAt; omega]; exact pv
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
    (a := 6+3*(((u+46)%64+46)/64)) (b := 0) ?_
  rintro w ⟨pw,gw,sw,h12w,f2,l2⟩
  have cw : CursorS a (b+8*((u+46)/64)) w := ⟨f2.trans cv.fast,l2.trans cv.slow⟩
  have pw : At (tailAt u 10 46) w := by
    rw [show tailAt u 10 46 = tailAt u 9 46 + 1 by unfold tailAt; omega]; exact pw
  apply (field_stepST (d := 200) pw code2 (Nat.mod_lt _ (by decide)) (by decide) cw h12w aw200 bw1).imp
  rintro z ⟨pz,sz,cz⟩
  refine ⟨?_,sz.tallK gw,both.rest.trans (sw.rest.trans sz.rest),?_⟩
  · rw [show tailAt u 16 92 = tailAt u 10 46 + 6 + 3*(((u+46)%64+46)/64) by unfold tailAt; omega]
    exact pz
  · rw [show b+8*((u+(46+46))/64) = b+8*((u+46)/64)+8*(((u+46)%64+46)/64) by omega]
    exact cz

theorem tailS8 (u : Nat) (hu : u < 64) :
    PieceS TallK TallK (tailAt u 16 92) (tailAt u 29 138) (u+(46+46)) 46 13 0 :=
  high_pieceS (d := 224) (i := 8) (tail8_code u hu) (by unfold tailAt; omega) (by decide) (by decide) (by decide)
theorem tailS9 (u : Nat) (hu : u < 64) :
    PieceS TallK TallK (tailAt u 29 138) (tailAt u 42 181) (u+(46+46)+46) 43 13 0 :=
  high_pieceS (d := 248) (i := 9) (tail9_code u hu) (by unfold tailAt; omega) (by decide) (by decide) (by decide)
theorem tailS10 (u : Nat) (hu : u < 64) :
    PieceS TallK TallK (tailAt u 42 181) (tailAt u 55 224) (u+(46+46)+46+43) 43 13 0 :=
  high_pieceS (d := 272) (i := 10) (tail10_code u hu) (by unfold tailAt; omega) (by decide) (by decide) (by decide)
theorem tailS11 (u : Nat) (hu : u < 64) :
    PieceS TallK TallK (tailAt u 55 224) (tailAt u 68 265) (u+(46+46)+46+43+43) 41 13 0 :=
  high_pieceS (d := 296) (i := 11) (tail11_code u hu) (by unfold tailAt; omega) (by decide) (by decide) (by decide)
theorem tailS12 (u : Nat) (hu : u < 64) :
    PieceS TallK TallK (tailAt u 68 265) (tailAt u 81 306) (u+(46+46)+46+43+43+41) 41 13 0 :=
  high_pieceS (d := 320) (i := 12) (tail12_code u hu) (by unfold tailAt; omega) (by decide) (by decide) (by decide)
theorem tailS13 (u : Nat) (hu : u < 64) :
    PieceS TallK TallK (tailAt u 81 306) (tailAt u 94 345) (u+(46+46)+46+43+43+41+41) 39 13 0 :=
  high_pieceS (d := 344) (i := 13) (tail13_code u hu) (by unfold tailAt; omega) (by decide) (by decide) (by decide)
theorem tailS14 (u : Nat) (hu : u < 64) :
    PieceS TallK TallK (tailAt u 94 345) (tailAt u 107 383) (u+(46+46)+46+43+43+41+41+39) 38 13 0 :=
  high_pieceS (d := 368) (i := 14) (tail14_code u hu) (by unfold tailAt; omega) (by decide) (by decide) (by decide)
/-- The nine retained heights of the tail for position `u`. -/
theorem tailS (u : Nat) (hu : u < 64) :
    PieceS (fun s => TallK s ∧ Six s ∧ CachedCursors s ∧ s.getReg .x5 = 0 ∧ s.getReg .x13 = 0) TallK
      (tailAt u 0 0) (tailAt u 107 383) u 383 114 1 :=
  PieceS.join (pathS6 u hu) (PieceS.join (tailS8 u hu) (PieceS.join (tailS9 u hu)
    (PieceS.join (tailS10 u hu) (PieceS.join (tailS11 u hu) (PieceS.join (tailS12 u hu)
      (PieceS.join (tailS13 u hu) (tailS14 u hu)))))))

def selS : List Instr := [.SLLI .x1 .x23 9, .ADD .x1 .x1 .x4]
theorem selS_code : covers 3252 selS = true := by decide +kernel
theorem selS_jump : atWord 3254 = some (.JALR .x0 .x1 256) := by decide +kernel

theorem selS_ok (s : MachineState) : linearOK s selS := by
  simp only [selS,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp

theorem selS_step (s : MachineState) (u : Nat) (hu : u < 64)
    (sel : s.getReg .x1 = (bv u <<< (9:Nat)) + 92160#64) :
    ∃ w : Word, ordinaryStep s (.base (.JALR .x0 .x1 256)) = some (s.setPC w) ∧
      w.toNat = 4096 + 4*(22080+128*u) := by
  have eq1 : s.getReg .x1 + signExtend12 256 = bv (4096 + 4*(22080+128*u)) := by
    rw [sel]; interval_cases u <;> decide
  have eq2 : (bv (4096 + 4*(22080+128*u)) &&& (18446744073709551614#64 : Word)) =
      bv (4096 + 4*(22080+128*u)) := by
    interval_cases u <;> decide
  refine ⟨bv (4096 + 4*(22080+128*u)), ?_, by rw [bv,BitVec.toNat_ofNat,two_pow_64]; omega⟩
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,eq1]
  have e : (bv (4096 + 4*(22080+128*u)) &&& ~~~(1#64 : Word)) = bv (4096 + 4*(22080+128*u)) := eq2
  rw [e]
  rfl

/-- State after the tail dispatch: the selector code followed by the new program counter. -/
theorem selS_state (s : MachineState) {u : Nat} (hu : u < 64) (x23 : s.getReg .x23 = bv u)
    (x4 : s.getReg .x4 = 92160#64) :
    ∃ w : Word, ordinaryStep (seq s selS) (.base (.JALR .x0 .x1 256)) = some ((seq s selS).setPC w) ∧
      At (22080+128*u) ((seq s selS).setPC w) ∧ Sel s ((seq s selS).setPC w) := by
  have x1 : (seq s selS).getReg .x1 = (bv u <<< (9:Nat)) + 92160#64 := by
    change (s.getReg .x23 <<< (9:Nat)) + s.getReg .x4 = _
    rw [x23,x4]
  obtain ⟨w,step,hw⟩ := selS_step (seq s selS) u hu x1
  exact ⟨w,step,hw,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem selectS_run {s : MachineState} {u : Nat} (pc : At 3252 s) (hu : u < 64)
    (x23 : s.getReg .x23 = bv u) (x4 : s.getReg .x4 = 92160#64) :
    Seg s 3 0 (fun v => At (22080+128*u) v ∧ Sel s v) := by
  have run := straight pc selS_code (selS_ok s)
  rw [show price selS = 2 from rfl] at run
  refine run.bind (a := 1) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  obtain ⟨w,step,pw,sw⟩ := selS_state s hu x23 x4
  exact ord pt selS_jump (by simp) step rfl (by decide) ⟨pw,sw⟩

/-- The closing position constant and the jump back to the shared record end. -/
def endS (u : Nat) : Instr := .ADDI .x23 .x0 (BitVec.ofNat 12 ((u+383)%64))

theorem endS_x23 (s : MachineState) (u : Nat) :
    (execInstrBr s (endS u)).getReg .x23 = bv ((u+383)%64) := by
  change s.getReg .x0 + signExtend12 (BitVec.ofNat 12 ((u+383)%64)) = _
  rw [smallOff (by omega),show s.getReg .x0 = 0#64 from rfl,BitVec.zero_add]

theorem endS_stable (s : MachineState) (u : Nat) : Stable s (execInstrBr s (endS u)) :=
  ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem tail_endS {s : MachineState} {u a b : Nat} (hu : u < 64) (pc : At (tailAt u 107 383) s)
    (c : CursorS a b s) :
    Seg s 2 0 (fun v => At 3422 v ∧ Stable s v ∧ Cursor a b ((u+383)%64) v) := by
  let t := execInstrBr s (endS u)
  have set : Seg s 1 0 (fun v => v = t) :=
    ord pc (tailEnd_code u hu) (by simp) (t := t) rfl rfl (by decide) rfl
  refine set.bind (a := 1) (b := 0) ?_
  rintro _ rfl
  have pt : At (tailAt u 108 383) t := by
    have nx : At (tailAt u 107 383 + 1) t := pc_next pc (by unfold tailAt; omega)
    rw [show tailAt u 108 383 = tailAt u 107 383 + 1 by unfold tailAt; omega]; exact nx
  apply (jumpR pt (tailEnd_jump u hu) (tailEnd_dest u hu)).imp
  rintro v ⟨pv,same⟩
  have m15 : t.getReg .x15 = bv a := c.fast
  have m22 : t.getReg .x22 = bv b := c.slow
  exact ⟨pv,(endS_stable s u).trans same.stable,(same.reg .x15).trans m15,(same.reg .x22).trans m22,
    (same.reg .x23).trans (endS_x23 s u)⟩

theorem start_pathS {s : MachineState} {a b u : Nat} (pc : At 3251 s)
    (g : (Low s ∧ Consts s) ∧ CachedCursors s) (cur : Cursor a b u s) :
    Seg s 1 0 (fun v => At 3252 v ∧
      (TallK v ∧ Six v ∧ CachedCursors v ∧ v.getReg .x5 = 0 ∧ v.getReg .x13 = 0) ∧
      Rest s v ∧ Cursor a b u v) := by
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

/-- The retained path: the heap index, the dispatch on the slow position, one specialised
tail and the closing position constant. -/
theorem upperPathS {s : MachineState} {a b u : Nat} (pc : At 3251 s)
    (g : (Low s ∧ Consts s) ∧ CachedCursors s) (cur : Cursor a b u s) (hu : u < 64)
    (aw : Space a 392) (bw : Space b (8*((u+383)/64))) :
    Seg s (120+3*((u+383)/64)) 1 (fun v => At 3422 v ∧ TallK v ∧ Rest s v ∧
      Cursor a (b+8*((u+383)/64)) ((u+383)%64) v) := by
  have um : u%64 = u := Nat.mod_eq_of_lt hu
  refine ((start_pathS pc g cur).bind (a := 3+((114+3*((u%64+383)/64))+2)) (b := 0+(1+0)) ?_).cast
    (by omega) rfl
  rintro t ⟨pt,⟨gt,six,base,tag,kind⟩,rt,ct⟩
  refine (selectS_run pt hu ct.used six.2.1).bind (a := (114+3*((u%64+383)/64))+2) (b := 1+0) ?_
  rintro v ⟨pv,sel⟩
  have sv := sel.stable
  have gv : TallK v := sv.tallK gt
  have ix : Six v := ⟨by rw [sv.x19]; exact six.1,
    (congrArg (fun w : Word × Word × Word × Word × Word × Word => w.1) sv.hi).trans six.2.1,
    (congrArg (fun w : Word × Word × Word × Word × Word × Word => w.2.2.2.1) sv.hi).trans six.2.2⟩
  have cv : CursorS a b v := ⟨sel.x15.trans ct.fast,sel.x22.trans ct.slow⟩
  have basev : CachedCursors v :=
    ⟨base.1.move sv sel.x10 sel.x15,by rw [sel.x27,sv.x19]; exact base.2⟩
  have pv : At (tailAt u 0 0) v := by
    rw [show tailAt u 0 0 = 22080+128*u by unfold tailAt; omega]; exact pv
  refine (tailS u hu pv ⟨gv,ix,basev,sv.x5.trans tag,sv.x13.trans kind⟩ cv aw
    (by rw [um]; exact bw)).bind (a := 2) (b := 0) ?_
  rintro w ⟨pw,gw,rw',cw⟩
  apply (tail_endS hu pw cw).imp
  rintro z ⟨pz,sz,cz⟩
  rw [um] at cz
  exact ⟨pz,sz.tallK gw,rt.trans (sv.rest.trans (rw'.trans sz.rest)),cz⟩

end C19B.Op
