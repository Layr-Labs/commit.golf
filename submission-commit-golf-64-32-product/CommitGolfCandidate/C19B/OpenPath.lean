import CommitGolfCandidate.C19B.OpenLower
import CommitGolfCandidate.C19B.OpenUpper
import CommitGolfCandidate.C19B.OpenFieldK
import CommitGolfCandidate.C19B.OpenFieldM
import CommitGolfCandidate.C19B.OpenChain

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The remaining four rebuild levels and all fourteen split fields, laid out
straight-line in otherwise unused opening words (3081..3512) and returning to the
record loop tail (3509..3512: advance, count, `bne` back to the record head). Each lower level is: the two register
moves, the unrolled rows, the sibling locator and an unmasked split field (the
rebuilt node is already trimmed to 240 bits). The upper fields are unmasked too:
the retained nodes of an honest trapdoor already fit their widths. -/

theorem lowerL {p n m x y L : Nat} {i : BitVec 6} {loc : List Instr}
    (lc : LocCode loc i m) (ln : loc.length = L) (pr : price loc = L)
    (initOp : covers p prepJ = true)
    (block : covers (p+2) (rowsU 64 1 n) = true)
    (source : covers (p+4*n+5) loc = true)
    (code : covers (p+4*n+5+L) (fieldN 48) = true)
    (bd : p+4*n+5+L+18 ≤ 4937) (mask : m < 32) (size : n < 32)
    (sx : x ≤ 8192) (al : x%8=0) (lim : y+32*(n+1) ≤ 8192) (ya : y%8=0) :
    Piece (Ready x y) (Ready y (y+32*(n+1))) p (p+4*n+5+L+18) 24 48 (25+L+11*n) (n+1) := by
  intro s a b u pc g cur hu aw bw
  rw [show 25+L+11*n+5*((u+48)/64)=2+((11*n+10)+(L+(13+5*((u+48)/64)))) by omega]
  have hr := prepare_rowJ pc initOp g cur
  conv => arg 3; rw [← Nat.zero_add (n+1),← Nat.add_zero (n+1),← Nat.add_zero (n+1+0)]
  refine hr.bind (a := (11*n+10)+(L+(13+5*((u+48)/64)))) (b := n+1+0+0) ?_
  rintro v ⟨pv,rv,gv,row,cv⟩
  have built := rebuildU (by decide) (by decide) (by decide) n block pv cv
    row al ya (by omega) lim
  rw [show (10+1)*n+(9+1) = 11*n+10 by ring,show p+2+(3+1)*n+(2+1) = p+4*n+5 by ring] at built
  refine built.bind (a := L+(13+5*((u+48)/64))) (b := 0+0) ?_
  rintro t ⟨pt,st,dst,ct,-,-⟩
  have ht := gv.saved st dst
  refine (scratchL (p := p+4*n+5) lc ln pr pt source mask ht.base (by omega) ya ct).bind
    (a := 13+5*((u+48)/64)) (b := 0) ?_
  rintro z ⟨pz,sz,cz,w,src,r⟩
  have k64 : z.getReg .x11 = 64 := sz.x11.trans ht.bytes
  apply (field_stepN (p := p+4*n+5+L) pz code (by omega) hu (by decide) k64 cz src aw.front bw.front r).imp
  rintro v' ⟨pv',sv',cv'⟩
  have keep := sz.trans sv'
  exact ⟨pv',ht.saved keep.save (keep.x12.trans dst),rv.trans (st.rest.trans keep.rest),cv'⟩

/-- One rebuilt level without its field: the two moves and the unrolled rows. -/
theorem rowsP {p n x y : Nat} (initOp : covers p prepJ = true)
    (block : covers (p+2) (rowsU 64 1 n) = true) (size : n < 32)
    (sx : x ≤ 8192) (al : x%8=0) (lim : y+32*(n+1) ≤ 8192) (ya : y%8=0) :
    Piece (Ready x y) (Ready y (y+32*(n+1))) p (p+4*n+5) 0 0 (11*n+12) (n+1) := by
  intro s a b u pc g cur hu aw bw
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.mul_zero,Nat.add_zero,Nat.add_zero,
    show 11*n+12 = 2+(11*n+10) by omega]
  have hr := prepare_rowJ pc initOp g cur
  conv => arg 3; rw [← Nat.zero_add (n+1)]
  refine hr.bind (a := 11*n+10) (b := n+1) ?_
  rintro v ⟨pv,rv,gv,row,cv⟩
  have built := rebuildU (by decide) (by decide) (by decide) n block pv cv
    row al ya (by omega) lim
  rw [show (10+1)*n+(9+1) = 11*n+10 by ring,show p+2+(3+1)*n+(2+1) = p+4*n+5 by ring] at built
  apply built.imp
  rintro t ⟨pt,st,dst,ct,-,-⟩
  exact ⟨pt,gv.saved st dst,rv.trans st.rest,ct⟩

/-- The record's upper-path setup: the leaf heap index, the heap base offset by one
node (`x17`, so a sibling address is one `XOR`) and the 48-bit tag mask (`x14`). -/
def tagPathC : List Instr := [
  .LUI .x26 4096, .ADD .x26 .x26 .x19, .ADDI .x17 .x9 32,
  .ADDI .x14 .x0 4095, .SRLI .x14 .x14 16]

def highX (i : BitVec 6) : List Instr :=
  [.SRLI .x1 .x26 i,.SLLI .x1 .x1 5,.XOR .x27 .x1 .x17]

/-- The upper fields also need the length constant and the two path constants. -/
def TallK (s : MachineState) : Prop :=
  Tall s ∧ s.getReg .x11 = 64 ∧ s.getReg .x17 = 8589934624 ∧ s.getReg .x14 = 281474976710655

theorem Stable.tallK {s t : MachineState} (h : Stable s t) (g : TallK s) : TallK t :=
  ⟨h.tall g.1,h.x11.trans g.2.1,h.x17.trans g.2.2.1,h.x14.trans g.2.2.2⟩

theorem highX_ok (s : MachineState) (i : BitVec 6) : linearOK s (highX i) := by
  simp only [highX,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp

/-- The XOR form of the sibling address equals base plus 32 times the flipped index. -/
theorem xor_slot (m : Nat) (h : m < 33554432) :
    (bv m <<< (5 : Nat)) ^^^ (8589934624 : Word) = bv (8589934592+32*(m ^^^ 1)) := by
  apply BitVec.eq_of_toNat_eq
  have small : m ^^^ 1 < 33554432 := Nat.xor_lt_two_pow (n := 25) h (by decide)
  have e1 : (bv m <<< (5 : Nat)).toNat = m*32 := by
    rw [BitVec.toNat_shiftLeft,bv,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : m < 2^64),Nat.mod_eq_of_lt (by omega : m*2^5 < 2^64)]
    omega
  rw [BitVec.toNat_xor,e1,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    show (8589934624 : Word).toNat = 2^33 ||| 2^5*2^0 by decide,
    show 8589934592+32*(m ^^^ 1) = 2^33 ||| 2^5*(m ^^^ 2^0) by
      have := Nat.two_pow_add_eq_or_of_lt (i := 33) (b := 2^5*(m ^^^ 1)) (by omega) 1
      simpa using this,
    show m*32 = 2^5*m by omega]
  apply Nat.eq_of_testBit_eq
  intro j
  have hm : m.testBit 28 = false := Nat.testBit_lt_two_pow (by omega)
  simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_mul,Nat.testBit_two_pow]
  by_cases hj : j = 33
  · subst j; simp [hm]
  · have n33 : ¬ (33 = j) := by omega
    by_cases h5 : 5 ≤ j
    · simp [n33,h5]
    · simp [n33,h5]

theorem high_locate {s : MachineState} {p : Nat} {i : BitVec 6} (pc : At p s) (g : TallK s)
    (loc : covers p (highX i) = true) :
    Seg s 3 0 (fun v => At (p+3) v ∧ Stable s v ∧ v.getReg .x2 = s.getReg .x2 ∧
      v.getReg .x15 = s.getReg .x15 ∧ v.getReg .x22 = s.getReg .x22 ∧
      v.getReg .x23 = s.getReg .x23 ∧ ∃ y, v.getReg .x27 = bv y ∧ Readable y) := by
  let x := s.getReg .x26 >>> i.toNat
  have bound : x.toNat < 33554432 := (shifted _ i).trans_lt g.1.idx
  have eq : x = bv x.toNat := by unfold bv; simp
  have val : (seq s (highX i)).getReg .x27 = bv (8589934592+32*(x.toNat ^^^ 1)) := by
    change (x <<< (5 : Nat)) ^^^ s.getReg .x17 = _
    rw [g.2.2.1]; conv_lhs => rw [eq]
    exact xor_slot _ bound
  have small : x.toNat ^^^ 1 < 33554432 := Nat.xor_lt_two_pow (n := 25) bound (by decide)
  apply (straight pc loc (highX_ok s i)).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,
    _,val,by omega,by omega⟩

theorem start_pathK (x y : Nat) : Piece (Ready x y) TallK 3268 3273 0 0 5 0 := by
  intro s a b u pc g cur hu _ _
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  have ok : linearOK s tagPathC := by
    simp only [tagPathC,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have code : covers 3268 tagPathC = true := by decide +kernel
  apply (straight pc code ok).imp
  rintro _ ⟨p,rfl⟩
  refine ⟨p,⟨⟨g.trap,?_⟩,g.bytes,?_,?_⟩,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,cur.fast,cur.slow,cur.used⟩
  · change (bv 16777216 + s.getReg .x19).toNat < _
    rw [BitVec.toNat_add,bv,BitVec.toNat_ofNat,two_pow_64]
    have := g.idx;omega
  · change s.getReg .x9 + signExtend12 32 = _
    rw [g.trap]; decide
  · change (s.getReg .x0 + signExtend12 4095) >>> 16 = _
    rw [show s.getReg .x0 = 0#64 from rfl]; decide

/-- Single masked retained height. -/
theorem high_pieceM {p r : Nat} {i : BitVec 6} (loc : covers p (highX i) = true)
    (code : covers (p+3) (fieldM r) = true) (bd : p+22 ≤ 4937) (sm : r < 64) :
    Piece TallK TallK p (p+22) 24 r 17 0 := by
  intro s a b u pc g cur hu aw bw
  rw [show 17+5*((u+r)/64) = 3+(14+5*((u+r)/64)) by omega]
  refine (high_locate pc g loc).bind (a := 14+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨pt,st,_,f1,l1,u1,y,hy,yr⟩
  have ct : Cursor a b u t := ⟨f1.trans cur.fast,l1.trans cur.slow,u1.trans cur.used⟩
  have gt := st.tallK g
  apply (field_stepM (p := p+3) pt code (by omega) hu sm gt.2.1 ct hy aw.front bw.front yr).imp
  rintro v ⟨pv,sv,cv⟩
  rw [show p+3+19 = p+22 by omega] at pv
  have stv := st.trans sv
  exact ⟨pv,stv.tallK g,stv.rest,cv⟩

/-- Two retained heights: the first field leaves its bit count in `x2`, the second returns it to `x23`. -/
theorem pair_pieceN {p r1 r2 : Nat} {i j : BitVec 6} (loc1 : covers p (highX i) = true)
    (code1 : covers (p+3) (fieldA r1) = true) (loc2 : covers (p+20) (highX j) = true)
    (code2 : covers (p+23) (fieldB r2) = true) (bd : p+40 ≤ 4937) (s1 : r1 < 64) (s2 : r2 < 64) :
    Piece TallK TallK p (p+40) 48 (r1+r2) 30 0 := by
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
  refine (field_stepA pt code1 (by omega) hu s1 gt.2.1 ct hy aw.front bw.front yr).bind
    (a := 3+(12+5*(((u+r1)%64+r2)/64))) (b := 0) ?_
  rintro v ⟨pv,sv,cv⟩
  rw [show p+3+17 = p+20 by omega] at pv
  have gv : TallK v := sv.tallK gt
  refine (high_locate pv gv loc2).bind (a := 12+5*(((u+r1)%64+r2)/64)) (b := 0) ?_
  rintro w ⟨pw,sw,x2w,f2,l2,_,y2,hy2,yr2⟩
  have cw : CursorX (a+24) (b+8*((u+r1)/64)) ((u+r1)%64) w :=
    ⟨f2.trans cv.fast,l2.trans cv.slow,x2w.trans cv.used⟩
  have gw : TallK w := sw.tallK gv
  apply (field_stepB (p := p+20+3) pw code2 (by omega) (by omega) s2 gw.2.1 cw hy2
    (aw.next 24 24 (by omega) (by decide)).front bw1 yr2).imp
  rintro z ⟨pz,sz,cz⟩
  rw [show p+20+3+17 = p+40 by omega] at pz
  have stz := st.trans (sv.trans (sw.trans sz))
  refine ⟨pz,stz.tallK g,stz.rest,?_⟩
  rw [show a+48 = a+24+24 by omega, ← rem,
    show b+8*((u+(r1+r2))/64) = b+8*((u+r1)/64)+8*(((u+r1)%64+r2)/64) by omega]
  exact cz

/-- The same pair with the tag mask. -/
theorem pair_pieceM {p r1 r2 : Nat} {i j : BitVec 6} (loc1 : covers p (highX i) = true)
    (code1 : covers (p+3) (fieldAM r1) = true) (loc2 : covers (p+21) (highX j) = true)
    (code2 : covers (p+24) (fieldBM r2) = true) (bd : p+42 ≤ 4937) (s1 : r1 < 64) (s2 : r2 < 64) :
    Piece TallK TallK p (p+42) 48 (r1+r2) 32 0 := by
  intro s a b u pc g cur hu aw bw
  have sum : (u+r1)/64 + ((u+r1)%64+r2)/64 = (u+(r1+r2))/64 := by omega
  have rem : ((u+r1)%64+r2)%64 = (u+(r1+r2))%64 := by omega
  rw [show 32+5*((u+(r1+r2))/64) =
    3+((13+5*((u+r1)/64))+(3+(13+5*(((u+r1)%64+r2)/64)))) by omega]
  refine (high_locate pc g loc1).bind (a := (13+5*((u+r1)/64))+(3+(13+5*(((u+r1)%64+r2)/64))))
    (b := 0) ?_
  rintro t ⟨pt,st,_,f1,l1,u1,y,hy,yr⟩
  have ct : Cursor a b u t := ⟨f1.trans cur.fast,l1.trans cur.slow,u1.trans cur.used⟩
  have gt : TallK t := st.tallK g
  have bw1 : Window (b+8*((u+r1)/64)) :=
    (bw.next (8*((u+r1)/64)) (8*(((u+r1)%64+r2)/64)) (by omega) (by omega)).front
  refine (field_stepAM pt code1 (by omega) hu s1 gt.2.1 ct hy aw.front bw.front yr).bind
    (a := 3+(13+5*(((u+r1)%64+r2)/64))) (b := 0) ?_
  rintro v ⟨pv,sv,cv⟩
  rw [show p+3+18 = p+21 by omega] at pv
  have gv : TallK v := sv.tallK gt
  refine (high_locate pv gv loc2).bind (a := 13+5*(((u+r1)%64+r2)/64)) (b := 0) ?_
  rintro w ⟨pw,sw,x2w,f2,l2,_,y2,hy2,yr2⟩
  have cw : CursorX (a+24) (b+8*((u+r1)/64)) ((u+r1)%64) w :=
    ⟨f2.trans cv.fast,l2.trans cv.slow,x2w.trans cv.used⟩
  have gw : TallK w := sw.tallK gv
  apply (field_stepBM (p := p+21+3) pw code2 (by omega) (by omega) s2 gw.2.1 cw hy2
    (aw.next 24 24 (by omega) (by decide)).front bw1 yr2).imp
  rintro z ⟨pz,sz,cz⟩
  rw [show p+21+3+18 = p+42 by omega] at pz
  have stz := st.trans (sv.trans (sw.trans sz))
  refine ⟨pz,stz.tallK g,stz.rest,?_⟩
  rw [show a+48 = a+24+24 by omega, ← rem,
    show b+8*((u+(r1+r2))/64) = b+8*((u+r1)/64)+8*(((u+r1)%64+r2)/64) by omega]
  exact cz

theorem pathP6 : Piece TallK TallK 3273 3313 48 (46+46) 30 0 :=
  pair_pieceN (i := 6) (j := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)
theorem pathM8 : Piece TallK TallK 3313 3355 48 (46+43) 32 0 :=
  pair_pieceM (i := 8) (j := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)
theorem pathM10 : Piece TallK TallK 3355 3397 48 (41+39) 32 0 :=
  pair_pieceM (i := 10) (j := 11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)
theorem pathM12 : Piece TallK TallK 3397 3439 48 (39+39) 32 0 :=
  pair_pieceM (i := 12) (j := 13) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)
theorem pathM14 : Piece TallK TallK 3439 3461 24 39 17 0 :=
  high_pieceM (i := 14) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

/-- Two rebuilt levels written back to back once both levels' rows are built: the lower
level is addressed relative to the upper level's base (`LocOff … d`), the first field
leaves its count in `x2` and the second returns it to `x23`. -/
theorem lowPairP {p xA L1 L2 mA mB dA y z : Nat} {iA iB : BitVec 6} {codeA codeB : List Instr}
    (lcA : LocOff codeA iA mA dA) (lA : codeA.length = L1) (pA : price codeA = L1)
    (lcB : LocOff codeB iB mB 0) (lB : codeB.length = L2) (pB : price codeB = L2)
    (locA : covers p codeA = true) (code1 : covers (p+L1) (fieldA 48) = true)
    (locB : covers (p+L1+17) codeB = true) (code2 : covers (p+L1+17+L2) (fieldB 48) = true)
    (bd : p+L1+17+L2+17 ≤ 4937) (mA32 : mA < 32) (mB32 : mB < 32)
    (hy : y = xA+dA) (sy : y ≤ 8192) (ay : y%8=0) (ax : xA%8=0) :
    Piece (Ready y z) (Ready y z) p (p+L1+17+L2+17) 48 (48+48) (L1+L2+24) 0 := by
  intro s a b u pc g cur hu aw bw
  have sum : (u+48)/64 + ((u+48)%64+48)/64 = (u+(48+48))/64 := by omega
  have rem : ((u+48)%64+48)%64 = (u+(48+48))%64 := by omega
  rw [show L1+L2+24+5*((u+(48+48))/64) =
    L1+((12+5*((u+48)/64))+(L2+(12+5*(((u+48)%64+48)/64)))) by omega]
  refine (scratchO (p := p) (x := xA) lcA lA pA pc locA mA32 (by rw [g.base,hy]) (by omega) ax).bind
    (a := (12+5*((u+48)/64))+(L2+(12+5*(((u+48)%64+48)/64)))) (b := 0) ?_
  rintro t ⟨pt,st,_,f1,l1,u1,w,hw,wr⟩
  have ct : Cursor a b u t := ⟨f1.trans cur.fast,l1.trans cur.slow,u1.trans cur.used⟩
  have gt : Ready y z t := g.saved st.save (st.x12.trans g.dst)
  have bw1 : Window (b+8*((u+48)/64)) :=
    (bw.next (8*((u+48)/64)) (8*(((u+48)%64+48)/64)) (by omega) (by omega)).front
  refine (field_stepA pt code1 (by omega) hu (by decide) gt.bytes ct hw aw.front bw.front wr).bind
    (a := L2+(12+5*(((u+48)%64+48)/64))) (b := 0) ?_
  rintro v ⟨pv,sv,cv⟩
  have gv : Ready y z v := gt.saved sv.save (sv.x12.trans gt.dst)
  refine (scratchO (p := p+L1+17) (x := y) lcB lB pB pv locB mB32 (by rw [gv.base,Nat.add_zero])
    sy ay).bind (a := 12+5*(((u+48)%64+48)/64)) (b := 0) ?_
  rintro q ⟨pq,sq,x2q,f2,l2,_,w2,hw2,wr2⟩
  have cq : CursorX (a+24) (b+8*((u+48)/64)) ((u+48)%64) q :=
    ⟨f2.trans cv.fast,l2.trans cv.slow,x2q.trans cv.used⟩
  have gq : Ready y z q := gv.saved sq.save (sq.x12.trans gv.dst)
  apply (field_stepB (p := p+L1+17+L2) pq code2 (by omega) (by omega) (by decide) gq.bytes cq hw2
    (aw.next 24 24 (by omega) (by decide)).front bw1 wr2).imp
  rintro r ⟨pr,sr,cr⟩
  have str := st.trans (sv.trans (sq.trans sr))
  refine ⟨pr,g.saved str.save (str.x12.trans g.dst),str.rest,?_⟩
  rw [show a+48 = a+24+24 by omega, ← rem,
    show b+8*((u+(48+48))/64) = b+8*((u+48)/64)+8*(((u+48)%64+48)/64) by omega]
  exact cr

theorem path_tailN : Piece TallK TallK 3273 3461 216 378 143 0 :=
  pathP6.join (pathM8.join (pathM10.join (pathM12.join pathM14 (by decide)) (by decide))
    (by decide)) (by decide)

section sub
private theorem n64 : signExtend12 (BitVec.ofNat 12 4032) = BitVec.ofNat 64 (2^64-64) := by decide
private theorem n128 : signExtend12 (BitVec.ofNat 12 3968) = BitVec.ofNat 64 (2^64-128) := by decide
private theorem n256 : signExtend12 (BitVec.ofNat 12 3840) = BitVec.ofNat 64 (2^64-256) := by decide
private theorem n512 : signExtend12 (BitVec.ofNat 12 3584) = BitVec.ofNat 64 (2^64-512) := by decide
private theorem n32 : signExtend12 (BitVec.ofNat 12 4064) = BitVec.ofNat 64 (2^64-32) := by decide

private theorem n832 : signExtend12 (BitVec.ofNat 12 3264) = BitVec.ofNat 64 (2^64-832) := by decide
private theorem n736 : signExtend12 (BitVec.ofNat 12 3360) = BitVec.ofNat 64 (2^64-736) := by decide

theorem s2a : Piece (ReadyK 3072) (SrcK 3072) 3092 3094 0 0 2 0 :=
  chainP (p := 3092) chain2 rfl rfl (by decide +kernel) (by decide) (by decide)
theorem s2b : Piece (SrcK 3072) (ReadyK 3104) 3094 3097 0 0 10 1 :=
  levelPK (p := 3094) (n := 0) (w := 3072) (by decide +kernel) (by decide) (by decide)
theorem sub2 : Piece (ReadyK 3072) (ReadyK 3104) 3092 3097 0 0 12 1 :=
  s2a.join s2b (by decide)
theorem s3a : Piece (ReadyK 3104) (SrcK 3104) 3097 3099 0 0 2 0 :=
  chainP (p := 3097) chain3 rfl rfl (by decide +kernel) (by decide) (by decide)
theorem s3b : Piece (SrcK 3104) (ReadyK 3168) 3099 3106 0 0 21 2 :=
  levelPK (p := 3099) (n := 1) (w := 3104) (by decide +kernel) (by decide) (by decide)
theorem s3c : Piece (ReadyK 3168) (SrcK 3168) 3106 3107 0 0 1 0 :=
  contPK (p := 3106) (w := 3168) (k := 64) (by decide +kernel) n64 (by decide) (by decide) (by decide) (by decide)
theorem s3d : Piece (SrcK 3168) (ReadyK 3200) 3107 3110 0 0 10 1 :=
  levelPK (p := 3107) (n := 0) (w := 3168) (by decide +kernel) (by decide) (by decide)
theorem sub3 : Piece (ReadyK 3104) (ReadyK 3200) 3097 3110 0 0 34 3 :=
  s3a.join (s3b.join (s3c.join s3d (by decide)) (by decide)) (by decide)
theorem s4a : Piece (ReadyK 3200) (SrcK 3200) 3110 3112 0 0 2 0 :=
  chainP (p := 3110) chain4 rfl rfl (by decide +kernel) (by decide) (by decide)
theorem s4b : Piece (SrcK 3200) (ReadyK 3328) 3112 3127 0 0 43 4 :=
  levelPK (p := 3112) (n := 3) (w := 3200) (by decide +kernel) (by decide) (by decide)
theorem s4c : Piece (ReadyK 3328) (SrcK 3328) 3127 3128 0 0 1 0 :=
  contPK (p := 3127) (w := 3328) (k := 128) (by decide +kernel) n128 (by decide) (by decide) (by decide) (by decide)
theorem s4d : Piece (SrcK 3328) (ReadyK 3392) 3128 3135 0 0 21 2 :=
  levelPK (p := 3128) (n := 1) (w := 3328) (by decide +kernel) (by decide) (by decide)
theorem s4e : Piece (ReadyK 3392) (SrcK 3392) 3135 3136 0 0 1 0 :=
  contPK (p := 3135) (w := 3392) (k := 64) (by decide +kernel) n64 (by decide) (by decide) (by decide) (by decide)
theorem s4f : Piece (SrcK 3392) (ReadyK 3424) 3136 3139 0 0 10 1 :=
  levelPK (p := 3136) (n := 0) (w := 3392) (by decide +kernel) (by decide) (by decide)
theorem sub4 : Piece (ReadyK 3200) (ReadyK 3424) 3110 3139 0 0 78 7 :=
  s4a.join (s4b.join (s4c.join (s4d.join (s4e.join s4f (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
theorem s5a : Piece (ReadyK 3424) (SrcK 3424) 3139 3141 0 0 2 0 :=
  chainP (p := 3139) chain5 rfl rfl (by decide +kernel) (by decide) (by decide)
theorem s5b : Piece (SrcK 3424) (ReadyK 3680) 3141 3172 0 0 87 8 :=
  levelPK (p := 3141) (n := 7) (w := 3424) (by decide +kernel) (by decide) (by decide)
theorem s5c : Piece (ReadyK 3680) (SrcK 3680) 3172 3173 0 0 1 0 :=
  contPK (p := 3172) (w := 3680) (k := 256) (by decide +kernel) n256 (by decide) (by decide) (by decide) (by decide)
theorem s5d : Piece (SrcK 3680) (ReadyK 3808) 3173 3188 0 0 43 4 :=
  levelPK (p := 3173) (n := 3) (w := 3680) (by decide +kernel) (by decide) (by decide)
theorem s5e : Piece (ReadyK 3808) (SrcK 3808) 3188 3189 0 0 1 0 :=
  contPK (p := 3188) (w := 3808) (k := 128) (by decide +kernel) n128 (by decide) (by decide) (by decide) (by decide)
theorem s5f : Piece (SrcK 3808) (ReadyK 3872) 3189 3196 0 0 21 2 :=
  levelPK (p := 3189) (n := 1) (w := 3808) (by decide +kernel) (by decide) (by decide)
theorem s5g : Piece (ReadyK 3872) (SrcK 3872) 3196 3197 0 0 1 0 :=
  contPK (p := 3196) (w := 3872) (k := 64) (by decide +kernel) n64 (by decide) (by decide) (by decide) (by decide)
theorem s5h : Piece (SrcK 3872) (ReadyK 3904) 3197 3200 0 0 10 1 :=
  levelPK (p := 3197) (n := 0) (w := 3872) (by decide +kernel) (by decide) (by decide)
theorem sub5 : Piece (ReadyK 3424) (ReadyK 3904) 3139 3200 0 0 166 15 :=
  s5a.join (s5b.join (s5c.join (s5d.join (s5e.join (s5f.join (s5g.join s5h (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
theorem pair23 : Piece (Ready 2048 3904) (Ready 2048 3904) 3200 3234 48 (48+48) 24 0 :=
  subPairPX (p := 3200) (c1 := 1024) (c2 := 1120) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem pair45 : Piece (Ready 2048 3904) (Ready 2048 3904) 3234 3268 48 (48+48) 24 0 :=
  subPairPX (p := 3234) (c1 := 1344) (c2 := 1824) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
end sub

theorem path : Piece (ReadyK 3072) TallK 3092 3461 312 570 486 26 :=
  sub2.join (sub3.join (sub4.join (sub5.join (Piece.pre (pair23.join (pair45.join
    (Piece.join (@start_pathK 2048 3904) path_tailN (by decide)) (by decide)) (by decide))
    (fun _ h => h.1)) (by decide)) (by decide)) (by decide)) (by decide)

end C19B.Op
