import CommitGolfCandidate.C19B.OpenLower
import CommitGolfCandidate.C19B.OpenUpper
import CommitGolfCandidate.C19B.OpenFieldK
import CommitGolfCandidate.C19B.OpenFieldAB
import CommitGolfCandidate.C19B.OpenSub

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
    (bd : p+4*n+5+L+18 ≤ 4919) (mask : m < 32) (size : n < 32)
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
  rintro t ⟨pt,st,dst,ct⟩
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
  rintro t ⟨pt,st,dst,ct⟩
  exact ⟨pt,gv.saved st dst,rv.trans st.rest,ct⟩

/-- The upper fields also need the length constant. -/
def TallK (s : MachineState) : Prop := Tall s ∧ s.getReg .x11 = 64

theorem start_pathK (x y : Nat) : Piece (Ready x y) TallK 3268 3270 0 0 2 0 := by
  intro s a b u pc g cur hu _ _
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  have ok : linearOK s tagPath := by
    simp only [tagPath,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have code : covers 3268 tagPath = true := by decide +kernel
  apply (straight pc code ok).imp
  rintro _ ⟨p,rfl⟩
  refine ⟨p,⟨⟨g.trap,?_⟩,g.bytes⟩,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,cur.fast,cur.slow,cur.used⟩
  change (bv 16777216 + s.getReg .x19).toNat < _
  rw [BitVec.toNat_add,bv,BitVec.toNat_ofNat,two_pow_64]
  have := g.idx;omega

theorem high_pieceK {p r : Nat} {i : BitVec 6} (loc : covers p (highAt i) = true)
    (code : covers (p+4) (fieldK r) = true) (bd : p+24 ≤ 4919) (sm : r < 64) :
    Piece TallK TallK p (p+24) 24 r 19 0 := by
  intro s a b u pc g cur hu aw bw
  have ok : linearOK s (highAt i) := by
    simp only [highAt,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let t := seq s (highAt i)
  let x := (s.getReg .x26 >>> i.toNat) ^^^ signExtend12 1
  have bound : x.toNat < 33554432 := by
    unfold x; rw [BitVec.toNat_xor]
    exact Nat.xor_lt_two_pow (n := 25) ((shifted _ i).trans_lt g.1.idx) (by decide)
  obtain ⟨y,hy,yr⟩ := ix32 (x := x) (show s.getReg .x9=bv 8589934592 from g.1.trap)
    bound (by decide) (by decide)
  have hz : t.getReg .x27 = bv y := hy
  have hs : Stable s t := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ct : Cursor a b u t := ⟨cur.fast,cur.slow,cur.used⟩
  rw [show 19+5*((u+r)/64) = 4+(15+5*((u+r)/64)) by omega]
  refine (straight pc loc ok).bind (a := 15+5*((u+r)/64)) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (field_stepK (p := p+4) pt code (by omega) hu sm (hs.x11.trans g.2) ct hz aw.front bw.front yr).imp
  rintro v ⟨pv,sv,cv⟩
  rw [show p+4+20 = p+24 by omega] at pv
  have st := hs.trans sv
  exact ⟨pv,⟨st.tall g.1,st.x11.trans g.2⟩,st.rest,cv⟩

theorem high_pieceN {p r : Nat} {i : BitVec 6} (loc : covers p (highAt i) = true)
    (code : covers (p+4) (fieldN r) = true) (bd : p+22 ≤ 4919) (sm : r < 64) :
    Piece TallK TallK p (p+22) 24 r 17 0 := by
  intro s a b u pc g cur hu aw bw
  have ok : linearOK s (highAt i) := by
    simp only [highAt,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let t := seq s (highAt i)
  let x := (s.getReg .x26 >>> i.toNat) ^^^ signExtend12 1
  have bound : x.toNat < 33554432 := by
    unfold x; rw [BitVec.toNat_xor]
    exact Nat.xor_lt_two_pow (n := 25) ((shifted _ i).trans_lt g.1.idx) (by decide)
  obtain ⟨y,hy,yr⟩ := ix32 (x := x) (show s.getReg .x9=bv 8589934592 from g.1.trap)
    bound (by decide) (by decide)
  have hz : t.getReg .x27 = bv y := hy
  have hs : Stable s t := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ct : Cursor a b u t := ⟨cur.fast,cur.slow,cur.used⟩
  rw [show 17+5*((u+r)/64) = 4+(13+5*((u+r)/64)) by omega]
  refine (straight pc loc ok).bind (a := 13+5*((u+r)/64)) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (field_stepN (p := p+4) pt code (by omega) hu sm (hs.x11.trans g.2) ct hz aw.front bw.front yr).imp
  rintro v ⟨pv,sv,cv⟩
  rw [show p+4+18 = p+22 by omega] at pv
  have st := hs.trans sv
  exact ⟨pv,⟨st.tall g.1,st.x11.trans g.2⟩,st.rest,cv⟩

/-- A locator for height `i`: only `x1` and `x27` change. -/
theorem high_locate {s : MachineState} {p : Nat} {i : BitVec 6} (pc : At p s) (g : TallK s)
    (loc : covers p (highAt i) = true) :
    Seg s 4 0 (fun v => At (p+4) v ∧ Stable s v ∧ v.getReg .x2 = s.getReg .x2 ∧
      v.getReg .x15 = s.getReg .x15 ∧ v.getReg .x22 = s.getReg .x22 ∧
      v.getReg .x23 = s.getReg .x23 ∧ ∃ y, v.getReg .x27 = bv y ∧ Readable y) := by
  have ok : linearOK s (highAt i) := by
    simp only [highAt,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let x := (s.getReg .x26 >>> i.toNat) ^^^ signExtend12 1
  have bound : x.toNat < 33554432 := by
    unfold x; rw [BitVec.toNat_xor]
    exact Nat.xor_lt_two_pow (n := 25) ((shifted _ i).trans_lt g.1.idx) (by decide)
  obtain ⟨y,hy,yr⟩ := ix32 (x := x) (show s.getReg .x9=bv 8589934592 from g.1.trap)
    bound (by decide) (by decide)
  apply (straight pc loc ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,y,hy,yr⟩

/-- Two retained heights: the first field leaves its bit count in `x2`, the second returns it to `x23`. -/
theorem pair_pieceN {p r1 r2 : Nat} {i j : BitVec 6} (loc1 : covers p (highAt i) = true)
    (code1 : covers (p+4) (fieldA r1) = true) (loc2 : covers (p+21) (highAt j) = true)
    (code2 : covers (p+25) (fieldB r2) = true) (bd : p+42 ≤ 4919) (s1 : r1 < 64) (s2 : r2 < 64) :
    Piece TallK TallK p (p+42) 48 (r1+r2) 32 0 := by
  intro s a b u pc g cur hu aw bw
  have sum : (u+r1)/64 + ((u+r1)%64+r2)/64 = (u+(r1+r2))/64 := by omega
  have rem : ((u+r1)%64+r2)%64 = (u+(r1+r2))%64 := by omega
  rw [show 32+5*((u+(r1+r2))/64) =
    4+((12+5*((u+r1)/64))+(4+(12+5*(((u+r1)%64+r2)/64)))) by omega]
  refine (high_locate pc g loc1).bind (a := (12+5*((u+r1)/64))+(4+(12+5*(((u+r1)%64+r2)/64))))
    (b := 0) ?_
  rintro t ⟨pt,st,_,f1,l1,u1,y,hy,yr⟩
  have ct : Cursor a b u t := ⟨f1.trans cur.fast,l1.trans cur.slow,u1.trans cur.used⟩
  have gt : TallK t := ⟨st.tall g.1,st.x11.trans g.2⟩
  have bw1 : Window (b+8*((u+r1)/64)) :=
    (bw.next (8*((u+r1)/64)) (8*(((u+r1)%64+r2)/64)) (by omega) (by omega)).front
  refine (field_stepA pt code1 (by omega) hu s1 gt.2 ct hy aw.front bw.front yr).bind
    (a := 4+(12+5*(((u+r1)%64+r2)/64))) (b := 0) ?_
  rintro v ⟨pv,sv,cv⟩
  rw [show p+4+17 = p+21 by omega] at pv
  have gv : TallK v := ⟨sv.tall gt.1,sv.x11.trans gt.2⟩
  refine (high_locate pv gv loc2).bind (a := 12+5*(((u+r1)%64+r2)/64)) (b := 0) ?_
  rintro w ⟨pw,sw,x2w,f2,l2,_,y2,hy2,yr2⟩
  have cw : CursorX (a+24) (b+8*((u+r1)/64)) ((u+r1)%64) w :=
    ⟨f2.trans cv.fast,l2.trans cv.slow,x2w.trans cv.used⟩
  have gw : TallK w := ⟨sw.tall gv.1,sw.x11.trans gv.2⟩
  apply (field_stepB (p := p+21+4) pw code2 (by omega) (by omega) s2 gw.2 cw hy2
    (aw.next 24 24 (by omega) (by decide)).front bw1 yr2).imp
  rintro z ⟨pz,sz,cz⟩
  rw [show p+21+4+17 = p+42 by omega] at pz
  have stz := st.trans (sv.trans (sw.trans sz))
  refine ⟨pz,⟨stz.tall g.1,stz.x11.trans g.2⟩,stz.rest,?_⟩
  rw [show a+48 = a+24+24 by omega, ← rem,
    show b+8*((u+(r1+r2))/64) = b+8*((u+r1)/64)+8*(((u+r1)%64+r2)/64) by omega]
  exact cz

theorem pathP6 : Piece TallK TallK 3270 3312 48 (46+46) 32 0 :=
  pair_pieceN (i := 6) (j := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)
theorem pathP8 : Piece TallK TallK 3312 3354 48 (46+43) 32 0 :=
  pair_pieceN (i := 8) (j := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)
theorem pathP10 : Piece TallK TallK 3354 3396 48 (41+40) 32 0 :=
  pair_pieceN (i := 10) (j := 11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)
theorem pathP12 : Piece TallK TallK 3396 3438 48 (39+39) 32 0 :=
  pair_pieceN (i := 12) (j := 13) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)
theorem pathP14 : Piece TallK TallK 3438 3480 48 (39+39) 32 0 :=
  pair_pieceN (i := 14) (j := 15) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)

/-- Two rebuilt levels written back to back once both levels' rows are built: the lower
level is addressed relative to the upper level's base (`LocOff … d`), the first field
leaves its count in `x2` and the second returns it to `x23`. -/
theorem lowPairP {p xA L1 L2 mA mB dA y z : Nat} {iA iB : BitVec 6} {codeA codeB : List Instr}
    (lcA : LocOff codeA iA mA dA) (lA : codeA.length = L1) (pA : price codeA = L1)
    (lcB : LocOff codeB iB mB 0) (lB : codeB.length = L2) (pB : price codeB = L2)
    (locA : covers p codeA = true) (code1 : covers (p+L1) (fieldA 48) = true)
    (locB : covers (p+L1+17) codeB = true) (code2 : covers (p+L1+17+L2) (fieldB 48) = true)
    (bd : p+L1+17+L2+17 ≤ 4919) (mA32 : mA < 32) (mB32 : mB < 32)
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

theorem path_tailN : Piece TallK TallK 3270 3480 240 418 160 0 :=
  (pathP6.join (pathP8.join (pathP10.join (pathP12.join pathP14 (by decide)) (by decide))
    (by decide)) (by decide))

section sub
private theorem n64 : signExtend12 (BitVec.ofNat 12 4032) = BitVec.ofNat 64 (2^64-64) := by decide
private theorem n128 : signExtend12 (BitVec.ofNat 12 3968) = BitVec.ofNat 64 (2^64-128) := by decide
private theorem n256 : signExtend12 (BitVec.ofNat 12 3840) = BitVec.ofNat 64 (2^64-256) := by decide
private theorem n512 : signExtend12 (BitVec.ofNat 12 3584) = BitVec.ofNat 64 (2^64-512) := by decide
private theorem n32 : signExtend12 (BitVec.ofNat 12 4064) = BitVec.ofNat 64 (2^64-32) := by decide

theorem s2a : Piece (Ready 2048 3072) (Src 3072) 3080 3084 0 0 4 0 :=
  startP (p := 3080) (w := 3072) start2 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide)
theorem s2b : Piece (Src 3072) (Ready 2048 3104) 3084 3087 0 0 10 1 :=
  levelP (p := 3084) (n := 0) (w := 3072) (by decide +kernel) (by decide) (by decide)
theorem sub2 : Piece (Ready 2048 3072) (Ready 2048 3104) 3080 3087 0 0 14 1 :=
  s2a.join s2b (by decide)
theorem s3a : Piece (Ready 2048 3104) (Src 3104) 3087 3091 0 0 4 0 :=
  startP (p := 3087) (w := 3104) start3 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide)
theorem s3b : Piece (Src 3104) (Ready 2048 3168) 3091 3098 0 0 21 2 :=
  levelP (p := 3091) (n := 1) (w := 3104) (by decide +kernel) (by decide) (by decide)
theorem s3c : Piece (Ready 2048 3168) (Src 3168) 3098 3099 0 0 1 0 :=
  contP (p := 3098) (w := 3168) (k := 64) (by decide +kernel) n64 (by decide) (by decide) (by decide) (by decide)
theorem s3d : Piece (Src 3168) (Ready 2048 3200) 3099 3102 0 0 10 1 :=
  levelP (p := 3099) (n := 0) (w := 3168) (by decide +kernel) (by decide) (by decide)
theorem sub3 : Piece (Ready 2048 3104) (Ready 2048 3200) 3087 3102 0 0 36 3 :=
  s3a.join (s3b.join (s3c.join s3d (by decide)) (by decide)) (by decide)
theorem pair23 : Piece (Ready 2048 3200) (Ready 2048 3200) 3102 3138 48 (48+48) 26 0 :=
  subPairP (p := 3102) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) n128 n32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem s4a : Piece (Ready 2048 3200) (Src 3200) 3138 3142 0 0 4 0 :=
  startP (p := 3138) (w := 3200) start4 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide)
theorem s4b : Piece (Src 3200) (Ready 2048 3328) 3142 3157 0 0 43 4 :=
  levelP (p := 3142) (n := 3) (w := 3200) (by decide +kernel) (by decide) (by decide)
theorem s4c : Piece (Ready 2048 3328) (Src 3328) 3157 3158 0 0 1 0 :=
  contP (p := 3157) (w := 3328) (k := 128) (by decide +kernel) n128 (by decide) (by decide) (by decide) (by decide)
theorem s4d : Piece (Src 3328) (Ready 2048 3392) 3158 3165 0 0 21 2 :=
  levelP (p := 3158) (n := 1) (w := 3328) (by decide +kernel) (by decide) (by decide)
theorem s4e : Piece (Ready 2048 3392) (Src 3392) 3165 3166 0 0 1 0 :=
  contP (p := 3165) (w := 3392) (k := 64) (by decide +kernel) n64 (by decide) (by decide) (by decide) (by decide)
theorem s4f : Piece (Src 3392) (Ready 2048 3424) 3166 3169 0 0 10 1 :=
  levelP (p := 3166) (n := 0) (w := 3392) (by decide +kernel) (by decide) (by decide)
theorem sub4 : Piece (Ready 2048 3200) (Ready 2048 3424) 3138 3169 0 0 80 7 :=
  s4a.join (s4b.join (s4c.join (s4d.join (s4e.join s4f (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
theorem s5a : Piece (Ready 2048 3424) (Src 3424) 3169 3173 0 0 4 0 :=
  startP (p := 3169) (w := 3424) start5 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide)
theorem s5b : Piece (Src 3424) (Ready 2048 3680) 3173 3204 0 0 87 8 :=
  levelP (p := 3173) (n := 7) (w := 3424) (by decide +kernel) (by decide) (by decide)
theorem s5c : Piece (Ready 2048 3680) (Src 3680) 3204 3205 0 0 1 0 :=
  contP (p := 3204) (w := 3680) (k := 256) (by decide +kernel) n256 (by decide) (by decide) (by decide) (by decide)
theorem s5d : Piece (Src 3680) (Ready 2048 3808) 3205 3220 0 0 43 4 :=
  levelP (p := 3205) (n := 3) (w := 3680) (by decide +kernel) (by decide) (by decide)
theorem s5e : Piece (Ready 2048 3808) (Src 3808) 3220 3221 0 0 1 0 :=
  contP (p := 3220) (w := 3808) (k := 128) (by decide +kernel) n128 (by decide) (by decide) (by decide) (by decide)
theorem s5f : Piece (Src 3808) (Ready 2048 3872) 3221 3228 0 0 21 2 :=
  levelP (p := 3221) (n := 1) (w := 3808) (by decide +kernel) (by decide) (by decide)
theorem s5g : Piece (Ready 2048 3872) (Src 3872) 3228 3229 0 0 1 0 :=
  contP (p := 3228) (w := 3872) (k := 64) (by decide +kernel) n64 (by decide) (by decide) (by decide) (by decide)
theorem s5h : Piece (Src 3872) (Ready 2048 3904) 3229 3232 0 0 10 1 :=
  levelP (p := 3229) (n := 0) (w := 3872) (by decide +kernel) (by decide) (by decide)
theorem sub5 : Piece (Ready 2048 3424) (Ready 2048 3904) 3169 3232 0 0 168 15 :=
  s5a.join (s5b.join (s5c.join (s5d.join (s5e.join (s5f.join (s5g.join s5h (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
theorem pair45 : Piece (Ready 2048 3904) (Ready 2048 3904) 3232 3268 48 (48+48) 26 0 :=
  subPairP (p := 3232) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) n512 n32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
end sub

theorem path : Piece (Ready 2048 3072) TallK 3080 3480 336 610 512 26 :=
  sub2.join (sub3.join (pair23.join (sub4.join (sub5.join (pair45.join
    (Piece.join (@start_pathK 2048 3904) path_tailN (by decide)) (by decide)) (by decide))
    (by decide)) (by decide)) (by decide)) (by decide)

end C19B.Op
