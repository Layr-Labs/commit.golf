import CommitGolfCandidate.C19B.OpenLower
import CommitGolfCandidate.C19B.OpenUpper
import CommitGolfCandidate.C19B.OpenFieldK
import CommitGolfCandidate.C19B.OpenFieldAB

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

theorem low2 : Piece (Ready 2048 3072) (Ready 3072 3584) 3080 3167 24 48 194 16 :=
  lowerL (p := 3080) (n := 15) (i := 2) (m := 15) (x := 2048) (y := 3072) loc2c rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem low3 : Piece (Ready 3072 3584) (Ready 3584 3840) 3167 3222 24 48 106 8 :=
  lowerL (p := 3167) (n := 7) (i := 3) (m := 7) (x := 3072) (y := 3584) loc3c rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem low4 : Piece (Ready 3584 3840) (Ready 3840 3968) 3222 3261 24 48 62 4 :=
  lowerL (p := 3222) (n := 3) (i := 4) (m := 3) (x := 3584) (y := 3840) loc4c rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem low5 : Piece (Ready 3840 3968) (Ready 3968 4032) 3261 3291 24 48 39 2 :=
  lowerL (p := 3261) (n := 1) (i := 5) (m := 1) (x := 3840) (y := 3968) loc5c rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The upper fields also need the length constant. -/
def TallK (s : MachineState) : Prop := Tall s ∧ s.getReg .x11 = 64

theorem start_pathK (x y : Nat) : Piece (Ready x y) TallK 3291 3293 0 0 2 0 := by
  intro s a b u pc g cur hu _ _
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  have ok : linearOK s tagPath := by
    simp only [tagPath,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have code : covers 3291 tagPath = true := by decide +kernel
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

theorem pathP6 : Piece TallK TallK 3293 3335 48 (46+46) 32 0 :=
  pair_pieceN (i := 6) (j := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)
theorem pathP8 : Piece TallK TallK 3335 3377 48 (46+43) 32 0 :=
  pair_pieceN (i := 8) (j := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)
theorem pathP10 : Piece TallK TallK 3377 3419 48 (41+40) 32 0 :=
  pair_pieceN (i := 10) (j := 11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)
theorem pathP12 : Piece TallK TallK 3419 3461 48 (39+39) 32 0 :=
  pair_pieceN (i := 12) (j := 13) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)
theorem pathP14 : Piece TallK TallK 3461 3503 48 (39+39) 32 0 :=
  pair_pieceN (i := 14) (j := 15) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem path_tailN : Piece TallK TallK 3293 3503 240 418 160 0 :=
  (pathP6.join (pathP8.join (pathP10.join (pathP12.join pathP14 (by decide)) (by decide))
    (by decide)) (by decide))

theorem path : Piece (Ready 2048 3072) TallK 3080 3503 336 610 563 30 :=
  low2.join (low3.join (low4.join (low5.join (Piece.join (@start_pathK 3968 4032) path_tailN (by decide))
    (by decide)) (by decide)) (by decide)) (by decide)

end C19B.Op
