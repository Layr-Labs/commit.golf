import CommitGolfCandidate.C19B.OpenLower
import CommitGolfCandidate.C19B.OpenUpper
import CommitGolfCandidate.C19B.OpenFieldK
import CommitGolfCandidate.C19B.OpenFieldAB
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

/-- The upper fields also need the length constant. -/
def TallK (s : MachineState) : Prop := Tall s ∧ s.getReg .x11 = 64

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

theorem start_pathKD (d x y : Nat) : PieceD d (Ready x y) TallK 4657 4659 0 0 2 0 := by
  intro s a0 b u pc g f0 cur hu _ _
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.add_zero]
  have ok : linearOK s tagPath := by
    simp only [tagPath,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have code : covers 4657 tagPath = true := by decide +kernel
  apply (straight pc code ok).imp
  rintro _ ⟨p,rfl⟩
  refine ⟨p,⟨⟨g.trap,?_⟩,g.bytes⟩,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,f0,?_⟩
  · change (bv 16777216 + s.getReg .x19).toNat < _
    rw [BitVec.toNat_add,bv,BitVec.toNat_ofNat,two_pow_64]
    have := g.idx;omega
  · exact ⟨by rw [shiftF_x15]; change s.getReg .x15 + bv d = _; rw [← shiftF_x15]; exact cur.fast,
           (shiftF_reg d _ (by decide)).trans ((shiftF_reg d s (by decide)).symm.trans cur.slow),
           (shiftF_reg d _ (by decide)).trans ((shiftF_reg d s (by decide)).symm.trans cur.used)⟩

theorem pair_pieceND {d p r1 r2 : Nat} {i j : BitVec 6} (loc1 : covers p (highAt i) = true)
    (code1 : covers (p+4) (fieldAD d r1) = true) (loc2 : covers (p+20) (highAt j) = true)
    (code2 : covers (p+24) (fieldBD (d+24) r2) = true) (bd : p+40 ≤ 4919)
    (hd : d+40 < 2048) (dal : d%8=0) (s1 : r1 < 64) (s2 : r2 < 64) :
    PieceD d TallK TallK p (p+40) 48 (r1+r2) 30 0 := by
  intro s a0 b u pc g f0 cur hu aw bw
  have sum : (u+r1)/64 + ((u+r1)%64+r2)/64 = (u+(r1+r2))/64 := by omega
  have rem : ((u+r1)%64+r2)%64 = (u+(r1+r2))%64 := by omega
  rw [show 30+5*((u+(r1+r2))/64) =
    4+((11+5*((u+r1)/64))+(4+(11+5*(((u+r1)%64+r2)/64)))) by omega]
  refine (high_locate pc g loc1).bind (a := (11+5*((u+r1)/64))+(4+(11+5*(((u+r1)%64+r2)/64))))
    (b := 0) ?_
  rintro t ⟨pt,st,_,f1,l1,u1,y,hy,yr⟩
  have ft : t.getReg .x15 = bv a0 := f1.trans f0
  have ct : Cursor (a0+d) b u (shiftF d t) :=
    ⟨by rw [shiftF_x15, f1, ← shiftF_x15]; exact cur.fast,
     (shiftF_reg d t (by decide)).trans (l1.trans ((shiftF_reg d s (by decide)).symm.trans cur.slow)),
     (shiftF_reg d t (by decide)).trans (u1.trans ((shiftF_reg d s (by decide)).symm.trans cur.used))⟩
  have gt : TallK t := ⟨st.tall g.1,st.x11.trans g.2⟩
  have bw1 : Window (b+8*((u+r1)/64)) :=
    (bw.next (8*((u+r1)/64)) (8*(((u+r1)%64+r2)/64)) (by omega) (by omega)).front
  refine (field_stepAD pt code1 (by omega) hu s1 gt.2 ft ct hy (by omega) dal
    ⟨aw.1,by have := aw.2.1;omega,aw.2.2⟩ bw.front yr).bind
    (a := 4+(11+5*(((u+r1)%64+r2)/64))) (b := 0) ?_
  rintro v ⟨pv,sv,fv,cv⟩
  rw [show p+4+16 = p+20 by omega] at pv
  have gv : TallK v := ⟨sv.tall gt.1,sv.x11.trans gt.2⟩
  refine (high_locate pv gv loc2).bind (a := 11+5*(((u+r1)%64+r2)/64)) (b := 0) ?_
  rintro w ⟨pw,sw,x2w,f2,l2,_,y2,hy2,yr2⟩
  have fw : w.getReg .x15 = bv a0 := f2.trans fv
  have cw : CursorX (a0+(d+24)) (b+8*((u+r1)/64)) ((u+r1)%64) (shiftF (d+24) w) :=
    ⟨by rw [shiftF_x15, f2, ← shiftF_x15]; exact cv.fast,
     (shiftF_reg (d+24) w (by decide)).trans (l2.trans ((shiftF_reg (d+24) v (by decide)).symm.trans cv.slow)),
     (shiftF_reg (d+24) w (by decide)).trans (x2w.trans ((shiftF_reg (d+24) v (by decide)).symm.trans cv.used))⟩
  have gw : TallK w := ⟨sw.tall gv.1,sw.x11.trans gv.2⟩
  apply (field_stepBD (p := p+20+4) pw code2 (by omega) (by omega) s2 gw.2 fw cw hy2
    (by omega) (by omega) ⟨aw.1,by have := aw.2.1;omega,aw.2.2⟩ bw1 yr2).imp
  rintro z ⟨pz,sz,fz,cz⟩
  rw [show p+20+4+16 = p+40 by omega] at pz
  have stz := st.trans (sv.trans (sw.trans sz))
  refine ⟨pz,⟨stz.tall g.1,stz.x11.trans g.2⟩,stz.rest,fz,?_⟩
  rw [show d+48 = d+24+24 by omega, ← rem,
    show b+8*((u+(r1+r2))/64) = b+8*((u+r1)/64)+8*(((u+r1)%64+r2)/64) by omega]
  exact cz

theorem pathP6 : PieceD 96 TallK TallK 4659 4699 48 (46+46) 30 0 :=
  pair_pieceND (i := 6) (j := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem pathP8 : PieceD 144 TallK TallK 4699 4739 48 (46+43) 30 0 :=
  pair_pieceND (i := 8) (j := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem pathP10 : PieceD 192 TallK TallK 4739 4779 48 (41+39) 30 0 :=
  pair_pieceND (i := 10) (j := 11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem pathP12 : PieceD 240 TallK TallK 4779 4819 48 (39+39) 30 0 :=
  pair_pieceND (i := 12) (j := 13) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem pathP14 : PieceD 288 TallK TallK 4819 4859 48 (39+39) 30 0 :=
  pair_pieceND (i := 14) (j := 15) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem path_tailND : PieceD 96 TallK TallK 4659 4859 240 417 150 0 :=
  pathP6.join (pathP8.join (pathP10.join (pathP12.join pathP14)))

section sub
private theorem n64 : signExtend12 (BitVec.ofNat 12 4032) = BitVec.ofNat 64 (2^64-64) := by decide
private theorem n128 : signExtend12 (BitVec.ofNat 12 3968) = BitVec.ofNat 64 (2^64-128) := by decide
private theorem n256 : signExtend12 (BitVec.ofNat 12 3840) = BitVec.ofNat 64 (2^64-256) := by decide

theorem s2a : Piece (ReadyK 3072) (SrcK 3072) 4485 4487 0 0 2 0 :=
  chainP (p := 4485) chain2 rfl rfl (by decide +kernel) (by decide) (by decide)
theorem s2b : Piece (SrcK 3072) (ReadyK 3104) 4487 4490 0 0 10 1 :=
  levelPK (p := 4487) (n := 0) (w := 3072) (by decide +kernel) (by decide) (by decide)
theorem sub2 : Piece (ReadyK 3072) (ReadyK 3104) 4485 4490 0 0 12 1 :=
  s2a.join s2b (by decide)
theorem s3a : Piece (ReadyK 3104) (SrcK 3104) 4490 4492 0 0 2 0 :=
  chainP (p := 4490) chain3 rfl rfl (by decide +kernel) (by decide) (by decide)
theorem s3b : Piece (SrcK 3104) (ReadyK 3168) 4492 4499 0 0 21 2 :=
  levelPK (p := 4492) (n := 1) (w := 3104) (by decide +kernel) (by decide) (by decide)
theorem s3c : Piece (ReadyK 3168) (SrcK 3168) 4499 4500 0 0 1 0 :=
  contPK (p := 4499) (w := 3168) (k := 64) (by decide +kernel) n64 (by decide) (by decide) (by decide) (by decide)
theorem s3d : Piece (SrcK 3168) (ReadyK 3200) 4500 4503 0 0 10 1 :=
  levelPK (p := 4500) (n := 0) (w := 3168) (by decide +kernel) (by decide) (by decide)
theorem sub3 : Piece (ReadyK 3104) (ReadyK 3200) 4490 4503 0 0 34 3 :=
  s3a.join (s3b.join (s3c.join s3d (by decide)) (by decide)) (by decide)
theorem s4a : Piece (ReadyK 3200) (SrcK 3200) 4503 4505 0 0 2 0 :=
  chainP (p := 4503) chain4 rfl rfl (by decide +kernel) (by decide) (by decide)
theorem s4b : Piece (SrcK 3200) (ReadyK 3328) 4505 4520 0 0 43 4 :=
  levelPK (p := 4505) (n := 3) (w := 3200) (by decide +kernel) (by decide) (by decide)
theorem s4c : Piece (ReadyK 3328) (SrcK 3328) 4520 4521 0 0 1 0 :=
  contPK (p := 4520) (w := 3328) (k := 128) (by decide +kernel) n128 (by decide) (by decide) (by decide) (by decide)
theorem s4d : Piece (SrcK 3328) (ReadyK 3392) 4521 4528 0 0 21 2 :=
  levelPK (p := 4521) (n := 1) (w := 3328) (by decide +kernel) (by decide) (by decide)
theorem s4e : Piece (ReadyK 3392) (SrcK 3392) 4528 4529 0 0 1 0 :=
  contPK (p := 4528) (w := 3392) (k := 64) (by decide +kernel) n64 (by decide) (by decide) (by decide) (by decide)
theorem s4f : Piece (SrcK 3392) (ReadyK 3424) 4529 4532 0 0 10 1 :=
  levelPK (p := 4529) (n := 0) (w := 3392) (by decide +kernel) (by decide) (by decide)
theorem sub4 : Piece (ReadyK 3200) (ReadyK 3424) 4503 4532 0 0 78 7 :=
  s4a.join (s4b.join (s4c.join (s4d.join (s4e.join s4f (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
theorem s5a : Piece (ReadyK 3424) (SrcK 3424) 4532 4534 0 0 2 0 :=
  chainP (p := 4532) chain5 rfl rfl (by decide +kernel) (by decide) (by decide)
theorem s5b : Piece (SrcK 3424) (ReadyK 3680) 4534 4565 0 0 87 8 :=
  levelPK (p := 4534) (n := 7) (w := 3424) (by decide +kernel) (by decide) (by decide)
theorem s5c : Piece (ReadyK 3680) (SrcK 3680) 4565 4566 0 0 1 0 :=
  contPK (p := 4565) (w := 3680) (k := 256) (by decide +kernel) n256 (by decide) (by decide) (by decide) (by decide)
theorem s5d : Piece (SrcK 3680) (ReadyK 3808) 4566 4581 0 0 43 4 :=
  levelPK (p := 4566) (n := 3) (w := 3680) (by decide +kernel) (by decide) (by decide)
theorem s5e : Piece (ReadyK 3808) (SrcK 3808) 4581 4582 0 0 1 0 :=
  contPK (p := 4581) (w := 3808) (k := 128) (by decide +kernel) n128 (by decide) (by decide) (by decide) (by decide)
theorem s5f : Piece (SrcK 3808) (ReadyK 3872) 4582 4589 0 0 21 2 :=
  levelPK (p := 4582) (n := 1) (w := 3808) (by decide +kernel) (by decide) (by decide)
theorem s5g : Piece (ReadyK 3872) (SrcK 3872) 4589 4590 0 0 1 0 :=
  contPK (p := 4589) (w := 3872) (k := 64) (by decide +kernel) n64 (by decide) (by decide) (by decide) (by decide)
theorem s5h : Piece (SrcK 3872) (ReadyK 3904) 4590 4593 0 0 10 1 :=
  levelPK (p := 4590) (n := 0) (w := 3872) (by decide +kernel) (by decide) (by decide)
theorem sub5 : Piece (ReadyK 3424) (ReadyK 3904) 4532 4593 0 0 166 15 :=
  s5a.join (s5b.join (s5c.join (s5d.join (s5e.join (s5f.join (s5g.join s5h (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)

theorem pair23D : PieceD 0 (Ready 2048 3904) (Ready 2048 3904) 4593 4625 48 (48+48) 22 0 :=
  subPairPXD (p := 4593) (d := 0) (c1 := 1024) (c2 := 1120)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
theorem pair45D : PieceD 48 (Ready 2048 3904) (Ready 2048 3904) 4625 4657 48 (48+48) 22 0 :=
  subPairPXD (p := 4625) (d := 48) (c1 := 1344) (c2 := 1824)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
end sub

def ReadyOrTall (s : MachineState) : Prop := Ready 2048 3904 s ∨ TallK s

theorem emit14D : PieceD 0 (Ready 2048 3904) TallK 4593 4859 336 609 196 0 :=
  pair23D.join (pair45D.join ((@start_pathKD 96 2048 3904).join path_tailND))

theorem emit14 : Piece (Ready 2048 3904) TallK 4593 4860 336 609 197 0 := by
  intro s a b u pc pre cur hu aw bw
  have c0 : Cursor (a+0) b u (shiftF 0 s) :=
    ⟨by rw [shiftF_x15, cur.fast, Nat.add_zero]; exact BitVec.ofNat_add_ofNat a 0,
     (shiftF_reg 0 s (by decide)).trans cur.slow,
     (shiftF_reg 0 s (by decide)).trans cur.used⟩
  rw [show 197+5*((u+609)/64) = (196+5*((u+609)/64))+1 by omega]
  refine (emit14D pc pre cur.fast c0 hu (by simpa using aw) bw).bind (a := 1) (b := 0) ?_
  rintro v ⟨pv,qv,rv,fv,cv⟩
  have cov : covers 4859 (bumpFast 336) = true := by decide +kernel
  have ok : linearOK v (bumpFast 336) := by
    simp only [bumpFast,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  apply (straight pv cov ok).imp
  rintro _ ⟨pz,rfl⟩
  have fz : (seq v (bumpFast 336)).getReg .x15 = bv (a+336) := by
    change v.getReg .x15 + signExtend12 (BitVec.ofNat 12 336) = _
    rw [fv, smallOff (by decide)]; exact BitVec.ofNat_add_ofNat a 336
  exact ⟨pz, ⟨⟨qv.1.trap, qv.1.idx⟩, qv.2⟩,
    rv.trans ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨fz, (shiftF_reg (0+336) v (by decide)).symm.trans cv.slow,
         (shiftF_reg (0+336) v (by decide)).symm.trans cv.used⟩⟩

theorem path : Piece (ReadyK 3072) TallK 4485 4860 336 609 487 26 :=
  sub2.join (sub3.join (sub4.join (sub5.join (Piece.pre emit14 (fun _ h => h.1))
    (by decide)) (by decide)) (by decide)) (by decide)

end C19B.Op
