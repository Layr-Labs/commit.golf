import CommitGolfCandidate.C19B.OpenLower
import CommitGolfCandidate.C19B.OpenUpper
import CommitGolfCandidate.C19B.OpenFieldK

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The remaining four rebuild levels and all fourteen split fields, laid out
straight-line in otherwise unused opening words (3081..3519) and returning to the
record loop tail (3519..3522: advance, count, `bne` back to the record head). Each lower level is: the two register
moves, the unrolled rows, the sibling locator and an unmasked split field (the
rebuilt node is already trimmed to 240 bits). The upper fields are unmasked too:
the retained nodes of an honest trapdoor already fit their widths. -/

theorem lowerN {p n m x y : Nat} {i : BitVec 6}
    (initOp : covers p prepJ = true)
    (block : covers (p+2) (rowsU 64 1 n) = true)
    (source : covers (p+4*n+5) (scratchAt i m) = true)
    (code : covers (p+4*n+10) (fieldN 48) = true)
    (bd : p+4*n+28 ≤ 4919) (mask : m < 32) (size : n < 32)
    (sx : x ≤ 8192) (al : x%8=0) (lim : y+32*(n+1) ≤ 8192) (ya : y%8=0) :
    Piece (Ready x y) (Ready y (y+32*(n+1))) p (p+4*n+28) 24 48 (30+11*n) (n+1) := by
  intro s a b u pc g cur hu aw bw
  rw [show 30+11*n+5*((u+48)/64)=2+((11*n+10)+(5+(13+5*((u+48)/64)))) by omega]
  have hr := prepare_rowJ pc initOp g cur
  conv => arg 3; rw [← Nat.zero_add (n+1),← Nat.add_zero (n+1),← Nat.add_zero (n+1+0)]
  refine hr.bind (a := (11*n+10)+(5+(13+5*((u+48)/64)))) (b := n+1+0+0) ?_
  rintro v ⟨pv,rv,gv,row,cv⟩
  have built := rebuildU (by decide) (by decide) (by decide) n block pv cv
    row al ya (by omega) lim
  rw [show (10+1)*n+(9+1) = 11*n+10 by ring,show p+2+(3+1)*n+(2+1) = p+4*n+5 by ring] at built
  refine built.bind (a := 5+(13+5*((u+48)/64))) (b := 0+0) ?_
  rintro t ⟨pt,st,dst,ct⟩
  have ht := gv.saved st dst
  refine (scratch (p := p+4*n+5) pt source mask ht.base (by omega) ya ct).bind (a := 13+5*((u+48)/64)) (b := 0) ?_
  rintro z ⟨pz,sz,cz,w,src,r⟩
  have k64 : z.getReg .x11 = 64 := sz.x11.trans ht.bytes
  apply (field_stepN (p := p+4*n+10) pz code (by omega) hu (by decide) k64 cz src aw.front bw.front r).imp
  rintro v' ⟨pv',sv',cv'⟩
  have keep := sz.trans sv'
  rw [show p+4*n+10+18 = p+4*n+28 by omega] at pv'
  exact ⟨pv',ht.saved keep.save (keep.x12.trans dst),rv.trans (st.rest.trans keep.rest),cv'⟩

theorem low2 : Piece (Ready 2048 3072) (Ready 3072 3584) 3081 3169 24 48 195 16 :=
  lowerN (p := 3081) (n := 15) (i := 2) (m := 15) (x := 2048) (y := 3072)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem low3 : Piece (Ready 3072 3584) (Ready 3584 3840) 3169 3225 24 48 107 8 :=
  lowerN (p := 3169) (n := 7) (i := 3) (m := 7) (x := 3072) (y := 3584)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem low4 : Piece (Ready 3584 3840) (Ready 3840 3968) 3225 3265 24 48 63 4 :=
  lowerN (p := 3225) (n := 3) (i := 4) (m := 3) (x := 3584) (y := 3840)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem low5 : Piece (Ready 3840 3968) (Ready 3968 4032) 3265 3297 24 48 41 2 :=
  lowerN (p := 3265) (n := 1) (i := 5) (m := 1) (x := 3840) (y := 3968)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The upper fields also need the length constant. -/
def TallK (s : MachineState) : Prop := Tall s ∧ s.getReg .x11 = 64

theorem start_pathK (x y : Nat) : Piece (Ready x y) TallK 3297 3299 0 0 2 0 := by
  intro s a b u pc g cur hu _ _
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  have ok : linearOK s tagPath := by
    simp only [tagPath,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have code : covers 3297 tagPath = true := by decide +kernel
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

theorem pathN6 : Piece TallK TallK 3299 3321 24 46 17 0 :=
  high_pieceN (i := 6) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
theorem pathN7 : Piece TallK TallK 3321 3343 24 46 17 0 :=
  high_pieceN (i := 7) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
theorem pathN8 : Piece TallK TallK 3343 3365 24 46 17 0 :=
  high_pieceN (i := 8) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
theorem pathN9 : Piece TallK TallK 3365 3387 24 43 17 0 :=
  high_pieceN (i := 9) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
theorem pathN10 : Piece TallK TallK 3387 3409 24 41 17 0 :=
  high_pieceN (i := 10) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
theorem pathN11 : Piece TallK TallK 3409 3431 24 40 17 0 :=
  high_pieceN (i := 11) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
theorem pathN12 : Piece TallK TallK 3431 3453 24 39 17 0 :=
  high_pieceN (i := 12) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
theorem pathN13 : Piece TallK TallK 3453 3475 24 39 17 0 :=
  high_pieceN (i := 13) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
theorem pathN14 : Piece TallK TallK 3475 3497 24 39 17 0 :=
  high_pieceN (i := 14) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
theorem pathN15 : Piece TallK TallK 3497 3519 24 39 17 0 :=
  high_pieceN (i := 15) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

theorem path_tailN : Piece TallK TallK 3299 3519 240 418 170 0 :=
  (pathN6.join (pathN7.join (pathN8.join (pathN9.join (pathN10.join (pathN11.join (pathN12.join
    (pathN13.join (pathN14.join pathN15 (by decide)) (by decide)) (by decide))
    (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))

theorem path : Piece (Ready 2048 3072) TallK 3081 3519 336 610 578 30 :=
  low2.join (low3.join (low4.join (low5.join (Piece.join (@start_pathK 3968 4032) path_tailN (by decide))
    (by decide)) (by decide)) (by decide)) (by decide)

end C19B.Op
