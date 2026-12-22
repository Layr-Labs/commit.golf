import CommitGolfCandidate.C19B.OpenLower
import CommitGolfCandidate.C19B.OpenUpper
import CommitGolfCandidate.C19B.OpenFieldK
import CommitGolfCandidate.C19B.OpenFieldM
import CommitGolfCandidate.C19B.OpenRoot

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The remaining four rebuild levels and all fourteen split fields, laid out
straight-line in opening words 3092..3420 and followed by the record loop tail
(3421..3424: both cursor advances, `bne` back to the record head, exit jump). The
rebuilt nodes are already trimmed to 240 bits, so the lower fields are unmasked. The upper fields are unmasked too:
the retained nodes of an honest trapdoor already fit their widths. -/

/-- The record's upper-path setup: the leaf heap index. The two path constants
(`Consts`) are set once, before the record loop. -/
def tagPathC : List Instr := [.LUI .x26 4096, .ADD .x26 .x26 .x19]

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
  exact ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,
    _,val,by omega,by omega⟩

theorem start_pathK :
    Piece (fun s => Low s ∧ Consts s) TallK 3240 3242 0 2 0 := by
  intro s a b u pc g cur hu _ _
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  have ok : linearOK s tagPathC := by
    simp only [tagPathC,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have code : covers 3240 tagPathC = true := by decide +kernel
  apply (straight pc code ok).imp
  rintro _ ⟨p,rfl⟩
  obtain ⟨g,k⟩ := g
  refine ⟨p,⟨⟨g.trap,?_⟩,g.bytes,k.1,k.2.1⟩,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,cur.fast,cur.slow,cur.used⟩
  change (bv 16777216 + s.getReg .x19).toNat < _
  rw [BitVec.toNat_add,bv,BitVec.toNat_ofNat,two_pow_64]
  have := g.idx;omega

/-- Single masked retained height. -/
theorem high_pieceM {p r d : Nat} {i : BitVec 6} (loc : covers p (highX i) = true)
    (code : covers (p+3) (fieldM d r) = true) (bd : p+21 ≤ 4937)
    (dd : d+24 ≤ 384) (dal : d%8=0) (sm : r < 64) :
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
    (dd : d+48 ≤ 384) (dal : d%8=0) (s1 : r1 < 64) (s2 : r2 < 64) :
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
    (dd : d+48 ≤ 384) (dal : d%8=0) (s1 : r1 < 64) (s2 : r2 < 64) :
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

theorem pathP6 : Piece TallK TallK 3242 3280 (46+46) 28 0 :=
  pair_pieceN (d := 168) (i := 6) (j := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem pathM8 : Piece TallK TallK 3280 3320 (46+43) 30 0 :=
  pair_pieceM (d := 216) (i := 8) (j := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem pathM10 : Piece TallK TallK 3320 3360 (41+39) 30 0 :=
  pair_pieceM (d := 264) (i := 10) (j := 11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem pathM12 : Piece TallK TallK 3360 3400 (39+39) 30 0 :=
  pair_pieceM (d := 312) (i := 12) (j := 13) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem pathM14 : Piece TallK TallK 3400 3421 39 16 0 :=
  high_pieceM (d := 360) (i := 14) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)

theorem path_tailN : Piece TallK TallK 3242 3421 378 134 0 :=
  pathP6.join (pathM8.join (pathM10.join (pathM12.join pathM14)))

section sub
private theorem n128 : signExtend12 (BitVec.ofNat 12 3968) = BitVec.ofNat 64 (2^64-128) := by decide
private theorem n256 : signExtend12 (BitVec.ofNat 12 3840) = BitVec.ofNat 64 (2^64-256) := by decide

/-! The sibling subtrees at heights three to five build their rows below the root into
scratch (3072..3776); the four roots are then compressed into their proof slots. -/
theorem s3a : Piece (ReadyK 3072) (SrcK 3072) 3092 3094 0 2 0 :=
  chainP (p := 3092) chain3 rfl rfl (by decide +kernel) (by decide) (by decide)
theorem s3b : Piece (SrcK 3072) (ReadyK 3136) 3094 3101 0 21 2 :=
  levelPK (p := 3094) (n := 1) (w := 3072) (by decide +kernel) (by decide) (by decide)
theorem sub3 : Piece (ReadyK 3072) (ReadyK 3136) 3092 3101 0 23 2 :=
  s3a.join s3b
theorem s4a : Piece (ReadyK 3136) (SrcK 3136) 3101 3103 0 2 0 :=
  chainP (p := 3101) chain4 rfl rfl (by decide +kernel) (by decide) (by decide)
theorem s4b : Piece (SrcK 3136) (ReadyK 3264) 3103 3118 0 43 4 :=
  levelPK (p := 3103) (n := 3) (w := 3136) (by decide +kernel) (by decide) (by decide)
theorem s4c : Piece (ReadyK 3264) (SrcK 3264) 3118 3119 0 1 0 :=
  contPK (p := 3118) (w := 3264) (k := 128) (by decide +kernel) n128 (by decide) (by decide) (by decide) (by decide)
theorem s4d : Piece (SrcK 3264) (ReadyK 3328) 3119 3126 0 21 2 :=
  levelPK (p := 3119) (n := 1) (w := 3264) (by decide +kernel) (by decide) (by decide)
theorem sub4 : Piece (ReadyK 3136) (ReadyK 3328) 3101 3126 0 67 6 :=
  s4a.join (s4b.join (s4c.join s4d))
theorem s5a : Piece (ReadyK 3328) (SrcK 3328) 3126 3128 0 2 0 :=
  chainP (p := 3126) chain5 rfl rfl (by decide +kernel) (by decide) (by decide)
theorem s5b : Piece (SrcK 3328) (ReadyK 3584) 3128 3159 0 87 8 :=
  levelPK (p := 3128) (n := 7) (w := 3328) (by decide +kernel) (by decide) (by decide)
theorem s5c : Piece (ReadyK 3584) (SrcK 3584) 3159 3160 0 1 0 :=
  contPK (p := 3159) (w := 3584) (k := 256) (by decide +kernel) n256 (by decide) (by decide) (by decide) (by decide)
theorem s5d : Piece (SrcK 3584) (ReadyK 3712) 3160 3175 0 43 4 :=
  levelPK (p := 3160) (n := 3) (w := 3584) (by decide +kernel) (by decide) (by decide)
theorem s5e : Piece (ReadyK 3712) (SrcK 3712) 3175 3176 0 1 0 :=
  contPK (p := 3175) (w := 3712) (k := 128) (by decide +kernel) n128 (by decide) (by decide) (by decide) (by decide)
theorem s5f : Piece (SrcK 3712) (ReadyK 3776) 3176 3183 0 21 2 :=
  levelPK (p := 3176) (n := 1) (w := 3712) (by decide +kernel) (by decide) (by decide)
theorem sub5 : Piece (ReadyK 3328) (ReadyK 3776) 3126 3183 0 155 14 :=
  s5a.join (s5b.join (s5c.join (s5d.join (s5e.join s5f))))
theorem root2 : Piece (ReadyK 3776) (fun s => Low s ∧ ∃ x, RootIn x s) 3183 3185 0 2 0 :=
  chainRootP (by decide +kernel)
theorem pair23 : Piece (fun s => Low s ∧ ∃ x, RootIn x s) Low 3185 3212 (48+48) 31 2 :=
  rootPairP (d := 72) (c := 1024) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
theorem root4 : Piece Low (fun s => Low s ∧ ∃ x, RootIn x s) 3212 3213 0 1 0 :=
  setRootP (c := 1216) (by decide +kernel) (by decide) (by decide) (by decide)
theorem pair45 : Piece (fun s => Low s ∧ ∃ x, RootIn x s) Low 3213 3240 (48+48) 31 2 :=
  rootPairP (d := 120) (c := 1664) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
end sub

/-- The rebuilt levels and their fields, up to the entry of the retained path. -/
theorem lowerPath : Piece (ReadyK 3072) Low 3092 3240 192 310 26 :=
  sub3.join (sub4.join (sub5.join (root2.join (pair23.join (root4.join pair45)))))

/-- The retained path. -/
theorem upperPath : Piece (fun s => Low s ∧ Consts s) TallK 3240 3421 378 136 0 :=
  Piece.join start_pathK path_tailN

end C19B.Op
