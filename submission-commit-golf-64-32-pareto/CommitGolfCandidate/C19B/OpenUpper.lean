import CommitGolfCandidate.C19B.OpenPiece

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Ten upper siblings are loaded from the retained part of the tree. -/
def tagPath : List Instr := [
  .LUI .x26 4096, .ADD .x26 .x26 .x19]
theorem tagPath_code : covers 4607 tagPath = true := by decide +kernel

theorem start_path (x y : Nat) : Piece (Ready x y) Tall 4607 4609 0 0 2 0 := by
  intro s a b u pc g cur hu _ _
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  have ok : linearOK s tagPath := by
    simp only [tagPath,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  apply (straight pc tagPath_code ok).imp
  rintro _ ⟨p,rfl⟩
  refine ⟨p,⟨g.trap,?_⟩,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,cur.fast,cur.slow,cur.used⟩
  change (bv 16777216 + s.getReg .x19).toNat < _
  rw [BitVec.toNat_add,bv,BitVec.toNat_ofNat,two_pow_64]
  have := g.idx;omega

def highAt (i : BitVec 6) : List Instr :=
  [.SRLI .x1 .x26 i,.XORI .x1 .x1 1,.SLLI .x1 .x1 5,.ADD .x27 .x9 .x1]

theorem high_piece {p r : Nat} {i : BitVec 6} (loc : covers p (highAt i) = true)
    (code : covers (p+4) (field r) = true) (bd : p+25 ≤ 4937) (sm : r < 64) :
    Piece Tall Tall p (p+25) 24 r 20 0 := by
  intro s a b u pc g cur hu aw bw
  have ok : linearOK s (highAt i) := by
    simp only [highAt,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let t := seq s (highAt i)
  let x := (s.getReg .x26 >>> i.toNat) ^^^ signExtend12 1
  have bound : x.toNat < 33554432 := by
    unfold x; rw [BitVec.toNat_xor]
    exact Nat.xor_lt_two_pow (n := 25) ((shifted _ i).trans_lt g.idx) (by decide)
  obtain ⟨y,hy,yr⟩ := ix32 (x := x) (show s.getReg .x9=bv 8589934592 from g.trap)
    bound (by decide) (by decide)
  have hz : t.getReg .x27 = bv y := hy
  have hs : Stable s t := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ct : Cursor a b u t := ⟨cur.fast,cur.slow,cur.used⟩
  rw [show 20+5*((u+r)/64) = 4+(16+5*((u+r)/64)) by omega]
  refine (straight pc loc ok).bind (a := 16+5*((u+r)/64)) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (field_step (p := p+4) pt code bd hu sm ct hz aw.front bw.front yr).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,(hs.trans sv).tall g,(hs.trans sv).rest,cv⟩

theorem path6 : Piece Tall Tall 4609 4634 24 46 20 0 :=
  high_piece (i := 6) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

theorem path7 : Piece Tall Tall 4634 4659 24 46 20 0 :=
  high_piece (i := 7) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

theorem path8 : Piece Tall Tall 4659 4684 24 46 20 0 :=
  high_piece (i := 8) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

theorem path9 : Piece Tall Tall 4684 4709 24 43 20 0 :=
  high_piece (i := 9) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

theorem path10 : Piece Tall Tall 4709 4734 24 41 20 0 :=
  high_piece (i := 10) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

theorem path11 : Piece Tall Tall 4734 4759 24 39 20 0 :=
  high_piece (i := 11) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

theorem path12 : Piece Tall Tall 4759 4784 24 39 20 0 :=
  high_piece (i := 12) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

theorem path13 : Piece Tall Tall 4784 4809 24 39 20 0 :=
  high_piece (i := 13) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

theorem path14 : Piece Tall Tall 4809 4834 24 39 20 0 :=
  high_piece (i := 14) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

theorem path15 : Piece Tall Tall 4834 4859 24 39 20 0 :=
  high_piece (i := 15) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

theorem path_tail : Piece Tall Tall 4609 4859 240 417 200 0 :=
  (path6.join (path7.join (path8.join (path9.join (path10.join (path11.join (path12.join (path13.join (path14.join path15 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))

theorem upper (x y : Nat) : Piece (Ready x y) Tall 4607 4859 240 417 202 0 :=
  Piece.join (@start_path x y) path_tail (by decide)

end C19B.Op
