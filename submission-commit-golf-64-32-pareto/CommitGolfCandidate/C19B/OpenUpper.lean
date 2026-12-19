import CommitGolfCandidate.C19B.OpenPiece

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def tagPath : List Instr := [
  .LUI .x26 4096, .ADD .x26 .x26 .x19]

def highAt (i : BitVec 6) : List Instr :=
  [.SRLI .x1 .x26 i,.XORI .x1 .x1 1,.SLLI .x1 .x1 5,.ADD .x27 .x9 .x1]

theorem high_piece {p r : Nat} {i : BitVec 6} (loc : covers p (highAt i) = true)
    (code : covers (p+4) (field r) = true) (bd : p+25 ≤ 4919) (sm : r < 64) :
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
  have hs : Stable s t := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ct : Cursor a b u t := ⟨cur.fast,cur.slow,cur.used⟩
  rw [show 20+5*((u+r)/64) = 4+(16+5*((u+r)/64)) by omega]
  refine (straight pc loc ok).bind (a := 16+5*((u+r)/64)) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (field_step (p := p+4) pt code bd hu sm ct hz aw.front bw.front yr).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,(hs.trans sv).tall g,(hs.trans sv).rest,cv⟩

end C19B.Op
