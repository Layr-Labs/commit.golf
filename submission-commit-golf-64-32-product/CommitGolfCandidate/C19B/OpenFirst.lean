import CommitGolfCandidate.C19B.OpenLower
import CommitGolfCandidate.C19B.OpenCopy

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The height-one loop reads 32 strided pairs and returns to the
consecutive scratch layout used at higher levels. -/
structure WithIndex (s : MachineState) : Prop where
  tag : s.getReg .x5 = 0
  trap : s.getReg .x9 = 8589934592
  pairs : s.getReg .x28 = 9126805504
  idx : (s.getReg .x19).toNat < 16777216

theorem WithIndex.move {s t : MachineState} (h : WithIndex s) (r : Rest s t)
    (same : t.getReg .x19 = s.getReg .x19) : WithIndex t :=
  ⟨r.x5.trans h.tag,r.x9.trans h.trap,r.x28.trans h.pairs,by rw [same];exact h.idx⟩
theorem WithIndex.stable {s t : MachineState} (h : WithIndex s) (r : Stable s t) : WithIndex t :=
  h.move r.rest r.x19

def configure : List Instr := [
  .LUI .x1 3, .ADDI .x1 .x1 1024, .SRLI .x2 .x19 6,
  .MUL .x2 .x2 .x1, .ADD .x10 .x28 .x2, .ADDI .x10 .x10 168,
  .LUI .x12 1, .ADDI .x12 .x12 2048, .ADDI .x11 .x0 64,
  .ADDI .x13 .x0 0, .ADDI .x26 .x12 0, .ADDI .x6 .x0 32]

/-- The deployed prefix: the loop-count setup is replaced by a jump to the unrolled rows. -/
def configureJ : List Instr := [
  .LUI .x1 3, .ADDI .x1 .x1 1024, .SRLI .x2 .x19 6,
  .MUL .x2 .x2 .x1, .ADD .x10 .x28 .x2, .ADDI .x10 .x10 168,
  .LUI .x12 1, .ADDI .x12 .x12 2048, .ADDI .x11 .x0 64,
  .ADDI .x13 .x0 0, .ADDI .x26 .x12 0]
theorem configure_code : covers 4436 configureJ = true := by decide +kernel

theorem shifted_small {x : Word} (i : Nat) (bnd : x.toNat < 16777216) :
    x >>> i = bv (x.toNat / 2^i) := by
  apply BitVec.eq_of_toNat_eq
  have sz := Nat.div_le_self x.toNat (2^i)
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,bv,BitVec.toNat_ofNat,two_pow_64,
    Nat.mod_eq_of_lt (by omega)]

theorem setup_first {s : MachineState} {a b u : Nat} (pc : At 4436 s)
    (g : WithIndex s) (c : Cursor a b u s) :
    Seg s 14 0 (fun v => At 4447 v ∧ Rest s v ∧ Ready 2048 2048 v ∧ Cursor a b u v ∧
      ∃ x, Row x 2048 (v.getReg .x6).toNat v ∧ x%8=0 ∧ x+416*32 ≤ 68719476736) := by
  have ok : linearOK s configureJ := by
    simp only [configureJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let x := 9126805504 + ((s.getReg .x19).toNat / 64)*13312+168
  have hi := g.idx
  have eq : s.getReg .x28 + ((s.getReg .x19 >>> (6 : Nat)) * bv 13312) + bv 168 = bv x := by
    rw [show s.getReg .x28 = bv 9126805504 from g.pairs,shifted_small 6 hi]
    unfold bv
    rw [BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat,BitVec.ofNat_add_ofNat]
    rfl
  apply (straight pc configure_code ok).imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨g.tag,g.trap,g.idx,rfl,rfl,?_,?_⟩,
    ⟨c.fast,c.slow,c.used⟩,x,row_any x 2048 g.tag eq rfl ?_ rfl,by unfold x;omega,by unfold x;omega⟩
  all_goals
    simp (disch := decide) only [seq,configureJ,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq]
    decide

theorem first_block : covers 2851 (rowsU 416 0 31) = true := by decide +kernel

theorem first_level : Piece WithIndex (Ready 2048 3072) 4436 3081 32 0 349 32 := by
  intro s a b u pc g cur hu aw _
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  have loc : covers 3067 (scratchAt 1 31) = true := by decide +kernel
  have words : covers 3072 nodeWords = true := by decide +kernel
  have h : Seg s 349 (0+(0+(32+(0+0)))) (fun v => At 3081 v ∧ Ready 2048 3072 v ∧ Rest s v ∧
      Cursor (a+32) b u v) := by
    refine (setup_first pc g cur).bind (a := 1+(319+(1+14))) (b := 0+(32+(0+0))) ?_
    rintro v ⟨pv,rv,gv,cv,x,row,al,sz⟩
    refine (jumpR (q := 2851) (off := 2090768) pv rfl rfl).bind (a := 319+(1+14)) (b := 32+(0+0)) ?_
    rintro v1 ⟨p1,j1⟩
    have built := rebuildU (by decide) (by decide) (by decide) 31 first_block p1 (j1.cursor cv)
      (row.move j1) al (by decide) (by omega) (by decide)
    refine built.bind (a := 1+14) (b := 0+0) ?_
    rintro t0 ⟨pt0,st0,dst0,ct0⟩
    refine (jumpR (q := 3067) (off := 484) pt0 rfl rfl).bind (a := 14) (b := 0) ?_
    rintro t ⟨pt,j2⟩
    have st : Save v t := (j1.stable.save.trans st0).trans j2.stable.save
    have dst : t.getReg .x12 = bv (2048+32*(31+1)) := (j2.reg _).trans dst0
    have ct := j2.cursor ct0
    have gt := gv.saved st dst
    refine (scratch (p := 3067) pt loc (by decide) gt.base (by decide) (by decide) ct).bind
      (a := 9) (b := 0) ?_
    rintro z ⟨pz,sz,cz,y,src,lim,align⟩
    apply (nodeWords_run pz words cz src lim align aw.front).imp
    rintro n ⟨pn,sn,cn⟩
    have keep := sz.trans sn
    exact ⟨pn,gt.saved keep.save (keep.x12.trans dst),rv.trans (st.rest.trans keep.rest),cn⟩
  simpa using h

end C19B.Op
