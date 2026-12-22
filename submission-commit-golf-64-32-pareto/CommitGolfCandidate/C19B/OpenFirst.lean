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

/-- The deployed prefix: the multiplier by 13312 is three shifts and two adds, and the
scratch base 2048 is `64 << 5`; the loop-count setup is replaced by a jump to the unrolled rows. -/
def configureJ : List Instr := [
  .SRLI .x2 .x19 6, .SLLI .x1 .x2 10, .SLLI .x2 .x2 12, .ADD .x1 .x1 .x2,
  .SLLI .x2 .x2 1, .ADD .x2 .x1 .x2, .ADD .x10 .x28 .x2, .ADDI .x10 .x10 168,
  .ADDI .x11 .x0 64, .SLLI .x12 .x11 5, .ADDI .x13 .x0 0, .ADDI .x26 .x12 0]
theorem configure_code : covers 4433 configureJ = true := by decide +kernel

theorem shifted_small {x : Word} (i : Nat) (bnd : x.toNat < 16777216) :
    x >>> i = bv (x.toNat / 2^i) := by
  apply BitVec.eq_of_toNat_eq
  have sz := Nat.div_le_self x.toNat (2^i)
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,bv,BitVec.toNat_ofNat,two_pow_64,
    Nat.mod_eq_of_lt (by omega)]

/-- `13312·q` by shifts: `q<<10 + q<<12 + q<<13`. -/
theorem times13312 {q : Word} {n : Nat} (h : q = bv n) (lt : n < 262144) :
    q <<< (10 : Nat) + q <<< (12 : Nat) + (q <<< (12 : Nat)) <<< (1 : Nat) = bv (n*13312) := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,bv,BitVec.toNat_ofNat,two_pow_64]
  rw [Nat.mod_eq_of_lt (by omega : n < 18446744073709551616)]
  omega

theorem setup_first {s : MachineState} {a b u : Nat} (pc : At 4433 s)
    (g : WithIndex s) (c : Cursor a b u s) :
    Seg s 12 0 (fun v => At 4445 v ∧ Rest s v ∧ Ready 2048 2048 v ∧ Cursor a b u v ∧
      ∃ x, Row x 2048 (v.getReg .x6).toNat v ∧ x%8=0 ∧ x+416*32 ≤ 68719476736) := by
  have ok : linearOK s configureJ := by
    simp only [configureJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let x := 9126805504 + ((s.getReg .x19).toNat / 64)*13312+168
  have hi := g.idx
  have src : (seq s configureJ).getReg .x10 = bv x := by
    simp (disch := decide) only [seq,configureJ,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq]
    change s.getReg .x28 + ((s.getReg .x19 >>> (6:Nat)) <<< (10:Nat) + (s.getReg .x19 >>> (6:Nat)) <<< (12:Nat) +
      ((s.getReg .x19 >>> (6:Nat)) <<< (12:Nat)) <<< (1:Nat)) + signExtend12 168 = _
    rw [show s.getReg .x28 = bv 9126805504 from g.pairs,
      times13312 (shifted_small 6 hi) (by omega)]
    unfold bv
    rw [BitVec.ofNat_add_ofNat,show signExtend12 168 = BitVec.ofNat 64 168 from rfl,BitVec.ofNat_add_ofNat]
    rfl
  apply (straight pc configure_code ok).imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨g.tag,g.trap,g.idx,rfl,rfl,?_,?_⟩,
    ⟨c.fast,c.slow,c.used⟩,x,row_any x 2048 g.tag src rfl ?_ rfl,by unfold x;omega,by unfold x;omega⟩
  all_goals
    simp (disch := decide) only [seq,configureJ,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      show s.getReg .x0 = 0#64 from rfl]
    decide

theorem first_block : covers 2984 (rowsU 416 0 31) = true := by decide +kernel

/-- The height-one sibling locator stays in `x27`: every sibling subtree start below
height six is derived from it. -/
def Keyed (s : MachineState) : Prop := ∃ a, a < 32 ∧ s.getReg .x27 = bv (2048+32*(a ^^^ 1))
def ReadyK (w : Nat) (s : MachineState) : Prop := Ready 2048 w s ∧ Keyed s

theorem scratchK {s : MachineState} {p x a b u : Nat} (pc : At p s)
    (cov : covers p (locH 4 992) = true) (base : s.getReg .x26 = bv x) (cur : Cursor a b u s) :
    Seg s 4 0 (fun v => At (p+4) v ∧ Stable s v ∧ Cursor a b u v ∧
      ∃ c, c < 32 ∧ v.getReg .x27 = bv (x+32*(c ^^^ 1))) := by
  let z := ((s.getReg .x19 >>> (1 : BitVec 6).toNat) &&& signExtend12 (BitVec.ofNat 12 31)) ^^^ signExtend12 1
  have val : z.toNat = (((s.getReg .x19).toNat >>> 1) &&& 31) ^^^ 1 := by
    unfold z
    rw [BitVec.toNat_xor,BitVec.toNat_and,BitVec.toNat_ushiftRight,smallOff (by decide),bv,
      BitVec.toNat_ofNat]
    rfl
  have run := straight pc cov (loc1c.ok s)
  rw [show price (locH 4 992) = 4 from rfl] at run
  apply run.imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,loc1c.stable s,⟨(loc1c.x15 s).trans cur.fast,(loc1c.x22 s).trans cur.slow,
    (loc1c.x23 s).trans cur.used⟩,((s.getReg .x19).toNat >>> 1) &&& 31,
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide),?_⟩
  rw [loc1c.ptr s]
  change s.getReg .x26 + (z <<< (5 : Nat)) = _
  rw [base,shift5,val];exact BitVec.ofNat_add_ofNat _ _

theorem first_level : Piece WithIndex (ReadyK 3072) 4433 3092 32 0 345 32 := by
  intro s a b u pc g cur hu aw _
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  have loc : covers 3079 (locH 4 992) = true := by decide +kernel
  have words : covers 3083 nodeWords = true := by decide +kernel
  have h : Seg s 345 (0+(0+(32+(0+0)))) (fun v => At 3092 v ∧ ReadyK 3072 v ∧ Rest s v ∧
      Cursor (a+32) b u v) := by
    refine (setup_first pc g cur).bind (a := 1+(319+13)) (b := 0+(32+(0+0))) ?_
    rintro v ⟨pv,rv,gv,cv,x,row,al,sz⟩
    refine (jumpR (q := 2984) (off := 2091308) pv rfl rfl).bind (a := 319+13) (b := 32+(0+0)) ?_
    rintro v1 ⟨p1,j1⟩
    have built := rebuildU (by decide) (by decide) (by decide) 31 first_block p1 (j1.cursor cv)
      (row.move j1) al (by decide) (by omega) (by decide)
    refine built.bind (a := 13) (b := 0+0) ?_
    rintro t ⟨pt0,st0,dst0,ct,-,-⟩
    have pt : At 3079 t := pt0
    have st : Save v t := j1.stable.save.trans st0
    have dst : t.getReg .x12 = bv (2048+32*(31+1)) := dst0
    have gt := gv.saved st dst
    refine (scratchK (p := 3079) pt loc gt.base ct).bind (a := 9) (b := 0) ?_
    rintro z ⟨pz,sz,cz,c,hc,key⟩
    have cl : c ^^^ 1 < 32 := Nat.xor_lt_two_pow (n := 5) hc (by decide)
    apply (nodeWords_run pz words cz key (by omega) (by omega) aw.front).imp
    rintro n ⟨pn,sn,cn,kn⟩
    have keep := sz.trans sn
    exact ⟨pn,⟨gt.saved keep.save (keep.x12.trans dst),c,hc,kn.trans key⟩,
      rv.trans (st.rest.trans keep.rest),cn⟩
  simpa using h

end C19B.Op
