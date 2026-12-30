import CommitGolfCandidate.C19B.OpenLower
import CommitGolfCandidate.C19B.OpenCopy

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The height-one loop reads 16 strided pairs and returns to the
consecutive scratch layout used at higher levels. -/
structure WithIndex (s : MachineState) : Prop where
  tag : s.getReg .x5 = 0
  trap : s.getReg .x9 = 4311744512
  pairs : s.getReg .x28 = 4848615424
  idx : (s.getReg .x19).toNat < 16777216

theorem WithIndex.move {s t : MachineState} (h : WithIndex s) (r : Rest s t)
    (same : t.getReg .x19 = s.getReg .x19) : WithIndex t :=
  ⟨r.x5.trans h.tag,r.x9.trans h.trap,r.x28.trans h.pairs,by rw [same];exact h.idx⟩
theorem WithIndex.stable {s t : MachineState} (h : WithIndex s) (r : Stable s t) : WithIndex t :=
  h.move r.rest r.x19

/-- The shared row base in x6 includes x31 and the hole offset.
The writer is free to reuse x6 once the row source is formed. -/
def HoleOffset (s : MachineState) : Prop :=
  s.getReg .x6 = 4848615600#64 + bv (65536 * (((s.getReg .x19).toNat + 64) / 128))

theorem HoleOffset.move {s v : MachineState} (h : HoleOffset s)
    (idx : v.getReg .x19 = s.getReg .x19) (keep : v.getReg .x6 = s.getReg .x6) :
    HoleOffset v := by
  unfold HoleOffset
  rw [keep, idx]
  exact h

/-- Form the row source `x31 + (i & ~31)·208 + 65536·((i+64) >> 7)`
and the scratch base 2048 as `64 << 5`. -/
def configureJ : List Instr := [
  .ANDI .x10 .x19 4064, .MUL .x10 .x10 .x29, .ADD .x10 .x10 .x6,
  .ADDI .x11 .x0 64, .SLLI .x12 .x11 5, .ADDI .x13 .x0 0, .ADDI .x26 .x12 32]
/-- The copied sibling is immediately followed by row setup. -/
theorem configure_code : covers 3053 configureJ = true := by decide +kernel

theorem shifted_small {x : Word} (i : Nat) (bnd : x.toNat < 16777216) :
    x >>> i = bv (x.toNat / 2^i) := by
  apply BitVec.eq_of_toNat_eq
  have sz := Nat.div_le_self x.toNat (2^i)
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,bv,BitVec.toNat_ofNat,two_pow_64,
    Nat.mod_eq_of_lt (by omega)]

theorem mask32 (z : Word) : z &&& signExtend12 4064 = (z >>> (5 : Nat)) <<< (5 : Nat) := by
  have hc : signExtend12 4064 = 18446744073709551584#64 := by decide
  rw [hc]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_ofNat]
  interval_cases j <;> simp <;> exact fun _ => by decide

/-- The hole offset of leaf `z`: 64 KiB for each hole before its pair, `((z+64) >> 7) << 16`. -/
theorem holeOff {z : Word} (iz : z.toNat < 16777216) :
    ((z + signExtend12 64) >>> (7 : Nat)) <<< (16 : Nat) = bv (65536*((z.toNat+64)/128)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,BitVec.toNat_add,
    show (signExtend12 64).toNat = 64 by decide,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,bv,
    BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega : z.toNat+64 < 18446744073709551616)]
  have e7 : (2:Nat)^7 = 128 := rfl
  have e16 : (2:Nat)^16 = 65536 := rfl
  rw [e7,e16]
  have q : (z.toNat+64)/128 ≤ 131072 := by omega
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

/-- Mask the low five bits before multiplying by the stride and adding the hole offset. -/
theorem rowSource {z : Word} (bnd : z.toNat < 16777216) :
    (z &&& signExtend12 4064) * 208#64 + 4848615600#64 + bv (65536*((z.toNat+64)/128)) =
      bv (4848615424 + z.toNat / 32 * 6656 + 65536*((z.toNat+64)/128) + 176) := by
  have q128 : (z.toNat+64)/128 ≤ 131072 := by omega
  rw [mask32,shifted_small 5 bnd]
  have q := Nat.div_le_self z.toNat 32
  have e5 : (2:Nat)^5 = 32 := rfl
  have h1 : (bv (z.toNat / 2^5) <<< (5 : Nat)).toNat = z.toNat / 32 * 32 := by
    rw [BitVec.toNat_shiftLeft,bv,BitVec.toNat_ofNat,Nat.shiftLeft_eq,two_pow_64,e5,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have h2 : ((bv (z.toNat / 2^5) <<< (5 : Nat)) * 208#64).toNat = z.toNat / 32 * 32 * 208 := by
    rw [BitVec.toNat_mul,h1,show (208#64).toNat = 208 from rfl,two_pow_64,Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_add,h2,show (4848615600#64).toNat = 4848615600 from rfl,bv,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,two_pow_64]
  omega

theorem setup_first {s : MachineState} {a b u : Nat} (pc : At 3053 s)
    (g : WithIndex s) (hole : HoleOffset s) (k : Consts s) (c : Cursor a b u s) :
    Seg s 10 0 (fun v => At 3060 v ∧ Rest s v ∧ Ready 2080 2048 v ∧ Cursor a b u v ∧
      ∃ x, Row x 2048 (v.getReg .x6).toNat v ∧ x%8=0 ∧ x+416*16 ≤ 68719476736) := by
  have ok : linearOK s configureJ := by
    simp only [configureJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let x := 4848615424 + ((s.getReg .x19).toNat / 32)*6656 + 65536*(((s.getReg .x19).toNat+64)/128) + 176
  have hi := g.idx
  let v := seq s configureJ
  have srcv : v.getReg .x10 = bv x := by
    change (s.getReg .x19 &&& signExtend12 4064) * s.getReg .x29 + s.getReg .x6 = _
    unfold HoleOffset at hole
    rw [k.x29,hole,← BitVec.add_assoc]
    exact rowSource hi
  have run := straight pc configure_code ok
  rw [show price configureJ = 10 from rfl] at run
  apply run.imp
  rintro _ ⟨pt,rfl⟩
  have tagv : v.getReg .x5 = 0 := g.tag
  refine ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨g.tag,g.trap,g.idx,rfl,rfl,?_,?_⟩,
    ⟨c.fast,c.slow,c.used⟩,x,row_any x 2048 (s := v) tagv srcv rfl ?_ rfl,by unfold x;omega,by unfold x;omega⟩
  all_goals
    simp (disch := decide) only [v,seq,configureJ,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      show s.getReg .x0 = 0#64 from rfl]
    decide

theorem first_block : covers 3060 (rowsU 416 0 15) = true := by decide +kernel

/-- The height-one sibling locator stays in `x27`: derive the starts of the
height-two through height-four sibling subtrees from it. -/
def Keyed (s : MachineState) : Prop := ∃ a, a < 32 ∧ s.getReg .x27 = bv (2048+32*(a ^^^ 1))
def ReadyK (w : Nat) (s : MachineState) : Prop := Ready 2080 w s ∧ Keyed s

/-- The scratch cursor 2080 already includes the 32-byte sibling flip.
The masked offset uses bits 5 to 8, so its high bits cannot change the base. -/
def locOne : List Instr :=
  [.SLLI .x1 .x19 4, .ANDI .x1 .x1 480, .XOR .x27 .x26 .x1]

theorem locOne_ok (s : MachineState) : linearOK s locOne := by
  simp only [locOne,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp

theorem locOne_stable (s : MachineState) : Stable s (seq s locOne) :=
  ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 65536 in
theorem locOne_bits (x : Word) :
    BitVec.ofNat 64 2080 ^^^ ((x <<< (4:Nat)) &&& BitVec.ofNat 64 480) =
      BitVec.ofNat 64 2048 +
        ((((x >>> (1:Nat)) &&& BitVec.ofNat 64 15) ^^^ BitVec.ofNat 64 1) <<< (5:Nat)) := by
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases j <;> simp
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases j <;> simp

theorem locOne_ptr (s : MachineState) (base : s.getReg .x26 = bv 2080) :
    (seq s locOne).getReg .x27 = bv (2048+32*((((s.getReg .x19).toNat >>> 1) &&& 15) ^^^ 1)) := by
  change s.getReg .x26 ^^^ ((s.getReg .x19 <<< (4:Nat)) &&& signExtend12 480) = _
  rw [base,show signExtend12 480 = BitVec.ofNat 64 480 from rfl]
  unfold bv
  rw [locOne_bits,shift5,BitVec.toNat_xor,BitVec.toNat_and,BitVec.toNat_ushiftRight]
  exact BitVec.ofNat_add_ofNat _ _

theorem scratchK {s : MachineState} {p a b u : Nat} (pc : At p s)
    (cov : covers p locOne = true) (base : s.getReg .x26 = bv 2080) (cur : Cursor a b u s) :
    Seg s 3 0 (fun v => At (p+3) v ∧ Stable s v ∧ Cursor a b u v ∧
      ∃ c, c < 32 ∧ v.getReg .x27 = bv (2048+32*(c ^^^ 1))) := by
  apply (straight pc cov (locOne_ok s)).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,locOne_stable s,⟨cur.fast,cur.slow,cur.used⟩,((s.getReg .x19).toNat >>> 1) &&& 15,
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide),locOne_ptr s base⟩

theorem first_level : Piece (fun s => WithIndex s ∧ HoleOffset s ∧ Consts s) (fun s => ReadyK 2560 s ∧ Consts s) 3053 3118 0 180 16 := by
  intro s a b u pc ⟨g,hole,k⟩ cur hu aw _
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  have loc : covers 3107 locOne = true := by decide +kernel
  have words : covers 3110 nodeWords = true := by decide +kernel
  have h : Seg s 180 (0+(16+(0+0))) (fun v => At 3118 v ∧ ReadyK 2560 v ∧ Rest s v ∧
      Cursor a b u v) := by
    refine (setup_first pc g hole k cur).bind (a := 159+11) (b := 16+(0+0)) ?_
    rintro v ⟨pv,rv,gv,cv,x,row,al,sz⟩
    have j1 : SameRegs v v := ⟨Protect.refl _,fun _ => rfl⟩
    have built := rebuildU (by decide) (by decide) (by decide) 15 first_block pv (j1.cursor cv)
      (row.move j1) al (by decide) (by omega) (by decide)
    refine built.bind (a := 11) (b := 0+0) ?_
    rintro t ⟨pt0,st0,dst0,ct,-,-⟩
    have pt : At 3107 t := pt0
    have st : Save v t := j1.stable.save.trans st0
    have dst : t.getReg .x12 = bv (2048+32*(15+1)) := dst0
    have gt := gv.saved st dst
    refine (scratchK (p := 3107) pt loc gt.base ct).bind (a := 8) (b := 0) ?_
    rintro z ⟨pz,sz,cz,c,hc,key⟩
    have cl : c ^^^ 1 < 32 := Nat.xor_lt_two_pow (n := 5) hc (by decide)
    apply (nodeWords_run pz words cz key (by omega) (by omega) aw).imp
    rintro n ⟨pn,sn,cn,kn⟩
    have keep := sz.trans sn
    exact ⟨pn,⟨gt.saved keep.save (keep.x12.trans dst),c,hc,kn.trans key⟩,
      rv.trans (st.rest.trans keep.rest),cn⟩
  have h' : Seg s 180 (0+(16+(0+0))) (fun v => At 3118 v ∧ (ReadyK 2560 v ∧ Consts v) ∧ Rest s v ∧
      Cursor a b u v) := h.imp (fun v ⟨pv,rk,rv,cv⟩ => ⟨pv,⟨rk,k.move rv⟩,rv,cv⟩)
  simpa using h'

end C19B.Op
