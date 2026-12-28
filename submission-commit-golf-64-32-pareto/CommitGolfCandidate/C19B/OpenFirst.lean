import CommitGolfCandidate.C19B.OpenFieldM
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
  trap : s.getReg .x9 = 4311744512
  pairs : s.getReg .x28 = 4848615424
  idx : (s.getReg .x19).toNat < 16777216

theorem WithIndex.move {s t : MachineState} (h : WithIndex s) (r : Rest s t)
    (same : t.getReg .x19 = s.getReg .x19) : WithIndex t :=
  ⟨r.x5.trans h.tag,r.x9.trans h.trap,r.x28.trans h.pairs,by rw [same];exact h.idx⟩
theorem WithIndex.stable {s t : MachineState} (h : WithIndex s) (r : Stable s t) : WithIndex t :=
  h.move r.rest r.x19

/-- During the two short copies, keep the 64 KiB hole offset in x26 until
the row source has consumed it. The first row can then reuse x26 as its base. -/
def Hole (s : MachineState) : Prop :=
  s.getReg .x26 = (((s.getReg .x19 + signExtend12 64) >>> (7 : Nat)) <<< (16 : Nat))

theorem Hole.move {s t : MachineState} (h : Hole s)
    (reg19 : t.getReg .x19 = s.getReg .x19) (reg26 : t.getReg .x26 = s.getReg .x26) :
    Hole t := by
  unfold Hole
  rw [reg26,reg19]
  exact h

theorem Hole.stable {s t : MachineState} (h : Hole s) (r : Stable s t) : Hole t :=
  h.move r.x19 r.x26

/-- The height-one row source `x28 + 176 + 13312·(i >> 6)` as `(i & ~63)·208 + x31`, and
the scratch base 2048 as `64 << 5`. -/
def configureJ : List Instr := [
  .ANDI .x10 .x19 4032, .MUL .x10 .x10 .x29, .ADD .x10 .x10 .x31,
  .ADD .x10 .x10 .x26,
  .ADDI .x11 .x0 64, .SLLI .x12 .x11 5, .ADDI .x13 .x0 0, .ADDI .x26 .x12 0]
/-- Row setup is contiguous with the buddy write and the first row. -/
theorem configure_code : covers 2930 configureJ = true := by decide +kernel

theorem shifted_small {x : Word} (i : Nat) (bnd : x.toNat < 16777216) :
    x >>> i = bv (x.toNat / 2^i) := by
  apply BitVec.eq_of_toNat_eq
  have sz := Nat.div_le_self x.toNat (2^i)
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,bv,BitVec.toNat_ofNat,two_pow_64,
    Nat.mod_eq_of_lt (by omega)]

theorem mask64 (z : Word) : z &&& signExtend12 4032 = (z >>> (6 : Nat)) <<< (6 : Nat) := by
  have hc : signExtend12 4032 = 18446744073709551552#64 := by decide
  rw [hc]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_ofNat]
  interval_cases j <;> simp <;> exact fun _ => by decide

/-- The hole offset of leaf `z`: 64 KiB for every completed half block, `((z+64) >> 7) << 16`. -/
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

/-- `(i & ~63)·208 + x31` is the height-one row source. -/
theorem rowSource {z : Word} (bnd : z.toNat < 16777216) :
    (z &&& signExtend12 4032) * 208#64 + 4848615600#64 + bv (65536*((z.toNat+64)/128)) =
      bv (4848615424 + z.toNat / 64 * 13312 + 65536*((z.toNat+64)/128) + 176) := by
  have q128 : (z.toNat+64)/128 ≤ 131072 := by omega
  rw [mask64,shifted_small 6 bnd]
  have q := Nat.div_le_self z.toNat 64
  have e6 : (2:Nat)^6 = 64 := rfl
  have h1 : (bv (z.toNat / 2^6) <<< (6 : Nat)).toNat = z.toNat / 64 * 64 := by
    rw [BitVec.toNat_shiftLeft,bv,BitVec.toNat_ofNat,Nat.shiftLeft_eq,two_pow_64,e6,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have h2 : ((bv (z.toNat / 2^6) <<< (6 : Nat)) * 208#64).toNat = z.toNat / 64 * 64 * 208 := by
    rw [BitVec.toNat_mul,h1,show (208#64).toNat = 208 from rfl,two_pow_64,Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_add,h2,show (4848615600#64).toNat = 4848615600 from rfl,bv,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,two_pow_64]
  omega

theorem setup_first {s : MachineState} {a b u : Nat} (pc : At 2930 s)
    (g : WithIndex s) (saved : Hole s) (k : Consts s) (c : Cursor a b u s) :
    Seg s 11 0 (fun v => At 2938 v ∧ Rest s v ∧ Ready 2048 2048 v ∧ Cursor a b u v ∧
      ∃ x, Row x 2048 (v.getReg .x6).toNat v ∧ x%8=0 ∧ x+416*32 ≤ 68719476736) := by
  have ok : linearOK s configureJ := by
    simp only [configureJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let x := 4848615424 + ((s.getReg .x19).toNat / 64)*13312 + 65536*(((s.getReg .x19).toNat+64)/128) + 176
  have hi := g.idx
  let v := seq s configureJ
  have srcv : v.getReg .x10 = bv x := by
    change (s.getReg .x19 &&& signExtend12 4032) * s.getReg .x29 + s.getReg .x31 +
      s.getReg .x26 = _
    unfold Hole at saved
    rw [k.x29,k.x31,saved,holeOff hi]
    exact rowSource hi
  have run := straight pc configure_code ok
  rw [show price configureJ = 11 from rfl] at run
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

theorem first_block : covers 2938 (rowsU 416 1 31) = true := by decide +kernel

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

/-- Rebuild 32 projected parents, emit the packed first sibling and restore the key. -/
theorem first_level : Piece (fun s => (WithIndex s ∧ Hole s) ∧ Consts s) (fun s => ReadyK 3072 s ∧ Consts s) 2930 3091 48 383 32 := by
  intro s a b u pc ⟨⟨g,saved⟩,k⟩ cur hu aw bw
  have loc : covers 3065 (locH 4 992) = true := by decide +kernel
  have words : covers 3069 (fieldM 48 48) = true := by decide +kernel
  have key2 : covers 3087 (locH 4 992) = true := by decide +kernel
  rw [show 383+5*((u+48)/64)=11+(351+(4+((13+5*((u+48)/64))+4))) by omega]
  refine (setup_first pc g saved k cur).bind (b := 32) ?_
  rintro v ⟨pv,rv,gv,cv,x,row,al,sz⟩
  have built := rebuildU (by decide) (by decide) (by decide) 31 first_block pv cv row al (by decide) (by omega) (by decide)
  refine built.bind (b := 0) ?_
  rintro t ⟨pt,st,dst,ct,-,-⟩
  have gt := gv.saved st dst
  refine (scratchK (p := 3065) pt loc gt.base ct).bind (b := 0) ?_
  rintro z ⟨pz,sz,cz,c,hc,key⟩
  have cl : c ^^^ 1 < 32 := Nat.xor_lt_two_pow (n := 5) hc (by decide)
  refine (field_stepM (p := 3069) pz words (by decide) hu (by decide) (sz.x11.trans gt.bytes) cz key
    (aw.field (by decide) (by decide)) (by decide) (by decide) bw.front ⟨by omega,by omega⟩).bind (b := 0) ?_
  rintro n ⟨pn,sn,cn⟩
  have keep := sz.trans sn
  apply (scratchK (p := 3087) pn key2 (keep.x26.trans gt.base) cn).imp
  rintro j ⟨pj,sj,cj,d,hd,kj⟩
  have r := rv.trans (st.rest.trans (keep.trans sj).rest)
  exact ⟨pj,⟨⟨gt.saved (keep.trans sj).save ((keep.trans sj).x12.trans dst),d,hd,kj⟩,k.move r⟩,r,cj⟩

end C19B.Op
