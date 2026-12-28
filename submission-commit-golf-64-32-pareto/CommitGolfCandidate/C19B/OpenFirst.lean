import CommitGolfCandidate.C19B.OpenLower
import CommitGolfCandidate.C19B.OpenCopy
import CommitGolfCandidate.C19B.OpenFieldM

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

/-- The height-one row source `x28 + 176 + 13312·(i >> 6)` as `(i & ~63)·208 + x31`, and
the scratch base 2048 as `64 << 5`. -/
def configureJ : List Instr := [
  .ANDI .x10 .x19 4032, .MUL .x10 .x10 .x29, .ADD .x10 .x10 .x31,
  .ADDI .x11 .x0 64, .SLLI .x12 .x11 5, .ADDI .x13 .x0 0, .ADDI .x26 .x12 0]
theorem configure_code : covers 3002 configureJ = true := by decide +kernel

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

/-- `(i & ~63)·208 + x31` is the height-one row source. -/
theorem rowSource {z : Word} (bnd : z.toNat < 16777216) :
    (z &&& signExtend12 4032) * 208#64 + 9126805680#64 =
      bv (9126805504 + z.toNat / 64 * 13312 + 176) := by
  rw [mask64,shifted_small 6 bnd]
  have q := Nat.div_le_self z.toNat 64
  have e6 : (2:Nat)^6 = 64 := rfl
  have h1 : (bv (z.toNat / 2^6) <<< (6 : Nat)).toNat = z.toNat / 64 * 64 := by
    rw [BitVec.toNat_shiftLeft,bv,BitVec.toNat_ofNat,Nat.shiftLeft_eq,two_pow_64,e6,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have h2 : ((bv (z.toNat / 2^6) <<< (6 : Nat)) * 208#64).toNat = z.toNat / 64 * 64 * 208 := by
    rw [BitVec.toNat_mul,h1,show (208#64).toNat = 208 from rfl,two_pow_64,Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,h2,show (9126805680#64).toNat = 9126805680 from rfl,bv,BitVec.toNat_ofNat,
    two_pow_64,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem setup_first {s : MachineState} {a b u : Nat} (pc : At 3002 s)
    (g : WithIndex s) (k : Consts s) (c : Cursor a b u s) :
    Seg s 10 0 (fun v => At 3009 v ∧ Rest s v ∧ Ready 2048 2048 v ∧ Cursor a b u v ∧
      ∃ x, Row x 2048 (v.getReg .x6).toNat v ∧ x%8=0 ∧ x+416*32 ≤ 68719476736) := by
  have ok : linearOK s configureJ := by
    simp only [configureJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let x := 9126805504 + ((s.getReg .x19).toNat / 64)*13312+176
  have hi := g.idx
  have src : (seq s configureJ).getReg .x10 = bv x := by
    change (s.getReg .x19 &&& signExtend12 4032) * s.getReg .x29 + s.getReg .x31 = _
    rw [k.x29,k.x31]
    exact rowSource hi
  apply (straight pc configure_code ok).imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨g.tag,g.trap,g.idx,rfl,rfl,?_,?_⟩,
    ⟨c.fast,c.slow,c.used⟩,x,row_any x 2048 g.tag src rfl ?_ rfl,by unfold x;omega,by unfold x;omega⟩
  all_goals
    simp (disch := decide) only [seq,configureJ,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      show s.getReg .x0 = 0#64 from rfl]
    decide

theorem first_block : covers 3009 (rowsU 416 1 31) = true := by decide +kernel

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

/-- Level one: the 32 height-one rows (each trimmed to 240 bits), the sibling locator, the
level-one field (three words and 48 packed bits), and the shared x6 trim mask.
The field writer preserves the sibling locator on either carry path. -/
theorem first_level : Piece (fun s => WithIndex s ∧ Consts s) (fun s => ReadyK 3072 s ∧ Consts s)
    3002 3159 48 379 32 := by
  intro s a b u pc ⟨g,k⟩ cur hu aw bw
  have loc : covers 3136 (locH 4 992) = true := by decide +kernel
  have field : covers 3140 (fieldM 40 48) = true := by decide +kernel
  have maskCode : covers 3158 [.SRLI .x6 .x14 2] = true := by decide +kernel
  have h : Seg s (10+(351+(4+((13+5*((u+48)/64))+1)))) (0+(32+(0+(0+0)))) (fun v => At 3159 v ∧
      ReadyK 3072 v ∧ Rest s v ∧ Cursor a (b+8*((u+48)/64)) ((u+48)%64) v) := by
    refine (setup_first pc g k cur).bind (a := 351+(4+((13+5*((u+48)/64))+1))) (b := 32+(0+(0+0))) ?_
    rintro v ⟨pv,rv,gv,cv,x,row,al,sz⟩
    have j1 : SameRegs v v := ⟨Protect.refl _,fun _ => rfl⟩
    have built := rebuildU (by decide) (by decide) (by decide) 31 first_block pv (j1.cursor cv)
      (row.move j1) al (by decide) (by omega) (by decide)
    refine built.bind (a := 4+((13+5*((u+48)/64))+1)) (b := 0+(0+0)) ?_
    rintro t ⟨pt0,st0,dst0,ct,-,-⟩
    have pt : At 3136 t := pt0
    have st : Save v t := j1.stable.save.trans st0
    have dst : t.getReg .x12 = bv 3072 := dst0
    have gt : Ready 2048 3072 t := gv.saved st dst
    refine (scratchK (p := 3136) pt loc gt.base ct).bind (a := (13+5*((u+48)/64))+1) (b := 0+0) ?_
    rintro z ⟨pz,sz,cz,c,hc,key⟩
    have cl : c ^^^ 1 < 32 := Nat.xor_lt_two_pow (n := 5) hc (by decide)
    have gz : Ready 2048 3072 z := gt.saved sz.save (sz.x12.trans gt.dst)
    refine (field_stepM (p := 3140) pz field (by decide) hu (by decide) gz.bytes cz key
      (aw.field (by decide) (by decide)) (by decide) (by decide) bw.front
      ⟨by omega,by omega⟩).bind (a := 1) (b := 0) ?_
    rintro n ⟨pn,sn,cn,same⟩
    have gn : Ready 2048 3072 n := gz.saved sn.save (sn.x12.trans gz.dst)
    have linear : linearOK n [.SRLI .x6 .x14 2] := by
      simp only [linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        instructionCycles,↓reduceIte,pcSet]; simp
    apply (straight pn maskCode linear).imp
    rintro _ ⟨pm,rfl⟩
    have sm : Stable n (seq n [.SRLI .x6 .x14 2]) :=
      ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have keep := (sz.trans sn).trans sm
    exact ⟨pm,⟨gn.saved sm.save (sm.x12.trans gn.dst),c,hc,same.trans key⟩,
      rv.trans (st.rest.trans keep.rest),cn.fast,cn.slow,cn.used⟩
  have h' : Seg s (379+5*((u+48)/64)) 32 (fun v => At 3159 v ∧ (ReadyK 3072 v ∧ Consts v) ∧ Rest s v ∧
      Cursor a (b+8*((u+48)/64)) ((u+48)%64) v) := by
    rw [show 379+5*((u+48)/64) = 10+(351+(4+((13+5*((u+48)/64))+1))) by omega,
      show (32:Nat) = 0+(32+(0+(0+0))) from rfl]
    exact h.imp (fun v ⟨pv,rk,rv,cv⟩ => ⟨pv,⟨rk,k.move rv⟩,rv,cv⟩)
  exact h'

end C19B.Op
