import CommitGolfCandidate.C19B.Cache
import CommitGolfCandidate.C19B.OpenRoot
import CommitGolfCandidate.C19B.OpenPair

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! One compression replaces the whole opposite half. `x10` points to two
consecutive height-four roots and `x12` to local scratch. `x27` selects the
result if bits 5 and 6 agree, or the surviving height-five node otherwise.
All addresses depend only on the public index, not on trapdoor contents. -/
def cacheCode : List Instr := [
  .SRLI .x6 .x19 7, .MUL .x6 .x6 .x4, .ADD .x6 .x6 .x8,
  .SRLI .x3 .x19 6, .ANDI .x3 .x3 1, .SUB .x3 .x0 .x3,
  .ANDI .x1 .x3 576, .ADD .x10 .x6 .x1, .ADDI .x10 .x10 3776,
  .ANDI .x1 .x3 96, .ADD .x27 .x6 .x1, .ADDI .x27 .x27 4032,
  .ADDI .x12 .x26 768,
  .SRLI .x1 .x19 5, .ANDI .x1 .x1 1, .SUB .x1 .x0 .x1,
  .XOR .x1 .x1 .x3, .XOR .x27 .x27 .x12, .AND .x27 .x27 .x1, .XOR .x27 .x27 .x12]

def chosenAt (i : Nat) := if i/32%2 = i/64%2 then 2816 else spare (i/64)

theorem cache_code : covers 3208 cacheCode = true := by decide +kernel
theorem cache_hash : atWord 3228 = some .ECALL := by decide +kernel
theorem cache_trim : trimOp 3229 1 := Or.inr ⟨rfl,by decide +kernel⟩
theorem cache_field : covers 3230 (fieldB 152 48) = true := by decide +kernel

theorem cache_ok (s : MachineState) : linearOK s cacheCode := by
  simp only [cacheCode,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp

theorem cache_keep (s : MachineState) : Keep s (seq s cacheCode) :=
  ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩

private theorem getBit (z : Word) (j : Nat) :
    (z >>> j) &&& signExtend12 1 = bv (z.toNat / 2^j % 2) := by
  obtain ⟨n,hn,lt⟩ := bit1 (z >>> j)
  rw [hn,and1 hn lt,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

private theorem mux (v : Word) (a b : Nat) (ha : a < 2) (hb : b < 2) :
    ((v ^^^ bv 2816) &&& ((0#64 - bv a) ^^^ (0#64 - bv b))) ^^^ bv 2816 =
      if a=b then bv 2816 else v := by
  interval_cases a <;> interval_cases b <;>
    simp [show 0#64 - bv 1 = BitVec.allOnes 64 by decide,show 0#64 - bv 0 = 0#64 by decide]
  all_goals rw [show 18446744073709551615#64 = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem cache_regs {s : MachineState} (lo : Low s) (k : Consts s) :
    let i := (s.getReg .x19).toNat
    let t := seq s cacheCode
    t.getReg .x10 = bv (twins (i/64)) ∧ t.getReg .x12 = bv 2816 ∧
      t.getReg .x27 = bv (chosenAt i) := by
  let z := s.getReg .x19
  let base := (z >>> (7 : Nat)) * s.getReg .x4 + s.getReg .x8
  let mask := 0#64 - ((z >>> (6 : Nat)) &&& signExtend12 1)
  have d : s.getReg .x26 + signExtend12 768 = bv 2816 := by rw [lo.base];rfl
  have sz : z.toNat < 16777216 := lo.idx
  have e : (z >>> (7 : Nat)).toNat = z.toNat/128 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have v : base.toNat = 4848661488 + 92160*(z.toNat/128) := by
    unfold base
    rw [k.x4,k.x8,BitVec.toNat_add,BitVec.toNat_mul,e,show (92160#64).toNat = 92160 from rfl,
        show (4848661488#64).toNat = 4848661488 from rfl,two_pow_64]
    omega
  have em : mask = 0#64 - bv (z.toNat/64%2) := by unfold mask; rw [getBit]; rfl
  have m1 : (mask &&& signExtend12 576).toNat = 576*(z.toNat/64%2) := by
    rw [em]; rcases (show z.toNat/64%2 = 0 ∨ z.toNat/64%2 = 1 by omega) with h|h <;> rw [h] <;> decide
  have m2 : (mask &&& signExtend12 96).toNat = 96*(z.toNat/64%2) := by
    rw [em]; rcases (show z.toNat/64%2 = 0 ∨ z.toNat/64%2 = 1 by omega) with h|h <;> rw [h] <;> decide
  have sp : base + (mask &&& signExtend12 96) + signExtend12 4032 = bv (spare (z.toNat/64)) := by
    have eq : base + (mask &&& signExtend12 96) = bv (spare (z.toNat/64) + 64) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,v,m2,bv,BitVec.toNat_ofNat,spare,Nat.div_div_eq_div_mul]
      congr 1 <;> omega
    rw [eq,show signExtend12 4032 = BitVec.ofNat 64 (2^64-64) by decide,back_off _ _ (by decide)]
  refine ⟨?_,d,?_⟩
  · change base + (mask &&& signExtend12 576) + signExtend12 3776 = bv (twins (z.toNat/64))
    have eq : base + (mask &&& signExtend12 576) = bv (twins (z.toNat/64) + 320) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,v,m1,bv,BitVec.toNat_ofNat,twins,Nat.div_div_eq_div_mul]
      congr 1 <;> omega
    rw [eq,show signExtend12 3776 = BitVec.ofNat 64 (2^64-320) by decide,back_off _ _ (by decide)]
  · change (((base + (mask &&& signExtend12 96) + signExtend12 4032) ^^^ (s.getReg .x26 + signExtend12 768)) &&&
      ((0#64 - ((z >>> (5 : Nat)) &&& signExtend12 1)) ^^^ mask)) ^^^ (s.getReg .x26 + signExtend12 768) = bv (chosenAt z.toNat)
    rw [sp,d,em,getBit,show (2:Nat)^5=32 by decide,mux _ _ _ (by omega) (by omega),chosenAt]
    split <;> rfl

theorem cachedB {s : MachineState} {a b u : Nat} (pc : At 3208 s) (lo : Low s) (k : Consts s)
    (cur : CursorX a b u s) (hu : u < 64) (aw : Space a 392) (bw : Window b) :
    Seg s (43+5*((u+48)/64)) 1 (fun t => At 3246 t ∧ Keep s t ∧
      Cursor a (b+8*((u+48)/64)) ((u+48)%64) t) := by
  let i := (s.getReg .x19).toNat
  let t := seq s cacheCode
  have hi : i < 16777216 := lo.idx
  obtain ⟨x,y,r⟩ := cache_regs lo k
  have row : Row (twins (i/64)) 2816 (t.getReg .x6).toNat t := row_any _ _ lo.tag x lo.bytes y lo.kind
  have code := straight pc cache_code (cache_ok s)
  rw [show price cacheCode = 23 from rfl] at code
  rw [show 43+5*((u+48)/64)=23+(8+(1+(11+5*((u+48)/64)))) by omega]
  refine code.bind (a := 8+(1+(11+5*((u+48)/64)))) (b := 1) ?_
  rintro _ ⟨pt,rfl⟩
  refine (compress (p := 3228) pt cache_hash row (by unfold twins;omega) (by decide)
    (by unfold twins;omega) (by decide)).bind (a := 1+(11+5*((u+48)/64))) (b := 0) ?_
  rintro v ⟨pv,kv⟩
  refine (trim pv cache_trim (row.move kv).dst (by decide) (by decide)).bind (a := 11+5*((u+48)/64)) (b := 0) ?_
  rintro w ⟨pw,kw⟩
  have keep := kv.trans kw
  have cw : CursorX a b u w := ⟨(keep.reg _).trans cur.fast,(keep.reg _).trans cur.slow,(keep.reg _).trans cur.used⟩
  have read : Readable (chosenAt i) := by unfold chosenAt Readable spare; split <;> constructor <;> omega
  apply (field_stepB (p := 3230) pw cache_field (by decide) hu (by decide) (row.move keep).bytes cw
    ((keep.reg _).trans r) (aw.field (by decide) (by decide)) (by decide) (by decide) bw read).imp
  rintro z ⟨pz,kz,cz⟩
  exact ⟨pz,(cache_keep s).trans (keep.keepR.trans kz.keepR),cz⟩

theorem pair45 : Piece (fun s => (Low s ∧ ∃ x, RootIn x s) ∧ Consts s)
    (fun s => Low s ∧ Consts s) 3193 3246 (48+48) 60 2 := by
  intro s a b u pc g cur hu aw bw
  obtain ⟨⟨lo,x,inp⟩,k⟩ := g
  have sum : (u+48)/64 + ((u+48)%64+48)/64 = (u+(48+48))/64 := by omega
  have rem : ((u+48)%64+48)%64 = (u+(48+48))%64 := by omega
  rw [show 60+5*((u+(48+48))/64) = (17+5*((u+48)/64))+(43+5*(((u+48)%64+48)/64)) by omega,
    show (2:Nat) = 1+1 from rfl]
  have bw1 : Window (b+8*((u+48)/64)) :=
    (bw.next (8*((u+48)/64)) (8*(((u+48)%64+48)/64)) (by omega) (by omega)).front
  refine (rootA_seg (p := 3193) (d := 128) (r := 48) pc (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) hu (by decide) cur inp
    (aw.field (by decide) (by decide)) (by decide) bw.front).bind ?_
  rintro v ⟨pv,kv,cv⟩
  apply (cachedB pv (lo.keep kv) (k.move kv.save.rest) cv (by omega) aw bw1).imp
  rintro w ⟨pw,kw,cw⟩
  have keep := kv.trans kw
  refine ⟨pw,⟨lo.keep keep,k.move keep.save.rest⟩,keep.save.rest,?_⟩
  rw [← rem,show b+8*((u+(48+48))/64) = b+8*((u+48)/64)+8*(((u+48)%64+48)/64) by omega]
  exact cw

/-- Height seven is transient during commitment. Rebuild it separately
from the other block, after emitting the two cached lower fields. -/
def sevenCode : List Instr := [
  .SRLI .x1 .x19 7,.XORI .x1 .x1 1,.MUL .x1 .x1 .x4,.ADD .x10 .x1 .x8,
  .ADDI .x10 .x10 4064,.ADDI .x12 .x0 0,.ADDI .x27 .x0 0]
def sevenMask : List Instr := [.LD .x3 .x12 16,.SLLI .x3 .x3 18,.SRLI .x3 .x3 18,.SD .x12 .x3 16]
theorem seven_code : covers 3590 sevenCode = true := by decide +kernel
theorem seven_mask : covers 3598 sevenMask = true := by decide +kernel

theorem seven_ok (s : MachineState) : linearOK s sevenCode := by
  simp only [sevenCode,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp
theorem seven_mask_ok {s : MachineState} (h : s.getReg .x12 = bv 0) : linearOK s sevenMask := by
  have r16 := offset8 (i := 16) (x := 16) h rfl (by decide) (by decide) (by decide)
  simp (disch := decide) only [sevenMask,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,r16,↓reduceIte]
  simp

theorem xor_parts (n : Nat) : (n ^^^ 1) / 2 = n / 2 ∧ (n ^^^ 1) % 2 = 1 - n % 2 := by
  have half : (n ^^^ 1) / 2 = n / 2 := by
    have := Nat.shiftRight_xor_distrib (a := n) (b := 1) (i := 1)
    simpa [Nat.shiftRight_eq_div_pow] using this
  have md : (n ^^^ 1) % 2^1 = (n % 2^1) ^^^ (1 % 2^1) := Nat.xor_mod_two_pow
  rw [Nat.pow_one] at md
  refine ⟨half,?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [md,h] <;> rfl

def sevenX (n : Nat) := 4848661456+92160*((n/128) ^^^ 1)

theorem bv_mul_add (z : Word) (a : Word) (k : Nat) (hk : a = bv k) :
    z * 92160#64 + a = bv (k+92160*z.toNat) := by
  have hz : z = bv z.toNat := by simp [bv]
  conv_lhs => rw [hz,hk]
  rw [bv,BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat,Nat.add_comm,Nat.mul_comm]

theorem x_seven {s : MachineState} (x4 : s.getReg .x4 = 92160#64) (x8 : s.getReg .x8 = 4848661488#64) :
    (seq s sevenCode).getReg .x10 = bv (sevenX (s.getReg .x19).toNat) := by
  change ((s.getReg .x19 >>> (7:Nat)) ^^^ signExtend12 1) * s.getReg .x4 + s.getReg .x8 + signExtend12 4064 = _
  rw [x4,x8,BitVec.add_assoc,bv_mul_add _ _ 4848661456 (by decide),BitVec.toNat_xor,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];rfl

theorem seven_row {s : MachineState} (tag : s.getReg .x5 = 0) (len : s.getReg .x11 = 64)
    (kind : s.getReg .x13 = 0) (x4 : s.getReg .x4 = 92160#64) (x8 : s.getReg .x8 = 4848661488#64) :
    Row (sevenX (s.getReg .x19).toNat) 0 (s.getReg .x6).toNat (seq s sevenCode) :=
  ⟨tag,x_seven x4 x8,len,rfl,kind,by rw [bv,BitVec.ofNat_toNat,BitVec.setWidth_eq];rfl⟩

theorem sevenMaskStable {s : MachineState} (dst : s.getReg .x12 = bv 0) : Stable s (seq s sevenMask) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have k := store8 (i:=16) (x:=16) (s:=s) dst rfl (by decide) (by decide +kernel)
  intro x lo hi
  exact k _ x lo hi

end C19B.Op
