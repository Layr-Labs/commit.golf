import CommitGolfCandidate.S10ALU
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate.S4 (nodeIndex span childPos radix)
open Machine (W Safe)
abbrev NRegs := Reg→Option Nat
def number (v : NRegs) (r : Reg) := (v r).getD 0
def Agree (v : NRegs) (s : MachineState) := ∀ r n,v r=some n → s.getReg r=W n
theorem Agree.read {v : NRegs} {s : MachineState} (a : Agree v s) (r : Reg) (h : (v r).isSome=true) :
    s.getReg r=W (number v r) := by
  cases e:v r with
  | none=>simp [e] at h
  | some n=>simpa [number,e] using a r n e

structure Reads where
  address : Nat→Nat
  value : Nat→Nat

inductive Op where
  | add (d a b : Reg) | sub (d a b : Reg) | mul (d a b : Reg)
  | shl (d a : Reg) (k : Nat) | shr (d a : Reg) (k : Nat)
  | mask (d a : Reg) (k : Nat) | lane (d a : Reg) | align64 (d a : Reg) | slot0 (d a : Reg) | clear13 (d a : Reg)
  | div3 (d a : Reg) | mod3 (d a : Reg)
  | div6 (d a : Reg) | mod6 (d a : Reg)
  | ld (d a : Reg) (off key : Nat)
deriving DecidableEq
def Op.dest : Op→Reg
  | .add d .. | .sub d .. | .mul d .. | .shl d .. | .shr d .. | .mask d .. | .lane d .. | .align64 d .. | .slot0 d .. | .clear13 d .. | .div3 d .. | .mod3 d .. | .div6 d .. | .mod6 d .. | .ld d ..=>d
def Op.inputs : Op→List Reg
  | .add _ a b | .sub _ a b | .mul _ a b=>[a,b]
  | .shl _ a _ | .shr _ a _ | .mask _ a _ | .lane _ a | .align64 _ a | .ld _ a ..=>[a]
  | .slot0 _ a=>[a,.x3]
  | .clear13 _ a=>[a,.x5]
  | .div3 _ a | .mod3 _ a=>[a,.x27]
  | .div6 _ a | .mod6 _ a=>[a,.x4]
def Op.code : Op→Instr
  | .add d a b=>.ADD d a b | .sub d a b=>.SUB d a b | .mul d a b=>.MUL d a b
  | .shl d a k=>.SLLI d a (imm6 k) | .shr d a k=>.SRLI d a (imm6 k)
  | .lane d a=>.ANDI d a (imm12 112)
  | .align64 d a=>.ANDI d a (imm12 4032)
  | .slot0 d a=>.AND d a .x3
  | .clear13 d a=>.AND d a .x5
  | .mask d a k=>.ANDI d a (imm12 (2^k-1))
  | .div3 d a=>.DIVU d a .x27 | .mod3 d a=>.REMU d a .x27
  | .div6 d a=>.DIVU d a .x4 | .mod6 d a=>.REMU d a .x4
  | .ld d a off _=>.LD d a (imm12 off)
def Op.val (op : Op) (x : Reads) (v : NRegs) : Nat := match op with
  | .add _ a b=>number v a+number v b | .sub _ a b=>number v a-number v b | .mul _ a b=>number v a*number v b
  | .shl _ a k=>number v a*2^k | .shr _ a k=>number v a/2^k | .mask _ a k=>number v a%2^k
  | .lane _ a=>16*(number v a/16%8)
  | .align64 _ a=>64*(number v a/64)
  | .slot0 _ a=>64*(number v a/64%128)
  | .clear13 _ a=>8192*(number v a/8192)
  | .div3 _ a=>number v a/3 | .mod3 _ a=>number v a%3 | .div6 _ a=>number v a/6 | .mod6 _ a=>number v a%6 | .ld _ _ _ k=>x.value k
def clear13Mask : Nat := 18446744073709543424

def Op.ok (op : Op) (x : Reads) (v : NRegs) : Prop :=
  op.dest≠.x0 ∧ (∀ r∈op.inputs,(v r).isSome=true) ∧ (match op with
  | .add .. | .mul .. | .lane ..=>True
  | .sub _ a b=>number v b≤number v a ∧ number v a<2^64
  | .slot0 _ _=>number v .x3=8128
  | .clear13 _ a=>number v .x5=clear13Mask ∧ number v a<2^64
  | .shl _ _ k=>k<64
  | .shr _ a k=>k<64 ∧ number v a<2^64
  | .align64 _ a=>number v a<2^64
  | .mask _ a k=>(k=1 ∨ k=7) ∧ number v a<2^64
  | .div3 _ a | .mod3 _ a=>number v .x27=3 ∧ number v a<2^64
  | .div6 _ a | .mod6 _ a=>number v .x4=6 ∧ number v a<2^64
  | .ld _ a off k=>off<2048 ∧ number v a+off=x.address k)
def Op.put (op : Op) (x : Reads) (v : NRegs) : NRegs :=
  fun r=>if r=op.dest then some (op.val x v) else v r

private theorem maskW (a k : Nat) (small : a<2^64) (width : k=1 ∨ k=7) :
    W a &&& signExtend12 (imm12 (2^k-1))=W (a%2^k) := by
  rw [sextSmall ⟨_,by rcases width with rfl|rfl <;> decide⟩]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2^k-1<2^64 by rcases width with rfl|rfl <;> decide),
    Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) small)]

private theorem laneW (a : Nat) :
    W a &&& signExtend12 (imm12 112) = W (16*(a/16%8)) := by
  have low : W a &&& W 127 = W (a%128) := by
    change (BitVec.ofNat 64 a &&& BitVec.ofNat 64 (2^7-1)) = _
    rw [← BitVec.ofNat_and, Nat.and_two_pow_sub_one_eq_mod]
  have cut : W a &&& signExtend12 (imm12 112) =
      (W a &&& W 127) &&& signExtend12 (imm12 112) := by
    rw [BitVec.and_assoc,
      show W 127 &&& signExtend12 (imm12 112) = signExtend12 (imm12 112) by decide]
  rw [cut, low]
  have small : ∀ b : Fin 128, W b.val &&& signExtend12 (imm12 112) =
      W (16*(b.val/16%8)) := by decide +kernel
  exact (small ⟨a%128, Nat.mod_lt _ (by decide)⟩).trans (congrArg W (by
    change 16*(a%128/16%8) = 16*(a/16%8)
    omega))

private theorem align64BitVec (x : BitVec 64) :
    x &&& signExtend12 (imm12 4032) = (x >>> 6) <<< 6 := by
  have h64 : ∀ k : Fin 64, (signExtend12 (imm12 4032))[k.val] = decide (¬k.val < 6) := by
    decide +kernel
  ext i hi
  rw [BitVec.getElem_and, h64 ⟨i, hi⟩, BitVec.getElem_shiftLeft]
  by_cases hlt : i < 6
  · simp [hlt]
  · simp [hlt, BitVec.getElem_ushiftRight, show 6 + (i - 6) = i by omega,
      BitVec.getLsbD_eq_getElem hi]

private theorem align64W (a : Nat) (small : a < 2^64) :
    W a &&& signExtend12 (imm12 4032) = W (64 * (a / 64)) := by
  rw [align64BitVec, Machine.shr _ _ small, Machine.shifted, Nat.mul_comm]
  rfl

private theorem clear13BitVec (x : BitVec 64) :
    x &&& W 18446744073709543424 = (x >>> 13) <<< 13 := by
  have h64 : ∀ k : Fin 64, (W 18446744073709543424)[k.val] = decide (¬k.val < 13) := by
    decide +kernel
  ext i hi
  rw [BitVec.getElem_and, h64 ⟨i, hi⟩, BitVec.getElem_shiftLeft]
  by_cases hlt : i < 13
  · simp [hlt]
  · simp [hlt, BitVec.getElem_ushiftRight, show 13 + (i - 13) = i by omega,
      BitVec.getLsbD_eq_getElem hi]

private theorem clear13W (a : Nat) (small : a < 2^64) :
    W a &&& W clear13Mask = W (8192 * (a / 8192)) := by
  unfold clear13Mask
  rw [clear13BitVec, Machine.shr _ _ small, Machine.shifted, Nat.mul_comm]
  rfl

private theorem slot0W (a : Nat) :
    W a &&& W 8128 = W (64*(a/64%128)) := by
  have low : W a &&& W 8191 = W (a%8192) := by
    change (BitVec.ofNat 64 a &&& BitVec.ofNat 64 (2^13-1)) = _
    rw [← BitVec.ofNat_and, Nat.and_two_pow_sub_one_eq_mod]
  have cut : W a &&& W 8128 = (W a &&& W 8191) &&& W 8128 := by
    rw [BitVec.and_assoc, show W 8191 &&& W 8128 = W 8128 by decide]
  rw [cut, low]
  let qn := a % 8192 / 64
  let rn := a % 8192 % 64
  have split : a % 8192 = 64 * qn + rn := (Nat.div_add_mod _ 64).symm
  have step : ∀ q : Fin 128, ∀ r : Fin 64, W (64 * q.val + r.val) &&& W 8128 = W (64 * q.val) &&& W 8128 := by
    decide +kernel
  have low6 : W (64 * qn + rn) &&& W 8128 = W (64 * qn) &&& W 8128 :=
    step ⟨qn, by dsimp [qn]; omega⟩ ⟨rn, by dsimp [rn]; omega⟩
  have top7 : ∀ q : Fin 128, W (64 * q.val) &&& W 8128 = W (64 * q.val) := by decide +kernel
  have topEq : W (64 * qn) &&& W 8128 = W (64 * qn) := top7 ⟨qn, by dsimp [qn]; omega⟩
  rw [split, low6, topEq]
  exact congrArg W (by dsimp [qn]; omega)

theorem oneOp (s : MachineState) (op : Op) (x : Reads) (v : NRegs) (a : Agree v s) (ok : op.ok x v)
    (read : ∀ k,Safe (x.address k) 8 ∧ s.getMem (W (x.address k))=W (x.value k)) :
    let t:=alu s op.dest (W (op.val x v))
    Straight s [op.code] t ∧ Agree (op.put x v) t := by
  obtain ⟨nz,known,condition⟩:=ok
  constructor
  · have get (r : Reg) (h : r∈op.inputs) := a.read r (known _ h)
    cases op with
    | add d i j =>
      apply Straight.one _ rfl
      change some (alu s d (s.getReg i+s.getReg j))=_
      rw [get i (by simp [Op.inputs]),get j (by simp [Op.inputs]),←BitVec.ofNat_add]
      rfl
    | sub d i j =>
      apply Straight.one _ rfl
      change some (alu s d (s.getReg i-s.getReg j))=_
      rw [get i (by simp [Op.inputs]),get j (by simp [Op.inputs]),
        BitVec.ofNat_sub_ofNat_of_le (number v i) (number v j) (lt_of_le_of_lt condition.1 condition.2) condition.1]
      rfl
    | mul d i j =>
      apply Straight.one _ rfl
      change some (alu s d (s.getReg i*s.getReg j))=_
      rw [get i (by simp [Op.inputs]),get j (by simp [Op.inputs]),←BitVec.ofNat_mul]
      rfl
    | shl d i k =>
      have h:=shiftL s d i k condition
      rw [get i (by simp [Op.inputs]),Machine.shifted] at h
      exact h
    | shr d i k =>
      have h:=shiftR s d i k condition.1
      rw [get i (by simp [Op.inputs]),Machine.shr _ _ condition.2] at h
      exact h
    | mask d i k =>
      apply Straight.one _ rfl
      change some (alu s d (s.getReg i &&& signExtend12 (imm12 (2^k-1))))=_
      rw [get i (by simp [Op.inputs]),maskW _ _ condition.2 condition.1];rfl
    | lane d i =>
      apply Straight.one _ rfl
      change some (alu s d (s.getReg i &&& signExtend12 (imm12 112)))=_
      rw [get i (by simp [Op.inputs]),laneW]
      rfl
    | align64 d i =>
      apply Straight.one _ rfl
      change some (alu s d (s.getReg i &&& signExtend12 (imm12 4032)))=_
      rw [get i (by simp [Op.inputs]),align64W _ condition]
      rfl
    | slot0 d i =>
      apply Straight.one _ rfl
      change some (alu s d (s.getReg i &&& s.getReg .x3))=_
      rw [get i (by simp [Op.inputs]),get .x3 (by simp [Op.inputs]),condition,slot0W]
      rfl
    | clear13 d i =>
      apply Straight.one _ rfl
      change some (alu s d (s.getReg i &&& s.getReg .x5))=_
      rw [get i (by simp [Op.inputs]),get .x5 (by simp [Op.inputs]),condition.1,clear13W _ condition.2]
      rfl
    | div3 d i =>
      apply Straight.one _ rfl
      change some (alu s d (rv64_divu (s.getReg i) (s.getReg .x27)))=_
      rw [get i (by simp [Op.inputs]),get .x27 (by simp [Op.inputs]),condition.1,show W 3=(3 : Word) from rfl,Machine.divThree _ condition.2];rfl
    | mod3 d i =>
      apply Straight.one _ rfl
      change some (alu s d (rv64_remu (s.getReg i) (s.getReg .x27)))=_
      rw [get i (by simp [Op.inputs]),get .x27 (by simp [Op.inputs]),condition.1,show W 3=(3 : Word) from rfl,Machine.modThree _ condition.2];rfl
    | div6 d i =>
      apply Straight.one _ rfl
      change some (alu s d (rv64_divu (s.getReg i) (s.getReg .x4)))=_
      rw [get i (by simp [Op.inputs]),get .x4 (by simp [Op.inputs]),condition.1,show W 6=(6 : Word) from rfl,Machine.divSix _ condition.2];rfl
    | mod6 d i =>
      apply Straight.one _ rfl
      change some (alu s d (rv64_remu (s.getReg i) (s.getReg .x4)))=_
      rw [get i (by simp [Op.inputs]),get .x4 (by simp [Op.inputs]),condition.1,show W 6=(6 : Word) from rfl,Machine.modSix _ condition.2];rfl
    | ld d i off k =>
      have addr := (smallAddr s i (number v i) off (get i (by simp [Op.inputs])) condition.1).trans (congrArg W condition.2)
      have h:=justLoad s d i off _ addr (read k).1
      rw [(read k).2] at h;exact h
  · intro r n eqv
    unfold Op.put at eqv
    split at eqv
    next eq=>subst r;cases eqv;exact aluGet _ _ _ nz
    next ne=>exact (aluKeep _ _ _ _ (Ne.symm ne)).trans (a _ _ eqv)

def okList (x : Reads) (v : NRegs) : List Op→Prop
  | []=>True
  | op::ops=>op.ok x v ∧ okList x (op.put x v) ops
def finalRegs (x : Reads) (v : NRegs) : List Op→NRegs
  | []=>v
  | op::ops=>finalRegs x (op.put x v) ops

theorem runAddress (s : MachineState) (ops : List Op) (x : Reads) (v : NRegs) (a : Agree v s) (ok : okList x v ops)
    (read : ∀ k,Safe (x.address k) 8 ∧ s.getMem (W (x.address k))=W (x.value k)) :
    ∃ t,Straight s (ops.map Op.code) t ∧ t.mem=s.mem ∧ Agree (finalRegs x v ops) t ∧
      ∀ r,r∉ops.map Op.dest → t.getReg r=s.getReg r := by
  induction ops generalizing s v with
  | nil=>exact ⟨s,.nil _,rfl,a,fun _ _=>rfl⟩
  | cons op ops ih=>
    let u:=alu s op.dest (W (op.val x v))
    obtain ⟨step,ag⟩:=oneOp s op x v a ok.1 read
    have same : u.mem=s.mem:=by dsimp [u,alu,MachineState.setPC];cases op.dest <;> rfl
    obtain ⟨t,run,mem,post,regs⟩:=ih u (op.put x v) ag ok.2 (by intro k;refine ⟨(read k).1,?_⟩;simpa only [MachineState.getMem,same] using (read k).2)
    refine ⟨t,step.append run,mem.trans same,post,?_⟩
    intro r ne;have avoid : r≠op.dest ∧ r∉ops.map Op.dest:=by simpa using ne
    exact (regs r avoid.2).trans (aluKeep _ _ _ _ avoid.1.symm)
end CommitGolfCandidate.S10
