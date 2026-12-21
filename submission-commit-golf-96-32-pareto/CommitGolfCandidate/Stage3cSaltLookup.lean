import CommitGolfCandidate.Stage3cOpenFrame
import CommitGolfCandidate.Stage3cSiblingLookup
set_option Elab.async false
namespace CommitGolfCandidate.Chained.BinaryMachine.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
def recordPC (b : Bool) := if b then 127 else 460
/-- The salt pointer lands in `x10` on the batch path (ready for the tag store and the
emitter) and in `x6` on the ordinary path. -/
def saltDst (b : Bool) : Reg := if b then .x10 else .x6
def saltOps (d : Reg) : List Calc := [.ld .x14 .x9 0,.addi .x9 .x9 8,.srli .x6 .x14 1,.andi .x7 .x14 1,
    .slli .x6 .x6 3,.add .x6 .x6 .x7,.addi .x7 .x0 24,.mul .x6 .x6 .x7,.add .x6 .x20 .x6,.addi d .x6 72]
def saltStart (b : Bool) (s : MachineState) (_ : Index) := evaluated (saltOps (saltDst b)) s
private theorem layout (b : Bool) : ∀ j : Fin 10,decodeInstruction (openWord (recordPC b+j.val))=some (.base ((saltOps (saltDst b))[j.val]?.getD (.addi .x0 .x0 0)).instr) := by cases b <;> decide +kernel

private theorem lookup_batch (s : MachineState) (a : Nat) (i : Index) (pc : s.pc=pcAt (recordPC true))
    (cursor : s.getReg .x9=W a) (safe : accessValid (W a) 8=true) (value : wordAt s a=W i.val)
    (base : s.getReg .x20=W rowBase) :
    let t:=saltStart true s i
    Runs s t 10 13 ∧ t.pc=pcAt (recordPC true+10) ∧
    t.getReg (saltDst true)=W (saltAddress i.val) ∧ t.getReg .x9=W (a+8) ∧ t.getReg .x14=W i.val ∧ t.mem=s.mem ∧
      ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x9 → r ≠ .x14 → r ≠ saltDst true → t.getReg r = s.getReg r := by
  let u:=evaluated (saltOps (saltDst true)) s
  have orig : live s s original := by intro r;cases r <;> rfl
  have ea : s.getReg .x9+0#64=W a := by rw [BitVec.add_zero,cursor]
  have read : s.getMem (s.getReg .x9+0#64)=W i.val := ea ▸ value
  have hdr:=evaluate_block (saltOps (saltDst true)) (recordPC true) s s original orig rfl pc
    (by decide) (fun c m=>bne_iff_ne.mp (List.all_eq_true.mp (by decide : (saltOps (saltDst true)).all (fun x=>x.dst != .x0)) c m))
    (by intro x hx;change x∈[Expr.op .add (.reg .x9) (.lit 0)] at hx;obtain rfl:=List.mem_singleton.mp hx
        change accessValid (s.getReg .x9+0#64) 8=true;rw [ea];exact safe)
    (fun j hj=>by simpa only [List.getElem?_eq_getElem hj,Option.getD_some] using layout true ⟨j,hj⟩)
  obtain ⟨first,reg,mem,ip⟩:=hdr
  have idx : u.getReg .x14=W i.val := (reg .x14).trans read
  have ix : u.getReg .x9=W (a+8) := by
    have e:=reg .x9;change _=s.getReg .x9+8 at e
    rw [cursor] at e;exact e.trans (BitVec.ofNat_add ..).symm
  refine ⟨first,ip,?_,ix,idx,mem,?_⟩
  · have e:=reg (saltDst true)
    let z:=s.getMem (s.getReg .x9+0#64)
    have mz : z=W i.val:=read
    change _=(s.getReg .x20+((((z >>> 1) <<< 3)+(z &&& 1))*24))+72 at e
    have par : (W i.val &&& 1)=W (i.val%2):=by
      change BitVec.ofNat 64 i.val &&& BitVec.ofNat 64 (2^1-1)=_
      rw [←BitVec.ofNat_and,Nat.and_two_pow_sub_one_eq_mod];rfl
    rw [base,mz,par] at e
    have small:i.val<2^64:=Nat.lt_trans i.isLt (by decide)
    apply e.trans
    change (BitVec.ofNat 64 rowBase+(((BitVec.ofNat 64 i.val >>> (1:Nat)) <<< (3:Nat)+BitVec.ofNat 64 (i.val%2))*BitVec.ofNat 64 24))+BitVec.ofNat 64 72=_
    rw [shr i.val 1 small,shifted]
    rw [←BitVec.ofNat_add,←BitVec.ofNat_mul,←BitVec.ofNat_add,←BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64);unfold saltAddress;omega
  · intro r h6 h7 h9 h14 hd
    apply (reg r).trans
    cases r <;> first | rfl | contradiction

private theorem lookup_ordinary (s : MachineState) (a : Nat) (i : Index) (pc : s.pc=pcAt (recordPC false))
    (cursor : s.getReg .x9=W a) (safe : accessValid (W a) 8=true) (value : wordAt s a=W i.val)
    (base : s.getReg .x20=W rowBase) :
    let t:=saltStart false s i
    Runs s t 10 13 ∧ t.pc=pcAt (recordPC false+10) ∧
    t.getReg (saltDst false)=W (saltAddress i.val) ∧ t.getReg .x9=W (a+8) ∧ t.getReg .x14=W i.val ∧ t.mem=s.mem ∧
      ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x9 → r ≠ .x14 → r ≠ saltDst false → t.getReg r = s.getReg r := by
  let u:=evaluated (saltOps (saltDst false)) s
  have orig : live s s original := by intro r;cases r <;> rfl
  have ea : s.getReg .x9+0#64=W a := by rw [BitVec.add_zero,cursor]
  have read : s.getMem (s.getReg .x9+0#64)=W i.val := ea ▸ value
  have hdr:=evaluate_block (saltOps (saltDst false)) (recordPC false) s s original orig rfl pc
    (by decide) (fun c m=>bne_iff_ne.mp (List.all_eq_true.mp (by decide : (saltOps (saltDst false)).all (fun x=>x.dst != .x0)) c m))
    (by intro x hx;change x∈[Expr.op .add (.reg .x9) (.lit 0)] at hx;obtain rfl:=List.mem_singleton.mp hx
        change accessValid (s.getReg .x9+0#64) 8=true;rw [ea];exact safe)
    (fun j hj=>by simpa only [List.getElem?_eq_getElem hj,Option.getD_some] using layout false ⟨j,hj⟩)
  obtain ⟨first,reg,mem,ip⟩:=hdr
  have idx : u.getReg .x14=W i.val := (reg .x14).trans read
  have ix : u.getReg .x9=W (a+8) := by
    have e:=reg .x9;change _=s.getReg .x9+8 at e
    rw [cursor] at e;exact e.trans (BitVec.ofNat_add ..).symm
  refine ⟨first,ip,?_,ix,idx,mem,?_⟩
  · have e:=reg (saltDst false)
    let z:=s.getMem (s.getReg .x9+0#64)
    have mz : z=W i.val:=read
    change _=(s.getReg .x20+((((z >>> 1) <<< 3)+(z &&& 1))*24))+72 at e
    have par : (W i.val &&& 1)=W (i.val%2):=by
      change BitVec.ofNat 64 i.val &&& BitVec.ofNat 64 (2^1-1)=_
      rw [←BitVec.ofNat_and,Nat.and_two_pow_sub_one_eq_mod];rfl
    rw [base,mz,par] at e
    have small:i.val<2^64:=Nat.lt_trans i.isLt (by decide)
    apply e.trans
    change (BitVec.ofNat 64 rowBase+(((BitVec.ofNat 64 i.val >>> (1:Nat)) <<< (3:Nat)+BitVec.ofNat 64 (i.val%2))*BitVec.ofNat 64 24))+BitVec.ofNat 64 72=_
    rw [shr i.val 1 small,shifted]
    rw [←BitVec.ofNat_add,←BitVec.ofNat_mul,←BitVec.ofNat_add,←BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64);unfold saltAddress;omega
  · intro r h6 h7 h9 h14 hd
    apply (reg r).trans
    cases r <;> first | rfl | contradiction

theorem salt_lookup (s : MachineState) (b : Bool) (a : Nat) (i : Index) (pc : s.pc=pcAt (recordPC b))
    (cursor : s.getReg .x9=W a) (safe : accessValid (W a) 8=true) (value : wordAt s a=W i.val)
    (base : s.getReg .x20=W rowBase) :
    let t:=saltStart b s i
    Runs s t 10 13 ∧ t.pc=pcAt (recordPC b+10) ∧
    t.getReg (saltDst b)=W (saltAddress i.val) ∧ t.getReg .x9=W (a+8) ∧ t.getReg .x14=W i.val ∧ t.mem=s.mem ∧
      ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x9 → r ≠ .x14 → r ≠ saltDst b → t.getReg r = s.getReg r := by
  cases b
  · exact lookup_ordinary s a i pc cursor safe value base
  · exact lookup_batch s a i pc cursor safe value base
end CommitGolfCandidate.Chained.BinaryMachine.Open
