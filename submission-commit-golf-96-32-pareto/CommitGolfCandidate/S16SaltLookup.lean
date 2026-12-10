import CommitGolfCandidate.S16TernaryLookup
import CommitGolfCandidate.LateLayout
namespace CommitGolfCandidate.S16.Machine.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
set_option maxHeartbeats 450000
def recordPC (b : Bool) := if b then 698 else 1065
def saltOps : List Calc := [.ld .x14 .x9 0,.addi .x9 .x9 8,.srli .x6 .x14 1,.addi .x7 .x0 184,
  .mul .x6 .x6 .x7,.andi .x7 .x14 1,.slli .x7 .x7 4,.add .x6 .x6 .x7,.add .x6 .x20 .x6]
theorem salt_lookup (s : MachineState) (b : Bool) (a : Nat) (i : Index) (pc : s.pc=pcAt (recordPC b))
    (cursor : s.getReg .x9=W a) (safe : accessValid (W a) 8=true) (value : wordAt s a=W i.val) (base_ : s.getReg .x20=W (Late.rowBase+72)) :
    let t:=evaluated saltOps s
    Runs s t 9 12 ∧ t.pc=pcAt (recordPC b+9) ∧ t.mem=s.mem ∧ t.getReg .x9=W (a+8) ∧ t.getReg .x14=W i.val ∧ t.getReg .x6=W (Late.sharedSaltAddr i.val) ∧
      ∀ r,r≠.x6 → r≠.x7 → r≠.x9 → r≠.x14 → t.getReg r=s.getReg r := by
  have sites : ∀ b : Bool,∀ j : Fin 9,decodeInstruction (openWord (recordPC b+j.val))=some (.base (saltOps[j.val]?.getD (.addi .x0 .x0 0)).instr) := by decide +kernel
  have read : s.getMem (s.getReg .x9+0#64)=W i.val:= (congrArg s.getMem ((BitVec.add_zero _).trans cursor)).trans value
  obtain ⟨run,reg,mem,ip⟩:=evaluate_block saltOps (recordPC b) s s original (fun r=>by cases r <;> rfl) rfl pc (by cases b <;> decide)
    (fun c m=>bne_iff_ne.mp (List.all_eq_true.mp (by decide : saltOps.all (fun c=>c.dst != .x0)) c m))
    (by change ∀ q∈[Expr.op .add (.reg .x9) (.lit 0)],_;intro q hq;obtain rfl:=List.mem_singleton.mp hq
        change accessValid (s.getReg .x9+0#64) 8=true;rw [BitVec.add_zero,cursor];exact safe)
    (fun j hj=>by simpa only [List.getElem?_eq_getElem hj,Option.getD_some] using sites b ⟨j,hj⟩)
  have small : i.val<2^64:=by have bound:i.val<16777216:=i.isLt;omega
  have mask : (W i.val &&& 1)=W (i.val%2):=by
    change (BitVec.ofNat 64 i.val &&& BitVec.ofNat 64 (2^1-1))=_
    rw [←BitVec.ofNat_and,Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨run,ip,mem,(reg .x9).trans (by change s.getReg .x9+8=_;rw [cursor];exact (BitVec.ofNat_add ..).symm),
    (reg .x14).trans read,?_,?_⟩
  · apply (reg .x6).trans
    change s.getReg .x20+((s.getMem (s.getReg .x9+0#64) >>> 1)*184 + ((s.getMem (s.getReg .x9+0#64) &&& 1) <<< 4))=_
    rw [base_,read,shr i.val 1 small,mask,shifted]
    change BitVec.ofNat 64 _+(BitVec.ofNat 64 _*BitVec.ofNat 64 184+BitVec.ofNat 64 _)=_
    rw [←BitVec.ofNat_mul,←BitVec.ofNat_add,←BitVec.ofNat_add];apply congrArg W;dsimp [Late.sharedSaltAddr];omega
  · intro r x y z w;apply (reg r).trans;cases r <;> first | rfl | contradiction
end CommitGolfCandidate.S16.Machine.Open
