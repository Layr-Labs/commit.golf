import CommitGolfCandidate.S5TrialPatchField

namespace CommitGolfCandidate.S5Machine.Check
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Open (W)
open Reader (window)
attribute [local irreducible] S5.atProof S5.packedInput readBuffer S5.complete Reader.window slotValue

private theorem high_bits (v k : Nat) (q : Fin 32) :
    ((v%2^k+2^k*q.val)/2^k)%32=q.val := by
  rw [Nat.add_mul_div_left (v%2^k) q.val (Nat.two_pow_pos k),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k)),Nat.zero_add,Nat.mod_eq_of_lt q.isLt]

private theorem tail_window (v : Nat) (q : Fin 32) :
    window (S5.complete v q.val) S5.wireBits 5=q.val := by
  unfold window S5.complete
  exact high_bits v S5.wireBits q

private theorem split_window (v start : Nat) (q : Fin 32) (cut : start+34=S5.wireBits) :
    window (S5.complete v q.val) start (34+5)=window v start 34+2^34*q.val := by
  have low:=S5.before_cut v q.val start 34 cut.le
  have tail : window (S5.complete v q.val) (start+34) 5=q.val:=
    (congrArg (fun n=>window (S5.complete v q.val) n 5) cut).trans (tail_window v q)
  exact (Reader.append_window (S5.complete v q.val) start 34 5).trans
    (congrArg₂ (fun l r : Nat=>l+2^34*r) low tail)

theorem last_slot_split (x : CheckInput) (q : Fin 32) :
    (slotValue x q 170).extractLsb' 192 64 =
    W (window (S5.packedInput x) 554790 34+2^34*q.val) := by
  let v:=S5.packedInput x
  have h:=last_field_word x q 3
  have index:=congrArg₂ (fun b w : Nat=> W (window (S5.complete v q.val) b w))
    (show 554598+64*3=554790 by decide) (show min (231-64*3) 64=34+5 by decide)
  exact (h.trans index).trans (congrArg W (split_window v 554790 q (by decide)))

end CommitGolfCandidate.S5Machine.Check
