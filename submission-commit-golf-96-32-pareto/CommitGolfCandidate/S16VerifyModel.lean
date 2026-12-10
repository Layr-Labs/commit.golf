import CommitGolfCandidate.S16Decode
import CommitGolfCandidate.S5ReadField
import CommitGolfCandidate.S5CheckDispatch
namespace CommitGolfCandidate.S16.VerifyAuth
open CommitGolf
set_option Elab.async false
theorem packed_source (x : CheckInput) : S5Machine.Reader.Source (S5Machine.Check.initial x) S5Machine.Check.proofBase 82560 (packed x) := by
  intro j hj
  have e:=congrArg BitVec.toNat (read_buffer_byte (S5Machine.Check.initial x) S5Machine.Check.proofBase 82560 j hj)
  change _=(S5Machine.Open.byteAt (S5Machine.Check.initial x) (S5Machine.Check.proofBase+j)).toNat at e
  rw [←e,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow];rfl
end CommitGolfCandidate.S16.VerifyAuth
