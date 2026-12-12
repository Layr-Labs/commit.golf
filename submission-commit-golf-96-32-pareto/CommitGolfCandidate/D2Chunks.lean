import CommitGolfCandidate.R4aROM
import CommitGolfCandidate.R4ParentCode
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 700000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
def piece (a n : Nat) := (R4.ROM.payload (a/64) >>> (32*(a%64))) % 2^(32*n)
private theorem fromPiece (v n k : Nat) (lt:k<n) :
    BitVec.ofNat 32 ((v%2^(32*n)) >>> (32*k)) = BitVec.ofNat 32 (v >>> (32*k)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  have split:2^(32*n)=2^(32*k)*2^(32*(n-k)):=by rw [←Nat.pow_add];congr 1;omega
  rw [split,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd]
  apply Nat.pow_dvd_pow;omega
private theorem fetchPiece (a n k : Nat) (fit:a%64+n≤64) (off:k<n) :
    R4.ROM.extract ((a+k)/64) ((a+k)%64)=BitVec.ofNat 32 (piece a n >>> (32*k)) := by
  unfold piece;rw [fromPiece _ n k off,←Nat.shiftRight_add]
  unfold R4.ROM.extract
  rw [show (a+k)/64=a/64 by omega,show 32*(a%64)+32*k=32*((a+k)%64) by omega]
def chunkCheck (a b n : Nat) := decide (a%64+n≤64 ∧ b%64+n≤64 ∧ piece a n=piece b n)
def compareChunks (a b : Nat) : List Nat→Bool
  | []=>true
  | n::ns=>chunkCheck a b n && compareChunks (a+n) (b+n) ns
theorem copiedWords {a b : Nat} {ns:List Nat} (ok:compareChunks a b ns=true) (k : Nat) (bound:k<ns.sum) :
    R4.ROM.extract ((a+k)/64) ((a+k)%64)=R4.ROM.extract ((b+k)/64) ((b+k)%64) := by
  induction ns generalizing a b k with
  | nil=>simp at bound
  | cons n ns ih=>
    obtain ⟨part,rest⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨af,bf,eq⟩:=of_decide_eq_true part
    by_cases inside:k<n
    · rw [fetchPiece a n k af inside,fetchPiece b n k bf inside,eq]
    · have cmp:=ih rest (k-n) (by simp only [List.sum_cons] at bound;omega)
      rwa [show a+n+(k-n)=a+k by omega,show b+n+(k-n)=b+k by omega] at cmp
theorem opEq {a b : Nat} (af:a<121069) (bf:b<121069)
    (eq:R4.ROM.extract (a/64) (a%64)=R4.ROM.extract (b/64) (b%64)) : getOp a=getOp b := by
  unfold getOp;rw [dif_pos af,dif_pos bf,R4.ROM.readBlock _ R4.ROM.codeAligned,R4.ROM.readBlock _ R4.ROM.codeAligned]
  exact congrArg decodeInstruction eq
def listedFast (p : Nat) : List Instr→Bool | []=>true | a::xs=>hasOp p a && listedFast (p+1) xs
theorem fastSound {p xs} (ok:listedFast p xs=true) : listed p xs := by
  have all (xs:List Instr) (p:Nat) (ok:listedFast p xs=true) (j:Nat) (b:j<xs.length):hasOp (p+j) xs[j]=true:=by
    induction xs generalizing p j with
    | nil=>simp at b
    | cons a xs ih=>
      obtain ⟨h,t⟩:=Bool.and_eq_true_iff.mp ok
      cases j with
      | zero=>exact h
      | succ j=>exact (by rw [show p+(j+1)=p+1+j by omega];exact ih _ t j (by simpa using b))
  exact List.all_eq_true.mpr (fun j _=>all _ _ ok j j.isLt)
end CommitGolfCandidate.RungD.Tile
