import CommitGolfCandidate.ReconstructedOpeningRecordSalt
import CommitGolfCandidate.ReconstructedOpeningView

namespace CommitGolfCandidate.Reconstruction.OpeningSaltStream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open OpeningPut OpeningRecordSalt

def firstFields (salt : BitVec 128) : List Wire.Field := [⟨salt.toNat,64⟩,⟨salt.toNat >>> 64,56⟩]

/-- The two table words carry exactly the 120-bit salt that the encoder records.
Model: 9f1819fe `words` (this file). -/
theorem words (k : SaltTable.Key) (i : Index) :
    let salt := SaltTable.tape k i
    (SaltTable.word0 k i).toNat=salt.toNat%2^64 ∧
      (SaltTable.word1 k i).toNat%2^56=(salt.toNat >>> 64)%2^56 := by
  intro salt
  have e : salt.toNat=(k i).toNat%2^120 := by
    change ((SaltTable.salt k i).setWidth 128).toNat=_
    simp only [SaltTable.salt,BitVec.toNat_setWidth]
    omega
  rw [e]
  simp only [SaltTable.word0,SaltTable.word1,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  constructor <;> omega

theorem serialized (o : Oracle) (k : SaltTable.Key) (i : Index) (m t : LeafModel.Model) (ord : Nat) (fs : List Wire.Field)
    (pre : OpeningQuery.Entry m ord i) (memory : Serialized m.mem (Wire.pack fs))
    (fits : (Wire.bits fs+64)/64<capacity) (result : Result o m t k ord (Wire.bits fs) i) :
    Serialized t.mem (Wire.pack (fs++firstFields (SaltTable.tape k i))) := by
  let c := Wire.bits fs
  let v := SaltTable.word0 k i
  let w := SaltTable.word1 k i
  let salt := SaltTable.tape k i
  let f : Wire.Field := ⟨salt.toNat,64⟩
  let g : Wire.Field := ⟨salt.toNat >>> 64,56⟩
  obtain ⟨lo,hi⟩ := words k i
  have physical : Serialized (answer o m ord i).mem (Wire.pack fs) := by
    intro j hj;rw [preserved_output o m ord i pre j hj];exact memory j hj
  have enough : c/64<capacity := by change (c+64)/64<capacity at fits;omega
  have first := serial_put _ _ c 64 v physical (Wire.pack_bound fs) v.isLt (by decide) enough
  have low : v.toNat=Wire.clipped f := lo
  rw [low,append_field] at first
  have advance : Wire.bits (fs++[f])=c+64 := by rw [Wire.bits_append];rfl
  have bound := Wire.pack_bound (fs++[f]);rw [advance] at bound
  have v56 : (OpeningSaltHigh.clip w).toNat=w.toNat%2^56 := by
    change (w.toNat%2^56)%2^64=_
    exact Nat.mod_eq_of_lt (by omega)
  have small : (OpeningSaltHigh.clip w).toNat<2^56 := by rw [v56];omega
  have second := serial_put _ _ (c+64) 56 (OpeningSaltHigh.clip w) first bound small (by decide) fits
  have high : (OpeningSaltHigh.clip w).toNat=Wire.clipped g := v56.trans hi
  rw [high,←advance,append_field] at second
  rw [result.memory]
  simpa only [advance,List.append_assoc,firstFields,List.cons_append,List.nil_append] using second

end CommitGolfCandidate.Reconstruction.OpeningSaltStream
