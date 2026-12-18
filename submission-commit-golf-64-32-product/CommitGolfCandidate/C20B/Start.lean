import CommitGolfCandidate.C20B.Stage

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem salt_extract (x : BitVec 128) (k : Nat) (hk : k < 2) :
    (x.setWidth 256).extractLsb' (64*k) 64 = x.extractLsb' (64*k) 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,decide_eq_true (by omega : 64*k+j < 256),
    Bool.true_and]

theorem salt_stage {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) (addr : Nat) :
    Stage o r.2 (Incoming i addr) (OnPair i) 4396 4424 [saltField r.2 o i] := by
  intro s b fs pc pre stored stream room
  refine (recover_record o ok pc stored pre.tag pre.trap pre.pairs pre.loc pre.valid pre.value
    stream.cursor).reaches.bind ?_
  rintro v ⟨pv,salt,_,mem,rest,cur,carry,idx,pair,bud⟩
  have sv := stream.move room.left (fun z hz => mem z (by unfold proofBase at hz;omega)) cur carry
  have aw := room.left.fast
  apply (saltWords_cut o (y := 0) pv cur rfl (by decide) (by decide) aw
    (le_trans (by decide : 0+328 ≤ proofBase) aw.1)).reaches.imp
  rintro t ⟨pt,ct,kt⟩
  have fr : Frame s v := ⟨rest,fun z lo _ => mem z (by omega)⟩
  refine ⟨pt,⟨⟨pair.idx.stable ct.stable,ct.stable.x19.trans idx⟩,ct.stable.x26.trans pair.base,
    kt.trans bud⟩,
    fr.trans (ct.frame aw.1),?_⟩
  apply ct.streams (v := (recoverSalt (sparse r.2) (perm o) i).setWidth 256) sv (by decide) room
  intro k hk
  rw [salt_extract _ _ (by omega),show recoverSalt (sparse r.2) (perm o) i = salts i from read_salt ok.2 i]
  have lt : k < 2 := by omega
  interval_cases k
  · exact salt.1
  · exact salt.2

/-- The buddy's base minus 32, as computed by `sub x27,x26,x2` with `x2 = 32·(i mod 2)`. -/
def buddyLow (i : Index) := 8589934592+pairAt i-32*(i.val%2)

theorem buddy_eq (i : Index) : buddyLow i + 200 = 8589934592+digestAt (mate i) := by
  unfold buddyLow digestAt pairAt mate
  dsimp only
  by_cases e : i.val%2=0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr e),e];omega
  · have odd : i.val%2=1 := by omega
    rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr odd),odd];omega

theorem buddy_stage (o : Oracle) (td : TD) (i : Index) :
    Stage o td (OnPair i) (Chosen i) 4424 4433 [sibling td o i 0] := by
  intro s b fs pc pre stored stream room
  have eq := buddy_eq i
  have limit : (mate i).val < 16777216 := (mate i).isLt
  have al : buddyLow i%8=0 := by unfold buddyLow pairAt;omega
  have hi : buddyLow i+232 ≤ proofBase := by
    have lim2 : i.val < 16777216 := i.isLt
    unfold buddyLow pairAt; unfold proofBase; omega
  have aw := room.left.fast
  apply (pairWords_cut o (y := buddyLow i) pc stream.cursor pre.2.2 (by unfold proofBase at hi;omega) al aw
    (hi.trans aw.1)).reaches.imp
  rintro v ⟨pv,cv⟩
  refine ⟨pv,pre.1.stable cv.stable,cv.frame aw.1,?_⟩
  apply cv.streams (v := leaves (sparse td) (mate i)) stream (by decide) room
  intro k hk
  rw [eq,← stored.digest (mate i)]
  exact (read_digest_word _ _ _ (by omega) (by omega)).symm

end C20B
