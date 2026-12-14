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
    Stage o r.2 (Incoming i addr) (OnPair i) 4396 4423 [saltField r.2 o i] := by
  intro s b fs pc pre stored stream room
  refine (recover_record o ok pc stored pre.tag pre.trap pre.pairs pre.loc pre.valid pre.value
    stream.cursor).reaches.bind ?_
  rintro v ⟨pv,salt,_,mem,rest,cur,carry,idx,pair⟩
  have sv := stream.move room.left (fun z hz => mem z (by unfold proofBase at hz;omega)) cur carry
  have aw := room.left.fast
  apply (saltWords_cut o (y := 0) pv cur rfl (by decide) (by decide) aw
    (le_trans (by decide : 0+328 ≤ proofBase) aw.1)).reaches.imp
  rintro t ⟨pt,ct⟩
  have fr : Frame s v := ⟨rest,fun z lo _ => mem z (by omega)⟩
  refine ⟨pt,⟨⟨pair.idx.stable ct.stable,ct.stable.x19.trans idx⟩,ct.stable.x26.trans pair.base⟩,
    fr.trans (ct.frame aw.1),?_⟩
  apply ct.streams (v := (recoverSalt (sparse r.2) (perm o) i).setWidth 256) sv (by decide) room
  intro k hk
  rw [salt_extract _ _ (by omega),show recoverSalt (sparse r.2) (perm o) i = salts i from read_salt ok.2 i]
  have lt : k < 2 := by omega
  interval_cases k
  · exact salt.1
  · exact salt.2

def buddyBase (i : Index) := 8589934592+pairAt i+32*((i.val%2) ^^^ 1)

theorem buddy_eq (i : Index) : buddyBase i + 168 = 8589934592+digestAt (mate i) := by
  unfold buddyBase digestAt pairAt mate
  dsimp only
  by_cases e : i.val%2=0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr e),e,show (0:Nat) ^^^ 1=1 by decide];omega
  · have odd : i.val%2=1 := by omega
    rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr odd),odd,show (1:Nat) ^^^ 1=0 by decide];omega

theorem buddy_stage (o : Oracle) (td : TD) (i : Index) :
    Stage o td (OnPair i) (Chosen i) 4423 4436 [sibling td o i 0] := by
  intro s b fs pc pre stored stream room
  have ok : linearOK s buddy := by
    simp only [buddy,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet];simp
  let t := seq s buddy
  let x := (s.getReg .x19 &&& signExtend12 1) ^^^ signExtend12 1
  have val : x.toNat = (i.val%2) ^^^ 1 := by
    unfold x
    rw [side_bit pre.1.idx,BitVec.toNat_xor,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i.val%2 < 2^64)]
    rfl
  have src : t.getReg .x27 = bv (buddyBase i) := by
    change s.getReg .x26 + (x <<< (5 : Nat)) = _
    rw [pre.2,shift5,val]
    exact BitVec.ofNat_add_ofNat _ _
  have eq := buddy_eq i
  have limit : (mate i).val < 16777216 := (mate i).isLt
  have al : buddyBase i%8=0 := by unfold digestAt pairAt at eq;omega
  have hi : buddyBase i+200 ≤ proofBase := by unfold digestAt pairAt at eq;unfold proofBase;omega
  have st : Stable s t := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have fr : Frame s t := ⟨st.rest,fun _ _ _ => rfl⟩
  have c := stream.cursor
  have ts : Streams t b fs := ⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  refine (fixedStraight pc buddy_code ok).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  have aw := room.left.fast
  apply (pairWords_cut o pt ts.cursor src (by unfold proofBase at hi;omega) al aw
    (hi.trans aw.1)).reaches.imp
  rintro v ⟨pv,cv⟩
  refine ⟨pv,pre.1.stable (st.trans cv.stable),fr.trans (cv.frame aw.1),?_⟩
  apply cv.streams (v := leaves (sparse td) (mate i)) ts (by decide) room
  intro k hk
  rw [eq,← (fr.stored stored).digest (mate i)]
  exact (read_digest_word _ _ _ (by omega) (by omega)).symm

end C20B
