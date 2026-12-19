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

def buddyLow (i : Index) := 8589934592+pairAt i-32*(i.val%2)

theorem buddy_eq (i : Index) : buddyLow i + 200 = 8589934592+digestAt (mate i) := by
  unfold buddyLow digestAt pairAt mate
  dsimp only
  by_cases e : i.val%2=0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr e),e];omega
  · have odd : i.val%2=1 := by omega
    rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr odd),odd];omega

theorem salt_buddy_stage {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) (addr : Nat) :
    Stage o r.2 (Incoming i addr) (Chosen i) 4329 4365 [saltField r.2 o i, sibling r.2 o i 0] := by
  intro s b fs pc pre stored stream room
  rw [show ∀ (x y : Nat × Digest), fs ++ [x,y] = (fs ++ [x]) ++ [y] from fun _ _ => by simp] at room ⊢
  refine (recover_record o ok pc stored pre.tag pre.trap pre.pairs pre.loc pre.valid pre.value
    stream.cursor).reaches.bind ?_
  rintro v ⟨pv,salt,_,mem,rest,cur,carry,idx,pair,bud⟩
  have sv := stream.move room.left.left (fun z hz => mem z (by unfold proofBase at hz;omega)) cur carry
  let a0 := cursorAt proofBase (fastBits fs)
  have aw0 : Window a0 := room.left.left.fast
  have hstep : a0 + 48 ≤ b := by
    have step := room.fits
    rw [fastEnd_append, fastEnd_append] at step
    simp [saltField, sibling, levelWidth, widths] at step
    unfold fastEnd at step
    dsimp only [a0]
    omega
  have sp48 : Space a0 48 := by
    have hbw := room.slow.2.1
    unfold slowEnd cursorAt at hbw
    exact ⟨aw0.1, by omega, aw0.2.2⟩
  refine (saltWords_cut o (a := a0) (y := 0) pv cur rfl (by decide) (by decide) sp48
    (by have := sp48.1; omega)).reaches.bind ?_
  rintro t ⟨pt,f0,ct,kt⟩
  have fr1 : Frame s t := ⟨rest.trans ct.stable.of_shiftF.rest,
    fun z lo u => (ct.keep z (Or.inl (u.trans_le sp48.1))).trans (mem z (by omega))⟩
  have st1 : Streams (shiftF 16 t) b (fs ++ [saltField r.2 o i]) := by
    apply ct.streams (v := (recoverSalt (sparse r.2) (perm o) i).setWidth 256) sv (by decide) room.left
    intro k hk
    rw [salt_extract _ _ (by omega),show recoverSalt (sparse r.2) (perm o) i = salts i from read_salt ok.2 i]
    have lt : k < 2 := by omega
    interval_cases k
    · exact salt.1
    · exact salt.2
  have eq := buddy_eq i
  have limit : (mate i).val < 16777216 := (mate i).isLt
  have al : buddyLow i%8=0 := by unfold buddyLow pairAt;omega
  have hi : buddyLow i+232 ≤ 34359738368 := by
    have lim2 : i.val < 16777216 := i.isLt
    unfold buddyLow pairAt; omega
  have feq : fastEnd (fs ++ [saltField r.2 o i]) = a0 + 16 := by
    rw [fastEnd_append]
    simp [saltField, widths]
    rfl
  have c1 : Cursor (a0+16) (cursorAt b (slowBits (fs ++ [saltField r.2 o i])))
      ((slowBits (fs ++ [saltField r.2 o i])).length % 64) (shiftF 16 t) := by
    have cc := st1.cursor
    exact ⟨cc.fast.trans (congrArg bv feq), cc.slow, cc.used⟩
  apply (pairWords_cut o (a0 := a0) (y := buddyLow i) pt f0 c1 (kt.trans bud)
    (by omega) al sp48 (by have := sp48.1; omega)).reaches.imp
  rintro w ⟨pw,cw⟩
  have st_tw : Stable t w :=
    ⟨cw.stable.frame,
     cw.stable.x5.trans (shiftF_reg 16 t (by decide)),
     cw.stable.x9.trans (shiftF_reg 16 t (by decide)),
     cw.stable.x11.trans (shiftF_reg 16 t (by decide)),
     cw.stable.x12.trans (shiftF_reg 16 t (by decide)),
     cw.stable.x13.trans (shiftF_reg 16 t (by decide)),
     cw.stable.x16.trans (shiftF_reg 16 t (by decide)),
     cw.stable.x18.trans (shiftF_reg 16 t (by decide)),
     cw.stable.x19.trans (shiftF_reg 16 t (by decide)),
     cw.stable.x20.trans (shiftF_reg 16 t (by decide)),
     cw.stable.x21.trans (shiftF_reg 16 t (by decide)),
     cw.stable.x25.trans (shiftF_reg 16 t (by decide)),
     cw.stable.x26.trans (shiftF_reg 16 t (by decide)),
     cw.stable.x28.trans (shiftF_reg 16 t (by decide))⟩
  have ch_t : Chosen i t := ⟨pair.idx.stable ct.stable.of_shiftF, ct.stable.of_shiftF.x19.trans idx⟩
  refine ⟨pw, ch_t.stable st_tw,
    fr1.trans ⟨st_tw.rest, fun x _ u => cw.keep x (Or.inl (u.trans_le (by unfold proofBase; have := sp48.1; omega)))⟩, ?_⟩
  have cw' : Copied (shiftF 16 t) w (fastEnd (fs ++ [saltField r.2 o i]))
      (slowEnd b (fs ++ [saltField r.2 o i])) (fill (fs ++ [saltField r.2 o i]))
      (buddyLow i + 200) 32 := by
    rw [feq]; exact cw
  apply cw'.streams (v := leaves (sparse r.2) (mate i)) st1 (by decide) room
  intro k hk
  change wordAt t (buddyLow i + 200 + 8 * k) = _
  rw [eq, ← (fr1.stored stored).digest (mate i)]
  exact (read_digest_word _ _ _ (by omega) (by omega)).symm

end C20B
