import CommitGolfCandidate.GroupedInvariant

namespace CommitGolfCandidate.W64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype
open TwoPermutationPrototype.Grouped TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.QuartetCommit (qSource qSalt)
set_option autoImplicit false
set_option Elab.async false

/-- The save area is below word 32. All 32-byte destinations fit in the
depth-16 root array and its final 17 borrowed slots. -/
def ParentFrame (before after : Memory) : Prop :=
  ∀ w, w < 2^33 → 32 ≤ w → (w < 537133572 ∨ 537395784 ≤ w) → after w = before w

theorem parent_frame_step {before middle after : Memory}
    (h : ParentFrame before middle) (k : ParentFrame middle after) : ParentFrame before after :=
  fun w top lo outside => (k w top lo outside).trans (h w top lo outside)

theorem borrowed_range (group slot word : Nat) (groupBound : group<65536)
    (slotBound : slot≤17) (wordBound : word<4) :
    let w := 536871428+4*(65536+group+slot)+word
    537133572 ≤ w ∧ w < 537395784 := by dsimp;omega

theorem good_after_parents (o : Oracle) (k : BitVec 192) (msg : Message)
    (saved next : Reg → Word) (before after : Memory) (n : Nat)
    (within : n ≤ 16777216) (tile : n%16384=0) (base : Good o k msg saved before n)
    (frame : ParentFrame before after) : Good o k msg next after n := by
  have period : n%4096=0 := by omega
  have rank0 : rank n=0 := by unfold rank;rw [period]
  constructor
  · constructor
    · intro i lo skip
      rw [←base.msgs.messages i lo skip]
      funext j
      apply frame
      · have bound : i.val < 16777216 := i.isLt
        have hword : j.val < 32 := j.isLt
        unfold msgWord;omega
      · unfold msgWord;omega
      · left
        have bound : i.val<16777216 := i.isLt
        have lane : j.val<32 := j.isLt
        unfold msgWord;omega
    · intro j lo hi
      rw [←base.msgs.key j lo hi]
      apply frame
      · unfold qSalt;omega
      · unfold qSalt;omega
      · right;unfold qSalt;omega
    · intro i eq nz;exact False.elim (nz rank0)
    · intro i eq one;omega
    · intro i eq large;omega
    · intro i j eq prior rank link
      rw [period] at link
      exact False.elim (link rfl)
  · constructor
    · intro i lower upper
      have aligned : n%4=0 := by omega
      omega
    · intro g done
      rw [←base.cells.replies g done]
      funext j
      have high : 537395784 ≤ replyWord g := by unfold replyWord qSource;split <;> omega
      apply frame _ _ (by omega) (Or.inr (by omega))
      have hj := j.isLt
      unfold replyWord qSource;split <;> omega
    · intro g hg future j hj
      rw [←base.cells.padding g hg future j hj]
      have high : 537395784 ≤ qSource g := by unfold qSource;split <;> omega
      apply frame _ _ (by omega) (Or.inr (by omega))
      unfold qSource;split <;> omega

end CommitGolfCandidate.W64
