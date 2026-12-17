import CommitGolfCandidate.GroupedSeed
import CommitGolfCandidate.W64Frame

namespace CommitGolfCandidate.W64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.Grouped TwoPermutationPrototype.RV64
open TwoPermutationPrototype.QuartetCommit (qSalt qLeaf qSource)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000

/-- All retained and borrowed root words are beyond the message window of the last
leaf and below even the earliest quartet write. -/
theorem packet_keeps_arena (o : Oracle) (regs : Reg → Word) (mem : Memory) (i w : Nat)
    (hi : i<N) (lo : 537133572≤w) (top : w<537395784) :
    packetMem o regs mem i w=mem w := by
  have src : 537395784≤qSource (i/4) := by unfold qSource;split <;> omega
  have frame := packet_frame o regs mem i w hi
    (by unfold qSalt;omega) (Or.inr (by unfold N at hi;unfold msgWord;omega))
    (Or.inl (by unfold qLeaf;omega))
  unfold packetMem
  split
  · rw [window_outside _ _ _ _ (Or.inl (by unfold replyWord;omega))]
    exact frame
  · exact frame

theorem fixed_leaf_keeps_arena (o : Oracle) (s : MachineState) (i w : Nat)
    (hi : i<N) (r : PacketRegs s i) (lo : 537133572≤w) (top : w<537395784) :
    memoryView (fixedLeaf o s i) w=memoryView s w := by
  let v : View := ⟨s.getReg,memoryView s⟩
  have m := matches_ops o s v _ (walk_post _ _ _ (packet_walk _ i hi r)).1 (matches_initial s)
  change memoryView ((plan i).foldl (fixedStep o) s) w=_
  rw [m.2 w (by omega),plan_meaning]
  exact packet_keeps_arena o _ _ i w hi lo top

theorem scan_keeps_arena (o : Oracle) (s : MachineState) (count i w : Nat) (b : i+count ≤ N)
    (r : Live s i) (lo : 537133572≤w) (top : w<537395784) :
    memoryView (fixedScan o count i s) w=memoryView s w := by
  induction count generalizing i s with
  | zero => rfl
  | succ count ih =>
    rw [fixedScan,ih (fixedLeaf o s i) (i+1) (by omega)
      (step_live s i (by omega) r _ (fixed_leaf_supported o s i))]
    exact fixed_leaf_keeps_arena o s i w (by omega) r.toPacketRegs lo top

private def actionSafeLow : Action → Prop
  | .offset .. | .add .. | .load .. => True
  | .store _ _ _ addr => 32 ≤ addr ∧ addr < 2^33
  | .perm _ dst => 32 ≤ dst ∧ dst + 25 ≤ 2^33

private theorem action_keeps_low (a : Action) (ok : actionSafeLow a) (s t : MachineState)
    (hit : t ∈ support (a.run s)) (w : Nat) (hw : w < 32) : memoryView t w = memoryView s w := by
  cases a with
  | offset _ _ _ _ | add _ _ _ _ | load _ _ _ _ =>
    simp only [Action.run,support_pure,Set.mem_singleton_iff] at hit;subst t
    simp [memoryView,putReg,MachineState.getMem_setPC,MachineState.getMem_setReg]
  | store _ _ _ addr =>
    obtain ⟨alo,ahi⟩ := ok
    simp only [Action.run,support_pure,Set.mem_singleton_iff] at hit;subst t
    have ne : wordAddress addr ≠ wordAddress w := by
      intro eq
      have := wordAddress_injective_of_bound (a:=addr) (b:=w) (by omega) (by omega) eq
      omega
    exact MachineState.getMem_setMem_ne (Ne.symm ne)
  | perm _ dst =>
    obtain ⟨dlo,dhi⟩ := ok
    simp only [Action.run,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
    obtain ⟨reply,_,rfl⟩ := hit
    change BitVec 1600 at reply
    rw [←read_word]
    change readBuffer (writeBits s (BitVec.ofNat 64 (8*dst)) reply) (8*w) 8 = _
    rw [write_bits_read_outside s reply (8*dst) (8*w) 8 (by dsimp;omega) (by omega) (Or.inl (by omega)),read_word]

private theorem ops_keep_low (ops_ : List Action) (ok : ∀ a ∈ ops_, actionSafeLow a) (s t : MachineState)
    (hit : t ∈ support (runOps ops_ s)) (w : Nat) (hw : w < 32) : memoryView t w = memoryView s w := by
  induction ops_ generalizing s with
  | nil => simp only [runOps,support_pure,Set.mem_singleton_iff] at hit;subst t;rfl
  | cons a rest ih =>
    rw [runOps,mem_support_bind_iff] at hit
    obtain ⟨u,one,more⟩ := hit
    exact (ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) u more).trans
      (action_keeps_low a (ok a (List.mem_cons_self ..)) s u one w hw)

private theorem safe_append {xs ys : List Action}
    (hx : ∀ a ∈ xs, actionSafeLow a) (hy : ∀ a ∈ ys, actionSafeLow a) :
    ∀ a ∈ xs ++ ys, actionSafeLow a := by
  intro a h; rcases List.mem_append.mp h with h1 | h2; exact hx a h1; exact hy a h2

private theorem plan_safe_low (i : Nat) (hi : i < N) : ∀ a ∈ plan i, actionSafeLow a := by
  have qS : 82 ≤ qSource (i/4) ∧ qSource (i/4) + 64 ≤ 2^33 := by
    unfold N at hi; unfold qSource; split_ifs <;> omega
  have qBound : 32 ≤ qLeaf i ∧ qLeaf i + 25 ≤ 2^33 ∧ 32 ≤ qSalt 0 ∧ qSalt 0 < 2^33 := by
    unfold qLeaf qSalt; omega
  have mBound : 512 ≤ msgWord i ∧ msgWord i + 64 ≤ 2^33 := by unfold N at hi; unfold msgWord; omega
  dsimp only [plan, bodyPlan, tailPlan, saltPlan]
  repeat' (first | apply safe_append | split)
  all_goals try exact fun _ h => False.elim (List.not_mem_nil h)
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, actionSafeLow]
  all_goals repeat (first | trivial | apply And.intro | omega)

theorem packet_support_keeps_low (i : Nat) (hi : i < N) (s t : MachineState)
    (hit : t ∈ support (runOps (plan i) s)) (w : Nat) (hw : w < 32) : memoryView t w = memoryView s w :=
  ops_keep_low (plan i) (plan_safe_low i hi) s t hit w hw

theorem scan_support_keeps_low (count i : Nat) (b : i + count ≤ N) (s t : MachineState)
    (hit : t ∈ support (scan count i s)) (w : Nat) (hw : w < 32) : memoryView t w = memoryView s w := by
  induction count generalizing i s with
  | zero => simp only [scan,support_pure,Set.mem_singleton_iff] at hit;subst t;rfl
  | succ count ih =>
    rw [scan,mem_support_bind_iff] at hit
    obtain ⟨u,one,more⟩ := hit
    simp only [stepTrace,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at one
    obtain ⟨v,hv,rfl⟩ := one
    exact (ih (i+1) (by omega) ((latchReg v i).setPC (startPC (i+1))) more).trans
      (packet_support_keeps_low i (by omega) s v hv w hw)

end CommitGolfCandidate.W64

