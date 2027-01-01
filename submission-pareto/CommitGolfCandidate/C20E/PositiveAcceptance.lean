import CommitGolfCandidate.C20E.Prepare
import CommitGolfCandidate.C20E.FrontField
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open GradedParent.C18Machine
set_option maxHeartbeats 2600000

theorem Filled.keep {s t : MachineState} {A Q a n : Nat} {ns : List Nat} {f : Nat → Digest}
    (h : Filled s t A Q a n ns f) (k : Nat) (hk : k < 1024) (before : Stored f s k) :
    Stored f t k := by
  by_cases eq : k=n
  · rw [eq];exact h.val
  apply Eq.trans _ before
  exact nw_congr fun j hj => h.mem _ (by unfold addr;omega) (by unfold addr;omega)
    (by unfold addr;omega)

theorem border_loop (o : Oracle) (d : DigestTape) {p : Positions} (pos : 0 < p.card)
    {s : MachineState} {A Q a : Nat} (ns : List Nat)
    (h : Bordered s (gradedHeap o.compression d) p A Q a ns)
    (al : a%2=0) (start : 8192 ≤ a) (hi : a+2*ns.length ≤ 8704)
    (sub : ∀ k ∈ ns, k ∈ frontier p)
    (seen : ∀ k ∈ frontier p, k ∉ ns → Stored (gradedHeap o.compression d) s k) :
    Succeeds o s := by
  have range (k : Nat) (hk : k ∈ frontier p) : 0 < k ∧ k < 1024 :=
    frontier_range (sortedGroups p) 9 1 le_rfl (by decide) k hk
  induction ns generalizing s A Q a with
  | nil => exact after_border o d pos h (fun k hk => seen k hk (by simp))
  | cons n ns ih =>
    obtain ⟨lo,lim⟩ := range n (sub n (by simp))
    obtain ⟨t,r,u⟩ := fill o h al hi lo lim
    have far (x : Nat) (low : x < 8704 ∨ 4294971392 ≤ x) (lt : x < 4294971424) :
        t.getByte (bv x) = s.getByte (bv x) :=
      byte_move (by omega) (u.mem _ (by omega) (by omega) (by unfold addr;omega))
    rw [List.length_cons] at hi
    have q := h.queue
    rw [C20B.Queue] at q
    have tpad : PadOK t :=
      ⟨(u.mem 160 (by decide) (by decide) (by unfold addr; omega)).trans h.pad.1,
       (u.mem 168 (by decide) (by decide) (by unfold addr; omega)).trans h.pad.2.1,
       by rw [u.mem 176 (by decide) (by decide) (by unfold addr; omega)]; exact h.pad.2.2.1,
       by rw [u.mem 184 (by decide) (by decide) (by unfold addr; omega)]; exact h.pad.2.2.2⟩
    have next : Bordered t (gradedHeap o.compression d) p (A+24) (Q+remBits n) (a+2) ns :=
      ⟨u.pc,u.regs,u.x20,u.x21,queue_frame q.2 (by omega) (by omega) (by omega)
         (fun x _ hx => far _ (.inl hx) (by omega)),u.dec,
        h.lock.move (fun x _ hx => far _ (.inl (by omega)) (by omega))
          (fun x hx hy => far _ (.inr hx) hy),
        fun k hk => u.keep _ (group_range p k hk).2 (h.groups k hk), tpad⟩
    have more (k : Nat) (hk : k ∈ frontier p) (ne : k ∉ ns) :
        Stored (gradedHeap o.compression d) t k := by
      by_cases eq : k=n
      · rw [eq];exact u.val
      exact u.keep _ (range _ hk).2 (seen _ hk (by simp [eq,ne]))
    exact wp_reach r (ih next (by omega) (by omega) (by omega)
      (fun k hk => sub k (List.mem_cons_of_mem _ hk)) more)

/-- Universal acceptance by the frozen checker on every nonempty honest
opening, with the oracle and complete salt tape quantified as in C19B. -/
theorem positive_acceptance : ∀ (o : Oracle) (m : Message) (p : Positions) (z : CompleteSaltTape120),
    0 < p.card → (GradedTwoPermutation.Checker.checkObservation candidate o (graftInput o m p z)).1.1.exit = .success := by
  intro o m p z pos
  have valid := (honest_decoder o m z p pos).1
  apply observation_of_wp o (graftInput o m p z) valid (Q := fun e _ => e = .success)
  obtain ⟨t,L,A,Q,r,h⟩ := through_records o m p z pos
  exact wp_reach r (border_loop o (honestTape o m z) pos (frontier p) h rfl le_rfl
    (by have := front_limit p;omega) (fun _ h => h) (fun _ h ne => False.elim (ne h)))

end C20E
