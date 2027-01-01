import CommitGolfCandidate.C20B.Queue
import CommitGolfCandidate.C19B.OpenGenAll
import CommitGolfCandidate.C19B.OpenGenFrontier

/-! The P93 generator leaves the cap frontier of `gs` in the 8192 queue. -/

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedTwoPermutation.Sampling P93.Open
set_option autoImplicit false

theorem queue_of_qlist (s : MachineState) : ∀ (r a : Nat), Queue s a (qlist s a r)
  | 0, _ => trivial
  | r+1, a => ⟨rfl, queue_of_qlist s r (a+2)⟩

theorem qlist_length (s : MachineState) : ∀ (r a : Nat), (qlist s a r).length = r
  | 0, _ => rfl
  | r+1, a => by simp [qlist, qlist_length s r (a+2)]

/-- After G's emit phase, the queue at 8192 holds exactly `capFrontier655 gs`. -/
theorem gen_emit_frontier {k : Nat} {gs : List Nat} {s : MachineState} (lim : k ≤ 16777216)
    (pc : At 4937 s) (base : Base k s) (low : LowMarks s gs) :
    SegR s (1077 + 4*N256 gs + 3*N238 gs + 3*M16 gs + 4*N230 gs) 0 (fun v => At 8810 v ∧
      GQ s k gs (N256 gs + N238 gs + N230 gs) (N256 gs) (N230 gs)
        (1088*N256 gs + 1574*N238 gs + 1406*N230 gs) (GradedParent.P93.capFrontier655 gs) v ∧
      Queue v 8192 (GradedParent.P93.capFrontier655 gs) ∧
      (GradedParent.P93.capFrontier655 gs).length = N256 gs + N238 gs + N230 gs) := by
  rw [← gen_queue_frontier gs]
  refine SegR.imp (gen_emit lim pc base low) (fun v ⟨hv, q⟩ => ⟨hv, q, ?_, ?_⟩)
  · rw [← q.ids]; exact queue_of_qlist v _ _
  · rw [← q.ids]; exact qlist_length v _ _

end C20B

namespace C20B
open GradedTwoPermutation.Sampling
open GradedParent.P93 (tChildren uChildren tMarked uMarked tFrontier uFrontier capFrontier655 subFrontier)

theorem capIsMarked_congr {gs hs : List Nat} (e : ∀ g, g ∈ gs ↔ g ∈ hs) (n d : Nat) :
    capIsMarked gs n d = capIsMarked hs n d := by
  unfold capIsMarked
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨g, hg, h⟩ => ⟨g, (e g).mp hg, h⟩, fun ⟨g, hg, h⟩ => ⟨g, (e g).mpr hg, h⟩⟩

theorem capFrontierNodes_congr {gs hs : List Nat} (e : ∀ g, g ∈ gs ↔ g ∈ hs) :
    ∀ d n, capFrontierNodes gs n d = capFrontierNodes hs n d
  | 0, n => by simp only [capFrontierNodes, capIsMarked_congr e]
  | d+1, n => by
    simp only [capFrontierNodes, capIsMarked_congr e, capFrontierNodes_congr e d]

/-- The cap frontier depends only on the set of marked groups. -/
theorem capFrontier655_congr {gs hs : List Nat} (e : ∀ g, g ∈ gs ↔ g ∈ hs) :
    capFrontier655 gs = capFrontier655 hs := by
  unfold capFrontier655 uFrontier uMarked tFrontier tMarked subFrontier
  simp only [capIsMarked_congr e, capFrontierNodes_congr e]

end C20B
