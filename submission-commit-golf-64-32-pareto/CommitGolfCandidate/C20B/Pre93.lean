import CommitGolfCandidate.C20B.MarkLoop
import CommitGolfCandidate.C20B.GenQueue
import CommitGolfCandidate.C20B.Storage
import CommitGolfCandidate.C19B.OpenGenTail

/-! P93 opener, value level, from the initial state to the record loop entry (word 4396):
entry, mark loop over all positions, jump to G, G's emit phase (queue = cap frontier), sizes. -/

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18 P93.Open
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- Number of frontier nodes of `p` (`f`), of 256-bit ones (`a`), of 230-bit ones (`l`). -/
def nF93 (p : Positions) : Nat := N256 (sortedGroups p) + N238 (sortedGroups p) + N230 (sortedGroups p)
def nA93 (p : Positions) : Nat := N256 (sortedGroups p)
def nL93 (p : Positions) : Nat := N230 (sortedGroups p)

/-- The state entering the record loop. -/
def AtLive93 (td : TD) (p : Positions) (s : MachineState) : Prop :=
  At 4396 s ∧ LiveAt p.card p.card (nF93 p) (gOrg p.card (nF93 p) (nA93 p)) (gLen p.card (nF93 p) (nA93 p) (nL93 p)) 0 s ∧
  Queue s 8192 (GradedParent.P93.capFrontier655 (sortedGroups p)) ∧
  (GradedParent.P93.capFrontier655 (sortedGroups p)).length = nF93 p ∧
  Stored td s ∧ Indices s 0 (order p) ∧ s.getReg .x24 = 0

theorem SegR.reaches {s : MachineState} {c q : Nat} {P : MachineState → Prop} (h : SegR s c q P) (o : Oracle) :
    Reaches o s P := let ⟨n, hn⟩ := h.2 o; ⟨n, c, q, hn⟩

/-- **PreCut93, proved**: every positive opening reaches the record loop entry with the
cap frontier of `sortedGroups p` queued at 8192. -/
theorem pre_cut93 (o : Oracle) (td : TD) (p : Positions) (pos : 0 < p.card) :
    Reaches o (init td p) (AtLive93 td p) := by
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  have card : (order p).length = p.card := by simp [order]
  refine (positive_entry o td p pos lim).bind ?_
  rintro t ⟨pt,ht,mt,ft⟩
  have idx := (indices_init td p).moveH (by omega) ft
  refine (mark_all o pt ht mt lim idx (by omega) (by omega)).bind ?_
  rintro v0 ⟨pv0,hv0,mv0,fv0⟩
  rw [List.nil_append,← groups_order] at mv0
  generalize hG : sortedGroups p = G at mv0
  have glen : G.length ≤ p.card := by rw [← hG, groups_order, List.length_map, card]
  have gne : G ≠ [] := by
    intro e
    have l : (sortedGroups p).length = p.card := by rw [groups_order, List.length_map, card]
    rw [hG, e] at l; simp at l; omega
  have cnt := counts_of G p.card glen gne mv0.2.2.1
  have bits := frontier_bits93 cnt
  refine (SegR.reaches (jump0R (q := 4937) pv0 (covers_at gen_entry).1 (by decide +kernel)) o).bind ?_
  rintro v1 ⟨pv1,ev1⟩
  have bv1 : Base p.card v1 := by rw [ev1]; exact Base.pc' hv0.toBase _
  have lv1 : LowMarks v1 G := by rw [ev1]; exact LowMarks.pc' mv0 _
  have fv1 : high v0 v1 := by rw [ev1]; intro a _; rw [mem_setPC']
  refine (SegR.reaches (gen_emit_frontier lim pv1 bv1 lv1) o).bind ?_
  rintro v2 ⟨pv2,gq,qv2,lenv2⟩
  refine (SegR.reaches (gen_live lim pv2 gq (by omega) (by omega) (by omega)) o).imp ?_
  rintro v3 ⟨pv3,mv3,lv3,zv3⟩
  have keep : high (init td p) v3 := fun a ha =>
    (congrFun mv3 a).trans ((gq.frame a ha).trans ((fv1 a ha).trans ((fv0 a ha).trans (ft a ha))))
  subst hG
  refine ⟨pv3,lv3,qv2.move le_rfl (by omega) (fun z _ _ => congrFun mv3 z),lenv2,
    (stored_init td p).frame (fun x lo _ => keep x (by omega)),
    (indices_init td p).moveH (by omega) keep,zv3⟩
end C20B
