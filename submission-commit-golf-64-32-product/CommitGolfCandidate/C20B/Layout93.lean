import CommitGolfCandidate.C20B.Records93

/-! P93 layout identities: the generator's `gOrg`/`gLen` are the reference stream layout of
`fields93`, using the counts of the cap frontier by width class. -/

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18 P93.Open
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem countP_lcat (P : Nat → Bool) (F : Nat → List Nat) (c0 : Nat) :
    ∀ m, (lcat F c0 m).countP P = sumR (fun c => (F c).countP P) c0 m
  | 0 => rfl
  | m+1 => by simp only [lcat, sumR, List.countP_append, countP_lcat P F c0 m]

theorem length_lcat (F : Nat → List Nat) (c0 : Nat) :
    ∀ m, (lcat F c0 m).length = sumR (fun c => (F c).length) c0 m
  | 0 => rfl
  | m+1 => by simp only [lcat, sumR, List.length_append, length_lcat F c0 m]

theorem sumR_congr {f g : Nat → Nat} (a : Nat) : ∀ m, (∀ i, i < m → f (a+i) = g (a+i)) → sumR f a m = sumR g a m
  | 0, _ => rfl
  | m+1, h => by simp only [sumR]; rw [sumR_congr a m (fun i hi => h i (by omega)), h m (by omega)]

theorem sumR_zero (a : Nat) : ∀ m, sumR (fun _ => 0) a m = 0
  | 0 => rfl
  | m+1 => by simp only [sumR, sumR_zero a m]

variable (gs : List Nat)

theorem leaf3 (c : Nat) :
    leafE gs (256+2*c+0) + neq (cA gs c) (cB gs c) + leafE gs (256+2*c+1) = e230 gs c := by
  unfold leafE e230 cA cB cX
  have e1 : 2*(256+2*c+0) = 512+4*c+0 := by omega
  have e2 : 2*(256+2*c+0)+1 = 512+4*c+1 := by omega
  have e3 : 2*(256+2*c+1) = 512+4*c+2 := by omega
  have e4 : 2*(256+2*c+1)+1 = 512+4*c+3 := by omega
  have e5 : 257+2*c = 256+2*c+1 := by omega
  have e6 : 256+2*c+0 = 256+2*c := by omega
  rw [e2,e1,e4,e3,e5,e6]
  generalize capIsMarked gs (256+2*c) 1 = A
  generalize capIsMarked gs (256+2*c+1) 1 = B
  generalize capIsMarked gs (512+4*c+0) 0 = X0
  generalize capIsMarked gs (512+4*c+1) 0 = X1
  generalize capIsMarked gs (512+4*c+2) 0 = X2
  generalize capIsMarked gs (512+4*c+3) 0 = X3
  cases A <;> cases B <;> cases X0 <;> cases X1 <;> cases X2 <;> cases X3 <;> rfl

theorem leafQ_ge (n : Nat) (hn : 128 ≤ n) :
    (leafQ gs n).countP (fun x => decide (256 ≤ x)) = leafE gs n := by
  unfold leafQ
  rw [List.countP_replicate]
  simp [show 256 ≤ 2*n + bt (capIsMarked gs (2*n) 0) by omega]

theorem leafQ_lt (n : Nat) (hn : 128 ≤ n) :
    (leafQ gs n).countP (fun x => decide (x < 128)) = 0 := by
  unfold leafQ
  rw [List.countP_replicate]
  simp [show ¬ (2*n + bt (capIsMarked gs (2*n) 0) < 128) by omega]

theorem cQ_e230 (t : Bool) {c : Nat} (hc : c < 128) :
    (cQ gs t c).countP (fun n => decide (256 ≤ n)) = e230 gs c := by
  unfold cQ
  simp only [List.countP_append]
  rw [leafQ_ge gs _ (by omega), leafQ_ge gs _ (by omega), List.countP_replicate, List.countP_replicate,
    ← leaf3 gs c]
  simp [show ¬ (256 ≤ 128 + c) by omega, show 256 ≤ 256 + 2*c + cA gs c by omega]

theorem cQ_lt (t : Bool) (c : Nat) : (cQ gs t c).countP (fun n => decide (n < 128)) = 0 := by
  unfold cQ
  simp only [List.countP_append]
  rw [leafQ_lt gs _ (by omega), leafQ_lt gs _ (by omega), List.countP_replicate, List.countP_replicate]
  simp [show ¬ (128 + c < 128) by omega, show ¬ (256 + 2*c + cA gs c < 128) by omega]

theorem cQ_len (t : Bool) {c : Nat} (hc : c < 128) : (cQ gs t c).length = cF gs t c := by
  unfold cQ cF
  simp only [List.length_append, List.length_replicate]
  rw [← leaf3 gs c]
  unfold leafQ
  simp only [List.length_replicate]
  omega

theorem tQ_lt (ub : Bool) {j : Nat} (hj : j < 96) :
    (tQ gs ub j).countP (fun n => decide (n < 128)) = tE gs ub j := by
  unfold tQ
  rw [List.countP_append, countP_lcat, List.countP_replicate]
  rw [sumR_congr (g := fun _ => 0) _ _ (fun i _ => cQ_lt gs _ _), sumR_zero]
  simp [show 32 + j < 128 by omega]

theorem tQ_ge (ub : Bool) {j : Nat} (hj : j < 96) :
    (tQ gs ub j).countP (fun n => decide (256 ≤ n)) = tL gs j := by
  unfold tQ tL
  rw [List.countP_append, countP_lcat, List.countP_replicate]
  rw [sumR_congr (g := e230 gs) _ _ (fun i hi => cQ_e230 gs _ (by unfold P93.Open.nC at hi; omega))]
  simp [show ¬ (256 ≤ 32 + j) by omega]

theorem tQ_len (ub : Bool) (j : Nat) : (tQ gs ub j).length = tF gs ub j := by
  unfold tQ tF
  rw [List.length_append, length_lcat, List.length_replicate]
  rw [sumR_congr (g := cF gs (tMk gs j)) _ _ (fun i hi => cQ_len gs _ (by unfold P93.Open.nC at hi; omega))]

theorem uQ_lt {u : Nat} (hu : u < 5) :
    (uQ gs u).countP (fun n => decide (n < 128)) = uA gs u := by
  unfold uQ uA
  rw [List.countP_append, countP_lcat, List.countP_replicate]
  rw [sumR_congr (g := tE gs (uMk gs u)) _ _ (fun i hi => tQ_lt gs _ (by unfold P93.Open.nT at hi; omega))]
  simp [show 16 + u < 128 by omega]

theorem uQ_ge {u : Nat} (hu : u < 5) :
    (uQ gs u).countP (fun n => decide (256 ≤ n)) = uL gs u := by
  unfold uQ uL
  rw [List.countP_append, countP_lcat, List.countP_replicate]
  rw [sumR_congr (g := tL gs) _ _ (fun i hi => tQ_ge gs _ (by unfold P93.Open.nT at hi; omega))]
  simp [show ¬ (256 ≤ 16 + u) by omega]

theorem uQ_len (u : Nat) : (uQ gs u).length = uF gs u := by
  unfold uQ uF
  rw [List.length_append, length_lcat, List.length_replicate]
  rw [sumR_congr (g := tF gs (uMk gs u)) _ _ (fun i _ => tQ_len gs _ _)]

theorem frontier_lt128 :
    (GradedParent.P93.capFrontier655 gs).countP (fun n => decide (n < 128)) = N256 gs := by
  rw [← gen_queue_frontier, countP_lcat, sumR_congr (g := uA gs) _ _ (fun i hi => uQ_lt gs (by omega))]
  exact uA_total gs

theorem frontier_ge256 :
    (GradedParent.P93.capFrontier655 gs).countP (fun n => decide (256 ≤ n)) = N230 gs := by
  rw [← gen_queue_frontier, countP_lcat, sumR_congr (g := uL gs) _ _ (fun i hi => uQ_ge gs (by omega))]
  exact uL_total gs

theorem frontier_len :
    (GradedParent.P93.capFrontier655 gs).length = N256 gs + N238 gs + N230 gs := by
  rw [← gen_queue_frontier, length_lcat, sumR_congr (g := uF gs) _ _ (fun i _ => uQ_len gs _)]
  exact uF_total gs

end C20B

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18 P93.Open

theorem widths_flatMap {α : Type} (g : Nat → Nat) (F : α → Fields) :
    ∀ l : List α, widths g (l.flatMap F) = (l.map (fun x => widths g (F x))).sum
  | [] => by simp [widths]
  | x :: l => by rw [List.flatMap_cons, widths_append, widths_flatMap g F l]; simp

theorem record_rest (a : Sparse) (f : Compression)
    (g : BiPermutation GradedTwoPermutation.Sampling.Block) (i : Index) :
    widths (· % 64) (GradedParent.P93.record93 a f g i) = 572 := by
  simp only [widths,GradedParent.P93.record93,List.map_cons,List.map_map,List.sum_cons,Function.comp_def]
  decide

theorem sum_const_map {α : Type} (l : List α) (f : α → Nat) (c : Nat) (h : ∀ x, f x = c) :
    (l.map f).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp [h, ih]; ring

theorem widths_records93 (o : Oracle) (td : TD) (p : Positions) :
    widths (· / 64) (records93 o td p) = 49*p.card ∧ widths (· % 64) (records93 o td p) = 572*p.card := by
  have card : (order p).length = p.card := by simp [order]
  rw [records93_order, widths_flatMap, widths_flatMap]
  exact ⟨by rw [sum_const_map _ _ 49 (fun i => record_words _ _ _ i), card],
    by rw [sum_const_map _ _ 572 (fun i => record_rest _ _ _ i), card]⟩

theorem widths_cons93 (g : Nat → Nat) (f : Nat × Digest) (l : Fields) :
    widths g (f :: l) = g f.1 + widths g l := by simp [widths]

theorem widths_front93 (td : TD) (o : Oracle) : ∀ l : List Nat,
    widths (· / 64) (l.map (capField93 td o)) = 3*l.length + l.countP (fun n => decide (n < 128)) ∧
    widths (· % 64) (l.map (capField93 td o)) + 46*l.countP (fun n => decide (n < 128)) +
      8*l.countP (fun n => decide (256 ≤ n)) = 46*l.length
  | [] => by simp [widths]
  | n :: l => by
    obtain ⟨ih1, ih2⟩ := widths_front93 td o l
    rw [List.map_cons, widths_cons93, widths_cons93, List.countP_cons, List.countP_cons,
      List.length_cons]
    have hw : (capField93 td o n).1 = GradedParent.P93.capW93 n := rfl
    rw [hw]
    by_cases h1 : 256 ≤ n
    · rw [capW93_leaf h1]; simp [h1, show ¬ n < 128 by omega]; omega
    · by_cases h2 : 128 ≤ n
      · rw [capW93_mid h2 (by omega)]; simp [h1, show ¬ n < 128 by omega]; omega
      · rw [capW93_lt128 (by omega)]; simp [h1, show n < 128 by omega]; omega

/-- **The two layout identities.** -/
theorem layout93 (o : Oracle) (td : TD) (p : Positions) :
    gOrg p.card (nF93 p) (nA93 p) = slowBase (fields93 o td p) ∧
    gLen p.card (nF93 p) (nA93 p) (nL93 p) = (encodeFields (fields93 o td p)).length := by
  have e : fields93 o td p = records93 o td p ++
      (GradedParent.P93.capFrontier655 (sortedGroups p)).map (capField93 td o) := rfl
  obtain ⟨r1, r2⟩ := widths_records93 o td p
  obtain ⟨f1, f2⟩ := widths_front93 td o (GradedParent.P93.capFrontier655 (sortedGroups p))
  have len := frontier_len (sortedGroups p)
  have c1 := frontier_lt128 (sortedGroups p)
  have c2 := frontier_ge256 (sortedGroups p)
  rw [e]
  unfold gOrg gLen nF93 nA93 nL93 slowBase proofBase
  rw [encode_len, widths_append, widths_append, r1, r2, f1]
  constructor
  · omega
  · omega

/-- **RecordsCut93, proved.** -/
theorem records_cut93 : RecordsCut93 := fun o _ _ r ok p pos s h =>
  records_from_live ok pos h (layout93 o r.2 p).1 (layout93 o r.2 p).2

/-- **Hole 1: `OpenMeaning93`, proved.** -/
theorem open_meaning93 : OpenMeaning93 := open_meaning93_of_records records_cut93

end C20B
