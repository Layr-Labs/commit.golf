import CommitGolfCandidate.ReconstructedHonestSizeCap
import CommitGolfCandidate.ReconstructedHonestScanCost
import CommitGolfCandidate.ReconstructedHonestEmitCost

/-!
# Occupancy-aware cap budget

`HonestCapPlan.potential` charges every level as if each of its `pairs d`
sibling slots were emitted.  The size proof already tracks, along every real
execution, that the number of emitted siblings at depth `d` is exactly
`HonestSizeSchedule.missing f d` for the heap flag function `f`.  Charging the emission and header
loops by that count instead, and charging each scan step 10 cycles plus 7
more only for a single-occupied pair (`HonestScanCost.scan_cost`), and charging
the depth-9 emissions at their exact cursor alignment (`HonestEmitCost.emit_cost`:
34 cycles for an even sibling, 56 for an odd one), the whole nine-level cap costs
at most 27,986 cycles once at most 128 leaves are flagged.
-/

namespace CommitGolfCandidate.Reconstruction.HonestCapTight
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 HonestCapPlan HonestCapState HonestCapInvariant
open HonestSizeSchedule HonestSizeRows HonestProtected HonestRanges HonestCapStages
open HonestCapPrices (Budget)
open HonestRecordMemory (context)
open CommitBlocks (addr)

set_option maxRecDepth 32768
attribute [local irreducible] ArtifactEncoding.decode

theorem tally_mono (g : Nat→Bool) {a b : Nat} (le : a ≤ b) : tally g a ≤ tally g b := by
  induction b with
  | zero => have : a=0 := by omega
            subst this; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.lt_or_ge a (b+1) with lt | ge
    · have := ih (by omega); simp only [tally]; omega
    · have : a=b+1 := by omega
      subst this; exact Nat.le_refl _

def hdr (d n : Nat) := if d<8 then 0 else 103*groups n

/-- Emission cost of siblings `j ..< n` at depth `d`, guards included.  At depth 9
even siblings cost 34 and odd ones 56; elsewhere every sibling is charged 60. -/
def emitE (d j n : Nat) : Nat := if d=9 then 56*(n-j)-22*((n+1)/2-(j+1)/2) else 60*(n-j)

def lv (f : Nat→Bool) : Nat → Nat
  | 0 => 0
  | d+1 => lv f d + 11*2^d + (if HonestSizeSchedule.missing f (d+1) = 0 then 17 else
      58 + 7*HonestSizeSchedule.missing f (d+1) +
      emitE (d+1) 0 (HonestSizeSchedule.missing f (d+1)) + hdr (d+1) (HonestSizeSchedule.missing f (d+1)))

def tpot (f : Nat→Bool) (v : Node) : Nat :=
  let d := v.depth
  let endCost := lv f (d-1)+2
  let groupCost := fun n j => endCost + 103*(groups n-j)
  let low := fun n => 16+endCost+hdr d n
  let collected := fun n => if n=0 then 1+endCost else 26+low n + emitE d 0 n
  let scan := fun j p => collected (HonestSizeSchedule.missing f d)+11*(pairs d-j)+7*(HonestSizeSchedule.missing f d-p)
  let flush := fun n j => 20+groupCost n (j+1)
  match v.phase with
  | .enter => 19+lv f 9
  | .level => 14+scan 0 0
  | .scan j p => scan j p
  | .scanGuard k p => 1+scan k p
  | .collected n => collected n
  | .emit n j => low n+emitE d j n
  | .emitGuard n k => 1+low n+emitE d k n
  | .lowDone n => low n
  | .group n j => groupCost n j
  | .inner n j r => flush n j+19*r
  | .digitGuard n j r => 1+flush n j+19*r
  | .flush n j => flush n j
  | .groupGuard n k => 1+groupCost n k
  | .finish => endCost
  | .returned => 0

private theorem level_eq (f : Nat→Bool) (d : Nat) (pos : 0<d) : tpot f ⟨d,.level⟩ = lv f d := by
  cases d with
  | zero => contradiction
  | succ d => simp only [tpot,lv,pairs,Nat.add_sub_cancel,Nat.sub_zero]; split <;> omega

private theorem fee_pos (p : Phase) (live : p ≠ .returned) : 1 ≤ fee p := by
  cases p <;> first | contradiction | (simp only [fee]; omega)

/-- Every modelled transition pays its segment price from the occupancy-aware
potential, provided the scan counter agrees with the flags. -/
theorem decreases (f : Nat→Bool) (v w : Node) (legalV : legal v) (counts : rightCount f v.depth v.phase)
    (notScan : ∀ j p, v.phase ≠ .scan j p) (notEmit9 : ∀ n j, v.depth=9 → v.phase ≠ .emit n j)
    (notSkip : v.phase ≠ .collected 0)
    (edge : w ∈ next v.depth v.phase) : fee v.phase + tpot f w ≤ tpot f v := by
  rcases v with ⟨d,phase⟩
  cases phase <;> simp only [next,List.mem_cons,List.not_mem_nil,or_false] at edge
  case scan j p => exact absurd rfl (notScan j p)
  case collected n =>
    have hn : n ≠ 0 := fun h => notSkip (h ▸ rfl)
    obtain rfl := edge
    simp only [legal,allowed,reduceCtorEq,ite_false] at legalV
    simp only [hn,ite_false,fee,tpot,hdr,emitE]
    repeat' split
    all_goals omega
  case emit n j =>
    have hd : d ≠ 9 := fun h => notEmit9 n j h rfl
    obtain rfl := edge
    simp only [legal,allowed,reduceCtorEq,ite_false] at legalV
    simp only [fee,tpot,emitE,hd,ite_false]; omega
  all_goals try contradiction
  all_goals try (rcases edge with rfl|rfl)
  all_goals try (obtain rfl := edge)
  all_goals simp only [legal,allowed,reduceCtorEq,ite_false] at legalV
  all_goals simp only [rightCount] at counts
  case scanGuard k p =>
    by_cases more : k < pairs d
    · simp only [more,ite_true,fee,tpot]; omega
    · have kEq : k = pairs d := by omega
      subst counts; subst kEq
      simp only [more,ite_false,fee,tpot,HonestSizeSchedule.missing]
      by_cases z : prefixCount f d (pairs d) = 0 <;> simp only [z,ite_true,ite_false] <;> omega
  all_goals try split
  all_goals try rw [level_eq f (d-1) (by omega)]
  all_goals try rw [level_eq f 9 (by decide)]
  all_goals simp only [fee,tpot,hdr,emitE,Nat.sub_zero,groups,Nat.mul_zero,Nat.add_zero]
  all_goals repeat' split
  all_goals omega

abbrev cost (d m : Nat) : Nat := if m = 0 then 17 else 58 + 7*m + emitE d 0 m + hdr d m

theorem cost_low (d m : Nat) (lo : d < 8) : cost d m ≤ 17 + 108*m := by
  simp only [cost,emitE,hdr,lo,ite_true,show d ≠ 9 by omega,ite_false]; split <;> omega

theorem cost_eight (m : Nat) : cost 8 m ≤ 58 + 67*m + 103*((m+3)/4) := by
  simp only [cost,emitE,hdr,groups]; split_ifs <;> omega

theorem cost_nine (m : Nat) (le : m ≤ 128) : cost 9 m + 52*(128-m) ≤ 10010 := by
  have : ∀ k : Fin 129, cost 9 k.val + 52*(128-k.val) ≤ 10010 := by decide
  exact this ⟨m,by omega⟩

theorem lv_succ (f : Nat→Bool) (d : Nat) : lv f (d+1) = lv f d + 11*2^d + cost (d+1) (HonestSizeSchedule.missing f (d+1)) := rfl

/-- At most 128 flagged leaves bound the occupancy-aware entry potential. -/
theorem entry_bound (f : Nat→Bool) (few : HonestSizeSchedule.population f 9≤128) : tpot f ⟨9,.enter⟩ ≤ 27699 := by
  have c9 := levels_count f 9 (by decide) (by decide)
  have c8 := levels_count f 8 (by decide) (by decide)
  have c7 := levels_count f 7 (by decide) (by decide)
  have c6 := levels_count f 6 (by decide) (by decide)
  have c5 := levels_count f 5 (by decide) (by decide)
  have c4 := levels_count f 4 (by decide) (by decide)
  have c3 := levels_count f 3 (by decide) (by decide)
  have c2 := levels_count f 2 (by decide) (by decide)
  have c1 := levels_count f 1 (by decide) (by decide)
  have p0 : HonestSizeSchedule.population f 0≤1 := tally_le _ _
  have p1 : HonestSizeSchedule.population f 1≤2 := tally_le _ _
  have p2 : HonestSizeSchedule.population f 2≤4 := tally_le _ _
  have p3 : HonestSizeSchedule.population f 3≤8 := tally_le _ _
  have p4 : HonestSizeSchedule.population f 4≤16 := tally_le _ _
  have p5 : HonestSizeSchedule.population f 5≤32 := tally_le _ _
  have p6 : HonestSizeSchedule.population f 6≤64 := tally_le _ _
  have p7 : HonestSizeSchedule.population f 7≤128 := tally_le _ _
  simp only [Nat.reduceSub] at c9 c8 c7 c6 c5 c4 c3 c2 c1
  have e : tpot f ⟨9,.enter⟩ = 19 + 5621 + cost 1 (HonestSizeSchedule.missing f 1) + cost 2 (HonestSizeSchedule.missing f 2) +
      cost 3 (HonestSizeSchedule.missing f 3) + cost 4 (HonestSizeSchedule.missing f 4) + cost 5 (HonestSizeSchedule.missing f 5) +
      cost 6 (HonestSizeSchedule.missing f 6) + cost 7 (HonestSizeSchedule.missing f 7) + cost 8 (HonestSizeSchedule.missing f 8) +
      cost 9 (HonestSizeSchedule.missing f 9) := by
    have l0 : lv f 0 = 0 := rfl
    have l1 := lv_succ f 0
    have l2 := lv_succ f 1
    have l3 := lv_succ f 2
    have l4 := lv_succ f 3
    have l5 := lv_succ f 4
    have l6 := lv_succ f 5
    have l7 := lv_succ f 6
    have l8 := lv_succ f 7
    have l9 := lv_succ f 8
    simp only [Nat.reduceAdd] at l1 l2 l3 l4 l5 l6 l7 l8 l9
    show 19 + lv f 9 = _
    omega
  rw [e]
  have k1 := cost_low 1 (HonestSizeSchedule.missing f 1) (by decide)
  have k2 := cost_low 2 (HonestSizeSchedule.missing f 2) (by decide)
  have k3 := cost_low 3 (HonestSizeSchedule.missing f 3) (by decide)
  have k4 := cost_low 4 (HonestSizeSchedule.missing f 4) (by decide)
  have k5 := cost_low 5 (HonestSizeSchedule.missing f 5) (by decide)
  have k6 := cost_low 6 (HonestSizeSchedule.missing f 6) (by decide)
  have k7 := cost_low 7 (HonestSizeSchedule.missing f 7) (by decide)
  have k8 := cost_eight (HonestSizeSchedule.missing f 8)
  have k9 := cost_nine (HonestSizeSchedule.missing f 9) (by omega)
  generalize cost 1 (HonestSizeSchedule.missing f 1) = a1 at *
  generalize cost 2 (HonestSizeSchedule.missing f 2) = a2 at *
  generalize cost 3 (HonestSizeSchedule.missing f 3) = a3 at *
  generalize cost 4 (HonestSizeSchedule.missing f 4) = a4 at *
  generalize cost 5 (HonestSizeSchedule.missing f 5) = a5 at *
  generalize cost 6 (HonestSizeSchedule.missing f 6) = a6 at *
  generalize cost 7 (HonestSizeSchedule.missing f 7) = a7 at *
  generalize cost 8 (HonestSizeSchedule.missing f 8) = a8 at *
  generalize cost 9 (HonestSizeSchedule.missing f 9) = a9 at *
  generalize HonestSizeSchedule.population f 0 = q0 at *
  generalize HonestSizeSchedule.population f 1 = q1 at *
  generalize HonestSizeSchedule.population f 2 = q2 at *
  generalize HonestSizeSchedule.population f 3 = q3 at *
  generalize HonestSizeSchedule.population f 4 = q4 at *
  generalize HonestSizeSchedule.population f 5 = q5 at *
  generalize HonestSizeSchedule.population f 6 = q6 at *
  generalize HonestSizeSchedule.population f 7 = q7 at *
  generalize HonestSizeSchedule.population f 8 = q8 at *
  generalize HonestSizeSchedule.population f 9 = q9 at *
  generalize HonestSizeSchedule.missing f 1 = m1 at *
  generalize HonestSizeSchedule.missing f 2 = m2 at *
  generalize HonestSizeSchedule.missing f 3 = m3 at *
  generalize HonestSizeSchedule.missing f 4 = m4 at *
  generalize HonestSizeSchedule.missing f 5 = m5 at *
  generalize HonestSizeSchedule.missing f 6 = m6 at *
  generalize HonestSizeSchedule.missing f 7 = m7 at *
  generalize HonestSizeSchedule.missing f 8 = m8 at *
  generalize HonestSizeSchedule.missing f 9 = m9 at *
  have total : m1+m2+m3+m4+m5+m6+m7+m8 ≤ 128 := by
    clear k1 k2 k3 k4 k5 k6 k7 k8 k9 e a1 a2 a3 a4 a5 a6 a7 a8 a9; omega
  have wsum : m9+m8+2*m7+4*m6+8*m5+16*m4+32*m3+64*m2+128*m1 ≤ 256 := by
    clear k1 k2 k3 k4 k5 k6 k7 k8 k9 e a1 a2 a3 a4 a5 a6 a7 a8 a9; omega
  have g8 : (m8+3)/4 ≤ 32 := by omega
  have d9 : m9 ≤ 128 := by omega
  clear c9 c8 c7 c6 c5 c4 c3 c2 c1 p0 p1 p2 p3 p4 p5 p6 p7 few
  omega

/-- At depth 9, up to the end of its emission loop, the bit cursor is exact. -/
def Early9 (v : Node) (s : MachineState) : Prop :=
  v.depth=9 → match v.phase with
  | .enter => s.getReg .x7=W (HonestEmitCost.cursor9 0)
  | .level | .scan .. | .scanGuard .. | .collected .. =>
      s.getReg .x7=W (HonestEmitCost.cursor9 0) ∧ s.getReg .x28=W 65
  | .emit _ j | .emitGuard _ j => s.getReg .x7=W (HonestEmitCost.cursor9 j) ∧ s.getReg .x28=W 65
  | _ => True

structure Invariant (f : Nat→Bool) (v : Node) (s : MachineState) : Prop where
  infra : Extra v s
  operands : HonestSizeCursor.detail v.depth v.phase s
  rows : At f v s
  counts : rightCount f v.depth v.phase
  early : Early9 v s

theorem emitE9_step (j k : Nat) (lt : j < k) :
    emitE 9 j k = (if j%2=0 then 34 else 56) + emitE 9 (j+1) k := by
  simp only [emitE,ite_true]; split <;> omega

private theorem keep_pair {idx fee : Nat} (mem : (idx,fee) ∈ HonestEmitCost.framed) {s t : MachineState}
    (pc : s.pc=addr idx) (path : Path true s t) {a : Nat} {b : Nat}
    (x7 : s.getReg .x7=W a) (x28 : s.getReg .x28=W b) : t.getReg .x7=W a ∧ t.getReg .x28=W b := by
  obtain ⟨k7,k28⟩ := HonestEmitCost.keeps idx fee mem s t true pc path
  exact ⟨k7.trans x7,k28.trans x28⟩

/-- The exact depth-9 cursor survives every transition other than an emission step. -/
theorem early_next {v w' : Node} {s t : MachineState} (valid : legal v) (ended : v.phase ≠ .returned)
    (known : Matches v s) (early : Early9 v s) (path : Path true s t)
    (edge : w' ∈ next v.depth v.phase) (notEmit9 : ∀ n j, v.depth=9 → v.phase ≠ .emit n j) : Early9 w' t := by
  rcases v with ⟨d,ph⟩
  have depth := (show 0<d ∧ d≤9 by simpa only [legal,ended,ite_false] using valid.1)
  cases ph <;> simp only [next,List.mem_cons,List.not_mem_nil,or_false] at edge
  case emit k j =>
    subst edge; intro hd; exact absurd rfl (notEmit9 k j hd)
  case enter =>
    subst edge; intro _
    have hd : d=9 := by simpa only [legal,allowed] using valid.2
    subst hd
    exact HonestEmitCost.enter_cursor s t true known.atPc (early rfl) path
  case level =>
    subst edge; intro hd; subst hd
    obtain ⟨a,b⟩ := early rfl
    exact keep_pair (idx := 1451) (fee := 14) (by decide) known.atPc path a b
  case scan j p =>
    intro hd
    have hd' : d=9 := by rcases edge with rfl | rfl <;> exact hd
    subst hd'
    obtain ⟨a,b⟩ := early rfl
    have kept := keep_pair (idx := 1470) (fee := 17) (by decide) known.atPc path a b
    rcases edge with rfl | rfl <;> exact kept
  case scanGuard k p =>
    subst edge; intro hd; simp only at hd; subst hd
    obtain ⟨a,b⟩ := early rfl
    have kept := keep_pair (idx := 1469) (fee := 1) (by decide) known.atPc path a b
    by_cases more : k < pairs 9 <;> simp only [more,ite_true,ite_false] <;> exact kept
  case collected k =>
    subst edge; intro hd; simp only at hd; subst hd
    obtain ⟨a,b⟩ := early rfl
    have kept := keep_pair (idx := 1483) (fee := 26) (by decide) known.atPc path a b
    by_cases z : k=0 <;> simp only [z,ite_true,ite_false]
    · exact kept
  case emitGuard k j =>
    subst edge; intro hd; simp only at hd; subst hd
    obtain ⟨a,b⟩ := early rfl
    have kept := keep_pair (idx := 1511) (fee := 1) (by decide) known.atPc path a b
    by_cases z : j=k <;> simp only [z,ite_true,ite_false]
    · exact kept
  case finish =>
    subst edge; intro hd
    by_cases one : d=1 <;> simp only [one,ite_true,ite_false] at hd <;> omega
  all_goals (subst edge; intro _; (try split_ifs) <;> exact True.intro)

/-- Strong induction on the occupancy-aware potential, closing with the real epilogue. -/
theorem entire (f : Nat→Bool) (v : Node) (ok : legal v) (s : MachineState)
    (known : Matches v s) (inv : Invariant f v s) :
    Budget s true (tpot f v + 23) := by
  suffices h : ∀ n (v : Node), tpot f v=n → legal v → ∀ s, Matches v s → Invariant f v s →
      Budget s true (n+23) from h _ v rfl ok s known inv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v size valid s known inv
    by_cases ended : v.phase=.returned
    · have pcEnd : s.pc=addr 1641 := by simpa only [ended,pc] using known.atPc
      have saved := inv.infra.frozen 68719476328 (by decide +kernel)
      change Contains (HonestRecordMemory.constant 4176) (s.getMem 68719476328) at saved
      have ret : s.getMem 68719476328=4176 := BitVec.eq_of_toNat_eq (Nat.le_antisymm saved.2 saved.1)
      exact HonestCapPrices.mono (by omega)
        (HonestBudget.epilogue s pcEnd inv.infra.stack ret ((Nat.le_add_right _ _).trans inv.infra.cursor))
    · have step : ∀ t w', HonestCuts.Reaches (Artifact.submission.image .opening) true HonestCapStages.stops s t →
          w' ∈ next v.depth v.phase → Matches w' t → tpot f w' < n → Early9 w' t →
          Budget t true (tpot f w'+23) ∧ rightCount f w'.depth w'.phase := by
        intro t w' path edge' matched lt early'
        obtain ⟨ok',_,_⟩ := HonestCapPlan.decreases v w' valid edge'
        obtain ⟨rows,counts⟩ := HonestSizeAdvance.maintained valid ended known inv.infra inv.operands
          inv.rows inv.counts path edge' matched
        exact ⟨ih (tpot f w') lt w' rfl ok' t matched
          ⟨maintained _ _ _ _ valid ended known inv.infra path edge' matched,
            HonestSizeCursor.maintained valid known inv.infra inv.operands ended path edge' matched,rows,counts,
            early'⟩,counts⟩
      by_cases isSkip : v.phase = .collected 0
      · obtain ⟨d,ph⟩ := v
        simp only at isSkip
        subst isSkip
        have lg := valid
        simp only [legal,allowed,reduceCtorEq,ite_false] at lg
        have x20 : s.getReg .x20 = W 0 := known.fields .x20 (W 0) (by simp [localFacts,scanFacts])
        have pc1483 : s.pc = addr 1483 := known.atPc
        have b := HonestEmitCost.skip_cost s true pc1483 x20 (tpot f ⟨d,.finish⟩+23) (by
          intro t path at1449
          obtain ⟨w',edge',matched⟩ := HonestCapExecution.advance ⟨d,.collected 0⟩ ended _ _ _ valid known path
          have e2 := edge'
          simp only [next,List.mem_cons,List.not_mem_nil,or_false,ite_true] at e2
          subst e2
          have lt : tpot f ⟨d,.finish⟩ < n := by
            subst size; simp only [tpot,ite_true]; omega
          exact (step t _ path edge' matched lt (fun _ => trivial)).1)
        refine HonestCapPrices.mono ?_ b
        subst size
        simp only [tpot,ite_true]; omega
      by_cases isEmit : v.depth=9 ∧ ∃ k j, v.phase = .emit k j
      · obtain ⟨hd,k,j,hv⟩ := isEmit
        obtain ⟨d,ph⟩ := v
        simp only at hd hv
        subst hd hv
        have lg := valid
        simp only [legal,allowed,reduceCtorEq,ite_false] at lg
        have p9 : pairs 9 = 256 := by decide
        have cur := inv.early rfl
        have x23 : s.getReg .x23 = W 32 := inv.operands
        have pc1512 : s.pc = addr 1512 := known.atPc
        let T := tpot f ⟨9,.emitGuard k (j+1)⟩+23
        have b := HonestEmitCost.emit_cost ⟨j,by omega⟩ s true pc1512 cur.1 x23 cur.2 T (by
          intro t path _ x7' x28'
          obtain ⟨w',edge',matched⟩ := HonestCapExecution.advance ⟨9,.emit k j⟩ ended _ _ _ valid known path
          have e2 := edge'
          simp only [next,List.mem_cons,List.not_mem_nil,or_false] at e2
          subst e2
          have lt : tpot f ⟨9,.emitGuard k (j+1)⟩ < n := by
            subst size; simp only [tpot]; rw [emitE9_step j k (by omega)]; split <;> omega
          exact (step t _ path edge' matched lt (fun _ => ⟨x7',x28'⟩)).1)
        refine HonestCapPrices.mono ?_ b
        subst size
        simp only [T,tpot,HonestEmitCost.emitBudget]
        rw [emitE9_step j k (by omega)]
        split <;> omega
      by_cases isScan : ∃ j p, v.phase = .scan j p
      · obtain ⟨j,p,hv⟩ := isScan
        obtain ⟨d,ph⟩ := v
        simp only at hv
        subst hv
        have lg := valid
        simp only [legal,allowed,reduceCtorEq,ite_false] at lg
        have few : pairs d ≤ 256 := by
          unfold pairs
          exact (Nat.pow_le_pow_right (by decide) (by omega : d-1 ≤ 8)).trans (by decide)
        have counter : s.getReg .x20 = W p := known.fields .x20 (W p) (by simp [localFacts,scanFacts])
        have prior : p = HonestSizeSchedule.prefixCount f d j := inv.counts
        have pc1470 : s.pc = addr 1470 := known.atPc
        have neq : W p ≠ W (p+1) := by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at this
          omega
        let T0 := tpot f ⟨d,.scanGuard (j+1) p⟩+23
        have b := HonestScanCost.scan_cost ⟨p,by omega⟩ s true pc1470 counter T0 (T0-7) (by omega)
          (by
            intro t path flat
            obtain ⟨w',edge',matched⟩ := HonestCapExecution.advance ⟨d,.scan j p⟩ ended _ _ _ valid known path
            simp only [next,List.mem_cons,List.not_mem_nil,or_false] at edge'
            rcases edge' with rfl | rfl
            · have lt : tpot f ⟨d,.scanGuard (j+1) p⟩ < n := by
                subst size; simp only [tpot]; omega
              exact (step t _ path (by simp [next]) matched lt
                (early_next valid ended known inv.early path (by simp [next]) (by simp))).1
            · have up : t.getReg .x20 = W (p+1) := matched.fields .x20 _ (by simp [localFacts,scanFacts])
              exact absurd (flat.symm.trans up) neq)
          (by
            intro t path up
            obtain ⟨w',edge',matched⟩ := HonestCapExecution.advance ⟨d,.scan j p⟩ ended _ _ _ valid known path
            simp only [next,List.mem_cons,List.not_mem_nil,or_false] at edge'
            rcases edge' with rfl | rfl
            · have flat : t.getReg .x20 = W p := matched.fields .x20 _ (by simp [localFacts,scanFacts])
              exact absurd (flat.symm.trans up) neq
            · have lt : tpot f ⟨d,.scanGuard (j+1) (p+1)⟩ < n := by
                subst size; simp only [tpot]; omega
              obtain ⟨bud,cnt⟩ := step t _ path (by simp [next]) matched lt
                (early_next valid ended known inv.early path (by simp [next]) (by simp))
              have cnt' : p+1 = HonestSizeSchedule.prefixCount f d (j+1) := cnt
              have mono : HonestSizeSchedule.prefixCount f d (j+1) ≤ HonestSizeSchedule.missing f d :=
                tally_mono _ (by omega)
              exact HonestCapPrices.mono (by simp only [T0,tpot]; omega) bud)
        exact HonestCapPrices.mono (by subst size; simp only [T0,tpot]; omega) b
      · have notScan : ∀ j p, v.phase ≠ .scan j p := fun j p h => isScan ⟨j,p,h⟩
        have notEmit9 : ∀ k j, v.depth=9 → v.phase ≠ .emit k j := fun k j h e => isEmit ⟨h,k,j,e⟩
        have notSkip : v.phase ≠ .collected 0 := fun e => isSkip e
        obtain ⟨w,edge⟩ : ∃ w, w ∈ next v.depth v.phase := by
          obtain ⟨d,p⟩ := v
          cases p <;> first | contradiction | exact ⟨_,List.mem_cons_self⟩
        have paidLe := decreases f v w valid inv.counts notScan notEmit9 notSkip edge
        have feeOne := fee_pos v.phase ended
        have bound := HonestCapPrices.segment (pc v.phase) (fee v.phase) (registered _ ended) s true known.atPc
            (n-fee v.phase+23) (by
          intro t path
          obtain ⟨w',edge',matched⟩ := HonestCapExecution.advance v ended _ _ _ valid known path
          have price := decreases f v w' valid inv.counts notScan notEmit9 notSkip edge'
          have next := (step t w' path edge' matched (by omega)
            (early_next valid ended known inv.early path edge' notEmit9)).1
          exact HonestCapPrices.mono (by omega) next)
        exact HonestCapPrices.mono (by omega) bound

private theorem constant_eq {v : Word} {n : Nat} (value : Contains (HonestRecordMemory.constant n) v) :
    v=BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (Nat.le_antisymm value.2 value.1)

/-- From the real cap entry with at most 128 flagged leaves, the cap and its
epilogue cost at most 27,722 cycles. -/
theorem run (s : MachineState) (pc0 : s.pc=addr 1429) (ready : Holds context (HonestRecordShapes.capStart 128) s)
    (f : Nat→Bool) (marks : HonestFlagState.Initial f s) (few : HonestSizeSchedule.population f 9≤128) :
    Budget s true 27722 := by
  let start : Node := ⟨9,.enter⟩
  have ok : legal start := by simp [start,legal,allowed]
  have reg := ready.1
  have size := constant_eq (reg .x7 (HonestRecordMemory.constant (3633*128)) (by decide))
  have stack := constant_eq (reg .x2 _ List.mem_cons_self)
  have fp := constant_eq (reg .x8 _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have know : Matches start s := ⟨pc0,fp,holds_nil _⟩
  have ext : Extra start s := ⟨stack,ready.2.2,(by rw [size]; exact HonestCapGrowth.opening_max),
    (by intro h; exact False.elim (h rfl)),trivial⟩
  have b := entire f start ok s know ⟨ext,trivial,HonestSizeRows.init marks,trivial,fun _ => size⟩
  change Budget s true (tpot f ⟨9,.enter⟩ + 23) at b
  exact HonestCapPrices.mono (by have := entry_bound f few; omega) b

end CommitGolfCandidate.Reconstruction.HonestCapTight
