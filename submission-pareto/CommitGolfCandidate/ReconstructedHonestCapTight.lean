import CommitGolfCandidate.ReconstructedHonestSizeCap

/-!
# Occupancy-aware cap budget

`HonestCapPlan.potential` charges every level as if each of its `pairs d`
sibling slots were emitted.  The size proof already tracks, along every real
execution, that the number of emitted siblings at depth `d` is exactly
`HonestSizeSchedule.missing f d` for the heap flag function `f`.  Charging the emission and header
loops by that count instead, the whole nine-level cap costs at most 31,691
cycles once at most 128 leaves are flagged.
-/

namespace CommitGolfCandidate.Reconstruction.HonestCapTight
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 HonestCapPlan HonestCapState HonestCapInvariant
open HonestSizeSchedule HonestSizeRows HonestProtected HonestRanges HonestCapStages
open HonestCapPrices (Budget)
open HonestRecordMemory (context)
open CommitBlocks (addr)

set_option maxRecDepth 32768
attribute [local irreducible] ArtifactEncoding.decode

def hdr (d n : Nat) := if d<8 then 0 else 103*groups n

def lv (f : Nat→Bool) : Nat → Nat
  | 0 => 0
  | d+1 => lv f d + 58 + 18*2^d + 60*HonestSizeSchedule.missing f (d+1) + hdr (d+1) (HonestSizeSchedule.missing f (d+1))

def tpot (f : Nat→Bool) (v : Node) : Nat :=
  let d := v.depth
  let endCost := lv f (d-1)+2
  let groupCost := fun n j => endCost + 103*(groups n-j)
  let low := fun n => 16+endCost+hdr d n
  let collected := fun n => 26+low n + 60*n
  let scan := fun j => collected (HonestSizeSchedule.missing f d)+18*(pairs d-j)
  let flush := fun n j => 20+groupCost n (j+1)
  match v.phase with
  | .enter => 19+lv f 9
  | .level => 14+scan 0
  | .scan j _ => scan j
  | .scanGuard k _ => 1+scan k
  | .collected n => collected n
  | .emit n j => low n+60*(n-j)
  | .emitGuard n k => 1+low n+60*(n-k)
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
  | succ d => simp only [tpot,lv,pairs,Nat.add_sub_cancel,Nat.sub_zero]; omega

private theorem fee_pos (p : Phase) (live : p ≠ .returned) : 1 ≤ fee p := by
  cases p <;> first | contradiction | (simp only [fee]; omega)

/-- Every modelled transition pays its segment price from the occupancy-aware
potential, provided the scan counter agrees with the flags. -/
theorem decreases (f : Nat→Bool) (v w : Node) (legalV : legal v) (counts : rightCount f v.depth v.phase)
    (edge : w ∈ next v.depth v.phase) : fee v.phase + tpot f w ≤ tpot f v := by
  rcases v with ⟨d,phase⟩
  cases phase <;> simp only [next,List.mem_cons,List.not_mem_nil,or_false] at edge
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
      simp only [more,ite_false,fee,tpot,HonestSizeSchedule.missing]; omega
  all_goals try split
  all_goals try rw [level_eq f (d-1) (by omega)]
  all_goals try rw [level_eq f 9 (by decide)]
  all_goals simp only [fee,tpot,hdr,Nat.sub_zero,groups,Nat.mul_zero,Nat.add_zero]
  all_goals repeat' split
  all_goals omega

/-- At most 128 flagged leaves bound the occupancy-aware entry potential. -/
theorem entry_bound (f : Nat→Bool) (few : HonestSizeSchedule.population f 9≤128) : tpot f ⟨9,.enter⟩ ≤ 31691 := by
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
  simp only [tpot,lv,hdr,groups]
  simp only [Nat.reduceAdd,Nat.reduceLT,ite_true,ite_false]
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
  have total : m1+m2+m3+m4+m5+m6+m7+m8+m9 ≤ 256 := by omega
  have deep8 : m8 ≤ 128 := by omega
  have deep9 : m9 ≤ 128 := by omega
  clear c9 c8 c7 c6 c5 c4 c3 c2 c1 p0 p1 p2 p3 p4 p5 p6 p7 few
  omega

structure Invariant (f : Nat→Bool) (v : Node) (s : MachineState) : Prop where
  infra : Extra v s
  operands : HonestSizeCursor.detail v.depth v.phase s
  rows : At f v s
  counts : rightCount f v.depth v.phase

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
    · obtain ⟨w,edge⟩ : ∃ w, w ∈ next v.depth v.phase := by
        obtain ⟨d,p⟩ := v
        cases p <;> first | contradiction | exact ⟨_,List.mem_cons_self⟩
      have paidLe := decreases f v w valid inv.counts edge
      have feeOne := fee_pos v.phase ended
      have bound := HonestCapPrices.segment (pc v.phase) (fee v.phase) (registered _ ended) s true known.atPc
          (n-fee v.phase+23) (by
        intro t path
        obtain ⟨w',edge',matched⟩ := HonestCapExecution.advance v ended _ _ _ valid known path
        obtain ⟨ok',_,_⟩ := HonestCapPlan.decreases v w' valid edge'
        have price := decreases f v w' valid inv.counts edge'
        obtain ⟨rows,counts⟩ := HonestSizeAdvance.maintained valid ended known inv.infra inv.operands
          inv.rows inv.counts path edge' matched
        have next := ih (tpot f w') (by omega) w' rfl ok' t matched
          ⟨maintained _ _ _ _ valid ended known inv.infra path edge' matched,
            HonestSizeCursor.maintained valid known inv.infra inv.operands ended path edge' matched,rows,counts⟩
        exact HonestCapPrices.mono (by omega) next)
      exact HonestCapPrices.mono (by omega) bound

private theorem constant_eq {v : Word} {n : Nat} (value : Contains (HonestRecordMemory.constant n) v) :
    v=BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (Nat.le_antisymm value.2 value.1)

/-- From the real cap entry with at most 128 flagged leaves, the cap and its
epilogue cost at most 31,714 cycles. -/
theorem run (s : MachineState) (pc0 : s.pc=addr 1429) (ready : Holds context (HonestRecordShapes.capStart 128) s)
    (f : Nat→Bool) (marks : HonestFlagState.Initial f s) (few : HonestSizeSchedule.population f 9≤128) :
    Budget s true 31714 := by
  let start : Node := ⟨9,.enter⟩
  have ok : legal start := by simp [start,legal,allowed]
  have reg := ready.1
  have size := constant_eq (reg .x7 (HonestRecordMemory.constant (3633*128)) (by decide))
  have stack := constant_eq (reg .x2 _ List.mem_cons_self)
  have fp := constant_eq (reg .x8 _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have know : Matches start s := ⟨pc0,fp,holds_nil _⟩
  have ext : Extra start s := ⟨stack,ready.2.2,(by rw [size]; exact HonestCapGrowth.opening_max),
    (by intro h; exact False.elim (h rfl)),trivial⟩
  have b := entire f start ok s know ⟨ext,trivial,HonestSizeRows.init marks,trivial⟩
  change Budget s true (tpot f ⟨9,.enter⟩ + 23) at b
  exact HonestCapPrices.mono (by have := entry_bound f few; omega) b

end CommitGolfCandidate.Reconstruction.HonestCapTight
