import CommitGolfCandidate.C18.Masking

/-! # P93 — stochastic bound of the permutation-cap binding event

A cap node is the first 256 bits (`capTop`) of a permutation reply. The extraction argument for a
6/5/5 permutation cap produces, when two accepting paths differ inside the cap, two permutation rows
with distinct *valid* cap windows whose replies agree on `capTop` (`CapCollision`). On the marked log,
the later of the two first exposures is either

* a forward query whose fresh reply agrees on 256 bits with an earlier reply (`CapFwd`), priced by
  `probeF` at `2^1344 / 2^1599 = 2^-255` per ordered index pair: `T^2 / 2^255`; or
* an inverse query whose fresh preimage is a valid cap window (`CapInv`), priced by `probeI`:
  with at most `2^1429` valid windows, `2^1429 / 2^1599 = 2^-170` per index: `T / 2^170`.

The valid-window predicate is a parameter here (only its size matters); `CapReplay.lean`
instantiates it with the image of the P93 window encoding. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent OracleSpec OracleComp.DeferredSampling GradedParent.C2.T.Rows
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2100
noncomputable section

/-- First 256 bits (bytes 0..31, little-endian) of a permutation reply. -/
def capTop (y : Block) : BitVec 256 := y.extractLsb' 0 256

theorem capTop_fibre (d : BitVec 256) :
    (Finset.univ.filter fun y : Block => capTop y = d).card ≤ 2^1344 := by
  refine by_tail _ (fun y : Block => hi 1344 256 y) ?_
  intro x y hx hy e
  exact split_inj (a := 1344) (b := 256) x y e (hx.trans hy.symm)

/-! ### Forward cap collisions -/

def CapFwdAt (a b : Nat) (l : Log) : Prop :=
  ∃ x y x' y', a < b ∧ First l (.permutation x y) a ∧ First l (.permutation x' y') b ∧
    l[b]? = some (.forward x' y') ∧ capTop y' = capTop y

def CapFwd (l : Log) : Prop := ∃ a b, CapFwdAt a b l

def fwdProbe (a : Nat) : Probe :=
  probeF 255 1344 rfl (fun h _ w => capTop w = capTop (outputAt h a)) (fun _ _ => capTop_fibre _)

theorem capFwd_price (f : Frame) (a b : Nat) : f.risk (CapFwdAt a b) ≤ rate 255 := by
  refine f.pay _ 255 [(b, fwdProbe a)] (by simp) rfl ?_
  rintro l ⟨x,y,x',y',lt,fa,fb,e,eq⟩
  refine hit_one (first_hit (r := .forward x' y') _ fb e ?_)
  change capTop y' = capTop (outputAt ((clean l).take b) a)
  rw [readY fa lt, eq]

theorem capFwd_bound : CostOf CapFwd (fun T => T^2/2^255) := by
  apply of_frames
  intro f
  let X (t : Fin f.T × Fin f.T) := CapFwdAt t.1 t.2
  refine (f.cover CapFwd X 255 ?_ (fun t => capFwd_price f _ _)).trans_eq ?_
  · rintro l ok ⟨a,b,x,y,x',y',lt,fa,fb,e,eq⟩
    exact ⟨(⟨a,first_lt ok fa⟩,⟨b,first_lt ok fb⟩),x,y,x',y',lt,fa,fb,e,eq⟩
  · simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    congr 1; ring

/-! ### Inverse queries landing on a valid window -/

def CapInvAt (Valid : Block → Prop) (b : Nat) (l : Log) : Prop :=
  ∃ x y, First l (.permutation x y) b ∧ l[b]? = some (.inverse x y) ∧ Valid x

def CapInv (Valid : Block → Prop) (l : Log) : Prop := ∃ b, CapInvAt Valid b l

def invProbe (Valid : Block → Prop) [DecidablePred Valid]
    (card : (Finset.univ.filter Valid).card ≤ 2^1429) : Probe :=
  probeI 170 1429 rfl (fun _ x => Valid x) (fun _ => card)

theorem capInv_price (Valid : Block → Prop) [DecidablePred Valid]
    (card : (Finset.univ.filter Valid).card ≤ 2^1429) (f : Frame) (b : Nat) :
    f.risk (CapInvAt Valid b) ≤ rate 170 := by
  refine f.pay _ 170 [(b, invProbe Valid card)] (by simp) rfl ?_
  rintro l ⟨x,y,fa,e,v⟩
  exact hit_one (first_hit (r := .inverse x y) _ fa e v)

theorem capInv_bound (Valid : Block → Prop) [DecidablePred Valid]
    (card : (Finset.univ.filter Valid).card ≤ 2^1429) :
    CostOf (CapInv Valid) (fun T => T/2^170) := by
  apply of_frames
  intro f
  let X (t : Fin f.T) := CapInvAt Valid t.1
  refine (f.cover (CapInv Valid) X 170 ?_ (fun t => capInv_price Valid card f _)).trans_eq ?_
  · rintro l ok ⟨b,x,y,fa,e,v⟩
    exact ⟨⟨b,first_lt ok fa⟩,x,y,fa,e,v⟩
  · simp only [Fintype.card_fin]

/-! ### Row-level event and its classification -/

def CapCollision (Valid : Block → Prop) (rs : List PublicRow) : Prop :=
  ∃ x y x' y', PublicRow.permutation x y ∈ rs ∧ PublicRow.permutation x' y' ∈ rs ∧ x ≠ x' ∧
    Valid x ∧ Valid x' ∧ capTop y = capTop y'

theorem capCollision_mono (Valid : Block → Prop) {rs us : List PublicRow}
    (inc : ∀ v ∈ rs, v ∈ us) (h : CapCollision Valid rs) : CapCollision Valid us := by
  obtain ⟨x,y,x',y',m,m',ne,v,v',eq⟩ := h
  exact ⟨x,y,x',y',inc _ m,inc _ m',ne,v,v',eq⟩

theorem cap_classify (Valid : Block → Prop) (l : Log)
    (h : CapCollision Valid (l.map MarkedRow.erase)) : CapFwd l ∨ CapInv Valid l := by
  obtain ⟨x,y,x',y',m,m',ne,v,v',eq⟩ := h
  obtain ⟨a,fa⟩ := earliest m
  obtain ⟨b,fb⟩ := earliest m'
  have ab : a ≠ b := by
    rintro rfl
    have r := unique_at fa fb
    injection r with h1 h2
    exact ne h1
  rcases lt_or_gt_of_ne ab with lt | gt
  · rcases direction fb with d | d
    · exact Or.inl ⟨a,b,x,y,x',y',lt,fa,fb,d,eq.symm⟩
    · exact Or.inr ⟨b,x',y',fb,d,v'⟩
  · rcases direction fa with d | d
    · exact Or.inl ⟨b,a,x',y',x,y,gt,fb,fa,d,eq⟩
    · exact Or.inr ⟨a,x,y,fa,d,v⟩

/-- The cap charge actually proved (replaces the paper estimate `T^2/2^257 + 3T/2^172`). -/
noncomputable def capCost (T : ℝ) : ℝ := T^2/2^255 + T/2^170

def CapBound (Valid : Block → Prop) : Prop :=
  ∀ (program : OracleComp World Unit) (q calls : Nat),
    1 ≤ q → q ≤ 2^120 → calls ≤ q + 2^32 → PublicQueryBound (recordRows program) calls →
      Pr{let z ← (Oracle.sample >>= fun o => fixedOracleRun o (recordRows program))}[
        CapCollision Valid z.2] ≤ ENNReal.ofReal (capCost ((q : ℝ) + 2^32))

theorem cap_bound (Valid : Block → Prop) [DecidablePred Valid]
    (card : (Finset.univ.filter Valid).card ≤ 2^1429) : CapBound Valid := by
  intro prog q k pos small count bounded
  have plain : PublicQueryBound prog k := public_bound_of_record_rows bounded
  have e : (Oracle.sample >>= fun oracle => fixedOracleRun oracle (recordRows prog)) =
      (fun r : Unit × Log => (r.1,r.2.map MarkedRow.erase)) <$> law prog := by
    unfold law
    rw [map_bind]
    exact bind_congr fun oracle => (marked_rows_erase oracle prog).symm
  rw [e,prEvent_map]
  have sub : Pr{let z ← law prog}[CapCollision Valid (z.2.map MarkedRow.erase)] ≤
      Pr{let z ← law prog}[CapFwd z.2 ∨ CapInv Valid z.2] :=
    prEvent_mono _ _ _ fun z h => cap_classify Valid z.2 h
  refine sub.trans ((prEvent_or_le _ _ _).trans ?_)
  unfold capCost
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (capFwd_bound prog q k pos small count plain)
    (capInv_bound Valid card prog q k pos small count plain)

/-! ### Arithmetic: the cap fits the free share `4967/819200` -/

theorem cap_cost_budget (q : ℝ) (h : 1 ≤ q) (m : q ≤ 2^120) :
    capCost (q + 2^32) ≤ 4967/819200 * (q/2^120) := by
  have hq : 0 ≤ q := by linarith
  have b : (q + 2^32)^2 ≤ 2^122*q := by
    nlinarith [mul_le_mul_of_nonneg_right m hq]
  have c : q + 2^32 ≤ 2^33*q := by linarith
  have h1 : (q + 2^32)^2 / 2^255 ≤ 2^122*q / 2^255 := div_le_div_of_nonneg_right b (by positivity)
  have h2 : (q + 2^32) / 2^170 ≤ (2^33*q) / 2^170 := div_le_div_of_nonneg_right c (by positivity)
  have e1 : (2:ℝ)^122*q / 2^255 = 1/2^133 * q := by field_simp
  have e2 : (2:ℝ)^33*q / 2^170 = 1/2^137 * q := by field_simp
  have e3 : 4967/819200 * (q/(2:ℝ)^120) = 4967/819200/2^120 * q := by ring
  rw [e1] at h1
  rw [e2] at h2
  unfold capCost
  rw [e3]
  have k : (1:ℝ)/2^133 + 1/2^137 ≤ 4967/819200/2^120 := by norm_num
  nlinarith [mul_le_mul_of_nonneg_right k hq]

theorem cap_total_share' (x : ℝ) :
    811033/819200 * x + 1/256 * x + 4967/819200 * x = x := by ring

end
end GradedTwoPermutation.Sampling.C18
