import CommitGolfCandidate.C18.Joint

/-! Prices of predictable tests on a first exposure. A known row, even
one first learned by the opposite query direction, cannot pay twice. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent OracleSpec OracleComp.DeferredSampling GradedParent.C2.T.Rows
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2100
noncomputable section

structure Past (s : Tables) (h : Log) : Prop where
  count : s.p.entries.length ≤ h.length
  comp : ∀ k v, s.c k = some v → PublicRow.compression k v ∈ h.map MarkedRow.erase
  perm : ∀ z ∈ s.p.entries, PublicRow.permutation z.1 z.2 ∈ h.map MarkedRow.erase

theorem past0 : Past initial [] := by
  constructor
  · exact le_rfl
  · intro k v a; change none = some v at a; cases a
  · intro z a; cases a

theorem Past.weaken {s : Tables} {h : Log} (old : Past s h) (r : MarkedRow) :
    Past s (h ++ [r]) := by
  refine ⟨old.count.trans (by simp),?_,?_⟩
  · intro k v a; rw [List.map_append]; exact List.mem_append_left _ (old.comp k v a)
  · intro z a; rw [List.map_append]; exact List.mem_append_left _ (old.perm z a)

theorem Past.permuted {s : Tables} {h : Log} (old : Past s h) (r : MarkedRow)
    (x y : Block) (p : Cache) (row : r.erase = .permutation x y)
    (grow : p.entries = s.p.entries ∨ p.entries = (x,y) :: s.p.entries) :
    Past ⟨s.c,p⟩ (h ++ [r]) := by
  have W := old.weaken r
  refine ⟨?_,W.comp,?_⟩
  · change p.entries.length ≤ _
    rcases grow with e|e
    · rw [e]; exact W.count
    · simpa [e] using Nat.succ_le_succ old.count
  · intro z a
    change z ∈ p.entries at a
    rcases grow with e|e
    · rw [e] at a; exact W.perm _ a
    · rw [e] at a
      rcases List.mem_cons.mp a with rfl|a
      · simp [row]
      · exact W.perm _ a

theorem Past.advance {s : Tables} {h : Log} (old : Past s h) (q : PublicSpec.Domain)
    (z : PublicSpec.Range q × Tables) (reach : z ∈ support (s.step q)) :
    Past z.2 (h ++ [emitRow q z.1]) := by
  rcases q with k | x | y
  · simp only [Tables.step] at reach
    split at reach
    · simp only [support_pure,Set.mem_singleton_iff] at reach
      subst z
      exact old.weaken _
    · simp only [support_map,Set.mem_image] at reach
      obtain ⟨v,_,rfl⟩ := reach
      have W := old.weaken (.compression k v 0)
      refine ⟨W.count,?_,W.perm⟩
      intro t u a
      change (s.c.cacheQuery k v) t = some u at a
      by_cases e : t = k
      · subst t; rw [QueryCache.cacheQuery_self] at a; cases a
        simp [emitRow,MarkedRow.erase]
      · rw [QueryCache.cacheQuery_of_ne _ _ e] at a; exact W.comp _ _ a
  · simp only [Tables.step,support_map,Set.mem_image] at reach
    obtain ⟨z,mem,rfl⟩ := reach
    refine old.permuted _ x z.1 z.2 rfl ?_
    unfold PermutationCache.forward at mem
    split at mem
    · obtain ⟨a,_,e⟩ := (mem_support_bind_iff _ _ _).mp mem
      simp only [support_pure,Set.mem_singleton_iff] at e
      subst z; exact Or.inr rfl
    · simp only [support_pure,Set.mem_singleton_iff] at mem
      subst z; exact Or.inl rfl
  · simp only [Tables.step,support_map,Set.mem_image] at reach
    obtain ⟨z,mem,rfl⟩ := reach
    refine old.permuted _ z.1 y z.2 rfl ?_
    unfold PermutationCache.inverse at mem
    split at mem
    · obtain ⟨a,_,e⟩ := (mem_support_bind_iff _ _ _).mp mem
      simp only [support_pure,Set.mem_singleton_iff] at e
      subst z; exact Or.inr rfl
    · simp only [support_pure,Set.mem_singleton_iff] at mem
      subst z; exact Or.inl rfl

def rate (d : Nat) : ENNReal := ENNReal.ofReal (1 / 2^d)

theorem rate_add (a b : Nat) : rate a * rate b = rate (a+b) := by
  unfold rate
  rw [← ENNReal.ofReal_mul (by positivity), pow_add,one_div,one_div,one_div,mul_inv_rev,mul_comm]

@[simp] theorem rate_zero : rate 0 = 1 := by simp [rate]

theorem price_div {w d r : Nat} (hw : w = d + r) :
    ((2^r : Nat) : ENNReal) / ((2^w : Nat) : ENNReal) = rate d := by
  rw [rate, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_pow (by positivity)]
  simp only [Nat.cast_pow,Nat.cast_ofNat,ENNReal.ofReal_ofNat]
  rw [hw,pow_add]
  simpa only [one_mul] using ENNReal.mul_div_mul_right (c := (2 : ENNReal)^r)
    1 (2 ^ d) (by positivity) (by finiteness)

theorem perm_price {r d : Nat} (sum : 1599 = d+r) (s : Tables)
    (hs : s.p.entries.length ≤ 2^121) :
    ((2^r : Nat) : ENNReal) / (Fintype.card Block - s.p.entries.length : Nat) ≤ rate d := by
  have total : Fintype.card Block = 2^1600 := Fintype.card_bitVec 1600
  have h : 2^1599 ≤ Fintype.card Block - s.p.entries.length := by rw [total]; omega
  exact (ENNReal.div_le_div le_rfl (Nat.cast_le.mpr h)).trans_eq (price_div sum)

theorem event_size {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (n : Nat)
    (bound : (Finset.univ.filter P).card ≤ n) :
    {a | P a}.encard ≤ (n : ℕ∞) := by
  have ext : {a | P a} = (↑(Finset.univ.filter P) : Set α) := by ext; simp
  rw [ext,Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast bound

def Trial (P : Log → MarkedRow → Prop) (h : Log) (r : MarkedRow) : Prop :=
  r.erase ∉ h.map MarkedRow.erase ∧ P h r

structure Probe where
  bits : Nat
  test : Log → MarkedRow → Prop
  price : ∀ (s : Tables) (h : Log), Past s h → h.length ≤ 2^121 → ∀ q : PublicSpec.Domain,
    Pr{let z ← s.step q}[Trial test h (emitRow q z.1)] ≤ rate bits

def isC (P : Log → BitVec 256 → Prop) (h : Log) : MarkedRow → Prop
  | .compression _ v _ => P h v
  | _ => False

def isF (P : Log → Block → Block → Prop) (h : Log) : MarkedRow → Prop
  | .forward x y => P h x y
  | _ => False

def isI (P : Log → Block → Prop) (h : Log) : MarkedRow → Prop
  | .inverse x _ => P h x
  | _ => False

def probeC (d r : Nat) (sum : 256 = d+r)
    (P : Log → BitVec 256 → Prop) [∀ h, DecidablePred (P h)]
    (bound : ∀ h, (Finset.univ.filter (P h)).card ≤ 2^r) : Probe where
  bits := d
  test := isC P
  price := by
    intro s h past _ q
    rcases q with k|x|y
    · simp only [Tables.step]
      split
      · rename_i v a
        refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le.trans zero_le
        intro z mem hit
        simp only [support_pure,Set.mem_singleton_iff] at mem
        subst z
        exact hit.1 (past.comp k v a)
      · rw [prEvent_map]
        refine (prEvent_mono _ _ (P h) (fun _ hit => hit.2)).trans ?_
        change Pr{let x ← $ᵗ BitVec 256}[P h x] ≤ rate d
        rw [SampleableType.prEvent_uniformSample]
        have total : Fintype.card (BitVec 256) = 2^256 := Fintype.card_bitVec 256
        rw [total]
        exact (ENNReal.div_le_div (Nat.cast_le.mpr (bound h)) le_rfl).trans_eq (price_div sum)
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ hit => hit.2)).le.trans zero_le
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ hit => hit.2)).le.trans zero_le

def probeF (d r : Nat) (sum : 1599 = d+r)
    (P : Log → Block → Block → Prop) [∀ h x, DecidablePred (P h x)]
    (bound : ∀ h x, (Finset.univ.filter (P h x)).card ≤ 2^r) : Probe where
  bits := d
  test := isF P
  price := by
    intro s h past room q
    rcases q with k|x|y
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ hit => hit.2)).le.trans zero_le
    · simp only [Tables.step, prEvent_map]
      unfold PermutationCache.forward
      split
      · rename_i fresh
        rw [bind_pure_comp,prEvent_map]
        refine (prEvent_mono _ _ (fun a => a.val ∈ {w | P h x w}) (fun _ hit => hit.2)).trans ?_
        exact (forward_fresh_event_le _ _ fresh _ _ (event_size _ _ (bound h x))).trans
          (perm_price sum s (past.count.trans room))
      · rename_i old
        refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le.trans zero_le
        intro z mem hit
        simp only [support_pure,Set.mem_singleton_iff] at mem
        subst z
        apply old
        intro e he eq
        apply hit.1
        have a := past.perm e he
        have b := s.p.example.property e he
        rw [eq,← b,eq] at a
        exact a
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ hit => hit.2)).le.trans zero_le

def probeI (d r : Nat) (sum : 1599 = d+r)
    (P : Log → Block → Prop) [∀ h, DecidablePred (P h)]
    (bound : ∀ h, (Finset.univ.filter (P h)).card ≤ 2^r) : Probe where
  bits := d
  test := isI P
  price := by
    intro s h past room q
    rcases q with k|x|y
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ hit => hit.2)).le.trans zero_le
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ hit => hit.2)).le.trans zero_le
    · simp only [Tables.step, prEvent_map]
      unfold PermutationCache.inverse
      split
      · rename_i fresh
        rw [bind_pure_comp,prEvent_map]
        refine (prEvent_mono _ _ (fun a => a.val ∈ {w | P h w}) (fun _ hit => hit.2)).trans ?_
        exact (inverse_fresh_event_le _ _ fresh _ _ (event_size _ _ (bound h))).trans
          (perm_price sum s (past.count.trans room))
      · rename_i old
        refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le.trans zero_le
        intro z mem hit
        simp only [support_pure,Set.mem_singleton_iff] at mem
        subst z
        apply old
        intro e he eq
        apply hit.1
        have a := past.perm e he
        have b := congrArg s.p.example.val.inverse (s.p.example.property e he)
        rw [s.p.example.val.leftInverse,eq] at b
        rw [eq,b] at a
        exact a

end
end GradedTwoPermutation.Sampling.C18
