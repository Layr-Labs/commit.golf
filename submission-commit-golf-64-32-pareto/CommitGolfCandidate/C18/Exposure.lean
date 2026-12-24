import CommitGolfCandidate.C18.Binding
import CommitGolfCandidate.GradedReference.S3LeafLayout

/-! C18 Win #2. Parity-aware fresh-answer target counting.
Because `offset` lies at `[1456..1472)` inside `rest x` for BOTH even and odd leaves,
`rest x = rest y` implies `oddSide x = oddSide y`, so every inverse/forward/bucket/late
fibre bound stays at its exact original exponent! -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf GradedParent GradedParent.Permutation
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2100

theorem join_parts (a b : Nat) (x : BitVec (a+b)) :
    hi a b x ++ lo a b x = x := BitVec.extractLsb'_append_extractLsb'

theorem by_tail {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    {w : Nat} (tail : α → BitVec w)
    (inj : ∀ x y, p x → p y → tail x = tail y → x = y) :
    (Finset.univ.filter p).card ≤ 2^w := by
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter p)
    (t := (Finset.univ : Finset (BitVec w))) tail (by intro a _; simp)
    (by
      intro x hx y hy e
      exact inj x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 e)
  rwa [Finset.card_univ,s3_card_bitvec] at h

def projP (x : Block) : BitVec 176 :=
  if oddSide x then x.extractLsb' 1472 128 ++ x.extractLsb' 1408 48
  else x.extractLsb' 0 176

def projV (x : Block) : BitVec 240 :=
  if oddSide x then x.extractLsb' 1152 240
  else x.extractLsb' 1216 240

def rest (x : Block) : BitVec 1184 :=
  x.extractLsb' 1456 16 ++
    if oddSide x then x.extractLsb' 1392 16 ++ x.extractLsb' 0 1152
    else x.extractLsb' 1472 128 ++ (x.extractLsb' 192 1024 ++ x.extractLsb' 176 16)

theorem projections (c : Compression) (i : Index) (v : Words 32) (s : Salt120) :
    projP (input c i v s) = retainedB (!decide (c3pEven i)) (qDig c i v) ∧
    projV (input c i v s) = low240 (rDig c i v) := by
  by_cases he : c3pEven i
  · constructor
    · unfold projP; rw [oddSide_input, input_even_of he]
      simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, qDig, qInput]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_inputEven]
      simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_append, Nat.zero_add,
        show j < 1472 by omega, show j < 192 by omega, show j < 176 by omega, ↓reduceIte, c3pQ]
    · unfold projV; rw [oddSide_input, input_even_of he]
      simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, rDig, rInput]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_inputEven]
      simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_append,
        show 1216 + j < 1472 by omega, show ¬(1216 + j < 192) by omega,
        show ¬(1216 + j - 192 < 1024) by omega, show 1216 + j - 192 - 1024 < 240 by omega,
        ↓reduceIte, show 1216 + j - 192 - 1024 = j by omega, c3pR]
  · constructor
    · unfold projP; rw [oddSide_input, input_odd_of he]
      simp only [he, decide_false, Bool.not_false, ↓reduceIte, retainedB]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', getLsbD_inputOdd, hj, decide_true, Bool.true_and]
      by_cases h1 : j < 48
      · simp only [h1, ↓reduceIte, show ¬(1408 + j < 128) by omega,
          show ¬(1408 + j - 128 < 1280) by omega, show 1408 + j - 128 - 1280 < 48 by omega,
          show 1408 + j - 128 - 1280 = j by omega, Nat.zero_add, decide_true, Bool.true_and]
      · simp only [h1, ↓reduceIte, show j - 48 < 128 by omega, decide_true, Bool.true_and,
          show ¬(1472 + (j - 48) < 128) by omega,
          show ¬(1472 + (j - 48) - 128 < 1280) by omega,
          show ¬(1472 + (j - 48) - 128 - 1280 < 48) by omega,
          show ¬(1472 + (j - 48) - 128 - 1280 - 48 < 16) by omega,
          show 1472 + (j - 48) - 128 - 1280 - 48 - 16 = j - 48 by omega]
    · unfold projV; rw [oddSide_input, input_odd_of he]
      simp only [he, decide_false, Bool.not_false, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_inputOdd]
      simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_append,
        show ¬(1152 + j < 128) by omega, show 1152 + j - 128 < 1280 by omega,
        show ¬(1152 + j - 128 < 1024) by omega, show 1152 + j - 128 - 1024 < 240 by omega,
        ↓reduceIte, show 1152 + j - 128 - 1024 = j by omega]

theorem split_inj {a b : Nat} (x y : BitVec (a+b)) (e : hi a b x = hi a b y)
    (d : lo a b x = lo a b y) : x = y := by
  calc
    x = hi a b x ++ lo a b x := (join_parts a b x).symm
    _ = hi a b y ++ lo a b y := by rw [e,d]
    _ = y := join_parts _ _ _

theorem oddSide_of_rest {x y : Block} (r : rest x = rest y) : oddSide x = oddSide y := by
  have h16 : x.extractLsb' 1456 16 = y.extractLsb' 1456 16 := (sep r).1
  have := congrArg (fun u : BitVec 16 => u.getLsbD 3) h16
  simpa [oddSide, BitVec.getLsbD_extractLsb'] using this

theorem inverse_inj (x y : Block) (e : projP x = projP y) (v : projV x = projV y)
    (r : rest x = rest y) : x = y := by
  have ho : oddSide x = oddSide y := oddSide_of_rest r
  have h16 : x.extractLsb' 1456 16 = y.extractLsb' 1456 16 := (sep r).1
  have hbody := (sep r).2
  cases hb : oddSide x
  · have hby : oddSide y = false := ho.symm.trans hb
    simp only [projP, projV, hb, hby, Bool.false_eq_true, ↓reduceIte] at e v hbody
    obtain ⟨h1472, hmid⟩ := sep hbody
    obtain ⟨h192, h176⟩ := sep hmid
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hj' : j < 1600 := hj
    by_cases h1 : j < 176
    · simpa [BitVec.getLsbD_extractLsb', h1] using congrArg (fun u : BitVec 176 => u.getLsbD j) e
    · by_cases h2 : j < 192
      · simpa [BitVec.getLsbD_extractLsb', show j - 176 < 16 by omega, show 176 + (j - 176) = j by omega]
          using congrArg (fun u : BitVec 16 => u.getLsbD (j - 176)) h176
      · by_cases h3 : j < 1216
        · simpa [BitVec.getLsbD_extractLsb', show j - 192 < 1024 by omega, show 192 + (j - 192) = j by omega]
            using congrArg (fun u : BitVec 1024 => u.getLsbD (j - 192)) h192
        · by_cases h4 : j < 1456
          · simpa [BitVec.getLsbD_extractLsb', show j - 1216 < 240 by omega, show 1216 + (j - 1216) = j by omega]
              using congrArg (fun u : BitVec 240 => u.getLsbD (j - 1216)) v
          · by_cases h5 : j < 1472
            · simpa [BitVec.getLsbD_extractLsb', show j - 1456 < 16 by omega, show 1456 + (j - 1456) = j by omega]
                using congrArg (fun u : BitVec 16 => u.getLsbD (j - 1456)) h16
            · have := congrArg (fun u : BitVec 128 => u.getLsbD (j - 1472)) h1472
              simp only [BitVec.getLsbD_extractLsb', show j - 1472 < 128 by omega, decide_true, Bool.true_and,
                show 1472 + (j - 1472) = j by omega] at this
              exact this
  · have hby : oddSide y = true := ho.symm.trans hb
    simp only [projP, projV, hb, hby, ↓reduceIte] at e v hbody
    obtain ⟨h1472, h1408⟩ := sep e
    obtain ⟨h1392, h0⟩ := sep hbody
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hj' : j < 1600 := hj
    by_cases h1 : j < 1152
    · simpa [BitVec.getLsbD_extractLsb', h1] using congrArg (fun u : BitVec 1152 => u.getLsbD j) h0
    · by_cases h2 : j < 1392
      · simpa [BitVec.getLsbD_extractLsb', show j - 1152 < 240 by omega, show 1152 + (j - 1152) = j by omega]
          using congrArg (fun u : BitVec 240 => u.getLsbD (j - 1152)) v
      · by_cases h3 : j < 1408
        · simpa [BitVec.getLsbD_extractLsb', show j - 1392 < 16 by omega, show 1392 + (j - 1392) = j by omega]
            using congrArg (fun u : BitVec 16 => u.getLsbD (j - 1392)) h1392
        · by_cases h4 : j < 1456
          · simpa [BitVec.getLsbD_extractLsb', show j - 1408 < 48 by omega, show 1408 + (j - 1408) = j by omega]
              using congrArg (fun u : BitVec 48 => u.getLsbD (j - 1408)) h1408
          · by_cases h5 : j < 1472
            · simpa [BitVec.getLsbD_extractLsb', show j - 1456 < 16 by omega, show 1456 + (j - 1456) = j by omega]
                using congrArg (fun u : BitVec 16 => u.getLsbD (j - 1456)) h16
            · have := congrArg (fun u : BitVec 128 => u.getLsbD (j - 1472)) h1472
              simp only [BitVec.getLsbD_extractLsb', show j - 1472 < 128 by omega, decide_true, Bool.true_and,
                show 1472 + (j - 1472) = j by omega] at this
              exact this

theorem inverse_both (a : BitVec 176) (b : BitVec 240) :
    (Finset.univ.filter fun x : Block => projP x = a ∧ projV x = b).card ≤ 2^1184 := by
  refine by_tail _ rest ?_
  intro x y hx hy
  exact inverse_inj x y (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm)

theorem inverse_P (a : BitVec 176) :
    (Finset.univ.filter fun x : Block => projP x = a).card ≤ 2^1424 := by
  refine by_tail _ (fun x : Block => projV x ++ rest x) ?_
  intro x y hx hy e
  exact inverse_inj x y (hx.trans hy.symm) (sep e).1 (sep e).2

theorem inverse_V (b : BitVec 240) :
    (Finset.univ.filter fun x : Block => projV x = b).card ≤ 2^1360 := by
  refine by_tail _ (fun x : Block => projP x ++ rest x) ?_
  intro x y hx hy e
  exact inverse_inj x y (sep e).1 (hx.trans hy.symm) (sep e).2

theorem inverse_reused :
    (Finset.univ.filter fun x : Block => projP x = hi 176 64 (projV x)).card ≤ 2^1424 := by
  refine by_tail _ (fun x : Block => projV x ++ rest x) ?_
  intro x y hx hy e
  obtain ⟨v,r⟩ := sep e
  exact inverse_inj x y (hx.trans ((congrArg (hi 176 64) v).trans hy.symm)) v r

theorem inverse_reused_odd :
    (Finset.univ.filter fun x : Block =>
      projP x = (projV x).extractLsb' 64 128 ++ (projV x).extractLsb' 0 48).card ≤ 2^1424 := by
  refine by_tail _ (fun x : Block => projV x ++ rest x) ?_
  intro x y hx hy e
  obtain ⟨v,r⟩ := sep e
  exact inverse_inj x y (by rw [hx, v, hy]) v r

theorem bucket_fibre (b : Bool) (a : BitVec 176) :
    (Finset.univ.filter fun x : BitVec 256 => retainedB b x = a).card ≤ 2^80 := by
  cases b
  · refine by_tail _ (fun x : BitVec 256 => hi 16 240 x ++ feedB false x) ?_
    intro x y hx hy e
    obtain ⟨h,u⟩ := sep e
    exact split_inj (a := 16) (b := 240) _ _ h
      (split_inj (a := 176) (b := 64) _ _ (hx.trans hy.symm) u)
  · refine by_tail _ (fun x : BitVec 256 => x.extractLsb' 192 64 ++ x.extractLsb' 48 16) ?_
    intro x y hx hy e
    obtain ⟨h192, h48⟩ := sep e
    have hm := hx.trans hy.symm
    simp only [retainedB, ↓reduceIte] at hm
    obtain ⟨h64, h0⟩ := sep hm
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    by_cases h1 : j < 48
    · simpa [BitVec.getLsbD_extractLsb', h1] using congrArg (fun u : BitVec 48 => u.getLsbD j) h0
    · by_cases h2 : j < 64
      · simpa [BitVec.getLsbD_extractLsb', show j - 48 < 16 by omega, show 48 + (j - 48) = j by omega]
          using congrArg (fun u : BitVec 16 => u.getLsbD (j - 48)) h48
      · by_cases h3 : j < 192
        · simpa [BitVec.getLsbD_extractLsb', show j - 64 < 128 by omega, show 64 + (j - 64) = j by omega]
            using congrArg (fun u : BitVec 128 => u.getLsbD (j - 64)) h64
        · simpa [BitVec.getLsbD_extractLsb', show j - 192 < 64 by omega, show 192 + (j - 192) = j by omega]
            using congrArg (fun u : BitVec 64 => u.getLsbD (j - 192)) h192

theorem low_fibre (a : BitVec 240) :
    (Finset.univ.filter fun x : BitVec 256 => low240 x = a).card ≤ 2^16 := by
  refine by_tail _ (hi 16 240) ?_
  intro x y hx hy e
  exact split_inj _ _ e (hx.trans hy.symm)

def win (i : Index) (x : Block) := window i x
def unchanged (i : Index) (x : Block) := hi 192 64 (win i x)
def residual (i : Index) (x : Block) := (c3pSplit i x).2

theorem reply_inj (i : Index) (x y : Block) (d : win i x = win i y)
    (t : residual i x = residual i y) : x = y := by
  apply (c3pSplit i).injective
  have d' : c3pDigestWindow i x = c3pDigestWindow i y := by
    apply (winE i).injective
    rw [winE_apply, winE_apply]; exact d
  exact Prod.ext ((c3p_split_digest i x).trans (d'.trans (c3p_split_digest i y).symm)) t

theorem forward_fibre (i : Index) (d : BitVec 256) :
    (Finset.univ.filter fun x : Block => win i x = d).card ≤ 2^1344 := by
  refine by_tail _ (residual i) ?_
  intro x y hx hy
  exact reply_inj i x y (hx.trans hy.symm)

theorem partial_fibre (i : Index) (a : BitVec 192) :
    (Finset.univ.filter fun x : Block => unchanged i x = a).card ≤ 2^1408 := by
  refine by_tail _ (fun x => lo 192 64 (win i x) ++ residual i x) ?_
  intro x y hx hy e
  exact reply_inj i x y (split_inj (a := 192) (b := 64) _ _ (hx.trans hy.symm) (sep e).1) (sep e).2

theorem mask_unchanged (b : Bool) (x u : BitVec 256) : hi 192 64 (x ^^^ maskB b u) = hi 192 64 x := by
  unfold hi maskB
  rw [BitVec.extractLsb'_xor,BitVec.extractLsb'_append_eq_left]
  exact BitVec.xor_zero

theorem late_fibre (b : Bool) (p : BitVec 176) (x d : BitVec 256) :
    (Finset.univ.filter fun u : BitVec 256 => retainedB b u = p ∧ x ^^^ maskB b u = d).card ≤ 2^16 := by
  cases b
  · refine by_tail _ (hi 16 240) ?_
    intro a c ha hc e
    have h : maskB false a = maskB false c := (BitVec.xor_right_inj x).mp (ha.2.trans hc.2.symm)
    exact split_inj _ _ e
      (split_inj (a := 176) (b := 64) _ _ (ha.1.trans hc.1.symm) (sep h).2)
  · refine by_tail _ (fun u : BitVec 256 => u.extractLsb' 48 16) ?_
    intro a c ha hc e
    have h : maskB true a = maskB true c := (BitVec.xor_right_inj x).mp (ha.2.trans hc.2.symm)
    have hf : a.extractLsb' 192 64 = c.extractLsb' 192 64 := (sep h).2
    have hm := ha.1.trans hc.1.symm
    simp only [retainedB, ↓reduceIte] at hm
    obtain ⟨h64, h0⟩ := sep hm
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    by_cases h1 : j < 48
    · simpa [BitVec.getLsbD_extractLsb', h1] using congrArg (fun u : BitVec 48 => u.getLsbD j) h0
    · by_cases h2 : j < 64
      · simpa [BitVec.getLsbD_extractLsb', show j - 48 < 16 by omega, show 48 + (j - 48) = j by omega]
          using congrArg (fun u : BitVec 16 => u.getLsbD (j - 48)) e
      · by_cases h3 : j < 192
        · simpa [BitVec.getLsbD_extractLsb', show j - 64 < 128 by omega, show 64 + (j - 64) = j by omega]
            using congrArg (fun u : BitVec 128 => u.getLsbD (j - 64)) h64
        · simpa [BitVec.getLsbD_extractLsb', show j - 192 < 64 by omega, show 192 + (j - 192) = j by omega]
            using congrArg (fun u : BitVec 64 => u.getLsbD (j - 192)) hf

def Eligible (rs : List PublicRow) (x : Block) (u : BitVec 256) : Prop :=
  (∃ k, PublicRow.compression k u ∈ rs) ∧ retainedB (oddSide x) u = projP x ∧
  ∃ k v, PublicRow.compression k v ∈ rs ∧ low240 v = projV x

def PairEvent (rs : List PublicRow) : Prop :=
  ∃ (i : Index) (x y x' y' : Block) (u u' : BitVec 256),
    PublicRow.permutation x y ∈ rs ∧ PublicRow.permutation x' y' ∈ rs ∧ x ≠ x' ∧
    oddSide x = !decide (c3pEven i) ∧ oddSide x' = !decide (c3pEven i) ∧
    Eligible rs x u ∧ Eligible rs x' u' ∧ unchanged i y = unchanged i y' ∧
    win i y ^^^ maskB (oddSide x) u = win i y' ^^^ maskB (oddSide x') u'

theorem extract_pair (rs : List PublicRow) (h : MaskEvent rs) : PairEvent rs := by
  obtain ⟨c,p,i,s,t,v,w,l,r,ne,e⟩ := h
  unfold digest at e
  replace e := rot_injective i e
  have ox : oddSide (input c i v s) = !decide (c3pEven i) := oddSide_input c i v s
  have oz : oddSide (input c i w t) = !decide (c3pEven i) := oddSide_input c i w t
  refine ⟨i,_,_,_,_,qDig c i v,qDig c i w,l.final,r.final,ne,ox,oz,
    ⟨⟨_,l.q⟩,by rw [ox]; exact (projections c i v s).1.symm,_,_,l.r,(projections c i v s).2.symm⟩,
    ⟨⟨_,r.q⟩,by rw [oz]; exact (projections c i w t).1.symm,_,_,r.r,(projections c i w t).2.symm⟩,
    ?_,by rwa [ox, oz]⟩
  have eq := congrArg (hi 192 64) e
  rw [mask_unchanged,mask_unchanged] at eq
  exact eq

end GradedTwoPermutation.Sampling.C18
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent GradedParent.C2.T.Rows OracleComp.DeferredSampling
set_option maxHeartbeats 750000
set_option maxRecDepth 8192
set_option autoImplicit false

abbrev Log := List MarkedRow
def First (l : Log) (r : PublicRow) (n : Nat) : Prop :=
  (l.map MarkedRow.erase)[n]? = some r ∧ ∀ m < n, (l.map MarkedRow.erase)[m]? ≠ some r

theorem earliest {l : Log} {r : PublicRow} (mem : r ∈ l.map MarkedRow.erase) : ∃ n, First l r n := by
  classical
  have h := List.mem_iff_getElem?.mp mem
  exact ⟨Nat.find h,Nat.find_spec h,fun _ lt => Nat.find_min h lt⟩

theorem unique_at {l : Log} {r r' : PublicRow} {n : Nat} (a : First l r n) (b : First l r' n) :
    r = r' := Option.some.inj (a.1.symm.trans b.1)

theorem direction {l : Log} {x y : Block} {n : Nat} (a : First l (.permutation x y) n) :
    l[n]? = some (.forward x y) ∨ l[n]? = some (.inverse x y) := by
  have e := a.1
  rw [List.getElem?_map] at e
  cases h : l[n]? with
  | none => simp [h] at e
  | some r =>
    cases r <;> simp [h,MarkedRow.erase] at e <;> obtain ⟨rfl,rfl⟩ := e <;> simp

def Overflow (l : Log) : Prop :=
  ∃ (b : Bool) (keys : Fin 4 → BitVec 512) (u : Fin 4 → BitVec 256) (a : BitVec 176),
    Function.Injective keys ∧
    ∀ j, PublicRow.compression (keys j) (u j) ∈ l.map MarkedRow.erase ∧ retainedB b (u j) = a

def Back (l : Log) : Prop :=
  ∃ x y n u, First l (.permutation x y) n ∧ l[n]? = some (.inverse x y) ∧
    Eligible (l.map MarkedRow.erase) x u

def PairAt (l : Log) (i : Index) (x y z w : Block) (u v : BitVec 256) (a b m n : Nat) : Prop :=
  x ≠ z ∧ oddSide x = !decide (c3pEven i) ∧ oddSide z = !decide (c3pEven i) ∧
  First l (.permutation x y) a ∧ l[a]? = some (.forward x y) ∧
  First l (.permutation z w) b ∧ l[b]? = some (.forward z w) ∧
  (∃ key, First l (.compression key u) m) ∧ (∃ key, First l (.compression key v) n) ∧
  retainedB (oddSide x) u = projP x ∧ retainedB (oddSide z) v = projP z ∧
  unchanged i y = unchanged i w ∧
  win i y ^^^ maskB (oddSide x) u = win i w ^^^ maskB (oddSide z) v

def Early (l : Log) : Prop :=
  ¬Overflow l ∧ ∃ i x y z w u v a b m n, PairAt l i x y z w u v a b m n ∧
    (win i y = win i w ∨ max m n < max a b)

def Late (l : Log) : Prop :=
  ¬Overflow l ∧ ∃ i x y z w u v a b m n, PairAt l i x y z w u v a b m n ∧
    win i y ≠ win i w ∧ m ≠ n ∧ max a b < max m n

theorem classify (l : Log) (h : MaskEvent (l.map MarkedRow.erase)) :
    ((Overflow l ∨ Back l) ∨ Early l) ∨ Late l := by
  classical
  by_cases large : Overflow l
  · exact Or.inl (Or.inl (Or.inl large))
  obtain ⟨i,x,y,z,w,u,v,xy,zw,xz,ox,oz,eu,ev,top,eq⟩ := extract_pair _ h
  obtain ⟨a,fa⟩ := earliest xy
  obtain ⟨b,fb⟩ := earliest zw
  rcases direction fa with da | da
  · rcases direction fb with db | db
    · obtain ⟨k,hk⟩ := eu.1
      obtain ⟨j,hj⟩ := ev.1
      obtain ⟨m,fm⟩ := earliest hk
      obtain ⟨n,fn'⟩ := earliest hj
      have pa : PairAt l i x y z w u v a b m n :=
        ⟨xz,ox,oz,fa,da,fb,db,⟨k,fm⟩,⟨j,fn'⟩,eu.2.1,ev.2.1,top,eq⟩
      by_cases early : win i y = win i w ∨ max m n < max a b
      · exact Or.inl (Or.inr ⟨large,_,_,_,_,_,_,_,_,_,_,_,pa,early⟩)
      have raw : win i y ≠ win i w := fun e => early (Or.inl e)
      have mn : m ≠ n := by
        intro same
        subst n
        have r := unique_at fm fn'
        have uv : u = v := by injection r
        rw [uv, ox, oz] at eq
        exact raw ((BitVec.xor_left_inj _).mp eq)
      have cross : ∀ A B key value t s,
          First l (.permutation A B) t → First l (.compression key value) s → t ≠ s := by
        intro A B key value t s r₀ r₁ e
        subst s
        cases unique_at r₀ r₁
      have am := cross _ _ _ _ _ _ fa fm
      have an := cross _ _ _ _ _ _ fa fn'
      have bm := cross _ _ _ _ _ _ fb fm
      have bn := cross _ _ _ _ _ _ fb fn'
      have limit : ¬max m n < max a b := fun e => early (Or.inr e)
      exact Or.inr ⟨large,_,_,_,_,_,_,_,_,_,_,_,pa,raw,mn,by omega⟩
    · exact Or.inl (Or.inl (Or.inr ⟨z,w,b,v,fb,db,ev⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨x,y,a,u,fa,da,eu⟩))

noncomputable def law (prog : OracleComp World Unit) :=
  Oracle.sample >>= fun oracle => fixedOracleRun oracle (markedRows prog)

def CostOf (E : Log → Prop) (f : ℝ → ℝ) : Prop :=
  ∀ (program : OracleComp World Unit) (q calls : Nat), 1 ≤ q → q ≤ 2^120 →
    calls ≤ q + 2^32 → PublicQueryBound program calls →
    Pr{let z ← law program}[E z.2] ≤ ENNReal.ofReal (f ((q:ℝ)+2^32))

structure ExposureBounds : Prop where
  overflow : CostOf Overflow (fun T => 2 * T^4/2^528)
  inverse : CostOf Back (fun T => 4*T^3/2^416)
  early : CostOf Early (fun T => 40*T^2/2^256)
  late : CostOf Late (fun T => 24*T^3/2^432)

theorem mask_of_exposures (bounds : ExposureBounds) : MaskBound := by
  intro prog q k pos small count bounded
  have plain : PublicQueryBound prog k := public_bound_of_record_rows bounded
  have e : (Oracle.sample >>= fun oracle => fixedOracleRun oracle (recordRows prog)) =
      (fun r : Unit × Log => (r.1,r.2.map MarkedRow.erase)) <$> law prog := by
    unfold law
    rw [map_bind]
    exact bind_congr fun oracle => (marked_rows_erase oracle prog).symm
  rw [e,prEvent_map]
  have sub : Pr{let z ← law prog}[MaskEvent (z.2.map MarkedRow.erase)] ≤
      Pr{let z ← law prog}[((Overflow z.2 ∨ Back z.2) ∨ Early z.2) ∨ Late z.2] :=
    prEvent_mono _ _ _ fun z h => classify z.2 h
  refine sub.trans ((prEvent_or_le _ _ _).trans ?_)
  unfold charge
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add ((prEvent_or_le _ _ _).trans (add_le_add
    ((prEvent_or_le _ _ _).trans (add_le_add
      (bounds.overflow prog q k pos small count plain)
      (bounds.inverse prog q k pos small count plain)))
    (bounds.early prog q k pos small count plain)))
    (bounds.late prog q k pos small count plain)

end GradedTwoPermutation.Sampling.C18
