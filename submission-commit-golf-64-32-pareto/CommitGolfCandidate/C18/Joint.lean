import CommitGolfCandidate.C18.Exposure
import CommitGolfCandidate.GradedReference.TwoPermutationPosterior
import CommitGolfCandidate.GradedReference.TwoPermutationProjectionEvent

/-! A joint posterior on the two ideal primitives. Reuse the promoted
compression-table update and bidirectional uniform-completion theorems.
Only the answer of a synthetic marker is erased. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent OracleSpec OracleComp.DeferredSampling GradedParent.C2.T.Rows
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2100
noncomputable section

local instance jointDiscrete {α : Type} : MeasurableSpace α := ⊤

def scrub : MarkedRow → MarkedRow
  | .compression k u _ => .compression k u 0
  | .forward x y => .forward x y
  | .inverse x y => .inverse x y

def clean (l : Log) := l.map scrub

def visible (o : Oracle) (p : OracleComp World Unit) : ProbComp Log :=
  (fun z => clean z.2) <$> fixedOracleRun o (markedRows p)

def emitRow : (q : PublicSpec.Domain) → PublicSpec.Range q → MarkedRow
  | .inl k, v => .compression k v 0
  | .inr (.inl x), y => .forward x y
  | .inr (.inr y), x => .inverse x y

theorem visible_pure (o : Oracle) (u : Unit) : visible o (pure u) = pure [] := by
  rw [visible,marked_rows_pure,fixed_oracle_run_pure,map_pure]; rfl

theorem visible_coins (o : Oracle) (i : unifSpec.Domain)
    (k : unifSpec.Range i → OracleComp World Unit) :
    visible o ((liftM (World.query (.inl i)) : OracleComp World _) >>= k) =
      (liftM (unifSpec.query i) : ProbComp _) >>= fun v => visible o (k v) := by
  rw [visible,marked_rows_coins,fixed_oracle_run_private,map_bind]; rfl

theorem visible_public (o : Oracle) (i : PublicSpec.Domain)
    (k : PublicSpec.Range i → OracleComp World Unit) :
    visible o ((liftM (World.query (.inr i)) : OracleComp World _) >>= k) =
      (let v := o.answer (m := Id) i
       List.cons (emitRow i v) <$> visible o (k v)) := by
  rcases i with k | x | y
  · simp only [visible,marked_rows_compress,fixed_oracle_run_public,fixed_oracle_run_map,
      Functor.map_map]; rfl
  · simp only [visible,marked_rows_permute,fixed_oracle_run_public,fixed_oracle_run_map,
      Functor.map_map]; rfl
  · simp only [visible,marked_rows_inverse,fixed_oracle_run_public,fixed_oracle_run_map,
      Functor.map_map]; rfl

structure Tables where
  c : CompressionCache
  p : Cache

def initial : Tables := ⟨∅,PermutationCache.empty Block⟩

def Tables.step (s : Tables) : (q : PublicSpec.Domain) → ProbComp (PublicSpec.Range q × Tables)
  | .inl k =>
    match s.c k with
    | some v => pure (v,s)
    | none => (fun v => (v,⟨s.c.cacheQuery k v,s.p⟩)) <$> ($ᵗ BitVec COMPRESSION_OUTPUT_LENGTH)
  | .inr (.inl x) => (fun z => (z.1,⟨s.c,z.2⟩)) <$> s.p.forward x
  | .inr (.inr y) => (fun z => (z.1,⟨s.c,z.2⟩)) <$> s.p.inverse y

def complete (s : Tables) (f : Oracle → ProbComp Log) : ProbComp Log := do
  let t ← $ᵗ Compression
  let p ← s.p.sample
  f ⟨tableExtending s.c t,(BiPermutation.equiv Block).symm p.val⟩

def post (s : Tables) (p : OracleComp World Unit) := complete s (fun o => visible o p)

theorem start_eq (p : OracleComp World Unit) :
    ((fun z => clean z.2) <$> law p) =ᵈ post initial p := by
  simp only [law,Oracle.sample,bind_assoc,pure_bind,map_bind,post,complete,initial,tableExtending_empty]
  apply EvalDistEq.bind_right
  intro t
  let := (PermutationCache.empty Block).completionSampler
  exact uniform_transport_bind emptyTransport (fun π => visible ⟨t,π⟩ p)

theorem commute {α β : Type} [Countable α] (a : ProbComp α) (b : ProbComp β)
    (f : α → β → ProbComp Log) :
    (do let u ← a; let v ← b; f u v) =ᵈ (do let v ← b; let u ← a; f u v) :=
  EvalDistEq.of_evalDist_eq (distribution_bind_comm a b f)

theorem step_eq (s : Tables) (q : PublicSpec.Domain)
    (f : PublicSpec.Range q → Oracle → ProbComp Log) :
    complete s (fun o => f (o.answer (m := Id) q) o) =ᵈ
      (s.step q >>= fun z => complete z.2 (f z.1)) := by
  unfold complete
  rcases q with k | x | y
  · cases h : s.c k with
    | some v =>
      simp only [Tables.step,h,pure_bind]
      apply EvalDistEq.bind_right
      intro t
      apply EvalDistEq.bind_right
      intro r
      have e : tableExtending s.c t k = v := by simp [tableExtending,h]
      change f (tableExtending s.c t k) _ =ᵈ f v _
      rw [e]
    | none =>
      let g (t : Compression) : ProbComp Log :=
        s.p.sample >>= fun p => f (tableExtending s.c t k)
          ⟨tableExtending s.c t,(BiPermutation.equiv Block).symm p.val⟩
      apply (EvalDistEq.of_evalDist_eq (compression_table_update_bind k g)).symm.trans
      simp only [Tables.step,h]
      rw [bind_map_left]
      apply EvalDistEq.bind_right
      intro v
      apply EvalDistEq.bind_right
      intro t
      have e : tableExtending s.c (Function.update t k v) k = v := by simp [tableExtending,h]
      simp only [g,e,tableExtending_cacheQuery,tableExtending_update_of_none s.c t h]
      rfl
  · simp only [Tables.step,bind_map_left]
    let g (t : Compression) (z : Block × Cache) :=
      z.2.sample >>= fun p => f z.1 ⟨tableExtending s.c t,(BiPermutation.equiv Block).symm p.val⟩
    refine EvalDistEq.trans ?_ (commute ($ᵗ Compression) (s.p.forward x) g)
    apply EvalDistEq.bind_right
    intro t
    exact s.p.forward_step_eq x (fun a p => f a ⟨tableExtending s.c t,(BiPermutation.equiv Block).symm p⟩)
  · simp only [Tables.step,bind_map_left]
    let g (t : Compression) (z : Block × Cache) :=
      z.2.sample >>= fun p => f z.1 ⟨tableExtending s.c t,(BiPermutation.equiv Block).symm p.val⟩
    refine EvalDistEq.trans ?_ (commute ($ᵗ Compression) (s.p.inverse y) g)
    apply EvalDistEq.bind_right
    intro t
    exact s.p.inverse_step_eq y (fun a p => f a ⟨tableExtending s.c t,(BiPermutation.equiv Block).symm p⟩)

theorem post_public (s : Tables) (q : PublicSpec.Domain)
    (k : PublicSpec.Range q → OracleComp World Unit) :
    post s ((liftM (World.query (.inr q)) : OracleComp World _) >>= k) =ᵈ
      (s.step q >>= fun z => List.cons (emitRow q z.1) <$> post z.2 (k z.1)) := by
  have a := step_eq s q (fun v o => List.cons (emitRow q v) <$> visible o (k v))
  simp only [post,complete,visible_public,map_bind] at a ⊢
  exact a

theorem post_coins (s : Tables) (i : unifSpec.Domain)
    (k : unifSpec.Range i → OracleComp World Unit) :
    post s ((liftM (World.query (.inl i)) : OracleComp World _) >>= k) =ᵈ
      ((liftM (unifSpec.query i) : ProbComp _) >>= fun v => post s (k v)) := by
  let coins : ProbComp (unifSpec.Range i) := liftM (unifSpec.query i)
  let f (v : unifSpec.Range i) (t : Compression) (p : Completion s.p.entries) :=
    visible ⟨tableExtending s.c t,(BiPermutation.equiv Block).symm p.val⟩ (k v)
  simp only [post,complete,visible_coins]
  refine EvalDistEq.trans ?_ (commute coins ($ᵗ Compression) (fun v t => s.p.sample >>= f v t)).symm
  apply EvalDistEq.bind_right
  intro t
  exact (commute coins s.p.sample (fun v p => f v t p)).symm

theorem post_pure (s : Tables) (u : Unit) : post s (pure u) =ᵈ (pure [] : ProbComp Log) := by
  apply EvalDistEq.of_evalDist_eq
  simp only [post,complete,visible_pure]
  trans 𝒟[do let _ ← $ᵗ Compression; (pure [] : ProbComp Log)]
  · apply _root_.evalDist_bind_congr
    intro _
    exact OracleComp.evalDist_bind_const _ _
  exact OracleComp.evalDist_bind_const _ _
end
end GradedTwoPermutation.Sampling.C18
