import CommitGolfCandidate.C20A.Whole
import CommitGolfCandidate.C20A.Loader
import CommitGolfCandidate.C20A.RefTree
import CommitGolfCandidate.C20A.Distribution

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2048
set_option exponentiation.threshold 2048

open GradedParent GradedParent.C8 GradedTwoPermutation GradedTwoPermutation.Sampling
open GradedTwoPermutation.Sampling.C18
attribute [local irreducible] rd put

open C19B.Op
local instance publicDiscrete {α : Type} : MeasurableSpace α := ⊤

/-! Read both projections out of the same final memory. In particular
no arbitrary extension of the unused trapdoor bytes is chosen. -/
def publish (m : Mem) : Published :=
  (rd m rootAddr 256,rd m 4311744512 (8*candidate.sizes.trapdoor))

theorem readPublished (r : Execution) : candidate.readCommit r = publish (outputMem r) :=
  Prod.ext (read_view r.state rootAddr 32 (by decide))
    (read_view r.state 4311744512 12616466432 (by decide))

theorem heapSlot (m : Mem) (n : Nat) (hn : n < 524288) :
    (sparse (publish m).2).high n = rd m (nodeAt n) 256 := by
  rw [show nodeAt n = 4311744512 + nodeOff n by unfold nodeAt nodeOff; omega]
  exact slice m 4311744512 (nodeOff n) (w:=8*12616466432) (l:=256) (by unfold nodeOff; omega)

theorem cacheSlot (m : Mem) (g i : Nat) (hg : g < 262144) (hi : i < 18) :
    (sparse (publish m).2).cell g i = rd m (cell g i) 256 := by
  rw [show cell g i = 4311744512 + cacheOff g i by unfold cell cellBase blockAt cacheOff;omega]
  exact slice m 4311744512 (cacheOff g i) (w:=8*12616466432) (l:=256) (by unfold cacheOff;omega)

theorem storedSlot (m : Mem) (i : Index) :
    (sparse (publish m).2).stored i = rd m (outAt i.val) 1600 := by
  obtain ⟨_,l,_,h⟩ := C19B.Op.layout i
  change pairAt i+416 ≤ 12616466432 at h
  rw [show outAt i.val = 4311744512+replyAt i by unfold outAt replyAt pairAt;omega]
  exact slice m 4311744512 (replyAt i) (w:=8*12616466432) (l:=1600) (by omega)

theorem savedSlot (m : Mem) (i : Index) :
    (sparse (publish m).2).lowWord i = rd m (savedAt i.val) 64 := by
  have h : extraAt i+8 ≤ 12616466432 := by
    have := (C19B.Op.layout i).2.2;change _ ∧ pairAt i+416 ≤ 12616466432 at this;omega
  rw [show savedAt i.val = 4311744512+extraAt i by unfold savedAt extraAt pairAt;omega]
  exact slice m 4311744512 (extraAt i) (w:=8*12616466432) (l:=64) (by omega)

theorem outputMatches (b : Ctx) (m : Message) {v : Mem} {q : Nat}
    (fin : Final b (messages m) (refTree b m) v q) :
    Matches b.o m (tableOf b) (publish v) := by
  have saved (i : Index) : Saved b (messages m) v i.val := fin.1.saved _ i.isLt
  have msg (i : Index) : messages m i.val = m i := congrArg m (index i)
  refine ⟨fin.2.trans (heapSlot v 1 (by decide)).symm,⟨?_,?_,?_,?_,?_⟩⟩
  · intro i
    rw [storedSlot,(saved i).1,msg]
    exact refReply b m i
  · intro i
    rw [savedSlot,storedSlot,(saved i).2,(saved i).1,msg]
    exact refFold b m i
  · intro n hn hi nt
    have k := (fin.1.heap n hn hi.1 hi.2).1
    have nt' : ¬ TagC n := by unfold TagC; unfold TagClass at nt; exact nt
    simp only [nt',if_false] at k
    rw [heapSlot v n hi.1];exact k
  · intro n hn hi
    have k := (fin.1.heap n hn hi.1 hi.2).1
    have href : refTree b m n = gradedHeap b.o.compression
        (tape b.o.compression ((BiPermutation.equiv Sampling.Block) b.o.permutation) m (tableOf b)) n := rfl
    rw [heapSlot v n hi.1, ← href]
    by_cases t : TagC n
    · simp only [t, ite_true] at k
      obtain ⟨kLo, kHi⟩ := k
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [GradedParent.C2.T.drop240, GradedParent.C2.T.drop240,
        BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
      simp only [hj, decide_true, Bool.true_and, Nat.zero_add]
      rw [GradedParent.C2.T.swapW23_getLsbD _ j (by omega),
        GradedParent.C2.T.swapW23_getLsbD _ j (by omega)]
      by_cases h1 : j < 128
      · simp only [h1, ↓reduceIte]
        have e := part (m := v) (a := nodeAt n) (v := rd v (nodeAt n) 256) rfl 0 (l := 176) (by decide)
        rw [Nat.add_zero] at e
        have hbit := congrArg (fun u : BitVec 176 => u.getLsbD j) (e.symm.trans kLo)
        simpa [BitVec.getLsbD_extractLsb', show j < 176 by omega] using hbit
      · by_cases h2 : j < 192
        · simp only [h1, h2, ↓reduceIte]
          have e := part (m := v) (a := nodeAt n) (v := rd v (nodeAt n) 256) rfl 24 (l := 64) (by decide)
          have hbit := congrArg (fun u : BitVec 64 => u.getLsbD (j - 128)) (e.symm.trans kHi)
          simpa [BitVec.getLsbD_extractLsb', show j - 128 < 64 by omega,
            show 192 + (j - 128) = j + 64 by omega] using hbit
        · simp only [h1, h2, ↓reduceIte]
          have e := part (m := v) (a := nodeAt n) (v := rd v (nodeAt n) 256) rfl 0 (l := 176) (by decide)
          rw [Nat.add_zero] at e
          have hbit := congrArg (fun u : BitVec 176 => u.getLsbD (j - 64)) (e.symm.trans kLo)
          simpa [BitVec.getLsbD_extractLsb', show j - 64 < 176 by omega] using hbit
    · simp only [t, ite_false] at k
      rw [k]
  · intro g hg
    dsimp only
    rw [cacheSlot v _ _ hg (by decide),cacheSlot v _ _ hg (by decide),cacheSlot v _ _ hg (by omega)]
    exact fin.1.cache g hg

theorem initial (b : Ctx) (m : Message) :
    start b (messages m) (refTree b m) 0 (bootMem m) 0 := by
  refine ⟨rfl,⟨zeroPad m,?_,fun _ h => by omega,fun _ h => by omega⟩⟩
  intro n _ hi
  have he : (ix n).val = n := Nat.mod_eq_of_lt hi
  have e := literalLoad m (ix n)
  rw [he] at e;exact e

def extendTape (t : CompleteSaltTape120) : Salts := fun n => t (ix n)

theorem tapeRun (o : Oracle) (m : Message) (t : CompleteSaltTape120) :
    ∃ v, follow o (extendTape t) 2147483648 (candidate.initialState .commit m) 0 =
      some (LENGTH,v) ∧ Matches o m t (publish v) := by
  let b : Ctx := ⟨o,extendTape t,fun v => Matches o m t (publish v)⟩
  have eq : tableOf b = t := funext fun i => congrArg t (index i)
  have ok : ∀ v q, Final b (messages m) (refTree b m) v q → b.post v := by
    intro v q f
    have e := outputMatches b m f
    rw [eq] at e
    exact e
  exact machine (refBottom b m) (refUpper b m) ok m (initial b m) 2147483648 (by decide)

theorem sameSample {α β : Type} (s t : SampleableType α) (k : α → ProbComp β) :
    (@uniformSample α s >>= k) =ᵈ (@uniformSample α t >>= k) := by
  have law : @uniformSample α s =ᵈ @uniformSample α t :=
    EvalDistEq.of_evalDist_eq (s.evalDist_selectElem_eq_uniform.trans
      t.evalDist_selectElem_eq_uniform.symm)
  exact law.bind_left k

theorem projectLaw {α β γ δ : Type} {s : SampleableType β} (t : SampleableType β)
    {x : ProbComp α} {f : α → γ} {g : β → γ} (k : γ → δ)
    (h : (f <$> x) =ᵈ (@uniformSample β s >>= fun b => pure (g b))) :
    ((k ∘ f) <$> x) =ᵈ (@uniformSample β t >>= fun b => pure (k (g b))) := by
  have tr := h.bind_left (fun v => (pure (k v) : ProbComp δ))
  rw [bind_assoc] at tr
  simp only [pure_bind] at tr
  rw [bind_pure_comp,Functor.map_map] at tr
  exact tr.trans (sameSample s t _)

theorem publication (o : Oracle) (r : OracleComp World Execution) :
    fixedOracleRun o (candidate.readCommit <$> r) =
      (publish ∘ outputMem) <$> fixedOracleRun o r := by
  rw [fixed_oracle_run_map,show candidate.readCommit = publish ∘ outputMem from funext readPublished]
  rfl

theorem distribute {α : Type} {s : SampleableType α} (t : SampleableType α)
    (o : Oracle) (r : OracleComp World Execution) (g : α → Mem)
    (h : (outputMem <$> fixedOracleRun o r) =ᵈ (@uniformSample α s >>= fun b => pure (g b))) :
    fixedOracleRun o (candidate.readCommit <$> r) =ᵈ
      (@uniformSample α t >>= fun b => pure (publish (g b))) := by
  rw [publication]
  exact projectLaw t publish h

theorem sampledRun (o : Oracle) (f : Nat) (s : MachineState) (n : Nat)
    (z : SampleableType (Table n)) (source : Table n → Salts) (g : Table n → Mem)
    (align : ∀ t (i : Fin n), source t i.val = t i)
    (tr : ∀ t, follow o (source t) f s 0 = some (n,g t)) :
    fixedOracleRun o (candidate.readCommit <$> execute img f s true) =ᵈ
      (@uniformSample (Table n) z >>= fun t => pure (publish (g t))) := by
  have act := sampleFollow o f s 0 n source g
    (fun t i => by rw [zero_add]; exact align t i) (by rw [zero_add]; exact tr)
  exact distribute z o (execute img f s true) g act

theorem completeRun (o : Oracle) (f : Nat) (s : MachineState)
    (z : SampleableType CompleteSaltTape120) (g : CompleteSaltTape120 → Mem)
    (tr : ∀ t, follow o (extendTape t) f s 0 = some (LENGTH,g t)) :
    fixedOracleRun (α := Commitment × candidate.scheme.Trapdoor) o
      (candidate.readCommit <$> execute img f s true) =ᵈ
      (@uniformSample CompleteSaltTape120 z >>= fun t => pure (publish (g t))) := by
  exact sampledRun o f s LENGTH z extendTape g (fun t i => congrArg t (index i)) tr

theorem entryEq (a : Submission) (m : Message) :
    a.scheme.commit m = a.readCommit <$> execute (a.image .commit) (a.steps .commit)
      (a.initialState .commit m) true := rfl

theorem commitLaw (o : Oracle) (f : Nat) (s : MachineState)
    (z : SampleableType CompleteSaltTape120) (g : CompleteSaltTape120 → Mem)
    (tr : ∀ t, follow o (extendTape t) f s 0 = some (LENGTH,g t))
    (r : OracleComp World Published) (d : ProbComp CompleteSaltTape120)
    (he : r = candidate.readCommit <$> execute img f s true)
    (hd : d = @uniformSample CompleteSaltTape120 z) :
    fixedOracleRun o r =ᵈ (d >>= fun t => pure (publish (g t))) := by
  subst r d
  exact completeRun o f s z g tr

theorem fixed_commit (o : Oracle) (m : Message) :
    ∃ g : CompleteSaltTape120 → Mem,
      (fixedOracleRun o (candidate.scheme.commit m) =ᵈ
        (sampleCompleteSaltTape120 >>= fun t => pure (publish (g t)))) ∧
      ∀ t, Matches o m t (publish (g t)) := by
  choose g run fit using tapeRun o m
  refine ⟨g,?_,fit⟩
  exact commitLaw o 2147483648 (candidate.initialState .commit m) completeSalt120Sampler g run
    (candidate.scheme.commit m) sampleCompleteSaltTape120 (entryEq candidate m) rfl

/-- Full fixed-public-oracle commitment semantics for the frozen image. -/
theorem commit_meaning : C19B.Op.CommitMeaning := by
  intro o m
  obtain ⟨g,run,fit⟩ := fixed_commit o m
  exact ⟨fun s => publish (g s), run, fit⟩

end C20A
