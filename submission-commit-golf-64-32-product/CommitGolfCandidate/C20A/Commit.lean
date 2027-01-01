import CommitGolfCandidate.C20A.Whole
import CommitGolfCandidate.C20A.Loader
import CommitGolfCandidate.C20A.RefTree93
import CommitGolfCandidate.P93.Trapdoor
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

/-! ### P93 meaning of the commit output -/

/-- `C19B.Op.Matches` for P93: the trapdoor fits `heap93` (`P93.Fits93`). -/
def Matches93 (o : Oracle) (m : Message) (s : CompleteSaltTape120) (r : Published) : Prop :=
  r.1 = (sparse r.2).high 1 ∧
  GradedParent.P93.Fits93 (sparse r.2) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) m s

def CommitMeaning93 : Prop :=
  ∀ (o : Oracle) (m : Message), ∃ result : CompleteSaltTape120 → Published,
    (fixedOracleRun o (candidate.scheme.commit m) =ᵈ
      (sampleCompleteSaltTape120 >>= fun t => pure (result t))) ∧
    ∀ salts, Matches93 o m salts (result salts)

theorem capNode_eq (perm : BitVec 1600 → BitVec 1600) (level : Nat) (c : BitVec 64)
    (hc : GradedParent.P93.capConst level = c) (ch : Nat → Dg) (n : Nat) :
    capNodeW perm c ch n = GradedParent.P93.capNode perm level ((List.range n).map ch) := by
  rw [capNodeW_list]
  unfold GradedParent.P93.capNode GradedParent.P93.capWindow GradedParent.P93.w64
  rw [hc]
  exact congrArg (fun v => (perm v).extractLsb' 0 256) (appendWindow c _ rfl).symm

theorem capT_eq (b : Ctx) (m : Message) (j : Nat) (hj : j < 22) :
    capT b.o.permutation (refTree93 b m) j =
      GradedParent.P93.tNode b.o.compression (permOf b).forward
        (tape b.o.compression (permOf b) m (tableOf b)) j := by
  unfold capT GradedParent.P93.tNode
  rw [capNode_eq b.o.permutation 1 capC1 (by decide)]
  congr 1
  interval_cases j <;> rfl

theorem uChildren_eq (k : Nat) (hk : k < 5) :
    GradedParent.P93.uChildren k = (List.range (if k < 4 then 5 else 2)).map (fun c => 5*k+c) := by
  interval_cases k <;> rfl

theorem capU_eq (b : Ctx) (m : Message) (k : Nat) (hk : k < 5) :
    capU b.o.permutation (refTree93 b m) k =
      GradedParent.P93.uNode b.o.compression (permOf b).forward
        (tape b.o.compression (permOf b) m (tableOf b)) k := by
  unfold capU GradedParent.P93.uNode
  rw [capNode_eq b.o.permutation 2 capC2 (by decide), uChildren_eq k hk, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  rw [List.mem_range] at hc
  exact capT_eq b m _ (by split at hc <;> omega)

theorem capR_eq (b : Ctx) (m : Message) :
    capR b.o.permutation (refTree93 b m) =
      GradedParent.P93.rootNode b.o.compression (permOf b).forward
        (tape b.o.compression (permOf b) m (tableOf b)) := by
  unfold capR GradedParent.P93.rootNode
  rw [capNode_eq b.o.permutation 3 capC3 (by decide)]
  congr 1
  apply List.map_congr_left
  intro c hc
  rw [List.mem_range] at hc
  exact capU_eq b m _ hc

/-- Cap slots of the final memory. -/
theorem capSlot (b : Ctx) (m : Message) {v : Mem} {q : Nat}
    (fin : Final93 b (messages m) (refTree93 b m) v q) (n : Nat) (lo : 0 < n) (hn : n < 128)
    (sl : GradedParent.P93.Slot93 n) :
    rd v (nodeAt n) 256 = GradedParent.P93.heap93 b.o.compression (permOf b).forward
      (tape b.o.compression (permOf b) m (tableOf b)) n := by
  rw [nodeLow (by omega)]
  unfold GradedParent.P93.Slot93 at sl
  unfold GradedParent.P93.heap93
  rw [if_neg (by omega)]
  rcases sl with e | ⟨l, h⟩ | ⟨l, h⟩ | h
  · subst e
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl, ← capR_eq]
    exact fin.1.root
  · rw [if_neg (by omega), if_pos ⟨l, h⟩, ← capU_eq b m _ (by omega)]
    have := fin.1.unodes (n-16) (by omega)
    rwa [show 16 + (n-16) = n by omega] at this
  · rw [if_pos ⟨l, h⟩, ← capT_eq b m _ (by omega)]
    have := fin.1.tnodes (n-32) (by omega)
    rwa [show 32 + (n-32) = n by omega] at this
  · omega

theorem outputMatches93 (b : Ctx) (m : Message) {v : Mem} {q : Nat}
    (fin : Final93 b (messages m) (refTree93 b m) v q) :
    Matches93 b.o m (tableOf b) (publish v) := by
  have saved (i : Index) : Saved b (messages m) v i.val := fin.1.saved _ i.isLt
  have msg (i : Index) : messages m i.val = m i := congrArg m (index i)
  refine ⟨fin.2.trans (heapSlot v 1 (by decide)).symm,⟨?_,?_,?_,?_⟩⟩
  · intro i
    rw [storedSlot,(saved i).1,msg]
    exact refReply b m i
  · intro i
    rw [savedSlot,storedSlot,(saved i).2,(saved i).1,msg]
    exact refFold b m i
  · intro n hn hi sl nt
    by_cases big : 128 ≤ n
    · have k := (fin.1.heap n big hi).1
      have nt' : ¬ TagC n := by unfold TagC; unfold TagClass at nt; exact nt
      simp only [nt',if_false] at k
      rw [heapSlot v n hi, GradedParent.P93.heap93_high _ _ _ _ big];exact k
    · rw [heapSlot v n hi]; exact capSlot b m fin n hn (by omega) sl
  · intro n hn hi sl
    by_cases big : 128 ≤ n
    swap
    · rw [heapSlot v n hi, capSlot b m fin n hn (by omega) sl]; rfl
    have k := (fin.1.heap n big hi).1
    have href : refTree93 b m n = GradedParent.P93.heap93 b.o.compression
        (BiPermutation.equiv GradedTwoPermutation.Sampling.Block b.o.permutation).forward
        (GradedParent.P93.tape93 b.o.compression
          (BiPermutation.equiv GradedTwoPermutation.Sampling.Block b.o.permutation) m (tableOf b)) n := by
      rw [GradedParent.P93.heap93_high _ _ _ _ big]; rfl
    rw [heapSlot v n hi, ← href]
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

theorem initial93 (b : Ctx) (m : Message) :
    start b (messages m) (refTree93 b m) 0 (bootMem m) 0 := by
  refine ⟨rfl,⟨zeroPad m,?_,fun _ h => by omega,fun _ h => by omega⟩⟩
  intro n _ hi
  have he : (ix n).val = n := Nat.mod_eq_of_lt hi
  have e := literalLoad m (ix n)
  rw [he] at e;exact e

def extendTape (t : CompleteSaltTape120) : Salts := fun n => t (ix n)

theorem tapeRun93 (o : Oracle) (m : Message) (t : CompleteSaltTape120) :
    ∃ v, follow o (extendTape t) 2147483648 (candidate.initialState .commit m) 0 =
      some (LENGTH,v) ∧ Matches93 o m t (publish v) := by
  let b : Ctx := ⟨o,extendTape t,fun v => Matches93 o m t (publish v)⟩
  have eq : tableOf b = t := funext fun i => congrArg t (index i)
  have ok : ∀ v q, Final93 b (messages m) (refTree93 b m) v q → b.post v := by
    intro v q f
    have e := outputMatches93 b m f
    rw [eq] at e
    exact e
  exact machine (refBottom93 b m) (refUpper93 b m) ok m (initial93 b m) 2147483648 (by decide)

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

theorem fixed_commit93 (o : Oracle) (m : Message) :
    ∃ g : CompleteSaltTape120 → Mem,
      (fixedOracleRun o (candidate.scheme.commit m) =ᵈ
        (sampleCompleteSaltTape120 >>= fun t => pure (publish (g t)))) ∧
      ∀ t, Matches93 o m t (publish (g t)) := by
  choose g run fit using tapeRun93 o m
  refine ⟨g,?_,fit⟩
  exact commitLaw o 2147483648 (candidate.initialState .commit m) completeSalt120Sampler g run
    (candidate.scheme.commit m) sampleCompleteSaltTape120 (entryEq candidate m) rfl

/-- Full fixed-public-oracle commitment semantics for the frozen image. -/
theorem commit_meaning93 : CommitMeaning93 := by
  intro o m
  obtain ⟨g,run,fit⟩ := fixed_commit93 o m
  exact ⟨fun s => publish (g s), run, fit⟩

end C20A
