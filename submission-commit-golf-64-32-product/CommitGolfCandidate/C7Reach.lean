import CommitGolfCandidate.C7Sym

/-! # C7: reachability with rejection, and the cut-point theorem used for every loop

`Reach oracle c Q`: from `c` the official machine (deterministic step `dstep`) either reaches a
dead configuration (a failed step or a non-accepting halt) or reaches, in at least one step, a
configuration satisfying `Q`. `cut_reach` turns a family of such progress facts into a statement
about *every* accepting run: whatever the accepting configuration, `Goal` holds of its rows. -/

namespace CommitGolfCandidate.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling

set_option autoImplicit false

def Reach (oracle : Oracle) (c : Cfg) (Q : Cfg → Prop) : Prop :=
  (∃ d, Steps oracle c d ∧ Dead oracle img d) ∨ (∃ d, Steps1 oracle c d ∧ Q d)

theorem Reach.mono {oracle : Oracle} {c : Cfg} {Q R : Cfg → Prop} (h : Reach oracle c Q) (f : ∀ d, Q d → R d) :
    Reach oracle c R := by
  rcases h with ⟨d, s, dd⟩ | ⟨d, s, q⟩
  · exact Or.inl ⟨d, s, dd⟩
  · exact Or.inr ⟨d, s, f d q⟩

theorem Reach.bind {oracle : Oracle} {c : Cfg} {Q R : Cfg → Prop} (h : Reach oracle c Q)
    (f : ∀ d, Q d → Reach oracle d R) : Reach oracle c R := by
  rcases h with ⟨d, s, dd⟩ | ⟨d, s, q⟩
  · exact Or.inl ⟨d, s, dd⟩
  · rcases f d q with ⟨e, s', de⟩ | ⟨e, s', re⟩
    · exact Or.inl ⟨e, s.steps.trans s', de⟩
    · exact Or.inr ⟨e, s.trans s'.steps, re⟩

/-- One official step then a `Reach`. -/
theorem Reach.step {oracle : Oracle} {c d : Cfg} {R : Cfg → Prop} (h : dstep oracle img c = some d)
    (r : Reach oracle d R) : Reach oracle c R :=
  Reach.bind (Q := (· = d)) (Or.inr ⟨d, Steps1.of_step h, rfl⟩) (fun _ e => e ▸ r)

/-- At least one step to a configuration satisfying `R`. -/
theorem Reach.of_steps1 {oracle : Oracle} {c d : Cfg} {R : Cfg → Prop} (s : Steps1 oracle c d) (r : R d) :
    Reach oracle c R := Or.inr ⟨d, s, r⟩

/-- Some steps then a `Reach`. -/
theorem Reach.of_steps {oracle : Oracle} {c d : Cfg} {R : Cfg → Prop} (s : Steps oracle c d)
    (r : Reach oracle d R) : Reach oracle c R := by
  rcases r with ⟨e, s', de⟩ | ⟨e, s', re⟩
  · exact Or.inl ⟨e, s.trans s', de⟩
  · exact Or.inr ⟨e, s.trans1 s', re⟩

theorem Reach.dead {oracle : Oracle} {c : Cfg} {R : Cfg → Prop} (h : Dead oracle img c) : Reach oracle c R :=
  Or.inl ⟨c, Steps.refl oracle c, h⟩

theorem acc_none {oracle : Oracle} {c : Cfg} (h : Acc img c) : dstep oracle img c = none := by
  obtain ⟨hf, h5, -⟩ := h
  simp only [dstep, hf, h5]
  rfl

theorem dstepN_pos_none {oracle : Oracle} {c : Cfg} (h : dstep oracle img c = none) :
    ∀ k, 0 < k → dstepN oracle img k c = none
  | k + 1, _ => by rw [dstepN, h]; rfl

/-- **Cut points with rejection.** If every configuration satisfying `Inv` is accepting with
`Goal` or `Reach`es `Inv` again, then every accepting configuration reached from `Inv` has `Goal`. -/
theorem cut_reach (oracle : Oracle) (Inv : Cfg → Prop) (Goal : List PublicRow → Prop)
    (prog : ∀ c, Inv c → (Acc img c ∧ Goal c.2) ∨ Reach oracle c Inv) :
    ∀ m c d, Inv c → dstepN oracle img m c = some d → Acc img d → Goal d.2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro c d hc hm hd
  rcases prog c hc with ⟨ha, hg⟩ | ⟨e, ⟨k, hk⟩, de⟩ | ⟨e, ⟨k, hk0, hk⟩, ie⟩
  · -- `c` itself is accepting: no step leaves it
    cases m with
    | zero => cases hm; exact hg
    | succ m => rw [dstepN, acc_none ha] at hm; cases hm
  · -- a dead configuration is reached: no accepting run passes through it
    exfalso
    rcases Nat.lt_or_ge m k with hlt | hge
    · have e2 := dstepN_add (oracle := oracle) (img := img) m (k - m) c
      rw [show m + (k - m) = k by omega, hk, hm, Option.bind_some, dstepN_pos_none (acc_none hd) _ (by omega)]
        at e2
      cases e2
    · have e2 := dstepN_add (oracle := oracle) (img := img) k (m - k) c
      rw [show k + (m - k) = m by omega, hm, hk, Option.bind_some] at e2
      rcases Nat.eq_zero_or_pos (m - k) with h0 | hpos
      · rw [h0] at e2
        cases e2
        exact de.2 hd
      · rw [dstepN_pos_none de.1 _ hpos] at e2
        cases e2
  · rcases Nat.lt_or_ge m k with hlt | hge
    · exfalso
      have e2 := dstepN_add (oracle := oracle) (img := img) m (k - m) c
      rw [show m + (k - m) = k by omega, hk, hm, Option.bind_some, dstepN_pos_none (acc_none hd) _ (by omega)]
        at e2
      cases e2
    · have e2 := dstepN_add (oracle := oracle) (img := img) k (m - k) c
      rw [show k + (m - k) = m by omega, hm, hk, Option.bind_some] at e2
      exact ih (m - k) (by omega) e d ie e2.symm hd

/-- The accepted run's rows satisfy `Goal`, from the initial configuration. -/
theorem accepted_reach (oracle : Oracle) (Inv : Cfg → Prop) (Goal : List PublicRow → Prop)
    (prog : ∀ c, Inv c → (Acc img c ∧ Goal c.2) ∨ Reach oracle c Inv) (fuel : Nat) (st : MachineState)
    (init : Inv (st, [])) (h : (recorded oracle img fuel st).1.1.exit = .success) :
    Goal (recorded oracle img fuel st).1.2 := by
  obtain ⟨m, d, hm, ha, hrows⟩ := success_reaches oracle img fuel st h
  rw [← hrows]
  exact cut_reach oracle Inv Goal prog m _ d init hm ha

end CommitGolfCandidate.C7
