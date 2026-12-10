import CommitGolfCandidate.C7Main

/-! # C9 Phase C: forward execution (`Go`) for honest acceptance

C7 reasons about the check image with `Reach` (dead or progress), which suffices for binding. Honest
acceptance needs the converse: the machine *does* reach the accepting halt. `Go oracle c Q` says the
deterministic official step relation (`C7.dstep`) leads from `c` to a configuration satisfying `Q`.
The combinators mirror C7's, without a dead alternative: branch-free runs need every memory access to
be valid (`CAV`), and conditional branches are followed through both successors exactly as in C7.

`exit_of_steps` turns a step path to an accepting halt into the recorded execution's exit at every
fuel: success if the path is shorter than the fuel, unfinished otherwise. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7

set_option autoImplicit false

/-- From `c` the official machine reaches a configuration satisfying `Q`. -/
def Go (oracle : Oracle) (c : Cfg) (Q : Cfg → Prop) : Prop := ∃ d, Steps oracle c d ∧ Q d

theorem Go.done {oracle : Oracle} {c : Cfg} {Q : Cfg → Prop} (h : Q c) : Go oracle c Q :=
  ⟨c, Steps.refl oracle c, h⟩

theorem Go.mono {oracle : Oracle} {c : Cfg} {Q R : Cfg → Prop} (h : Go oracle c Q) (f : ∀ d, Q d → R d) :
    Go oracle c R := by
  obtain ⟨d, s, q⟩ := h
  exact ⟨d, s, f d q⟩

theorem Go.bind {oracle : Oracle} {c : Cfg} {Q R : Cfg → Prop} (h : Go oracle c Q)
    (f : ∀ d, Q d → Go oracle d R) : Go oracle c R := by
  obtain ⟨d, s, q⟩ := h
  obtain ⟨e, s', r⟩ := f d q
  exact ⟨e, s.trans s', r⟩

theorem Go.of_steps {oracle : Oracle} {c d : Cfg} {R : Cfg → Prop} (s : Steps oracle c d) (r : Go oracle d R) :
    Go oracle c R := by
  obtain ⟨e, s', re⟩ := r
  exact ⟨e, s.trans s', re⟩

theorem Go.step {oracle : Oracle} {c d : Cfg} {R : Cfg → Prop} (h : dstep oracle img c = some d) (r : Go oracle d R) :
    Go oracle c R :=
  Go.of_steps (Steps1.of_step h).steps r

/-! ### Branch-free runs with valid accesses -/

/-- Every straight instruction of the run has a valid access and every `ECALL` a valid oracle call. -/
def CAV (oracle : Oracle) : AS × List PublicRow → List Instr → Prop
  | _, [] => True
  | c, i :: is => (Straight i = true → avalid c.1 i) ∧ (isEcall i = true → cvalid c.1) ∧
      CAV oracle (cstep oracle c i) is

theorem CAV.append {oracle : Oracle} : ∀ {c : AS × List PublicRow} {xs ys : List Instr},
    CAV oracle c xs → CAV oracle (crun oracle c xs) ys → CAV oracle c (xs ++ ys)
  | _, [], _, _, h2 => h2
  | c, i :: is, ys, ⟨h1, h2, h3⟩, h4 => ⟨h1, h2, CAV.append (c := cstep oracle c i) h3 (by rwa [crun_cons] at h4)⟩

theorem CAV.left {oracle : Oracle} : ∀ {c : AS × List PublicRow} {xs ys : List Instr},
    CAV oracle c (xs ++ ys) → CAV oracle c xs
  | _, [], _, _ => trivial
  | _, _ :: _, _, ⟨h1, h2, h3⟩ => ⟨h1, h2, CAV.left h3⟩

theorem CAV.right {oracle : Oracle} : ∀ {c : AS × List PublicRow} {xs ys : List Instr},
    CAV oracle c (xs ++ ys) → CAV oracle (crun oracle c xs) ys
  | _, [], _, h => h
  | c, i :: is, ys, ⟨_, _, h3⟩ => by rw [crun_cons]; exact CAV.right (c := cstep oracle c i) h3

/-- Straight runs: validity of every access along the abstract run. -/
theorem cav_of_avalid (oracle : Oracle) : ∀ (ops : List Instr) (a : AS) (rows : List PublicRow),
    ops.all Straight = true → AValid a ops → CAV oracle (a, rows) ops
  | [], _, _, _, _ => trivial
  | i :: is, a, rows, h, ⟨hv, hvs⟩ => by
    have h' : Straight i = true ∧ is.all Straight = true := by simpa using h
    refine ⟨fun _ => hv, fun e => ?_, ?_⟩
    · cases i <;> simp_all [isEcall, Straight]
    · rw [cstep_straight oracle _ h'.1]
      exact cav_of_avalid oracle is _ rows h'.2 hvs

/-- **Branch-free runs without faults.** After exactly `ops.length` steps the machine is simulated
by the abstract run and has recorded exactly its rows. -/
theorem run_go (oracle : Oracle) : ∀ (ops : List Instr) (st : MachineState) (a : AS) (rows : List PublicRow)
    (k : Nat), Sim st a → CAV oracle (a, rows) ops → ops.all Op = true → CodeAt k ops →
    k + ops.length ≤ 5830 → st.pc.toNat = 4096 + 4 * k →
    ∃ st', dstepN oracle img ops.length (st, rows) = some (st', (crun oracle (a, rows) ops).2) ∧
      Sim st' (crun oracle (a, rows) ops).1 ∧ st'.pc.toNat = 4096 + 4 * (k + ops.length)
  | [], st, a, rows, k, hs, _, _, _, _, hpc => ⟨st, rfl, hs, by simpa using hpc⟩
  | i :: is, st, a, rows, k, hs, hv, hO, hc, hk, hpc => by
    have hO' : Op i = true ∧ is.all Op = true := by simpa using hO
    have hi : C6.prog.getD k .ECALL = i := by simpa using hc 0 (by simp)
    have hk' : k + 1 + is.length ≤ 5830 := by simp at hk; omega
    have hc' : CodeAt (k + 1) is := fun j hj => by
      have := hc (j + 1) (by simp; omega)
      rw [show k + (j + 1) = k + 1 + j by omega] at this
      simpa using this
    have tail : ∀ (st1 : MachineState) (c1 : AS × List PublicRow), dstep oracle img (st, rows) = some (st1, c1.2) →
        Sim st1 c1.1 → st1.pc.toNat = 4096 + 4 * (k + 1) → c1 = cstep oracle (a, rows) i →
        ∃ st', dstepN oracle img (i :: is).length (st, rows) = some (st', (crun oracle (a, rows) (i :: is)).2) ∧
          Sim st' (crun oracle (a, rows) (i :: is)).1 ∧ st'.pc.toNat = 4096 + 4 * (k + (i :: is).length) := by
      intro st1 c1 e1 hs1 hpc1 hc1
      obtain ⟨c1a, c1b⟩ := c1
      obtain ⟨st', e, hs', hpc'⟩ := run_go oracle is st1 c1a c1b (k + 1) hs1 (by rw [hc1]; exact hv.2.2) hO'.2 hc'
        hk' hpc1
      have ec : crun oracle (a, rows) (i :: is) = crun oracle (c1a, c1b) is := by rw [crun_cons, hc1]
      rw [ec]
      refine ⟨st', ?_, hs', by rw [hpc']; simp; omega⟩
      rw [List.length_cons, dstepN, e1, Option.bind_some]
      exact e
    rcases op_cases hO'.1 with hS | rfl
    · have hva := hv.1 hS
      exact tail _ (astep a i, rows) (dstep_straight oracle hs hpc (by omega) hi hS hva) (sim_step hs hS hva)
        (by rw [straight_pc hS]; exact pc_next hpc (by omega)) (cstep_straight oracle (a, rows) hS).symm
    · obtain ⟨st1, e1, hs1, hpc1⟩ := call_step oracle (rows := rows) hs hpc (by omega) hi (hv.2.1 rfl)
      exact tail st1 (acall oracle a rows) e1 hs1 hpc1 rfl

/-- A branch-free block from word `k`, then `R` at its end. -/
theorem go_run (oracle : Oracle) {ops : List Instr} {st : MachineState} {a : AS} {rows : List PublicRow}
    {k : Nat} {R : Cfg → Prop} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hO : ops.all Op = true)
    (hc : CodeAt k ops) (hk : k + ops.length ≤ 5830) (hv : CAV oracle (a, rows) ops)
    (hR : ∀ st', Sim st' (crun oracle (a, rows) ops).1 → st'.pc.toNat = 4096 + 4 * (k + ops.length) →
      Go oracle (st', (crun oracle (a, rows) ops).2) R) : Go oracle (st, rows) R := by
  obtain ⟨st', e, hs', hpc'⟩ := run_go oracle ops st a rows k hs hv hO hc hk hpc
  exact Go.of_steps ⟨ops.length, e⟩ (hR st' hs' hpc')

/-- A straight block from word `k`, then `R` at its end. -/
theorem go_arun (oracle : Oracle) {ops : List Instr} {st : MachineState} {a : AS} {rows : List PublicRow}
    {k : Nat} {R : Cfg → Prop} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hS : ops.all Straight = true)
    (hc : CodeAt k ops) (hk : k + ops.length ≤ 5830) (hv : AValid a ops)
    (hR : ∀ st', Sim st' (arun a ops) → st'.pc.toNat = 4096 + 4 * (k + ops.length) → Go oracle (st', rows) R) :
    Go oracle (st, rows) R := by
  obtain ⟨st', e, hs', hpc'⟩ := run_abs oracle ops st a rows k hs hv hS hc hk hpc
  exact Go.of_steps ⟨ops.length, e⟩ (hR st' hs' hpc')

/-- A conditional branch: `Go` from both successors. -/
theorem go_br (oracle : Oracle) {st : MachineState} {rows : List PublicRow} {R : Cfg → Prop}
    {cond : Bool} {off : BitVec 13}
    (hd : dstep oracle img (st, rows) = some (st.setPC (if cond then st.pc + signExtend13 off else st.pc + 4), rows))
    (ht : cond = true → Go oracle ((st.setPC (st.pc + signExtend13 off)), rows) R)
    (hf : cond = false → Go oracle ((st.setPC (st.pc + 4)), rows) R) : Go oracle (st, rows) R := by
  cases cond with
  | true => exact Go.step (by rw [hd]; rfl) (ht rfl)
  | false => exact Go.step (by rw [hd]; rfl) (hf rfl)

/-! ### From a step path to the recorded exit -/

theorem rec_zero (oracle : Oracle) (img' : Image) (st : MachineState) :
    (recorded oracle img' 0 st).1.1.exit = .unfinished := by
  simp only [recorded, execute, recorded_pure]

/-- **Exit of a recorded execution with an accepting step path.** -/
theorem exit_of_steps (oracle : Oracle) (img' : Image) :
    ∀ (m : Nat) (st : MachineState) (rows : List PublicRow) (d : Cfg), dstepN oracle img' m (st, rows) = some d →
      Acc img' d → ∀ n, (recorded oracle img' n st).1.1.exit = if m < n then .success else .unfinished
  | 0, st, rows, d, hm, ha, n => by
    simp only [dstepN, Option.some.injEq] at hm
    subst hm
    obtain ⟨hf, h1, h10⟩ := ha
    cases n with
    | zero => rw [rec_zero]; rfl
    | succ n =>
      have h5 : st.getReg .x5 ≠ 0 := by rw [h1]; decide
      rw [rec_halt hf h5 h1]
      simp only [h10, ite_true]
      rfl
  | m + 1, st, rows, d, hm, ha, n => by
    rw [dstepN_succ] at hm
    obtain ⟨c1, e1, hm1⟩ := hm
    cases n with
    | zero => rw [rec_zero]; rfl
    | succ n =>
      unfold dstep at e1
      split at e1
      · cases e1
      · rename_i hf
        dsimp only at e1
        split at e1
        · rename_i h5
          split at e1
          · cases e1
          · rename_i q hq
            cases e1
            rw [rec_call hf h5 hq]
            show ((recorded oracle img' n _).1.1.charge _ _).exit = _
            rw [charge_exit, exit_of_steps oracle img' m _ _ d hm1 ha n]
            simp only [Nat.add_lt_add_iff_right]
        · cases e1
      · rename_i i hi hf
        cases hn : ordinaryStep st i with
        | none => rw [hn] at e1; cases e1
        | some nxt =>
          rw [hn] at e1
          cases e1
          rw [rec_ord hf (fun e => hi e)]
          simp only [hn]
          show ((recorded oracle img' n nxt).1.1.charge _ _).exit = _
          rw [charge_exit, exit_of_steps oracle img' m _ _ d hm1 ha n]
          simp only [Nat.add_lt_add_iff_right]

/-- An accepting path from the initial configuration and termination give success. -/
theorem success_of_go (oracle : Oracle) (fuel : Nat) (st : MachineState) (h : Go oracle (st, []) (Acc img))
    (fin : (recorded oracle img fuel st).1.1.exit ≠ .unfinished) :
    (recorded oracle img fuel st).1.1.exit = .success := by
  obtain ⟨d, ⟨m, hm⟩, ha⟩ := h
  have e := exit_of_steps oracle img m st [] d hm ha fuel
  rw [e] at fin ⊢
  split
  · rfl
  · rename_i hlt; rw [ite_eq_right hlt] at fin; exact absurd rfl fin

end CommitGolfCandidate.C9
