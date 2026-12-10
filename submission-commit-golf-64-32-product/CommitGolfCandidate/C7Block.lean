import CommitGolfCandidate.C7Reach

/-! # C7: abstract runs with oracle calls, and runs that may fault

`crun oracle (a, rows) ops` runs a branch-free list of instructions on the abstract machine,
including public compression and permutation calls (`acall`), and returns the abstract state and
the rows recorded. `run_reach` connects it to the official machine: either the official machine
dies on the way (a load or store outside memory or misaligned faults, and the step has no
successor), or it reaches a state simulated by the abstract result, with exactly the abstract
rows. Only the calls need validity facts (`CValid`); loads and stores need none. -/

namespace CommitGolfCandidate.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling

set_option autoImplicit false

def isEcall : Instr → Bool
  | .ECALL => true
  | _ => false

/-- Instructions a branch-free block may contain. -/
def Op (i : Instr) : Bool := Straight i || isEcall i

/-- A public call on the abstract machine: `a3 = 0` compresses the 64 bytes at `a0`, otherwise the
200-byte permutation; the reply is written at `a2`. -/
def acall (oracle : Oracle) (a : AS) (rows : List PublicRow) : AS × List PublicRow :=
  if a.get .x13 = 0#64 then
    (⟨a.r, writeWindow a.m ((a.get .x12).toNat / 8)
        (digestWords (oracle.compression (packWords8 (window a.m ((a.get .x10).toNat / 8)))))⟩,
      rows ++ [.compression (packWords8 (window a.m ((a.get .x10).toNat / 8)))
        (oracle.compression (packWords8 (window a.m ((a.get .x10).toNat / 8))))])
  else
    (⟨a.r, writeWindow a.m ((a.get .x12).toNat / 8)
        (replyWords (oracle.permutation (packBuffer (window a.m ((a.get .x10).toNat / 8)))))⟩,
      rows ++ [.permutation (packBuffer (window a.m ((a.get .x10).toNat / 8)))
        (oracle.permutation (packBuffer (window a.m ((a.get .x10).toNat / 8))))])

/-- The register facts under which the official call is the abstract one. -/
def cvalid (a : AS) : Prop :=
  a.get .x5 = 0#64 ∧ (a.get .x10).toNat % 8 = 0 ∧ (a.get .x12).toNat % 8 = 0 ∧
    ((a.get .x13 = 0#64 ∧ a.get .x11 = 64#64 ∧ (a.get .x10).toNat / 8 + 8 ≤ 2 ^ 33 ∧
        (a.get .x12).toNat / 8 + 4 ≤ 2 ^ 33) ∨
      (a.get .x13 = 1#64 ∧ a.get .x11 = 200#64 ∧ (a.get .x10).toNat / 8 + 25 ≤ 2 ^ 33 ∧
        (a.get .x12).toNat / 8 + 25 ≤ 2 ^ 33))

def cstep (oracle : Oracle) (c : AS × List PublicRow) (i : Instr) : AS × List PublicRow :=
  match i with
  | .ECALL => acall oracle c.1 c.2
  | i => (astep c.1 i, c.2)

def crun (oracle : Oracle) (c : AS × List PublicRow) (ops : List Instr) : AS × List PublicRow :=
  ops.foldl (cstep oracle) c

def CValid (oracle : Oracle) : AS × List PublicRow → List Instr → Prop
  | _, [] => True
  | c, i :: is => (isEcall i = true → cvalid c.1) ∧ CValid oracle (cstep oracle c i) is

theorem AS.get_mk (a : AS) (m : Memory) (r : Reg) : AS.get ⟨a.r, m⟩ r = a.get r := by
  cases r <;> rfl

theorem crun_nil (oracle : Oracle) (c : AS × List PublicRow) : crun oracle c [] = c := rfl

theorem crun_cons (oracle : Oracle) (c : AS × List PublicRow) (i : Instr) (is : List Instr) :
    crun oracle c (i :: is) = crun oracle (cstep oracle c i) is := rfl

theorem crun_append (oracle : Oracle) (c : AS × List PublicRow) (xs ys : List Instr) :
    crun oracle c (xs ++ ys) = crun oracle (crun oracle c xs) ys := by
  unfold crun; rw [List.foldl_append]

theorem CValid.append {oracle : Oracle} : ∀ {c : AS × List PublicRow} {xs ys : List Instr},
    CValid oracle c xs → CValid oracle (crun oracle c xs) ys → CValid oracle c (xs ++ ys)
  | _, [], _, _, h => h
  | _, _ :: _, _, h1, h2 => ⟨h1.1, CValid.append h1.2 h2⟩

/-- A straight instruction never stops on a call. -/
theorem cstep_straight (oracle : Oracle) (c : AS × List PublicRow) {i : Instr} (h : Straight i = true) :
    cstep oracle c i = (astep c.1 i, c.2) := by
  cases i <;> first | rfl | exact absurd h (by simp [Straight])

theorem op_cases {i : Instr} (h : Op i = true) : Straight i = true ∨ i = .ECALL := by
  unfold Op at h
  cases i <;> simp_all [isEcall]

/-- A valid memory access in the official machine is a valid abstract access. -/
theorem avalid_of {st : MachineState} {a : AS} (h : Sim st a) {i : Instr} (hs : Straight i = true)
    (hv : memoryArgumentsValid st i = true) : avalid a i := by
  have M : (2 : Nat) ^ 36 = MEMORY_BYTES := rfl
  cases i <;> (try simp [Straight] at hs) <;> simp only [avalid] <;>
    simp only [memoryArgumentsValid, memAccess, accessValid, rangeValid, ea_sim h, ← M, Bool.and_eq_true,
      decide_eq_true_eq] at hv <;> first | exact hv | exact hv.1

theorem dstep_fault (oracle : Oracle) {st : MachineState} {a : AS} {rows : List PublicRow} {k : Nat} {i : Instr}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5830) (hi : C6.prog.getD k .ECALL = i)
    (hS : Straight i = true) (hv : ¬ avalid a i) : Dead oracle img (st, rows) := by
  have hf := fetch_at hpc hk hi
  have hm : memoryArgumentsValid st i = false := by
    cases e : memoryArgumentsValid st i
    · rfl
    · exact absurd (avalid_of hs hS e) hv
  refine ⟨?_, fun hacc => straight_ne hS (Option.some.inj (hf.symm.trans hacc.1))⟩
  unfold dstep
  rw [hf]
  split
  · rename_i e; cases e
  · rename_i heq; exact absurd (Option.some.inj heq) (straight_ne hS)
  · rename_i heq
    cases heq
    dsimp only
    rw [ordinary_straight st hS, hm]; rfl

theorem call_step (oracle : Oracle) {st : MachineState} {a : AS} {rows : List PublicRow} {k : Nat}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5830) (hi : C6.prog.getD k .ECALL = .ECALL)
    (hv : cvalid a) :
    ∃ st', dstep oracle img (st, rows) = some (st', (acall oracle a rows).2) ∧ Sim st' (acall oracle a rows).1 ∧
      st'.pc.toNat = 4096 + 4 * (k + 1) := by
  obtain ⟨h5, h10, h12, hc | hc⟩ := hv
  · obtain ⟨h13, h11, b10, b12⟩ := hc
    have := call_comp oracle (rows := rows) hs hpc hk hi h5 (word_of_aligned h10) h11 (word_of_aligned h12) h13 b10 b12
    simpa only [acall, h13, ↓reduceIte] using this
  · obtain ⟨h13, h11, b10, b12⟩ := hc
    have := call_perm oracle (rows := rows) hs hpc hk hi h5 (word_of_aligned h10) h11 (word_of_aligned h12) h13 b10 b12
    have n13 : ¬ a.get .x13 = 0#64 := by rw [h13]; decide
    simpa only [acall, n13, ↓reduceIte] using this

/-- **Branch-free runs.** Either the official machine dies on the way, or after exactly
`ops.length` steps it is simulated by the abstract run and has recorded exactly its rows. -/
theorem run_reach (oracle : Oracle) : ∀ (ops : List Instr) (st : MachineState) (a : AS) (rows : List PublicRow)
    (k : Nat), Sim st a → CValid oracle (a, rows) ops → ops.all Op = true → CodeAt k ops →
    k + ops.length ≤ 5830 → st.pc.toNat = 4096 + 4 * k →
    (∃ d, Steps oracle (st, rows) d ∧ Dead oracle img d) ∨
    ∃ st', dstepN oracle img ops.length (st, rows) = some (st', (crun oracle (a, rows) ops).2) ∧
      Sim st' (crun oracle (a, rows) ops).1 ∧ st'.pc.toNat = 4096 + 4 * (k + ops.length)
  | [], st, a, rows, k, hs, _, _, _, _, hpc => Or.inr ⟨st, rfl, hs, by simpa using hpc⟩
  | i :: is, st, a, rows, k, hs, hv, hO, hc, hk, hpc => by
    have hO' : Op i = true ∧ is.all Op = true := by simpa using hO
    have hi : C6.prog.getD k .ECALL = i := by simpa using hc 0 (by simp)
    have hk' : k + 1 + is.length ≤ 5830 := by simp at hk; omega
    have hc' : CodeAt (k + 1) is := fun j hj => by
      have := hc (j + 1) (by simp; omega)
      rw [show k + (j + 1) = k + 1 + j by omega] at this
      simpa using this
    -- one step, then the rest
    have tail : ∀ (st1 : MachineState) (c1 : AS × List PublicRow), dstep oracle img (st, rows) = some (st1, c1.2) → Sim st1 c1.1 →
        st1.pc.toNat = 4096 + 4 * (k + 1) → c1 = cstep oracle (a, rows) i →
        (∃ d, Steps oracle (st, rows) d ∧ Dead oracle img d) ∨
        ∃ st', dstepN oracle img (i :: is).length (st, rows) = some (st', (crun oracle (a, rows) (i :: is)).2) ∧
          Sim st' (crun oracle (a, rows) (i :: is)).1 ∧ st'.pc.toNat = 4096 + 4 * (k + (i :: is).length) := by
      intro st1 c1 e1 hs1 hpc1 hc1
      obtain ⟨c1a, c1b⟩ := c1
      rcases run_reach oracle is st1 c1a c1b (k + 1) hs1 (by rw [hc1]; exact hv.2) hO'.2 hc' hk' hpc1 with
        ⟨d, ⟨m, hm⟩, dd⟩ | ⟨st', e, hs', hpc'⟩
      · exact Or.inl ⟨d, ⟨m + 1, by rw [dstepN, e1, Option.bind_some]; exact hm⟩, dd⟩
      · have ec : crun oracle (a, rows) (i :: is) = crun oracle (c1a, c1b) is := by rw [crun_cons, hc1]
        rw [ec]
        refine Or.inr ⟨st', ?_, hs', by rw [hpc']; simp; omega⟩
        rw [List.length_cons, dstepN, e1, Option.bind_some]
        exact e
    rcases op_cases hO'.1 with hS | rfl
    · by_cases hva : avalid a i
      · exact tail _ (astep a i, rows) (dstep_straight oracle hs hpc (by omega) hi hS hva) (sim_step hs hS hva)
          (by rw [straight_pc hS]; exact pc_next hpc (by omega)) (cstep_straight oracle (a, rows) hS).symm
      · exact Or.inl ⟨(st, rows), Steps.refl oracle _, dstep_fault oracle hs hpc (by omega) hi hS hva⟩
    · obtain ⟨st1, e1, hs1, hpc1⟩ := call_step oracle (rows := rows) hs hpc (by omega) hi (hv.1 rfl)
      exact tail st1 (acall oracle a rows) e1 hs1 hpc1 rfl

/-! ### Configurations at a word, and `Reach` combinators -/

/-- The configuration is at word `k`, simulated by an abstract state satisfying `P`. -/
def At (k : Nat) (P : AS → List PublicRow → Prop) (c : Cfg) : Prop :=
  ∃ a, Sim c.1 a ∧ c.1.pc.toNat = 4096 + 4 * k ∧ P a c.2

theorem At.mono {k : Nat} {P Q : AS → List PublicRow → Prop} {c : Cfg} (h : At k P c)
    (f : ∀ a rows, P a rows → Q a rows) : At k Q c := by
  obtain ⟨a, hs, hpc, hp⟩ := h
  exact ⟨a, hs, hpc, f _ _ hp⟩

/-- A non-empty branch-free block from word `k`, then `R`. -/
theorem reach_run (oracle : Oracle) {ops : List Instr} {st : MachineState} {a : AS} {rows : List PublicRow}
    {k : Nat} {R : Cfg → Prop} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hO : ops.all Op = true)
    (hc : CodeAt k ops) (hk : k + ops.length ≤ 5830) (hne : 0 < ops.length) (hv : CValid oracle (a, rows) ops)
    (hR : ∀ st', Sim st' (crun oracle (a, rows) ops).1 → st'.pc.toNat = 4096 + 4 * (k + ops.length) →
      R (st', (crun oracle (a, rows) ops).2)) : Reach oracle (st, rows) R := by
  rcases run_reach oracle ops st a rows k hs hv hO hc hk hpc with ⟨d, s, dd⟩ | ⟨st', e, hs', hpc'⟩
  · exact Or.inl ⟨d, s, dd⟩
  · exact Or.inr ⟨_, ⟨ops.length, hne, e⟩, hR st' hs' hpc'⟩

/-- A branch-free block from word `k`, then a `Reach` from its end. -/
theorem reach_run_then (oracle : Oracle) {ops : List Instr} {st : MachineState} {a : AS} {rows : List PublicRow}
    {k : Nat} {R : Cfg → Prop} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hO : ops.all Op = true)
    (hc : CodeAt k ops) (hk : k + ops.length ≤ 5830) (hv : CValid oracle (a, rows) ops)
    (hR : ∀ st', Sim st' (crun oracle (a, rows) ops).1 → st'.pc.toNat = 4096 + 4 * (k + ops.length) →
      Reach oracle (st', (crun oracle (a, rows) ops).2) R) : Reach oracle (st, rows) R := by
  rcases run_reach oracle ops st a rows k hs hv hO hc hk hpc with ⟨d, s, dd⟩ | ⟨st', e, hs', hpc'⟩
  · exact Or.inl ⟨d, s, dd⟩
  · exact Reach.of_steps ⟨ops.length, e⟩ (hR st' hs' hpc')

/-- A conditional branch, as a `Reach` from both successors. -/
theorem reach_br (oracle : Oracle) {st : MachineState} {a : AS} {rows : List PublicRow} {R : Cfg → Prop}
    {cond : Bool} {off : BitVec 13}
    (hd : dstep oracle img (st, rows) = some (st.setPC (if cond then st.pc + signExtend13 off else st.pc + 4), rows))
    (hs : Sim st a) (ht : cond = true → Reach oracle ((st.setPC (st.pc + signExtend13 off)), rows) R)
    (hf : cond = false → Reach oracle ((st.setPC (st.pc + 4)), rows) R) : Reach oracle (st, rows) R := by
  have _ := hs
  cases cond with
  | true => exact Reach.step (by rw [hd]; rfl) (ht rfl)
  | false => exact Reach.step (by rw [hd]; rfl) (hf rfl)

end CommitGolfCandidate.C7
