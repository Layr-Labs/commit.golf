import CommitGolfCandidate.A93.Accept
import CommitGolfCandidate.A93.FrontierMem

/-! # ACC: the frontier hypotheses of `AtFront93` from the mark bytes.

If the mark bytes agree with the group structure (`Marks93 s g`: `flag s n ≠ 0` iff the node is an ancestor
of a requested group, as the mark pass 13..31 writes them) and the queue is `capFrontier655 g`, then
`hT`, `hU` hold and `hsup` reduces to: marked height-15 slots hold the honest heap (record output). -/
namespace A93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C20C
open GradedParent GradedParent.C8 GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open GradedParent.P93 (capFrontier655 tMarked uMarked)
open G93 (flag value Succeeds)
open GradedTwoPermutation.Checker
set_option autoImplicit false

/-- Mark bytes = group ancestry (U, T, heights 17/16/15). -/
structure Marks93 (s : MachineState) (g : List Nat) : Prop where
  u : ∀ k, k < 5 → (flag s (16 + k) ≠ 0 ↔ uMarked g k = true)
  t : ∀ j, j < 22 → (flag s (32 + j) ≠ 0 ↔ tMarked g j = true)
  h17 : ∀ k, 128 ≤ k → k < 256 → (flag s k ≠ 0 ↔ capIsMarked g k 2 = true)
  h16 : ∀ k, 256 ≤ k → k < 512 → (flag s k ≠ 0 ↔ capIsMarked g k 1 = true)
  h15 : ∀ k, 512 ≤ k → k < 1024 → (flag s k ≠ 0 ↔ capIsMarked g k 0 = true)

theorem Marks93.hU {s : MachineState} {g : List Nat} (M : Marks93 s g) :
    ∀ k, k < 5 → flag s (16 + k) = 0 → 16 + k ∈ capFrontier655 g := by
  intro k hk z
  apply frontier_U hk
  cases e : uMarked g k
  · rfl
  · exact absurd ((M.u k hk).mpr e) (by simp [z])

theorem Marks93.hT {s : MachineState} {g : List Nat} (M : Marks93 s g) :
    ∀ j, j < 22 → flag s (32 + j) = 0 → flag s (16 + j / 5) ≠ 0 → 32 + j ∈ capFrontier655 g := by
  intro j hj z fu
  apply frontier_T hj ((M.u (j / 5) (by omega)).mp fu)
  cases e : tMarked g j
  · rfl
  · exact absurd ((M.t j hj).mpr e) (by simp [z])

/-- Unmarked needed slots are listed. -/
theorem Marks93.listed {s : MachineState} {g : List Nat} (M : Marks93 s g) :
    ∀ k, 128 ≤ k → k < 1024 → Need s k → flag s k = 0 → k ∈ capFrontier655 g := by
  intro k lo hi nd z
  have nm : ∀ (h : Nat) (P : flag s k ≠ 0 ↔ capIsMarked g k h = true), capIsMarked g k h = false := by
    intro h P
    cases e : capIsMarked g k h
    · rfl
    · exact absurd (P.mpr e) (by simp [z])
  rcases nd with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · have hc : k - 128 < 128 := by omega
    have e : 128 + (k - 128) = k := by omega
    have ht := (M.t ((k - 128) / 6) (by omega)).mp a3
    have r := frontier_17 hc ht (by rw [e]; exact nm 2 (M.h17 k lo a2))
    rwa [e] at r
  · by_cases h5 : k < 512
    · exact frontier_16 a1 h5 ((M.h17 (k / 2) (by omega) (by omega)).mp a3) (nm 1 (M.h16 k a1 h5))
    · exact frontier_15 (by omega) hi ((M.h16 (k / 2) (by omega) (by omega)).mp a3)
        (nm 0 (M.h15 k (by omega) hi))

/-- `hsup` from the marks and the record output (marked height-15 slots hold the heap). -/
theorem Marks93.hsup {s : MachineState} {g : List Nat} (M : Marks93 s g) (f : Nat → Digest)
    (rec : ∀ k, 512 ≤ k → k < 1024 → flag s k ≠ 0 → W s k = (f k).toNat) :
    ∀ k, 128 ≤ k → k < 1024 → k ∉ capFrontier655 g → Need s k → (flag s k = 0 ∨ 512 ≤ k) →
      W s k = (f k).toNat := by
  intro k lo hi nl nd c
  by_cases z : flag s k = 0
  · exact absurd (M.listed k lo hi nd z) nl
  · rcases c with c | c
    · exact absurd c z
    · exact rec k c hi z

/-- `AtFront93` with the frontier list `capFrontier655 g`, the marks and the record output instead of
`hT`/`hU`/`hsup`. -/
structure AtFrontM (o : Oracle) (D : DigestTape) (g : List Nat) (a A Q : Nat) (s : MachineState) : Prop where
  pc : At 5223 s
  r20 : s.getReg .x20 = bv a
  r21 : s.getReg .x21 = bv (a + 2 * (capFrontier655 g).length)
  al : a % 2 = 0
  hb : a + 2 * (capFrontier655 g).length ≤ 10240
  r5 : s.getReg .x5 = 0
  r8 : s.getReg .x8 = bv 4294971392
  r9 : s.getReg .x9 = bv 16384
  r15 : s.getReg .x15 = bv A
  r22 : s.getReg .x22 = bv (8 * (Q / 64))
  r23 : s.getReg .x23 = bv (Q % 64)
  q : C20B.Queue s a (capFrontier655 g)
  dec : C20E.Decoder s A Q (frontFields (hh o D) (capFrontier655 g))
  sm : ∀ n ∈ capFrontier655 g, 128 ≤ n → w2Bound (hh o D n).toNat (remBits n)
  small : ∀ k, 128 ≤ k → k < 1024 → k ∉ capFrontier655 g → w2Bound (nw s (16384 + 32 * k) 4) 46
  pad : PadOK s
  marks : Marks93 s g
  recs : ∀ k, 512 ≤ k → k < 1024 → flag s k ≠ 0 → W s k = (hh o D k).toNat
  cm : nw s 4294971392 4 = (hh o D 1).toNat

theorem AtFrontM.atFront {o : Oracle} {D : DigestTape} {g : List Nat} {a A Q : Nat} {s : MachineState}
    (h : AtFrontM o D g a A Q s) : AtFront93 o D (capFrontier655 g) a A Q s :=
  { pc := h.pc, r20 := h.r20, r21 := h.r21, al := h.al, hb := h.hb, r5 := h.r5, r8 := h.r8, r9 := h.r9,
    r15 := h.r15, r22 := h.r22, r23 := h.r23, q := h.q,
    hn := fun n hn => (GradedParent.P93.frontier655_range g n hn).2.1,
    dec := h.dec, sm := h.sm, small := h.small, pad := h.pad,
    hsup := h.marks.hsup (hh o D) h.recs, hT := h.marks.hT, hU := h.marks.hU, cm := h.cm }

/-- **Hole 2, refined remaining obligation**: the honest prefix reaches pc 5223 with the frontier
queue `capFrontier655 g`, mark bytes = group ancestry, records written, decoder at the frontier. -/
def PrefixM : Prop :=
  ∀ (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120), 0 < p.card →
    ∃ (s : MachineState) (L : List PublicRow) (D : DigestTape) (g : List Nat) (a A Q : Nat),
      Reach o (Artifact.submission.initialState .check (P93.Machine.honestCheckInputV View93 o m p salts)) s L ∧
      AtFrontM o D g a A Q s

theorem prefix_of_M (h : PrefixM) : Prefix93 := by
  intro o m p salts pos
  obtain ⟨s, L, D, g, a, A, Q, R, hs⟩ := h o m p salts pos
  exact ⟨s, L, D, capFrontier655 g, a, A, Q, R, hs.atFront⟩

theorem accepts_of_prefixM (h : PrefixM) : P93.Machine.HonestAcceptedV Artifact.submission View93 :=
  accepts_of_prefix (prefix_of_M h)

end A93
