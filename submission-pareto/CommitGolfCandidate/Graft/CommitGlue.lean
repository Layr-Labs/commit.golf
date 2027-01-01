import CommitGolfCandidate.Graft.Hiding
import CommitGolfCandidate.C18.Trapdoor

/-! Commit value side of the graft (build A, f2349aa1 layout: trapdoor at 2^33).

* `GraftInv` is the trapdoor invariant handed to the opener: the leaf-digest row at trapdoor + 2^29, the stored
  heap nodes `0 < n < 2^19` at trapdoor + 32 n (f2349aa1 `Fits.high/low` verbatim: right children of hardened
  parents only up to `drop240`), and the 192-bit key at trapdoor + 0x50000000 + 8.
* `commit_meaning_of_keyed`: a commit run that first draws one uniform key and is then deterministic per key gives
  `GraftCommitMeaning`.
* `LeafGood` is the hand-off between the rival leaf tile (yukonautominer b25c6dcf, words 22..90199) and our tree
  phases (sean-regents f2349aa1 group tile and upper phase, from word 90200): the machine sits at the group
  prepath, the row holds the rival leaf digests and the key block is intact.
* `commit_meaning_of_phases` composes the three phase statements (prologue, leaf, tree). -/

namespace CommitGolfCandidate.Graft
open CommitGolf OracleComp CommitGolfCandidate
open CommitGolfCandidate.Permutation.NonceChain (Key)
open CommitGolf.Riscv RiscvZkvm.Rv64

set_option autoImplicit false

local instance graftCommitDiscrete {α : Type} : MeasurableSpace α := ⊤

/-- Byte offsets inside the trapdoor (f2349aa1 layout). -/
def rowOffset (i : Nat) : Nat := 536870912 + 32 * i
def keyOffset : Nat := 1342177280 + 8
/-- Absolute addresses (trapdoor = 2^33). -/
def trapdoorBase : Nat := 8589934592
def rowAddr (i : Nat) : Nat := trapdoorBase + rowOffset i
def keyAddr : Nat := trapdoorBase + keyOffset

/-- Trapdoor invariant: what the opener reads. -/
structure GraftInv {w : Nat} (o : Oracle) (m : Message) (k : Key) (td : BitVec w) : Prop where
  row : ∀ i : Index, td.extractLsb' (8 * rowOffset i.val) 256 = graftDigests o m k i
  high : ∀ n, 0 < n → n < 524288 → ¬ GradedTwoPermutation.Sampling.C18.TagClass n →
    td.extractLsb' (8 * (32 * n)) 256 = graftHeap o m k n
  low : ∀ n, 0 < n → n < 524288 →
    GradedParent.C2.T.drop240 (td.extractLsb' (8 * (32 * n)) 256) =
      GradedParent.C2.T.drop240 (graftHeap o m k n)
  key : td.extractLsb' (8 * keyOffset) 192 = k

/-- The invariant at the type of `s.scheme.Trapdoor`. -/
def Inv (s : Submission) : Oracle → Message → Key → s.scheme.Trapdoor → Prop :=
  fun o m k td => GraftInv o m k td

/-! ### One key, then deterministic -/

theorem commit_meaning_of_keyed (s : Submission)
    (F : Message → Key → OracleComp World (Commitment × s.scheme.Trapdoor))
    (prologue : ∀ m, s.scheme.commit m =
      (liftM ($ᵗ Key : ProbComp Key) : OracleComp World Key) >>= F m)
    (det : ∀ o m k, ∃ td : s.scheme.Trapdoor,
      (fixedOracleRun o (F m k) =ᵈ (pure (graftRoot o m k, td) : ProbComp (Commitment × s.scheme.Trapdoor))) ∧
      Inv s o m k td) :
    GraftCommitMeaning s (Inv s) := by
  intro o m
  choose trap run inv using det o m
  refine ⟨trap, ?_, inv⟩
  rw [prologue m]
  have coins : fixedOracleRun o ((liftM ($ᵗ Key : ProbComp Key) : OracleComp World Key) >>= F m) =
      (($ᵗ Key : ProbComp Key) >>= fun k => fixedOracleRun o (F m k)) := by
    simp only [fixedOracleRun, oracle_run_coins_bind, map_bind]
  rw [coins]
  apply EvalDistEq.bind_right
  intro k
  exact run k

/-! ### Leaf / tree hand-off -/

/-- Word index of the group prepath in build A's commit image. -/
def groupPrepathWord : Nat := 90200

/-- State after the rival leaf tile, at the first word of our group prepath. -/
structure LeafGood (o : Oracle) (m : Message) (k : Key) (st : MachineState) : Prop where
  pc : st.pc = BitVec.ofNat 64 (4096 + 4 * groupPrepathWord)
  selector : st.getReg .x5 = 0
  out : st.getReg .x8 = 4294971392
  heap : st.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  row : ∀ i : Index, readBuffer st (rowAddr i.val) 32 = graftDigests o m k i
  key : readBuffer st keyAddr 24 = k
  /-- Bytes 32..63 are zero (padding hashed by the f2349aa1 upper phase, `C20A.Record.pad`). -/
  pad : readBuffer st 32 32 = 0

/-- Composition of the phases. `L o m k` is the machine state at the leaf/tree boundary and `T` is the rest of
the commit run from such a state (whatever charges it carries: `readCommit` only reads the final state).
* `prologue`: the run draws the key and continues deterministically into the leaf tile,
* `leaf`: for a fixed oracle the run from the key-ready state equals the rest of the run from `L o m k`,
* `good`: `L o m k` satisfies `LeafGood`,
* `tree`: from any `LeafGood` state the rest of the run publishes the graft root and a trapdoor with `GraftInv`. -/
theorem commit_meaning_of_phases (s : Submission)
    (F : Message → Key → OracleComp World Execution)
    (L : Oracle → Message → Key → MachineState)
    (T : MachineState → OracleComp World Execution)
    (prologue : ∀ m, s.run .commit m = (liftM ($ᵗ Key : ProbComp Key) : OracleComp World Key) >>= F m)
    (leaf : ∀ o m k,
      fixedOracleRun o (s.readCommit <$> F m k : OracleComp World (Commitment × s.scheme.Trapdoor)) =
        fixedOracleRun o (s.readCommit <$> T (L o m k) : OracleComp World (Commitment × s.scheme.Trapdoor)))
    (good : ∀ o m k, LeafGood o m k (L o m k))
    (tree : ∀ o m k st, LeafGood o m k st → ∃ td : s.scheme.Trapdoor,
      (fixedOracleRun o (s.readCommit <$> T st : OracleComp World (Commitment × s.scheme.Trapdoor)) =ᵈ
        (pure (graftRoot o m k, td) : ProbComp (Commitment × s.scheme.Trapdoor))) ∧ Inv s o m k td) :
    GraftCommitMeaning s (Inv s) := by
  apply commit_meaning_of_keyed s (fun m k => (s.readCommit <$> F m k : OracleComp World (Commitment × s.scheme.Trapdoor)))
  · intro m
    change s.readCommit <$> s.run .commit m = _
    rw [prologue m, map_bind]
    rfl
  · intro o m k
    obtain ⟨td, run, inv⟩ := tree o m k (L o m k) (good o m k)
    exact ⟨td, by rw [leaf o m k]; exact run, inv⟩

end CommitGolfCandidate.Graft
