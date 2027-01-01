import CommitGolfCandidate.A93.Honest93
import CommitGolfCandidate.C19B.Empty
import CommitGolfCandidate.P93.Machines93
import CommitGolfCandidate.P93.Codec
import CommitGolfCandidate.C20E.Load

/-! # ACC: hole 2 (`HonestAcceptedV submission View93`) reduced to the honest prefix `Prefix93`.

`accepts_of_prefix (h : Prefix93) : P93.Machine.HonestAcceptedV Artifact.submission View93`.
`Prefix93` says: for every nonempty honest P93 check input, the check run reaches pc 5223 (start of the
frontier reader) in a state satisfying the hypotheses of `border93_honest` (proof size: `honest_size93`). Everything after pc 5223 is proved (A93/*), and the empty case uses CHECK's `C19B.check_empty_run`. -/
namespace A93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C20C
open C20B (fastBits slowBits proofBase slowBase)
open GradedParent GradedParent.C8 GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open GradedTwoPermutation.Checker
open G93 (flag value Succeeds)
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The P93 honest view (`Solution.View93`). -/
abbrev View93 : TranscriptView120 := GradedParent.P93.honestView93 GradedParent.P93.builder93

/-- The machine state at pc 5223 has everything `border93_honest` needs. -/
structure AtFront93 (o : Oracle) (D : DigestTape) (ns : List Nat) (a A Q : Nat) (s : MachineState) : Prop where
  pc : At 5223 s
  r20 : s.getReg .x20 = bv a
  r21 : s.getReg .x21 = bv (a + 2 * ns.length)
  al : a % 2 = 0
  hb : a + 2 * ns.length ≤ 10240
  r5 : s.getReg .x5 = 0
  r8 : s.getReg .x8 = bv 4294971392
  r9 : s.getReg .x9 = bv 16384
  r15 : s.getReg .x15 = bv A
  r22 : s.getReg .x22 = bv (8 * (Q / 64))
  r23 : s.getReg .x23 = bv (Q % 64)
  q : C20B.Queue s a ns
  hn : ∀ n ∈ ns, n < 1024
  dec : C20E.Decoder s A Q (frontFields (hh o D) ns)
  sm : ∀ n ∈ ns, 128 ≤ n → w2Bound (hh o D n).toNat (remBits n)
  small : ∀ k, 128 ≤ k → k < 1024 → k ∉ ns → w2Bound (nw s (16384 + 32 * k) 4) 46
  pad : PadOK s
  hsup : ∀ k, 128 ≤ k → k < 1024 → k ∉ ns → Need s k → (flag s k = 0 ∨ 512 ≤ k) →
    W s k = (hh o D k).toNat
  hT : ∀ j, j < 22 → flag s (32 + j) = 0 → flag s (16 + j / 5) ≠ 0 → 32 + j ∈ ns
  hU : ∀ k, k < 5 → flag s (16 + k) = 0 → 16 + k ∈ ns
  cm : nw s 4294971392 4 = (hh o D 1).toNat

theorem AtFront93.succeeds {o : Oracle} {D : DigestTape} {ns : List Nat} {a A Q : Nat} {s : MachineState}
    (h : AtFront93 o D ns a A Q s) : Succeeds o s :=
  border93_honest o D ns h.pc h.r20 h.r21 h.al h.hb h.r5 h.r8 h.r9 h.r15 h.r22 h.r23 h.q h.hn h.dec h.sm
    h.small h.pad h.hsup h.hT h.hU h.cm

/-- The honest P93 proof fits the check image's proof-size limit (any number of positions). -/
theorem honest_size93 (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120) :
    (P93.Machine.honestCheckInputV View93 o m p salts).proof.length ≤ Artifact.submission.sizes.proof := by
  change (GradedParent.P93.c4Proof93 _ p _).length ≤ _
  change _ ≤ 8589934592
  by_cases z : p.card = 0
  · unfold GradedParent.P93.c4Proof93; rw [if_pos z]; simp
  rw [GradedParent.P93.exact_bytes93 _ _ _ z]
  have c := C20E.card_bound p
  have hW := GradedParent.P93.frontier655_words_le (sortedGroups p)
  have hR := GradedParent.P93.frontier655_rem_le (sortedGroups p)
  unfold GradedParent.P93.splitLength93
  omega

/-- The honest P93 payload: records (index order) then the cap frontier. -/
def payload93 (heap : Nat → Digest) (p : Positions) (salts : {i : Index // i ∈ p} → BitVec 128) : Fields :=
  (p.attach.sort (fun i j => i.val ≤ j.val)).flatMap
    (fun index => GradedParent.P93.positionFields93 heap index.val (salts index)) ++
  GradedParent.P93.frontierFields93 heap p

/-- The decoder of the initial check state of an honest P93 input (R1 `honest_decoder` analogue). -/
theorem honest_decoder93 (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120)
    (pos : 0 < p.card) :
    ∃ heap : Nat → Digest,
      (P93.Machine.honestCheckInputV View93 o m p salts).commitment = heap 1 ∧
      C20E.Decoder (Artifact.submission.initialState .check (P93.Machine.honestCheckInputV View93 o m p salts))
        proofBase (8 * slowBase (payload93 heap p (fun i => salts i.val)))
        (payload93 heap p (fun i => salts i.val)) := by
  refine ⟨GradedParent.P93.heap93 o.compression _ (GradedParent.P93.tape93 o.compression _ m salts), rfl,
    C20E.decoder_init _ _ ?_ (honest_size93 o m p salts)⟩
  change GradedParent.P93.c4Proof93 _ p _ = _
  unfold GradedParent.P93.c4Proof93
  rw [if_neg (by omega)]
  rfl

/-- **The remaining obligation for hole 2**: the honest prefix (pc 0 → 5223: entry, mark pass, DFS
frontier list, size check, record loop). -/
def Prefix93 : Prop :=
  ∀ (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120), 0 < p.card →
    ∃ (s : MachineState) (L : List PublicRow) (D : DigestTape) (ns : List Nat) (a A Q : Nat),
      Reach o (Artifact.submission.initialState .check (P93.Machine.honestCheckInputV View93 o m p salts)) s L ∧
      AtFront93 o D ns a A Q s

theorem empty_accepts93 (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120)
    (z : p.card = 0) :
    (checkObservation Artifact.submission o (P93.Machine.honestCheckInputV View93 o m p salts)).1.1.exit
      = .success := by
  have h : (P93.Machine.honestCheckInputV View93 o m p salts).proof = [] := by
    simp only [P93.Machine.honestCheckInputV, View93, GradedParent.P93.honestView93,
      GradedParent.P93.builder93, GradedParent.P93.c4Proof93, z, ↓reduceIte]
  obtain ⟨n, eq⟩ := C19B.check_empty_run (P93.Machine.honestCheckInputV View93 o m p salts) z h
  have erase := congrArg Prod.fst (check_record_erase o
    (Artifact.submission.run .check (P93.Machine.honestCheckInputV View93 o m p salts)))
  dsimp only at erase
  unfold checkObservation
  rw [erase, eq, check_evaluation_pure]

/-- **Hole 2 from the honest prefix.** -/
theorem accepts_of_prefix (h : Prefix93) : P93.Machine.HonestAcceptedV Artifact.submission View93 := by
  intro o m p salts
  by_cases z : p.card = 0
  · exact empty_accepts93 o m p salts z
  obtain ⟨s, L, D, ns, a, A, Q, R, hs⟩ := h o m p salts (by omega)
  exact observation_of_wp o _ (honest_size93 o m p salts) (Q := fun e _ => e = .success) (wp_reach R hs.succeeds)

end A93
