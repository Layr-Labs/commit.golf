import CommitGolfCandidate.W64C7OpeningFixed
import CommitGolfCandidate.W64C7Commit
import CommitGolfCandidate.W64C7FormatReal

/-! # Opening Law, Honest Transcript Equality, and Hiding for `W64-C7+d14+d8`

Proves:
- `c7_empty_fixed` & `c7_empty_resources` (`p.card = 0`, 11 instructions exact on `Artifact.openingCode`)
- `c7_opening_fixed` & `c7_opening_resources` (ALL `p : Positions`)
- `c7_tagRows` (`W64.replayHeap` agrees with `QuartetCommit.physicalHeap` on touched nodes,
  preserving `C7Retained` on untouched nodes — zero dependence on `W64.Retained.nodes`)
- `c7_proofOf_honest` (`c7ProofOf` matches `(Quartet.honestView c7BuilderReal ...).2` byte-for-byte)
- `c7_linked_refines_real` & `c7_hiding : Artifact.submission.scheme.Hiding HIDING_ERROR`
-/
namespace CommitGolfCandidate.W64C7.OpenLaw
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.Sampling.Quartet
open TwoPermutationPrototype.GroupedOpening (virtualTd keyOf)
open TwoPermutationPrototype.Grouped (trapdoorGroupReply)
open TwoPermutationPrototype.Grouped (wordPC)
open CommitGolfCandidate.W64C7.Format CommitGolfCandidate.W64C7.FormatReal
open CommitGolfCandidate.W64C7.OpenFixed CommitGolfCandidate.W64C7.Commit

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] ArtifactEncoding.decode execute TwoPermutationPrototype.GroupedOpening.virtualTd
  QuartetCommit.physicalHeap W64.virtual W64.replayHeap

/-! ### Empty opening (`p.card = 0`) -/

private abbrev oimg : Image := Artifact.submission.image .opening
private def epcs : List Nat := [0, 12330, 12498, 12499, 1, 2, 3, 709, 710, 711, 712]
private def eops : List Instr :=
  [.JAL .x0 49320, .BEQ .x16 .x0 672, .ADDI .x20 .x15 0, .JAL .x0 2047160,
   .ADDI .x21 .x15 0, .BNE .x16 .x0 2844, .JAL .x0 2824, .SUB .x11 .x21 .x20,
   .ADDI .x5 .x0 1, .ADDI .x10 .x0 0, .ECALL]
private def epref (s : MachineState) (i : Nat) := (eops.take i).foldl execInstrBr s
private def eword (j : Nat) : BitVec 32 :=
  if h : j < 29696 then Artifact.openingCode.get 32 ⟨j, h⟩ else 0

private theorem ecodes : ∀ i : Fin 11,
    TwoPermutationPrototype.RV64.Manifest.decodeBase (eword (epcs[i.val]?.getD 0)) =
      some (eops[i.val]?.getD .EBREAK) := by decide +kernel

private theorem efetchedOp (i : Nat) (bound : i < 11) (s : MachineState)
    (pc : s.pc = wordPC (epcs[i]?.getD 0)) :
    fetch oimg s = some (.base (eops[i]?.getD .EBREAK)) := by
  have h : epcs[i]?.getD 0 < 29696 := by interval_cases i <;> decide
  rw [W64C7.Code.fetched oimg Artifact.openingCode rfl s _ h (by omega) pc]
  have base := ecodes ⟨i, bound⟩
  simp only [Fin.val_mk, eword, dite_eq_left h, TwoPermutationPrototype.RV64.Manifest.decodeBase] at base
  cases eq : decodeInstruction (Artifact.openingCode.get 32 ⟨epcs[i]?.getD 0, h⟩) with
  | none => simp [eq] at base
  | some op => cases op <;> simp_all

private theorem eargs (s : MachineState) (pc : s.pc = 4096) (empty : s.getReg .x16 = 0)
    (i : Nat) (h : i < 11) : (epref s i).pc = wordPC (epcs[i]?.getD 0) := by
  have zero (t : MachineState) : t.getReg .x0 = 0 := rfl
  interval_cases i <;>
    simp [epref, eops, epcs, execInstrBr, wordPC, signExtend12, signExtend13, signExtend21,
      GroupedOpening.setup_pc_setPC, Opening.getReg_setReg, MachineState.getReg_setPC,
      pc, empty, zero, beq_iff_eq] <;> rfl

private theorem c7_empty_run_raw (s : MachineState) (pc : s.pc = 4096)
    (empty : s.getReg .x16 = 0) (fuel : Nat) :
    execute oimg (11 + fuel) s true = Pure.pure ⟨.success, epref s 10, 11, 0⟩ := by
  have ranPrefix : execute oimg (10 + (fuel + 1)) s true =
      (do let z ← execute oimg (fuel + 1) (epref s 10) true; return z.charge 10 0) := by
    apply execute_unit_steps (states := epref s)
    intro i hi
    refine ⟨.base (eops[i]?.getD .EBREAK), efetchedOp i (by omega) _ (eargs s pc empty i (by omega)), ?_, ?_⟩
    · interval_cases i <;> rfl
    · interval_cases i <;> rfl
  have halt := efetchedOp 10 (by decide) _ (eargs s pc empty 10 (by decide))
  change fetch oimg (epref s 10) = some (.base .ECALL) at halt
  have zero (t : MachineState) : t.getReg .x0 = 0 := rfl
  have t0 : (epref s 10).getReg .x5 = 1 := by
    simp [epref, eops, execInstrBr, Opening.getReg_setReg, MachineState.getReg_setPC,
      signExtend12, beq_iff_eq, zero, empty]
  have a0 : (epref s 10).getReg .x10 = 0 := by
    simp [epref, eops, execInstrBr, Opening.getReg_setReg, MachineState.getReg_setPC,
      signExtend12, beq_iff_eq, zero, empty]
  rw [show 11 + fuel = 10 + (fuel + 1) by omega, ranPrefix]
  simp [execute, halt, t0, a0, Execution.charge]

private theorem c7_empty_run (td : Commit.TD) (p : Positions) (empty : p.card = 0) :
    ∃ z : Execution, Artifact.submission.run .opening (td, p) = Pure.pure z ∧
      z.exit = .success ∧ Artifact.submission.openingSucceeded z = true ∧
      z.oracleCalls = 0 ∧ Artifact.submission.readProof z = [] := by
  let s := W64.Initial.orig td p
  have hrun_eq : Artifact.submission.run .opening (td, p) = execute oimg 549755813888 s true := by
    have himg_w : Artifact.submission.image .opening = W64.actual.image .opening := rfl
    have hlay : Artifact.submission.layout = W64.actual.layout := rfl
    have hinit : Artifact.submission.initialState .opening (td, p) = s := by
      simp only [Submission.initialState, Submission.inputBuffers, himg_w, hlay]; rfl
    unfold Submission.run; rw [show Artifact.submission.steps .opening = 549755813888 from rfl, hinit]
    exact ite_eq_left rfl
  have hpc : s.pc = 4096 := rfl
  have hx16 : s.getReg .x16 = 0 := by
    change (BitVec.ofNat 64 p.card) = 0; rw [empty]; rfl
  let z : Execution := ⟨.success, epref s 10, 11, 0⟩
  have hrun : Artifact.submission.run .opening (td, p) = Pure.pure z := by
    rw [hrun_eq, show (549755813888 : Nat) = 11 + (549755813888 - 11) by decide]
    exact c7_empty_run_raw s hpc hx16 _
  have hx11 : z.state.getReg .x11 = 0 := by
    have zero (t : MachineState) : t.getReg .x0 = 0 := rfl
    simp [z, epref, eops, execInstrBr, Opening.getReg_setReg, MachineState.getReg_setPC,
      signExtend12, beq_iff_eq, zero, hx16]
  have hok : Artifact.submission.openingSucceeded z = true := by
    change (z.exit == .success && decide ((z.state.getReg .x11).toNat ≤ 8959041024)) = true
    simp [z, hx11]
  have hread : Artifact.submission.readProof z = [] := by
    unfold Submission.readProof; rw [ite_eq_left hok, hx11]; simp
  exact ⟨z, hrun, rfl, hok, rfl, hread⟩

theorem c7_empty_fixed (o : Oracle) (td : Commit.TD) (p : Positions) (empty : p.card = 0) :
    fixedOracleRun o (Artifact.submission.scheme.opening td p) = Pure.pure (c7ProofOf o td p) := by
  obtain ⟨z, hrun, _, _, _, hread⟩ := c7_empty_run td p empty
  have hp : c7ProofOf o td p = [] := by unfold c7ProofOf; simp [empty]
  change fixedOracleRun o (Artifact.submission.readProof <$> Artifact.submission.run .opening (td, p)) = _
  rw [hrun, map_pure, fixed_oracle_run_pure, hread, hp]

theorem c7_opening_fixed (o : Oracle) (td : Commit.TD) (p : Positions) :
    fixedOracleRun o (Artifact.submission.scheme.opening td p) = Pure.pure (c7ProofOf o td p) := by
  by_cases h : p.card = 0
  · exact c7_empty_fixed o td p h
  · exact c7_nonempty_fixed o td p (by omega)

theorem c7_opening_resources (td : Commit.TD) (p : Positions) (z : Execution)
    (hit : z ∈ support (Artifact.submission.run .opening (td, p))) :
    z.exit = .success ∧ Artifact.submission.openingSucceeded z = true ∧
      (p.card = BATCH → z.cycles ≤ 151813 ∧ (Artifact.submission.readProof z).length ≤ 71544) ∧
      z.oracleCalls ≤ 97 * p.card := by
  by_cases h : p.card = 0
  · obtain ⟨z0, hrun, hex, hok, hc, _⟩ := c7_empty_run td p h
    rw [hrun, support_pure, Set.mem_singleton_iff] at hit; subst hit
    exact ⟨hex, hok, fun hb => False.elim (by change p.card = 128 at hb; omega), by omega⟩
  · exact OpenIter.c7_nonempty_resources td p (by omega) z hit

/-! ### `c7_tagRows` (mirror of `W64VirtualBase.tagRows` using `C7Retained.lanes` + `C7Retained.groups`) -/

private theorem c7_bankValue (o : Oracle) (m : Message) (k : BitVec 192) (td : Commit.TD)
    (v : C7Retained o m k td) (g j t : Nat) (hg : g < 65536) (hj : j = 0 ∨ j = 4) (ht : t < 2) :
    W64.ReplayStep.cachedVal td g j t =
      QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) (W64.ReplayRow.node g 1 (2 * j + t)) := by
  have e := v.lanes (65536 + g) (by omega) (by omega) (1 + 2 * (j / 4) + t) (by omega)
  have parity : (65536 + g) % 2 = g % 2 := by omega
  rcases hj with rfl | rfl <;> interval_cases t <;>
    simpa [W64.ReplayStep.cachedVal, W64.ReplayStep.cacheIndex, W64.Slots.indexSlot,
      W64.Slots.localNode, W64.Slots.indexAt, W64.Slots.stripe, parity,
      W64.ReplayRow.node, W64.ReplayRow.width, nodeDigest_td, Nat.add_assoc] using e

private theorem c7_physicalValue' {w : Nat} (o : Oracle) (td : BitVec w) (heap : W64.ReplayStep.Heap)
    (bank : ∀ g j t, g < 65536 → (j = 0 ∨ j = 4) → t < 2 →
      W64.ReplayStep.cachedVal td g j t = heap (W64.ReplayRow.node g 1 (2 * j + t)))
    (leaves : ∀ u, u < 2097152 → heap (2097152 + u) = o.compression (W64.serializedPair td u))
    (parents : ∀ n, 131072 ≤ n → n < 2097152 →
      heap n = RV64.projectReply (o.compression (heap (2 * n + 1) ++ heap (2 * n))))
    (large : Bool) (g h j : Nat) (hg : g < 65536) (hh : h < 5) (hj : j < W64.ReplayRow.width h) :
    W64.ReplayStep.value o td g large h j = heap (W64.ReplayRow.node g h j) := by
  induction h generalizing j with
  | zero =>
    change j < 32 at hj
    rw [W64.ReplayStep.value,
      show W64.ReplayRow.node g 0 j = 2097152 + (32 * g + j) by simp [W64.ReplayRow.node, W64.ReplayRow.width]; omega,
      leaves _ (by omega)]
  | succ h ih =>
    have small : h < 4 := by omega
    have sizes : W64.ReplayRow.width h = 2 * W64.ReplayRow.width (h + 1) := by interval_cases h <;> decide
    have low := (W64.ReplayStep.range_node hg hh hj).1
    have hi : W64.ReplayRow.node g (h + 1) j < 2097152 := by
      interval_cases h <;> simp [W64.ReplayRow.node, W64.ReplayRow.width] at hj ⊢ <;> omega
    have eq (n : Nat) : W64.ReplayRow.node g h n = 2 * (W64.ReplayRow.width (h + 1) * (65536 + g)) + n := by
      rw [W64.ReplayRow.node, sizes, Nat.mul_assoc]
    rw [W64.ReplayStep.value, parents _ low hi,
      ← show W64.ReplayRow.node g h (2 * j + 1) = 2 * W64.ReplayRow.node g (h + 1) j + 1 by rw [eq, W64.ReplayRow.node]; omega,
      ← show W64.ReplayRow.node g h (2 * j) = 2 * W64.ReplayRow.node g (h + 1) j by rw [eq, W64.ReplayRow.node]; omega]
    apply congrArg (fun z : BitVec 512 => RV64.projectReply (o.compression z))
    by_cases hit : W64.ReplayRow.Cached large (h + 1) j
    · apply Eq.trans (ite_eq_left hit)
      have he : h = 1 := by have := hit.2.1; omega
      subst h
      rw [bank _ _ _ hg hit.2.2 (by decide), bank _ _ _ hg hit.2.2 (by decide)]; rfl
    · apply Eq.trans (ite_eq_right hit)
      rw [ih (2 * j + 1) (by omega) (by omega), ih (2 * j) (by omega) (by omega)]

private theorem c7_physicalValue (o : Oracle) (m : Message) (k : BitVec 192) (td : Commit.TD)
    (v : C7Retained o m k td) (large : Bool) (g h j : Nat)
    (hg : g < 65536) (hh : h < 5) (hj : j < W64.ReplayRow.width h) :
    W64.ReplayStep.value o td g large h j =
      QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) (W64.ReplayRow.node g h j) := by
  refine c7_physicalValue' o td _ (c7_bankValue o m k td v) ?_
    (QuartetCommit.physical_heap_240 o m (Grouped.chainSalts o k)) large g h j hg hh hj
  intro u cap
  have pair := W64.pairHeap td o m (Grouped.chainSalts o k) (fun u hu => v.groups u hu) u cap
  rw [pair, W64.Replay.children, QuartetCommit.physical_heap_level21 _ _ _ _ cap,
    show 2 * (2097152 + u) + 1 = 4194304 + (2 * u + 1) by omega,
    show 2 * (2097152 + u) = 4194304 + 2 * u by omega]

attribute [local irreducible] W64.ReplayRow.plan W64.ReplayStep.value in
private theorem c7_installed (o : Oracle) (m : Message) (k : BitVec 192) (td : Commit.TD)
    (v : C7Retained o m k td) (i : Index) (n : Nat) (mem : W64.ReplayStep.Heap) :
    W64.ReplayStep.install o td (i.val / 256) (i.val / 8 % 32) mem n =
      if W64.touches n i then QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) n else mem n := by
  have cap : i.val < 16777216 := i.isLt
  let g := i.val / 256
  have hg : g < 65536 := by dsimp [g]; omega
  suffices gen : ∀ xs t p, W64.ReplayRow.valid t p xs = true → ∀ u : W64.ReplayStep.Heap,
      xs.foldl (W64.ReplayStep.landing o td g) u n =
        if xs.any (W64.lands i n) then QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) n else u n from
    gen _ _ _ (W64.ReplayRow.plan_ok ⟨i.val / 8 % 32, Nat.mod_lt _ (by decide)⟩) mem
  intro xs; induction xs with
  | nil => intros; rfl
  | cons a xs ih =>
    intro t p ok u
    simp only [W64.ReplayRow.valid, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [List.foldl_cons, ih _ _ ok.2, List.any_cons]
    by_cases rest : xs.any (W64.lands i n) = true
    · simp only [rest, Bool.or_true, ite_true]
    · have r : xs.any (W64.lands i n) = false := by simpa using rest
      simp only [W64.ReplayStep.landing, W64.ReplayStep.place, W64.lands, r,
        Bool.or_false, Bool.false_eq_true, ite_false, decide_eq_true_eq, g]
      split
      · rename_i hit; rw [hit.2]; exact c7_physicalValue o m k td v _ _ _ _ hg ok.1.1 ok.1.2.1
      · rfl

theorem c7_tagRows (o : Oracle) (m : Message) (k : BitVec 192) (td : Commit.TD)
    (v : C7Retained o m k td) (xs : List Index) (n : Nat) :
    W64.replayHeap o td xs n =
      if xs.any (W64.touches n) then QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) n
      else Opening.trapdoorHeap (s := Grouped.actual) td n := by
  unfold W64.replayHeap
  suffices aux : ∀ u : W64.ReplayStep.Heap,
      xs.foldl (fun mem i => W64.ReplayStep.install o td (i.val / 256) (i.val / 8 % 32) mem) u n =
        if xs.any (W64.touches n) then QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) n else u n from
    aux (Opening.trapdoorHeap (s := Grouped.actual) td)
  intro u; induction xs generalizing u with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons, ih, List.any_cons, c7_installed o m k td v]
    cases W64.touches n i <;> cases xs.any (W64.touches n) <;> rfl

/-! ### `touches` only hits `131072 ≤ n < 4194304` -/

private theorem touches_false_of_lt (n : Nat) (hn : n < 131072) (i : Index) :
    W64.touches n i = false := by
  unfold W64.touches
  rw [Bool.eq_false_iff]; intro h
  obtain ⟨a, ha, hl⟩ := List.any_eq_true.mp h
  have hok := W64.ReplayRow.plan_ok ⟨i.val / 8 % 32, Nat.mod_lt _ (by decide)⟩
  have ha_ok : a.h < 5 ∧ a.j < W64.ReplayRow.width a.h := by
    have hall : ∀ xs t p, W64.ReplayRow.valid t p xs = true → ∀ b ∈ xs,
        b.h < 5 ∧ b.j < W64.ReplayRow.width b.h := by
      intro xs; induction xs with
      | nil => intros; simp_all
      | cons x xs ih =>
        intro t p hv b hb
        simp only [W64.ReplayRow.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ⟨hv.1.1, hv.1.2.1⟩
        · exact ih _ _ hv.2 b hb'
    exact hall _ _ _ hok a ha
  have hg : i.val / 256 < 65536 := by have := i.isLt; unfold LENGTH LOG_LENGTH at *; omega
  have hr := (W64.ReplayStep.range_node hg ha_ok.1 ha_ok.2).1
  simp only [W64.lands, decide_eq_true_eq] at hl
  omega

/-! ### Honest `c7HeapOf` and `c7LeavesOf` and `c7SaltOf` agreements -/

private theorem c7_keyFromWords (td : Commit.TD) (k : BitVec 192)
    (words : ∀ j : Fin 3, Grouped.savedKey td j = k.extractLsb' (64 * j.val) 64) :
    keyOf td = k := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hb
  let j : Fin 3 := ⟨bit / 64, by omega⟩
  have eq := words j
  change td.extractLsb' (8 * (4831838216 + 8 * j.val)) 64 = _ at eq
  have haux : ∀ {w : Nat} (x : BitVec w),
      (x.extractLsb' (8 * (4831838216 + 8 * j.val)) 64).getLsbD (bit % 64) =
        (x.extractLsb' (8 * 4831838216) 192).getLsbD bit := by
    intro w x
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp only [Nat.mod_lt bit (by decide : 0 < 64), hb, decide_true, Bool.true_and]
    exact congrArg x.getLsbD (by dsimp only [j]; omega)
  have h1 := congrArg (fun z : BitVec 64 => z.getLsbD (bit % 64)) eq
  simp only [BitVec.getLsbD_extractLsb', Nat.mod_lt bit (by decide : 0 < 64), decide_true, Bool.true_and] at h1
  have h1' : (td.extractLsb' (8 * (4831838216 + 8 * j.val)) 64).getLsbD (bit % 64) = k.getLsbD bit := by
    rw [BitVec.getLsbD_extractLsb']
    simp only [Nat.mod_lt bit (by decide : 0 < 64), decide_true, Bool.true_and]
    rw [show 8 * (4831838216 + 8 * j.val) + bit % 64 = 8 * (4831838216 + 8 * j.val) + bit % 64 by rfl]
    rw [h1]
    exact congrArg k.getLsbD (by dsimp only [j]; omega)
  exact (haux td).symm.trans h1'

private theorem c7_salt_honest (o : Oracle) (m : Message) (k : BitVec 192) (td : Commit.TD)
    (v : C7Retained o m k td) (p : Positions) (i : Index) :
    c7SaltOf o (W64.virtual o td p) i =
      Permutation.LinkedSalt.salts QuartetCounterCertificate.linkedSchedule o.permutation k i := by
  unfold c7SaltOf
  have hk : keyOf (W64.virtual o td p) = keyOf td := W64.virtual_key o td p
  rw [hk, c7_keyFromWords td k v.saved]

private theorem c7_leaves_honest (o : Oracle) (m : Message) (k : BitVec 192) (td : Commit.TD)
    (v : C7Retained o m k td) (p : Positions) :
    c7LeavesOf o (W64.virtual o td p) =
      pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m (Grouped.chainSalts o k) := by
  funext idx
  unfold c7LeavesOf
  have hvr : trapdoorGroupReply (W64.virtual o td p) (idx.val / 4) = trapdoorGroupReply td (idx.val / 4) :=
    W64.virtual_reply o td p (idx.val / 4) (by have := idx.isLt; unfold LENGTH LOG_LENGTH at *; omega)
  have hvg : trapdoorGroupReply (W64.virtual o td p) (idx.val / 4) =
      o.permutation (quartetEncode (quartetPayload
        (pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m (Grouped.chainSalts o k)) (idx.val / 4))) :=
    hvr.trans (v.groups (idx.val / 4) (by have := idx.isLt; unfold LENGTH LOG_LENGTH at *; omega))
  have h1 : (o.permutation.symm (trapdoorGroupReply (W64.virtual o td p) (idx.val / 4))).extractLsb'
        (576 + 256 * (idx.val % 4)) 256 =
      (quartetEncode (quartetPayload
        (pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m (Grouped.chainSalts o k)) (idx.val / 4))).extractLsb'
        (576 + 256 * (idx.val % 4)) 256 := by
    have hs := congrArg o.permutation.symm hvg
    rw [Equiv.symm_apply_apply] at hs
    exact congrArg (fun x => x.extractLsb' (576 + 256 * (idx.val % 4)) 256) hs
  refine h1.trans ?_
  have hidx_lt : idx.val < LENGTH := idx.isLt
  have hidx_lt : idx.val < LENGTH := idx.isLt
  have hrm : idx.val % 4 < 4 := by omega
  let ls := pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m (Grouped.chainSalts o k)
  change (quartetEncode (quartetPayload ls (idx.val / 4))).extractLsb' (576 + 256 * (idx.val % 4)) 256 = ls idx
  have hgen (a b c d : BitVec 256) (z : BitVec 576) (r : Nat) (hr : r < 4) :
      ((a ++ b ++ c ++ d ++ z).extractLsb' (576 + 256 * r) 256) =
        match r with | 0 => d | 1 => c | 2 => b | _ => a := by
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    interval_cases r
    · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hbit, decide_true, Bool.true_and,
        show ¬ (576 + 256 * 0 + bit < 576) by omega, decide_false, Bool.false_eq_true, ite_false,
        show 576 + 256 * 0 + bit - 576 = bit by omega, ite_true]
    · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hbit, decide_true, Bool.true_and,
        show ¬ (576 + 256 * 1 + bit < 576) by omega, show ¬ (256 + bit < 256) by omega,
        decide_false, Bool.false_eq_true, ite_false,
        show 576 + 256 * 1 + bit - 576 = 256 + bit by omega,
        show 256 + bit - 256 = bit by omega, ite_true]
    · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hbit, decide_true, Bool.true_and,
        show ¬ (576 + 256 * 2 + bit < 576) by omega, show ¬ (512 + bit < 256) by omega,
        show ¬ (256 + bit < 256) by omega, decide_false, Bool.false_eq_true, ite_false,
        show 576 + 256 * 2 + bit - 576 = 512 + bit by omega,
        show 512 + bit - 256 = 256 + bit by omega,
        show 256 + bit - 256 = bit by omega, ite_true]
    · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hbit, decide_true, Bool.true_and,
        show ¬ (576 + 256 * 3 + bit < 576) by omega, show ¬ (768 + bit < 256) by omega,
        show ¬ (512 + bit < 256) by omega, show ¬ (256 + bit < 256) by omega,
        decide_false, Bool.false_eq_true, ite_false,
        show 576 + 256 * 3 + bit - 576 = 768 + bit by omega,
        show 768 + bit - 256 = 512 + bit by omega,
        show 512 + bit - 256 = 256 + bit by omega,
        show 256 + bit - 256 = bit by omega]
  have hslot (g r : Nat) (hr : r < 4) :
      (quartetEncode (quartetPayload ls g)).extractLsb' (576 + 256 * r) 256 = leafAt ls (4 * g + r) := by
    have he := hgen (leafAt ls (4 * g + 3)) (leafAt ls (4 * g + 2))
      (leafAt ls (4 * g + 1)) (leafAt ls (4 * g)) (0 : BitVec 576) r hr
    refine Eq.trans ?_ (he.trans (by interval_cases r <;> rfl))
    rfl
  have hs := hslot (idx.val / 4) (idx.val % 4) hrm
  unfold leafAt at hs
  have hidx_eq : 4 * (idx.val / 4) + idx.val % 4 = idx.val := by omega
  have h4lt : 4 * (idx.val / 4) + idx.val % 4 < LENGTH := by omega
  rw [dite_eq_left h4lt] at hs
  rw [hs]; congr 1; exact Fin.ext hidx_eq

/-! ### Physical-heap `c7RecPrefixPhys` & `c7BuilderPhys` (exact level-22 leaf parity!) -/

/-- Exact 488-byte record prefix indexed by `QuartetCommit.physicalHeap`, where heap slot
`4194304 + q` stores sibling quartet `q ^^^ 1` (`Quartet.upper_heap_leaf`). -/
def c7RecPrefixPhys (leaves : DigestTape) (heap : Nat → BitVec 256)
    (index : Index) (salt : BitVec 128) : Proof :=
  let q := index.val / 4
  let r := index.val % 4
  saltBytes salt ++
    digestBytes (heap (((4194304 + q) / 2) ^^^ 1)) ++
    bytesOf192 ((heap (((4194304 + q) / 4) ^^^ 1)).extractLsb' 0 192) ++
    (List.range 4).flatMap (fun s =>
      if s == r then digestBytes (heap (4194304 + q))
      else digestBytes (leafAt leaves (4 * q + s))) ++
    (List.range 3).flatMap (fun i =>
      bytesOf192 ((heap (((4194304 + q) / 2 ^ (3 + i)) ^^^ 1)).extractLsb' 0 192)) ++
    pack48s ((List.range 4).map (fun i =>
      (heap (((4194304 + q) / 2 ^ (2 + i)) ^^^ 1)).extractLsb' 192 48)) ++
    (List.range 8).flatMap (fun j =>
      bytesOf192 ((heap (((4194304 + q) / 2 ^ (6 + j)) ^^^ 1)).extractLsb' 0 192))

noncomputable def c7BuilderPhysFrom (quads : Nat → BitVec 256) (compress : Compression)
    (positions : Positions) (salts : OpenedSalts positions) (leaves : DigestTape) :
    Commitment × Proof :=
  let heap := c7HeapFrom compress (upperHeapFrom quads compress)
  let ordered := positions.attach.sort (fun i j => i.val ≤ j.val)
  let records := ordered.flatMap (fun i => c7RecPrefixPhys leaves heap i.val (salts i))
  let stream := if ordered.isEmpty then [] else packBitsLE (c7StreamBits heap (ordered.map Subtype.val))
  (heap 1, records ++ stream)

noncomputable def c7BuilderPhys : QuartetBuilder :=
  fun lookup compress positions salts leaves =>
    c7BuilderPhysFrom (fun g => lookup g (quartetPayload leaves g)) compress positions salts leaves

private theorem c7BuilderPhys_from_congr (quads quads' : Nat → BitVec 256)
    (same : ∀ g < 4194304, quads g = quads' g) (compress : Compression)
    (positions : Positions) (salts : OpenedSalts positions) (leaves : DigestTape) :
    c7BuilderPhysFrom quads compress positions salts leaves =
      c7BuilderPhysFrom quads' compress positions salts leaves := by
  have hup : upperHeapFrom quads compress = upperHeapFrom quads' compress := by
    funext n; exact upper_heap_from_congr quads quads' same compress n
  unfold c7BuilderPhysFrom; rw [hup]

private theorem c7_q_sib_honest (o : Oracle) (m : Message) (k : BitVec 192) (td : Commit.TD)
    (v : C7Retained o m k td) (p : Positions) (q : Nat) (hq : q < 4194304) :
    c7HeapOf o (W64.virtual o td p) (4194304 + (q ^^^ 1)) =
      c7HeapFrom o.compression (QuartetCommit.physicalHeap o m (Grouped.chainSalts o k)) (4194304 + q) := by
  unfold c7HeapOf
  rw [ite_eq_left (by omega)]
  have hqx : q ^^^ 1 < 4194304 := Quartet.xor_one_lt hq
  have hvr : trapdoorGroupReply (W64.virtual o td p) (q ^^^ 1) = trapdoorGroupReply td (q ^^^ 1) :=
    W64.virtual_reply o td p (q ^^^ 1) hqx
  have hvg := hvr.trans (v.groups (q ^^^ 1) hqx)
  have hge15 : 2 ^ 15 ≤ 4194304 + q := by omega
  have hcf : Format.c7HeapFrom o.compression (QuartetCommit.physicalHeap o m (Grouped.chainSalts o k)) (4194304 + q) =
      QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) (4194304 + q) := by
    rw [Format.c7HeapFrom, dite_eq_left hge15]
  rw [hcf, QuartetCommit.physical_heap_leaf o m (Grouped.chainSalts o k) q hq,
      show 4194304 + (q ^^^ 1) - 4194304 = q ^^^ 1 by omega]
  exact congrArg (quartetNode (q ^^^ 1)) hvg

private theorem c7_heap_honest_full (o : Oracle) (m : Message) (k : BitVec 192) (td : Commit.TD)
    (v : C7Retained o m k td) (p : Positions) (n : Nat)
    (hn : (0 < n ∧ n < 512) ∨ (65536 ≤ n ∧ n < 131072) ∨
      (n < 4194304 ∧ (p.sort (· ≤ ·)).any (W64.touches n) = true)) :
    c7HeapOf o (W64.virtual o td p) n =
      c7HeapFrom o.compression (QuartetCommit.physicalHeap o m (Grouped.chainSalts o k)) n := by
  rw [← c7Heap_eq_c7HeapFrom]
  unfold c7HeapOf
  rcases hn with ⟨hpos, hlt⟩ | ⟨hlo, hhi⟩ | ⟨hlt, htouch⟩
  · rw [ite_eq_right (by omega)]
    change (W64.virtual o td p).extractLsb' (256 * n) 256 = _
    rw [W64.virtual_node o td p n (by omega), c7_tagRows o m k td v,
        ite_eq_right (by
          have : (p.sort (· ≤ ·)).any (W64.touches n) = false := by
            rw [List.any_eq_false]; intro i _; rw [touches_false_of_lt n (by omega) i]; decide
          simp [this])]
    exact v.low n hpos hlt
  · rw [ite_eq_right (by omega)]
    change (W64.virtual o td p).extractLsb' (256 * n) 256 = _
    rw [W64.virtual_node o td p n (by omega), c7_tagRows o m k td v,
        ite_eq_right (by
          have : (p.sort (· ≤ ·)).any (W64.touches n) = false := by
            rw [List.any_eq_false]; intro i _; rw [touches_false_of_lt n (by omega) i]; decide
          simp [this])]
    exact v.high n hlo hhi
  · rw [ite_eq_right (by omega)]
    change (W64.virtual o td p).extractLsb' (256 * n) 256 = _
    rw [W64.virtual_node o td p n hlt, c7_tagRows o m k td v, ite_eq_left htouch]
    have hge : 131072 ≤ n := by
      by_contra hc
      have : (p.sort (· ≤ ·)).any (W64.touches n) = false := by
        rw [List.any_eq_false]; intro i _; rw [touches_false_of_lt n (by omega) i]; decide
      rw [this] at htouch; contradiction
    rw [c7Heap_eq_c7HeapFrom]
    have hge15 : 2 ^ 15 ≤ n := by omega
    have hcf : Format.c7HeapFrom o.compression (QuartetCommit.physicalHeap o m (Grouped.chainSalts o k)) n =
        QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) n := by
      rw [Format.c7HeapFrom, dite_eq_left hge15]
    rw [hcf]

private theorem c7_heap_honest_mid_c238 (o : Oracle) (m : Message) (k : BitVec 192) (td : Commit.TD)
    (v : C7Retained o m k td) (p : Positions) (n : Nat) (hlo : 512 ≤ n) (hhi : n < 65536) :
    GradedParent.C2.T.Rows.c238 (c7HeapOf o (W64.virtual o td p) n) =
      GradedParent.C2.T.Rows.c238
        (c7HeapFrom o.compression (QuartetCommit.physicalHeap o m (Grouped.chainSalts o k)) n) := by
  rw [← c7Heap_eq_c7HeapFrom]
  unfold c7HeapOf
  rw [ite_eq_right (by omega)]
  change GradedParent.C2.T.Rows.c238 ((W64.virtual o td p).extractLsb' (256 * n) 256) = _
  rw [W64.virtual_node o td p n (by omega), c7_tagRows o m k td v,
      ite_eq_right (by
        have : (p.sort (· ≤ ·)).any (W64.touches n) = false := by
          rw [List.any_eq_false]; intro i _; rw [touches_false_of_lt n (by omega) i]; decide
        simp [this])]
  exact v.mid_c238 n hlo hhi

private theorem extract192_of_c238_eq {a b : BitVec 256}
    (h : GradedParent.C2.T.Rows.c238 a = GradedParent.C2.T.Rows.c238 b) :
    a.extractLsb' 0 192 = b.extractLsb' 0 192 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc := congrArg (fun z : BitVec 238 => z.getLsbD i) h
  simpa only [GradedParent.C2.T.Rows.c238, GradedParent.C2.T.swapW23,
    BitVec.getLsbD_extractLsb', hi, show i < 238 by omega, decide_true, Bool.true_and] using hc

private theorem tailBits_of_c238_eq {a b : BitVec 256} {w : Nat} (hw : w ≤ 46)
    (h : GradedParent.C2.T.Rows.c238 a = GradedParent.C2.T.Rows.c238 b) :
    bitsOfNat w (a.toNat >>> 192) = bitsOfNat w (b.toNat >>> 192) := by
  unfold bitsOfNat; apply List.map_congr_left; intro i hi
  have hil : i < w := List.mem_range.mp hi
  have hc := congrArg (fun z : BitVec 238 => z.getLsbD (192 + i)) h
  simp only [GradedParent.C2.T.Rows.c238, GradedParent.C2.T.swapW23,
    BitVec.getLsbD_extractLsb', show 192 + i < 238 by omega, decide_true, Bool.true_and] at hc
  have hbit (x : BitVec 256) : ((x.toNat >>> 192).testBit i) = x.getLsbD (192 + i) := by
    rw [Nat.testBit_shiftRight, BitVec.getLsbD]
  rw [hbit, hbit]
  simpa using hc

private theorem touches_of_mem (p : Positions) (i : Index) (hi : i ∈ p.sort (· ≤ ·))
    (l : Nat) (lo : 1 ≤ l) (hi_l : l ≤ 5) :
    (p.sort (· ≤ ·)).any (W64.touches (GroupedOpening.upperNode i l ^^^ 1)) = true :=
  List.any_eq_true.mpr ⟨i, hi, W64.coversSibling i l lo hi_l⟩

private theorem xor1_bounds {x lo hi : Nat} (h1 : lo ≤ x) (h2 : x < hi) (he : lo % 2 = 0) (hh : hi % 2 = 0) :
    lo ≤ x ^^^ 1 ∧ x ^^^ 1 < hi := by
  rw [Quartet.xor_one_cases]; split <;> omega

theorem c7_proofOf_honest (o : Oracle) (m : Message) (k : BitVec 192) (td : Commit.TD)
    (p : Positions) (v : C7Retained o m k td) :
    c7ProofOf o td p =
      (Quartet.honestView c7BuilderPhys o.compression (BiPermutation.equiv Block o.permutation) m p
        (Permutation.LinkedSalt.salts QuartetCounterCertificate.linkedSchedule o.permutation k)).2 := by
  let salts := Grouped.chainSalts o k
  let leaves := pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m salts
  let heapR := c7HeapFrom o.compression (QuartetCommit.physicalHeap o m salts)
  let vt := W64.virtual o td p
  let ordered := p.sort (· ≤ ·)
  have hord_eq : (p.attach.sort (fun i j => i.val ≤ j.val)).map Subtype.val = ordered := by
    have hperm : ((p.attach.sort (fun i j => i.val ≤ j.val)).map Subtype.val).Perm (p.sort (· ≤ ·)) := by
      refine List.Perm.trans ?_ (Finset.sort_perm_toList p (· ≤ ·)).symm
      have hp' := (Finset.sort_perm_toList p.attach (fun i j => i.val ≤ j.val)).map Subtype.val
      refine hp'.trans ?_
      rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.coe_toList]
      have h := congrArg Finset.val (Finset.attach_map_val (s := p)); simpa [Finset.map_val] using h
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (List.Pairwise.map _ (fun _ _ h => h) (Finset.pairwise_sort p.attach (fun i j => i.val ≤ j.val)))
      (Finset.pairwise_sort p (· ≤ ·)) hperm
  by_cases hemp : p.card = 0
  · have hpe : p = ∅ := Finset.card_eq_zero.mp hemp
    subst hpe
    unfold c7ProofOf Quartet.honestView c7BuilderPhys c7BuilderPhysFrom
    simp
  · unfold c7ProofOf
    rw [ite_eq_right hemp]
    unfold Quartet.honestView c7BuilderPhys c7BuilderPhysFrom
    dsimp only
    have hleaves_eq : c7LeavesOf o vt = leaves := c7_leaves_honest o m k td v p
    have hne : (p.attach.sort (fun i j => i.val ≤ j.val)).isEmpty = false := by
      have : 0 < (p.attach.sort (fun i j => i.val ≤ j.val)).length := by
        rw [Finset.length_sort, Finset.card_attach]; omega
      generalize p.attach.sort (fun i j => i.val ≤ j.val) = ls at this ⊢
      cases ls with
      | nil => simp at this
      | cons _ _ => rfl
    rw [hne, ite_eq_right (by decide), hord_eq]
    have hsalts_r : Permutation.LinkedSalt.salts QuartetCounterCertificate.linkedSchedule o.permutation k = salts := rfl
    have hheap_r : c7HeapFrom o.compression (upperHeapFrom (fun g =>
        quartetLookup (BiPermutation.equiv Block o.permutation) g (quartetPayload leaves g)) o.compression) = heapR := by
      dsimp only [heapR]; unfold QuartetCommit.physicalHeap upperHeap; rfl
    simp only [hsalts_r]
    rw [show c7HeapFrom o.compression (upperHeapFrom (fun g =>
        quartetLookup (BiPermutation.equiv Block o.permutation) g (quartetPayload leaves g)) o.compression) = heapR from hheap_r]
    have hrec_eq : ordered.flatMap (fun i => c7RecPrefixReal (c7LeavesOf o vt) (c7HeapOf o vt) i (c7SaltOf o vt i)) =
        (p.attach.sort (fun i j => i.val ≤ j.val)).flatMap
          (fun i => c7RecPrefixPhys leaves heapR i.val (salts i.val)) := by
      rw [← hord_eq, List.flatMap_map]
      apply List.flatMap_congr; intro ⟨i, hi_mem⟩ hi_s
      have hi_ord : i ∈ ordered := by
        rw [← hord_eq]; exact List.mem_map.mpr ⟨⟨i, hi_mem⟩, hi_s, rfl⟩
      rw [hleaves_eq, c7_salt_honest o m k td v p i]
      have hfull_touch (l : Nat) (lo : 1 ≤ l) (hi_l : l ≤ 5) :
          c7HeapOf o vt (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) =
            heapR (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) := by
        have hi_lt : i.val < 16777216 := i.isLt
        have hL : LENGTH = 16777216 := by unfold LENGTH LOG_LENGTH; decide
        have hval_aux (k : Nat) : (LENGTH + k) / 2 ^ (l + 2) = (4194304 + k / 4) / 2 ^ l := by
          rw [hL, show 2 ^ (l + 2) = 4 * 2 ^ l by ring, ← Nat.div_div_eq_div_mul]
          congr 1; omega
        have hval : (LENGTH + i.val) / 2 ^ (l + 2) = (4194304 + i.val / 4) / 2 ^ l := hval_aux i.val
        have hnode_eq : ((4194304 + i.val / 4) / 2 ^ l) ^^^ 1 = GroupedOpening.upperNode i l ^^^ 1 := by
          unfold GroupedOpening.upperNode Opening.lowerNode; rw [hval]
        have hlt_n : GroupedOpening.upperNode i l ^^^ 1 < 4194304 := by
          have hb : GroupedOpening.upperNode i l < 4194304 := by
            unfold GroupedOpening.upperNode Opening.lowerNode; rw [hval]
            interval_cases l <;> omega
          exact (xor1_bounds (Nat.zero_le _) hb (by decide) (by decide)).2
        rw [hnode_eq]
        exact c7_heap_honest_full o m k td v p _
          (Or.inr (Or.inr ⟨hlt_n, touches_of_mem p i hi_ord l lo hi_l⟩))
      have h0_eq : c7HeapOf o vt (4194304 + (i.val / 4 ^^^ 1)) = heapR (4194304 + i.val / 4) := by
        have hi_lt : i.val < 16777216 := i.isLt
        exact c7_q_sib_honest o m k td v p (i.val / 4) (by omega)
      have hl6_eq : c7HeapOf o vt (((4194304 + i.val / 4) / 2 ^ 6) ^^^ 1) =
          heapR (((4194304 + i.val / 4) / 2 ^ 6) ^^^ 1) := by
        have hi_lt : i.val < 16777216 := i.isLt
        have hb := xor1_bounds (by omega : 65536 ≤ (4194304 + i.val / 4) / 2 ^ 6)
          (by omega : (4194304 + i.val / 4) / 2 ^ 6 < 131072) (by decide) (by decide)
        exact c7_heap_honest_full o m k td v p _ (Or.inr (Or.inl hb))
      have hmid_192 (lvl : Nat) (h7 : 7 ≤ lvl) (h13 : lvl ≤ 13) :
          (c7HeapOf o vt (((4194304 + i.val / 4) / 2 ^ lvl) ^^^ 1)).extractLsb' 0 192 =
            (heapR (((4194304 + i.val / 4) / 2 ^ lvl) ^^^ 1)).extractLsb' 0 192 := by
        have hi_lt : i.val < 16777216 := i.isLt
        have h1 : 512 ≤ (4194304 + i.val / 4) / 2 ^ lvl := by interval_cases lvl <;> omega
        have h2 : (4194304 + i.val / 4) / 2 ^ lvl < 65536 := by interval_cases lvl <;> omega
        have hb := xor1_bounds h1 h2 (by decide) (by decide)
        exact extract192_of_c238_eq (c7_heap_honest_mid_c238 o m k td v p _ hb.1 hb.2)
      unfold c7RecPrefixReal c7RecPrefixPhys; dsimp only
      rw [show (4194304 + i.val / 4) / 2 = (4194304 + i.val / 4) / 2 ^ 1 by omega,
          show (4194304 + i.val / 4) / 4 = (4194304 + i.val / 4) / 2 ^ 2 by omega,
          hfull_touch 1 (by omega) (by omega), hfull_touch 2 (by omega) (by omega), h0_eq]
      have h3 : (List.range 3).flatMap (fun idx =>
            bytesOf192 ((c7HeapOf o vt (((4194304 + i.val / 4) / 2 ^ (3 + idx)) ^^^ 1)).extractLsb' 0 192)) =
          (List.range 3).flatMap (fun idx =>
            bytesOf192 ((heapR (((4194304 + i.val / 4) / 2 ^ (3 + idx)) ^^^ 1)).extractLsb' 0 192)) := by
        apply List.flatMap_congr; intro idx hidx
        have hlt3 : idx < 3 := List.mem_range.mp hidx
        rw [hfull_touch (3 + idx) (by omega) (by omega)]
      have hp48 : (List.range 4).map (fun idx =>
            (c7HeapOf o vt (((4194304 + i.val / 4) / 2 ^ (2 + idx)) ^^^ 1)).extractLsb' 192 48) =
          (List.range 4).map (fun idx =>
            (heapR (((4194304 + i.val / 4) / 2 ^ (2 + idx)) ^^^ 1)).extractLsb' 192 48) := by
        apply List.map_congr_left; intro idx hidx
        have hlt4 : idx < 4 := List.mem_range.mp hidx
        rw [hfull_touch (2 + idx) (by omega) (by omega)]
      have h8 : (List.range 8).flatMap (fun j =>
            bytesOf192 ((c7HeapOf o vt (((4194304 + i.val / 4) / 2 ^ (6 + j)) ^^^ 1)).extractLsb' 0 192)) =
          (List.range 8).flatMap (fun j =>
            bytesOf192 ((heapR (((4194304 + i.val / 4) / 2 ^ (6 + j)) ^^^ 1)).extractLsb' 0 192)) := by
        apply List.flatMap_congr; intro j hj
        have hlt8 : j < 8 := List.mem_range.mp hj
        by_cases hj0 : j = 0
        · subst hj0; rw [hl6_eq]
        · rw [hmid_192 (6 + j) (by omega) (by omega)]
      rw [h3, hp48, h8]
      rfl
    have hstream_eq : c7StreamBits (c7HeapOf o vt) ordered = c7StreamBits heapR ordered := by
      unfold c7StreamBits
      have hbb : ordered.flatMap (bandBTailsBits (c7HeapOf o vt)) =
          ordered.flatMap (bandBTailsBits heapR) := by
        apply List.flatMap_congr; intro i _
        unfold bandBTailsBits
        apply List.flatMap_congr; intro j hj
        have hlt8 : j < 8 := List.mem_range.mp hj
        have hi_lt : i.val < 16777216 := i.isLt
        dsimp only
        by_cases hj0 : j = 0
        · subst hj0
          have hb := xor1_bounds (by omega : 65536 ≤ (4194304 + i.val / 4) / 2 ^ (6 + 0))
            (by omega : (4194304 + i.val / 4) / 2 ^ (6 + 0) < 131072) (by decide) (by decide)
          have hfeq : c7HeapOf o vt (((4194304 + i.val / 4) / 2 ^ (6 + 0)) ^^^ 1) =
              heapR (((4194304 + i.val / 4) / 2 ^ (6 + 0)) ^^^ 1) :=
            c7_heap_honest_full o m k td v p _ (Or.inr (Or.inl hb))
          rw [hfeq]
        · have hw46 : tailW.getD j 0 ≤ 46 := by interval_cases j <;> decide
          have h1 : 512 ≤ (4194304 + i.val / 4) / 2 ^ (6 + j) := by interval_cases j <;> omega
          have h2 : (4194304 + i.val / 4) / 2 ^ (6 + j) < 65536 := by interval_cases j <;> omega
          have hb := xor1_bounds h1 h2 (by decide) (by decide)
          exact tailBits_of_c238_eq hw46
            (c7_heap_honest_mid_c238 o m k td v p _ hb.1 hb.2)
      have hd8 : (capD8Nodes ordered).flatMap (fun n => bitsOfNat 229 (c7HeapOf o vt n).toNat) =
          (capD8Nodes ordered).flatMap (fun n => bitsOfNat 229 (heapR n).toNat) := by
        apply List.flatMap_congr; intro n hn
        have hmem := (List.mem_filter.mp hn).1
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hmem
        have := List.mem_range.mp hk'
        rw [c7_heap_honest_full o m k td v p _ (Or.inl ⟨by omega, by omega⟩)]
      have hhi : (capHiNodes ordered).flatMap (fun n => bitsOfNat 238 (c7HeapOf o vt n).toNat) =
          (capHiNodes ordered).flatMap (fun n => bitsOfNat 238 (heapR n).toNat) := by
        apply List.flatMap_congr; intro n hn
        have hmem := (List.mem_filter.mp hn).1
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hmem
        have := List.mem_range.mp hk'
        rw [c7_heap_honest_full o m k td v p _ (Or.inl ⟨by omega, by omega⟩)]
      rw [hbb, hd8, hhi]
    rw [hrec_eq, hstream_eq]

/-! ### Hiding for `c7BuilderPhys` -/

section HidingPhys
open CommitGolfCandidate.Permutation.NonceChain (Key)
open CommitGolfCandidate.Permutation.LinkedSalt
open CommitGolfCandidate.W64C7.Hiding

local instance c7PhysDiscrete {α : Type} : MeasurableSpace α := ⊤

noncomputable def c7PublicCompPhys {S O : Type} {n : Nat}
    (a : CommitGolf.Hiding.HidingAdversary S O n)
    (t : Nat) (c : Compression) (b : Bool) (r : CompleteSaltTape) : OracleComp World O := do
  let ch ← a.choose
  let ds ← queryDigests (if b then ch.message₁ else ch.message₀) r
  let qs ← queryQuartets ds
  let view := c7BuilderPhysFrom (fun g => qs.getD g 0) c ch.positions (fun i => r i.val) ds
  guardedView a t ch.aux view.1 view.2

attribute [local irreducible] queryDigests queryQuartets guardedView

private theorem c7_comp_phys_bound {S O : Type} {n t : Nat}
    (a : CommitGolf.Hiding.HidingAdversary S O n)
    (h : CommitGolf.Hiding.QueryBound a t) (c : Compression) (b : Bool) (r : CompleteSaltTape) :
    PublicQueryBound (c7PublicCompPhys a t c b r) (t + (2 * LENGTH + (4194304 + t))) := by
  unfold c7PublicCompPhys
  apply public_query_bound_bind (hiding_choose_query_bound a h); intro ch
  apply public_query_bound_bind (query_digests_bound _ _); intro ds
  apply public_query_bound_bind (query_quartets_bound ds); intro qs
  exact guarded_view_bound a t ch.aux _ _

private theorem c7_comp_phys_run {S O : Type} {n t : Nat}
    (a : CommitGolf.Hiding.HidingAdversary S O n)
    (h : CommitGolf.Hiding.QueryBound a t) (o : Oracle) (b : Bool) (r : CompleteSaltTape) :
    fixedOracleRun o (c7PublicCompPhys a t o.compression b r) =
      (do let ch ← fixedOracleRun o a.choose
          observeTranscriptView a (Quartet.honestView c7BuilderPhys) o.compression ch b
            (BiPermutation.equiv Block o.permutation) r) := by
  rw [c7PublicCompPhys, fixed_oracle_run_bind]
  apply bind_congr_of_forall_mem_support; intro ch hit
  rw [fixed_oracle_run_bind, query_digests_run, pure_bind, fixed_oracle_run_bind, query_quartets_run, pure_bind,
    reached_view o a h ch hit]
  let p := BiPermutation.equiv Block o.permutation
  let message := if b then ch.message₁ else ch.message₀
  let ds := pinnedFullLeafDigests p message r
  have same := c7BuilderPhys_from_congr
    (fun g => ((List.range 4194304).map (fun g => quartetLookup p g (quartetPayload ds g))).getD g 0)
    (fun g => quartetLookup p g (quartetPayload ds g)) (fun g inside => queried_quartets p ds g inside)
    o.compression ch.positions (fun i => r i.val) ds
  rw [same]
  simp only [observeTranscriptView, Quartet.honestView, fixedOracle, Equiv.symm_apply_apply,
    c7BuilderPhys, p, message, ds]

noncomputable def c7SampledLinkedPhys (σ : Schedule Permutation.CounterSalt.groups)
    {S O : Type} {n : Nat} (a : CommitGolf.Hiding.HidingAdversary S O n) (b : Bool) : ProbComp O := do
  let o ← Oracle.sample
  let ch ← fixedOracleRun o a.choose
  let k ← $ᵗ Key
  observeTranscriptView a (Quartet.honestView c7BuilderPhys) o.compression ch b
    (BiPermutation.equiv Block o.permutation) (salts σ o.permutation k)

private theorem c7_linked_phys_grouped (σ : Schedule Permutation.CounterSalt.groups)
    {S O : Type} {n t : Nat} (a : CommitGolf.Hiding.HidingAdversary S O n)
    (h : CommitGolf.Hiding.QueryBound a t) (b : Bool) :
    𝒟[c7SampledLinkedPhys σ a b] =
      𝒟[($ᵗ Compression) >>= fun c => linkedNonceGame σ c (c7PublicCompPhys a t c b)] := by
  simp only [c7SampledLinkedPhys, Oracle.sample, bind_assoc, pure_bind, linkedNonceGame]
  apply _root_.evalDist_bind_congr; intro c
  apply _root_.evalDist_bind_congr; intro π
  simp_rw [c7_comp_phys_run a h (⟨c, π⟩ : Oracle)]
  exact (distribution_bind_comm ($ᵗ Key) (fixedOracleRun ⟨c, π⟩ a.choose) _).symm

private theorem c7_iid_phys_grouped {S O : Type} {n t : Nat}
    (a : CommitGolf.Hiding.HidingAdversary S O n)
    (h : CommitGolf.Hiding.QueryBound a t) (b : Bool) :
    𝒟[sampledReferenceView a (Quartet.honestView c7BuilderPhys) b] =
      𝒟[($ᵗ Compression) >>= fun c => iidNonceGame c (c7PublicCompPhys a t c b)] := by
  simp only [sampledReferenceView, Oracle.sample, bind_assoc, pure_bind, iidNonceGame]
  apply _root_.evalDist_bind_congr; intro c
  trans 𝒟[do let π ← $ᵗ Perm
             let r ← $ᵗ SaltArray
             fixedOracleRun ⟨c, π⟩ (c7PublicCompPhys a t c b r)]
  · apply _root_.evalDist_bind_congr; intro π
    simp_rw [c7_comp_phys_run a h (⟨c, π⟩ : Oracle)]
    exact (distribution_bind_comm ($ᵗ SaltArray) (fixedOracleRun ⟨c, π⟩ a.choose) _).symm
  · exact distribution_bind_comm _ _ _

private theorem c7_linked_reference_hiding_phys (σ : Schedule Permutation.CounterSalt.groups)
    {S O : Type} {n t : Nat} (a : CommitGolf.Hiding.HidingAdversary S O n)
    (h : CommitGolf.Hiding.QueryBound a t) :
    measureTVDist (c7SampledLinkedPhys σ a false) (c7SampledLinkedPhys σ a true) ≤
      min 1 (((t : ℝ) + 1) / 2 ^ 120) := by
  have side (b : Bool) :
      measureTVDist (c7SampledLinkedPhys σ a b) (sampledReferenceView a (Quartet.honestView c7BuilderPhys) b) ≤
        linkedError (t + (2 * LENGTH + (4194304 + t))) := by
    have d := measureTVDist_bind_left_le_of_forall_le ($ᵗ Compression)
      (fun c => linkedNonceGame σ c (c7PublicCompPhys a t c b))
      (fun c => iidNonceGame c (c7PublicCompPhys a t c b))
      (δ := linkedError (t + (2 * LENGTH + (4194304 + t)))) (by unfold linkedError; positivity)
      (fun c => linked_oracle_distance σ _ _ _ (c7_comp_phys_bound a h c b))
    simpa only [measureTVDist, c7_linked_phys_grouped σ a h b, c7_iid_phys_grouped a h b] using d
  refine le_min (measureTVDist_le_one _ _) ?_
  by_cases small : t + 1 ≤ 2 ^ 120
  swap
  · apply (measureTVDist_le_one _ _).trans
    have large : 2 ^ 120 ≤ t + 1 := by omega
    have castLarge : (2 : ℝ) ^ 120 ≤ (t : ℝ) + 1 := by exact_mod_cast large
    exact (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ 120)).2 (by simpa using castLarge)
  have old : measureTVDist (sampledReferenceView a (Quartet.honestView c7BuilderPhys) false)
      (sampledReferenceView a (Quartet.honestView c7BuilderPhys) true) ≤ ((t : ℝ) + 1) / 2 ^ 121 := by
    unfold measureTVDist
    rw [(sampled_reference_eq a c7BuilderPhys false).evalDist_eq,
        (sampled_reference_eq a c7BuilderPhys true).evalDist_eq]
    apply measureTVDist_bind_left_le_of_forall_le _ _ _ (by positivity)
    intro c
    exact final_reference_hiding_sharp global_frame a c7BuilderPhys c t h small
  have right := side true
  rw [measureTVDist_comm] at right
  have combined := (measureTVDist_triangle (c7SampledLinkedPhys σ a false)
    (sampledReferenceView a (Quartet.honestView c7BuilderPhys) false) _).trans
    (add_le_add (side false) ((measureTVDist_triangle _ (sampledReferenceView a (Quartet.honestView c7BuilderPhys) true) _).trans
      (add_le_add old right)))
  refine combined.trans ?_
  have bound := Permutation.LinkedSalt.budget t
  unfold linkedError
  linarith

def C7LinkedRefinesPhys (σ : Schedule Permutation.CounterSalt.groups) (scheme : Scheme) : Prop :=
  ∀ (o : Oracle) (m : Message) (p : Positions), fixedOracleRun o (executableTranscript scheme m p) =ᵈ
    (do let k ← $ᵗ Key
        pure (Quartet.honestView c7BuilderPhys o.compression (BiPermutation.equiv Block o.permutation) m p
          (salts σ o.permutation k)))

theorem scheme_hiding_of_c7_linked_phys (σ : Schedule Permutation.CounterSalt.groups)
    (scheme : Scheme) (refines : C7LinkedRefinesPhys σ scheme) :
    scheme.Hiding (fun _ budget => min 1 (((budget : ℝ) + 1) / 2 ^ 120)) := by
  constructor
  · intro _ budget; positivity
  · intro openingSize budget _ State Output adversary bounded
    unfold measureTVDist
    have exe (which : Bool) :
        CommitGolf.Hiding.runHiding (CommitGolf.Hiding.hidingExperiment scheme adversary which) =ᵈ
          c7SampledLinkedPhys σ adversary which := by
      have grouping :
          CommitGolf.Hiding.hidingExperiment scheme adversary which = (do
            let challenge ← adversary.choose
            let message := if which then challenge.message₁ else challenge.message₀
            let (root, proof) ← executableTranscript scheme message challenge.positions
            adversary.observe challenge.aux root proof) := by
        simp [CommitGolf.Hiding.hidingExperiment, executableTranscript, bind_assoc]
      have counted :
          CommitGolf.Hiding.runHiding (CommitGolf.Hiding.hidingExperiment scheme adversary which) =
            (Oracle.sample >>= fun o => fixedOracleRun o (CommitGolf.Hiding.hidingExperiment scheme adversary which)) := by
        simp only [CommitGolf.Hiding.runHiding, fixedOracleRun, map_eq_bind_pure_comp, Function.comp_def]
      rw [counted, c7SampledLinkedPhys]
      apply EvalDistEq.bind_right; intro oracle
      rw [grouping, fixed_oracle_run_bind]
      apply EvalDistEq.bind_right; intro challenge
      rw [fixed_oracle_run_bind]
      let message := if which then challenge.message₁ else challenge.message₀
      apply ((refines oracle message challenge.positions).bind_left
        (fun (view : Commitment × Proof) => fixedOracleRun oracle
          (adversary.observe challenge.aux view.1 view.2))).trans
      simp only [bind_assoc, pure_bind, observeTranscriptView, message]
      apply EvalDistEq.bind_right; intro salts
      have eqO : fixedOracle oracle.compression (BiPermutation.equiv Block oracle.permutation) = oracle := by
        unfold fixedOracle; rw [Equiv.symm_apply_apply]
      rw [eqO]
    rw [(exe false).evalDist_eq, (exe true).evalDist_eq]
    exact c7_linked_reference_hiding_phys σ adversary bounded

end HidingPhys

theorem c7_linked_refines_phys :
    C7LinkedRefinesPhys QuartetCounterCertificate.linkedSchedule Artifact.submission.scheme := by
  intro o m p
  have hcommit : fixedOracleRun o (Artifact.submission.scheme.commit m) =
      (do let k ← $ᵗ CommitGolfCandidate.Permutation.NonceChain.Key
          pure (Artifact.submission.readCommit (c7Output (c7Terminal o m k)))) := by
    change fixedOracleRun o (Artifact.submission.readCommit <$> Artifact.submission.run .commit m) = _
    rw [fixed_oracle_run_map]
    unfold fixedOracleRun
    rw [Commit.counted o m]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    rfl
  change fixedOracleRun o (do
    let c ← Artifact.submission.scheme.commit m
    let pf ← Artifact.submission.scheme.opening c.2 p
    pure (c.1, pf)) =ᵈ _
  rw [fixed_oracle_run_bind, hcommit, bind_assoc]
  apply EvalDistEq.bind_right; intro k
  have hopen := c7_opening_fixed o (Artifact.submission.readCommit (c7Output (c7Terminal o m k))).2 p
  change fixedOracleRun o (do
    let pf ← Artifact.submission.scheme.opening (Artifact.submission.readCommit (c7Output (c7Terminal o m k))).2 p
    pure ((Artifact.submission.readCommit (c7Output (c7Terminal o m k))).1, pf)) =ᵈ _
  rw [fixed_oracle_run_bind]
  have hstep : (do
      let pf ← fixedOracleRun o (Artifact.submission.scheme.opening (Artifact.submission.readCommit (c7Output (c7Terminal o m k))).2 p)
      fixedOracleRun o (pure ((Artifact.submission.readCommit (c7Output (c7Terminal o m k))).1, pf))) =
      pure ((Artifact.submission.readCommit (c7Output (c7Terminal o m k))).1,
        c7ProofOf o (Artifact.submission.readCommit (c7Output (c7Terminal o m k))).2 p) := by
    rw [hopen, pure_bind, fixed_oracle_run_pure]
  rw [hstep]
  have hphys := Commit.physical o m k
  have hroot : (Artifact.submission.readCommit (c7Output (c7Terminal o m k))).1 =
      (Quartet.honestView c7BuilderPhys o.compression (BiPermutation.equiv Block o.permutation) m p
        (Permutation.LinkedSalt.salts QuartetCounterCertificate.linkedSchedule o.permutation k)).1 := by
    rw [hphys.1, c7Heap_eq_c7HeapFrom]
    unfold Quartet.honestView c7BuilderPhys c7BuilderPhysFrom QuartetCommit.physicalHeap upperHeap
    rfl
  have hpf := c7_proofOf_honest o m k _ p hphys.2
  rw [hroot, hpf]

theorem c7_hiding : Artifact.submission.scheme.Hiding HIDING_ERROR :=
  scheme_hiding_of_c7_linked_phys QuartetCounterCertificate.linkedSchedule
    Artifact.submission.scheme c7_linked_refines_phys

#print axioms c7_opening_fixed
#print axioms c7_opening_resources
#print axioms c7_hiding

end CommitGolfCandidate.W64C7.OpenLaw
