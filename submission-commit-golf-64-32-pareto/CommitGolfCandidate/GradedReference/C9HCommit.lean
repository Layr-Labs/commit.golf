import CommitGolfCandidate.GradedReference.C9HUp
import CommitGolfCandidate.GradedReference.C9CCommit
import CommitGolfCandidate.GradedReference.C9GHon
import CommitGolfCandidate.GradedReference.CapWorkspace
import CommitGolfCandidate.GradedReference.TwoPermutationRootBytes

/-! # C9 premise 5 (H1): the commit's end state under a fixed oracle

* `commit_fixed9`: under a fixed oracle the candidate's commit is the salt draws followed by one
  deterministic end state `commitEnd9` (the leader's `commit_fixed`, for our parent phase; the parent
  phase makes public queries only, `rp_parent9`).
* `commit_end9`: for every message and every draw sequence, `commitEnd9` holds the honest root
  `gradedHeap 1` in the commitment buffer, `gradedHeap n` at every internal heap slot `n`, and every
  leaf's permutation reply in the reply area (the leader's `commit_end_facts`, with the graded heap). -/

namespace GradedParent.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedTwoPermutation GradedTwoPermutation.RV64
open GradedTwoPermutation.Sampling
open GradedTwoPermutation.RV64.R1bParents (ip nodeIP laneState nextState)
open GradedTwoPermutation.RV64.C3Leaves (memoryView_congr c3_read_compression)
open GradedParent.C7 (AS Sim W4 W4_congr arun astep)
open GradedParent.C2.T GradedParent.C2.T.Rows
open GradedTwoPermutation.RV64.C9Lead (OutTree)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

/-! ### Public-only computations -/

/-- The computation makes only public queries (some count). -/
def RP (oracle : Oracle) {α : Type} (p : OracleComp World α) : Prop := ∃ c, RunPublic oracle p c

theorem rp_pure (oracle : Oracle) {α : Type} (a : α) : RP oracle (pure a) := ⟨0, run_pure_public oracle a⟩

theorem rp_bind {oracle : Oracle} {α β : Type} {p : OracleComp World α} {f : α → OracleComp World β}
    (hp : RP oracle p) (hf : ∀ a, RP oracle (f a)) : RP oracle (p >>= f) := by
  obtain ⟨k, hk⟩ := hp
  obtain ⟨l, hl⟩ := hf (checkEvaluation oracle p).1
  refine ⟨k + l, ?_⟩
  unfold RunPublic at *
  rw [oracle_run_bind, hk, pure_bind]
  dsimp only
  rw [hl, pure_bind, check_evaluation_bind]

theorem rp_query (oracle : Oracle) (x : BitVec COMPRESSION_INPUT_LENGTH) :
    RP oracle (liftM (World.query (.inr (.inl x))) : OracleComp World (BitVec 256)) :=
  ⟨1, run_query_public oracle _⟩

theorem rp_cq (oracle : Oracle) (s : MachineState) : RP oracle (cq s) := by
  unfold cq
  exact rp_bind (rp_query oracle _) (fun _ => rp_pure oracle _)

theorem rp_cqs (oracle : Oracle) : ∀ (c : Nat) (s : MachineState), RP oracle (cqs c s)
  | 0, s => by rw [cqs]; exact rp_pure oracle s
  | c + 1, s => by rw [cqs]; exact rp_bind (rp_cq oracle s) (fun u => rp_cqs oracle c u)

theorem rp_hnode (oracle : Oracle) (k : Nat) (m : BitVec 12) (j : Nat) (s : MachineState) :
    RP oracle (hnode k m j s) := by
  unfold hnode
  exact rp_bind (rp_cq oracle _) (fun _ => rp_bind (rp_cqs oracle _ _) (fun _ =>
    rp_bind (rp_cq oracle _) (fun _ => rp_pure oracle _)))

theorem rp_hnodes (oracle : Oracle) (k : Nat) (m : BitVec 12) :
    ∀ (j c : Nat) (s : MachineState), RP oracle (hnodes k m j c s)
  | _, 0, s => by rw [hnodes]; exact rp_pure oracle s
  | j, c + 1, s => by
    rw [hnodes]; exact rp_bind (rp_hnode oracle k m j s) (fun u => rp_hnodes oracle k m (j + 1) c u)

theorem rp_hblock (oracle : Oracle) (k : Nat) (m : BitVec 12) (br : Instr) (s : MachineState) :
    RP oracle (hblock k m br s) := by
  unfold hblock
  exact rp_bind (rp_hnodes oracle k m 0 32 s) (fun _ => rp_bind (rp_pure oracle _) (fun _ => rp_pure oracle _))

theorem rp_hloop (oracle : Oracle) (k : Nat) (m : BitVec 12) (br : Instr) :
    ∀ (c : Nat) (s : MachineState), RP oracle (hloop k m br c s)
  | 0, s => by rw [hloop]; exact rp_pure oracle s
  | c + 1, s => by rw [hloop]; exact rp_bind (rp_hblock oracle k m br s) (fun u => rp_hloop oracle k m br c u)

theorem rp_heightA (oracle : Oracle) (h : Nat) (o : BitVec 13) (B : Nat) (s : MachineState) :
    RP oracle (heightA h o B s) := by
  unfold heightA
  exact rp_bind (rp_pure oracle _) (fun u => rp_hloop oracle _ _ _ B u)

theorem rp_heightC (oracle : Oracle) (h : Nat) (jo : BitVec 21) (o : BitVec 13) (B : Nat) (s : MachineState) :
    RP oracle (heightC h jo o B s) := by
  unfold heightC
  exact rp_bind (rp_pure oracle _) (fun _ => rp_bind (rp_pure oracle _) (fun u2 =>
    rp_bind (rp_hloop oracle _ _ _ B u2) (fun _ => rp_pure oracle _)))

theorem rp_hard (oracle : Oracle) (s : MachineState) : RP oracle (hard s) := by
  unfold hard
  exact rp_bind (rp_heightA ..) (fun _ => rp_bind (rp_heightA ..) (fun _ => rp_bind (rp_heightA ..) (fun _ =>
    rp_bind (rp_heightC ..) (fun _ => rp_bind (rp_heightC ..) (fun _ => rp_bind (rp_heightC ..) (fun _ =>
    rp_bind (rp_heightC ..) (fun _ => rp_bind (rp_heightC ..) (fun _ =>
    rp_bind (rp_pure oracle _) (fun _ => rp_pure oracle _)))))))))

theorem rp_traceC (oracle : Oracle) : ∀ (c n : Nat) (s : MachineState), RP oracle (traceC c n s)
  | 0, _, s => by rw [traceC]; exact rp_pure oracle s
  | c + 1, n, s => by
    rw [traceC]; exact rp_bind (rp_query oracle _) (fun v => rp_traceC oracle c (n - 1) _)

theorem rp_laneC (oracle : Oracle) (s : MachineState) (n : Nat) : RP oracle (laneC s n) := by
  unfold laneC
  exact rp_bind (rp_query oracle _) (fun _ => rp_pure oracle _)

theorem rp_t1C (oracle : Oracle) (z : MachineState) : RP oracle (t1C z) := by
  unfold t1C
  exact rp_bind (rp_pure oracle _) (fun _ => rp_bind (rp_pure oracle _) (fun _ =>
    rp_bind (rp_pure oracle _) (fun _ => rp_pure oracle _)))

theorem rp_hC (oracle : Oracle) (z : MachineState) : RP oracle (hC z) := by
  unfold hC
  exact rp_bind (rp_pure oracle _) (fun _ => rp_bind (rp_pure oracle _) (fun _ => rp_pure oracle _))

theorem rp_endC (oracle : Oracle) (z : MachineState) : RP oracle (endC z) := by
  unfold endC
  exact rp_bind (rp_pure oracle _) (fun _ => rp_bind (rp_pure oracle _) (fun _ =>
    rp_bind (rp_pure oracle _) (fun _ => rp_pure oracle _)))

theorem rp_hPhase (oracle : Oracle) (s : MachineState) : RP oracle (hPhase s) := by
  unfold hPhase hLane
  exact rp_bind (rp_bind (rp_query oracle _) (fun _ => rp_pure oracle _)) (fun _ =>
    rp_bind (rp_pure oracle _) (fun u => rp_hard oracle u))

theorem rp_upper9 (oracle : Oracle) (s : MachineState) : RP oracle (upper9 s) := by
  unfold upper9
  exact rp_bind (rp_pure oracle _) (fun _ => rp_bind (rp_traceC ..) (fun a =>
    rp_bind (rp_bind (rp_laneC oracle a _) (fun z => rp_t1C oracle z)) (fun _ =>
    rp_bind (rp_traceC ..) (fun c => rp_bind (rp_bind (rp_laneC oracle c _) (fun z => rp_hC oracle z)) (fun _ =>
    rp_bind (rp_hPhase ..) (fun _ => rp_bind (rp_traceC ..) (fun f =>
    rp_bind (rp_laneC oracle f _) (fun z => rp_endC oracle z))))))))

theorem rp_parent9 (oracle : Oracle) (s : MachineState) : RP oracle (parentPhase9 s) := by
  unfold parentPhase9
  exact rp_bind ⟨_, counted_lowerP oracle _ 256⟩ (fun _ => rp_upper9 oracle _)

/-! ### The commit under a fixed oracle -/

/-- The candidate commit's end state for given draws. -/
def commitEnd9 (oracle : Oracle) (initial : MachineState) (wss : List (List (BitVec 256))) : MachineState :=
  rootPrefix (checkEvaluation oracle (parentPhase9 (C3P.C9Lead.exitState
    (C3P.C9Lead.leafDet oracle wss 0 (C3P.C9Lead.firstState initial))))).1 10

/-- **The commit under a fixed oracle**: the draws, then one deterministic end state. -/
theorem commit_fixed9 (oracle : Oracle) (initial : MachineState) :
    fixedOracleRun oracle (commitTrace9 initial) =
      ((List.range 2048).mapM (fun _ => (List.range 4096).mapM (fun _ => ($ᵗ BitVec 256 : ProbComp (BitVec 256)))) >>=
        fun wss => pure (⟨.success, commitEnd9 oracle initial wss, 1270420997, 84186367⟩ : Execution)) := by
  unfold commitTrace9
  rw [C3P.C9Lead.leaf_fixed]
  apply bind_congr
  intro wss
  obtain ⟨c, hc⟩ := rp_parent9 oracle
    (C3P.C9Lead.exitState (C3P.C9Lead.leafDet oracle wss 0 (C3P.C9Lead.firstState initial)))
  rw [C3P.C9Lead.fixed_public_bind oracle _ _ hc, fixed_oracle_run_pure]
  rfl

/-! ### The graded heap: the content premises -/

theorem hard_index_of (hh : H) (n : Nat) (h1 : lo hh ≤ n) (h2 : n < 2 * lo hh) : C8.hardIndex n = hh := by
  unfold lo at h1 h2
  fin_cases hh <;> simp at h1 h2 <;> unfold C8.hardIndex <;> split_ifs <;> first | rfl | omega

theorem graded_par (C : Compression) (L : DigestTape) (hh : H) : ParH C (C8.gradedHeap C L) hh := by
  intro n h1 h2
  have := lo_ge hh
  have := lo_le hh
  have hL : (LENGTH : Nat) = 16777216 := rfl
  rw [C8.gradedHeap, dite_eq_left (show 0 < n ∧ n < LENGTH by omega),
    ite_eq_left (show 256 ≤ n ∧ n < 65536 by omega)]
  unfold C8.hardParent
  rw [hard_index_of hh n h1 h2, chainFrom_keyAt]

theorem graded_canon (C : Compression) (L : DigestTape) : Canon (C8.gradedHeap C L) := fun j h1 h2 => by
  have a := gH_lt C L (node := j) (by omega) (by omega)
  have b : nW j ≤ 238 := by unfold nW; split_ifs <;> omega
  exact lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) b)

theorem graded_raw (C : Compression) (L : DigestTape) (i : Nat) (h1 : hybridCut < i) (h2 : i < LENGTH) :
    C8.gradedHeap C L i = C (C8.gradedHeap C L (2 * i + 1) ++ C8.gradedHeap C L (2 * i)) := by
  have hL : (LENGTH / 2 : Nat) = 8388608 := rfl
  change 8388607 < i at h1
  rw [C8.gradedHeap, dite_eq_left (show 0 < i ∧ i < LENGTH by omega),
    ite_eq_right (show ¬ (256 ≤ i ∧ i < 65536) by omega), Hybrid.normalize, hL,
    ite_eq_right (show ¬ i < 8388608 by omega)]
  rfl

theorem graded_lane (C : Compression) (L : DigestTape) (i : Nat) (h1 : 0 < i) (h2 : i < 8388608)
    (h3 : i < 256 ∨ 65536 ≤ i) :
    C8.gradedHeap C L i = R1bParents.retained i (C (C8.gradedHeap C L (2 * i + 1) ++ C8.gradedHeap C L (2 * i))) := by
  have hL : (LENGTH / 2 : Nat) = 8388608 := rfl
  rw [C8.gradedHeap, dite_eq_left (show 0 < i ∧ i < LENGTH by have hL : (LENGTH : Nat) = 16777216 := rfl; omega),
    ite_eq_right (show ¬ (256 ≤ i ∧ i < 65536) by omega), Hybrid.normalize, hL, ite_eq_left h2]
  unfold R1bParents.retained
  split <;> rfl

theorem Det.bind_eval {oracle : Oracle} {α β : Type} {t : OracleComp World α} {k : α → OracleComp World β}
    {P : β → Prop} (h : Det oracle (k (checkEvaluation oracle t).1) P) : Det oracle (t >>= k) P :=
  Det.bind h

/-! ### The parent phase with content -/

/-- The upper phase after the lower phase, for any lower-phase output `out`. -/
theorem after_lower9 (oracle : Oracle) (X : MachineState) (heap : Nat → BitVec 256)
    (tree : ∀ i, 0 < i → i < 8388608 → (i < 256 ∨ 65536 ≤ i) →
      heap i = R1bParents.retained i (oracle.compression (heap (2 * i + 1) ++ heap (2 * i))))
    (par : ∀ hh : H, ParH oracle.compression heap hh) (can : Canon heap)
    (out : MachineState) (lc : C9Lead.LowerContentP out heap hybridCut) (lr : ParentRegsP out hybridCut)
    (lf : ∀ w < 2 ^ 33, OutTree w → memoryView out w = memoryView (C9Lead.hybridStart X) w)
    (pd : PadA (memoryView X) 0) :
    Det oracle (upper9 (out.setPC 4180)) (fun F => NC heap 0 F ∧
      ∀ w < 2 ^ 33, treeWord (2 ^ 24) ≤ w → memoryView F w = memoryView X w) := by
  have t0 : T0 = 536871428 := rfl
  have mS : (C9Lead.hybridStart X).mem = X.mem := C9Lead.hybrid_start_mem X
  have cutRegs := regs_of_cut out lr
  have nr : ParentRegs (out.setPC 4180) 8388607 :=
    ⟨cutRegs.source, cutRegs.target, cutRegs.selector, cutRegs.size, cutRegs.primitive, cutRegs.heap⟩
  have nU : NC heap 8388607 (out.setPC 4180) := fun j h1 h2 => by
    unfold nodeDigest
    rw [read_buffer_memory_congr (out.setPC 4180) out rfl]
    exact lc.nodes j h1 h2
  have vo : ∀ w < 2 ^ 33, OutTree w → memoryView (out.setPC 4180) w = memoryView X w := fun w wb o => by
    rw [congrFun (memoryView_congr (show (out.setPC 4180).mem = out.mem from rfl)) w, lf w wb o]
    exact congrFun (memoryView_congr mS) w
  have pdU : PadA (memoryView (out.setPC 4180)) 0 :=
    padA_congr pd (fun x h1 h2 => vo x (by omega) (by left; rw [tw_T0]; omega))
  refine Det.mono (upper_content oracle heap (out.setPC 4180) rfl nr tree par can nU pdU)
    (fun F ⟨nF, fF⟩ => ⟨nF, fun w wb above => ?_⟩)
  rw [fF w wb (Or.inr above)]
  exact vo w wb (Or.inr above)

theorem parent_content9 (oracle : Oracle) (X : MachineState) (heap : Nat → BitVec 256)
    (pregs : ParentRegsP X (2 ^ 24 - 1))
    (raw : ∀ i, hybridCut < i → i < LENGTH → heap i = oracle.compression (heap (2 * i + 1) ++ heap (2 * i)))
    (tree : ∀ i, 0 < i → i < 8388608 → (i < 256 ∨ 65536 ≤ i) →
      heap i = R1bParents.retained i (oracle.compression (heap (2 * i + 1) ++ heap (2 * i))))
    (par : ∀ hh : H, ParH oracle.compression heap hh) (can : Canon heap)
    (inputs : ∀ n, hybridCut < n → n < LENGTH → parentInputP X n = heap (2 * n + 1) ++ heap (2 * n))
    (pd : PadA (memoryView X) 0) :
    Det oracle (parentPhase9 X) (fun F => NC heap 0 F ∧
      ∀ w < 2 ^ 33, treeWord (2 ^ 24) ≤ w → memoryView F w = memoryView X w) := by
  unfold parentPhase9
  refine Det.bind_eval ?_
  have mS : (C9Lead.hybridStart X).mem = X.mem := C9Lead.hybrid_start_mem X
  have prior : C9Lead.LowerContentP (C9Lead.hybridStart X) heap (hybridCut + fullSpan * 256) :=
    ⟨fun n lo hi => by change hybridCut + fullSpan * 256 < n at lo; change n < 2 ^ 24 at hi
                       unfold hybridCut fullSpan at lo; omega,
     fun n lo hi => by
       rw [parentInputP, read_buffer_memory_congr _ X mS]; exact inputs n lo hi⟩
  have regs' : ParentRegsP (C9Lead.hybridStart X) (hybridCut + fullSpan * 256) := by
    rw [show hybridCut + fullSpan * 256 = 2 ^ 24 - 1 by decide]
    exact C9Lead.hybrid_start_regsP X _ pregs
  have both := C9Lead.hybrid_lower_contentP oracle (C9Lead.hybridStart X) heap fullSpan 256 (by decide) raw
    prior regs'
  exact after_lower9 oracle X heap tree par can _ both.1 both.2
    (C9Lead.lower_out fullSpan 256 (C9Lead.hybridStart X) (by decide) _
      (check_evaluation_support oracle (hybridLowerP 256 (C9Lead.hybridStart X)))) pd

/-! ### The commit's end state -/

/-- The honest leaf digests. -/
abbrev pLeaves9 (oracle : Oracle) (msg : Message) (salts : CompleteSaltTape) : DigestTape :=
  c3pFullLeafDigests oracle.compression (BiPermutation.equiv Block oracle.permutation) msg salts

/-- Leaf `j`'s permutation input. -/
def pInput9 (oracle : Oracle) (msg : Message) (salts : CompleteSaltTape) (j : Index) : Block :=
  c3pPermInput oracle.compression j (saltWords (salts j)) (messageWords msg j)

theorem root_word9 (F : MachineState) (x8 : F.getReg .x8 = 4294971392) (w : Nat) (above : 536871428 ≤ w)
    (bound : w + 8 < 2 ^ 33) : memoryView (rootPrefix F 10) w = memoryView F w := by
  have e := root_preserves_heap_buffer F x8 w 8 (by omega) (by omega) (by decide)
  rwa [read_word, read_word] at e

theorem commit_data_nil : (GradedReferenceImage.submission.image .commit).data = [] := by
  rw [← packed_manifest_image]; rfl

theorem commit_zero_word (msg : Message) (w : Nat) (hw : w < 8) :
    memoryView (GradedReferenceImage.submission.initialState .commit msg) w = 0 := by
  show (GradedReferenceImage.submission.initialState .commit msg).getMem (BitVec.ofNat 64 (8 * w)) = 0
  apply cap_initial_zero_word GradedReferenceImage.submission .commit msg (8 * w) (by omega) commit_data_nil
  intro buffer member
  simp only [Submission.inputBuffers, List.mem_cons, List.not_mem_nil, or_false] at member
  subst member
  simp only [messageBuffer]
  rw [layout9.message]
  omega

/-- **The commit's end state (H1).** For every message and draw sequence the candidate's commit ends
with the honest root in the commitment buffer, the graded heap at every internal heap slot and every
leaf's permutation reply in the reply area. -/
theorem commit_end9 (oracle : Oracle) (msg : Message) (wss : List (List (BitVec 256)))
    (len : wss.length = 2048) (lens : ∀ ws ∈ wss, ws.length = 4096) :
    let R := commitEnd9 oracle (GradedReferenceImage.submission.initialState .commit msg) wss
    let salts := pairedSaltTape wss.flatten
    let heap := C8.gradedHeap oracle.compression (pLeaves9 oracle msg salts)
    readBuffer R 4294971392 32 = heap 1 ∧
      (∀ n, 0 < n → n < LENGTH → readBuffer R (8 * treeWord n) 32 = heap n) ∧
      (∀ j (hj : j < 2 ^ 24), (window (memoryView R) (C3P.replyW + 25 * j) : Words 25) =
        replyWords (oracle.permutation (pInput9 oracle msg salts ⟨j, hj⟩))) := by
  intro R salts heap
  let initial := GradedReferenceImage.submission.initialState .commit msg
  have entry := commit_entry9 GradedReferenceImage.submission layout9 msg
  let S := C3P.C9Lead.firstState initial
  obtain ⟨regs0, x21, x8, x9, x19⟩ := C3P.C9Lead.first_regs initial entry rfl
  have inv0 : C3P.C9Lead.LoopRegs S 0 4294971392 4294971424 536870912 := ⟨regs0, x21, x8, x9, x19⟩
  let L := C3P.C9Lead.leafDet oracle wss 0 S
  obtain ⟨lend, _, lframe⟩ := C3P.C9Lead.leaf_det oracle _ _ _ wss S len lens inv0
  let X := C3P.C9Lead.exitState L
  obtain ⟨pregs, ppc, p8⟩ := C3P.C9Lead.exit_regs L lend.x5 lend.stop lend.out lend.heap lend.stride
  have X8 : X.getReg .x8 = 4294971392 := p8.trans lend.out
  let F := (checkEvaluation oracle (parentPhase9 X)).1
  have hit : F ∈ support (parentPhase9 X) := check_evaluation_support oracle _
  obtain ⟨fregs, _, f8⟩ := parent_phase9_post X pregs ppc hit
  have F8 : F.getReg .x8 = 4294971392 := f8.trans X8
  have F9 : F.getReg .x9 = 4294971424 := by rw [fregs.heap]; rfl
  have mS : ∀ j (hj : j < 2 ^ 24), (window (memoryView S) (512 + 32 * j) : Words 32) = messageWords msg ⟨j, hj⟩ := by
    intro j hj
    rw [C3P.C9Lead.first_state_mem]
    exact C3P.C9Lead.message_window GradedReferenceImage.submission layout9.message msg j hj
  have replies : ∀ j (hj : j < 2 ^ 24), (window (memoryView L) (C3P.replyW + 25 * j) : Words 25) =
      replyWords (oracle.permutation (pInput9 oracle msg salts ⟨j, hj⟩)) := by
    intro j hj
    rw [C3P.C9Lead.leaf_reply oracle _ _ _ wss S len lens inv0 j hj, mS j hj]
    rfl
  have inputs : ∀ n, hybridCut < n → n < LENGTH → parentInputP X n = heap (2 * n + 1) ++ heap (2 * n) := by
    intro n lo hi
    change 8388607 < n at lo
    change n < 16777216 at hi
    have hk : 2 * (n - 2 ^ 23) + 1 < 2 ^ 24 := by omega
    have hk0 : 2 * (n - 2 ^ 23) < 2 ^ 24 := by omega
    unfold parentInputP
    rw [c3_read_compression, show pairWord n = C3P.replyW + 25 * (2 * (n - 2 ^ 23)) + 21 by
        unfold pairWord C3P.replyW; omega, C3P.C9Lead.exit_state_mem]
    rw [C3P.C9Lead.pair_parent_input (memoryView L) _ _ _ (replies (2 * (n - 2 ^ 23)) (by omega))
      (by rw [show C3P.replyW + 25 * (2 * (n - 2 ^ 23)) + 25 = C3P.replyW + 25 * (2 * (n - 2 ^ 23) + 1) by omega]
          exact replies _ hk)]
    have e0 : heap (2 * n) = c3pEvenDigest (oracle.permutation (pInput9 oracle msg salts ⟨2 * (n - 2 ^ 23), hk0⟩)) := by
      have := C8.gradedHeap_leaf oracle.compression (pLeaves9 oracle msg salts) ⟨2 * (n - 2 ^ 23), hk0⟩
      rw [show LENGTH + 2 * (n - 2 ^ 23) = 2 * n by have hL : LENGTH = 16777216 := rfl; omega] at this
      show C8.gradedHeap oracle.compression (pLeaves9 oracle msg salts) (2 * n) = _
      rw [this]
      simp only [pLeaves9, c3pFullLeafDigests, c3pLeafDigest, c3pDigestWindow]
      rw [ite_eq_left (show c3pEven ⟨2 * (n - 2 ^ 23), hk0⟩ by unfold c3pEven; simp only; omega)]
      rfl
    have e1 : heap (2 * n + 1) =
        outputDigest (oracle.permutation (pInput9 oracle msg salts ⟨2 * (n - 2 ^ 23) + 1, hk⟩)) := by
      have := C8.gradedHeap_leaf oracle.compression (pLeaves9 oracle msg salts) ⟨2 * (n - 2 ^ 23) + 1, hk⟩
      rw [show LENGTH + (2 * (n - 2 ^ 23) + 1) = 2 * n + 1 by have hL : LENGTH = 16777216 := rfl; omega] at this
      show C8.gradedHeap oracle.compression (pLeaves9 oracle msg salts) (2 * n + 1) = _
      rw [this]
      simp only [pLeaves9, c3pFullLeafDigests, c3pLeafDigest, c3pDigestWindow]
      rw [ite_eq_right (show ¬ c3pEven ⟨2 * (n - 2 ^ 23) + 1, hk⟩ by unfold c3pEven; simp only; omega)]
      rfl
    rw [e0, e1]
  have zX : ∀ w, w < 8 → memoryView X w = 0 := fun w hw => by
    rw [C3P.C9Lead.exit_state_mem, lframe w (by omega) (fun g _ hb => by
      unfold C3P.C9Lead.blockR C3P.E0 C3P.D0 C3P.replyW at hb; omega), C3P.C9Lead.first_state_mem]
    exact commit_zero_word msg w hw
  have pd : PadA (memoryView X) 0 :=
    ⟨zX 4 (by decide), zX 5 (by decide), zX 6 (by decide), by rw [zX 7 (by decide)]; rfl⟩
  obtain ⟨nodes, frame⟩ := parent_content9 oracle X heap pregs
    (graded_raw oracle.compression (pLeaves9 oracle msg salts))
    (graded_lane oracle.compression (pLeaves9 oracle msg salts))
    (graded_par oracle.compression (pLeaves9 oracle msg salts))
    (graded_canon oracle.compression (pLeaves9 oracle msg salts)) inputs pd
  refine ⟨?_, ?_, ?_⟩
  · rw [show R = rootPrefix F 10 from rfl, root_copy_output F F9 F8]
    exact nodes 1 (by decide) (by decide)
  · intro n lo hi
    rw [show R = rootPrefix F 10 from rfl,
      root_preserves_heap_buffer F F8 (treeWord n) 32 (by unfold treeWord; omega)
        (by unfold treeWord; change n < 16777216 at hi; omega) (by decide)]
    exact nodes n lo hi
  · intro j hj
    rw [← replies j hj]
    funext ⟨k, hk⟩
    simp only [window]
    have wb : C3P.replyW + 25 * j + k < 2 ^ 33 := by unfold C3P.replyW; omega
    rw [show R = rootPrefix F 10 from rfl, root_word9 F F8 _ (by unfold C3P.replyW; omega)
      (by unfold C3P.replyW; omega), frame _ wb (by unfold treeWord C3P.replyW; omega), C3P.C9Lead.exit_state_mem]

end GradedParent.C9
