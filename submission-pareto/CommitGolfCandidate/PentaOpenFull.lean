import CommitGolfCandidate.PentaOpenHeader
import CommitGolfCandidate.QuadOpeningProofBytes

/-! Full-group penta linked-chain (`L = 34`, K1 paired in-place) opener end to end:
- empty opening (`p.card = 0`): 6 cycles, 0 oracle calls, 0 bytes.
- `p.card = 1`: 31-cycle header -> salt-materializing loop (`≤ 298` cycles, `≤ 34` calls)
  -> setup + 1 record (`202` cycles, `14` calls) -> LD/SD cap copy (`5,345` cycles, `0` calls):
  total `≤ 48 ≤ 100` oracle calls.
- `p.card ≥ 2`: 31-cycle header -> salt-materializing loop (`≤ 297*k + 1` cycles, `≤ 34*k` calls)
  -> setup + `k` records + permutation cap copy (`175*k + 929` cycles, `14*k + 84` calls):
  total `≤ 48*k + 84 ≤ 100*k` oracle calls.
For `k = 128`: `≤ 31 + 38,017 + 23,329 = 61,377` cycles, `152,288` bytes. -/
namespace TwoPermutationPrototype.PentaOpening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64
open QOpening (OpeningLayout trapdoorBase proofBase indicesBase nonceBase trapdoorSalt)
open QuadOpening (OpeningABI OpenPhysical EntryAt scheduledCycles proofLength proofFromTrapdoor
  footerSteps footerCycles footerCalls empty_physical body_from_record_at opening_success
  read_opening_proof opening_proof_size)
open TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.PentaGrouped (chainSalts)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem record_at_end (sub : Submission) (layout : OpeningLayout sub) (img : sub.image .opening = QuadOpening.openingImage)
    (td : BitVec (8 * sub.sizes.trapdoor)) (p : Positions) (k : BitVec 192)
    (s : MachineState) (p0 : 0 < p.card) (r : Ready sub td p k s p.card) :
    EntryAt (sub.initialState .opening (virtualTd sub s, p)) s p := by
  have inv := virtual_inv sub layout td p s (by
    intro a lo hi alg
    let w := a / 8
    have ea : a = 8 * w := by dsimp [w]; omega
    have wlo : 796918788 ≤ w := by
      dsimp [trapdoorBase, QOpening.trapdoorBytes, LENGTH, LOG_LENGTH] at lo; omega
    have wlim : w < 2^33 := by
      have lim : proofBase < 2^36 := by decide
      omega
    have h := r.frame w wlim (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr wlo)
    rw [ea]; exact h)
  have start : s.pc = BitVec.ofNat 64 (4096 + 4 * 11) := by simpa [passPC, address] using r.pc
  refine ⟨start,
    by simpa using r.indices, r.heap, by simpa using r.count, r.five,
    r.begin, by simpa using r.dest, r.salts, r.groupWidth, r.table, inv, ?_⟩
  intro w hw
  rw [r.frame _ (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))]
  exact QuadOpening.initial_tables sub layout img td p w hw

/-- Every penta node in `virtualTd` matches the original trapdoor (the prefix only writes salts). -/
theorem kept_node (sub : Submission) (layout : OpeningLayout sub)
    (td : BitVec (8 * sub.sizes.trapdoor)) (p : Positions) (k : BitVec 192) (s : MachineState)
    (r : Ready sub td p k s p.card) (level j : Nat) (hl : level < PENTA_LEVELS) (hj : j < 5 * pentaCount (level + 1)) :
    pentaTrapdoorNode (virtualTd sub s) level j = pentaTrapdoorNode td level j := by
  have gIn : j / 5 < pentaCount (level + 1) := by omega
  have below := Quad.Commit.group_below_salts level (j / 5) (by unfold PENTA_LEVELS at hl; omega) gIn 0
  have slotEnd := Quad.Commit.slot_write_end level j
  have e : Quad.Commit.pentaGroupWord level (j / 5 + 1) = Quad.Commit.pentaGroupWord level (j / 5) + 46 := by
    unfold Quad.Commit.pentaGroupWord; omega
  have addr := Quad.Commit.penta_slot_byte_address level j (by unfold PENTA_LEVELS at hl; omega)
  have low := Quad.Commit.trapdoor_below_levels level (j / 5) (by unfold PENTA_LEVELS at hl; omega)
  have start := Quad.Commit.slot_after_zero_prefix level j
  have offBound : pentaSlotOffset level j + 32 ≤ QOpening.trapdoorBytes := by
    unfold Quad.Commit.saltWord at below; unfold QOpening.trapdoorBytes; omega
  unfold pentaTrapdoorNode
  rw [virtual_slice sub s (pentaSlotOffset level j) 32 (by rwa [layout.trapdoorSize]),
    ← QOpening.input_trapdoor_slice sub layout td p (pentaSlotOffset level j) 32 offBound]
  apply QOpening.copied_buffer (sub.initialState .opening (td, p)) s
    (trapdoorBase + pentaSlotOffset level j) (trapdoorBase + pentaSlotOffset level j) 4
    (by change (4294971424 + pentaSlotOffset level j) % 8 = 0; omega)
    (by change (4294971424 + pentaSlotOffset level j) % 8 = 0; omega) (by decide)
  intro i hi
  let w := Quad.Commit.pentaSlotWord level j + i
  have ea : trapdoorBase + pentaSlotOffset level j + 8 * i = 8 * w := by
    dsimp [w]; change 4294971424 + pentaSlotOffset level j + 8 * i = _; omega
  have lower : 217 ≤ w := by dsimp [w]; omega
  have upper : w < 763364356 := by dsimp [w]; unfold Quad.Commit.saltWord at below; omega
  rw [ea]
  exact r.frame w (by omega) (Or.inr (by omega)) (Or.inr lower) (Or.inl upper)

theorem selected_salt (o : Oracle) (sub : Submission) (layout : OpeningLayout sub)
    (k : BitVec 192) (p : Positions) (s : MachineState)
    (seen : Seen o k p s p.card) (idx : Index) (member : idx ∈ p) :
    trapdoorSalt (s := sub) (virtualTd sub s) idx = chainSalts o k idx := by
  have iBound : idx.val < 16777216 := idx.isLt
  have inList : idx ∈ p.sort (· ≤ ·) := by simpa using member
  obtain ⟨j, hj, hx⟩ := List.mem_iff_getElem.mp inList
  have size : j < p.card := by simpa using hj
  have who : pos p j = idx := (pos_present p j size).trans hx
  unfold trapdoorSalt
  rw [virtual_slice sub s _ 16 (by rw [layout.trapdoorSize]; change 1811943424 + 16 * idx.val + 16 ≤ 2080378880; omega)]
  rw [show trapdoorBase + (0x6C001000 + 16 * idx.val) = 8 * (763364356 + 2 * idx.val) by
    unfold trapdoorBase LENGTH LOG_LENGTH; omega]
  apply aligned_buffer_eq _ _ 16 (by decide)
  intro b hb
  have h := seen j size (⟨b, hb⟩ : Fin 2)
  dsimp only at h; rw [who] at h
  have addr : destAt idx + BitVec.ofNat 64 (8 * b) = wordAddress (763364356 + 2 * idx.val + b) := by
    unfold destAt wordAddress; rw [← BitVec.ofNat_add]; congr 1 <;> omega
  rw [addr] at h; exact h

private def leftOver (sub : Submission) (p : Positions) :=
  sub.steps .opening - (31 + passSteps p p.card 0 + (71 * p.card + 24 + footerSteps p.card))

private def recordsFuel (sub : Submission) (p : Positions) :=
  71 * p.card + 24 + footerSteps p.card + leftOver sub p

private theorem allowance (sub : Submission) (abi : OpeningABI sub) (p : Positions) :
    sub.steps .opening = 31 + (passSteps p p.card 0 + recordsFuel sub p) := by
  have card : p.card ≤ 16777216 := by change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  have b := (pass_bounds p p.card 0 (by omega)).1
  have hf := abi.fuel
  unfold recordsFuel leftOver footerSteps
  split_ifs <;> omega

private theorem run_from (s : Submission) (td : BitVec (8 * s.sizes.trapdoor)) (p : Positions) (im : Image) (n : Nat)
    (hi : s.image .opening = im) (hf : s.steps .opening = n) :
    s.run .opening (td, p) = execute im n (s.initialState .opening (td, p)) true := by
  unfold Submission.run
  simp only [hi, hf, ite_true]; rfl

attribute [local irreducible] execute passTrace passSteps passCycles passCalls header scheduledCycles fixedPass

theorem machine_run (sub : Submission) (abi : OpeningABI sub)
    (td : BitVec (8 * sub.sizes.trapdoor)) (p : Positions) (nz : 0 < p.card) :
    let initial := sub.initialState .opening (td, p)
    sub.run .opening (td, p) = (do
      let s ← passTrace p p.card 0 (header initial)
      let z ← execute openingImage (recordsFuel sub p) s true
      return z.charge (31 + passCycles p p.card 0) (passCalls p p.card 0)) := by
  let init := sub.initialState .opening (td, p)
  rw [run_from sub td p openingImage _ abi.image (allowance sub abi p),
    header_run sub abi td p nz,
    pass_run sub abi.toOpeningLayout td p (keyOf td) (header init) p.card 0 _ (header_valid sub abi td p nz).2 (by omega)]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro s; apply bind_congr; intro z; apply congrArg Pure.pure; cases z
  simp [Execution.charge, Nat.add_assoc]

theorem body_result (sub : Submission) (abi : OpeningABI sub)
    (td : BitVec (8 * sub.sizes.trapdoor)) (p : Positions) (nz : 0 < p.card)
    (s : MachineState) (r : Ready sub td p (keyOf td) s p.card) :
    execute openingImage (recordsFuel sub p) s true =
        (fun u => (⟨.success, u, 175*p.card+27+footerCycles p.card, 14*p.card+footerCalls p.card⟩ : Execution)) <$>
          QuadOpening.bodyTrace p s ∧
      (∀ z ∈ support (QuadOpening.bodyTrace p s), (z.getReg .x11).toNat = proofLength p) ∧
      ∀ o : Oracle,
        OpenPhysical sub (virtualTd sub s) p
          ⟨.success, QuadOpening.fixedFooter o p.card (QuadOpening.fixedRecords o p p.card 0 (QuadOpening.setupRun s)),
            scheduledCycles p, 0⟩ ∧
        fixedOracleRun o (QuadOpening.bodyTrace p s) =
          Pure.pure (QuadOpening.fixedFooter o p.card (QuadOpening.fixedRecords o p p.card 0 (QuadOpening.setupRun s))) :=
  body_from_record_at sub abi (virtualTd sub s) p s (Nat.ne_of_gt nz)
    (record_at_end sub abi.toOpeningLayout abi.image td p _ s nz r) (leftOver sub p)

theorem fixed_footer_run (o : Oracle) (k : Nat) (last : MachineState) :
    fixedOracleRun o (QuadOpening.footerTrace k last) = Pure.pure (QuadOpening.fixedFooter o k last) := by
  unfold fixedOracleRun
  rw [QuadOpening.footer_fixed]
  rfl

theorem all_resources (sub : Submission) (abi : OpeningABI sub)
    (td : BitVec (8 * sub.sizes.trapdoor)) (p : Positions) (z : Execution)
    (hit : z ∈ support (sub.run .opening (td, p))) :
    z.exit = .success ∧ sub.openingSucceeded z = true ∧
      (p.card = BATCH → z.cycles ≤ 61377 ∧ (sub.readProof z).length ≤ 152288) ∧
      z.oracleCalls ≤ 100 * p.card := by
  by_cases empty : p.card = 0
  · obtain ⟨out, run, phys⟩ := empty_physical sub abi td p empty
    rw [run, support_pure, Set.mem_singleton_iff] at hit; subst z
    exact ⟨phys.success, opening_success sub abi td p out phys,
      fun h => False.elim (by change p.card = 128 at h; omega), by rw [phys.noCalls]; omega⟩
  · have nz : 0 < p.card := by omega
    rw [machine_run sub abi td p nz] at hit
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hit
    obtain ⟨s, pass, out, ran, rfl⟩ := hit
    have rd := pass_post sub abi.toOpeningLayout td p _ _ _ p.card 0 (header_valid sub abi td p nz).2 (by omega) pass
    obtain ⟨body, lenReg, _⟩ := body_result sub abi td p nz s (by simpa using rd)
    rw [body, support_map] at ran
    obtain ⟨u, hu, rfl⟩ := ran
    have len := lenReg u hu
    let charged : Execution := Execution.charge
      ⟨.success, u, 175 * p.card + 27 + footerCycles p.card, 14 * p.card + footerCalls p.card⟩
      (31 + passCycles p p.card 0) (passCalls p p.card 0)
    have ok : sub.openingSucceeded charged = true :=
      QuadOpening.opening_success_of sub abi p charged rfl len
    obtain ⟨_, hcyc, hcalls⟩ := pass_bounds p p.card 0 (by omega)
    refine ⟨rfl, ok, ?_, ?_⟩
    · intro batch
      have k : p.card = 128 := batch
      refine ⟨?_, ?_⟩
      · simp only [Execution.charge, footerCycles, k] at hcyc ⊢
        split_ifs <;> omega
      · have lenEq : (sub.readProof charged).length = (u.getReg .x11).toNat := by
          unfold Submission.readProof
          rw [ok]
          simp only [ite_true, List.length_map, List.length_range, charged, Execution.charge]
        rw [lenEq, len, proofLength, capLength, k]
        decide
    · simp only [charged, Execution.charge, footerCalls]
      split_ifs <;> omega

noncomputable def virtualFor (o : Oracle) (sub : Submission) (td : BitVec (8 * sub.sizes.trapdoor)) (p : Positions) :=
  if p.card = 0 then td else virtualTd sub (fixedPass o p (keyOf td) p.card 0 (header (sub.initialState .opening (td, p))))

theorem fixed_open (sub : Submission) (abi : OpeningABI sub) (o : Oracle)
    (td : BitVec (8 * sub.sizes.trapdoor)) (p : Positions) :
    fixedOracleRun o (sub.scheme.opening td p) =
      Pure.pure (proofFromTrapdoor (s := sub) (virtualFor o sub td p) p) := by
  change fixedOracleRun o (sub.readProof <$> sub.run .opening (td, p)) = _
  rw [fixed_oracle_run_map]
  by_cases empty : p.card = 0
  · obtain ⟨z, run, phys⟩ := empty_physical sub abi td p empty
    rw [run, fixed_oracle_run_pure, map_pure, virtualFor, ite_eq_left empty]
    exact congrArg Pure.pure (read_opening_proof sub abi td p z phys)
  · have nz : 0 < p.card := by omega
    let begin := header (sub.initialState .opening (td, p))
    let st := fixedPass o p (keyOf td) p.card 0 begin
    have start := (header_valid sub abi td p nz).2
    have fixed := pass_fixed o sub abi.toOpeningLayout td p (keyOf td) begin 0 p.card (by omega) start
    have seen : st ∈ support (passTrace p p.card 0 begin) := by
      apply writer_support (o.world.withAddCost Oracle.callCost) _ (st, passCalls p p.card 0)
      change (_, _) ∈ support (o.run (passTrace p p.card 0 begin)); rw [fixed]; simp [st]
    have rd := pass_post sub abi.toOpeningLayout td p (keyOf td) begin st p.card 0 start (by omega) seen
    obtain ⟨body, _, fixedPart⟩ := body_result sub abi td p nz st (by simpa using rd)
    obtain ⟨phys, bodyFixed⟩ := fixedPart o
    rw [machine_run sub abi td p nz, fixed_oracle_run_bind]
    have proj : fixedOracleRun o (passTrace p p.card 0 begin) = Pure.pure st := by
      unfold fixedOracleRun; rw [fixed]; rfl
    rw [proj, pure_bind, fixed_oracle_run_bind, body, fixed_oracle_run_map, bodyFixed, map_pure, pure_bind,
      fixed_oracle_run_pure, map_pure]
    rw [virtualFor, ite_eq_right empty]
    let fin := QuadOpening.fixedFooter o p.card (QuadOpening.fixedRecords o p p.card 0 (QuadOpening.setupRun st))
    have readEq : sub.readProof (Execution.charge
          ⟨.success, fin, 175 * p.card + 27 + footerCycles p.card, 14 * p.card + footerCalls p.card⟩
          (31 + passCycles p p.card 0) (passCalls p p.card 0)) =
        sub.readProof ⟨.success, fin, scheduledCycles p, 0⟩ := rfl
    rw [readEq]
    exact congrArg Pure.pure
      (read_opening_proof sub abi (virtualTd sub st) p ⟨.success, fin, scheduledCycles p, 0⟩ phys)

/-- For any trapdoor produced by commit (storing `key` and honest penta nodes), `proofFromTrapdoor`
of `virtualFor` equals the honest cap proof under `chainSalts o key`. -/
theorem virtual_proof_eq (sub : Submission) (abi : OpeningABI sub) (o : Oracle)
    (msg : Message) (k : BitVec 192) (td : BitVec (8 * sub.sizes.trapdoor)) (p : Positions)
    (hKey : keyOf td = k)
    (hNodes : ∀ level j, level < PENTA_LEVELS → j < 5 * pentaCount (level + 1) →
      pentaTrapdoorNode td level j = pentaPublicNodes o msg (chainSalts o k) level j) :
    proofFromTrapdoor (s := sub) (virtualFor o sub td p) p =
      (pentaHonestView capTranscriptBuilder (BiPermutation.equiv Block o.permutation)
        msg p (chainSalts o k)).2 := by
  by_cases empty : p.card = 0
  · have pe : p = ∅ := Finset.card_eq_zero.mp empty
    subst pe
    simp [proofFromTrapdoor, pentaHonestView, capTranscriptBuilder]
  · have nz : 0 < p.card := by omega
    let begin := header (sub.initialState .opening (td, p))
    let st := fixedPass o p (keyOf td) p.card 0 begin
    have start := (header_valid sub abi td p nz).2
    have fixed := pass_fixed o sub abi.toOpeningLayout td p (keyOf td) begin 0 p.card (by omega) start
    have hitSt : st ∈ support (passTrace p p.card 0 begin) := by
      apply writer_support (o.world.withAddCost Oracle.callCost) _ (st, passCalls p p.card 0)
      change (_, _) ∈ support (o.run (passTrace p p.card 0 begin)); rw [fixed]; simp [st]
    have rd := pass_post sub abi.toOpeningLayout td p (keyOf td) begin st p.card 0 start (by omega) hitSt
    have seen0 : Seen o (keyOf td) p begin 0 := fun a ha => absurd ha (Nat.not_lt_zero a)
    have seenEnd : Seen o (keyOf td) p st p.card := by
      simpa only [Nat.zero_add] using seen_pass o sub abi.toOpeningLayout td p (keyOf td) begin 0 p.card (by omega) start seen0
    rw [virtualFor, ite_eq_right empty]
    apply QuadOpening.proof_from_trapdoor_matches_opened sub (virtualTd sub st) p
      (pentaFunction o.permutation) (quadPublicLeaves o msg (chainSalts o k)) (chainSalts o k)
    · intro level j hl hj
      exact (kept_node sub abi.toOpeningLayout td p (keyOf td) st (by simpa using rd) level j hl hj).trans
        (hNodes level j hl hj)
    · intro i hi
      rw [← hKey]
      exact selected_salt o sub abi.toOpeningLayout (keyOf td) p st seenEnd i hi

end TwoPermutationPrototype.PentaOpening
