import CommitGolfCandidate.F64BOpenTail
import CommitGolfCandidate.F64BOpenEmpty
import CommitGolfCandidate.F64BReplyRead

namespace CommitGolfCandidate.F64.BOpening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.PackedOpening TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.PackedOpening.Prepass TwoPermutationPrototype.PackedCertificate
open TwoPermutationPrototype.RV64.C3P (pInput pLeaves replyW)
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 240000
set_option pp.maxSteps 900
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode setupPrefix proofFromTrapdoor trapdoorOf honestYs

private theorem suffixDonor (fuel : Nat) (s : MachineState) (atStart : s.pc=pc 12626) :
    execute (F64BImage.submission.image .opening) fuel s true = execute openingImage fuel s true :=
  (BOpen.suffix fuel s (by rw [atStart]; decide)).trans
    (congrArg (fun im => execute im fuel s true) delivered_opening_image)

private theorem chargedBatch (ps : Positions) (len : Nat) (batch : ps.card = BATCH) :
    13 + (11+686*ps.card) + (prepassCycles ps.card-1) + restCost ps len ≤ 179419 := by
  obtain ⟨cyc, _⟩ := scheduled_scored_limits ps batch
  have size : ps.card=128 := batch
  have extra : R1b.Opening.extra ps.card len ≤ 11192 := by unfold R1b.Opening.extra; split_ifs <;> omega
  unfold scheduledCycles at cyc
  unfold restCost restCycles prepassCycles
  rw [if_neg (by omega)] at cyc
  rw [size] at cyc extra ⊢
  omega

theorem nonemptyRun (rebuild : RebuildLaw .B (F64BImage.submission.image .opening)) (o : Oracle) (td : donorB.scheme.Trapdoor) (ps : Positions) (pos : 0 < ps.card) :
    ∃ (post P : MachineState) (res : Execution),
      fixedOracleRun o (machineB.run .opening (td, ps)) = pure res ∧
      Rebuilt .B (parent .B o.compression) ps
        ((setupPrefix (donorB.initialState .opening (td, ps)) 12).setPC (pc 12697)) post ∧
      PreEnd (setupPrefix (donorB.initialState .opening (trapdoorOf donorB post, ps)) 12) ps.card (preIdx ps)
        (honestYs o (memoryView (setupPrefix (donorB.initialState .opening (trapdoorOf donorB post, ps)) 12))
          (preIdx ps)) P ∧
      res.exit = .success ∧
      machineB.openingSucceeded res = true ∧
      res.oracleCalls = publicCalls ps ∧
      (ps.card = BATCH → res.cycles ≤ 179419 ∧ (machineB.readProof res).length ≤ 67489) ∧
      machineB.readProof res = Hybrid.wireProof ps (proofFromTrapdoor (s := donorB) (trapdoorOf donorB P) ps) := by
  have abi := paired_opening_abi
  let init := donorB.initialState .opening (td, ps)
  have nonempty : init.getReg .x16 ≠ 0#64 :=
    (initialCount donorB td ps) ▸ nonempty_count ps pos
  let pre := (setupPrefix init 12).setPC (pc 12697)
  have entry := rebuildEntryOf td ps pos
  let post := rebuild.finish o ps pre
  have rebuilt : Rebuilt .B (parent .B o.compression) ps pre post := rebuild.post o ps pre entry
  have gr := ghostReady donorB abi.toOpeningLayout td ps pos (parent .B o.compression) post rebuilt
  obtain ⟨P, pFixed, vEnd, final, restRun, restWire⟩ := donorTail donorB abi o td ps pos post rebuilt
  let len := (proofFromTrapdoor (s := donorB) (trapdoorOf donorB P) ps).length
  have hsteps : machineB.steps .opening = 17179934720 := rfl
  have hfit := open_fuel_fits ps len
  let extra := 17179934720 - (13 + (11 + 249 * ps.card) + (prepassSteps ps.card - 1) + restSteps ps len)
  let totalCycles := 13 + (11 + 686 * ps.card) + (prepassCycles ps.card - 1) + restCost ps len
  let res : Execution := ⟨.success, final, totalCycles, publicCalls ps⟩
  have hRun : fixedOracleRun o (machineB.run .opening (td, ps)) = pure res := by
    have execution := runAt machineB td ps (F64BImage.submission.image .opening) 17179934720 init
      rfl hsteps (initOpenEq td ps)
    rw [execution,
        show 17179934720 = 13 + ((11 + 249 * ps.card) + ((prepassSteps ps.card - 1) + (restSteps ps len + extra))) by omega,
        BOpen.enterRebuild init (startPC donorB td ps) nonempty]
    have hmap1 : (do let e ← execute (F64BImage.submission.image .opening) ((11 + 249 * ps.card) + ((prepassSteps ps.card - 1) + (restSteps ps len + extra))) pre true
                     pure (e.charge 13 0)) =
        (fun e : Execution => e.charge 13 0) <$>
          execute (F64BImage.submission.image .opening) ((11 + 249 * ps.card) + ((prepassSteps ps.card - 1) + (restSteps ps len + extra))) pre true := by
      rw [map_eq_bind_pure_comp]; rfl
    rw [hmap1, fixed_oracle_run_map]
    have hreb : fixedOracleRun o (execute (F64BImage.submission.image .opening) ((11 + 249 * ps.card) + ((prepassSteps ps.card - 1) + (restSteps ps len + extra))) pre true) =
        (fun e : Execution => e.charge (11 + 686 * ps.card) (62 * ps.card)) <$>
          fixedOracleRun o (execute (F64BImage.submission.image .opening) ((prepassSteps ps.card - 1) + (restSteps ps len + extra)) post true) := by
      exact accountRebuild rebuild o ps pre entry _
    rw [hreb, suffixDonor _ post rebuilt.next,
        runInverse post rebuilt.next ps.card (preIdx ps) gr,
        fixed_oracle_run_bind, pFixed, pure_bind, restRun]
    simp only [pure_bind, fixed_oracle_run_pure, map_pure]
    apply congrArg Pure.pure
    simp only [res, Execution.charge, totalCycles, publicCalls, len]
    congr 1 <;> omega
  have hsuc : machineB.openingSucceeded res = true := by
    exact (sameSuccess donorB (F64BImage.submission.image .commit) (F64BImage.submission.image .opening) res).trans
      (restWire.succeeded totalCycles (publicCalls ps))
  have hproof : machineB.readProof res = Hybrid.wireProof ps (proofFromTrapdoor (s := donorB) (trapdoorOf donorB P) ps) := by
    exact (sameProof donorB (F64BImage.submission.image .commit) (F64BImage.submission.image .opening) res).trans
      (restWire.proof totalCycles (publicCalls ps))
  refine ⟨post, P, res, hRun, rebuilt, vEnd, rfl, hsuc, rfl, fun batch => ?_, hproof⟩
  refine ⟨chargedBatch ps len batch, ?_⟩
  rw [hproof]
  exact Hybrid.wireBound ps _ batch

end CommitGolfCandidate.F64.BOpening
