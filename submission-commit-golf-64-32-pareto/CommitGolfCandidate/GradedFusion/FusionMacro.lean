import CommitGolfCandidate.GradedFusion.FusionPass
import CommitGolfCandidate.GradedFusion.FusionSuffixWords
import CommitGolfCandidate.GradedFusion.FusionDonor
import CommitGolfCandidate.F64DetSegment

namespace GradedFusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.Sampling
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
attribute [local irreducible] execute ArtifactEncoding.decode List.mapM List.range

private theorem suffixWord (i : Nat) (lo : 75831 ≤ i) (hi : i < 142048) :
    BSites.actual i = trialWord i := by
  have fit : i < 262071 := by omega
  rw [BSites.actual,trialWord,dite_eq_left fit,dite_eq_left fit]
  exact suffixEqual ⟨i,fit⟩ (by simpa only [Nat.zero_add] using lo) (by simpa only [Nat.zero_add] using hi)

private theorem suffixFetch (i : Nat) (lo : 75831 ≤ i) (hi : i < 142048) (s : MachineState) (pc : s.pc = cpc i) :
    fetch donorCommit s = fetch trialCommit s := by
  rw [BSites.fetched (by omega) pc,trialFetch (by omega) pc,suffixWord i lo hi]

private theorem one (a b : Image) (s : MachineState) (coins : Bool) (eq : fetch a s = fetch b s) :
    execute a 1 s coins = execute b 1 s coins :=
  stepEq a b s 0 coins eq (fun _ _ _ _ => by simp only [execute]) (fun _ _ => by simp only [execute])

private theorem latchWord : decodeInstruction (BSites.actual 142045) = some (.base (.BEQ .x20 .x21 8)) :=
  by decide +kernel

theorem latchCut (s : MachineState) (pc : s.pc = cpc 142045) (k : Nat) (hk : k ≤ 2) (coins : Bool) :
    execute donorCommit k s coins = execute trialCommit k s coins := by
  have same := suffixFetch _ (by decide) (by decide) s pc
  have atNext (t : MachineState) (dest : t.pc = cpc 142046 ∨ t.pc = cpc 142047) :
      execute donorCommit 1 t coins = execute trialCommit 1 t coins := by
    rcases dest with ht | ht <;> exact one _ _ _ _ (suffixFetch _ (by decide) (by decide) t ht)
  interval_cases k
  · simp only [execute]
  · exact one _ _ _ _ same
  · apply stepEq _ _ _ 1 coins same
    · intro op t hf st
      rw [BSites.fetched (by decide) pc,latchWord] at hf
      cases hf
      have h : execInstrBr s (.BEQ .x20 .x21 8) = t := Option.some.inj st
      subst t
      apply atNext
      simp only [execInstrBr]
      split
      · right; change s.pc + signExtend13 8 = _; rw [pc]; rfl
      · left; change s.pc + 4 = _; rw [pc]; rfl
    · intro t h; apply atNext; left; rw [h,pc]; rfl

/-- From pass two through both possible loop-latch paths, arbitrary coins,
    oracle replies, faults and exit states coincide in the two images. -/
theorem suffixCut (s : MachineState) (pc : s.pc = cpc 75831) (k : Nat) (hk : k ≤ 2) (coins : Bool) :
    execute donorCommit (66214+k) s coins = execute trialCommit (66214+k) s coins := by
  apply windowEq _ _ coins k 66214 75831 s pc
  · intro i lo hi u hp
    have fit : i < 262071 := by omega
    have old := BSites.fetched fit hp
    refine ⟨BSites.actual i, old, (suffixFetch i lo (by omega) u hp).symm.trans old, ?_⟩
    rw [BSites.actual,dite_eq_left fit]
    exact suffixForward ⟨i,fit⟩ (by simpa only [Nat.zero_add] using lo)
      (by change 0+i < 142045; omega)
  · intro t hp; exact latchCut t hp k hk coins

private theorem setupSites : ∀ i : Fin 23,
    BSites.actual (10272+i.val) = trialWord (10272+i.val) ∧ forwardWord (BSites.actual (10272+i.val)) = true :=
  by decide +kernel

theorem headerCut (i n : Nat) (lo : 10272 ≤ i) (hi : i+n ≤ 10295) (s : MachineState) (pc : s.pc = cpc i) :
    execute donorCommit n s true = execute trialCommit n s true := by
  rw [← Nat.add_zero n]
  apply windowEq _ _ true 0 n i s pc
  · intro j low high t hp
    have hx : 10272+(j-10272) = j := by omega
    obtain ⟨ident,linear⟩ := setupSites ⟨j-10272,by omega⟩
    simp only [hx] at ident linear
    exact ⟨BSites.actual j,BSites.fetched (by omega) hp,
      (trialFetch (by omega) hp).trans (congrArg decodeInstruction ident.symm),linear⟩
  · intro t _; simp only [execute]

private theorem relative (o : Oracle) (m : Nat) (hm : m < 2048) (s : MachineState)
    (pc : s.pc = cpc 10291) (hx : s.getReg .x10 = wordAddress (E0 (4*m))) (k : Nat) (hk : k ≤ 2) :
    o.run (execute trialCommit (65542+(66214+k)) s true) =
      (fun p : Execution × Nat => (p.1.charge 2 0,p.2)) <$>
        o.run (execute donorCommit (65540+(66214+k)) s true) := by
  let u := Entry.runOpsC s BFirstPairs.prologueOpsB
  let t := BFirstPairs.pass1Det4 o.compression m u
  have pcu : u.pc = cpc 10295 := by change s.pc+4+4+4+4 = _; rw [pc]; rfl
  have ux : u.getReg .x10 = wordAddress (E0 (4*m)) :=
    ((BFirstPairs.meaningOne o m hm s hx).1 _ (by decide) (by decide) (by decide) (by decide)).trans hx
  have oldPro : DetRun o donorCommit s 4 u 4 0 :=
    DetRun.ofSegment o (BFirstPairs.runPrologue s pc)
  have newPro : DetRun o trialCommit s 4 u 4 0 := by
    apply detFromCut
    rw [← headerCut 10291 4 (by decide) (by decide) s pc]
    exact detCut oldPro
  have old : DetRun o donorCommit s 65540 t 237572 24576 :=
    oldPro.trans (BFirstPairs.runPass1Full o m hm u pcu ux rfl rfl rfl)
  have newRun : DetRun o trialCommit s 65542 t 237574 24576 :=
    newPro.trans (fusedPassRun o m hm u pcu ux rfl rfl rfl)
  rw [newRun _,old _,suffixCut t rfl k hk true,Functor.map_map]
  apply congrArg (· <$> o.run (execute trialCommit (66214+k) t true))
  funext ⟨e,z⟩
  simp [Execution.charge,← Nat.add_assoc]

/-- A fixed-oracle law at an unfinished cut also gives the machine continuation
    law for every extra step allowance, including private randomness in that tail. -/
theorem sampledFromCut {α : Type} (o : Oracle) (im : Image) (s : MachineState) (n cy q : Nat)
    (draws : ProbComp α) (final : α → MachineState)
    (law : o.run (execute im n s true) =
      (fun w => ((⟨.unfinished,final w,cy,q⟩ : Execution),q)) <$> draws) (extra : Nat) :
    o.run (execute im (n+extra) s true) = (draws >>= fun w =>
      (fun p : Execution × Nat => (p.1.charge cy q,q+p.2)) <$> o.run (execute im extra (final w) true)) := by
  rw [execute_add,oracle_run_bind,law,bind_map_left]
  apply bind_congr; intro w
  change (do let (e,z) ← o.run (do let e ← execute im extra (final w) true; pure (e.charge cy q))
             pure (e,q+z)) = _
  have charged : (do let e ← execute im extra (final w) true; pure (e.charge cy q)) =
      (fun e : Execution => e.charge cy q) <$> execute im extra (final w) true := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [charged,oracle_run_map,bind_map_left,map_eq_bind_pure_comp]; rfl

/-- One complete 8,192-leaf macroblock, including the private draws, the original
    deterministic trapdoor bytes, and the query count in both counting systems. -/
theorem macroRun (o : Oracle) (m : Nat) (hm : m<2048) (s : MachineState) (inv : BBottom.LoopRegsB s m) (fuel : Nat) :
    let latch := if m+1=2048 then 2 else 3
    o.run (execute trialCommit ((106507+(25248+latch))+fuel) s true) =
      ((List.range 4096).mapM (fun _ => ($ᵗ PairWord : ProbComp PairWord)) >>= fun ws =>
        (fun p : Execution × Nat => (p.1.charge (532491+(81696+latch)) 40832,40832+p.2)) <$>
          o.run (execute trialCommit fuel (BBottom.macroStep o m s ws) true)) := by
  intro latch
  apply sampledFromCut
  let k := if m+1=2048 then 1 else 2
  have link : latch=k+1 := by dsimp [latch,k]; split <;> rfl
  have hk : k ≤ 2 := by dsimp [k]; split <;> decide
  have pc : s.pc = cpc 10291 := by simpa [show m ≠ 2048 by omega] using inv.pc
  have donor := BBottom.publishedMacroRun o m hm s inv 0
  change o.run (execute donorCommit ((106505+(25248+latch))+0) s true) = _ at donor
  rw [Nat.add_zero] at donor
  rw [show 106507+(25248+latch) = 65542+(66214+k) by omega,
    relative o m hm s pc inv.x10 k hk,← show 106505+(25248+latch) = 65540+(66214+k) by omega,donor]
  simp only [execute,oracle_run_pure,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_apply]
  apply bind_congr; intro ws
  simp [Execution.charge,Function.comp_def,latch,Nat.add_assoc] <;> omega

end GradedFusion
