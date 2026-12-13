import CommitGolfCandidate.GradedFusion.WarmReturn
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

private theorem suffixWord (i : Nat) (lo : 116824 ≤ i) (hi : i < 142046) :
    BSites.actual i = trialWord i := by
  have fit : i < 262071 := by omega
  rw [BSites.actual,trialWord,dite_eq_left fit,dite_eq_left fit]
  exact suffixEqual ⟨i,fit⟩ (by simpa only [Nat.zero_add] using lo) (by simpa only [Nat.zero_add] using hi)

private theorem suffixFetch (i : Nat) (lo : 116824 ≤ i) (hi : i < 142046) (s : MachineState) (pc : s.pc = cpc i) :
    fetch donorCommit s = fetch trialCommit s := by
  rw [BSites.fetched (by omega) pc,trialFetch (by omega) pc,suffixWord i lo hi]

private theorem one (a b : Image) (s : MachineState) (coins : Bool) (eq : fetch a s = fetch b s) :
    execute a 1 s coins = execute b 1 s coins :=
  stepEq a b s 0 coins eq (fun _ _ _ _ => by simp only [execute]) (fun _ _ => by simp only [execute])

theorem latchCut (s : MachineState) (pc : s.pc = cpc 142045) (k : Nat) (hk : k ≤ 1) (coins : Bool) :
    execute donorCommit k s coins = execute trialCommit k s coins := by
  have same := suffixFetch _ (by decide) (by decide) s pc
  interval_cases k
  · simp only [execute]
  · exact one _ _ _ _ same

private theorem actualSetup : Carry.Listed trialCommit := by
  have listed : ∀ i : Fin 28, decodeInstruction (trialWord (116796+i.val)) =
      some (.base (Carry.ops[i.val]?.getD .EBREAK)) := by decide +kernel
  intro i s pc
  exact (trialFetch (by have := i.isLt; omega) pc).trans (listed i)

private theorem beforeSetup (s : MachineState) (pc : s.pc = cpc 75831) :
    execute donorCommit 40965 s true = execute trialCommit 40965 s true := by
  rw [←Nat.add_zero 40965]
  apply windowEq _ _ true 0 40965 75831 s pc
  · intro i lo hi u hp
    have fit : i < 262071 := by omega
    have ident : BSites.actual i=trialWord i := by
      rw [BSites.actual,trialWord,dite_eq_left fit,dite_eq_left fit]
      exact beforeEqual ⟨i,fit⟩ (by simpa using lo) (by change 0+i<116796;omega)
    refine ⟨BSites.actual i,BSites.fetched fit hp,
      (trialFetch fit hp).trans (congrArg decodeInstruction ident.symm),?_⟩
    rw [BSites.actual,dite_eq_left fit]
    exact suffixForward ⟨i,fit⟩ (by simpa using lo) (by change 0+i<142045;omega)
  · intro t _; simp only [execute]

private theorem afterSetup (s : MachineState) (pc : s.pc = cpc 116824) (k : Nat) (hk : k≤1) :
    execute donorCommit (25221+k) s true = execute trialCommit (25221+k) s true := by
  apply windowEq _ _ true k 25221 116824 s pc
  · intro i lo hi u hp
    have fit : i<262071 := by omega
    have old := BSites.fetched fit hp
    refine ⟨BSites.actual i,old,(suffixFetch i lo (by omega) u hp).symm.trans old,?_⟩
    rw [BSites.actual,dite_eq_left fit]
    exact suffixForward ⟨i,fit⟩ (by change 75831≤0+i;omega) (by change 0+i<142045;omega)
  · intro t hp; exact latchCut t hp k hk true

private def reprice (n : Nat) (z : Execution × Nat) : Execution × Nat :=
  (⟨z.1.exit,z.1.state,z.1.cycles-28+n,z.1.oracleCalls⟩,z.2)

theorem postTransfer (o : Oracle) (m : Nat) (s t : MachineState) (pc : s.pc=cpc 116796)
    (ready : Carry.Ready m s) (k : Nat) (hk : k≤1)
    (old : DetRun o donorCommit s (28+(25221+k)) t (28+(81669+k)) 8064) :
    DetRun o trialCommit s (Carry.cost m+(25221+k)) t (Carry.cost m+(81669+k)) 8064 := by
  have eq : o.run (execute trialCommit (Carry.cost m+(25221+k)) s true) =
      reprice (Carry.cost m) <$> o.run (execute donorCommit (28+(25221+k)) s true) := by
    rw [Carry.setup o trialCommit actualSetup m s pc ready (25221+k),
        BPostorder.runPostSetup o s pc (25221+k),
        afterSetup _ (BPostorder.postSetup_facts s pc).1 k hk,Functor.map_map]
    apply congrArg (· <$> o.run (execute trialCommit (25221+k)
      (Entry.runOpsC s BPostorder.postSetupOps) true))
    funext ⟨⟨ex,st,cy,calls⟩,n⟩
    simp [Execution.charge,reprice,Nat.add_comm]
  apply detFromCut
  rw [eq,detCut old,map_pure]
  simp [reprice,Nat.add_comm]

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

private def leafPrice (m : Nat) (p : Execution × Nat) : Execution × Nat :=
  (⟨p.1.exit,p.1.state,p.1.cycles-237572+(237570+startExtra m),p.1.oracleCalls⟩,p.2)

private theorem relative (o : Oracle) (m : Nat) (hm : m < 2048) (s : MachineState)
    (pc : s.pc = cpc 10291) (hx : s.getReg .x10 = wordAddress (E0 (4*m))) (saved : Restored m s) :
    o.run (execute trialCommit (106503+startExtra m) (atBlock m s) true) =
      leafPrice m <$>
        o.run (execute donorCommit 106505 s true) := by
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
  have newRun : DetRun o trialCommit (atBlock m s) (65538+startExtra m) t (237570+startExtra m) 24576 := by
    by_cases first : m=0
    · rw [atBlock,ite_eq_left (Or.inl first),startExtra,ite_eq_left first]
      exact newPro.trans (fusedPassRun o m hm u pcu ux rfl rfl rfl)
    · rw [atBlock,ite_eq_right (by omega),startExtra,ite_eq_right first]
      exact warmPass o m hm s pc hx (saved (by omega))
  rw [show 106503+startExtra m=(65538+startExtra m)+40965 by omega,show 106505=65540+40965 from rfl,
      newRun _,old _,beforeSetup t rfl,Functor.map_map]
  apply congrArg (· <$> o.run (execute trialCommit 40965 t true))
  funext ⟨⟨ex,st,cy,calls⟩,z⟩
  simp [Execution.charge,leafPrice] <;> omega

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

private theorem chargeLeafCut {α : Type} (m : Nat) (o : Oracle) (im : Image) (draws : ProbComp α)
    (final : α → MachineState) :
    leafPrice m <$>
      (draws >>= fun w =>
        (fun p : Execution × Nat => (p.1.charge 532489 32768,32768+p.2)) <$>
          o.run (execute im 0 (final w) true)) =
    (fun w => ((⟨.unfinished,final w,(532487+startExtra m),32768⟩ : Execution),32768)) <$> draws := by
  simp only [execute,oracle_run_pure,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_apply]
  apply bind_congr; intro w
  simp [Execution.charge,leafPrice] <;> omega

theorem leafRun (o : Oracle) (m : Nat) (hm : m<2048) (s : MachineState)
    (inv : BBottom.LoopRegsB s m) (saved : Restored m s) (fuel : Nat) :
    o.run (execute trialCommit ((106503+startExtra m)+fuel) (atBlock m s) true) =
      ((List.range 4096).mapM (fun _ => ($ᵗ PairWord : ProbComp PairWord)) >>= fun ws =>
        (fun p : Execution × Nat => (p.1.charge (532487+startExtra m) 32768,32768+p.2)) <$>
          o.run (execute trialCommit fuel (BFirstPairs.leafBlockDet o m s ws) true)) := by
  have pc : s.pc = cpc 10291 := by simpa [show m ≠ 2048 by omega] using inv.pc
  refine sampledFromCut o trialCommit (atBlock m s) (106503+startExtra m) (532487+startExtra m) 32768
    ((List.range 4096).mapM (fun _ => ($ᵗ PairWord : ProbComp PairWord)))
    (BFirstPairs.leafBlockDet o m s) ?_ fuel
  have old := BFirstPairs.runLeafMacroblock o m hm s 0 pc inv.x10 inv.x20
  change o.run (execute donorCommit (106505+0) s true) = _ at old
  rw [Nat.add_zero] at old
  rw [relative o m hm s pc inv.x10 saved,old]
  exact chargeLeafCut m o donorCommit _ (BFirstPairs.leafBlockDet o m s)

theorem macroRun (o : Oracle) (m : Nat) (hm : m<2048) (s : MachineState)
    (inv : BBottom.LoopRegsB s m) (ready : Carry.Ready m s) (saved : Restored m s) (fuel : Nat) :
    let latch := if m+1=2048 then 2 else 3
    o.run (execute trialCommit (((106503+startExtra m)+(Carry.cost m+(25220+latch)))+fuel) (atBlock m s) true) =
      ((List.range 4096).mapM (fun _ => ($ᵗ PairWord : ProbComp PairWord)) >>= fun ws =>
        (fun p : Execution × Nat => (p.1.charge ((532487+startExtra m)+(Carry.cost m+(81668+latch))) 40832,40832+p.2)) <$>
          o.run (execute trialCommit fuel (atBlock (m+1) (BBottom.macroStep o m s ws)) true)) := by
  intro latch
  rw [Nat.add_assoc (106503+startExtra m) _ fuel,leafRun o m hm s inv saved]
  apply bind_congr_of_forall_mem_support; intro ws hws
  have hlen : ws.length = 4096 := by
    have := TwoPermutationPrototype.PackedOpening.mapM_support _ _ ws hws; simpa using this.1
  let u := BFirstPairs.leafBlockDet o m s ws
  have lf := BFirstPairs.leafBlockDet_facts o m hm s ws hlen inv.x10 inv.x20
  have carry : Carry.Ready m u := Carry.preserved m s u ready lf.2.2.2.2.2.1
  have old := (BBottom.postFacts o m hm s inv ws hlen).2
  have run : DetRun o trialCommit u (Carry.cost m+(25220+latch)) (atBlock (m+1) (BBottom.macroStep o m s ws))
      (Carry.cost m+(81668+latch)) 8064 := by
    by_cases last : m+1=2048
    · have original := old.2
      simp only [latch,last,ite_true,atBlock,or_true] at original ⊢
      exact postTransfer o m u _ lf.1 carry 1 (by decide) original
    · have beforeJump := postTransfer o m u _ lf.1 carry 1 (by decide) (old.1 last)
      have combined := beforeJump.trans (jumpToWarm o m (BBottom.macroStep o m s ws) last)
      simp only [latch,last,ite_false]
      convert combined using 1 <;> omega
  rw [run fuel,Functor.map_map]
  congr 1
  funext ⟨⟨ex,st,cy,calls⟩,n⟩
  simp only [Execution.charge,Prod.mk.injEq,Execution.mk.injEq,true_and]
  omega

end GradedFusion
