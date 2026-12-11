import CommitGolfCandidate.GradedFusion.FusionOpenSites
import CommitGolfCandidate.GradedFusion.FusionRebuildRows

namespace CommitGolfCandidate.F64.GradedRebuild
open CommitGolfCandidate.F64.OpenProgram
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.PackedOpening
open OpenProgram Reconstruction
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

structure LoopInv (o : Oracle) (ps : Positions) (pre u : MachineState) (iter : Nat) : Prop where
  x14 : u.getReg .x14 = W (8187289632 + 8 * iter)
  x17 : u.getReg .x17 = W (ps.card - iter)
  x5 : u.getReg .x5 = 0
  x9 : u.getReg .x9 = W tdBase
  x11 : u.getReg .x11 = 64
  x13 : u.getReg .x13 = 0
  x30 : u.getReg .x30 = 200
  x31 : u.getReg .x31 = 4831843072
  frame : FrameOutside ps pre u
  kept : KeptRegs pre u
  done : ∀ m (hm : m < iter) (hlen : m < (ps.sort (· ≤ ·)).length),
    let g := (ps.sort (· ≤ ·))[m].val / 64
    ∀ h j, 1 ≤ h → h ≤ 5 → j < 2 ^ (6 - h) →
      readBuffer u (nodeTarget g h j) 32 =
        node (parent .B o.compression) (rawLeaf (readBuffer pre tdBase tdBytes)) h (g * 2 ^ (6 - h) + j)

private theorem oneIteration (o : Oracle) (ps : Positions) (pre s : MachineState)
    (entry : RebuildEntry .B ps pre) (iter : Nat) (hiter : iter < ps.card)
    (hpc : s.pc = pc 12707) (inv : LoopInv o ps pre s iter) :
    ∃ t, DetRun o opImg s 252 t 689 62 ∧
      t.pc = (if iter + 1 = ps.card then pc 12626 else pc 12707) ∧
      LoopInv o ps pre t (iter + 1) := by
  have hlen : (ps.sort (· ≤ ·)).length = ps.card := Finset.length_sort _
  have finiteBound {n : Nat} (xs : Finset (Fin n)) : xs.card ≤ n := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ xs
  have hcard : ps.card ≤ 2 ^ 24 := finiteBound ps
  have hjlen : iter < (ps.sort (· ≤ ·)).length := by omega
  let item := (ps.sort (· ≤ ·))[iter]'hjlen
  have hidx : item.val < 2 ^ 24 := item.isLt
  let g := item.val / 64
  have hg : g < 2 ^ 18 := by dsimp [g]; omega
  have hmem : ∃ i ∈ ps, i.val / 64 = g :=
    ⟨item, (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hjlen), rfl⟩
  -- Split batchBody into coords, levels 1..5, and latch
  have bodyEq : batchBody .B = coords ++ (level .B 1 ++ (level .B 2 ++ (level .B 3 ++ (level .B 4 ++ (level .B 5 ++
      [.ADDI .x14 .x14 8, .ADDI .x17 .x17 4095, .BEQ .x17 .x0 8, .JAL .x0 (BitVec.ofInt 21 (-1004))]))))) := by
    simp [batchBody, List.append_assoc]
  have bl := batchListed
  rw [bodyEq] at bl
  obtain ⟨cCode, r0⟩ := listedAppend bl
  obtain ⟨l1C, r1⟩ := listedAppend r0
  obtain ⟨l2C, r2⟩ := listedAppend r1
  obtain ⟨l3C, r3⟩ := listedAppend r2
  obtain ⟨l4C, r4⟩ := listedAppend r3
  obtain ⟨l5C, latchC⟩ := listedAppend r4
  have hl0 : coords.length = 7 := by decide
  have hl1 : (level .B 1).length = 109 := by decide
  have hl2 : (level .B 2).length = 67 := by decide
  have hl3 : (level .B 3).length = 35 := by decide
  have hl4 : (level .B 4).length = 19 := by decide
  have hl5 : (level .B 5).length = 11 := by decide
  -- Coords
  have hidxRead : readBuffer s (8187289632 + 8 * iter) 8 = W item.val :=
    (frameOutside_indices inv.frame iter (by omega)).trans (entry.sorted iter hjlen)
  let s0 := Straight.states s coords 7
  obtain ⟨rCoords, pc0, mem0, s0_7, s0_28, s0Keep⟩ :=
    stepCoords o s iter item.val hpc (by omega) hidx inv.x14 inv.x30 inv.x31 hidxRead cCode
  have s0Keep5 : s0.getReg .x5 = 0 := (s0Keep .x5 (by decide) (by decide) (by decide) (by decide)).trans inv.x5
  have s0Keep9 : s0.getReg .x9 = W tdBase := (s0Keep .x9 (by decide) (by decide) (by decide) (by decide)).trans inv.x9
  have s0Keep11 : s0.getReg .x11 = 64 := (s0Keep .x11 (by decide) (by decide) (by decide) (by decide)).trans inv.x11
  have s0Keep13 : s0.getReg .x13 = 0 := (s0Keep .x13 (by decide) (by decide) (by decide) (by decide)).trans inv.x13
  have fr0 : FrameOutside ps pre s0 :=
    fun a ha out => (byte_of_same_memory mem0 (W a)).trans (inv.frame a ha out)
  -- Levels 1..5
  rw [hl0] at l1C r1 l2C r2 l3C r3 l4C r4 l5C latchC
  obtain ⟨s1, rL1, pc1, s1_28, s1_7, s1Keep, fr1, s1Nodes, s1Other⟩ :=
    runLevel o ps pre s0 12714 g 1 hg (by decide) (by decide) hmem pc0 s0Keep5 s0Keep9 s0Keep11 s0Keep13 s0_28
      (by simpa using s0_7) fr0 (by omega) l1C
  rw [hl1] at pc1 l2C r2 l3C r3 l4C r4 l5C latchC
  obtain ⟨s2, rL2, pc2, s2_28, s2_7, s2Keep, fr2, s2Nodes, s2Other⟩ :=
    runLevel o ps pre s1 12823 g 2 hg (by decide) (by decide) hmem pc1
      ((s1Keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0Keep5)
      ((s1Keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0Keep9)
      ((s1Keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0Keep11)
      ((s1Keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0Keep13)
      s1_28 (by simpa using s1_7) fr1 (fun _ => s1Nodes) l2C
  rw [hl2] at pc2 l3C r3 l4C r4 l5C latchC
  obtain ⟨s3, rL3, pc3, s3_28, s3_7, s3Keep, fr3, s3Nodes, s3Other⟩ :=
    runLevel o ps pre s2 12890 g 3 hg (by decide) (by decide) hmem pc2
      ((s2Keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s1Keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0Keep5))
      ((s2Keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s1Keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0Keep9))
      ((s2Keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s1Keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0Keep11))
      ((s2Keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s1Keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0Keep13))
      s2_28 (by simpa using s2_7) fr2 (fun _ => s2Nodes) l3C
  rw [hl3] at pc3 l4C r4 l5C latchC
  obtain ⟨s4, rL4, pc4, s4_28, s4_7, s4Keep, fr4, s4Nodes, s4Other⟩ :=
    runLevel o ps pre s3 12925 g 4 hg (by decide) (by decide) hmem pc3
      ((s3Keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s2Keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s1Keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0Keep5)))
      ((s3Keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s2Keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s1Keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0Keep9)))
      ((s3Keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s2Keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s1Keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0Keep11)))
      ((s3Keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s2Keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s1Keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0Keep13)))
      s3_28 (by simpa using s3_7) fr3 (fun _ => s3Nodes) l4C
  rw [hl4] at pc4 l5C latchC
  obtain ⟨s5, rL5, pc5, _, _, s5Keep, fr5, s5Nodes, s5Other⟩ :=
    runLevel o ps pre s4 12944 g 5 hg (by decide) (by decide) hmem pc4
      ((s4Keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s3Keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s2Keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s1Keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0Keep5))))
      ((s4Keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s3Keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s2Keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s1Keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0Keep9))))
      ((s4Keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s3Keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s2Keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s1Keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0Keep11))))
      ((s4Keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s3Keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s2Keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((s1Keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0Keep13))))
      s4_28 (by simpa using s4_7) fr4 (fun _ => s4Nodes) l5C
  rw [hl5] at pc5 latchC
  have keep5 : ∀ q : Reg, q ≠ .x6 → q ≠ .x7 → q ≠ .x10 → q ≠ .x12 → q ≠ .x28 → q ≠ .x29 →
      s5.getReg q = s.getReg q := fun q h6 h7 h10 h12 h28 h29 =>
    (s5Keep q h7 h10 h12 h28 h29).trans ((s4Keep q h7 h10 h12 h28 h29).trans
      ((s3Keep q h7 h10 h12 h28 h29).trans ((s2Keep q h7 h10 h12 h28 h29).trans
        ((s1Keep q h7 h10 h12 h28 h29).trans (s0Keep q h6 h7 h28 h29)))))
  -- Latch: addi x14,x14,8 ; addi x17,x17,-1 ; beq x17,x0,8 ; jal ...
  let u1 := (s5.setReg .x14 (s5.getReg .x14 + signExtend12 8)).setPC (s5.pc + 4)
  let u2 := (u1.setReg .x17 (u1.getReg .x17 + signExtend12 4095)).setPC (u1.pc + 4)
  have r14 : DetRun o opImg s5 1 u1 1 0 := DetRun.step1 (latchC 0 (by decide) s5 pc5) rfl rfl
  have pc14 : u1.pc = pc 12956 := addPC pc5 1
  have r17 : DetRun o opImg u1 1 u2 1 0 := DetRun.step1 (latchC 1 (by decide) u1 pc14) rfl rfl
  have pc17 : u2.pc = pc 12957 := addPC pc14 1
  have u2_14 : u2.getReg .x14 = W (8187289632 + 8 * (iter + 1)) := by
    have : u2.getReg .x14 = u1.getReg .x14 := by
      simp only [u2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x17 ≠ .x14)]
    rw [this]; change s5.getReg .x14 + signExtend12 8 = _
    rw [keep5 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), inv.x14,
        show signExtend12 (8 : BitVec 12) = W 8 by decide, ← BitVec.ofNat_add]
    congr 1 <;> omega
  have u2_17 : u2.getReg .x17 = W (ps.card - (iter + 1)) := by
    change u1.getReg .x17 + signExtend12 4095 = _
    have : u1.getReg .x17 = s5.getReg .x17 := by
      simp only [u1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x14 ≠ .x17)]
    rw [this, keep5 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), inv.x17]
    rw [show signExtend12 (4095 : BitVec 12) = -1#64 by decide]
    have decrement (k : Nat) : W (k+1) + -1#64 = W k := by
      unfold W
      rw [BitVec.ofNat_add, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
    rw [show ps.card - iter = (ps.card - (iter+1))+1 by omega]
    exact decrement _
  have u2Keep : ∀ q : Reg, q ≠ .x14 → q ≠ .x17 → u2.getReg q = s5.getReg q := by
    intro q h14 h17
    simp only [u2, u1, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ h17.symm, MachineState.getReg_setReg_ne _ _ _ _ h14.symm]
  have branchAndJump : ∃ t, DetRun o opImg u2 2 t 2 0 ∧
      t.pc = (if iter + 1 = ps.card then pc 12626 else pc 12707) ∧
      t.mem = u2.mem ∧ (∀ q : Reg, t.getReg q = u2.getReg q) := by
    by_cases last : iter + 1 = ps.card
    · have z : u2.getReg .x17 = u2.getReg .x0 := by
        rw [u2_17, show ps.card - (iter + 1) = 0 by omega]; rfl
      let u3 := u2.setPC (pc 12959)
      have st3 : ordinaryStep u2 (.base (.BEQ .x17 .x0 8)) = some u3 := by
        simp only [ordinaryStep, memoryArgumentsValid, memAccess, ite_true, execInstrBr, z, pc17]
        exact congrArg (some ∘ u2.setPC) (by decide)
      have r3 : DetRun o opImg u2 1 u3 1 0 := DetRun.step1 (latchC 2 (by decide) u2 pc17) st3 rfl
      let t := u3.setPC (pc 12626)
      have st4 : ordinaryStep u3 (.base (.JAL .x0 (BitVec.ofInt 21 (4 * ((Rung.B.inverseStart : Int) - (Rung.B.rebuildStart + 262 : Nat)))))) = some t := by
        simp only [ordinaryStep, memoryArgumentsValid, memAccess, ite_true, execInstrBr, u3, t,
          MachineState.setReg, MachineState.setPC]
        exact congrArg (some ∘ u2.setPC) (by decide)
      have r4 : DetRun o opImg u3 1 t 1 0 := DetRun.step1 (exitJumpSite u3 rfl) st4 rfl
      exact ⟨t, r3.trans r4, by simp only [last, t, ite_true, ite_false, MachineState.setPC], rfl, fun _ => rfl⟩
    · have nz : u2.getReg .x17 ≠ u2.getReg .x0 := by
        rw [u2_17]
        intro h0
        have eq0 : (W (ps.card - (iter + 1))).toNat = (u2.getReg .x0).toNat := congrArg BitVec.toNat h0
        have x0z : (u2.getReg .x0).toNat = 0 := rfl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), x0z] at eq0
        omega
      let u3 := u2.setPC (pc 12958)
      have st3 : ordinaryStep u2 (.base (.BEQ .x17 .x0 8)) = some u3 := by
        have test : (u2.getReg .x17 == u2.getReg .x0) = false := by simpa using nz
        simp only [ordinaryStep, memoryArgumentsValid, memAccess, ite_true, execInstrBr, test, Bool.false_eq_true, ite_false, pc17, u3] <;> rfl
      have r3 : DetRun o opImg u2 1 u3 1 0 := DetRun.step1 (latchC 2 (by decide) u2 pc17) st3 rfl
      let t := u3.setPC (pc 12707)
      have st4 : ordinaryStep u3 (.base (.JAL .x0 (BitVec.ofInt 21 (-1004)))) = some t := by
        simp only [ordinaryStep, memoryArgumentsValid, memAccess, ite_true, execInstrBr, u3, t,
          MachineState.setReg, MachineState.setPC]
        exact congrArg (some ∘ u2.setPC) (by decide)
      have r4 : DetRun o opImg u3 1 t 1 0 := DetRun.step1 (latchC 3 (by decide) u3 rfl) st4 rfl
      exact ⟨t, r3.trans r4, by simp only [last, t, ite_true, ite_false, MachineState.setPC], rfl, fun _ => rfl⟩
  obtain ⟨t, rBJ, pcT, memT, regT⟩ := branchAndJump
  have rTotal := ((((((rCoords.trans rL1).trans rL2).trans rL3).trans rL4).trans rL5).trans (r14.trans r17)).trans rBJ
  have tMem5 : t.mem = s5.mem := memT
  refine ⟨t, ?_, pcT, ?_⟩
  · rw [hl1, hl2, hl3, hl4, hl5] at rTotal
    convert rTotal using 1 <;> omega
  · refine ⟨(regT .x14).trans u2_14, (regT .x17).trans u2_17,
      (regT .x5).trans ((u2Keep .x5 (by decide) (by decide)).trans ((keep5 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x5)),
      (regT .x9).trans ((u2Keep .x9 (by decide) (by decide)).trans ((keep5 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x9)),
      (regT .x11).trans ((u2Keep .x11 (by decide) (by decide)).trans ((keep5 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x11)),
      (regT .x13).trans ((u2Keep .x13 (by decide) (by decide)).trans ((keep5 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x13)),
      (regT .x30).trans ((u2Keep .x30 (by decide) (by decide)).trans ((keep5 .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x30)),
      (regT .x31).trans ((u2Keep .x31 (by decide) (by decide)).trans ((keep5 .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x31)),
      ?_, ?_, ?_⟩
    · intro a ha out; exact (byte_of_same_memory tMem5 (W a)).trans (fr5 a ha out)
    · intro q hq
      have ne : q ≠ .x6 ∧ q ≠ .x7 ∧ q ≠ .x10 ∧ q ≠ .x12 ∧ q ≠ .x14 ∧ q ≠ .x17 ∧ q ≠ .x28 ∧ q ≠ .x29 := by
        cases q <;> simp_all
      exact (regT q).trans ((u2Keep q ne.2.2.2.2.1 ne.2.2.2.2.2.1).trans
        ((keep5 q ne.1 ne.2.1 ne.2.2.1 ne.2.2.2.1 ne.2.2.2.2.2.2.1 ne.2.2.2.2.2.2.2).trans (inv.kept q hq)))
    · intro m hm hmLen g' h j hlo hhi hj
      rw [read_buffer_memory_congr t s5 tMem5]
      have hg' : g' < 2^18 := by
        have hb : ((ps.sort (· ≤ ·))[m]'hmLen).val < 16777216 := ((ps.sort (· ≤ ·))[m]'hmLen).isLt
        dsimp only [g']; omega
      by_cases same : g' = g
      · rw [same]
        interval_cases h
        · rw [s5Other 1 g j (by decide) (by decide) hg hj (Or.inl (by decide)),
              s4Other 1 g j (by decide) (by decide) hg hj (Or.inl (by decide)),
              s3Other 1 g j (by decide) (by decide) hg hj (Or.inl (by decide)),
              s2Other 1 g j (by decide) (by decide) hg hj (Or.inl (by decide))]
          exact s1Nodes j hj
        · rw [s5Other 2 g j (by decide) (by decide) hg hj (Or.inl (by decide)),
              s4Other 2 g j (by decide) (by decide) hg hj (Or.inl (by decide)),
              s3Other 2 g j (by decide) (by decide) hg hj (Or.inl (by decide))]
          exact s2Nodes j hj
        · rw [s5Other 3 g j (by decide) (by decide) hg hj (Or.inl (by decide)),
              s4Other 3 g j (by decide) (by decide) hg hj (Or.inl (by decide))]
          exact s3Nodes j hj
        · rw [s5Other 4 g j (by decide) (by decide) hg hj (Or.inl (by decide))]
          exact s4Nodes j hj
        · exact s5Nodes j hj
      · rw [s5Other h g' j hlo hhi hg' hj (Or.inr same),
            s4Other h g' j hlo hhi hg' hj (Or.inr same),
            s3Other h g' j hlo hhi hg' hj (Or.inr same),
            s2Other h g' j hlo hhi hg' hj (Or.inr same),
            s1Other h g' j hlo hhi hg' hj (Or.inr same),
            read_buffer_memory_congr s0 s mem0]
        have prev : m < iter := by
          by_contra! hn
          have eq : m = iter := by omega
          subst m
          exact same rfl
        exact inv.done m prev hmLen h j hlo hhi hj

private theorem loopIterations (o : Oracle) (ps : Positions) (pre : MachineState)
    (entry : RebuildEntry .B ps pre) :
    ∀ rem iter (s : MachineState), iter + rem = ps.card → 0 < rem →
      s.pc = pc 12707 → LoopInv o ps pre s iter →
      ∃ t, DetRun o opImg s (252 * rem) t (689 * rem) (62 * rem) ∧
        t.pc = pc 12626 ∧ LoopInv o ps pre t ps.card := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h; omega
  | succ rem ih =>
    intro iter s htot _ hpc inv
    obtain ⟨u, r1, pc1, inv1⟩ := oneIteration o ps pre s entry iter (by omega) hpc inv
    by_cases hrem : rem = 0
    · subst hrem
      have hlast : iter + 1 = ps.card := by omega
      rw [if_pos hlast] at pc1
      rw [hlast] at inv1
      refine ⟨u, by simpa using r1, pc1, inv1⟩
    · have hnot : iter + 1 ≠ ps.card := by omega
      rw [if_neg hnot] at pc1
      obtain ⟨t, rRest, pcT, invT⟩ := ih (iter + 1) u (by omega) (by omega) pc1 inv1
      refine ⟨t, ?_, pcT, invT⟩
      have rJoin := r1.trans rRest
      convert rJoin using 1 <;> omega

theorem rebuildExists (o : Oracle) (ps : Positions) (pre : MachineState)
    (entry : RebuildEntry .B ps pre) :
    ∃ post, DetRun o opImg pre (10 + 252 * ps.card) post (10 + 689 * ps.card) (62 * ps.card) ∧
      Rebuilt .B (parent .B o.compression) ps pre post := by
  obtain ⟨rHead, pcHead, memHead, x14, x17, x5, x13, x11, x30, x31⟩ := startB o ps pre entry
  let s0 := Straight.states pre (header .B) 10
  have hkept0 : KeptRegs pre s0 := headerKeep pre
  have hx9 : s0.getReg .x9 = W tdBase := (hkept0 .x9 (by decide)).trans entry.td
  have inv0 : LoopInv o ps pre s0 0 :=
    ⟨by simpa using x14, by simpa using x17, x5, hx9, x11, x13, x30, x31,
     fun a _ _ => byte_of_same_memory memHead (W a), hkept0, fun m hm => by omega⟩
  obtain ⟨post, rLoop, pcPost, invEnd⟩ := loopIterations o ps pre entry ps.card 0 s0 (by omega) entry.nonempty pcHead inv0
  refine ⟨post, by simpa only [Nat.zero_add] using rHead.trans rLoop, pcPost, ?_, invEnd.frame, invEnd.kept⟩
  intro h j sel
  obtain ⟨hlo, hhi, i, hiPs, hdiv⟩ := sel
  have hmemSort : i ∈ ps.sort (· ≤ ·) := (Finset.mem_sort _).mpr hiPs
  obtain ⟨m, hmLen, hmEq⟩ := List.mem_iff_getElem.mp hmemSort
  have hlen : (ps.sort (· ≤ ·)).length = ps.card := Finset.length_sort _
  let g := i.val / 64
  let r := j % 2 ^ (6 - h)
  have hr : r < 2 ^ (6 - h) := Nat.mod_lt j (Nat.two_pow_pos _)
  have hjEq : j = g * 2 ^ (6 - h) + r := by
    calc
      _ = 2^(6-h) * (j/2^(6-h)) + j%2^(6-h) := (Nat.div_add_mod j _).symm
      _ = _ := by rw [hdiv, Nat.mul_comm (2^(6-h)) (i.val/64)]
  have hdone := invEnd.done m (by omega) hmLen h r hlo hhi hr
  rw [hmEq] at hdone
  change readBuffer post (nodeTarget g h r) 32 =
    node (parent .B o.compression) (rawLeaf (readBuffer pre tdBase tdBytes)) h (g*2^(6-h)+r) at hdone
  rw [targetIndex g h r (by omega), ← hjEq] at hdone
  exact hdone

open Classical in
noncomputable def rebuildLawB : RebuildLaw .B opImg where
  finish o ps pre :=
    if h : RebuildEntry .B ps pre then (rebuildExists o ps pre h).choose else pre
  post o ps pre h := by
    rw [dif_pos h]; exact (rebuildExists o ps pre h).choose_spec.2
  run o ps pre fuel h := by
    rw [dif_pos h]
    have r := (rebuildExists o ps pre h).choose_spec.1 fuel
    rw [r, map_eq_bind_pure_comp]
    apply bind_congr; intro ⟨e, n⟩
    simp only [Function.comp_apply, Nat.add_comm]

end CommitGolfCandidate.F64.GradedRebuild
