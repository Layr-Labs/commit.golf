import CommitGolfCandidate.GradedFusion.FusionOpenSites
import CommitGolfCandidate.GradedFusion.FusionRebuildCoords

namespace CommitGolfCandidate.F64.GradedRebuild
open CommitGolfCandidate.F64.OpenProgram
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.PackedOpening
open OpenProgram Reconstruction
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits DetRun ArtifactEncoding.decode

private theorem stepRow (o : Oracle) (ps : Positions) (pre s : MachineState)
    (ip g h j : Nat) (hg : g < 2 ^ 18) (lo : 1 ≤ h) (hi : h ≤ 5) (hj : j < 2 ^ (6 - h))
    (mem_i : ∃ i ∈ ps, i.val / 64 = g)
    (hpc : s.pc = pc ip)
    (hx5 : s.getReg .x5 = 0) (hx11 : s.getReg .x11 = 64) (hx13 : s.getReg .x13 = 0)
    (hx29 : s.getReg .x29 = W (nodeTarget g h 0))
    (hx7 : s.getReg .x7 = if h = 1 then W (pairSource (32 * g + 6 * ((j - 1) / 6)) + 400)
                          else W (nodeTarget g (h - 1) 0))
    (hfr : FrameOutside ps pre s)
    (code : Listed opImg ip (row .B h j)) :
    let n := (row .B h j).length
    let v := parent .B o.compression h
      (readBuffer s (nodeSource g h j) 32)
      (readBuffer s (nodeSource g h j + 32) 32)
    ∃ t, DetRun o opImg s n t (n + 7) 1 ∧ t.pc = pc (ip + n) ∧
      t.getReg .x7 = (if h = 1 then W (pairSource (32 * g + 6 * (j / 6)) + 400)
                      else W (nodeTarget g (h - 1) 0)) ∧
      (∀ q : Reg, q ≠ .x7 → q ≠ .x10 → q ≠ .x12 → t.getReg q = s.getReg q) ∧
      t.mem = (writeBits s (W (nodeTarget g h j)) v).mem ∧
      FrameOutside ps pre t := by
  intro n v
  let adv := if h = 1 ∧ j > 0 ∧ j % 6 = 0 then [Instr.ADDI .x7 .x7 2000, Instr.ADDI .x7 .x7 400] else []
  let disp := if h = 1 then BitVec.ofNat 12 (400 * (j % 6)) - 400 else BitVec.ofNat 12 (64 * j)
  let tail := [Instr.ADDI .x10 .x7 disp, Instr.ADDI .x12 .x29 (BitVec.ofNat 12 (32 * j)), Instr.ECALL] ++ mask .B h
  have rowEq : row .B h j = adv ++ tail := by
    simp only [row, adv, disp, tail, List.append_assoc]
  rw [rowEq] at code
  obtain ⟨advCode, tailCode⟩ := listedAppend code
  -- Step 1: optional advance of x7 by 2400
  have advRun : ∃ u, DetRun o opImg s adv.length u adv.length 0 ∧ u.pc = pc (ip + adv.length) ∧
      u.mem = s.mem ∧
      u.getReg .x7 = (if h = 1 then W (pairSource (32 * g + 6 * (j / 6)) + 400)
                      else W (nodeTarget g (h - 1) 0)) ∧
      (∀ q : Reg, q ≠ .x7 → u.getReg q = s.getReg q) := by
    by_cases hcond : h = 1 ∧ j > 0 ∧ j % 6 = 0
    · have hadv : adv = [.ADDI .x7 .x7 2000, .ADDI .x7 .x7 400] := if_pos hcond
      rw [hadv] at advCode ⊢
      let u1 := (s.setReg .x7 (s.getReg .x7 + signExtend12 2000)).setPC (s.pc + 4)
      let u2 := (u1.setReg .x7 (u1.getReg .x7 + signExtend12 400)).setPC (u1.pc + 4)
      have r1 : DetRun o opImg s 1 u1 1 0 := DetRun.step1 (advCode 0 (by decide) s hpc) rfl rfl
      have pc1 : u1.pc = pc (ip + 1) := addPC hpc 1
      have r2 : DetRun o opImg u1 1 u2 1 0 := DetRun.step1 (advCode 1 (by decide) u1 pc1) rfl rfl
      have pc2 : u2.pc = pc (ip + 2) := addPC pc1 1
      refine ⟨u2, r1.trans r2, pc2, rfl, ?_, ?_⟩
      · have hh : h = 1 := hcond.1
        rw [if_pos hh] at hx7 ⊢
        change (s.getReg .x7 + signExtend12 2000) + signExtend12 400 = _
        rw [hx7, show signExtend12 (2000 : BitVec 12) = W 2000 by decide,
            show signExtend12 (400 : BitVec 12) = W 400 by decide,
            ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 1; unfold pairSource; omega
      · intro q hq
        simp only [u2, u1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hq.symm]
    · have hadv : adv = [] := if_neg hcond
      rw [hadv]
      refine ⟨s, DetRun.refl o opImg s, by simpa using hpc, rfl, ?_, fun _ _ => rfl⟩
      rw [hx7]
      split
      · rename_i hh
        have heq : (j - 1) / 6 = j / 6 := by omega
        rw [heq]
      · rfl
  obtain ⟨u, rAdv, pcU, memU, u7, uKeep⟩ := advRun
  -- Step 2: addi x10, x7, disp ; addi x12, x29, 32*j
  let ip1 := ip + adv.length
  let u1 := (u.setReg .x10 (u.getReg .x7 + signExtend12 disp)).setPC (u.pc + 4)
  let u2 := (u1.setReg .x12 (u1.getReg .x29 + signExtend12 (BitVec.ofNat 12 (32 * j)))).setPC (u1.pc + 4)
  have rA0 : DetRun o opImg u 1 u1 1 0 := DetRun.step1 (tailCode 0 (by simp [tail]) u pcU) rfl rfl
  have pc1 : u1.pc = pc (ip1 + 1) := addPC pcU 1
  have rA2 : DetRun o opImg u1 1 u2 1 0 := DetRun.step1 (tailCode 1 (by simp [tail]) u1 pc1) rfl rfl
  have pc2 : u2.pc = pc (ip1 + 2) := addPC pc1 1
  have u2Keep : ∀ q : Reg, q ≠ .x10 → q ≠ .x12 → u2.getReg q = u.getReg q := by
    intro q h10 h12
    simp only [u2, u1, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ h12.symm, MachineState.getReg_setReg_ne _ _ _ _ h10.symm]
  have u2_10 : u2.getReg .x10 = W (nodeSource g h j) := by
    change u1.getReg .x10 = _
    change u.getReg .x7 + signExtend12 disp = _
    rw [u7]
    by_cases hh : h = 1
    · subst hh
      have hj32 : j < 32 := by simpa using hj
      simp only [ite_true, disp, nodeSource]
      rw [disp1 j hj32]
      have hadd : W (pairSource (32 * g + 6 * (j / 6)) + 400) + (W (400 * (j % 6)) - W 400) =
          W (pairSource (32 * g + 6 * (j / 6)) + 400 * (j % 6)) := by
        have rotate (base offset : Nat) : W (base+400) + (W offset - W 400) = W (base+offset) := by
          unfold W
          rw [BitVec.ofNat_add, BitVec.ofNat_add]
          calc
            _ = BitVec.ofNat 64 base + ((BitVec.ofNat 64 offset - BitVec.ofNat 64 400) + BitVec.ofNat 64 400) := by ac_rfl
            _ = _ := by rw [BitVec.sub_add_cancel]
        exact rotate _ _
      rw [hadd]; congr 1; unfold pairSource; omega
    · have hj16 : j < 16 := by interval_cases h <;> norm_num at hj <;> omega
      simp only [hh, ite_false, disp, nodeSource]
      rw [dispHi j hj16, ← BitVec.ofNat_add]
      congr 1 <;> unfold nodeTarget <;> omega
  have u2_12 : u2.getReg .x12 = W (nodeTarget g h j) := by
    change u1.getReg .x29 + signExtend12 (BitVec.ofNat 12 (32 * j)) = _
    have h29 : u1.getReg .x29 = W (nodeTarget g h 0) :=
      (by simp only [u1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x29)] : u1.getReg .x29 = u.getReg .x29).trans
        ((uKeep .x29 (by decide)).trans hx29)
    have hj32 : j < 32 := by interval_cases h <;> norm_num at hj <;> omega
    rw [h29, dstOff j hj32, ← BitVec.ofNat_add]
    congr 1 <;> unfold nodeTarget <;> omega
  -- Step 3: ECALL + optional SH
  have bnd := openerRowBounds g h j hg lo hi hj
  have tdFit : tdBase + 32 * LENGTH ≤ MEMORY_BYTES := by decide
  have hiInput : HashInput opImg u2 (ip1 + 2) (nodeSource g h j) (nodeTarget g h j) :=
    ⟨pc2, by simpa [ip1, tail, Nat.add_assoc] using tailCode 2 (by simp [tail]),
     (u2Keep .x5 (by decide) (by decide)).trans ((uKeep .x5 (by decide)).trans hx5),
     (u2Keep .x11 (by decide) (by decide)).trans ((uKeep .x11 (by decide)).trans hx11),
     (u2Keep .x13 (by decide) (by decide)).trans ((uKeep .x13 (by decide)).trans hx13),
     u2_10, u2_12, bnd.1, bnd.2.1, bnd.2.2.1, bnd.2.2.2.1.trans tdFit⟩
  let doMask : Bool := decide (h ≠ 1)
  have shortSite : doMask = true → Site opImg (ip1 + 2 + 1) (.SH .x12 .x0 30) := by
    intro hm
    have hne : h ≠ 1 := of_decide_eq_true hm
    have hmask : mask .B h = [.SH .x12 .x0 30] := by unfold mask; simp [hne]
    have h4 : 3 < tail.length := by simp [tail, hmask]
    have s3 := tailCode 3 h4
    simpa [ip1, tail, hmask, Nat.add_assoc] using s3
  obtain ⟨t, rH, pcT, regT, memT⟩ := rebuildHash o opImg u2 (ip1 + 2) (nodeSource g h j) (nodeTarget g h j) hiInput doMask shortSite
  have mEq : u2.mem = s.mem := memU
  have rbEq : readBuffer u2 (nodeSource g h j) 64 = readBuffer s (nodeSource g h j) 64 :=
    read_buffer_memory_congr u2 s mEq _ _
  have vEq : (if doMask then projectReply (o.compression (readBuffer u2 (nodeSource g h j) 64))
              else o.compression (readBuffer u2 (nodeSource g h j) 64)) = v := by
    rw [rbEq, pairRead]
    unfold doMask v parent
    by_cases hh : h = 1
    · simp [hh] <;> rfl
    · have hne6 : h ≠ 6 := by omega
      simp [hh, hne6, projectReply, TwoPermutationPrototype.RV64.low240] <;> rfl
  have memFinal : t.mem = (writeBits s (W (nodeTarget g h j)) v).mem := by
    rw [memT, vEq]
    exact write_bits_memory_congr u2 s (W (nodeTarget g h j)) v mEq
  have nEq : n = adv.length + 2 + (if doMask then 2 else 1) := by
    change (row .B h j).length = _
    rw [rowEq, List.length_append]
    unfold tail mask doMask
    by_cases hh : h = 1 <;> simp [hh] <;> omega
  have runAll : DetRun o opImg s (adv.length + 1 + 1 + (if doMask then 2 else 1)) t
      (adv.length + 1 + 1 + ((if doMask then 2 else 1) + 7)) (0 + 0 + 0 + 1) :=
    ((rAdv.trans rA0).trans rA2).trans rH
  refine ⟨t, ?_, ?_, ?_, ?_, memFinal, frameOutside_write_target hfr mem_i hg lo hi hj memFinal⟩
  · convert runAll using 1 <;> omega
  · rw [pcT]; congr 1; omega
  · exact (regT .x7).trans ((u2Keep .x7 (by decide) (by decide)).trans u7)
  · intro q h7 h10 h12
    exact (regT q).trans ((u2Keep q h10 h12).trans (uKeep q h7))

private theorem runLevelRows (o : Oracle) (ps : Positions) (pre : MachineState)
    (g h : Nat) (hg : g < 2 ^ 18) (lo : 1 ≤ h) (hi : h ≤ 5) (mem_i : ∃ i ∈ ps, i.val / 64 = g)
    (ip : Nat) :
    ∀ k (hk : k ≤ 2 ^ (6 - h)) (s : MachineState),
      s.pc = pc ip →
      s.getReg .x5 = 0 → s.getReg .x11 = 64 → s.getReg .x13 = 0 →
      s.getReg .x29 = W (nodeTarget g h 0) →
      s.getReg .x7 = (if h = 1 then W (pairSource (32 * g) + 400) else W (nodeTarget g (h - 1) 0)) →
      FrameOutside ps pre s →
      (h ≥ 2 → ∀ j < 2 ^ (7 - h),
        readBuffer s (nodeTarget g (h - 1) j) 32 =
          node (parent .B o.compression) (rawLeaf (readBuffer pre tdBase tdBytes)) (h - 1) (g * 2 ^ (7 - h) + j)) →
      Listed opImg ip ((List.range k).flatMap (row .B h)) →
      let ops := (List.range k).flatMap (row .B h)
      ∃ t, DetRun o opImg s ops.length t (ops.length + 7 * k) k ∧
        t.pc = pc (ip + ops.length) ∧
        t.getReg .x7 = (if h = 1 then W (pairSource (32 * g + 6 * ((k - 1) / 6)) + 400)
                        else W (nodeTarget g (h - 1) 0)) ∧
        (∀ q : Reg, q ≠ .x7 → q ≠ .x10 → q ≠ .x12 → t.getReg q = s.getReg q) ∧
        FrameOutside ps pre t ∧
        (∀ j < k, readBuffer t (nodeTarget g h j) 32 =
          node (parent .B o.compression) (rawLeaf (readBuffer pre tdBase tdBytes)) h (g * 2 ^ (6 - h) + j)) ∧
        (∀ h' g' j', 1 ≤ h' → h' ≤ 5 → g' < 2 ^ 18 → j' < 2 ^ (6 - h') → (h' ≠ h ∨ g' ≠ g) →
          readBuffer t (nodeTarget g' h' j') 32 = readBuffer s (nodeTarget g' h' j') 32) := by
  intro k
  induction k with
  | zero =>
    intro _ s hpc _ _ _ _ hx7 hfr _ _
    refine ⟨s, DetRun.refl o opImg s, by simpa using hpc, by simpa using hx7, fun _ _ _ _ => rfl, hfr,
      fun j hj => by omega, fun _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    intro hk s hpc hx5 hx11 hx13 hx29 hx7 hfr hprev code
    have flatEq : (List.range (k + 1)).flatMap (row .B h) =
        (List.range k).flatMap (row .B h) ++ row .B h k := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [flatEq] at code
    obtain ⟨prevCode, lastCode⟩ := listedAppend code
    obtain ⟨u, rPrev, pcU, u7, uKeep, frU, uNodes, uOther⟩ :=
      ih (by omega) s hpc hx5 hx11 hx13 hx29 hx7 hfr hprev prevCode
    have u5 : u.getReg .x5 = 0 := (uKeep .x5 (by decide) (by decide) (by decide)).trans hx5
    have u11 : u.getReg .x11 = 64 := (uKeep .x11 (by decide) (by decide) (by decide)).trans hx11
    have u13 : u.getReg .x13 = 0 := (uKeep .x13 (by decide) (by decide) (by decide)).trans hx13
    have u29 : u.getReg .x29 = W (nodeTarget g h 0) :=
      (uKeep .x29 (by decide) (by decide) (by decide)).trans hx29
    have u7' : u.getReg .x7 = if h = 1 then W (pairSource (32 * g + 6 * ((k - 1) / 6)) + 400)
                               else W (nodeTarget g (h - 1) 0) := u7
    obtain ⟨t, rLast, pcT, t7, tKeep, memT, frT⟩ :=
      stepRow o ps pre u (ip + ((List.range k).flatMap (row .B h)).length) g h k hg lo hi (by omega)
        mem_i pcU u5 u11 u13 u29 u7' frU lastCode
    have bnd := openerRowBounds g h k hg lo hi (by omega)
    have dstFit : nodeTarget g h k + 32 ≤ 2 ^ 64 := by unfold tdBase LENGTH LOG_LENGTH at bnd; omega
    -- Show the written value equals the exact tree node
    have valEq : parent .B o.compression h
        (readBuffer u (nodeSource g h k) 32) (readBuffer u (nodeSource g h k + 32) 32) =
        node (parent .B o.compression) (rawLeaf (readBuffer pre tdBase tdBytes)) h (g * 2 ^ (6 - h) + k) := by
      cases h with
      | zero => omega
      | succ h' =>
        by_cases h0 : h' = 0
        · subst h0
          have hk32 : k < 32 := by simpa using hk
          have pbd : 32 * g + k < 2 ^ 23 := by omega
          have rp := readPair pre (32 * g + k) pbd
          have rpU : readBuffer u (pairSource (32 * g + k)) 64 = readBuffer pre (pairSource (32 * g + k)) 64 :=
            frameOutside_replies frU (32 * g + k) pbd
          have pairEq := rpU.trans rp
          rw [pairRead u] at pairEq
          have eq1 : readBuffer u (pairSource (32 * g + k) + 32) 32 =
              rawLeaf (readBuffer pre tdBase tdBytes) (2 * (32 * g + k) + 1) := by
            have := congrArg (fun x : BitVec 512 => x.extractLsb' 256 256) pairEq
            simpa only [BitVec.extractLsb'_append_eq_left] using this
          have eq0 : readBuffer u (pairSource (32 * g + k)) 32 =
              rawLeaf (readBuffer pre tdBase tdBytes) (2 * (32 * g + k)) := by
            have := congrArg (fun x : BitVec 512 => x.extractLsb' 0 256) pairEq
            simpa only [BitVec.extractLsb'_append_eq_right] using this
          simp only [nodeSource, ite_true, eq0, eq1, node]
          congr 1 <;> congr 1 <;> omega
        · have hh2 : h' + 1 ≥ 2 := by omega
          have h1 : 1 ≤ h' := by omega
          have h5 : h' ≤ 5 := by omega
          have hk0 : 2 * k < 2 ^ (7 - (h' + 1)) := by
            interval_cases h' <;> norm_num at hk ⊢ <;> omega
          have hk1 : 2 * k + 1 < 2 ^ (7 - (h' + 1)) := by
            interval_cases h' <;> norm_num at hk ⊢ <;> omega
          have prevPow : 7 - (h' + 1) = 6 - h' := by omega
          have n0 := (uOther h' g (2 * k) h1 h5 hg (by rw [← prevPow]; exact hk0)
            (Or.inl (by omega))).trans (hprev hh2 (2 * k) hk0)
          have n1 := (uOther h' g (2 * k + 1) h1 h5 hg (by rw [← prevPow]; exact hk1)
            (Or.inl (by omega))).trans (hprev hh2 (2 * k + 1) hk1)
          have addr0 : nodeSource g (h' + 1) k = nodeTarget g h' (2 * k) := by
            unfold nodeSource; rw [if_neg (by omega)]; rfl
          have addr1 : nodeSource g (h' + 1) k + 32 = nodeTarget g h' (2 * k + 1) := by
            rw [addr0]; unfold nodeTarget; omega
          rw [addr1, addr0, n0, n1]
          simp only [node]
          have e0 : g * 2 ^ (7 - (h' + 1)) + 2 * k = 2 * (g * 2 ^ (6 - (h' + 1)) + k) := by
            interval_cases h' <;> norm_num <;> omega
          have e1 : g * 2 ^ (7 - (h' + 1)) + (2 * k + 1) = 2 * (g * 2 ^ (6 - (h' + 1)) + k) + 1 := by
            omega
          rw [e0, e1]
          simp only [Nat.add_sub_cancel] <;> rfl
    have rJoin := rPrev.trans rLast
    refine ⟨t, ?_, ?_, ?_, fun q h7 h10 h12 => (tKeep q h7 h10 h12).trans (uKeep q h7 h10 h12), frT, ?_, ?_⟩
    · rw [flatEq, List.length_append]
      convert rJoin using 1 <;> omega
    · rw [flatEq, List.length_append, ← Nat.add_assoc]; exact pcT
    · simpa only [Nat.add_sub_cancel] using t7
    · intro j hj
      by_cases eq : j = k
      · subst eq
        rw [read_buffer_memory_congr _ _ memT,
            show readBuffer (writeBits u (W (nodeTarget g h j)) _) (nodeTarget g h j) 32 = _ from
              by simpa using write_bits_digest u (nodeTarget g h j) 0 _ (by decide) (by decide),
            valEq]
        exact BitVec.extractLsb'_eq_self
      · have bndJ := openerRowBounds g h j hg lo hi (by omega)
        have disj := nodeTarget_disjoint hg lo hi (by omega : k < 2 ^ (6 - h)) hg lo hi (by omega : j < 2 ^ (6 - h))
          (Or.inr (Or.inr (Ne.symm eq)))
        rw [read_buffer_memory_congr _ _ memT,
            write_bits_read_outside u _ (nodeTarget g h k) (nodeTarget g h j) 32 dstFit
              (by unfold tdBase LENGTH LOG_LENGTH at bndJ; omega) disj.symm]
        exact uNodes j (by omega)
    · intro h' g' j' lo' hi' hg' hj' ne
      have bnd' := openerRowBounds g' h' j' hg' lo' hi' hj'
      have disj := nodeTarget_disjoint hg lo hi (by omega : k < 2 ^ (6 - h)) hg' lo' hi' hj'
        (by rcases ne with hne | gne; exact Or.inl hne.symm; exact Or.inr (Or.inl gne.symm))
      rw [read_buffer_memory_congr _ _ memT,
          write_bits_read_outside u _ (nodeTarget g h k) (nodeTarget g' h' j') 32 dstFit
            (by unfold tdBase LENGTH LOG_LENGTH at bnd'; omega) disj.symm]
      exact uOther h' g' j' lo' hi' hg' hj' ne

theorem runLevel (o : Oracle) (ps : Positions) (pre s : MachineState)
    (ip g h : Nat) (hg : g < 2 ^ 18) (lo : 1 ≤ h) (hi : h ≤ 5) (mem_i : ∃ i ∈ ps, i.val / 64 = g)
    (hpc : s.pc = pc ip)
    (hx5 : s.getReg .x5 = 0) (hx9 : s.getReg .x9 = W tdBase) (hx11 : s.getReg .x11 = 64) (hx13 : s.getReg .x13 = 0)
    (hx28 : s.getReg .x28 = W (levelBytes g (h - 1)))
    (hx7 : s.getReg .x7 = (if h = 1 then W (pairSource (32 * g) + 400) else W (nodeTarget g (h - 1) 0)))
    (hfr : FrameOutside ps pre s)
    (hprev : h ≥ 2 → ∀ j < 2 ^ (7 - h),
      readBuffer s (nodeTarget g (h - 1) j) 32 =
        node (parent .B o.compression) (rawLeaf (readBuffer pre tdBase tdBytes)) (h - 1) (g * 2 ^ (7 - h) + j))
    (code : Listed opImg ip (level .B h)) :
    let n := (level .B h).length
    ∃ t, DetRun o opImg s n t (n + 7 * 2 ^ (6 - h)) (2 ^ (6 - h)) ∧
      t.pc = pc (ip + n) ∧
      t.getReg .x28 = W (levelBytes g h) ∧
      t.getReg .x7 = W (nodeTarget g h 0) ∧
      (∀ q : Reg, q ≠ .x7 → q ≠ .x10 → q ≠ .x12 → q ≠ .x28 → q ≠ .x29 → t.getReg q = s.getReg q) ∧
      FrameOutside ps pre t ∧
      (∀ j < 2 ^ (6 - h), readBuffer t (nodeTarget g h j) 32 =
        node (parent .B o.compression) (rawLeaf (readBuffer pre tdBase tdBytes)) h (g * 2 ^ (6 - h) + j)) ∧
      (∀ h' g' j', 1 ≤ h' → h' ≤ 5 → g' < 2 ^ 18 → j' < 2 ^ (6 - h') → (h' ≠ h ∨ g' ≠ g) →
        readBuffer t (nodeTarget g' h' j') 32 = readBuffer s (nodeTarget g' h' j') 32) := by
  intro n
  have levEq : level .B h = [.SRLI .x28 .x28 1, .ADD .x29 .x9 .x28] ++
      ((List.range (2 ^ (6 - h))).flatMap (row .B h) ++ [.ADDI .x7 .x29 0]) := by
    simp only [level, heapReg, List.append_assoc]
  rw [levEq] at code
  obtain ⟨headC, restC⟩ := listedAppend code
  obtain ⟨rowsC, footC⟩ := listedAppend restC
  let u1 := (s.setReg .x28 (s.getReg .x28 >>> (1 : BitVec 6).toNat)).setPC (s.pc + 4)
  let u2 := (u1.setReg .x29 (u1.getReg .x9 + u1.getReg .x28)).setPC (u1.pc + 4)
  have r1 : DetRun o opImg s 1 u1 1 0 := DetRun.step1 (headC 0 (by decide) s hpc) rfl rfl
  have pc1 : u1.pc = pc (ip + 1) := addPC hpc 1
  have r2 : DetRun o opImg u1 1 u2 1 0 := DetRun.step1 (headC 1 (by decide) u1 pc1) rfl rfl
  have pc2 : u2.pc = pc (ip + 2) := addPC pc1 1
  have u2Keep : ∀ q : Reg, q ≠ .x28 → q ≠ .x29 → u2.getReg q = s.getReg q := by
    intro q h28 h29
    simp only [u2, u1, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ h29.symm, MachineState.getReg_setReg_ne _ _ _ _ h28.symm]
  have u2_28 : u2.getReg .x28 = W (levelBytes g h) := by
    have : u2.getReg .x28 = u1.getReg .x28 := by
      simp only [u2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x28)]
    rw [this]; change s.getReg .x28 >>> (1 : BitVec 6).toNat = _; rw [hx28]; exact srli1_levelBytes g h hg lo hi
  have u2_29 : u2.getReg .x29 = W (nodeTarget g h 0) := by
    change u1.getReg .x9 + u1.getReg .x28 = _
    have h9 : u1.getReg .x9 = W tdBase :=
      (by simp only [u1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x9)] : u1.getReg .x9 = s.getReg .x9).trans hx9
    have h28 : u1.getReg .x28 = W (levelBytes g h) := by
      change s.getReg .x28 >>> (1 : BitVec 6).toNat = _; rw [hx28]; exact srli1_levelBytes g h hg lo hi
    rw [h9, h28, ← BitVec.ofNat_add]; unfold nodeTarget; congr 1 <;> omega
  obtain ⟨u3, rRows, pc3, _, u3Keep, fr3, u3Nodes, u3Other⟩ :=
    runLevelRows o ps pre g h hg lo hi mem_i (ip + 2) (2 ^ (6 - h)) le_rfl u2 pc2
      ((u2Keep .x5 (by decide) (by decide)).trans hx5)
      ((u2Keep .x11 (by decide) (by decide)).trans hx11)
      ((u2Keep .x13 (by decide) (by decide)).trans hx13)
      u2_29 ((u2Keep .x7 (by decide) (by decide)).trans hx7) hfr (fun ge j hj => by
        rw [read_buffer_memory_congr u2 s rfl]; exact hprev ge j hj) rowsC
  let t := (u3.setReg .x7 (u3.getReg .x29 + signExtend12 0)).setPC (u3.pc + 4)
  have rFoot : DetRun o opImg u3 1 t 1 0 := DetRun.step1 (footC 0 (by decide) u3 pc3) rfl rfl
  have nLen : n = 2 + ((List.range (2 ^ (6 - h))).flatMap (row .B h)).length + 1 := by
    dsimp [n]; rw [levEq]; simp only [List.length_append] <;> rfl
  have pcT : t.pc = pc (ip+n) := by
    change u3.pc + W (4*1) = _
    rw [addPC pc3 1]
    apply congrArg pc
    omega
  have rAll := ((r1.trans r2).trans rRows).trans rFoot
  refine ⟨t, ?_, pcT, ?_, ?_, ?_, fr3, fun j hj => ?_, fun h' g' j' lo' hi' hg' hj' ne => ?_⟩
  · convert rAll using 1 <;> omega
  · exact (by simp only [t, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ .x28)] : t.getReg .x28 = u3.getReg .x28).trans
      ((u3Keep .x28 (by decide) (by decide) (by decide)).trans u2_28)
  · change u3.getReg .x29 + signExtend12 0 = _
    rw [(u3Keep .x29 (by decide) (by decide) (by decide)).trans u2_29]; simp [signExtend12]
  · intro q h7 h10 h12 h28 h29
    have tq : t.getReg q = u3.getReg q := by
      simp only [t, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h7.symm]
    exact tq.trans ((u3Keep q h7 h10 h12).trans (u2Keep q h28 h29))
  · rw [read_buffer_memory_congr t u3 rfl]; exact u3Nodes j hj
  · rw [read_buffer_memory_congr t u3 rfl, u3Other h' g' j' lo' hi' hg' hj' ne,
      read_buffer_memory_congr u2 s rfl]

/-- The last level without the trailing copy `ADDI x7,x29,0` (dead: `coords` reloads x7). -/
theorem runLevelLast (o : Oracle) (ps : Positions) (pre s : MachineState)
    (ip g h : Nat) (hg : g < 2 ^ 18) (lo : 1 ≤ h) (hi : h ≤ 5) (mem_i : ∃ i ∈ ps, i.val / 64 = g)
    (hpc : s.pc = pc ip)
    (hx5 : s.getReg .x5 = 0) (hx9 : s.getReg .x9 = W tdBase) (hx11 : s.getReg .x11 = 64) (hx13 : s.getReg .x13 = 0)
    (hx28 : s.getReg .x28 = W (levelBytes g (h - 1)))
    (hx7 : s.getReg .x7 = (if h = 1 then W (pairSource (32 * g) + 400) else W (nodeTarget g (h - 1) 0)))
    (hfr : FrameOutside ps pre s)
    (hprev : h ≥ 2 → ∀ j < 2 ^ (7 - h),
      readBuffer s (nodeTarget g (h - 1) j) 32 =
        node (parent .B o.compression) (rawLeaf (readBuffer pre tdBase tdBytes)) (h - 1) (g * 2 ^ (7 - h) + j))
    (code : Listed opImg ip (levelLast .B h)) :
    let n := (levelLast .B h).length
    ∃ t, DetRun o opImg s n t (n + 7 * 2 ^ (6 - h)) (2 ^ (6 - h)) ∧
      t.pc = pc (ip + n) ∧
      (∀ q : Reg, q ≠ .x7 → q ≠ .x10 → q ≠ .x12 → q ≠ .x28 → q ≠ .x29 → t.getReg q = s.getReg q) ∧
      FrameOutside ps pre t ∧
      (∀ j < 2 ^ (6 - h), readBuffer t (nodeTarget g h j) 32 =
        node (parent .B o.compression) (rawLeaf (readBuffer pre tdBase tdBytes)) h (g * 2 ^ (6 - h) + j)) ∧
      (∀ h' g' j', 1 ≤ h' → h' ≤ 5 → g' < 2 ^ 18 → j' < 2 ^ (6 - h') → (h' ≠ h ∨ g' ≠ g) →
        readBuffer t (nodeTarget g' h' j') 32 = readBuffer s (nodeTarget g' h' j') 32) := by
  intro n
  have levEq : levelLast .B h = [.SRLI .x28 .x28 1, .ADD .x29 .x9 .x28] ++
      (List.range (2 ^ (6 - h))).flatMap (row .B h) := by
    simp only [levelLast, heapReg]
  rw [levEq] at code
  obtain ⟨headC, rowsC⟩ := listedAppend code
  let u1 := (s.setReg .x28 (s.getReg .x28 >>> (1 : BitVec 6).toNat)).setPC (s.pc + 4)
  let u2 := (u1.setReg .x29 (u1.getReg .x9 + u1.getReg .x28)).setPC (u1.pc + 4)
  have r1 : DetRun o opImg s 1 u1 1 0 := DetRun.step1 (headC 0 (by decide) s hpc) rfl rfl
  have pc1 : u1.pc = pc (ip + 1) := addPC hpc 1
  have r2 : DetRun o opImg u1 1 u2 1 0 := DetRun.step1 (headC 1 (by decide) u1 pc1) rfl rfl
  have pc2 : u2.pc = pc (ip + 2) := addPC pc1 1
  have u2Keep : ∀ q : Reg, q ≠ .x28 → q ≠ .x29 → u2.getReg q = s.getReg q := by
    intro q h28 h29
    simp only [u2, u1, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ h29.symm, MachineState.getReg_setReg_ne _ _ _ _ h28.symm]
  have u2_29 : u2.getReg .x29 = W (nodeTarget g h 0) := by
    change u1.getReg .x9 + u1.getReg .x28 = _
    have h9 : u1.getReg .x9 = W tdBase :=
      (by simp only [u1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x9)] : u1.getReg .x9 = s.getReg .x9).trans hx9
    have h28 : u1.getReg .x28 = W (levelBytes g h) := by
      change s.getReg .x28 >>> (1 : BitVec 6).toNat = _; rw [hx28]; exact srli1_levelBytes g h hg lo hi
    rw [h9, h28, ← BitVec.ofNat_add]; unfold nodeTarget; congr 1 <;> omega
  obtain ⟨u3, rRows, pc3, _, u3Keep, fr3, u3Nodes, u3Other⟩ :=
    runLevelRows o ps pre g h hg lo hi mem_i (ip + 2) (2 ^ (6 - h)) le_rfl u2 pc2
      ((u2Keep .x5 (by decide) (by decide)).trans hx5)
      ((u2Keep .x11 (by decide) (by decide)).trans hx11)
      ((u2Keep .x13 (by decide) (by decide)).trans hx13)
      u2_29 ((u2Keep .x7 (by decide) (by decide)).trans hx7) hfr (fun ge j hj => by
        rw [read_buffer_memory_congr u2 s rfl]; exact hprev ge j hj) rowsC
  have nLen : n = 2 + ((List.range (2 ^ (6 - h))).flatMap (row .B h)).length := by
    dsimp [n]; rw [levEq]; simp only [List.length_append] <;> rfl
  have pcT : u3.pc = pc (ip+n) := by
    rw [pc3]; apply congrArg pc; omega
  have rAll := (r1.trans r2).trans rRows
  refine ⟨u3, ?_, pcT, ?_, fr3, fun j hj => u3Nodes j hj, fun h' g' j' lo' hi' hg' hj' ne => ?_⟩
  · convert rAll using 1 <;> omega
  · intro q h7 h10 h12 h28 h29
    exact (u3Keep q h7 h10 h12).trans (u2Keep q h28 h29)
  · rw [u3Other h' g' j' lo' hi' hg' hj' ne, read_buffer_memory_congr u2 s rfl]

end CommitGolfCandidate.F64.GradedRebuild
