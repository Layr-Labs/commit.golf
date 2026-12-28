import CommitGolfCandidate.Opening.Cap4

/-! Complete functional, cycle, step, and proof-length proof for `submission.run .opening`
(Design Beta-Clean: `proofBytes ≤ 65207`, `openingCycles ≤ 565000` at `BATCH = 128`).

Key unified theorems:
- `opening_exec_spec`: for EVERY `(trapdoor, positions)` (honest or adversarial),
  `submission.run .opening (trapdoor, positions) = pure exec` with `exec.exit = .success`,
  `exec.oracleCalls = 0`, `submission.readProof exec = specEncodeProof ...`,
  `(exec.state.getReg .x11).toNat = expectedProofLen ... ≤ 65207`, and `exec.cycles ≤ 565000` at `BATCH`.
- `opening_honest_eq`: for any `HonestCommitted compress perm message salts committedState`,
  `submission.readProof exec = specOpen compress perm message salts positions`. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp

/-! ### Phase 2 Binary Inner Scan (`67..114 -> 115`, `h < CAP_START = 16`) -/

private theorem open_phase2_inner_scan {b : Nat} (trapNode : Nat → Nat → Digest)
    (h : Nat) (hh : h < CAP_START)
    (active : List Nat) (hact_lt : ∀ u ∈ active, u < 2 ^ (DEPTH - h))
    (hact_len : active.length ≤ LENGTH)
    (pos nextLen : Nat) (hpos_le : pos ≤ active.length) (hnext_le : nextLen ≤ pos)
    (lowPre capPre : List Digest)
    (hlow_bd : lowPre.length + (if h < CAP_START then (octopusStep (active.drop pos)).2.length else 0) < LENGTH)
    (hcap_bd : capPre.length + (if h < CAP_START then 0 else (octopusStep (active.drop pos)).2.length) < 128)
    (nextPre : List Nat) (hnextPre_len : nextPre.length = nextLen)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 67))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE)
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 pos)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 nextLen)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 h)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - h)))
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 active.length)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * lowPre.length))
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 lowPre.length)
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * capPre.length))
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 capPre.length)
    (hidx_rem : ∀ i, pos ≤ i → ∀ hi : i < active.length,
      state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active[i])
    (hidx_out : ∀ i (hi : i < nextLen),
      state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (nextPre[i]'(by omega)))
    (htrap : ∀ h' < CAP_START, ∀ u < 2 ^ (DEPTH - h'),
      readBuffer state (OPEN_TRAP_BASE + 32 * heapSlot h' u) 32 = trapNode h' u)
    (hlow : ∀ s (hs : s < lowPre.length),
      readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = lowPre[s])
    (hcap : ∀ s (hs : s < capPre.length),
      readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capPre[s])
    {P : Execution → Prop}
    (hcont : ∀ s',
      let step := octopusStep (active.drop pos)
      let newSibs := step.2.map (trapNode h)
      let lowOut := if h < CAP_START then lowPre ++ newSibs else lowPre
      let capOut := if h < CAP_START then capPre else capPre ++ newSibs
      let nextOut := nextPre ++ step.1
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 115) →
      s'.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE →
      s'.getReg .x11 = BitVec.ofNat 64 nextOut.length →
      s'.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX →
      s'.getReg .x20 = BitVec.ofNat 64 h →
      s'.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - h)) →
      s'.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * lowOut.length) →
      s'.getReg .x29 = BitVec.ofNat 64 lowOut.length →
      s'.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * capOut.length) →
      s'.getReg .x31 = BitVec.ofNat 64 capOut.length →
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29, .x30, .x31] →
        s'.getReg r = state.getReg r) →
      (∀ i (hi : i < nextOut.length),
        s'.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 nextOut[i]) →
      (∀ h' < CAP_START, ∀ u < 2 ^ (DEPTH - h'),
        readBuffer s' (OPEN_TRAP_BASE + 32 * heapSlot h' u) 32 = trapNode h' u) →
      (∀ s (hs : s < lowOut.length),
        readBuffer s' (OPEN_SCRATCH_LOW + 32 * s) 32 = lowOut[s]) →
      (∀ s (hs : s < capOut.length),
        readBuffer s' (OPEN_SCRATCH_CAP + 32 * s) 32 = capOut[s]) →
      (∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_IDX ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      OpenReachLe b s' (fun e => ∀ cy, cy ≤ 35 * (active.length - pos) + 1 → P (e.charge cy 0))) :
    OpenReachLe (35 * (active.length - pos) + 1 + b) state P := by
  have hM := o_mem_eq; have hL := o_len_eq; have hD := o_depth_eq; have hC := o_cap_eq
  have hpow_le : 2 ^ (DEPTH - h) ≤ LENGTH := by
    have : 2 ^ (DEPTH - h) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  -- Strong induction on `nRem = active.length - pos`
  suffices hgen : ∀ nRem pos nextLen lowPre capPre nextPre state,
      active.length - pos = nRem → pos ≤ active.length → nextLen ≤ pos →
      lowPre.length + (if h < CAP_START then (octopusStep (active.drop pos)).2.length else 0) < LENGTH →
      capPre.length + (if h < CAP_START then 0 else (octopusStep (active.drop pos)).2.length) < 128 →
      (hnp : nextPre.length = nextLen) →
      state.pc = BitVec.ofNat 64 (0x1000 + 4 * 67) →
      state.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE →
      state.getReg .x10 = BitVec.ofNat 64 pos →
      state.getReg .x11 = BitVec.ofNat 64 nextLen →
      state.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX →
      state.getReg .x20 = BitVec.ofNat 64 h →
      state.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - h)) →
      state.getReg .x22 = BitVec.ofNat 64 active.length →
      state.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * lowPre.length) →
      state.getReg .x29 = BitVec.ofNat 64 lowPre.length →
      state.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * capPre.length) →
      state.getReg .x31 = BitVec.ofNat 64 capPre.length →
      (∀ i, pos ≤ i → ∀ hi : i < active.length,
        state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active[i]) →
      (∀ i (hi : i < nextLen),
        state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (nextPre[i]'(hnp.symm ▸ hi))) →
      (∀ h' < CAP_START, ∀ u < 2 ^ (DEPTH - h'),
        readBuffer state (OPEN_TRAP_BASE + 32 * heapSlot h' u) 32 = trapNode h' u) →
      (∀ s (hs : s < lowPre.length), readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = lowPre[s]) →
      (∀ s (hs : s < capPre.length), readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capPre[s]) →
      ∀ (P : Execution → Prop),
      (∀ s',
        let step := octopusStep (active.drop pos)
        let newSibs := step.2.map (trapNode h)
        let lowOut := if h < CAP_START then lowPre ++ newSibs else lowPre
        let capOut := if h < CAP_START then capPre else capPre ++ newSibs
        let nextOut := nextPre ++ step.1
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 115) →
        s'.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE →
        s'.getReg .x11 = BitVec.ofNat 64 nextOut.length →
        s'.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX →
        s'.getReg .x20 = BitVec.ofNat 64 h →
        s'.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - h)) →
        s'.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * lowOut.length) →
        s'.getReg .x29 = BitVec.ofNat 64 lowOut.length →
        s'.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * capOut.length) →
        s'.getReg .x31 = BitVec.ofNat 64 capOut.length →
        (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29, .x30, .x31] →
          s'.getReg r = state.getReg r) →
        (∀ i (hi : i < nextOut.length),
          s'.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 nextOut[i]) →
        (∀ h' < CAP_START, ∀ u < 2 ^ (DEPTH - h'),
          readBuffer s' (OPEN_TRAP_BASE + 32 * heapSlot h' u) 32 = trapNode h' u) →
        (∀ s (hs : s < lowOut.length), readBuffer s' (OPEN_SCRATCH_LOW + 32 * s) 32 = lowOut[s]) →
        (∀ s (hs : s < capOut.length), readBuffer s' (OPEN_SCRATCH_CAP + 32 * s) 32 = capOut[s]) →
        (∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_IDX ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
        OpenReachLe b s' (fun e => ∀ cy, cy ≤ 35 * nRem + 1 → P (e.charge cy 0))) →
      OpenReachLe (35 * nRem + 1 + b) state P by
    exact hgen (active.length - pos) pos nextLen lowPre capPre nextPre state rfl hpos_le hnext_le
      hlow_bd hcap_bd hnextPre_len hpc hx9 hx10 hx11 hx19 hx20 hx21 hx22 hx28 hx29 hx30 hx31
      hidx_rem hidx_out htrap hlow hcap P hcont
  intro nRem
  induction nRem using Nat.strong_induction_on with
  | h nRem ih =>
    intro pos nextLen lowPre capPre nextPre state hnRem hpos_le hnext_le hlow_bd hcap_bd hnextPre_len
      hpc hx9 hx10 hx11 hx19 hx20 hx21 hx22 hx28 hx29 hx30 hx31 hidx_rem hidx_out htrap hlow hcap P hcont
    by_cases hdone : nRem = 0
    · subst hdone
      have hdrop : active.drop pos = [] := List.drop_eq_nil_of_le (by omega)
      let sBr := execInstrBr state (.BGEU .x10 .x22 0x00c0#13)
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 115) := by
        have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 active.length) = false :=
          o_ult_of_ge (by omega) (by omega) (by omega)
        simp only [sBr, execInstrBr, hx10, hx22, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x00c0#13 = BitVec.ofNat 64 192 by decide, o_ofNat_add]
      have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
      have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
      rw [show 35 * 0 + 1 + b = 1 + b by omega]
      apply openReachLe_single (.BGEU .x10 .x22 0x00c0#13) (by decide) odm_58_bgeu (by simp) state hpc rfl
      refine openReachLe_mono (hcont sBr hBr_pc
        ((hBr_reg .x9).trans hx9)
        (by rw [hBr_reg .x11, hx11, hdrop]; simp [octopusStep, hnextPre_len])
        ((hBr_reg .x19).trans hx19) ((hBr_reg .x20).trans hx20) ((hBr_reg .x21).trans hx21)
        (by rw [hBr_reg .x28, hx28, hdrop]; simp [octopusStep])
        (by rw [hBr_reg .x29, hx29, hdrop]; simp [octopusStep])
        (by rw [hBr_reg .x30, hx30, hdrop]; simp [octopusStep])
        (by rw [hBr_reg .x31, hx31, hdrop]; simp [octopusStep])
        (fun r _ => hBr_reg r)
        (fun i hi => by
          rw [hBr_mem]
          simp only [hdrop, octopusStep, List.append_nil] at hi ⊢
          exact hidx_out i (by omega))
        (fun h' hh' u hu => (read_digest_congr sBr state _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => hBr_mem _)).trans (htrap h' hh' u hu))
        (fun s hs => by
          simp only [hdrop, octopusStep, List.map_nil, List.append_nil, ite_self] at hs ⊢
          exact (read_digest_congr sBr state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hBr_mem _)).trans (hlow s hs))
        (fun s hs => by
          simp only [hdrop, octopusStep, List.map_nil, List.append_nil, ite_self] at hs ⊢
          exact (read_digest_congr sBr state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hBr_mem _)).trans (hcap s hs))
        (fun a _ _ => hBr_mem _)) le_rfl ?_
      intro e hp
      simpa only [instructionCycles] using hp 1 (by decide)
    · have hpos_lt : pos < active.length := by omega
      let u := active[pos]'hpos_lt
      have hu_lt : u < 2 ^ (DEPTH - h) := hact_lt u (List.getElem_mem hpos_lt)
      -- Helper for the common suffix starting at pc = 100 (push `u/2` to SCRATCH_IDX[nextLen], JAL to 58)
      have hpush : ∀ (s100 : MachineState) (pos' : Nat) (low' cap' : List Digest) (prefixCy : Nat),
          pos < pos' → pos' ≤ active.length → nextLen + 1 ≤ pos' →
          prefixCy ≤ 29 →
          low'.length + (if h < CAP_START then (octopusStep (active.drop pos')).2.length else 0) < LENGTH →
          cap'.length + (if h < CAP_START then 0 else (octopusStep (active.drop pos')).2.length) < 128 →
          s100.pc = BitVec.ofNat 64 (0x1000 + 4 * 109) →
          s100.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE →
          s100.getReg .x10 = BitVec.ofNat 64 pos' →
          s100.getReg .x11 = BitVec.ofNat 64 nextLen →
          s100.getReg .x12 = BitVec.ofNat 64 u →
          s100.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX →
          s100.getReg .x20 = BitVec.ofNat 64 h →
          s100.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - h)) →
          s100.getReg .x22 = BitVec.ofNat 64 active.length →
          s100.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * low'.length) →
          s100.getReg .x29 = BitVec.ofNat 64 low'.length →
          s100.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * cap'.length) →
          s100.getReg .x31 = BitVec.ofNat 64 cap'.length →
          (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29, .x30, .x31] →
            s100.getReg r = state.getReg r) →
          (∀ i, pos' ≤ i → ∀ hi : i < active.length,
            s100.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active[i]) →
          (∀ i (hi : i < nextLen),
            s100.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (nextPre[i]'(by omega))) →
          (∀ h' < CAP_START, ∀ w < 2 ^ (DEPTH - h'),
            readBuffer s100 (OPEN_TRAP_BASE + 32 * heapSlot h' w) 32 = trapNode h' w) →
          (∀ s (hs : s < low'.length), readBuffer s100 (OPEN_SCRATCH_LOW + 32 * s) 32 = low'[s]) →
          (∀ s (hs : s < cap'.length), readBuffer s100 (OPEN_SCRATCH_CAP + 32 * s) 32 = cap'[s]) →
          (∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_IDX ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) → s100.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
          (nextPre ++ (octopusStep (active.drop pos)).1 = (nextPre ++ [u / 2]) ++ (octopusStep (active.drop pos')).1) →
          ((if h < CAP_START then lowPre ++ (octopusStep (active.drop pos)).2.map (trapNode h) else lowPre) =
            (if h < CAP_START then low' ++ (octopusStep (active.drop pos')).2.map (trapNode h) else low')) →
          ((if h < CAP_START then capPre else capPre ++ (octopusStep (active.drop pos)).2.map (trapNode h)) =
            (if h < CAP_START then cap' else cap' ++ (octopusStep (active.drop pos')).2.map (trapNode h))) →
          OpenReachLe (6 + (35 * (active.length - pos') + 1 + b)) s100
            (fun e => P (e.charge prefixCy 0)) := by
        intro s100 pos' low' cap' prefixCy hgt hle hnle hcy_le hlb hcb
          hpc100 hx9' hx10' hx11' hx12' hx19' hx20' hx21' hx22' hx28' hx29' hx30' hx31'
          hreg100 hrem100 hout100 htrap100 hlow100 hcap100 hmem100 hnext_eq hlow_eq hcap_eq
        let sPu := openPhase2PushParentBlock.foldl execInstrBr s100
        let sJ := execInstrBr sPu (.JAL .x0 0x1fff44#21)
        have hPu_val : ∀ (k : Nat) (hk : k < openPhase2PushParentBlock.length),
            memoryArgumentsValid ((openPhase2PushParentBlock.take k).foldl execInstrBr s100) openPhase2PushParentBlock[k] = true := by
          intro k hk
          simp only [openPhase2PushParentBlock, List.length_cons, List.length_nil] at hk
          interval_cases k
          · rfl
          · rfl
          · rfl
          · simp only [openPhase2PushParentBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
              List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
              MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
              hx11', hx19', o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
            rw [show OPEN_SCRATCH_IDX + nextLen * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * nextLen by omega]
            exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega)
          · rfl
        have hPu_pc : sPu.pc = BitVec.ofNat 64 (0x1000 + 4 * 114) := by
          rw [pc_foldl_linear openPhase2PushParentBlock s100 (by decide), hpc100, ← BitVec.ofNat_add]; rfl
        have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 67) := by
          simp only [sJ, execInstrBr, setPC_pc, hPu_pc]
          rw [show signExtend21 0x1fff44#21 = BitVec.ofNat 64 (2 ^ 64 - 188) by decide, o_ofNat_add]
          apply BitVec.eq_of_toNat_eq; decide
        have hPu_reg : ∀ r, r ∉ [.x6, .x11, .x12] → sPu.getReg r = s100.getReg r := fun r hr =>
          foldl_execInstrBr_getReg_preserved openPhase2PushParentBlock s100 r
            (reg_not_in_block openPhase2PushParentBlock [.x6, .x11, .x12] (by decide) r hr)
        have hJ_x11 : sJ.getReg .x11 = BitVec.ofNat 64 (nextLen + 1) := by
          rw [getReg_execInstrBr_of_ne sPu _ .x11 (by decide)]
          simp only [sPu, openPhase2PushParentBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
            MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hx11', o_se12_1, o_ofNat_add]
        have hJ_mem : ∀ a, sJ.getMem a = (s100.setMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * nextLen)) (BitVec.ofNat 64 (u / 2))).getMem a := by
          intro a
          rw [getMem_execInstrBr_of_no_write sPu _ a rfl]
          simp only [sPu, openPhase2PushParentBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
            setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hx12', hx11', hx19', o_sh1, o_sh3, o_ofNat_shr _ 1 (by omega : u < 2 ^ 64), o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
          rw [show OPEN_SCRATCH_IDX + nextLen * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * nextLen by omega,
              show u / 2 ^ 1 = u / 2 by omega]
          exact o_setMem_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem]) _ _ a
        rw [show 6 + (35 * (active.length - pos') + 1 + b) = openPhase2PushParentBlock.length + (1 + (35 * (active.length - pos') + 1 + b)) by
          change 6 + _ = 5 + (1 + _); omega]
        apply openReachLe_linear openPhase2PushParentBlock obm_p2_push (by decide) (by decide) s100 hpc100 hPu_val
        apply openReachLe_single (.JAL .x0 0x1fff44#21) (by decide) odm_105_jal (by simp) sPu hPu_pc rfl
        refine openReachLe_mono (ih (active.length - pos') (by omega) pos' (nextLen + 1) low' cap' (nextPre ++ [u / 2]) sJ
          rfl hle hnle hlb hcb (by simp [hnextPre_len]) hJ_pc
          ((getReg_execInstrBr_of_ne sPu _ .x9 (by decide)).trans ((hPu_reg .x9 (by decide)).trans hx9'))
          ((getReg_execInstrBr_of_ne sPu _ .x10 (by decide)).trans ((hPu_reg .x10 (by decide)).trans hx10'))
          hJ_x11
          ((getReg_execInstrBr_of_ne sPu _ .x19 (by decide)).trans ((hPu_reg .x19 (by decide)).trans hx19'))
          ((getReg_execInstrBr_of_ne sPu _ .x20 (by decide)).trans ((hPu_reg .x20 (by decide)).trans hx20'))
          ((getReg_execInstrBr_of_ne sPu _ .x21 (by decide)).trans ((hPu_reg .x21 (by decide)).trans hx21'))
          ((getReg_execInstrBr_of_ne sPu _ .x22 (by decide)).trans ((hPu_reg .x22 (by decide)).trans hx22'))
          ((getReg_execInstrBr_of_ne sPu _ .x28 (by decide)).trans ((hPu_reg .x28 (by decide)).trans hx28'))
          ((getReg_execInstrBr_of_ne sPu _ .x29 (by decide)).trans ((hPu_reg .x29 (by decide)).trans hx29'))
          ((getReg_execInstrBr_of_ne sPu _ .x30 (by decide)).trans ((hPu_reg .x30 (by decide)).trans hx30'))
          ((getReg_execInstrBr_of_ne sPu _ .x31 (by decide)).trans ((hPu_reg .x31 (by decide)).trans hx31'))
          (fun i hi1 hi2 => by
            rw [hJ_mem, MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega) (by omega))]
            exact hrem100 i hi1 hi2)
          (fun i hi => by
            rw [hJ_mem]
            by_cases hie : i = nextLen
            · subst hie
              rw [MachineState.getMem_setMem_eq, List.getElem_append_right (by omega)]
              simp [hnextPre_len]
            · rw [MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega) (by omega)),
                  List.getElem_append_left (by omega)]
              exact hout100 i (by omega))
          (fun h' hh' w hw => by
            have hsl : heapSlot h' w < 2 * LENGTH := by
              unfold heapSlot; have : 2 ^ (DEPTH - h') ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega); omega
            rw [read_digest_congr sJ s100 _ (by unfold OPEN_TRAP_BASE; omega) (fun j hj => by
              rw [hJ_mem, MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_TRAP_BASE; omega)
                (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_TRAP_BASE OPEN_SCRATCH_IDX; omega))])]
            exact htrap100 h' hh' w hw)
          (fun s hs => by
            rw [read_digest_congr sJ s100 _ (by unfold OPEN_SCRATCH_LOW; omega) (fun j hj => by
              rw [hJ_mem, MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SCRATCH_LOW; omega)
                (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_IDX; omega))])]
            exact hlow100 s hs)
          (fun s hs => by
            rw [read_digest_congr sJ s100 _ (by unfold OPEN_SCRATCH_CAP; omega) (fun j hj => by
              rw [hJ_mem, MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SCRATCH_CAP; omega)
                (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_CAP OPEN_SCRATCH_IDX; omega))])]
            exact hcap100 s hs)
          (fun e => P (e.charge (1 + (blockCycles openPhase2PushParentBlock + prefixCy)) 0))
          (fun s' hpc' hx9'' hx11'' hx19'' hx20'' hx21'' hx28'' hx29'' hx30'' hx31'' hreg' hidx' htrap' hlow' hcap' hmem' => by
            refine openReachLe_mono (hcont s' hpc' hx9''
              (by rw [hnext_eq]; exact hx11'') hx19'' hx20'' hx21''
              (by rw [hlow_eq]; exact hx28'') (by rw [hlow_eq]; exact hx29'')
              (by rw [hcap_eq]; exact hx30'') (by rw [hcap_eq]; exact hx31'')
              (fun r hr => (hreg' r hr).trans ((o_getReg_jal_x0 sPu _ r).trans
                ((hPu_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans (hreg100 r hr))))
              (fun i hi => by simp only [hnext_eq] at hi ⊢; exact hidx' i hi)
              htrap'
              (fun s hs => by simp only [hlow_eq] at hs ⊢; exact hlow' s hs)
              (fun s hs => by simp only [hcap_eq] at hs ⊢; exact hcap' s hs)
              (fun a ha hlt => (hmem' a ha hlt).trans ((hJ_mem _).trans
                ((MachineState.getMem_setMem_ne (o_bv64_ne ha (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP at *; omega))).trans (hmem100 a ha hlt)))))
              le_rfl ?_
            intro e hp cy hcy
            have hcy_pu : blockCycles openPhase2PushParentBlock = 5 := rfl
            simp only [charge_charge, hcy_pu] at hcy ⊢
            exact hp (cy + (1 + (5 + prefixCy))) (by omega)))
          le_rfl ?_
        intro e hp
        have hcy_pu : blockCycles openPhase2PushParentBlock = 5 := rfl
        simpa only [charge_charge, hcy_pu, instructionCycles, Nat.add_zero, show 1 + 5 + prefixCy = 1 + (5 + prefixCy) by omega] using hp
      -- Helper for the unpaired sibling path starting at pc = 71 (emits `trapNode h (u ^^^ 1)` to low or cap, then jumps to 100)
      have hunpaired : ∀ (s71 : MachineState) (preCy : Nat),
          preCy ≤ 11 →
          (octopusStep (active.drop pos) = (u / 2 :: (octopusStep (active.drop (pos + 1))).1, (u ^^^ 1) :: (octopusStep (active.drop (pos + 1))).2)) →
          s71.pc = BitVec.ofNat 64 (0x1000 + 4 * 80) →
          s71.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE →
          s71.getReg .x10 = BitVec.ofNat 64 pos →
          s71.getReg .x11 = BitVec.ofNat 64 nextLen →
          s71.getReg .x12 = BitVec.ofNat 64 u →
          s71.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX →
          s71.getReg .x20 = BitVec.ofNat 64 h →
          s71.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - h)) →
          s71.getReg .x22 = BitVec.ofNat 64 active.length →
          s71.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * lowPre.length) →
          s71.getReg .x29 = BitVec.ofNat 64 lowPre.length →
          s71.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * capPre.length) →
          s71.getReg .x31 = BitVec.ofNat 64 capPre.length →
          (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29, .x30, .x31] →
            s71.getReg r = state.getReg r) →
          (∀ a, s71.getMem a = state.getMem a) →
          OpenReachLe (18 + (6 + (35 * (active.length - (pos + 1)) + 1 + b))) s71
            (fun e => P (e.charge preCy 0)) := by
        intro s71 preCy hpreCy hstep_eq hpc71 hx9' hx10' hx11' hx12' hx19' hx20' hx21' hx22' hx28' hx29' hx30' hx31' hreg71 hmem71
        have hux_lt : u ^^^ 1 < 2 ^ (DEPTH - h) := by
          have hpow2 : 2 ^ (DEPTH - h) % 2 = 0 := by
            have : DEPTH - h = (DEPTH - h - 1) + 1 := by omega
            rw [this, Nat.pow_succ]; omega
          rw [o_xor_one]; split_ifs <;> omega
        have hslot_lt : heapSlot h (u ^^^ 1) < 2 * LENGTH := by unfold heapSlot; omega
        let srcPtr := OPEN_TRAP_BASE + 32 * heapSlot h (u ^^^ 1)
        let sSa := openPhase2SibAddrBlock.foldl execInstrBr s71
        let sBh := execInstrBr sSa (.BGEU .x20 .x14 0x0034#13)
        have hSa_pc : sSa.pc = BitVec.ofNat 64 (0x1000 + 4 * 85) := by
          rw [pc_foldl_linear openPhase2SibAddrBlock s71 (by decide), hpc71, ← BitVec.ofNat_add]; rfl
        have hSa_mem : ∀ a, sSa.getMem a = state.getMem a := fun a =>
          (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase2SibAddrBlock s71 a (by decide) (by simp)).trans (hmem71 a)
        have hSa_reg : ∀ r, r ∉ [.x13, .x14] → sSa.getReg r = s71.getReg r := fun r hr =>
          foldl_execInstrBr_getReg_preserved openPhase2SibAddrBlock s71 r
            (reg_not_in_block openPhase2SibAddrBlock [.x13, .x14] (by decide) r hr)
        have hSa_x13 : sSa.getReg .x13 = BitVec.ofNat 64 srcPtr := by
          simp only [sSa, openPhase2SibAddrBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hx12', hx21', hx9', o_se12_1, o_ofNat_xor1 _ (by omega : u < 2 ^ 64),
            o_ofNat_add, o_sh5, o_ofNat_shl]
          exact congrArg (BitVec.ofNat 64) (by simp only [srcPtr, heapSlot]; omega)
        have hSa_x14 : sSa.getReg .x14 = 17#64 := by
          simp only [sSa, openPhase2SibAddrBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_17, BitVec.zero_add]
        have hBh_mem : ∀ a, sBh.getMem a = state.getMem a := fun a =>
          (getMem_execInstrBr_of_no_write sSa _ a rfl).trans (hSa_mem a)
        have hBh_reg : ∀ r, r ∉ [.x13, .x14] → sBh.getReg r = s71.getReg r := fun r hr =>
          (getReg_execInstrBr_of_ne sSa _ r (by simp [instrDestReg])).trans (hSa_reg r hr)
        have hBh_x13 : sBh.getReg .x13 = BitVec.ofNat 64 srcPtr :=
          (getReg_execInstrBr_of_ne sSa _ .x13 (by decide)).trans hSa_x13
        have hBh_trap : readBuffer sBh srcPtr 32 = trapNode h (u ^^^ 1) :=
          (read_digest_congr sBh state srcPtr (by unfold srcPtr OPEN_TRAP_BASE; omega) (fun _ _ => hBh_mem _)).trans
            (htrap h hh (u ^^^ 1) hux_lt)
        by_cases hcap_flag : h < CAP_START
        · have hBh_pc : sBh.pc = BitVec.ofNat 64 (0x1000 + 4 * 86) := by
            have hult : BitVec.ult (BitVec.ofNat 64 h) 17#64 = true := o_ult_of_lt (by omega) (by decide) (by omega)
            simp only [sBh, execInstrBr, hSa_reg .x20 (by decide), hx20', hSa_x14, hSa_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
          have hlb_now : lowPre.length < LENGTH := by simp only [hcap_flag, ↓reduceIte, hstep_eq, List.length_cons] at hlow_bd; omega
          have hcp := open_copy32_spec .x28 .x29 (Or.inl ⟨rfl, rfl⟩) sBh srcPtr (OPEN_SCRATCH_LOW + 32 * lowPre.length) lowPre.length pos
            (by unfold srcPtr OPEN_TRAP_BASE; omega) (by unfold srcPtr OPEN_TRAP_BASE; omega)
            (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_LOW; omega)
            (Or.inl (by unfold srcPtr OPEN_TRAP_BASE OPEN_SCRATCH_LOW; omega))
            hBh_x13 ((hBh_reg .x28 (by decide)).trans hx28') ((hBh_reg .x29 (by decide)).trans hx29') ((hBh_reg .x10 (by decide)).trans hx10')
          let sCp := (openCopy32Block .x28 .x29).foldl execInstrBr sBh
          let sJ := execInstrBr sCp (.JAL .x0 0x000030#21)
          have hCp_pc : sCp.pc = BitVec.ofNat 64 (0x1000 + 4 * 97) := by
            rw [pc_foldl_linear (openCopy32Block .x28 .x29) sBh (by decide), hBh_pc, ← BitVec.ofNat_add]; rfl
          have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 109) := by
            simp only [sJ, execInstrBr, setPC_pc, hCp_pc]
            rw [show signExtend21 0x000030#21 = BitVec.ofNat 64 48 by decide, o_ofNat_add]
          have hJ_mem_out : ∀ a, (∀ j < 4, a ≠ BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * lowPre.length + 8 * j)) →
              sJ.getMem a = state.getMem a := fun a ha =>
            (getMem_execInstrBr_of_no_write sCp _ a rfl).trans ((hcp.2.2.2.1 a ha).trans (hBh_mem a))
          rw [show 18 + (6 + (35 * (active.length - (pos + 1)) + 1 + b)) =
            openPhase2SibAddrBlock.length + (1 + ((openCopy32Block .x28 .x29).length + (1 + (6 + (35 * (active.length - (pos + 1)) + 1 + b))))) by
            change 18 + _ = 5 + (1 + (11 + (1 + _))); omega]
          apply openReachLe_linear openPhase2SibAddrBlock obm_p2_sibaddr (by decide) (by decide) s71 hpc71
            (fun i hi => by simp only [openPhase2SibAddrBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
          apply openReachLe_single (.BGEU .x20 .x14 0x0034#13) (by decide) odm_76_bgeu (by simp) sSa hSa_pc rfl
          apply openReachLe_linear (openCopy32Block .x28 .x29) obm_p2_copy_low (by decide) (by decide) sBh hBh_pc hcp.1
          apply openReachLe_single (.JAL .x0 0x000030#21) (by decide) odm_88_jal (by simp) sCp hCp_pc rfl
          refine openReachLe_mono (hpush sJ (pos + 1) (lowPre ++ [trapNode h (u ^^^ 1)]) capPre (18 + preCy)
            (by omega) (by omega) (by omega) (by omega)
            (by
              have hlen2 : (octopusStep (active.drop pos)).2.length = (octopusStep (active.drop (pos + 1))).2.length + 1 := by
                rw [hstep_eq]; rfl
              simp only [hcap_flag, ↓reduceIte, hlen2, List.length_append, List.length_singleton] at hlow_bd ⊢; omega)
            (by simp only [hcap_flag, ↓reduceIte] at hcap_bd ⊢; exact hcap_bd)
            hJ_pc
            ((getReg_execInstrBr_of_ne sCp _ .x9 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x9 (by decide)).trans ((hBh_reg .x9 (by decide)).trans hx9')))
            ((getReg_execInstrBr_of_ne sCp _ .x10 (by decide)).trans hcp.2.2.2.2.2.2.1)
            ((getReg_execInstrBr_of_ne sCp _ .x11 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x11 (by decide)).trans ((hBh_reg .x11 (by decide)).trans hx11')))
            ((getReg_execInstrBr_of_ne sCp _ .x12 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x12 (by decide)).trans ((hBh_reg .x12 (by decide)).trans hx12')))
            ((getReg_execInstrBr_of_ne sCp _ .x19 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x19 (by decide)).trans ((hBh_reg .x19 (by decide)).trans hx19')))
            ((getReg_execInstrBr_of_ne sCp _ .x20 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x20 (by decide)).trans ((hBh_reg .x20 (by decide)).trans hx20')))
            ((getReg_execInstrBr_of_ne sCp _ .x21 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x21 (by decide)).trans ((hBh_reg .x21 (by decide)).trans hx21')))
            ((getReg_execInstrBr_of_ne sCp _ .x22 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x22 (by decide)).trans ((hBh_reg .x22 (by decide)).trans hx22')))
            (by rw [getReg_execInstrBr_of_ne sCp _ .x28 (by decide), hcp.2.2.2.2.1, List.length_append, List.length_singleton]; exact congrArg (BitVec.ofNat 64) (by omega))
            (by rw [getReg_execInstrBr_of_ne sCp _ .x29 (by decide), hcp.2.2.2.2.2.1, List.length_append, List.length_singleton])
            ((getReg_execInstrBr_of_ne sCp _ .x30 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x30 (by decide)).trans ((hBh_reg .x30 (by decide)).trans hx30')))
            ((getReg_execInstrBr_of_ne sCp _ .x31 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x31 (by decide)).trans ((hBh_reg .x31 (by decide)).trans hx31')))
            (fun r hr => (o_getReg_jal_x0 sCp _ r).trans
              ((hcp.2.2.2.2.2.2.2 r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans
                ((hBh_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans (hreg71 r hr))))
            (fun i hi1 hi2 => (hJ_mem_out _ (fun j hj => o_bv64_ne (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_LOW; omega))).trans (hidx_rem i (by omega) hi2))
            (fun i hi => (hJ_mem_out _ (fun j hj => o_bv64_ne (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_LOW; omega))).trans (hidx_out i hi))
            (fun h' hh' w hw => by
              have hsl : heapSlot h' w < 2 * LENGTH := by
                unfold heapSlot; have : 2 ^ (DEPTH - h') ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega); omega
              exact (read_digest_congr sJ state _ (by unfold OPEN_TRAP_BASE; omega) (fun j hj => hJ_mem_out _ (fun k hk =>
                o_bv64_ne (by unfold OPEN_TRAP_BASE; omega) (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_TRAP_BASE OPEN_SCRATCH_LOW; omega)))).trans (htrap h' hh' w hw))
            (fun s hs => by
              simp only [List.length_append, List.length_singleton] at hs
              by_cases hse : s = lowPre.length
              · subst hse
                simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
                exact (read_digest_congr sJ sCp _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => getMem_execInstrBr_of_no_write sCp _ _ rfl)).trans (hcp.2.1.trans hBh_trap)
              · rw [List.getElem_append_left (by omega)]
                exact (read_digest_congr sJ state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun j hj => hJ_mem_out _ (fun k hk =>
                  o_bv64_ne (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_LOW; omega) (by omega)))).trans (hlow s (by omega)))
            (fun s hs => (read_digest_congr sJ state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun j hj => hJ_mem_out _ (fun k hk =>
              o_bv64_ne (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_SCRATCH_LOW; omega)
                (by unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_CAP; omega)))).trans (hcap s hs))
            (fun a ha hlt => hJ_mem_out _ (fun k hk => o_bv64_ne ha (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_LOW OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP at *; omega)))
            (by rw [hstep_eq, List.append_assoc, List.singleton_append])
            (by simp only [hcap_flag, ↓reduceIte, hstep_eq, List.map_cons, List.append_assoc, List.singleton_append])
            (by simp only [hcap_flag, ↓reduceIte])) le_rfl ?_
          intro e hp
          have hcy1 : blockCycles openPhase2SibAddrBlock = 5 := rfl
          have hcy2 : blockCycles (openCopy32Block .x28 .x29) = 11 := rfl
          simpa only [charge_charge, hcy1, hcy2, instructionCycles, show 1 + (11 + (1 + 5)) + preCy = 18 + preCy by omega] using hp
        · exact absurd hh hcap_flag
      -- Now run `58..63`: check `pos < active.length`, load `u = SCRATCH_IDX[pos]`, test `u & 1`
      let s59 := execInstrBr state (.BGEU .x10 .x22 0x00c0#13)
      let sLd := openPhase2LoadBlock.foldl execInstrBr s59
      let sOdd := execInstrBr sLd (.BNE .x7 .x0 0x0020#13)
      have h59_pc : s59.pc = BitVec.ofNat 64 (0x1000 + 4 * 68) := by
        have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 active.length) = true := o_ult_of_lt (by omega) (by omega) hpos_lt
        simp only [s59, execInstrBr, hx10, hx22, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
      have h59_mem : ∀ a, s59.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
      have h59_reg : ∀ r, s59.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
      have hLd_val : ∀ (k : Nat) (hk : k < openPhase2LoadBlock.length),
          memoryArgumentsValid ((openPhase2LoadBlock.take k).foldl execInstrBr s59) openPhase2LoadBlock[k] = true := by
        intro k hk
        simp only [openPhase2LoadBlock, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · rfl
        · simp only [openPhase2LoadBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            h59_reg, hx10, hx19, o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
          rw [show OPEN_SCRATCH_IDX + pos * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * pos by omega]
          exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega)
        · rfl
      have hLd_pc : sLd.pc = BitVec.ofNat 64 (0x1000 + 4 * 72) := by
        rw [pc_foldl_linear openPhase2LoadBlock s59 (by decide), h59_pc, ← BitVec.ofNat_add]; rfl
      have hLd_mem : ∀ a, sLd.getMem a = state.getMem a := fun a =>
        (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase2LoadBlock s59 a (by decide) (by simp)).trans (h59_mem a)
      have hLd_reg : ∀ r, r ∉ [.x6, .x7, .x12] → sLd.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved openPhase2LoadBlock s59 r
          (reg_not_in_block openPhase2LoadBlock [.x6, .x7, .x12] (by decide) r hr)).trans (h59_reg r)
      have hLd_x6 : sLd.getReg .x6 = BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * pos) := by
        simp only [sLd, openPhase2LoadBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h59_reg, hx10, hx19, o_sh3, o_ofNat_shl, o_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hLd_x12 : sLd.getReg .x12 = BitVec.ofNat 64 u := by
        simp only [sLd, openPhase2LoadBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h59_reg, hx10, hx19, o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
        rw [show OPEN_SCRATCH_IDX + pos * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * pos by omega, h59_mem]
        exact hidx_rem pos le_rfl hpos_lt
      have hLd_x7 : sLd.getReg .x7 = BitVec.ofNat 64 (u % 2) := by
        simp only [sLd, openPhase2LoadBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h59_reg, hx10, hx19, o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_se12_1, o_bv64_add_zero]
        rw [show OPEN_SCRATCH_IDX + pos * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * pos by omega, h59_mem,
            hidx_rem pos le_rfl hpos_lt]
        exact o_ofNat_and_pow2 u 1 (by decide)
      have hOdd_mem : ∀ a, sOdd.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sLd _ a rfl).trans (hLd_mem a)
      have hOdd_reg : ∀ r, r ∉ [.x6, .x7, .x12] → sOdd.getReg r = state.getReg r := fun r hr =>
        (getReg_execInstrBr_of_ne sLd _ r (by simp [instrDestReg])).trans (hLd_reg r hr)
      have hOdd_x12 : sOdd.getReg .x12 = BitVec.ofNat 64 u := (getReg_execInstrBr_of_ne sLd _ .x12 (by decide)).trans hLd_x12
      by_cases hev : u % 2 = 0
      · -- Even `u`: check if `pos + 1 < active.length` and `active[pos + 1] = u + 1`
        have hOdd_pc : sOdd.pc = BitVec.ofNat 64 (0x1000 + 4 * 73) := by
          have hneq : (BitVec.ofNat 64 (u % 2) != 0#64) = false := by rw [hev]; decide
          simp only [sOdd, execInstrBr, hLd_x7, getReg_x0, hLd_pc, hneq, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
        let s65 := execInstrBr sOdd (.ADDI .x13 .x10 1#12)
        let s66 := execInstrBr s65 (.BGEU .x13 .x22 0x0018#13)
        have h65_pc : s65.pc = BitVec.ofNat 64 (0x1000 + 4 * 74) := by
          simp only [s65, execInstrBr, setPC_pc, hOdd_pc, pc_add_4]
        have h65_x13 : s65.getReg .x13 = BitVec.ofNat 64 (pos + 1) := by
          simp only [s65, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hOdd_reg .x10 (by decide), hx10, o_se12_1, o_ofNat_add]
        have h66_mem : ∀ a, s66.getMem a = state.getMem a := fun a =>
          (getMem_execInstrBr_of_no_write s65 _ a rfl).trans ((getMem_execInstrBr_of_no_write sOdd _ a rfl).trans (hOdd_mem a))
        have h66_reg : ∀ r, r ∉ [.x6, .x7, .x12, .x13] → s66.getReg r = state.getReg r := fun r hr =>
          (getReg_execInstrBr_of_ne s65 _ r (by simp [instrDestReg])).trans
            ((getReg_execInstrBr_of_ne sOdd _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))).trans
              (hOdd_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))))
        have h66_x12 : s66.getReg .x12 = BitVec.ofNat 64 u :=
          (getReg_execInstrBr_of_ne s65 _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sOdd _ .x12 (by decide)).trans hOdd_x12)
        by_cases hnext_exists : pos + 1 < active.length
        · have h66_pc : s66.pc = BitVec.ofNat 64 (0x1000 + 4 * 75) := by
            have hult : BitVec.ult (BitVec.ofNat 64 (pos + 1)) (BitVec.ofNat 64 active.length) = true := o_ult_of_lt (by omega) (by omega) hnext_exists
            have hx22' : s65.getReg .x22 = BitVec.ofNat 64 active.length :=
              (getReg_execInstrBr_of_ne sOdd _ .x22 (by decide)).trans ((hOdd_reg .x22 (by decide)).trans hx22)
            simp only [s66, execInstrBr, h65_x13, hx22', h65_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
          let v := active[pos + 1]'hnext_exists
          have hv_lt : v < 2 ^ (DEPTH - h) := hact_lt v (List.getElem_mem hnext_exists)
          have hdrop2 : active.drop pos = u :: v :: active.drop (pos + 2) := by
            rw [List.drop_eq_getElem_cons hpos_lt, List.drop_eq_getElem_cons hnext_exists]
          let sPc := openPhase2PairCheckBlock.foldl execInstrBr s66
          let sBne := execInstrBr sPc (.BNE .x14 .x15 0x000c#13)
          have h66_x6 : s66.getReg .x6 = BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * pos) :=
            (getReg_execInstrBr_of_ne s65 _ .x6 (by decide)).trans ((getReg_execInstrBr_of_ne sOdd _ .x6 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x6 (by decide)).trans hLd_x6))
          have hPc_val : ∀ (k : Nat) (hk : k < openPhase2PairCheckBlock.length),
              memoryArgumentsValid ((openPhase2PairCheckBlock.take k).foldl execInstrBr s66) openPhase2PairCheckBlock[k] = true := by
            intro k hk
            simp only [openPhase2PairCheckBlock, List.length_cons, List.length_nil] at hk
            interval_cases k
            · simp only [List.take_zero, List.foldl_nil, openPhase2PairCheckBlock, List.getElem_cons_zero,
                memoryArgumentsValid, memAccess, h66_x6, o_se12_8, o_ofNat_add]
              rw [show OPEN_SCRATCH_IDX + 8 * pos + 8 = OPEN_SCRATCH_IDX + 8 * (pos + 1) by omega]
              exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega)
            · rfl
          have hPc_pc : sPc.pc = BitVec.ofNat 64 (0x1000 + 4 * 77) := by
            rw [pc_foldl_linear openPhase2PairCheckBlock s66 (by decide), h66_pc, ← BitVec.ofNat_add]; rfl
          have hPc_mem : ∀ a, sPc.getMem a = state.getMem a := fun a =>
            (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase2PairCheckBlock s66 a (by decide) (by simp)).trans (h66_mem a)
          have hPc_reg : ∀ r, r ∉ [.x14, .x15] → sPc.getReg r = s66.getReg r := fun r hr =>
            foldl_execInstrBr_getReg_preserved openPhase2PairCheckBlock s66 r
              (reg_not_in_block openPhase2PairCheckBlock [.x14, .x15] (by decide) r hr)
          have hPc_x14 : sPc.getReg .x14 = BitVec.ofNat 64 v := by
            simp only [sPc, openPhase2PairCheckBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
              MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h66_x6, o_se12_8, o_ofNat_add]
            rw [show OPEN_SCRATCH_IDX + 8 * pos + 8 = OPEN_SCRATCH_IDX + 8 * (pos + 1) by omega, h66_mem]
            exact hidx_rem (pos + 1) (by omega) hnext_exists
          have hPc_x15 : sPc.getReg .x15 = BitVec.ofNat 64 (u + 1) := by
            simp only [sPc, openPhase2PairCheckBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
              MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h66_x12, o_se12_1, o_ofNat_add]
          have hBne_mem : ∀ a, sBne.getMem a = state.getMem a := fun a =>
            (getMem_execInstrBr_of_no_write sPc _ a rfl).trans (hPc_mem a)
          have hBne_reg : ∀ r, r ∉ [.x6, .x7, .x12, .x13, .x14, .x15] → sBne.getReg r = state.getReg r := fun r hr =>
            (getReg_execInstrBr_of_ne sPc _ r (by simp [instrDestReg])).trans
              ((hPc_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans
                (h66_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))))
          have hBne_x12 : sBne.getReg .x12 = BitVec.ofNat 64 u :=
            (getReg_execInstrBr_of_ne sPc _ .x12 (by decide)).trans ((hPc_reg .x12 (by decide)).trans h66_x12)
          by_cases hpair : v = u + 1
          · -- Paired! `69..70` (`pos += 2`, `JAL` to `100`)
            have hstep_eq : octopusStep (active.drop pos) =
                (u / 2 :: (octopusStep (active.drop (pos + 2))).1, (octopusStep (active.drop (pos + 2))).2) := by
              rw [hdrop2, octopusStep]; simp only [hev, hpair, and_self, ↓reduceIte]
            have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 78) := by
              have hneq : (BitVec.ofNat 64 v != BitVec.ofNat 64 (u + 1)) = false := by rw [hpair]; simp
              simp only [sBne, execInstrBr, hPc_x14, hPc_x15, hPc_pc, hneq, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
            let s69 := execInstrBr sBne (.ADDI .x10 .x10 2#12)
            let s70 := execInstrBr s69 (.JAL .x0 0x000078#21)
            have h69_pc : s69.pc = BitVec.ofNat 64 (0x1000 + 4 * 79) := by
              simp only [s69, execInstrBr, setPC_pc, hBne_pc, pc_add_4]
            have h70_pc : s70.pc = BitVec.ofNat 64 (0x1000 + 4 * 109) := by
              simp only [s70, execInstrBr, setPC_pc, h69_pc]
              rw [show signExtend21 0x000078#21 = BitVec.ofNat 64 120 by decide, o_ofNat_add]
            have h70_mem : ∀ a, s70.getMem a = state.getMem a := fun a =>
              (getMem_execInstrBr_of_no_write s69 _ a rfl).trans ((getMem_execInstrBr_of_no_write sBne _ a rfl).trans (hBne_mem a))
            have h70_x10 : s70.getReg .x10 = BitVec.ofNat 64 (pos + 2) := by
              rw [getReg_execInstrBr_of_ne s69 _ .x10 (by decide)]
              simp only [s69, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                hBne_reg .x10 (by decide), hx10, o_se12_2, o_ofNat_add]
            refine openReachLe_mono (b1 := 1 + (openPhase2LoadBlock.length + (1 + (1 + (1 + (openPhase2PairCheckBlock.length +
              (1 + (1 + (1 + (6 + (35 * (active.length - (pos + 2)) + 1 + b)))))))))))
              ?_ (by change 1 + (4 + (1 + (1 + (1 + (2 + (1 + (1 + (1 + (6 + _))))))))) ≤ _; omega) (fun e hp => hp)
            apply openReachLe_single (.BGEU .x10 .x22 0x00c0#13) (by decide) odm_58_bgeu (by simp) state hpc rfl
            apply openReachLe_linear openPhase2LoadBlock obm_p2_load (by decide) (by decide) s59 h59_pc hLd_val
            apply openReachLe_single (.BNE .x7 .x0 0x0020#13) (by decide) odm_63_bne (by simp) sLd hLd_pc rfl
            apply openReachLe_single (.ADDI .x13 .x10 1#12) (by decide) odm_64_inc (by simp) sOdd hOdd_pc rfl
            apply openReachLe_single (.BGEU .x13 .x22 0x0018#13) (by decide) odm_65_bgeu (by simp) s65 h65_pc rfl
            apply openReachLe_linear openPhase2PairCheckBlock obm_p2_pairchk (by decide) (by decide) s66 h66_pc hPc_val
            apply openReachLe_single (.BNE .x14 .x15 0x000c#13) (by decide) odm_68_bne (by simp) sPc hPc_pc rfl
            apply openReachLe_single (.ADDI .x10 .x10 2#12) (by decide) odm_69_inc2 (by simp) sBne hBne_pc rfl
            apply openReachLe_single (.JAL .x0 0x000078#21) (by decide) odm_70_jal (by simp) s69 h69_pc rfl
            refine openReachLe_mono (hpush s70 (pos + 2) lowPre capPre 13 (by omega) (by omega) (by omega) (by decide)
              (by rw [hstep_eq] at hlow_bd; exact hlow_bd) (by rw [hstep_eq] at hcap_bd; exact hcap_bd)
              h70_pc
              ((getReg_execInstrBr_of_ne s69 _ .x9 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x9 (by decide)).trans ((hBne_reg .x9 (by decide)).trans hx9)))
              h70_x10
              ((getReg_execInstrBr_of_ne s69 _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x11 (by decide)).trans ((hBne_reg .x11 (by decide)).trans hx11)))
              ((getReg_execInstrBr_of_ne s69 _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x12 (by decide)).trans hBne_x12))
              ((getReg_execInstrBr_of_ne s69 _ .x19 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x19 (by decide)).trans ((hBne_reg .x19 (by decide)).trans hx19)))
              ((getReg_execInstrBr_of_ne s69 _ .x20 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x20 (by decide)).trans ((hBne_reg .x20 (by decide)).trans hx20)))
              ((getReg_execInstrBr_of_ne s69 _ .x21 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x21 (by decide)).trans ((hBne_reg .x21 (by decide)).trans hx21)))
              ((getReg_execInstrBr_of_ne s69 _ .x22 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x22 (by decide)).trans ((hBne_reg .x22 (by decide)).trans hx22)))
              ((getReg_execInstrBr_of_ne s69 _ .x28 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x28 (by decide)).trans ((hBne_reg .x28 (by decide)).trans hx28)))
              ((getReg_execInstrBr_of_ne s69 _ .x29 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x29 (by decide)).trans ((hBne_reg .x29 (by decide)).trans hx29)))
              ((getReg_execInstrBr_of_ne s69 _ .x30 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x30 (by decide)).trans ((hBne_reg .x30 (by decide)).trans hx30)))
              ((getReg_execInstrBr_of_ne s69 _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x31 (by decide)).trans ((hBne_reg .x31 (by decide)).trans hx31)))
              (fun r hr => (o_getReg_jal_x0 s69 _ r).trans
                ((getReg_execInstrBr_of_ne sBne _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))).trans
                  (hBne_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm)))))
              (fun i hi1 hi2 => (h70_mem _).trans (hidx_rem i (by omega) hi2))
              (fun i hi => (h70_mem _).trans (hidx_out i hi))
              (fun h' hh' w hw => (read_digest_congr s70 state _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => h70_mem _)).trans (htrap h' hh' w hw))
              (fun s hs => (read_digest_congr s70 state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => h70_mem _)).trans (hlow s hs))
              (fun s hs => (read_digest_congr s70 state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => h70_mem _)).trans (hcap s hs))
              (fun a _ _ => h70_mem _)
              (by rw [hstep_eq, List.append_assoc, List.singleton_append])
              (by rw [hstep_eq]) (by rw [hstep_eq])) le_rfl ?_
            intro e hp
            have hcy1 : blockCycles openPhase2LoadBlock = 4 := rfl
            have hcy2 : blockCycles openPhase2PairCheckBlock = 2 := rfl
            simpa only [charge_charge, hcy1, hcy2, instructionCycles] using hp
          · -- Even `u` with next element `v ≠ u + 1`: jump to `71` (unpaired)
            have hstep_eq : octopusStep (active.drop pos) =
                (u / 2 :: (octopusStep (active.drop (pos + 1))).1, (u ^^^ 1) :: (octopusStep (active.drop (pos + 1))).2) := by
              rw [hdrop2, octopusStep, List.drop_eq_getElem_cons hnext_exists]
              have hnot : ¬ (u % 2 = 0 ∧ v = u + 1) := fun h' => hpair h'.2
              dsimp only [u, v] at hnot ⊢
              simp only [hnot, ↓reduceIte]
            have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 80) := by
              have hneq : (BitVec.ofNat 64 v != BitVec.ofNat 64 (u + 1)) = true := by
                simp only [bne_iff_ne]; exact o_bv64_ne (by omega) (by omega) hpair
              simp only [sBne, execInstrBr, hPc_x14, hPc_x15, hPc_pc, hneq, ↓reduceIte, setPC_pc]
              rw [show signExtend13 0x000c#13 = BitVec.ofNat 64 12 by decide, o_ofNat_add]
            rw [show 35 * nRem + 1 + b = 1 + (openPhase2LoadBlock.length + (1 + (1 + (1 + (openPhase2PairCheckBlock.length +
              (1 + (18 + (6 + (35 * (active.length - (pos + 1)) + 1 + b))))))))) by
              change 35 * nRem + 1 + b = 1 + (4 + (1 + (1 + (1 + (2 + (1 + (18 + (6 + _)))))))); omega]
            apply openReachLe_single (.BGEU .x10 .x22 0x00c0#13) (by decide) odm_58_bgeu (by simp) state hpc rfl
            apply openReachLe_linear openPhase2LoadBlock obm_p2_load (by decide) (by decide) s59 h59_pc hLd_val
            apply openReachLe_single (.BNE .x7 .x0 0x0020#13) (by decide) odm_63_bne (by simp) sLd hLd_pc rfl
            apply openReachLe_single (.ADDI .x13 .x10 1#12) (by decide) odm_64_inc (by simp) sOdd hOdd_pc rfl
            apply openReachLe_single (.BGEU .x13 .x22 0x0018#13) (by decide) odm_65_bgeu (by simp) s65 h65_pc rfl
            apply openReachLe_linear openPhase2PairCheckBlock obm_p2_pairchk (by decide) (by decide) s66 h66_pc hPc_val
            apply openReachLe_single (.BNE .x14 .x15 0x000c#13) (by decide) odm_68_bne (by simp) sPc hPc_pc rfl
            refine openReachLe_mono (hunpaired sBne 11 le_rfl hstep_eq hBne_pc
              ((hBne_reg .x9 (by decide)).trans hx9) ((hBne_reg .x10 (by decide)).trans hx10)
              ((hBne_reg .x11 (by decide)).trans hx11) hBne_x12
              ((hBne_reg .x19 (by decide)).trans hx19) ((hBne_reg .x20 (by decide)).trans hx20)
              ((hBne_reg .x21 (by decide)).trans hx21) ((hBne_reg .x22 (by decide)).trans hx22)
              ((hBne_reg .x28 (by decide)).trans hx28) ((hBne_reg .x29 (by decide)).trans hx29)
              ((hBne_reg .x30 (by decide)).trans hx30) ((hBne_reg .x31 (by decide)).trans hx31)
              (fun r hr => hBne_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))) hBne_mem) le_rfl ?_
            intro e hp
            have hcy1 : blockCycles openPhase2LoadBlock = 4 := rfl
            have hcy2 : blockCycles openPhase2PairCheckBlock = 2 := rfl
            simpa only [charge_charge, hcy1, hcy2, instructionCycles] using hp
        · -- Even `u`, last element (`pos + 1 = active.length`): jump to `71` (unpaired)
          have hstep_eq : octopusStep (active.drop pos) =
              (u / 2 :: (octopusStep (active.drop (pos + 1))).1, (u ^^^ 1) :: (octopusStep (active.drop (pos + 1))).2) := by
            rw [List.drop_eq_getElem_cons hpos_lt, List.drop_eq_nil_of_le (by omega), octopusStep, octopusStep]
          have h66_pc : s66.pc = BitVec.ofNat 64 (0x1000 + 4 * 80) := by
            have hult : BitVec.ult (BitVec.ofNat 64 (pos + 1)) (BitVec.ofNat 64 active.length) = false := o_ult_of_ge (by omega) (by omega) (by omega)
            have hx22' : s65.getReg .x22 = BitVec.ofNat 64 active.length :=
              (getReg_execInstrBr_of_ne sOdd _ .x22 (by decide)).trans ((hOdd_reg .x22 (by decide)).trans hx22)
            simp only [s66, execInstrBr, h65_x13, hx22', h65_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
            rw [show signExtend13 0x0018#13 = BitVec.ofNat 64 24 by decide, o_ofNat_add]
          refine openReachLe_mono (b1 := 1 + (openPhase2LoadBlock.length + (1 + (1 + (1 + (18 + (6 + (35 * (active.length - (pos + 1)) + 1 + b))))))))
            ?_ (by change 1 + (4 + (1 + (1 + (1 + (18 + (6 + _)))))) ≤ _; omega) (fun e hp => hp)
          apply openReachLe_single (.BGEU .x10 .x22 0x00c0#13) (by decide) odm_58_bgeu (by simp) state hpc rfl
          apply openReachLe_linear openPhase2LoadBlock obm_p2_load (by decide) (by decide) s59 h59_pc hLd_val
          apply openReachLe_single (.BNE .x7 .x0 0x0020#13) (by decide) odm_63_bne (by simp) sLd hLd_pc rfl
          apply openReachLe_single (.ADDI .x13 .x10 1#12) (by decide) odm_64_inc (by simp) sOdd hOdd_pc rfl
          apply openReachLe_single (.BGEU .x13 .x22 0x0018#13) (by decide) odm_65_bgeu (by simp) s65 h65_pc rfl
          refine openReachLe_mono (hunpaired s66 8 (by decide) hstep_eq h66_pc
            ((h66_reg .x9 (by decide)).trans hx9) ((h66_reg .x10 (by decide)).trans hx10)
            ((h66_reg .x11 (by decide)).trans hx11) h66_x12
            ((h66_reg .x19 (by decide)).trans hx19) ((h66_reg .x20 (by decide)).trans hx20)
            ((h66_reg .x21 (by decide)).trans hx21) ((h66_reg .x22 (by decide)).trans hx22)
            ((h66_reg .x28 (by decide)).trans hx28) ((h66_reg .x29 (by decide)).trans hx29)
            ((h66_reg .x30 (by decide)).trans hx30) ((h66_reg .x31 (by decide)).trans hx31)
            (fun r hr => h66_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))) h66_mem) le_rfl ?_
          intro e hp
          have hcy1 : blockCycles openPhase2LoadBlock = 4 := rfl
          simpa only [charge_charge, hcy1, instructionCycles] using hp
      · -- Odd `u`: jump immediately from `63` to `71` (unpaired)
        have hstep_eq : octopusStep (active.drop pos) =
            (u / 2 :: (octopusStep (active.drop (pos + 1))).1, (u ^^^ 1) :: (octopusStep (active.drop (pos + 1))).2) := by
          rw [List.drop_eq_getElem_cons hpos_lt]
          cases htl : active.drop (pos + 1) with
          | nil => dsimp only [u]; simp [octopusStep]
          | cons v rest =>
            have hnot : ¬ (u % 2 = 0 ∧ v = u + 1) := fun h' => hev h'.1
            dsimp only [u] at hnot ⊢
            simp only [octopusStep, hnot, ↓reduceIte]
        have hOdd_pc : sOdd.pc = BitVec.ofNat 64 (0x1000 + 4 * 80) := by
          have hu1 : u % 2 = 1 := by omega
          have hneq : (BitVec.ofNat 64 (u % 2) != 0#64) = true := by rw [hu1]; decide
          simp only [sOdd, execInstrBr, hLd_x7, getReg_x0, hLd_pc, hneq, ↓reduceIte, setPC_pc]
          rw [show signExtend13 0x0020#13 = BitVec.ofNat 64 32 by decide, o_ofNat_add]
        refine openReachLe_mono (b1 := 1 + (openPhase2LoadBlock.length + (1 + (18 + (6 + (35 * (active.length - (pos + 1)) + 1 + b))))))
          ?_ (by change 1 + (4 + (1 + (18 + (6 + _)))) ≤ _; omega) (fun e hp => hp)
        apply openReachLe_single (.BGEU .x10 .x22 0x00c0#13) (by decide) odm_58_bgeu (by simp) state hpc rfl
        apply openReachLe_linear openPhase2LoadBlock obm_p2_load (by decide) (by decide) s59 h59_pc hLd_val
        apply openReachLe_single (.BNE .x7 .x0 0x0020#13) (by decide) odm_63_bne (by simp) sLd hLd_pc rfl
        refine openReachLe_mono (hunpaired sOdd 6 (by decide) hstep_eq hOdd_pc
          ((hOdd_reg .x9 (by decide)).trans hx9) ((hOdd_reg .x10 (by decide)).trans hx10)
          ((hOdd_reg .x11 (by decide)).trans hx11) hOdd_x12
          ((hOdd_reg .x19 (by decide)).trans hx19) ((hOdd_reg .x20 (by decide)).trans hx20)
          ((hOdd_reg .x21 (by decide)).trans hx21) ((hOdd_reg .x22 (by decide)).trans hx22)
          ((hOdd_reg .x28 (by decide)).trans hx28) ((hOdd_reg .x29 (by decide)).trans hx29)
          ((hOdd_reg .x30 (by decide)).trans hx30) ((hOdd_reg .x31 (by decide)).trans hx31)
          (fun r hr => hOdd_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))) hOdd_mem) le_rfl ?_
        intro e hp
        have hcy1 : blockCycles openPhase2LoadBlock = 4 := rfl
        simpa only [charge_charge, hcy1, instructionCycles] using hp


/-! ### Phase 2 Height Hook (`222..229 -> 63`, `≤ 6` steps/cycles) -/

private theorem open_h_hook_step {b : Nat} (h1 mlVal : Nat)
    (hh1 : h1 ≤ CAP_START) (hmlVal : mlVal < LENGTH)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 222))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 h1)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 mlVal)
    {P : Execution → Prop}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 63) →
      (h1 = 1 → s'.getReg .x8 = BitVec.ofNat 64 mlVal) →
      (h1 ≠ 1 → s'.getReg .x8 = state.getReg .x8) →
      (h1 = 12 → s'.getReg .x17 = BitVec.ofNat 64 mlVal) →
      (h1 ≠ 12 → s'.getReg .x17 = state.getReg .x17) →
      (∀ r, r ∉ [.x6, .x8, .x17] → s'.getReg r = state.getReg r) →
      (∀ a, s'.getMem a = state.getMem a) →
      OpenReachLe b s' (fun e => ∀ cy, cy ≤ 6 → P (e.charge cy 0))) :
    OpenReachLe (6 + b) state P := by
  have hC := o_cap_eq; have hL := o_len_eq
  let s1 := execInstrBr state (.ADDI .x6 .x0 0x1#12)
  let s2 := execInstrBr s1 (.BNE .x20 .x6 0xc#13)
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 223) := by
    simp only [s1, execInstrBr, setPC_pc, hpc, pc_add_4]
  have hs1_x6 : s1.getReg .x6 = 1#64 := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0,
      reduceCtorEq, ↓reduceIte, o_se12_1, BitVec.zero_add]
  have hs1_reg : ∀ r, r ≠ .x6 → s1.getReg r = state.getReg r := fun r hr =>
    getReg_execInstrBr_of_ne state _ r (by simpa [instrDestReg] using hr.symm)
  have hs1_mem : ∀ a, s1.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
  have hs2_reg : ∀ r, r ≠ .x6 → s2.getReg r = state.getReg r := fun r hr =>
    (getReg_execInstrBr_of_ne s1 _ r (by simp [instrDestReg])).trans (hs1_reg r hr)
  have hs2_mem : ∀ a, s2.getMem a = state.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write s1 _ a rfl).trans (hs1_mem a)
  by_cases hh1_eq : h1 = 1
  · have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 224) := by
      have heq : s1.getReg .x20 = s1.getReg .x6 := by rw [hs1_reg .x20 (by decide), hx20, hs1_x6, hh1_eq]
      simp only [s2, execInstrBr, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, hs1_pc, pc_add_4]
    let s3 := execInstrBr s2 (.ADDI .x8 .x29 0x0#12)
    let s4 := execInstrBr s3 (.JAL .x0 0x1ffd78#21)
    have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 225) := by
      simp only [s3, execInstrBr, setPC_pc, hs2_pc, pc_add_4]
    have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 63) := by
      simp only [s4, execInstrBr, setPC_pc, hs3_pc]; rw [o_se21_neg 648 (by decide) (by decide), show (0x1000 + 4 * 225 : Nat) = (0x1000 + 4 * 63) + 648 by decide, o_add_neg _ 648 (by decide)]
    have hs4_x8 : s4.getReg .x8 = BitVec.ofNat 64 mlVal := by
      rw [o_getReg_jal_x0]
      simp only [s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hs2_reg .x29 (by decide), hx29, o_se12_0, o_bv64_add_zero]
    have hs4_reg : ∀ r, r ∉ [.x6, .x8, .x17] → s4.getReg r = state.getReg r := fun r hr => by
      have h6 : r ≠ .x6 := fun h => hr (by simp [h])
      have h8 : r ≠ .x8 := fun h => hr (by simp [h])
      exact (o_getReg_jal_x0 s3 _ r).trans ((getReg_execInstrBr_of_ne s2 _ r (by simpa [instrDestReg] using h8.symm)).trans (hs2_reg r h6))
    have hs4_x17 : s4.getReg .x17 = state.getReg .x17 :=
      (o_getReg_jal_x0 s3 _ .x17).trans ((getReg_execInstrBr_of_ne s2 _ .x17 (by decide)).trans (hs2_reg .x17 (by decide)))
    have hs4_mem : ∀ a, s4.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s3 _ a rfl).trans ((getMem_execInstrBr_of_no_write s2 _ a rfl).trans (hs2_mem a))
    refine openReachLe_mono (b1 := 1 + (1 + (1 + (1 + b)))) ?_ (by omega) (fun e hp => hp)
    apply openReachLe_single (.ADDI .x6 .x0 0x1#12) (by decide) od_222 (by simp) state hpc rfl
    apply openReachLe_single (.BNE .x20 .x6 0xc#13) (by decide) od_223 (by simp) s1 hs1_pc rfl
    apply openReachLe_single (.ADDI .x8 .x29 0x0#12) (by decide) od_224 (by simp) s2 hs2_pc rfl
    apply openReachLe_single (.JAL .x0 0x1ffd78#21) (by decide) od_225 (by simp) s3 hs3_pc rfl
    refine openReachLe_mono (hcont s4 hs4_pc (fun _ => hs4_x8) (fun h => absurd hh1_eq h)
      (fun h => by omega) (fun _ => hs4_x17) hs4_reg hs4_mem) le_rfl ?_
    intro e hp
    simpa only [charge_charge, instructionCycles] using hp 4 (by decide)
  · have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 226) := by
      have hne : s1.getReg .x20 ≠ s1.getReg .x6 := by
        rw [hs1_reg .x20 (by decide), hx20, hs1_x6]
        exact o_bv64_ne (by omega) (by decide) hh1_eq
      have hne' : (s1.getReg .x20 != s1.getReg .x6) = true := bne_iff_ne.mpr hne
      simp only [s2, execInstrBr, hne', ↓reduceIte, setPC_pc, hs1_pc]
      rw [show signExtend13 0xc#13 = BitVec.ofNat 64 12 by decide, o_ofNat_add]
    let s3 := execInstrBr s2 (.ADDI .x6 .x0 0xc#12)
    let s4 := execInstrBr s3 (.BNE .x20 .x6 0x1d70#13)
    have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 227) := by
      simp only [s3, execInstrBr, setPC_pc, hs2_pc, pc_add_4]
    have hs3_x6 : s3.getReg .x6 = 12#64 := by
      simp only [s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0,
        reduceCtorEq, ↓reduceIte, show signExtend12 0xc#12 = 12#64 by decide, BitVec.zero_add]
    have hs3_reg : ∀ r, r ≠ .x6 → s3.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne s2 _ r (by simpa [instrDestReg] using hr.symm)).trans (hs2_reg r hr)
    have hs3_mem : ∀ a, s3.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s2 _ a rfl).trans (hs2_mem a)
    have hs4_reg : ∀ r, r ≠ .x6 → s4.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne s3 _ r (by simp [instrDestReg])).trans (hs3_reg r hr)
    have hs4_mem : ∀ a, s4.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s3 _ a rfl).trans (hs3_mem a)
    by_cases hh1_12 : h1 = 12
    · have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 228) := by
        have heq : s3.getReg .x20 = s3.getReg .x6 := by rw [hs3_reg .x20 (by decide), hx20, hs3_x6, hh1_12]
        simp only [s4, execInstrBr, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, hs3_pc, pc_add_4]
      let s5 := execInstrBr s4 (.ADDI .x17 .x29 0x0#12)
      let s6 := execInstrBr s5 (.JAL .x0 0x1ffd68#21)
      have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 229) := by
        simp only [s5, execInstrBr, setPC_pc, hs4_pc, pc_add_4]
      have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 63) := by
        simp only [s6, execInstrBr, setPC_pc, hs5_pc]; rw [o_se21_neg 664 (by decide) (by decide), show (0x1000 + 4 * 229 : Nat) = (0x1000 + 4 * 63) + 664 by decide, o_add_neg _ 664 (by decide)]
      have hs6_x17 : s6.getReg .x17 = BitVec.ofNat 64 mlVal := by
        rw [o_getReg_jal_x0]
        simp only [s5, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hs4_reg .x29 (by decide), hx29, o_se12_0, o_bv64_add_zero]
      have hs6_x8 : s6.getReg .x8 = state.getReg .x8 :=
        (o_getReg_jal_x0 s5 _ .x8).trans ((getReg_execInstrBr_of_ne s4 _ .x8 (by decide)).trans (hs4_reg .x8 (by decide)))
      have hs6_reg : ∀ r, r ∉ [.x6, .x8, .x17] → s6.getReg r = state.getReg r := fun r hr => by
        have h6 : r ≠ .x6 := fun h => hr (by simp [h])
        have h17 : r ≠ .x17 := fun h => hr (by simp [h])
        exact (o_getReg_jal_x0 s5 _ r).trans ((getReg_execInstrBr_of_ne s4 _ r (by simpa [instrDestReg] using h17.symm)).trans (hs4_reg r h6))
      have hs6_mem : ∀ a, s6.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write s5 _ a rfl).trans ((getMem_execInstrBr_of_no_write s4 _ a rfl).trans (hs4_mem a))
      refine openReachLe_mono (b1 := 1 + (1 + (1 + (1 + (1 + (1 + b)))))) ?_ (by omega) (fun e hp => hp)
      apply openReachLe_single (.ADDI .x6 .x0 0x1#12) (by decide) od_222 (by simp) state hpc rfl
      apply openReachLe_single (.BNE .x20 .x6 0xc#13) (by decide) od_223 (by simp) s1 hs1_pc rfl
      apply openReachLe_single (.ADDI .x6 .x0 0xc#12) (by decide) od_226 (by simp) s2 hs2_pc rfl
      apply openReachLe_single (.BNE .x20 .x6 0x1d70#13) (by decide) od_227 (by simp) s3 hs3_pc rfl
      apply openReachLe_single (.ADDI .x17 .x29 0x0#12) (by decide) od_228 (by simp) s4 hs4_pc rfl
      apply openReachLe_single (.JAL .x0 0x1ffd68#21) (by decide) od_229 (by simp) s5 hs5_pc rfl
      refine openReachLe_mono (hcont s6 hs6_pc (fun h => absurd h hh1_eq) (fun _ => hs6_x8)
        (fun _ => hs6_x17) (fun h => absurd hh1_12 h) hs6_reg hs6_mem) le_rfl ?_
      intro e hp
      simpa only [charge_charge, instructionCycles] using hp 6 (by decide)
    · have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 63) := by
        have hne : s3.getReg .x20 ≠ s3.getReg .x6 := by
          rw [hs3_reg .x20 (by decide), hx20, hs3_x6]
          exact o_bv64_ne (by omega) (by decide) hh1_12
        have hne' : (s3.getReg .x20 != s3.getReg .x6) = true := bne_iff_ne.mpr hne
        simp only [s4, execInstrBr, hne', ↓reduceIte, setPC_pc, hs3_pc]
        rw [o_se13_neg 656 (by decide) (by decide), show (0x1000 + 4 * 227 : Nat) = (0x1000 + 4 * 63) + 656 by decide, o_add_neg _ 656 (by decide)]
      refine openReachLe_mono (b1 := 1 + (1 + (1 + (1 + b)))) ?_ (by omega) (fun e hp => hp)
      apply openReachLe_single (.ADDI .x6 .x0 0x1#12) (by decide) od_222 (by simp) state hpc rfl
      apply openReachLe_single (.BNE .x20 .x6 0xc#13) (by decide) od_223 (by simp) s1 hs1_pc rfl
      apply openReachLe_single (.ADDI .x6 .x0 0xc#12) (by decide) od_226 (by simp) s2 hs2_pc rfl
      apply openReachLe_single (.BNE .x20 .x6 0x1d70#13) (by decide) od_227 (by simp) s3 hs3_pc rfl
      refine openReachLe_mono (hcont s4 hs4_pc (fun h => absurd h hh1_eq) (fun _ => hs4_reg .x8 (by decide))
        (fun h => absurd h hh1_12) (fun _ => hs4_reg .x17 (by decide))
        (fun r hr => hs4_reg r (fun h => hr (by simp [h]))) hs4_mem) le_rfl ?_
      intro e hp
      simpa only [charge_charge, instructionCycles] using hp 4 (by decide)

/-! ### Phase 2 Binary Outer Loop (`63..118 + 222..229 -> 230`, `h = 0..15`) -/

private def openPhase2CostBin (active0 : List Nat) (h rem : Nat) : Nat :=
  (List.range rem).foldl (fun acc d => acc + 35 * (activeAt active0 (h + d)).length + 15) 0

private theorem openPhase2CostBin_succ (active0 : List Nat) (h rem : Nat) :
    openPhase2CostBin active0 h (rem + 1) =
      35 * (activeAt active0 h).length + 15 + openPhase2CostBin active0 (h + 1) rem := by
  have hgen : ∀ (n init h : Nat),
      (List.range n).foldl (fun acc d => acc + 35 * (activeAt active0 (h + d)).length + 15) init =
        init + (List.range n).foldl (fun acc d => acc + 35 * (activeAt active0 (h + d)).length + 15) 0 := by
    intro n
    induction n with
    | zero => intro init h; simp
    | succ n ih =>
      intro init h
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih init h]; omega
  unfold openPhase2CostBin
  rw [List.range_succ_eq_map, List.foldl_cons]
  simp only [Nat.zero_add, Nat.add_zero]
  rw [List.foldl_map]
  have h1 : (List.range rem).foldl (fun acc d => acc + 35 * (activeAt active0 (h + d.succ)).length + 15)
      (35 * (activeAt active0 h).length + 15) =
      (List.range rem).foldl (fun acc d => acc + 35 * (activeAt active0 ((h + 1) + d)).length + 15)
      (35 * (activeAt active0 h).length + 15) := by
    congr 1; funext acc d; rw [show h + d.succ = (h + 1) + d by omega]
  rw [h1, hgen rem _ (h + 1)]

private theorem openPhase2CostBin_universal_bound {active0 : List Nat}
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH) :
    openPhase2CostBin active0 0 CAP_START ≤ 35 * (2 * LENGTH) + 15 * CAP_START := by
  have hgen : ∀ (h rem : Nat), h + rem ≤ DEPTH →
      openPhase2CostBin active0 h rem ≤
        35 * (∑ d ∈ Finset.range rem, 2 ^ (DEPTH - (h + d))) + 15 * rem := by
    intro h rem
    induction rem generalizing h with
    | zero => intro _; simp [openPhase2CostBin]
    | succ rem ih =>
      intro hle
      rw [openPhase2CostBin_succ]
      have hact : (activeAt active0 h).length ≤ 2 ^ (DEPTH - h) :=
        activeAt_length_le_pow hsort hlt h (by omega)
      have hih := ih (h + 1) (by omega)
      have hsum : ∑ d ∈ Finset.range (rem + 1), 2 ^ (DEPTH - (h + d)) =
          2 ^ (DEPTH - h) + ∑ d ∈ Finset.range rem, 2 ^ (DEPTH - ((h + 1) + d)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero]
        rw [Nat.add_comm]
        congr 1; apply Finset.sum_congr rfl; intro d _; congr 2; omega
      rw [hsum]; omega
  have h1 := hgen 0 CAP_START (by decide)
  have hsum_val : ∑ d ∈ Finset.range CAP_START, 2 ^ (DEPTH - (0 + d)) ≤ 2 * LENGTH := by decide
  omega

private theorem openPhase2CostBin_batch_bound {active0 : List Nat}
    (hcard : active0.length = BATCH) :
    openPhase2CostBin active0 0 CAP_START ≤ 35 * (CAP_START * BATCH) + 15 * CAP_START := by
  have hgen : ∀ (h rem : Nat),
      openPhase2CostBin active0 h rem ≤ 35 * (rem * BATCH) + 15 * rem := by
    intro h rem
    induction rem generalizing h with
    | zero => simp [openPhase2CostBin]
    | succ rem ih =>
      rw [openPhase2CostBin_succ]
      have hact : (activeAt active0 h).length ≤ BATCH := by
        rw [← hcard]; exact activeAt_length_le active0 h
      have hih := ih (h + 1)
      have hm : (rem + 1) * BATCH = BATCH + rem * BATCH := by rw [Nat.succ_mul, Nat.add_comm]
      rw [hm]; omega
  exact hgen 0 CAP_START

private theorem binPrefix_len_1 (binTree : Nat → Nat → Digest) (active0 : List Nat) :
    ((List.range 1).flatMap fun d => (sibsAt active0 d).map (binTree d)).length = mLow0 active0 := by
  simp [mLow0]

private theorem binPrefix_len_12 (binTree : Nat → Nat → Digest) (active0 : List Nat) :
    ((List.range 12).flatMap fun d => (sibsAt active0 d).map (binTree d)).length =
      mLow0 active0 + mLow5 active0 := by
  simp only [mLow0, mLow5, List.length_flatMap, List.length_map]
  rw [show List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] by decide,
      Finset.sum_Ico_eq_sum_range]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      show (12 - 1 : Nat) = 11 by decide, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd]
  omega

private theorem binPrefix_len_le_mLow (binTree : Nat → Nat → Digest) (active0 : List Nat)
    (h : Nat) (hh : h ≤ CAP_START) :
    ((List.range h).flatMap fun d => (sibsAt active0 d).map (binTree d)).length +
      (if h < CAP_START then (sibsAt active0 h).length else 0) ≤ mLow active0 := by
  have hC := o_cap_eq
  have h1 : ∀ n ≤ CAP_START, ((List.range n).flatMap fun d => (sibsAt active0 d).map (binTree d)).length ≤ mLow active0 := by
    intro n hn
    have hsplit : (List.range CAP_START).flatMap (fun d => (sibsAt active0 d).map (binTree d)) =
        (List.range n).flatMap (fun d => (sibsAt active0 d).map (binTree d)) ++
        (List.range (CAP_START - n)).flatMap (fun d => (sibsAt active0 (n + d)).map (binTree (n + d))) := by
      have hgen : ∀ (f : Nat → List Digest) (a b : Nat),
          (List.range (a + b)).flatMap f =
            (List.range a).flatMap f ++ (List.range b).flatMap (fun d => f (a + d)) := by
        intro f a b; induction b with
        | zero => simp
        | succ b ih =>
          rw [← Nat.add_assoc, List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
              List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      have h' := hgen (fun d => (sibsAt active0 d).map (binTree d)) n (CAP_START - n)
      rwa [show n + (CAP_START - n) = CAP_START by omega] at h'
    have hcap_low : ((List.range CAP_START).flatMap fun d => (sibsAt active0 d).map (binTree d)).length ≤ mLow active0 := by
      have hcl : ((List.range CAP_START).flatMap fun d => (sibsAt active0 d).map (binTree d)).length +
          ((sibs4At active0 0).map fun _ => (0 : Digest)).length = mLow active0 := by
        simpa only [collectSiblings, List.length_append] using collectSiblings_low_length binTree (fun _ _ => 0) active0
      omega
    have hlen := congrArg List.length hsplit
    rw [List.length_append] at hlen; omega
  split_ifs with hlt
  · have hsucc := h1 (h + 1) (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, List.length_map] at hsucc
    exact hsucc
  · simpa using h1 h hh

private theorem open_phase2_outer_loop (binTree capTree : Nat → Nat → Digest)
    (active0 : List Nat) (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (saltBytes : List Byte) (hsalt_len : saltBytes.length = 14 * active0.length)
    (salt5 : List Nat) (hsalt5_lt : ∀ v ∈ salt5, v < 32) (hsalt5_len : salt5.length = active0.length)
    (hrem : Nat) (h : Nat) (hsum : h + hrem = CAP_START)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 63))
    (hx8 : 1 ≤ h → state.getReg .x8 = BitVec.ofNat 64 (mLow0 active0))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE)
    (hx17 : 12 ≤ h → state.getReg .x17 = BitVec.ofNat 64 (mLow0 active0 + mLow5 active0))
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 h)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - h)))
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 (activeAt active0 h).length)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + saltBytes.length))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 active0.length)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * ((List.range h).flatMap fun d => (sibsAt active0 d).map (binTree d)).length))
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 ((List.range h).flatMap fun d => (sibsAt active0 d).map (binTree d)).length)
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 OPEN_SCRATCH_CAP)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 0)
    (hidx : ∀ i (hi : i < (activeAt active0 h).length),
      state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (activeAt active0 h)[i])
    (htrap_bin : ∀ h' < CAP_START, ∀ u < 2 ^ (DEPTH - h'),
      readBuffer state (OPEN_TRAP_BASE + 32 * heapSlot h' u) 32 = binTree h' u)
    (htrap_cap : ∀ l' < 4, ∀ u < 2 ^ (8 - 2 * l'),
      readBuffer state (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l') u) 32 = capTree l' u)
    (hlow : ∀ s (hs : s < ((List.range h).flatMap fun d => (sibsAt active0 d).map (binTree d)).length),
      readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = ((List.range h).flatMap fun d => (sibsAt active0 d).map (binTree d))[s])
    (hsalt : ∀ j (hj : j < saltBytes.length),
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = saltBytes[j])
    (h5salt : ∀ i (hi : i < salt5.length),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 salt5[i]) :
    let lowSibs := (collectSiblings binTree capTree active0).1
    let capSibs := (collectSiblings binTree capTree active0).2
    let tailSteps := 9226 + (182 * lowSibs.length + 2 +
      codecSteps active0.length (mLow0 active0) (mLow5 active0) (mLow6 active0) capSibs.length)
    let tailCy := 9226 + (182 * lowSibs.length + 2 +
      codecCycles active0.length (mLow0 active0) (mLow5 active0) (mLow6 active0) capSibs.length)
    OpenReachLe (openPhase2CostBin active0 h hrem + 2 + tailSteps) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧
      e.cycles ≤ openPhase2CostBin active0 h hrem + 2 + tailCy ∧
      (e.state.getReg .x11).toNat = (codecFull (mLow0 active0) (mLow5 active0) saltBytes salt5 lowSibs capSibs).length ∧
      (∀ j (hj : j < (codecFull (mLow0 active0) (mLow5 active0) saltBytes salt5 lowSibs capSibs).length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
          (codecFull (mLow0 active0) (mLow5 active0) saltBytes salt5 lowSibs capSibs)[j])) := by
  dsimp only
  have hM := o_mem_eq; have hL := o_len_eq; have hD := o_depth_eq; have hC := o_cap_eq
  obtain ⟨hml_lt, hmh_lt, _⟩ := octopus_universal_bounds hsort hlt
  have hk_le : active0.length ≤ LENGTH := by
    have := pairwise_lt_length_le hsort hlt; simpa [DEPTH, LENGTH] using this
  let lowSibs := (collectSiblings binTree capTree active0).1
  let capSibs := (collectSiblings binTree capTree active0).2
  let tailSteps := 9226 + (182 * lowSibs.length + 2 +
    codecSteps active0.length (mLow0 active0) (mLow5 active0) (mLow6 active0) capSibs.length)
  induction hrem generalizing h state with
  | zero =>
    have hh_eq : h = CAP_START := by omega
    subst hh_eq
    let s1 := execInstrBr state (.ADDI .x6 .x0 0x010#12)
    let s2 := execInstrBr s1 (.BGEU .x20 .x6 0x0298#13)
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 64) := by
      simp only [s1, execInstrBr, setPC_pc, hpc, pc_add_4]
    have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 CAP_START := by
      simp only [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0,
        reduceCtorEq, ↓reduceIte, show signExtend12 0x010#12 = BitVec.ofNat 64 CAP_START by decide, BitVec.zero_add]
    have hs1_reg : ∀ r, r ≠ .x6 → s1.getReg r = state.getReg r := fun r hr =>
      getReg_execInstrBr_of_ne state _ r (by simpa [instrDestReg] using hr.symm)
    have hs1_mem : ∀ a, s1.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 230) := by
      have hge : BitVec.ult (BitVec.ofNat 64 CAP_START) (BitVec.ofNat 64 CAP_START) = false :=
        o_ult_of_ge (by omega) (by omega) le_rfl
      simp only [s2, execInstrBr, hs1_reg .x20 (by decide), hx20, hs1_x6, hge, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc, hs1_pc]
      rw [show signExtend13 0x0298#13 = BitVec.ofNat 64 664 by decide, o_ofNat_add]
    have hs2_reg : ∀ r, r ≠ .x6 → s2.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne s1 _ r (by simp [instrDestReg])).trans (hs1_reg r hr)
    have hs2_mem : ∀ a, s2.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s1 _ a rfl).trans (hs1_mem a)
    rw [show openPhase2CostBin active0 CAP_START 0 + 2 + tailSteps = 1 + (1 + tailSteps) by simp [openPhase2CostBin]; omega]
    apply openReachLe_single (.ADDI .x6 .x0 0x010#12) (by decide) odm_54_x6 (by simp) state hpc rfl
    apply openReachLe_single (.BGEU .x20 .x6 0x0298#13) (by decide) odm_55_bgeu (by simp) s1 hs1_pc rfl
    refine openReachLe_mono
      (open_cap4_phase binTree capTree active0 hsort hlt saltBytes hsalt_len salt5 hsalt5_lt hsalt5_len
        s2 hs2_pc
        ((hs2_reg .x8 (by decide)).trans (hx8 (by omega)))
        ((hs2_reg .x9 (by decide)).trans hx9)
        ((hs2_reg .x17 (by decide)).trans (hx17 (by omega)))
        ((hs2_reg .x19 (by decide)).trans hx19)
        (by rw [hs2_reg .x21 (by decide), hx21]; rfl)
        ((hs2_reg .x22 (by decide)).trans hx22)
        ((hs2_reg .x23 (by decide)).trans hx23)
        ((hs2_reg .x25 (by decide)).trans hx25)
        ((hs2_reg .x26 (by decide)).trans hx26)
        ((hs2_reg .x27 (by decide)).trans hx27)
        ((hs2_reg .x28 (by decide)).trans hx28)
        ((hs2_reg .x29 (by decide)).trans hx29)
        ((hs2_reg .x30 (by decide)).trans hx30)
        ((hs2_reg .x31 (by decide)).trans hx31)
        (fun i hi => (hs2_mem _).trans (hidx i hi))
        (fun l' hl' u hu => (read_digest_congr s2 state _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => hs2_mem _)).trans (htrap_cap l' hl' u hu))
        (fun s hs => (read_digest_congr s2 state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hs2_mem _)).trans (hlow s hs))
        (fun j hj => (o_getByte_of_getMem_eq s2 state _ (hs2_mem _)).trans (hsalt j hj))
        (fun i hi => (o_getByte_of_getMem_eq s2 state _ (hs2_mem _)).trans (h5salt i hi)))
      le_rfl ?_
    intro e ⟨h1, h2, h3, h4, h5⟩
    simp only [openPhase2CostBin, List.range_zero, List.foldl_nil, instructionCycles, Execution.charge, Nat.zero_add]
    exact ⟨h1, h2, by omega, h4, h5⟩
  | succ hrem' ih =>
    have hh_lt : h < CAP_START := by omega
    have hact_len : (activeAt active0 h).length ≤ LENGTH := (activeAt_length_le active0 h).trans hk_le
    have hact_lt : ∀ u ∈ activeAt active0 h, u < 2 ^ (DEPTH - h) := activeAt_lt hlt h (by omega)
    have hlow_bd : ((List.range h).flatMap fun d => (sibsAt active0 d).map (binTree d)).length +
        (if h < CAP_START then (octopusStep ((activeAt active0 h).drop 0)).2.length else 0) < LENGTH := by
      have hle := binPrefix_len_le_mLow binTree active0 h (by omega)
      simp only [List.drop_zero] at ⊢
      change ((List.range h).flatMap fun d => (sibsAt active0 d).map (binTree d)).length +
        (if h < CAP_START then (sibsAt active0 h).length else 0) < LENGTH
      omega
    have hlow_step : ((List.range h).flatMap fun d => (sibsAt active0 d).map (binTree d)) ++
        (sibsAt active0 h).map (binTree h) =
        (List.range (h + 1)).flatMap fun d => (sibsAt active0 d).map (binTree d) := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    let s1 := execInstrBr state (.ADDI .x6 .x0 0x010#12)
    let s2 := execInstrBr s1 (.BGEU .x20 .x6 0x0298#13)
    let sSt := openPhase2LevelStartBlock.foldl execInstrBr s2
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 64) := by
      simp only [s1, execInstrBr, setPC_pc, hpc, pc_add_4]
    have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 CAP_START := by
      simp only [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0,
        reduceCtorEq, ↓reduceIte, show signExtend12 0x010#12 = BitVec.ofNat 64 CAP_START by decide, BitVec.zero_add]
    have hs1_reg : ∀ r, r ≠ .x6 → s1.getReg r = state.getReg r := fun r hr =>
      getReg_execInstrBr_of_ne state _ r (by simpa [instrDestReg] using hr.symm)
    have hs1_mem : ∀ a, s1.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 65) := by
      have hult : BitVec.ult (BitVec.ofNat 64 h) (BitVec.ofNat 64 CAP_START) = true := o_ult_of_lt (by omega) (by omega) hh_lt
      simp only [s2, execInstrBr, hs1_reg .x20 (by decide), hx20, hs1_x6, hult, not_true_eq_false, ↓reduceIte, setPC_pc, hs1_pc, pc_add_4]
    have hs2_reg : ∀ r, r ≠ .x6 → s2.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne s1 _ r (by simp [instrDestReg])).trans (hs1_reg r hr)
    have hs2_mem : ∀ a, s2.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s1 _ a rfl).trans (hs1_mem a)
    have hSt_pc : sSt.pc = BitVec.ofNat 64 (0x1000 + 4 * 67) := by
      rw [pc_foldl_linear openPhase2LevelStartBlock s2 (by decide), hs2_pc, ← BitVec.ofNat_add]; rfl
    have hSt_mem : ∀ a, sSt.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase2LevelStartBlock s2 a (by decide) (by simp)).trans (hs2_mem a)
    have hSt_reg : ∀ r, r ∉ [.x6, .x10, .x11] → sSt.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openPhase2LevelStartBlock s2 r
        (reg_not_in_block openPhase2LevelStartBlock [.x10, .x11] (by decide) r (fun hm => hr (by simp [hm])))).trans
        (hs2_reg r (fun hm => hr (by simp [hm])))
    have hSt_x10 : sSt.getReg .x10 = BitVec.ofNat 64 0 := by
      simp only [sSt, openPhase2LevelStartBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hSt_x11 : sSt.getReg .x11 = BitVec.ofNat 64 0 := by
      simp only [sSt, openPhase2LevelStartBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hst_eq : openPhase2CostBin active0 h (hrem' + 1) + 2 + tailSteps =
        1 + (1 + (openPhase2LevelStartBlock.length + ((35 * ((activeAt active0 h).length - 0) + 1) +
        (openPhase2LevelEndBlock.length + (1 + (6 + (openPhase2CostBin active0 (h + 1) hrem' + 2 + tailSteps))))))) := by
      have hl1 : openPhase2LevelStartBlock.length = 2 := rfl
      have hl2 : openPhase2LevelEndBlock.length = 3 := rfl
      rw [openPhase2CostBin_succ, hl1, hl2]; omega
    rw [hst_eq]
    apply openReachLe_single (.ADDI .x6 .x0 0x010#12) (by decide) odm_54_x6 (by simp) state hpc rfl
    apply openReachLe_single (.BGEU .x20 .x6 0x0298#13) (by decide) odm_55_bgeu (by simp) s1 hs1_pc rfl
    apply openReachLe_linear openPhase2LevelStartBlock obm_p2_lvl_start (by decide) (by decide) s2 hs2_pc
      (fun i hi => by simp only [openPhase2LevelStartBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply open_phase2_inner_scan binTree h hh_lt (activeAt active0 h) hact_lt hact_len 0 0 (Nat.zero_le _) le_rfl
      ((List.range h).flatMap fun d => (sibsAt active0 d).map (binTree d)) []
      hlow_bd (by simp [hh_lt]) [] rfl sSt hSt_pc
      ((hSt_reg .x9 (by decide)).trans hx9) hSt_x10 hSt_x11
      ((hSt_reg .x19 (by decide)).trans hx19) ((hSt_reg .x20 (by decide)).trans hx20)
      ((hSt_reg .x21 (by decide)).trans hx21) ((hSt_reg .x22 (by decide)).trans hx22)
      ((hSt_reg .x28 (by decide)).trans hx28) ((hSt_reg .x29 (by decide)).trans hx29)
      (by simpa using (hSt_reg .x30 (by decide)).trans hx30)
      (by simpa using (hSt_reg .x31 (by decide)).trans hx31)
      (fun i _ hi => (hSt_mem _).trans (hidx i hi))
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (fun h' hh' u hu => (read_digest_congr sSt state _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => hSt_mem _)).trans (htrap_bin h' hh' u hu))
      (fun s hs => (read_digest_congr sSt state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hSt_mem _)).trans (hlow s hs))
      (fun _ hs => absurd hs (Nat.not_lt_zero _))
    intro sMid; dsimp only; intro hMid_pc hMid_9 hMid_11 hMid_19 hMid_20 hMid_21 hMid_28 hMid_29 hMid_30 hMid_31 hMid_reg
      hMid_idx hMid_trap hMid_low _hMid_cap hMid_mem
    simp only [List.drop_zero, List.nil_append] at hMid_11 hMid_idx
    simp only [List.drop_zero, hh_lt, ↓reduceIte] at hMid_28 hMid_29 hMid_30 hMid_31 hMid_low
    change sMid.getReg .x11 = BitVec.ofNat 64 (activeAt active0 (h + 1)).length at hMid_11
    change ∀ i (hi : i < (activeAt active0 (h + 1)).length),
      sMid.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (activeAt active0 (h + 1))[i] at hMid_idx
    change sMid.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * (((List.range h).flatMap fun d => (sibsAt active0 d).map (binTree d)) ++ (sibsAt active0 h).map (binTree h)).length) at hMid_28
    change sMid.getReg .x29 = BitVec.ofNat 64 (((List.range h).flatMap fun d => (sibsAt active0 d).map (binTree d)) ++ (sibsAt active0 h).map (binTree h)).length at hMid_29
    change ∀ s (hs : s < (((List.range h).flatMap fun d => (sibsAt active0 d).map (binTree d)) ++ (sibsAt active0 h).map (binTree h)).length),
      readBuffer sMid (OPEN_SCRATCH_LOW + 32 * s) 32 = (((List.range h).flatMap fun d => (sibsAt active0 d).map (binTree d)) ++ (sibsAt active0 h).map (binTree h))[s] at hMid_low
    rw [hlow_step] at hMid_28 hMid_29
    let sEn := openPhase2LevelEndBlock.foldl execInstrBr sMid
    let sJ := execInstrBr sEn (.JAL .x0 0x0001a0#21)
    have hEn_pc : sEn.pc = BitVec.ofNat 64 (0x1000 + 4 * 118) := by
      rw [pc_foldl_linear openPhase2LevelEndBlock sMid (by decide), hMid_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 222) := by
      simp only [sJ, execInstrBr, setPC_pc, hEn_pc]
      rw [show signExtend21 0x0001a0#21 = BitVec.ofNat 64 416 by decide, o_ofNat_add]
    have hJ_mem : ∀ a, sJ.getMem a = sMid.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sEn _ a rfl).trans
        (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase2LevelEndBlock sMid a (by decide) (by simp))
    have hJ_reg : ∀ r, r ∉ [.x20, .x21, .x22] → sJ.getReg r = sMid.getReg r := fun r hr =>
      (o_getReg_jal_x0 sEn _ r).trans
        (foldl_execInstrBr_getReg_preserved openPhase2LevelEndBlock sMid r
          (reg_not_in_block openPhase2LevelEndBlock [.x20, .x21, .x22] (by decide) r hr))
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (h + 1) := by
      rw [o_getReg_jal_x0]
      simp only [sEn, openPhase2LevelEndBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hMid_20, o_se12_1, o_ofNat_add]
    have hJ_x21 : sJ.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - (h + 1))) := by
      rw [o_getReg_jal_x0]
      have hpow_bd : 2 ^ (DEPTH - h) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
      simp only [sEn, openPhase2LevelEndBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hMid_21, o_sh1, o_ofNat_shr _ 1 hpow_bd]
      have hdiv : 2 ^ (DEPTH - h) / 2 ^ 1 = 2 ^ (DEPTH - (h + 1)) := by
        have heq : DEPTH - h = (DEPTH - (h + 1)) + 1 := by omega
        rw [heq, Nat.pow_succ]; omega
      rw [hdiv]
    have hJ_x22 : sJ.getReg .x22 = BitVec.ofNat 64 (activeAt active0 (h + 1)).length := by
      rw [o_getReg_jal_x0]
      simp only [sEn, openPhase2LevelEndBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hMid_11, o_se12_0, o_bv64_add_zero]
    have hml_next_lt : ((List.range (h + 1)).flatMap fun d => (sibsAt active0 d).map (binTree d)).length < LENGTH := by
      have hle := binPrefix_len_le_mLow binTree active0 (h + 1) (by omega)
      omega
    apply openReachLe_linear openPhase2LevelEndBlock obm_p2_lvl_end (by decide) (by decide) sMid hMid_pc
      (fun i hi => by simp only [openPhase2LevelEndBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply openReachLe_single (.JAL .x0 0x0001a0#21) (by decide) odm_118_jal (by simp) sEn hEn_pc rfl
    apply open_h_hook_step (h + 1) ((List.range (h + 1)).flatMap fun d => (sibsAt active0 d).map (binTree d)).length
      (by omega) hml_next_lt sJ hJ_pc hJ_x20 ((hJ_reg .x29 (by decide)).trans hMid_29)
    intro sH hH_pc hH_x8_eq hH_x8_ne hH_x17_eq hH_x17_ne hH_reg hH_mem
    have hH_sMid_mem : ∀ a, sH.getMem a = sMid.getMem a := fun a => (hH_mem a).trans (hJ_mem a)
    refine openReachLe_mono (ih (h + 1) (by omega) sH hH_pc
      (fun hge1 => by
        by_cases heq1 : h + 1 = 1
        · rw [hH_x8_eq heq1, heq1, binPrefix_len_1]
        · rw [hH_x8_ne heq1, hJ_reg .x8 (by decide), hMid_reg .x8 (by decide), hSt_reg .x8 (by decide), hx8 (by omega)])
      ((hH_reg .x9 (by decide)).trans ((hJ_reg .x9 (by decide)).trans hMid_9))
      (fun hge12 => by
        by_cases heq12 : h + 1 = 12
        · rw [hH_x17_eq heq12, heq12, binPrefix_len_12]
        · rw [hH_x17_ne heq12, hJ_reg .x17 (by decide), hMid_reg .x17 (by decide), hSt_reg .x17 (by decide), hx17 (by omega)])
      ((hH_reg .x19 (by decide)).trans ((hJ_reg .x19 (by decide)).trans hMid_19))
      ((hH_reg .x20 (by decide)).trans hJ_x20)
      ((hH_reg .x21 (by decide)).trans hJ_x21)
      ((hH_reg .x22 (by decide)).trans hJ_x22)
      ((hH_reg .x23 (by decide)).trans ((hJ_reg .x23 (by decide)).trans ((hMid_reg .x23 (by decide)).trans ((hSt_reg .x23 (by decide)).trans hx23))))
      ((hH_reg .x25 (by decide)).trans ((hJ_reg .x25 (by decide)).trans ((hMid_reg .x25 (by decide)).trans ((hSt_reg .x25 (by decide)).trans hx25))))
      ((hH_reg .x26 (by decide)).trans ((hJ_reg .x26 (by decide)).trans ((hMid_reg .x26 (by decide)).trans ((hSt_reg .x26 (by decide)).trans hx26))))
      ((hH_reg .x27 (by decide)).trans ((hJ_reg .x27 (by decide)).trans ((hMid_reg .x27 (by decide)).trans ((hSt_reg .x27 (by decide)).trans hx27))))
      ((hH_reg .x28 (by decide)).trans ((hJ_reg .x28 (by decide)).trans hMid_28))
      ((hH_reg .x29 (by decide)).trans ((hJ_reg .x29 (by decide)).trans hMid_29))
      (by simpa using (hH_reg .x30 (by decide)).trans ((hJ_reg .x30 (by decide)).trans hMid_30))
      (by simpa using (hH_reg .x31 (by decide)).trans ((hJ_reg .x31 (by decide)).trans hMid_31))
      (fun i hi => (hH_sMid_mem _).trans (hMid_idx i hi))
      (fun h' hh' u hu => (read_digest_congr sH sMid _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => hH_sMid_mem _)).trans (hMid_trap h' hh' u hu))
      (fun l' hl' u hu => by
        have hsl : heapSlot (CAP_START + 2 * l') u < 2 * LENGTH := by
          unfold heapSlot
          have hpe : DEPTH - (CAP_START + 2 * l') = 8 - 2 * l' := by rw [o_depth_eq, o_cap_eq]; omega
          have hpow : 2 ^ (8 - 2 * l') ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
          rw [hpe]; omega
        exact (read_digest_congr sH state _ (by unfold OPEN_TRAP_BASE; omega) (fun j hj =>
          (hH_sMid_mem _).trans ((hMid_mem _ (by unfold OPEN_TRAP_BASE; omega)
            (Or.inl (by unfold OPEN_TRAP_BASE OPEN_SCRATCH_IDX; omega))).trans (hSt_mem _)))).trans (htrap_cap l' hl' u hu))
      (fun s hs => by
        have hget : ∀ (l1 l2 : List Digest) (hl : l1 = l2) (hs' : s < l2.length),
            l1[s]'(hl ▸ hs') = l2[s]'hs' := by rintro l _ rfl _; rfl
        have h1 := hMid_low s (hlow_step ▸ hs)
        exact (read_digest_congr sH sMid _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hH_sMid_mem _)).trans
          (h1.trans (hget _ _ hlow_step hs)))
      (fun j hj => by
        have hlt_addr : 8 * ((OPEN_PROOF_BASE + j) / 8) < OPEN_SCRATCH_IDX := by
          unfold OPEN_PROOF_BASE OPEN_SCRATCH_IDX; omega
        rw [o_getByte_of_getMem_eq sH state _ ((hH_sMid_mem _).trans ((hMid_mem _ (by unfold OPEN_SCRATCH_IDX at *; omega) (Or.inl hlt_addr)).trans (hSt_mem _)))]
        exact hsalt j hj)
      (fun i hi => by
        have hrange : OPEN_SCRATCH_5BIT ≤ 8 * ((OPEN_SCRATCH_5BIT + i) / 8) ∧ 8 * ((OPEN_SCRATCH_5BIT + i) / 8) < OPEN_SCRATCH_CAP := by
          unfold OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP; omega
        rw [o_getByte_of_getMem_eq sH state _ ((hH_sMid_mem _).trans ((hMid_mem _ (by unfold OPEN_SCRATCH_CAP at *; omega) (Or.inr hrange)).trans (hSt_mem _)))]
        exact h5salt i hi)) le_rfl ?_
    intro e ⟨h1, h2, h3, h4, h5⟩ cyH hcyH cyScan hcyScan
    have hcy1 : blockCycles openPhase2LevelStartBlock = 2 := rfl
    have hcy2 : blockCycles openPhase2LevelEndBlock = 3 := rfl
    simp only [openPhase2CostBin_succ, hcy1, hcy2, instructionCycles, Execution.charge, Nat.zero_add]
    exact ⟨h1, h2, by omega, h4, h5⟩

/-! ### Phase 1: Copy Sorted Indices & Emit `14 * k` Salt Bytes + `k` 5-Bit Salt Tops (`25..45`) -/

private theorem open_phase1_loop (binTree capTree : Nat → Nat → Digest) (trapSalt : Index → Salt)
    (sorted : List Index) (hsort : (sorted.map Fin.val).Pairwise (· < ·))
    (hk_pos : 1 ≤ sorted.length)
    (u rem : Nat) (hrem : 1 ≤ rem) (hsum : u + rem = sorted.length)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 25))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE)
    (hx18 : state.getReg .x18 = BitVec.ofNat 64 OPEN_SALT_BASE)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 u)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 OPEN_IDX_BASE)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + 14 * u))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 sorted.length)
    (hidx_in : ∀ i (hi : i < sorted.length),
      state.getMem (BitVec.ofNat 64 (OPEN_IDX_BASE + 8 * i)) = BitVec.ofNat 64 sorted[i].val)
    (hidx_done : ∀ i (hi : i < u),
      state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (sorted[i]'(by omega)).val)
    (hsalt_done : ∀ i (hi : i < u), ∀ b < 14,
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + 14 * i + b)) =
        (trapSalt (sorted[i]'(by omega))).extractLsb' (8 * b) 8)
    (hsalt5_done : ∀ i (hi : i < u),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) =
        BitVec.ofNat 8 (((trapSalt (sorted[i]'(by omega))).toNat / 2 ^ 112) % 32))
    (htrap_bin : ∀ h' < CAP_START, ∀ v < 2 ^ (DEPTH - h'),
      readBuffer state (OPEN_TRAP_BASE + 32 * heapSlot h' v) 32 = binTree h' v)
    (htrap_cap : ∀ l' < 4, ∀ v < 2 ^ (8 - 2 * l'),
      readBuffer state (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l') v) 32 = capTree l' v)
    (hsalt_mem : ∀ i : Index,
      (∀ b < 14, state.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + b)) =
        (trapSalt i).extractLsb' (8 * b) 8) ∧
      (state.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + 14))).toNat % 32 =
        ((trapSalt i).toNat / 2 ^ 112) % 32) :
    let active0 := sorted.map Fin.val
    let lowSibs := (collectSiblings binTree capTree active0).1
    let capSibs := (collectSiblings binTree capTree active0).2
    let proof := specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map trapSalt) lowSibs capSibs
    let p345Steps := 9226 + (182 * lowSibs.length + 2 +
      codecSteps sorted.length (mLow0 active0) (mLow5 active0) (mLow6 active0) capSibs.length)
    let p345Cy := 9226 + (182 * lowSibs.length + 2 +
      codecCycles sorted.length (mLow0 active0) (mLow5 active0) (mLow6 active0) capSibs.length)
    OpenReachLe (99 * rem + 17 + (openPhase2CostBin active0 0 CAP_START + 2 + p345Steps)) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧
      e.cycles ≤ 99 * rem + 17 + (openPhase2CostBin active0 0 CAP_START + 2 + p345Cy) ∧
      (e.state.getReg .x11).toNat = proof.length ∧
      (∀ j (hj : j < proof.length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = proof[j])) := by
  have hM := o_mem_eq; have hL := o_len_eq; have hD := o_depth_eq
  dsimp only
  let active0 := sorted.map Fin.val
  have hC := o_cap_eq
  let lowSibs := (collectSiblings binTree capTree active0).1
  let capSibs := (collectSiblings binTree capTree active0).2
  let p345Steps := 9226 + (182 * lowSibs.length + 2 +
    codecSteps sorted.length (mLow0 active0) (mLow5 active0) (mLow6 active0) capSibs.length)
  have hact_lt : ∀ v ∈ active0, v < 2 ^ DEPTH := by
    intro v hv; simp only [active0, List.mem_map] at hv; obtain ⟨i, _, rfl⟩ := hv
    have hpow : 2 ^ DEPTH = LENGTH := rfl; rw [hpow]; exact i.isLt
  have hk_le : sorted.length ≤ LENGTH := by
    have := pairwise_lt_length_le hsort hact_lt
    simp only [List.length_map, DEPTH] at this; exact this
  induction rem generalizing u state with
  | zero => omega
  | succ rem' ih =>
    have hu_lt : u < sorted.length := by omega
    let idx := sorted[u]'hu_lt
    have hidx_lt : idx.val < LENGTH := idx.isLt
    let sPre := openPhase1PreBlock.foldl execInstrBr state
    have hPre_val : ∀ (k : Nat) (hk : k < openPhase1PreBlock.length),
        memoryArgumentsValid ((openPhase1PreBlock.take k).foldl execInstrBr state) openPhase1PreBlock[k] = true := by
      intro k hk
      simp only [openPhase1PreBlock, List.length_cons, List.length_nil] at hk
      interval_cases k
      · rfl
      · rfl
      · simp only [openPhase1PreBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hx20, hx24, o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
        rw [show OPEN_IDX_BASE + u * 2 ^ 3 = OPEN_IDX_BASE + 8 * u by omega]
        exact o_accessValid_8 _ (by unfold OPEN_IDX_BASE; omega) (by unfold OPEN_IDX_BASE; omega)
      · rfl
      · simp only [openPhase1PreBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hx20, hx19, o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
        rw [show OPEN_SCRATCH_IDX + u * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * u by omega]
        exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega)
      · rfl
      · rfl
      · rfl
      · rfl
    have hPre_pc : sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * 34) := by
      rw [pc_foldl_linear openPhase1PreBlock state (by decide), hpc, ← BitVec.ofNat_add]; rfl
    have hPre_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12] → sPre.getReg r = state.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openPhase1PreBlock state r
        (reg_not_in_block openPhase1PreBlock [.x6, .x7, .x10, .x11, .x12] (by decide) r hr)
    have hPre_mem : ∀ a, sPre.getMem a = (state.setMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * u)) (BitVec.ofNat 64 idx.val)).getMem a := by
      intro a
      simp only [sPre, openPhase1PreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx20, hx24, hx19, o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
      rw [show OPEN_IDX_BASE + u * 2 ^ 3 = OPEN_IDX_BASE + 8 * u by omega,
          show OPEN_SCRATCH_IDX + u * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * u by omega, hidx_in u hu_lt]
      exact o_setMem_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem]) _ _ a
    have hPre_x10 : sPre.getReg .x10 = BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * idx.val + 0) := by
      simp only [sPre, openPhase1PreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setPC_getMem, setReg_getMem, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx20, hx24, hx18, o_sh3, o_sh4, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
      rw [show OPEN_IDX_BASE + u * 2 ^ 3 = OPEN_IDX_BASE + 8 * u by omega, hidx_in u hu_lt,
          o_ofNat_shl, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hPre_x11 : sPre.getReg .x11 = BitVec.ofNat 64 0 := by
      simp only [sPre, openPhase1PreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hPre_x12 : sPre.getReg .x12 = BitVec.ofNat 64 14 := by
      simp only [sPre, openPhase1PreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_14, BitVec.zero_add]
    refine openReachLe_mono (b1 := openPhase1PreBlock.length + (6 * 14 + (openPhase1Salt5Block.length + (1 + (1 + (99 * rem' + 17 + (openPhase2CostBin active0 0 CAP_START + 2 + p345Steps))))))) ?_
      (by dsimp only [p345Steps, lowSibs, capSibs, active0]; change 9 + (84 + (4 + (1 + (1 + _)))) ≤ _; omega) (fun e hp => hp)
    apply openReachLe_linear openPhase1PreBlock obm_p1_pre (by decide) (by decide) state hpc hPre_val
    apply open_copy_bytes_loop obm_p1_copy (by decide) odm_34_bltu
      (OPEN_SALT_BASE + 16 * idx.val) (OPEN_PROOF_BASE + 14 * u) 14 0 14
      (by decide) (by decide)
      (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega)
      (by unfold OPEN_PROOF_BASE; omega)
      (Or.inl (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE OPEN_PROOF_BASE; omega))
      sPre hPre_pc hPre_x10
      (by simpa using (hPre_reg .x25 (by decide)).trans hx25) hPre_x11 hPre_x12
    intro sCp hCp_pc hCp_x10 hCp_x25 hCp_reg hCp_bytes hCp_out hCp_mem
    have hCp_x20 : sCp.getReg .x20 = BitVec.ofNat 64 u := (hCp_reg .x20 (by decide)).trans ((hPre_reg .x20 (by decide)).trans hx20)
    have hCp_x23 : sCp.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT := (hCp_reg .x23 (by decide)).trans ((hPre_reg .x23 (by decide)).trans hx23)
    let sS5 := openPhase1Salt5Block.foldl execInstrBr sCp
    have hS5_val : ∀ (k : Nat) (hk : k < openPhase1Salt5Block.length),
        memoryArgumentsValid ((openPhase1Salt5Block.take k).foldl execInstrBr sCp) openPhase1Salt5Block[k] = true := by
      intro k hk
      simp only [openPhase1Salt5Block, List.length_cons, List.length_nil] at hk
      interval_cases k
      · simp only [List.take_zero, List.foldl_nil, openPhase1Salt5Block, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, hCp_x10, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega)
      · rfl
      · rfl
      · simp only [openPhase1Salt5Block, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hCp_x23, hCp_x20, o_ofNat_add, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by unfold OPEN_SCRATCH_5BIT; omega)
    have hS5_pc : sS5.pc = BitVec.ofNat 64 (0x1000 + 4 * 44) := by
      rw [pc_foldl_linear openPhase1Salt5Block sCp (by decide), hCp_pc, ← BitVec.ofNat_add]; rfl
    have hS5_reg : ∀ r, r ∉ [.x6, .x7] → sS5.getReg r = sCp.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openPhase1Salt5Block sCp r
        (reg_not_in_block openPhase1Salt5Block [.x6, .x7] (by decide) r hr)
    have hbyte14_eq : sCp.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * idx.val + 14)) =
        state.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * idx.val + 14)) := by
      rw [hCp_out (OPEN_SALT_BASE + 16 * idx.val + 14) (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega)
            (Or.inl (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE OPEN_PROOF_BASE; omega)),
          o_getByte_of_getMem_eq sPre state _ ((hPre_mem _).trans
            (MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega)
              (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE OPEN_SCRATCH_IDX; omega))))]
    let bS5 : Byte := BitVec.ofNat 8 (((trapSalt idx).toNat / 2 ^ 112) % 32)
    have hS5_mem : ∀ a, sS5.getMem a = (sCp.setByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + u)) bS5).getMem a := by
      intro a
      simp only [sS5, openPhase1Salt5Block, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hCp_x10, hCp_x23, hCp_x20, o_se12_0, o_se12_31, o_ofNat_add, o_bv64_add_zero, o_byte_and31,
        hbyte14_eq, (hsalt_mem idx).2]
      exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem]) _ _ a
    let sInc := execInstrBr sS5 (.ADDI .x20 .x20 1#12)
    let sBr := execInstrBr sInc (.BLTU .x20 .x27 0x1fb0#13)
    have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 45) := by
      simp only [sInc, execInstrBr, setPC_pc, hS5_pc, pc_add_4]
    have hInc_x20 : sInc.getReg .x20 = BitVec.ofNat 64 (u + 1) := by
      simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hS5_reg .x20 (by decide), hCp_x20, o_se12_1, o_ofNat_add]
    have hInc_x27 : sInc.getReg .x27 = BitVec.ofNat 64 sorted.length :=
      (getReg_execInstrBr_of_ne sS5 _ .x27 (by decide)).trans ((hS5_reg .x27 (by decide)).trans ((hCp_reg .x27 (by decide)).trans ((hPre_reg .x27 (by decide)).trans hx27)))
    have hBr_mem : ∀ a, sBr.getMem a = (sCp.setByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + u)) bS5).getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sInc _ a rfl).trans ((getMem_execInstrBr_of_no_write sS5 _ a rfl).trans (hS5_mem a))
    have hBr_byte : ∀ a, sBr.getByte a = (sCp.setByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + u)) bS5).getByte a := fun a => by
      simp only [MachineState.getByte, hBr_mem]
    have hBr_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x20, .x25] → sBr.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne sInc _ r (by simp [instrDestReg])).trans
        ((getReg_execInstrBr_of_ne sS5 _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))).trans
          ((hS5_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans
            ((hCp_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans
              (hPre_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))))))
    have hBr_x25 : sBr.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + 14 * (u + 1)) := by
      rw [getReg_execInstrBr_of_ne sInc _ .x25 (by decide), getReg_execInstrBr_of_ne sS5 _ .x25 (by decide),
          hS5_reg .x25 (by decide), hCp_x25]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hBr_idx_done : ∀ i (hi : i < u + 1),
        sBr.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (sorted[i]'(by omega)).val := by
      intro i hi
      rw [hBr_mem,
          o_setByte_getMem_of_region_disj sCp (OPEN_SCRATCH_IDX + 8 * i) (OPEN_SCRATCH_5BIT + u)
            OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP bS5 (by unfold OPEN_SCRATCH_IDX; omega)
            (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
            (by unfold OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP; omega)
            (Or.inl (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_5BIT; omega)),
          hCp_mem (OPEN_SCRATCH_IDX + 8 * i) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH)
            (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_PROOF_BASE; omega)
            (by omega) (by omega) (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_IDX; omega)), hPre_mem]
      by_cases hiu : i = u
      · subst hiu; rw [MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega) (by omega))]
        exact hidx_done i (by omega)
    have hBr_salt_done : ∀ i (hi : i < u + 1), ∀ b < 14,
        sBr.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + 14 * i + b)) =
          (trapSalt (sorted[i]'(by omega))).extractLsb' (8 * b) 8 := by
      intro i hi b hb
      rw [hBr_byte, o_setByte_getByte_of_ne sCp (OPEN_PROOF_BASE + 14 * i + b) (OPEN_SCRATCH_5BIT + u) bS5
        (by unfold OPEN_PROOF_BASE; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
        (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)]
      by_cases hiu : i = u
      · subst hiu
        have hcb := hCp_bytes b hb
        simp only [Nat.add_zero] at hcb
        rw [hcb, o_getByte_of_getMem_eq sPre state _ ((hPre_mem _).trans
          (MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega)
            (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE OPEN_SCRATCH_IDX; omega))))]
        exact (hsalt_mem idx).1 b hb
      · rw [hCp_out (OPEN_PROOF_BASE + 14 * i + b) (by unfold OPEN_PROOF_BASE; omega) (Or.inl (by omega)),
            o_getByte_of_getMem_eq sPre state _ ((hPre_mem _).trans
              (MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_PROOF_BASE; omega)
                (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_IDX; omega))))]
        exact hsalt_done i (by omega) b hb
    have hBr_salt5_done : ∀ i (hi : i < u + 1),
        sBr.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) =
          BitVec.ofNat 8 (((trapSalt (sorted[i]'(by omega))).toNat / 2 ^ 112) % 32) := by
      intro i hi
      rw [hBr_byte]
      by_cases hiu : i = u
      · subst hiu; rw [o_setByte_getByte_eq]
      · rw [o_setByte_getByte_of_ne sCp (OPEN_SCRATCH_5BIT + i) (OPEN_SCRATCH_5BIT + u) bS5
          (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega),
          hCp_out (OPEN_SCRATCH_5BIT + i) (by unfold OPEN_SCRATCH_5BIT; omega)
            (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)),
          o_getByte_of_getMem_eq sPre state _ ((hPre_mem _).trans
            (MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SCRATCH_5BIT; omega)
              (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_5BIT; omega))))]
        exact hsalt5_done i (by omega)
    have hBr_trap_mem : ∀ a < 2 ^ 64, a < OPEN_PROOF_BASE → sBr.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hlt =>
      (hBr_mem _).trans ((o_setByte_getMem_of_region_disj sCp a (OPEN_SCRATCH_5BIT + u)
        OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP bS5 ha (by unfold OPEN_SCRATCH_5BIT; omega)
        (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP; omega)
        (Or.inl (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT at *; omega))).trans
        ((hCp_mem a OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH) ha (by unfold OPEN_PROOF_BASE; omega)
          (by omega) (by omega) (Or.inl hlt)).trans
          ((hPre_mem _).trans (MachineState.getMem_setMem_ne (o_bv64_ne ha
            (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_IDX at *; omega))))))
    have hBr_trap_bin : ∀ h' < CAP_START, ∀ v < 2 ^ (DEPTH - h'),
        readBuffer sBr (OPEN_TRAP_BASE + 32 * heapSlot h' v) 32 = binTree h' v := by
      intro h' hh' v hv
      have hsl : heapSlot h' v < 2 * LENGTH := by
        unfold heapSlot; have : 2 ^ (DEPTH - h') ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega); omega
      rw [read_digest_congr sBr state _ (by unfold OPEN_TRAP_BASE; omega) (fun j hj =>
        hBr_trap_mem _ (by unfold OPEN_TRAP_BASE; omega) (by unfold OPEN_TRAP_BASE OPEN_PROOF_BASE; omega))]
      exact htrap_bin h' hh' v hv
    have hBr_trap_cap : ∀ l' < 4, ∀ v < 2 ^ (8 - 2 * l'),
        readBuffer sBr (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l') v) 32 = capTree l' v := by
      intro l' hl' v hv
      have hsl : heapSlot (CAP_START + 2 * l') v < 2 * LENGTH := by
        unfold heapSlot
        have hpe : DEPTH - (CAP_START + 2 * l') = 8 - 2 * l' := by rw [o_depth_eq, o_cap_eq]; omega
        have hpow : 2 ^ (8 - 2 * l') ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        rw [hpe]; omega
      rw [read_digest_congr sBr state _ (by unfold OPEN_TRAP_BASE; omega) (fun j hj =>
        hBr_trap_mem _ (by unfold OPEN_TRAP_BASE; omega) (by unfold OPEN_TRAP_BASE OPEN_PROOF_BASE; omega))]
      exact htrap_cap l' hl' v hv
    apply openReachLe_linear openPhase1Salt5Block obm_p1_salt5 (by decide) (by decide) sCp hCp_pc hS5_val
    apply openReachLe_single (.ADDI .x20 .x20 1#12) (by decide) odm_35_inc (by simp) sS5 hS5_pc rfl
    apply openReachLe_single (.BLTU .x20 .x27 0x1fb0#13) (by decide) odm_36_bltu (by simp) sInc hInc_pc rfl
    cases rem' with
    | zero =>
      have hu_end : u + 1 = sorted.length := by omega
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 46) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (u + 1)) (BitVec.ofNat 64 sorted.length) = false := o_ult_of_ge (by omega) (by omega) (by omega)
        simp only [sBr, execInstrBr, hInc_x20, hInc_x27, hInc_pc, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      let s2I := openPhase2InitBlock.foldl execInstrBr sBr
      have h2I_pc : s2I.pc = BitVec.ofNat 64 (0x1000 + 4 * 63) := by
        rw [pc_foldl_linear openPhase2InitBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
      have h2I_mem : ∀ a, s2I.getMem a = sBr.getMem a := fun a =>
        foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase2InitBlock sBr a (by decide) (by simp)
      have h2I_reg : ∀ r, r ∉ [.x20, .x21, .x22, .x28, .x29, .x30, .x31] → s2I.getReg r = sBr.getReg r := fun r hr =>
        foldl_execInstrBr_getReg_preserved openPhase2InitBlock sBr r
          (reg_not_in_block openPhase2InitBlock [.x20, .x21, .x22, .x28, .x29, .x30, .x31] (by decide) r hr)
      have h2I_x22 : s2I.getReg .x22 = BitVec.ofNat 64 (activeAt active0 0).length := by
        have hx27' : sBr.getReg .x27 = BitVec.ofNat 64 sorted.length := (hBr_reg .x27 (by decide)).trans hx27
        simp only [s2I, openPhase2InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx27', o_se12_0, o_bv64_add_zero]
        simp [activeAt, active0]
      have h2I_consts : s2I.getReg .x20 = BitVec.ofNat 64 0 ∧ s2I.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - 0)) ∧
          s2I.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW ∧ s2I.getReg .x29 = BitVec.ofNat 64 0 ∧
          s2I.getReg .x30 = BitVec.ofNat 64 OPEN_SCRATCH_CAP ∧ s2I.getReg .x31 = BitVec.ofNat 64 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals simp only [s2I, openPhase2InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]
        all_goals decide
      let saltBytes := (sorted.map trapSalt).flatMap fun s => natToBytesLE 14 s.toNat
      let salt5 := (sorted.map trapSalt).map fun s => (s.toNat / 2 ^ 112) % 32
      have hsb_len : saltBytes.length = 14 * active0.length := by
        simp only [saltBytes, active0, List.length_flatMap, List.length_map]
        have hm : ((sorted.map trapSalt).map fun s => (natToBytesLE 14 s.toNat).length) = (sorted.map trapSalt).map (fun _ => 14) :=
          List.map_congr_left fun _ _ => by simp [natToBytesLE]
        rw [hm, o_list_sum_const, List.length_map]; omega
      have hs5_len : salt5.length = active0.length := by simp [salt5, active0]
      have hs5_lt : ∀ v ∈ salt5, v < 32 := by
        intro v hv; simp only [salt5, List.mem_map] at hv; obtain ⟨_, _, rfl⟩ := hv; exact Nat.mod_lt _ (by decide)
      simp only [Nat.mul_zero, Nat.zero_add]
      rw [show 17 + _ = openPhase2InitBlock.length + _ by rfl]
      apply openReachLe_linear openPhase2InitBlock obm_p2_init (by decide) (by decide) sBr hBr_pc
        (fun i hi => by simp only [openPhase2InitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      refine openReachLe_mono (open_phase2_outer_loop binTree capTree active0 hsort hact_lt saltBytes hsb_len salt5 hs5_lt hs5_len CAP_START 0 (by omega)
        s2I h2I_pc
        (fun h1 => absurd h1 (by decide))
        ((h2I_reg .x9 (by decide)).trans ((hBr_reg .x9 (by decide)).trans hx9))
        (fun h12 => absurd h12 (by decide))
        ((h2I_reg .x19 (by decide)).trans ((hBr_reg .x19 (by decide)).trans hx19))
        h2I_consts.1 h2I_consts.2.1 h2I_x22
        ((h2I_reg .x23 (by decide)).trans ((hBr_reg .x23 (by decide)).trans hx23))
        (by rw [h2I_reg .x25 (by decide), hBr_x25, hu_end, hsb_len]; simp [active0])
        ((h2I_reg .x26 (by decide)).trans ((hBr_reg .x26 (by decide)).trans hx26))
        (by rw [h2I_reg .x27 (by decide), hBr_reg .x27 (by decide), hx27]; simp [active0])
        (by simpa using h2I_consts.2.2.1) (by simpa using h2I_consts.2.2.2.1)
        (by simpa using h2I_consts.2.2.2.2.1) (by simpa using h2I_consts.2.2.2.2.2)
        (fun i hi => by
          rw [h2I_mem]
          simp only [activeAt, active0, List.length_map, List.getElem_map] at hi ⊢
          exact hBr_idx_done i (by omega))
        (fun h' hh' v hv => (read_digest_congr s2I sBr _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => h2I_mem _)).trans (hBr_trap_bin h' hh' v hv))
        (fun l' hl' v hv => (read_digest_congr s2I sBr _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => h2I_mem _)).trans (hBr_trap_cap l' hl' v hv))
        (fun _ hs => by simp at hs)
        (fun j hj => by
          rw [o_getByte_of_getMem_eq s2I sBr _ (h2I_mem _)]
          have hfm14 : ∀ (ss : List Salt) (idx : Nat) (hidx : idx < (ss.flatMap fun s => natToBytesLE 14 s.toNat).length),
              (ss.flatMap fun s => natToBytesLE 14 s.toNat)[idx]'hidx =
                (ss[idx / 14]'(by
                  rw [List.length_flatMap] at hidx
                  have hm : (ss.map fun s => (natToBytesLE 14 s.toNat).length) = ss.map (fun _ => 14) :=
                    List.map_congr_left fun _ _ => by simp [natToBytesLE]
                  rw [hm, o_list_sum_const] at hidx; omega)).extractLsb' (8 * (idx % 14)) 8 := by
            intro ss
            induction ss with
            | nil => intro idx hidx; simp at hidx
            | cons s rest ihss =>
              intro idx hidx
              simp only [List.flatMap_cons]
              by_cases h14 : idx < 14
              · rw [List.getElem_append_left (by simpa [natToBytesLE] using h14)]
                simp only [natToBytesLE, List.getElem_map, List.getElem_range,
                  Nat.div_eq_of_lt h14, List.getElem_cons_zero, Nat.mod_eq_of_lt h14, o_extractLsb_eq_natToBytesLE]
              · rw [List.getElem_append_right (by simp [natToBytesLE]; omega)]
                have hlen14 : (natToBytesLE 14 s.toNat).length = 14 := by simp [natToBytesLE]
                have hidx' : idx - 14 < (rest.flatMap fun s => natToBytesLE 14 s.toNat).length := by
                  simp only [List.flatMap_cons, List.length_append, hlen14] at hidx; omega
                simp only [hlen14]
                rw [ihss (idx - 14) hidx']
                have hdiv : idx / 14 = (idx - 14) / 14 + 1 := by omega
                have hmod : idx % 14 = (idx - 14) % 14 := by omega
                simp only [hdiv, hmod, List.getElem_cons_succ]
          rw [hfm14 (sorted.map trapSalt) j hj, List.getElem_map]
          have haddr : OPEN_PROOF_BASE + j = OPEN_PROOF_BASE + 14 * (j / 14) + (j % 14) := by omega
          rw [haddr]
          exact hBr_salt_done (j / 14) (by rw [hsb_len] at hj; simp [active0] at hj; omega) (j % 14) (Nat.mod_lt _ (by decide)))
        (fun i hi => by
          rw [o_getByte_of_getMem_eq s2I sBr _ (h2I_mem _)]
          simp only [salt5, List.getElem_map]
          exact hBr_salt5_done i (by simp only [salt5, List.length_map] at hi; omega)))
        (by dsimp only [p345Steps, active0]; rw [List.length_map]) ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy_pre : blockCycles openPhase1PreBlock = 9 := rfl
      have hcy_s5 : blockCycles openPhase1Salt5Block = 4 := rfl
      have hcy_2i : blockCycles openPhase2InitBlock = 17 := rfl
      have hne : (sorted.map trapSalt).isEmpty = false := by
        cases hso : sorted with | nil => simp [hso] at hk_pos | cons _ _ => rfl
      have hsb_eq : ((sorted.map trapSalt).flatMap fun s => natToBytesLE 14 (s.toNat % 2 ^ 112)) = saltBytes := by
        dsimp only [saltBytes]
        apply List.flatMap_congr; intro s _
        unfold natToBytesLE
        apply List.map_congr_left; intro b hb
        have hblt : b < 14 := List.mem_range.mp hb
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        have h256 : (2 ^ 8 : Nat) = 256 := rfl
        have hpow : 2 ^ 112 = (256 * 2 ^ (112 - 8 - 8 * b)) * 2 ^ (8 * b) := by
          rw [← h256, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        rw [h256, hpow, Nat.mod_mul_left_div_self, Nat.mod_mul_right_mod]
      have hs5_eq : ((sorted.map trapSalt).map fun s => s.toNat / 2 ^ 112) = salt5 := by
        dsimp only [salt5]
        apply List.map_congr_left; intro s _
        have hslt := s.isLt
        have hdiv : s.toNat / 2 ^ 112 < 32 := Nat.div_lt_of_lt_mul (by omega)
        exact (Nat.mod_eq_of_lt hdiv).symm
      have hspec_eq : specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map trapSalt)
            (collectSiblings binTree capTree active0).1 (collectSiblings binTree capTree active0).2 =
          codecFull (mLow0 active0) (mLow5 active0) saltBytes salt5
            (collectSiblings binTree capTree active0).1 (collectSiblings binTree capTree active0).2 := by
        rw [← hsb_eq, ← hs5_eq]
        have hne' : sorted.map trapSalt ≠ [] := by
          cases hso : sorted with | nil => simp [hso] at hk_pos | cons _ _ => simp
        exact (codecFull_eq_specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map trapSalt) hne'
          (collectSiblings binTree capTree active0).1 (collectSiblings binTree capTree active0).2).symm
      rw [← hspec_eq] at h4 h5
      simp only [hcy_pre, hcy_s5, hcy_2i, instructionCycles, Execution.charge, Nat.zero_add]
      dsimp only [active0, salt5] at h3
      simp only [List.length_map] at h3
      exact ⟨h1, h2, by omega, h4, h5⟩
    | succ rem'' =>
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 25) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (u + 1)) (BitVec.ofNat 64 sorted.length) = true := o_ult_of_lt (by omega) (by omega) (by omega)
        simp only [sBr, execInstrBr, hInc_x20, hInc_x27, hInc_pc, hult, ↓reduceIte, setPC_pc]
        rw [o_se13_neg 80 (by decide) (by decide), show (0x1000 + 4 * 45 : Nat) = (0x1000 + 4 * 25) + 80 by decide, o_add_neg _ 80 (by decide)]
      refine openReachLe_mono (ih (u + 1) (by omega) (by omega) sBr hBr_pc
        ((hBr_reg .x9 (by decide)).trans hx9) ((hBr_reg .x18 (by decide)).trans hx18)
        ((hBr_reg .x19 (by decide)).trans hx19) ((getReg_execInstrBr_of_ne sInc _ .x20 (by decide)).trans hInc_x20)
        ((hBr_reg .x23 (by decide)).trans hx23)
        ((hBr_reg .x24 (by decide)).trans hx24) hBr_x25
        ((hBr_reg .x26 (by decide)).trans hx26) ((hBr_reg .x27 (by decide)).trans hx27)
        (fun i hi => (hBr_mem _).trans
          ((o_setByte_getMem_of_region_disj sCp (OPEN_IDX_BASE + 8 * i) (OPEN_SCRATCH_5BIT + u)
            OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP bS5 (by unfold OPEN_IDX_BASE; omega)
            (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
            (by unfold OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP; omega)
            (Or.inl (by unfold OPEN_IDX_BASE OPEN_SCRATCH_5BIT; omega))).trans
          ((hCp_mem (OPEN_IDX_BASE + 8 * i) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH)
            (by unfold OPEN_IDX_BASE; omega) (by unfold OPEN_PROOF_BASE; omega) (by omega) (by omega)
            (Or.inl (by unfold OPEN_IDX_BASE OPEN_PROOF_BASE; omega))).trans
            ((hPre_mem _).trans ((MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_IDX_BASE; omega)
              (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_IDX_BASE OPEN_SCRATCH_IDX; omega))).trans (hidx_in i hi))))))
        hBr_idx_done hBr_salt_done hBr_salt5_done hBr_trap_bin hBr_trap_cap
        (fun i => by
          have hi := i.isLt
          have hmem_salt : ∀ b < 15, sBr.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + b)) =
              state.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + b)) := fun b hb => by
            rw [hBr_byte, o_setByte_getByte_of_ne sCp (OPEN_SALT_BASE + 16 * i.val + b) (OPEN_SCRATCH_5BIT + u) bS5
              (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
              (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE OPEN_SCRATCH_5BIT; omega),
              hCp_out (OPEN_SALT_BASE + 16 * i.val + b) (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega)
                (Or.inl (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE OPEN_PROOF_BASE; omega)),
              o_getByte_of_getMem_eq sPre state _ ((hPre_mem _).trans
                (MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega)
                  (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE OPEN_SCRATCH_IDX; omega))))]
          exact ⟨fun b hb => (hmem_salt b (by omega)).trans ((hsalt_mem i).1 b hb),
            by rw [hmem_salt 14 (by decide)]; exact (hsalt_mem i).2⟩)) le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy_pre : blockCycles openPhase1PreBlock = 9 := rfl
      have hcy_s5 : blockCycles openPhase1Salt5Block = 4 := rfl
      simp only [hcy_pre, hcy_s5, instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩


private theorem opening_input_index_word (trapdoor : BitVec (8 * submission.sizes.trapdoor))
    (positions : Positions) (offset : Nat) (bounded : offset < positions.card) :
    (submission.initialState .opening (trapdoor, positions)).getMem
      (BitVec.ofNat 64 (OPEN_IDX_BASE + 8 * offset)) =
        BitVec.ofNat 64 ((positions.sort (· ≤ ·))[offset]'(by simpa using bounded)).val := by
  have hM := o_mem_eq; have hL := o_len_eq
  have hcard : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have hts : submission.sizes.trapdoor = 1342177280 := rfl
  have hlt : OPEN_IDX_BASE + 8 * offset < 2 ^ 64 := by unfold OPEN_IDX_BASE; omega
  rw [initial_input_word submission .opening (trapdoor, positions) _ hlt]
  have hbytes : ∀ j < 8, inputByte submission .opening (trapdoor, positions) (OPEN_IDX_BASE + 8 * offset + j) =
      BitVec.ofNat 8 (((positions.sort (· ≤ ·))[offset]'(by simpa using bounded)).val / 2 ^ (8 * j)) := by
    intro j hj
    have hnot_trap : ¬ (submission.layout.trapdoor ≤ OPEN_IDX_BASE + 8 * offset + j ∧
        OPEN_IDX_BASE + 8 * offset + j < submission.layout.trapdoor + (8 * submission.sizes.trapdoor + 7) / 8) := by
      have htl : submission.layout.trapdoor = OPEN_TRAP_BASE := rfl
      rw [htl, hts]; unfold OPEN_TRAP_BASE OPEN_IDX_BASE; omega
    have hin_idx : submission.layout.indices ≤ OPEN_IDX_BASE + 8 * offset + j ∧
        OPEN_IDX_BASE + 8 * offset + j < submission.layout.indices + 8 * (positions.sort (· ≤ ·)).length := by
      have hil : submission.layout.indices = OPEN_IDX_BASE := rfl
      rw [hil, Finset.length_sort]; omega
    simp only [inputByte, Submission.inputBuffers, List.find?_cons, fixedBuffer, hnot_trap, decide_false,
      positionsBuffer, hin_idx, and_self, decide_true]
    have hsub : OPEN_IDX_BASE + 8 * offset + j - submission.layout.indices = 8 * offset + j := by
      have hil : submission.layout.indices = OPEN_IDX_BASE := rfl; omega
    rw [hsub, show (8 * offset + j) / 8 = offset by omega, show (8 * offset + j) % 8 = j by omega,
        List.getElem?_eq_getElem (by simpa using bounded)]
  have hsum : (∑ j ∈ Finset.range 8, (inputByte submission .opening (trapdoor, positions) (OPEN_IDX_BASE + 8 * offset + j)).toNat * 2 ^ (8 * j)) =
      ((positions.sort (· ≤ ·))[offset]'(by simpa using bounded)).val := by
    have hval_lt : ((positions.sort (· ≤ ·))[offset]'(by simpa using bounded)).val < 2 ^ 64 := by
      have := ((positions.sort (· ≤ ·))[offset]'(by simpa using bounded)).isLt; omega
    trans (∑ j ∈ Finset.range 8, (((positions.sort (· ≤ ·))[offset]'(by simpa using bounded)).val / 2 ^ (8 * j) % 256) * 2 ^ (8 * j))
    · apply Finset.sum_congr rfl; intro j hj; rw [hbytes j (Finset.mem_range.mp hj), BitVec.toNat_ofNat]
    · have hd : ∀ (v n : Nat), (∑ i ∈ Finset.range n, (v / 2 ^ (8 * i) % 256) * 2 ^ (8 * i)) = v % 2 ^ (8 * n) := by
        intro v n; induction n with
        | zero => simp [Nat.mod_one]
        | succ n ihn => rw [Finset.sum_range_succ, ihn, Nat.mul_succ, Nat.pow_add, Nat.mod_mul]; simp [Nat.mul_comm]
      rw [hd _ 8, Nat.mod_eq_of_lt (by simpa using hval_lt)]
  rw [hsum]

private theorem positions_sort_pairwise_lt (positions : Positions) :
    ((positions.sort (· ≤ ·)).map Fin.val).Pairwise (· < ·) := by
  have hnd : (positions.sort (· ≤ ·)).Nodup := Finset.sort_nodup positions (· ≤ ·)
  have hle : (positions.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort positions (· ≤ ·)
  rw [List.pairwise_map]
  exact (hle.and hnd).imp fun {a b} ⟨hab, hne⟩ => lt_of_le_of_ne hab (fun h => hne (Fin.ext h))


private theorem opening_run_from_state (binTree capTree : Nat → Nat → Digest) (trapSalt : Index → Salt)
    (positions : Positions) (s0 : MachineState)
    (hpc0 : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 0))
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 OPEN_TRAP_BASE)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 OPEN_IDX_BASE)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx16 : s0.getReg .x16 = BitVec.ofNat 64 positions.card)
    (hidx_in : ∀ i (hi : i < (positions.sort (· ≤ ·)).length),
      s0.getMem (BitVec.ofNat 64 (OPEN_IDX_BASE + 8 * i)) = BitVec.ofNat 64 ((positions.sort (· ≤ ·))[i]'hi).val)
    (htrap_bin : ∀ h' < CAP_START, ∀ v < 2 ^ (DEPTH - h'),
      readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot h' v) 32 = binTree h' v)
    (htrap_cap : ∀ l' < 4, ∀ v < 2 ^ (8 - 2 * l'),
      readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l') v) 32 = capTree l' v)
    (hsalt : ∀ i : Index,
      (∀ b < 14, s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + b)) = (trapSalt i).extractLsb' (8 * b) 8) ∧
      (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + 14))).toNat % 32 = ((trapSalt i).toNat / 2 ^ 112) % 32) :
    let sorted := positions.sort (· ≤ ·)
    let active0 := sorted.map Fin.val
    let lowSibs := (collectSiblings binTree capTree active0).1
    let capSibs := (collectSiblings binTree capTree active0).2
    let proof := specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map trapSalt) lowSibs capSibs
    ∃ exec, execute (submission.image .opening) (submission.steps .opening) s0 true = pure exec ∧
      exec.exit = .success ∧ exec.oracleCalls = 0 ∧
      (exec.state.getReg .x11).toNat = proof.length ∧
      proof.length ≤ submission.sizes.proof ∧
      (∀ j (hj : j < proof.length), exec.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = proof[j]) ∧
      (positions.card = BATCH → exec.cycles ≤ 565000) := by
  have hM := o_mem_eq; have hL := o_len_eq; have hD := o_depth_eq; have hC := o_cap_eq
  let sorted := positions.sort (· ≤ ·)
  let active0 := sorted.map Fin.val
  have hcard_eq : sorted.length = positions.card := Finset.length_sort (· ≤ ·)
  have hcard_le : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have hsort : active0.Pairwise (· < ·) := positions_sort_pairwise_lt positions
  have hact_lt : ∀ v ∈ active0, v < 2 ^ DEPTH := by
    intro v hv; simp only [active0, List.mem_map] at hv; obtain ⟨i, _, rfl⟩ := hv
    have hpow : 2 ^ DEPTH = LENGTH := rfl; rw [hpow]; exact i.isLt
  have hbounds := octopus_universal_bounds hsort hact_lt
  let lowSibs := (collectSiblings binTree capTree active0).1
  let capSibs := (collectSiblings binTree capTree active0).2
  have hml_eq : lowSibs.length = mLow active0 := collectSiblings_low_length binTree capTree active0
  have hmh_eq : capSibs.length = mHigh active0 := collectSiblings_cap_length binTree capTree active0
  have hml_split : mLow0 active0 + mLow5 active0 ≤ lowSibs.length := by rw [hml_eq]; unfold mLow; omega
  have hml6_eq : lowSibs.length - mLow0 active0 - mLow5 active0 = mLow6 active0 := by rw [hml_eq]; unfold mLow; omega
  have hplen_eq : (specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map trapSalt) lowSibs capSibs).length =
      expectedProofLen positions.card (mLow0 active0) (mLow5 active0) (mLow6 active0) (mHigh active0) := by
    rw [specEncodeProof_length _ _ _ _ _ hml_split, List.length_map, hcard_eq, hml6_eq, hmh_eq]
  have hplen_le : (specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map trapSalt) lowSibs capSibs).length ≤ submission.sizes.proof := by
    rw [hplen_eq]
    have h1 := hbounds.2.2
    simp only [active0, List.length_map, hcard_eq] at h1
    exact h1
  let sPro := openPrologueBlock.foldl execInstrBr s0
  let sBne := execInstrBr sPro (.BNE .x27 .x0 0x0014#13)
  have hPro_pc : sPro.pc = BitVec.ofNat 64 (0x1000 + 4 * 5) := by
    rw [pc_foldl_linear openPrologueBlock s0 (by decide), hpc0, ← BitVec.ofNat_add]; rfl
  have hPro_mem : ∀ a, sPro.getMem a = s0.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] openPrologueBlock s0 a (by decide) (by simp)
  have hPro_regs : sPro.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE ∧
      sPro.getReg .x24 = BitVec.ofNat 64 OPEN_IDX_BASE ∧
      sPro.getReg .x25 = BitVec.ofNat 64 OPEN_PROOF_BASE ∧
      sPro.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE ∧
      sPro.getReg .x27 = BitVec.ofNat 64 positions.card := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [sPro, openPrologueBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx12, hx13, hx15, hx16, o_se12_0, o_bv64_add_zero]
  have hBne_mem : ∀ a, sBne.getMem a = s0.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write sPro _ a rfl).trans (hPro_mem a)
  have hBne_reg : ∀ r, sBne.getReg r = sPro.getReg r := fun r =>
    getReg_execInstrBr_of_ne sPro _ r (by simp [instrDestReg])
  have hsteps_val : submission.steps .opening = 20000000000 := rfl
  by_cases hcard0 : positions.card = 0
  · have hsorted_nil : sorted = [] := List.eq_nil_of_length_eq_zero (by rw [hcard_eq, hcard0])
    have hproof_nil : specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map trapSalt) lowSibs capSibs = [] := by
      simp [specEncodeProof, hsorted_nil]
    have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 6) := by
      have heq : sPro.getReg .x27 = sPro.getReg .x0 := by rw [hPro_regs.2.2.2.2, hcard0, getReg_x0]
      simp only [sBne, execInstrBr, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, hPro_pc, pc_add_4]
    let sEh := openEmptyHaltBlock.foldl execInstrBr sBne
    have hEh_pc : sEh.pc = BitVec.ofNat 64 (0x1000 + 4 * 9) := by
      rw [pc_foldl_linear openEmptyHaltBlock sBne (by decide), hBne_pc, ← BitVec.ofNat_add]; rfl
    have hEh_x5 : sEh.getReg .x5 = 1#64 := by
      simp only [sEh, openEmptyHaltBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_1, BitVec.zero_add]
    have hEh_x10 : sEh.getReg .x10 = 0#64 := by
      simp only [sEh, openEmptyHaltBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hEh_x11 : sEh.getReg .x11 = 0#64 := by
      simp only [sEh, openEmptyHaltBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hreach : OpenReachLe (openPrologueBlock.length + (1 + (openEmptyHaltBlock.length + 1))) s0 (fun exec =>
        exec.exit = .success ∧ exec.oracleCalls = 0 ∧
        (exec.state.getReg .x11).toNat = (specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map trapSalt) lowSibs capSibs).length ∧
        (specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map trapSalt) lowSibs capSibs).length ≤ submission.sizes.proof ∧
        (∀ j (hj : j < (specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map trapSalt) lowSibs capSibs).length),
          exec.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
            (specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map trapSalt) lowSibs capSibs)[j]) ∧
        (positions.card = BATCH → exec.cycles ≤ 565000)) := by
      apply openReachLe_linear openPrologueBlock obm_prologue (by decide) (by decide) s0 hpc0
        (fun i hi => by simp only [openPrologueBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply openReachLe_single (.BNE .x27 .x0 0x0014#13) (by decide) odm_5_bne (by simp) sPro hPro_pc rfl
      apply openReachLe_linear openEmptyHaltBlock obm_empty_halt (by decide) (by decide) sBne hBne_pc
        (fun i hi => by simp only [openEmptyHaltBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply openReachLe_halt (by decide) odm_9_ecall sEh hEh_pc hEh_x5 hEh_x10
      have hB : BATCH = 128 := rfl
      rw [hproof_nil]
      refine ⟨rfl, rfl, ?_, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _), fun hb => by omega⟩
      simp only [hEh_x11, List.length_nil]; rfl
    exact hreach (submission.steps .opening) (by rw [hsteps_val]; decide)
  · have hk_pos : 1 ≤ sorted.length := by omega
    have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 10) := by
      have hne : sPro.getReg .x27 ≠ sPro.getReg .x0 := by
        rw [hPro_regs.2.2.2.2, getReg_x0]; exact o_bv64_ne (by omega) (by decide) hcard0
      have hne' : (sPro.getReg .x27 != sPro.getReg .x0) = true := bne_iff_ne.mpr hne
      simp only [sBne, execInstrBr, hne', ↓reduceIte, setPC_pc, hPro_pc]
      rw [show signExtend13 0x0014#13 = BitVec.ofNat 64 20 by decide, o_ofNat_add]
    let s1I := openPhase1InitBlock.foldl execInstrBr sBne
    have h1I_pc : s1I.pc = BitVec.ofNat 64 (0x1000 + 4 * 25) := by
      rw [pc_foldl_linear openPhase1InitBlock sBne (by decide), hBne_pc, ← BitVec.ofNat_add]; rfl
    have h1I_mem : ∀ a, s1I.getMem a = s0.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase1InitBlock sBne a (by decide) (by simp)).trans (hBne_mem a)
    have h1I_reg : ∀ r, r ∉ [.x6, .x18, .x19, .x20, .x23] → s1I.getReg r = sPro.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openPhase1InitBlock sBne r
        (reg_not_in_block openPhase1InitBlock [.x6, .x18, .x19, .x20, .x23] (by decide) r hr)).trans (hBne_reg r)
    have h1I_x18 : s1I.getReg .x18 = BitVec.ofNat 64 OPEN_SALT_BASE := by
      simp only [s1I, openPhase1InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hBne_reg, hPro_regs.1]
      decide
    have h1I_x19 : s1I.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX := by
      simp only [s1I, openPhase1InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have h1I_x23 : s1I.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT := by
      simp only [s1I, openPhase1InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have h1I_x20 : s1I.getReg .x20 = BitVec.ofNat 64 0 := by
      simp only [s1I, openPhase1InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    let p345Steps := 9226 + (182 * lowSibs.length + 2 +
      codecSteps sorted.length (mLow0 active0) (mLow5 active0) (mLow6 active0) capSibs.length)
    let totalSteps := openPrologueBlock.length + (1 + (openPhase1InitBlock.length +
      (99 * sorted.length + 17 + (openPhase2CostBin active0 0 CAP_START + 2 + p345Steps))))
    have hreach : OpenReachLe totalSteps s0 (fun exec =>
        exec.exit = .success ∧ exec.oracleCalls = 0 ∧
        (exec.state.getReg .x11).toNat = (specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map trapSalt) lowSibs capSibs).length ∧
        (specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map trapSalt) lowSibs capSibs).length ≤ submission.sizes.proof ∧
        (∀ j (hj : j < (specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map trapSalt) lowSibs capSibs).length),
          exec.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
            (specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map trapSalt) lowSibs capSibs)[j]) ∧
        (positions.card = BATCH → exec.cycles ≤ 565000)) := by
      apply openReachLe_linear openPrologueBlock obm_prologue (by decide) (by decide) s0 hpc0
        (fun i hi => by simp only [openPrologueBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply openReachLe_single (.BNE .x27 .x0 0x0014#13) (by decide) odm_5_bne (by simp) sPro hPro_pc rfl
      apply openReachLe_linear openPhase1InitBlock obm_p1_init (by decide) (by decide) sBne hBne_pc
        (fun i hi => by simp only [openPhase1InitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      refine openReachLe_mono (open_phase1_loop binTree capTree trapSalt sorted hsort hk_pos 0 sorted.length hk_pos (Nat.zero_add _)
        s1I h1I_pc ((h1I_reg .x9 (by decide)).trans hPro_regs.1) h1I_x18 h1I_x19 h1I_x20 h1I_x23
        ((h1I_reg .x24 (by decide)).trans hPro_regs.2.1)
        (by simpa using (h1I_reg .x25 (by decide)).trans hPro_regs.2.2.1)
        ((h1I_reg .x26 (by decide)).trans hPro_regs.2.2.2.1)
        (by rw [h1I_reg .x27 (by decide), hPro_regs.2.2.2.2, hcard_eq])
        (fun i hi => (h1I_mem _).trans (hidx_in i hi))
        (fun _ hi => absurd hi (Nat.not_lt_zero _))
        (fun _ hi => absurd hi (Nat.not_lt_zero _))
        (fun _ hi => absurd hi (Nat.not_lt_zero _))
        (fun h' hh' v hv => (read_digest_congr s1I s0 _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => h1I_mem _)).trans (htrap_bin h' hh' v hv))
        (fun l' hl' v hv => (read_digest_congr s1I s0 _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => h1I_mem _)).trans (htrap_cap l' hl' v hv))
        (fun i => ⟨fun b hb => (o_getByte_of_getMem_eq s1I s0 _ (h1I_mem _)).trans ((hsalt i).1 b hb),
          by rw [o_getByte_of_getMem_eq s1I s0 _ (h1I_mem _)]; exact (hsalt i).2⟩)) le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy1 : blockCycles openPrologueBlock = 5 := rfl
      have hcy2 : blockCycles openPhase1InitBlock = 15 := rfl
      simp only [hcy1, hcy2, instructionCycles, Execution.charge, Nat.zero_add]
      refine ⟨h1, h2, h4, hplen_le, h5, ?_⟩
      intro hbatch
      have hact_len : active0.length = BATCH := by simp [active0, hcard_eq, hbatch]
      have hp2 := openPhase2CostBin_batch_bound hact_len
      obtain ⟨ha1, ha12, hm0, hm5_hi, hm5_lo, hm64⟩ := batch_sibling_bounds hsort hact_lt hact_len
      have hB : BATCH = 128 := rfl
      change e.cycles ≤ 99 * sorted.length + 17 + (openPhase2CostBin active0 0 CAP_START + 2 +
        (9226 + (182 * lowSibs.length + 2 +
          codecCycles sorted.length (mLow0 active0) (mLow5 active0) (mLow6 active0) capSibs.length))) at h3
      rw [hml_eq, hmh_eq, hcard_eq, hbatch, hB, o_cap_eq] at h3
      rw [hB, o_cap_eq] at hp2
      unfold mLow codecCycles at h3
      have hq0 : 9 * (mLow0 active0 / 9) ≤ mLow0 active0 := Nat.mul_div_le _ _
      have hr0 : mLow0 active0 % 9 ≤ 8 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
      have hq5 : 15 * (mLow5 active0 / 15) ≤ mLow5 active0 := Nat.mul_div_le _ _
      have hr5 : mLow5 active0 % 15 ≤ 14 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
      have hq6 : 10 * (mLow6 active0 / 10) ≤ mLow6 active0 := Nat.mul_div_le _ _
      have hr6 : mLow6 active0 % 10 ≤ 9 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
      have hp5 : (5 * 128 + 7) / 8 = 80 := rfl
      have hp3 : 8 * ((3 * (mLow0 active0 + mLow5 active0 + mLow6 active0 + mLow5 active0 / 15) + 7) / 8) ≤
          3 * (mLow0 active0 + mLow5 active0 + mLow6 active0 + mLow5 active0 / 15) + 7 := Nat.mul_div_le _ _
      rw [hp5] at h3
      generalize mLow0 active0 / 9 = q0 at hq0 h3
      generalize mLow0 active0 % 9 = r0 at hr0 h3
      generalize mLow5 active0 / 15 = q5 at hq5 hp3 h3
      generalize mLow5 active0 % 15 = r5 at hr5 h3
      generalize mLow6 active0 / 10 = q6 at hq6 h3
      generalize mLow6 active0 % 10 = r6 at hr6 h3
      generalize (3 * (mLow0 active0 + mLow5 active0 + mLow6 active0 + q5) + 7) / 8 = p3 at hp3 h3
      clear hplen_eq hplen_le hbounds hidx_in htrap_bin htrap_cap hsalt hPro_mem hPro_regs hBne_mem hBne_reg h1I_mem h1I_reg h1I_x18 h1I_x19 h1I_x23 h1I_x20 h4 h5
      omega
    have hsteps_le : totalSteps ≤ submission.steps .opening := by
      have hp2 := openPhase2CostBin_universal_bound hsort hact_lt
      have hml_lt : lowSibs.length < LENGTH := by rw [hml_eq]; exact hbounds.1
      have hmh_lt : capSibs.length < 128 := by rw [hmh_eq]; have := hbounds.2.1; omega
      have hl1 : openPrologueBlock.length = 5 := rfl
      have hl2 : openPhase1InitBlock.length = 15 := rfl
      dsimp only [totalSteps, p345Steps, codecSteps]
      rw [hsteps_val, hl1, hl2]
      have hml_sum : mLow0 active0 + mLow5 active0 + mLow6 active0 = lowSibs.length := by
        rw [hml_eq]; rfl
      have hq0 : 9 * (mLow0 active0 / 9) ≤ mLow0 active0 := Nat.mul_div_le _ _
      have hr0 : mLow0 active0 % 9 ≤ 8 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
      have hq5 : 15 * (mLow5 active0 / 15) ≤ mLow5 active0 := Nat.mul_div_le _ _
      have hr5 : mLow5 active0 % 15 ≤ 14 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
      have hq6 : 10 * (mLow6 active0 / 10) ≤ mLow6 active0 := Nat.mul_div_le _ _
      have hr6 : mLow6 active0 % 10 ≤ 9 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
      generalize mLow0 active0 / 9 = q0 at hq0 ⊢
      generalize mLow0 active0 % 9 = r0 at hr0 ⊢
      generalize mLow5 active0 / 15 = q5 at hq5 ⊢
      generalize mLow5 active0 % 15 = r5 at hr5 ⊢
      generalize mLow6 active0 / 10 = q6 at hq6 ⊢
      generalize mLow6 active0 % 10 = r6 at hr6 ⊢
      clear hplen_eq hplen_le hbounds hidx_in htrap_bin htrap_cap hsalt hPro_mem hPro_regs hBne_mem hBne_reg h1I_mem h1I_reg h1I_x18 h1I_x19 h1I_x23 h1I_x20 hreach
      omega
    exact hreach (submission.steps .opening) hsteps_le

/-- Complete unified execution theorem for `submission.run .opening` on EVERY `(trapdoor, positions)`
(honest or adversarial). -/
theorem opening_exec_spec (trapdoor : BitVec (8 * submission.sizes.trapdoor))
    (positions : Positions) :
    let s0 := submission.initialState .opening (trapdoor, positions)
    let binTree := fun h u => readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot h u) 32
    let capTree := fun l u => readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) u) 32
    let trapSalt := fun i : Index => (readBuffer s0 (OPEN_SALT_BASE + 16 * i.val) 15).truncate 117
    let sorted := positions.sort (· ≤ ·)
    let active0 := sorted.map Fin.val
    let lowSibs := (collectSiblings binTree capTree active0).1
    let capSibs := (collectSiblings binTree capTree active0).2
    let proof := specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map trapSalt) lowSibs capSibs
    ∃ exec,
      submission.run .opening (trapdoor, positions) = pure exec ∧
      exec.exit = .success ∧
      exec.oracleCalls = 0 ∧
      submission.openingSucceeded exec = true ∧
      submission.readProof exec = proof ∧
      (exec.state.getReg .x11).toNat =
        expectedProofLen positions.card (mLow0 active0) (mLow5 active0) (mLow6 active0) (mHigh active0) ∧
      (positions.card = BATCH → exec.cycles ≤ 565000) := by
  let s0 := submission.initialState .opening (trapdoor, positions)
  let binTree := fun h u => readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot h u) 32
  let capTree := fun l u => readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) u) 32
  let trapSalt := fun i : Index => (readBuffer s0 (OPEN_SALT_BASE + 16 * i.val) 15).truncate 117
  have hpc0 : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 0) := rfl
  have hx12 : s0.getReg .x12 = BitVec.ofNat 64 OPEN_TRAP_BASE := by
    simp only [s0, Submission.initialState, getReg_setReg_if, reduceCtorEq, ↓reduceIte]; rfl
  have hx13 : s0.getReg .x13 = BitVec.ofNat 64 OPEN_IDX_BASE := by
    simp only [s0, Submission.initialState, getReg_setReg_if, reduceCtorEq, ↓reduceIte]; rfl
  have hx15 : s0.getReg .x15 = BitVec.ofNat 64 OPEN_PROOF_BASE := by
    simp only [s0, Submission.initialState, getReg_setReg_if, reduceCtorEq, ↓reduceIte]; rfl
  have hx16 : s0.getReg .x16 = BitVec.ofNat 64 positions.card := by
    simp only [s0, Submission.initialState, getReg_setReg_if, reduceCtorEq, ↓reduceIte]; rfl
  have hcard_eq : (positions.sort (· ≤ ·)).length = positions.card := Finset.length_sort (· ≤ ·)
  obtain ⟨exec, hrun, hexit, hcalls, hx11, hplen_le, hbytes, hbatch⟩ :=
    opening_run_from_state binTree capTree trapSalt positions s0 hpc0 hx12 hx13 hx15 hx16
      (fun i hi => opening_input_index_word trapdoor positions i (by rw [← hcard_eq]; exact hi))
      (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl)
      (fun i => ⟨fun b hb => o_readBuffer_salt117_byte s0 (OPEN_SALT_BASE + 16 * i.val) b hb,
        o_readBuffer_salt117_hi5 s0 (OPEN_SALT_BASE + 16 * i.val)⟩)
  have hsuc : submission.openingSucceeded exec = true := by
    simp only [Submission.openingSucceeded, hexit, beq_self_eq_true, Bool.true_and, decide_eq_true_eq, hx11]
    exact hplen_le
  let active0 := (positions.sort (· ≤ ·)).map Fin.val
  have hread : submission.readProof exec =
      specEncodeProof (mLow0 active0) (mLow5 active0) ((positions.sort (· ≤ ·)).map trapSalt)
        (collectSiblings binTree capTree active0).1
        (collectSiblings binTree capTree active0).2 := by
    simp only [Submission.readProof, hsuc, ↓reduceIte, hx11]
    apply List.ext_getElem
    · dsimp only [active0]; simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      exact hbytes j hj2
  have hml_eq : (collectSiblings binTree capTree active0).1.length = mLow active0 :=
    collectSiblings_low_length binTree capTree active0
  have hml_split : mLow0 active0 + mLow5 active0 ≤ (collectSiblings binTree capTree active0).1.length := by
    rw [hml_eq]; unfold mLow; omega
  have hml6_eq : (collectSiblings binTree capTree active0).1.length - mLow0 active0 - mLow5 active0 = mLow6 active0 := by
    rw [hml_eq]; unfold mLow; omega
  have hexp : (exec.state.getReg .x11).toNat =
      expectedProofLen positions.card (mLow0 active0) (mLow5 active0) (mLow6 active0) (mHigh active0) := by
    rw [hx11, specEncodeProof_length _ _ _ _ _ hml_split, List.length_map, hcard_eq, hml6_eq,
        collectSiblings_cap_length]
  have hrun_eq : submission.run .opening (trapdoor, positions) =
      execute (submission.image .opening) (submission.steps .opening) s0 true := by
    simp only [Submission.run, show (Program.opening != Program.check) = true from rfl, ↓reduceIte, s0]
  exact ⟨exec, hrun_eq.trans hrun, hexit, hcalls, hsuc, hread, hexp, hbatch⟩

private lemma open_honest_trapdoor_eq (compress : Compression) (perm : Perm) (message : Message) (salts : Index → Salt)
    (committedState : MachineState) (positions : Positions)
    (hhon : HonestCommitted compress perm message salts committedState) :
    let trapdoor := readBuffer committedState COMMIT_TRAP_BASE submission.sizes.trapdoor
    let s0 := submission.initialState .opening (trapdoor, positions)
    (∀ h < CAP_START, ∀ u < 2 ^ (DEPTH - h),
      readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot h u) 32 =
        treeNode compress (honestLeafFn compress perm message salts) h u) ∧
    (∀ l < 4, ∀ u < 2 ^ (8 - 2 * l),
      readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) u) 32 =
        cap4Node perm (treeNode compress (honestLeafFn compress perm message salts) CAP_START) l u) ∧
    (∀ i : Index, (readBuffer s0 (OPEN_SALT_BASE + 16 * i.val) 15).truncate 117 = salts i) := by
  dsimp only
  set trapdoor := readBuffer committedState COMMIT_TRAP_BASE submission.sizes.trapdoor
  set s0 := submission.initialState .opening (trapdoor, positions)
  have hL : LENGTH = 16777216 := rfl
  have hD : DEPTH = 24 := rfl
  have hC : CAP_START = 16 := rfl
  have hts : submission.sizes.trapdoor = 1342177280 := rfl
  have htl : submission.layout.trapdoor = OPEN_TRAP_BASE := rfl
  have htrap_byte : ∀ off < 1342177280,
      s0.getByte (BitVec.ofNat 64 (OPEN_TRAP_BASE + off)) =
        committedState.getByte (BitVec.ofNat 64 (COMMIT_TRAP_BASE + off)) := by
    intro off hoff
    have hlt : OPEN_TRAP_BASE + off < 2 ^ 64 := by unfold OPEN_TRAP_BASE; omega
    rw [initial_input_byte submission .opening (trapdoor, positions) _ hlt]
    have hin : submission.layout.trapdoor ≤ OPEN_TRAP_BASE + off ∧
        OPEN_TRAP_BASE + off < submission.layout.trapdoor + (8 * submission.sizes.trapdoor + 7) / 8 := by
      rw [htl, hts]; omega
    simp only [inputByte, Submission.inputBuffers, List.find?_cons, fixedBuffer, hin, and_self, decide_true]
    have hsub : OPEN_TRAP_BASE + off - submission.layout.trapdoor = off := by rw [htl]; omega
    rw [hsub]
    have h1 := read_buffer_byte committedState COMMIT_TRAP_BASE submission.sizes.trapdoor off (by rw [hts]; exact hoff)
    exact h1
  have hbin_eq : ∀ h < CAP_START, ∀ u < 2 ^ (DEPTH - h),
      readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot h u) 32 =
        treeNode compress (honestLeafFn compress perm message salts) h u := by
    intro h hh u hu
    have hsl : heapSlot h u < 2 * LENGTH := by
      unfold heapSlot
      have : 2 ^ (DEPTH - h) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
    rw [← hhon.2.1 h (by omega) u hu]
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have hb_lt : bit / 8 < 32 := by omega
    have hr1 := congrArg (fun b : Byte => b.getLsbD (bit % 8)) (read_buffer_byte s0 (OPEN_TRAP_BASE + 32 * heapSlot h u) 32 (bit / 8) hb_lt)
    have hr2 := congrArg (fun b : Byte => b.getLsbD (bit % 8)) (read_buffer_byte committedState (COMMIT_TRAP_BASE + 32 * heapSlot h u) 32 (bit / 8) hb_lt)
    simp only [BitVec.getLsbD_extractLsb', show bit % 8 < 8 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and,
      show 8 * (bit / 8) + bit % 8 = bit by omega] at hr1 hr2
    rw [hr1, hr2,
      show OPEN_TRAP_BASE + 32 * heapSlot h u + bit / 8 = OPEN_TRAP_BASE + (32 * heapSlot h u + bit / 8) by omega,
      show COMMIT_TRAP_BASE + 32 * heapSlot h u + bit / 8 = COMMIT_TRAP_BASE + (32 * heapSlot h u + bit / 8) by omega,
      htrap_byte (32 * heapSlot h u + bit / 8) (by omega)]
  have hcap_eq : ∀ l < 4, ∀ u < 2 ^ (8 - 2 * l),
      readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) u) 32 =
        cap4Node perm (treeNode compress (honestLeafFn compress perm message salts) CAP_START) l u := by
    intro l hl u hu
    have hsl : heapSlot (CAP_START + 2 * l) u < 2 * LENGTH := by
      unfold heapSlot
      have hpe : DEPTH - (CAP_START + 2 * l) = 8 - 2 * l := by rw [hD, hC]; omega
      have hpow : 2 ^ (8 - 2 * l) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      rw [hpe]; omega
    rw [← hhon.2.2.1 l hl u hu]
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have hb_lt : bit / 8 < 32 := by omega
    have hr1 := congrArg (fun b : Byte => b.getLsbD (bit % 8)) (read_buffer_byte s0 (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) u) 32 (bit / 8) hb_lt)
    have hr2 := congrArg (fun b : Byte => b.getLsbD (bit % 8)) (read_buffer_byte committedState (COMMIT_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) u) 32 (bit / 8) hb_lt)
    simp only [BitVec.getLsbD_extractLsb', show bit % 8 < 8 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and,
      show 8 * (bit / 8) + bit % 8 = bit by omega] at hr1 hr2
    rw [hr1, hr2,
      show OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) u + bit / 8 = OPEN_TRAP_BASE + (32 * heapSlot (CAP_START + 2 * l) u + bit / 8) by omega,
      show COMMIT_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) u + bit / 8 = COMMIT_TRAP_BASE + (32 * heapSlot (CAP_START + 2 * l) u + bit / 8) by omega,
      htrap_byte (32 * heapSlot (CAP_START + 2 * l) u + bit / 8) (by omega)]
  have hsalt_eq : ∀ i : Index,
      (readBuffer s0 (OPEN_SALT_BASE + 16 * i.val) 15).truncate 117 = salts i := by
    intro i
    have hi := i.isLt
    have hlow_bytes : ∀ b < 14,
        (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + b))).toNat =
          ((salts i).toNat / 2 ^ (8 * b)) % 256 := by
      intro b hb
      have hsb : OPEN_SALT_BASE + 16 * i.val + b = OPEN_TRAP_BASE + (64 * LENGTH + 16 * i.val + b) := by
        unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega
      have hcb : COMMIT_SALT_BASE + 16 * i.val + b = COMMIT_TRAP_BASE + (64 * LENGTH + 16 * i.val + b) := by
        unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega
      rw [hsb, htrap_byte (64 * LENGTH + 16 * i.val + b) (by omega), ← hcb]
      have hh := hhon.2.2.2 i b (by omega)
      simp only [maskSaltByte, hb, ↓reduceIte] at hh
      rw [hh]
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_append, Nat.zero_mod,
        Nat.zero_shiftLeft, Nat.zero_or, Nat.shiftRight_eq_div_pow]
    apply BitVec.eq_of_toNat_eq
    have hread15 : ((readBuffer s0 (OPEN_SALT_BASE + 16 * i.val) 15).truncate 117).toNat =
        (∑ j ∈ Finset.range 14, (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j))).toNat * 2 ^ (8 * j)) +
          ((s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + 14))).toNat % 32) * 2 ^ 112 := by
      have hrb : (readBuffer s0 (OPEN_SALT_BASE + 16 * i.val) 15).toNat =
          ∑ j ∈ Finset.range 15, (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j))).toNat * 2 ^ (8 * j) := by
        have h1 : ∀ (n : Nat), n ≤ 15 → (readBuffer s0 (OPEN_SALT_BASE + 16 * i.val) 15).toNat % 2 ^ (8 * n) =
            ∑ j ∈ Finset.range n, (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j))).toNat * 2 ^ (8 * j) := by
          intro n hn
          induction n with
          | zero => simp [Nat.mod_one]
          | succ m ihm =>
            rw [Finset.sum_range_succ, ← ihm (by omega)]
            have hbe := congrArg BitVec.toNat (read_buffer_byte s0 (OPEN_SALT_BASE + 16 * i.val) 15 m (by omega))
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at hbe
            rw [← hbe, Nat.mul_succ 8 m, Nat.pow_add, Nat.mod_mul, Nat.mul_comm (2 ^ (8 * m))]
        have h15 := h1 15 le_rfl
        rwa [Nat.mod_eq_of_lt (readBuffer s0 (OPEN_SALT_BASE + 16 * i.val) 15).isLt] at h15
      rw [BitVec.truncate, BitVec.toNat_setWidth, hrb, Finset.sum_range_succ]
      have hsum_lt : (∑ j ∈ Finset.range 14, (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j))).toNat * 2 ^ (8 * j)) < 2 ^ 112 := by
        have h1 : ∀ (n : Nat), (∑ j ∈ Finset.range n, (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j))).toNat * 2 ^ (8 * j)) < 2 ^ (8 * n) := by
          intro n; induction n with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ]
            have hlt256 : (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + m))).toNat < 256 := BitVec.isLt _
            have hmul : (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + m))).toNat * 2 ^ (8 * m) ≤ 255 * 2 ^ (8 * m) :=
              Nat.mul_le_mul_right _ (by omega)
            have hpow : 2 ^ (8 * (m + 1)) = 256 * 2 ^ (8 * m) := by rw [Nat.mul_succ, Nat.pow_add]; ring
            omega
        exact h1 14
      have h117 : (2 ^ 117 : Nat) = 32 * 2 ^ 112 := by decide
      rw [h117, show (8 * 14 : Nat) = 112 by decide]
      set S := ∑ j ∈ Finset.range 14, (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j))).toNat * 2 ^ (8 * j)
      set b14 := (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + 14))).toNat
      have hdiv : b14 = b14 % 32 + 32 * (b14 / 32) := by omega
      have hdecomp : S + b14 * 2 ^ 112 = (S + b14 % 32 * 2 ^ 112) + (b14 / 32) * (32 * 2 ^ 112) := by omega
      rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : S + b14 % 32 * 2 ^ 112 < 32 * 2 ^ 112)]
    rw [hread15]
    have hsum_salt : (∑ j ∈ Finset.range 14, (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j))).toNat * 2 ^ (8 * j)) =
        (salts i).toNat % 2 ^ 112 := by
      have h1 : ∀ (n : Nat), n ≤ 14 → (salts i).toNat % 2 ^ (8 * n) =
          ∑ j ∈ Finset.range n, (((salts i).toNat / 2 ^ (8 * j)) % 256) * 2 ^ (8 * j) := by
        intro n hn; induction n with
        | zero => simp [Nat.mod_one]
        | succ m ihm =>
          rw [Finset.sum_range_succ, ← ihm (by omega), Nat.mul_succ 8 m, Nat.pow_add, Nat.mod_mul, Nat.mul_comm (2 ^ (8 * m))]
      rw [h1 14 le_rfl]
      exact Finset.sum_congr rfl fun j hj => by rw [hlow_bytes j (Finset.mem_range.mp hj)]
    have hb14_eq : (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + 14))).toNat % 32 =
        (salts i).toNat / 2 ^ 112 := by
      have hsb : OPEN_SALT_BASE + 16 * i.val + 14 = OPEN_TRAP_BASE + (64 * LENGTH + 16 * i.val + 14) := by
        unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega
      have hcb : COMMIT_SALT_BASE + 16 * i.val + 14 = COMMIT_TRAP_BASE + (64 * LENGTH + 16 * i.val + 14) := by
        unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega
      rw [hsb, htrap_byte (64 * LENGTH + 16 * i.val + 14) (by omega), ← hcb]
      have hh := hhon.2.2.2 i 14 (by decide)
      simp only [maskSaltByte, show ¬(14 < 14) by decide, ↓reduceIte] at hh
      have hh' := congrArg BitVec.toNat hh
      rw [BitVec.toNat_and] at hh'
      have h31 : (committedState.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + 14))).toNat &&& (31#8).toNat =
          (committedState.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + 14))).toNat % 32 := by
        change _ &&& (2 ^ 5 - 1) = _ % 2 ^ 5
        exact Nat.and_two_pow_sub_one_eq_mod _ 5
      rw [h31] at hh'
      rw [hh']
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_append, Nat.zero_mod,
        Nat.zero_shiftLeft, Nat.zero_or, Nat.shiftRight_eq_div_pow]
      have hlt32 : (salts i).toNat / 2 ^ 112 < 32 := Nat.div_lt_of_lt_mul (by have := (salts i).isLt; omega)
      exact Nat.mod_eq_of_lt (by omega)
    rw [hsum_salt, hb14_eq, Nat.add_comm, Nat.mul_comm]
    exact Nat.div_add_mod (salts i).toNat (2 ^ 112)
  exact ⟨hbin_eq, hcap_eq, hsalt_eq⟩

private lemma sibs4At_lt {active0 : List Nat} (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (l : Nat) (hl : l < 4) :
    ∀ u ∈ sibs4At active0 l, u < 2 ^ (8 - 2 * l) := by
  have hact4 : ∀ w ∈ active4At active0 l, w < 2 ^ (8 - 2 * l) := active4At_lt hlt l (by omega)
  have hslot_mem : ∀ (t : Nat) (xs : List Nat) (z : Nat), z ∈ (slot4Consume t xs).1 → z = t := by
    intro t xs z hz
    cases xs with
    | nil => simp [slot4Consume] at hz; exact hz
    | cons x rest =>
      simp only [slot4Consume] at hz
      split_ifs at hz <;> simp at hz; exact hz
  have hgrp_mem : ∀ (g : Nat) (xs : List Nat) (z : Nat), z ∈ (group4Split g xs).1 → 4 * g ≤ z ∧ z < 4 * g + 4 := by
    intro g xs z hz
    unfold group4Split at hz; dsimp only at hz
    simp only [List.mem_append] at hz
    rcases hz with ((h0 | h1) | h2) | h3
    · have := hslot_mem _ _ _ h0; omega
    · have := hslot_mem _ _ _ h1; omega
    · have := hslot_mem _ _ _ h2; omega
    · have := hslot_mem _ _ _ h3; omega
  have hstep_mem : ∀ (n : Nat) (xs : List Nat), xs.length ≤ n → (∀ w ∈ xs, w < 2 ^ (8 - 2 * l)) →
      ∀ z ∈ (octopus4Step xs).2, z < 2 ^ (8 - 2 * l) := by
    intro n; induction n with
    | zero =>
      intro xs hlen _ z hz
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp [octopus4Step] at hz
    | succ m ih =>
      intro xs hlen hlt' z hz
      cases xs with
      | nil => simp [octopus4Step] at hz
      | cons a rest =>
        rw [octopus4Step_cons] at hz; dsimp only at hz
        rw [List.mem_append] at hz
        rcases hz with h1 | h2
        · have hg := hgrp_mem (a / 4) (a :: rest) z h1
          have ha := hlt' a (by simp)
          have hdiv4 : 2 ^ (8 - 2 * l) % 4 = 0 := by
            have : 8 - 2 * l = (6 - 2 * l) + 2 := by omega
            rw [this, Nat.pow_add]; omega
          omega
        · have hsub_lt := group4Split_lt a rest
          exact ih _ (by simp at hsub_lt hlen; omega)
            (fun w hw => hlt' w ((group4Split_sublist (a / 4) (a :: rest)).subset hw)) z h2
  exact hstep_mem (active4At active0 l).length (active4At active0 l) le_rfl hact4

private lemma sibsAt_lt {active0 : List Nat} (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (h : Nat) (hh : h < CAP_START) :
    ∀ u ∈ sibsAt active0 h, u < 2 ^ (DEPTH - h) := by
  have hact : ∀ w ∈ activeAt active0 h, w < 2 ^ (DEPTH - h) :=
    activeAt_lt hlt h (by rw [o_depth_eq, o_cap_eq] at *; omega)
  have hxor1_lt : ∀ a : Nat, a < 2 ^ (DEPTH - h) → a ^^^ 1 < 2 ^ (DEPTH - h) := by
    intro a ha
    have h1 : 1 < 2 ^ (DEPTH - h) := Nat.one_lt_two_pow (by rw [o_depth_eq, o_cap_eq] at *; omega)
    exact Nat.xor_lt_two_pow ha h1
  have hstep_mem : ∀ (n : Nat) (xs : List Nat), xs.length ≤ n → (∀ w ∈ xs, w < 2 ^ (DEPTH - h)) →
      ∀ z ∈ (octopusStep xs).2, z < 2 ^ (DEPTH - h) := by
    intro n; induction n with
    | zero =>
      intro xs hlen _ z hz
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp [octopusStep] at hz
    | succ m ih =>
      intro xs hlen hlt' z hz
      match xs with
      | [] => simp [octopusStep] at hz
      | [a] =>
        simp only [octopusStep, List.mem_singleton] at hz; subst hz
        exact hxor1_lt a (hlt' a (by simp))
      | a :: b :: rest =>
        simp only [octopusStep] at hz
        split_ifs at hz with hpair
        · exact ih rest (by simp at hlen; omega) (fun w hw => hlt' w (by simp [hw])) z hz
        · simp only [List.mem_cons] at hz
          rcases hz with rfl | hmem
          · exact hxor1_lt a (hlt' a (by simp))
          · exact ih (b :: rest) (by simp at hlen ⊢; omega) (fun w hw => hlt' w (by simp [hw])) z hmem
  exact hstep_mem (activeAt active0 h).length (activeAt active0 h) le_rfl hact

/-- Honest opening corollary: given any state satisfying `HonestCommitted` (from `commit_run_exists`),
feeding its serialized trapdoor into `submission.run .opening` produces `specOpen` byte-for-byte! -/
theorem opening_honest_eq (compress : Compression) (perm : Perm) (message : Message) (salts : Index → Salt)
    (committedState : MachineState) (positions : Positions)
    (hhon : HonestCommitted compress perm message salts committedState) :
    let trapdoor := readBuffer committedState COMMIT_TRAP_BASE submission.sizes.trapdoor
    ∃ exec,
      submission.run .opening (trapdoor, positions) = pure exec ∧
      exec.exit = .success ∧
      exec.oracleCalls = 0 ∧
      submission.openingSucceeded exec = true ∧
      submission.readProof exec = specOpen compress perm message salts positions ∧
      (positions.card = BATCH → exec.cycles ≤ 565000) := by
  let trapdoor := readBuffer committedState COMMIT_TRAP_BASE submission.sizes.trapdoor
  obtain ⟨exec, hrun, hexit, hcalls, hsuc, hread, _, hbatch⟩ := opening_exec_spec trapdoor positions
  obtain ⟨hbin_eq, hcap_eq, hsalt_eq⟩ := open_honest_trapdoor_eq compress perm message salts committedState positions hhon
  let s0 := submission.initialState .opening (trapdoor, positions)
  let active0 := (positions.sort (· ≤ ·)).map Fin.val
  have hact_lt : ∀ u ∈ active0, u < 2 ^ DEPTH := fun u hu => by
    rcases List.mem_map.mp hu with ⟨i, _, rfl⟩; exact i.isLt
  have hcoll_eq :
      collectSiblings
        (fun h u => readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot h u) 32)
        (fun l u => readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) u) 32)
        active0 =
      collectSiblings
        (treeNode compress (honestLeafFn compress perm message salts))
        (cap4Node perm (treeNode compress (honestLeafFn compress perm message salts) CAP_START))
        active0 := by
    dsimp only [collectSiblings]
    refine congrArg₂ Prod.mk ?_ ?_
    · refine congrArg₂ List.append ?_ ?_
      · apply List.flatMap_congr; intro h hh
        have hh' : h < CAP_START := List.mem_range.mp hh
        exact List.map_congr_left fun u hu => hbin_eq h hh' u (sibsAt_lt hact_lt h hh' u hu)
      · exact List.map_congr_left fun u hu => hcap_eq 0 (by decide) u (sibs4At_lt hact_lt 0 (by decide) u hu)
    · apply List.flatMap_congr; intro d hd
      have hd' : d < 3 := List.mem_range.mp hd
      exact List.map_congr_left fun u hu => hcap_eq (1 + d) (by omega) u (sibs4At_lt hact_lt (1 + d) (by omega) u hu)
  have hsalts_eq : (positions.sort (· ≤ ·)).map (fun i : Index => (readBuffer s0 (OPEN_SALT_BASE + 16 * i.val) 15).truncate 117) =
      (positions.sort (· ≤ ·)).map salts :=
    List.map_congr_left fun i _ => hsalt_eq i
  refine ⟨exec, hrun, hexit, hcalls, hsuc, ?_, hbatch⟩
  unfold specOpen
  dsimp only [active0] at hcoll_eq
  rw [hread, hsalts_eq, hcoll_eq]

end CommitGolfCandidate
