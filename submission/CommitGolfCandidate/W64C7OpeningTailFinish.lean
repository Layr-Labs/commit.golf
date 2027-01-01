import CommitGolfCandidate.W64C7OpeningTail

/-! # `W64-C7+d14+d8` opening tail finish: `prop_loop` → `capD8` → `capHi` → `flush_loop`

Starting from `LoopInv p heap s0 p.card bs s` (`pc = wordPC 4620`, `0 < p.card ≤ 128`),
runs `prop_loop_run` (`1782`) → `cap_loop_run 4631 256 512 37` → `cap_loop_run 4702 2 256 46`
→ `flush_loop_run` (`≤ 66`) within `10930 + fuel` steps:
- `z.exit = .success`, `z.cycles ≤ 9651`, `z.oracleCalls = 0`.
- Proof bytes (`p.card = 128`) `≤ 488 * 128 + (334 * 128 + 29888 + 7) / 8 = 71544`.
-/
namespace CommitGolfCandidate.W64C7.OpenTailFinish
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.OpenStream
open CommitGolfCandidate.W64C7.OpenLoops
open CommitGolfCandidate.W64C7.OpenBandB (nat_xor_one)
open CommitGolfCandidate.W64C7.OpenRun
open CommitGolfCandidate.W64C7.OpenTail

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits

/-- Exact mark agreement on `2 ≤ n < 512` after `prop_loop_run`. -/
private theorem prop_eq_markOf (ordered : List Index) (ms' : Nat → Bool)
    (hleaf : ∀ n, 256 ≤ n → n < 512 → ms' n = markOf ordered n)
    (hprop : ∀ n, 2 ≤ n → n < 256 → ms' n = (ms' (2 * n) || ms' (2 * n + 1))) :
    ∀ n, 2 ≤ n → n < 512 → ms' n = markOf ordered n := by
  have hall : ∀ (k : Nat) (n : Nat), 512 - n ≤ k → 2 ≤ n → n < 512 → ms' n = markOf ordered n := by
    intro k
    induction k with
    | zero => intro n h _ hhi; omega
    | succ k ih =>
      intro n h hlo hhi
      by_cases h256 : 256 ≤ n
      · exact hleaf n h256 hhi
      · rw [hprop n hlo (by omega), markOf_prop ordered n hlo (by omega),
            ih (2 * n) (by omega) (by omega) (by omega),
            ih (2 * n + 1) (by omega) (by omega) (by omega)]
  exact fun n hlo hhi => hall 512 n (by omega) hlo hhi

private theorem markedLeaves_congr (ms ms' : Nat → Bool)
    (hl : ∀ n, 256 ≤ n → n < 512 → ms n = ms' n) :
    markedLeaves ms 8 1 = markedLeaves ms' 8 1 := by
  have hgen : ∀ h u, 256 ≤ u * 2 ^ h → (u + 1) * 2 ^ h ≤ 512 →
      markedLeaves ms h u = markedLeaves ms' h u := by
    intro h
    induction h with
    | zero =>
      intro u hlo hhi
      simp only [pow_zero, Nat.mul_one] at hlo hhi
      simp [markedLeaves, hl u hlo (by omega)]
    | succ h ih =>
      intro u hlo hhi
      simp only [markedLeaves]
      have h1 : (2 * u) * 2 ^ h = u * 2 ^ (h + 1) := by ring
      have h2 : (2 * u + 1) * 2 ^ h = u * 2 ^ (h + 1) + 2 ^ h := by ring
      have h3 : (2 * u + 1 + 1) * 2 ^ h = (u + 1) * 2 ^ (h + 1) := by ring
      have hp : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      rw [ih (2 * u) (by linarith) (by linarith),
          ih (2 * u + 1) (by linarith) (by linarith)]
  exact hgen 8 1 (by decide) (by decide)

private theorem align_le_self (a : Nat) (ha : a < 2 ^ 64) :
    (alignToDword (BitVec.ofNat 64 a)).toNat ≤ a := by
  change (BitVec.ofNat 64 a &&& BitVec.ofNat 64 (2 ^ 64 - 8)).toNat ≤ a
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  exact Nat.and_le_left

private theorem align_ne_of_lt (m out : Nat) (hm : m < 2 ^ 64) (ho : out < 2 ^ 64) (hlt : m < out) :
    alignToDword (BitVec.ofNat 64 m) ≠ BitVec.ofNat 64 out := by
  intro eq; have hv := congrArg BitVec.toNat eq
  have hle := align_le_self m hm
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho] at hv
  omega

private theorem execute_split_unfinished (im : Image) (a b : Nat) (s t : MachineState) (c q : Nat)
    (h : execute im a s true = Pure.pure ⟨.unfinished, t, c, q⟩) :
    execute im (a + b) s true =
      (do let z ← execute im b t true; return z.charge c q) := by
  rw [CommitGolfCandidate.execute_add im a b s true, h, pure_bind]
  simp [CommitGolfCandidate.resume]

private theorem cap_run_split (startPC lo hi tailW : Nat)
    (hlo : 2 ≤ lo) (hhi : hi ≤ 512) (hlohi : lo < hi) (hlo_lt : lo < 2048) (hhi_lt : hi < 2048)
    (ht1 : 1 ≤ tailW) (ht46 : tailW ≤ 46)
    (hf : ∀ j < 70, ∀ x, x.pc = wordPC (startPC + j) →
      fetch img x = some (.base ((capInstrs lo hi tailW).getD j .EBREAK)))
    (mBase hBase outBase : Nat) (ms : Nat → Bool) (heap : Nat → BitVec 256) (bs0 : List Bool)
    (hmfit : mBase + 512 ≤ MEMORY_BYTES) (hm_even : mBase % 2 = 0) (hhfit : hBase + 32 * 512 ≤ MEMORY_BYTES)
    (hhalign : hBase % 8 = 0) (hdisj_mh : mBase + 512 ≤ outBase) (hdisj_hh : hBase + 32 * 512 ≤ outBase)
    (hfit_out : outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) + 64 ≤ MEMORY_BYTES)
    (s : MachineState) (hb0 : BitBuf s outBase bs0)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 mBase) (h25 : s.getReg .x25 = BitVec.ofNat 64 hBase)
    (hmark : ∀ n, lo ≤ n → n < hi → s.getByte (BitVec.ofNat 64 (mBase + n)) = if ms n then 1 else 0)
    (hmark_sib : ∀ n, lo ≤ n → n < hi → s.getByte (BitVec.ofNat 64 (mBase + (n ^^^ 1))) = if ms (n ^^^ 1) then 1 else 0)
    (hheap : ∀ n, lo ≤ n → n < hi → ∀ k < 4,
      s.getMem (BitVec.ofNat 64 (hBase + 32 * n + 8 * k)) = (heap n).extractLsb' (64 * k) 64)
    (hpc : s.pc = wordPC startPC) (budget fuel : Nat) (hbud : 2 + capRangeCost ms lo hi ≤ budget) :
    ∃ t : MachineState, ∃ cyc : Nat,
      cyc ≤ 2 + capRangeCost ms lo hi ∧
      execute img (budget + fuel) s true =
        (do let z ← execute img (budget - cyc + fuel) t true; return z.charge cyc 0) ∧
      BitBuf t outBase (bs0 ++ capRangeBits ms heap (192 + tailW) lo hi) ∧
      t.pc = wordPC (startPC + 70) ∧
      (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x6 → q ≠ .x7 → q ≠ .x18 → q ≠ .x20 →
        q ≠ .x28 → q ≠ .x30 → q ≠ .x31 → t.getReg q = s.getReg q) ∧
      (∀ a : Word, (a.toNat < outBase ∨ outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) ≤ a.toNat) →
        t.getMem a = s.getMem a) := by
  obtain ⟨t, cyc, hcyc, hr0, hb, hp, hrg, hm⟩ :=
    cap_loop_run startPC lo hi tailW hlo hhi hlohi hlo_lt hhi_lt ht1 ht46 hf
      mBase hBase outBase ms heap bs0 hmfit hm_even hhfit hhalign hdisj_mh hdisj_hh hfit_out
      s hb0 h26 h25 hmark hmark_sib hheap hpc 0
  have hzero : execute img cyc s true = Pure.pure ⟨.unfinished, t, cyc, 0⟩ := by
    rw [show cyc = cyc + 0 by omega, hr0]; simp [execute, Execution.charge]
  have hsplit := execute_split_unfinished img cyc (budget - cyc + fuel) s t cyc 0 hzero
  rw [show cyc + (budget - cyc + fuel) = budget + fuel by omega] at hsplit
  exact ⟨t, cyc, hcyc, hsplit, hb, hp, hrg, hm⟩

/-- Tail execution: `4620` (`prop`) → `4631` (`capD8`) → `4702` (`capHi`) → `4773` (`flush`) → exit. -/
theorem c7_tail_run (p : Positions) (nz : 0 < p.card) (hK : p.card ≤ 128) (heap : Nat → BitVec 256)
    (s0 s : MachineState) (bs : List Bool) (inv : LoopInv p heap s0 p.card bs s) (fuel : Nat) :
    let ordered := p.sort (· ≤ ·)
    let streamBits := bs ++ (capD8Nodes ordered).flatMap (fun n => bitsOfNat 229 (heap n).toNat) ++
      (capHiNodes ordered).flatMap (fun n => bitsOfNat 238 (heap n).toNat)
    ∃ z : Execution,
      execute img (10547 + fuel) s true = Pure.pure z ∧
      z.exit = .success ∧
      z.cycles ≤ 9651 ∧
      z.oracleCalls = 0 ∧
      z.state.getReg .x11 = BitVec.ofNat 64 (488 * p.card + (packBitsLE streamBits).length) ∧
      (packBitsLE streamBits).length ≤ (334 * p.card + 29888 + 7) / 8 ∧
      (∀ j, j < (packBitsLE streamBits).length →
        z.state.getByte (BitVec.ofNat 64 (proofBaseC7 + 488 * p.card + j)) =
          (packBitsLE streamBits).getD j 0) ∧
      (∀ j, j < 488 * p.card →
        z.state.getByte (BitVec.ofNat 64 (proofBaseC7 + j)) =
          s.getByte (BitVec.ofNat 64 (proofBaseC7 + j))) := by
  let ordered := p.sort (· ≤ ·)
  let outBase := proofBaseC7 + 488 * p.card
  have hord_len : ordered.length = p.card := Finset.length_sort _
  have hord_pos : 0 < ordered.length := by omega
  have hord_le : ordered.length ≤ 128 := by omega
  have hpc0 : s.pc = wordPC 4620 := by simpa only [lt_irrefl, ite_false] using inv.pc
  have hpb_le : proofBaseC7 ≤ outBase := by omega
  have hMB : MEMORY_BYTES = 2 ^ 36 := by unfold MEMORY_BYTES; decide
  have hfit_d8 : outBase + 8 * ((bs.length + 238 * (512 - 256) + 63) / 64) + 64 ≤ MEMORY_BYTES := by
    have := inv.bs_len; dsimp only [outBase]; unfold proofBaseC7; omega
  -- 1. prop_loop_run (`4620 → 4631`, 1782 cyc)
  have hleaf0 : ∀ n, 256 ≤ n → n < 512 →
      s.getByte (BitVec.ofNat 64 (4096 + n)) = if markOf ordered n then 1 else 0 := by
    intro n h1 h2
    have := inv.marks (n - 256) (by omega)
    rw [show 4096 + 256 + (n - 256) = 4096 + n by omega,
        show 256 + (n - 256) = n by omega,
        show ordered.take p.card = ordered by rw [← hord_len]; exact List.take_length] at this
    exact this
  obtain ⟨t1, ms', hrun1, hpc1, hleaf1, hprop1, hmarks1, hreg1, hmem1⟩ :=
    prop_loop_run s 4096 (by omega) inv.x26 inv.x23 hpc0 (markOf ordered) hleaf0 (9148 + fuel)
  have hmark_all : ∀ n, 2 ≤ n → n < 512 → ms' n = markOf ordered n :=
    prop_eq_markOf ordered ms' hleaf1 hprop1
  have hmk_eq : markedLeaves ms' 8 1 = markedLeaves (markOf ordered) 8 1 :=
    markedLeaves_congr ms' (markOf ordered) hleaf1
  have hmk_pos : 0 < markedLeaves ms' 8 1 := by rw [hmk_eq]; exact markOf_eq_pos ordered hord_pos
  have hmk_le : markedLeaves ms' 8 1 ≤ 128 := by rw [hmk_eq]; exact (markedLeaves_le_card ordered).trans hord_le
  have hcost_tot : capRangeCost ms' 256 512 + capRangeCost ms' 2 256 ≤ 8182 := by
    rw [cap_cost_split ms']; exact cap_cost_total_le_8182 ms' hprop1 hmk_le hmk_pos
  have hbuf1 : BitBuf t1 outBase bs := by
    refine ⟨inv.buf.aligned, inv.buf.fit,
      (hreg1 .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.buf.x20,
      (hreg1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.buf.x1,
      (hreg1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.buf.x4, ?_⟩
    intro k hk
    rw [hmem1 _ (fun m _ hm2 => align_ne_of_lt (4096 + m) (outBase + 8 * k)
      (by omega) (by dsimp only [outBase]; unfold proofBaseC7; have := inv.bs_len; omega)
      (by dsimp only [outBase]; unfold proofBaseC7; omega))]
    exact inv.buf.mem k hk
  have hheap1 : ∀ n, 2 ≤ n → n < 512 → ∀ k < 4,
      t1.getMem (BitVec.ofNat 64 (4294971424 + 32 * n + 8 * k)) = (heap n).extractLsb' (64 * k) 64 := by
    intro n h1 h2 k hk
    rw [hmem1 _ (fun m _ hm2 => align_ne_of_lt (4096 + m) (4294971424 + 32 * n + 8 * k)
      (by omega) (by omega) (by omega))]
    exact inv.heap_words n (by omega) (by omega) k hk
  have hmark_sib1 : ∀ n, 2 ≤ n → n < 512 →
      t1.getByte (BitVec.ofNat 64 (4096 + (n ^^^ 1))) = if ms' (n ^^^ 1) then 1 else 0 := by
    intro n h1 h2
    have hx : 2 ≤ n ^^^ 1 ∧ n ^^^ 1 < 512 := by rw [nat_xor_one]; split <;> omega
    exact hmarks1 (n ^^^ 1) hx.1 hx.2
  -- 2. capD8 (`4631 → 4702`)
  let bs1 := bs ++ capRangeBits ms' heap 229 256 512
  let bs2 := bs1 ++ capRangeBits ms' heap 238 2 256
  have hbits_eq := capRangeBits_eq_nodes ms' heap ordered hmark_all
  have hstream_eq : bs2 = bs ++ (capD8Nodes ordered).flatMap (fun n => bitsOfNat 229 (heap n).toNat) ++
      (capHiNodes ordered).flatMap (fun n => bitsOfNat 238 (heap n).toNat) := by
    dsimp only [bs2, bs1]; rw [hbits_eq.1, hbits_eq.2]
  have hlen_cap1 : bs1.length ≤ bs.length + 238 * 256 := by
    dsimp only [bs1]; rw [List.length_append, capRangeBits_length]
    have hfl : ((List.range (512 - 256)).map (· + 256) |>.filter (fun n => !ms' n && ms' (n ^^^ 1))).length ≤ 256 :=
      (List.length_filter_le _ _).trans (by simp)
    omega
  have hlen_cap2 : bs2.length ≤ bs.length + 29888 := by
    dsimp only [bs2, bs1]; simp only [List.length_append, capRangeBits_length]
    have hsb := cap_bits_split ms'
    have hbt := cap_bits_total_le_29888 ms' hprop1 hmk_le hmk_pos
    rw [show (512 - 256 : Nat) = 256 by decide, show (256 - 2 : Nat) = 254 by decide]
    omega
  have hfit_hi : outBase + 8 * ((bs1.length + 238 * (256 - 2) + 63) / 64) + 64 ≤ MEMORY_BYTES := by
    have := inv.bs_len; dsimp only [outBase]; unfold proofBaseC7; omega
  obtain ⟨t2, cyc2, hcyc2, hrun2, hbuf2, hpc2, hreg2, hmem2⟩ :=
    cap_run_split 4633 256 512 37 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) fetch_capD8 4096 4294971424 outBase ms' heap bs
      (by omega) (by decide) (by omega) (by decide) (by dsimp only [outBase]; unfold proofBaseC7; omega)
      (by dsimp only [outBase]; unfold proofBaseC7; omega) hfit_d8 t1 hbuf1
      ((hreg1 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x26)
      ((hreg1 .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x25)
      (fun n h1 h2 => hmarks1 n (by omega) h2)
      (fun n h1 h2 => hmark_sib1 n (by omega) h2)
      (fun n h1 h2 k hk => hheap1 n (by omega) h2 k hk)
      hpc1 9148 fuel (by omega)
  have hmem_byte_t2 (a : Nat) (ha : a < outBase) :
      t2.getByte (BitVec.ofNat 64 a) = t1.getByte (BitVec.ofNat 64 a) := by
    unfold MachineState.getByte
    have halt : (alignToDword (BitVec.ofNat 64 a)).toNat < outBase :=
      (align_le_self a (by omega)).trans_lt ha
    rw [hmem2 _ (Or.inl halt)]
  -- 3. capHi (`4702 → 4773`)
  have hbud3 : 2 + capRangeCost ms' 2 256 ≤ 9148 - cyc2 := by omega
  obtain ⟨t3, cyc3, hcyc3, hrun3, hbuf3, hpc3, hreg3, hmem3⟩ :=
    cap_run_split 4703 2 256 46 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) fetch_capHi 4096 4294971424 outBase ms' heap bs1
      (by omega) (by decide) (by omega) (by decide) (by dsimp only [outBase]; unfold proofBaseC7; omega)
      (by dsimp only [outBase]; unfold proofBaseC7; omega) hfit_hi t2 hbuf2
      ((hreg2 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hreg1 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x26))
      ((hreg2 .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hreg1 .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x25))
      (fun n h1 h2 => (hmem_byte_t2 (4096 + n) (by dsimp only [outBase]; unfold proofBaseC7; omega)).trans (hmarks1 n h1 (by omega)))
      (fun n h1 h2 => (hmem_byte_t2 (4096 + (n ^^^ 1)) (by rw [nat_xor_one]; dsimp only [outBase]; unfold proofBaseC7; split <;> omega)).trans (hmark_sib1 n h1 (by omega)))
      (fun n h1 h2 k hk => by
        rw [hmem2 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp only [outBase]; unfold proofBaseC7; omega))]
        exact hheap1 n h1 (by omega) k hk)
      hpc2 (9148 - cyc2) fuel hbud3
  -- 4. flush_loop_run (`4773 → exit`)
  have h15_3 : t3.getReg .x15 = BitVec.ofNat 64 proofBaseC7 :=
    (hreg3 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hreg2 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hreg1 .x15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x15))
  obtain ⟨z, hrun4, hex, hcycz, hcallz, hx11z, hbytesz, hmem4⟩ :=
    flush_loop_run t3 outBase proofBaseC7 bs2 hbuf3 h15_3 hpb_le hpc3 (9148 - cyc2 - cyc3 - 66 + fuel)
  have hfull : execute img (10547 + fuel) s true = Pure.pure (z.charge (1399 + cyc2 + cyc3) 0) := by
    rw [show 10547 + fuel = 1399 + (9148 + fuel) by omega, hrun1, hrun2, hrun3,
        show 9148 - cyc2 - cyc3 + fuel = 66 + (9148 - cyc2 - cyc3 - 66 + fuel) by omega, hrun4]
    simp only [pure_bind]
    apply congrArg Pure.pure
    cases z; simp [Execution.charge]; omega
  refine ⟨z.charge (1399 + cyc2 + cyc3) 0, hfull, hex, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcc : (z.charge (1399 + cyc2 + cyc3) 0).cycles = z.cycles + (1399 + cyc2 + cyc3) := by cases z; simp [Execution.charge]; exact Nat.add_comm _ _
    omega
  · have hco : (z.charge (1399 + cyc2 + cyc3) 0).oracleCalls = z.oracleCalls := by cases z; simp [Execution.charge]
    rw [hco]; exact hcallz
  · rw [← hstream_eq]; exact hx11z.trans (congrArg (BitVec.ofNat 64) (by dsimp only [outBase]; omega))
  · rw [← hstream_eq, packBitsLE_length]
    have hbl := inv.bs_len
    have hcap := hlen_cap2
    exact Nat.div_le_div_right (by omega)
  · intro j hj
    rw [← hstream_eq] at hj ⊢
    exact hbytesz j hj
  · intro j hj
    have ha_lt : proofBaseC7 + j < outBase := by dsimp only [outBase]; omega
    have ha_hi : proofBaseC7 + j < 2 ^ 64 := by dsimp only [outBase] at ha_lt; unfold proofBaseC7 at ha_lt ⊢; have := inv.card_le; omega
    have halt : (alignToDword (BitVec.ofNat 64 (proofBaseC7 + j))).toNat < outBase :=
      (align_le_self (proofBaseC7 + j) ha_hi).trans_lt ha_lt
    have hge_al : 4608 ≤ (alignToDword (BitVec.ofNat 64 (proofBaseC7 + j))).toNat := by
      have hpb_eq : proofBaseC7 = 13824430176 := rfl
      have h1 : proofBaseC7 ≤ (alignToDword (BitVec.ofNat 64 (proofBaseC7 + j))).toNat := by
        have hbv : alignToDword (BitVec.ofNat 64 (proofBaseC7 + j)) = BitVec.ofNat 64 (((proofBaseC7 + j) / 8) * 8) := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hmask : (~~~(7#64)).getLsbD i = decide (3 ≤ i) := by
            simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
            have : (7#64).getLsbD i = decide (i < 3) := by
              rw [BitVec.getLsbD_ofNat]; simp only [hi, decide_true, Bool.true_and]
              by_cases h3 : i < 3
              · interval_cases i <;> decide
              · simp [h3]; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 7 < 2^3) (Nat.pow_le_pow_right (by norm_num) (by omega)))
            rw [this]; by_cases h3 : i < 3 <;> simp [h3, show (3 ≤ i ↔ ¬ i < 3) by omega]
          change (BitVec.ofNat 64 (proofBaseC7 + j) &&& ~~~(7#64)).getLsbD i = _
          rw [BitVec.getLsbD_and, hmask, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
          simp only [hi, decide_true, Bool.true_and]
          by_cases h3 : i < 3
          · have : (((proofBaseC7 + j) / 8) * 8).testBit i = false := by
              rw [show ((proofBaseC7 + j) / 8) * 8 = ((proofBaseC7 + j) / 8) <<< 3 by rw [Nat.shiftLeft_eq], Nat.testBit_shiftLeft]
              simp [h3]
            simp [show ¬ 3 ≤ i by omega, this]
          · have : (((proofBaseC7 + j) / 8) * 8).testBit i = (proofBaseC7 + j).testBit i := by
              rw [show ((proofBaseC7 + j) / 8) * 8 = ((proofBaseC7 + j) >>> 3) <<< 3 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow],
                  Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
              simp [show 3 ≤ i by omega, show 3 + (i - 3) = i by omega]
            simp [show 3 ≤ i by omega, this]
        rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rw [hpb_eq] at ha_hi ⊢; omega
      have h1' : 13824430176 ≤ (alignToDword (BitVec.ofNat 64 (proofBaseC7 + j))).toNat := by
        rw [← hpb_eq]; exact h1
      exact Nat.le_trans (by decide : 4608 ≤ 13824430176) h1'
    have hch : (z.charge (1399 + cyc2 + cyc3) 0).state = z.state := by cases z; rfl
    change (z.charge (1399 + cyc2 + cyc3) 0).state.getByte _ = _
    rw [hch]; unfold MachineState.getByte
    rw [hmem4 _ halt, hmem3 _ (Or.inl halt), hmem2 _ (Or.inl halt)]
    rw [hmem1 _ (fun m _ hm2 => fun eq => by
      have hv := congrArg BitVec.toNat eq
      have hle := align_le_self (4096 + m) (by omega)
      rw [hv] at hle
      exact absurd (Nat.le_trans hge_al hle) (by omega))]


private theorem capRangeCost_le_52 (ms : Nat → Bool) (lo hi : Nat) :
    capRangeCost ms lo hi ≤ 52 * (hi - lo) := by
  unfold capRangeCost
  have hsum : ∀ (xs : List Nat), (xs.map (capNodeCost ms)).sum ≤ 52 * xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 : capNodeCost ms x ≤ 52 := by unfold capNodeCost; split <;> (try split) <;> omega
      omega
  have := hsum ((List.range (hi - lo)).map (· + lo))
  simpa [List.length_map, List.length_range] using this

/-- Unconditional tail run for ANY `p : Positions` (`0 < p.card ≤ 16777216`).
    Reuses `capRangeCost ≤ 52 * count` (total budget `27989`), `capBits ≤ 119076` bits,
    giving `proofBytes ≤ 8,887,748,765 ≤ 8,959,041,024 = sizes.proof`. -/
theorem c7_tail_run_any (p : Positions) (nz : 0 < p.card) (heap : Nat → BitVec 256)
    (s0 s : MachineState) (bs : List Bool) (inv : LoopInv p heap s0 p.card bs s) (fuel : Nat) :
    let ordered := p.sort (· ≤ ·)
    let streamBits := bs ++ (capD8Nodes ordered).flatMap (fun n => bitsOfNat 229 (heap n).toNat) ++
      (capHiNodes ordered).flatMap (fun n => bitsOfNat 238 (heap n).toNat)
    ∃ z : Execution,
      execute img (27989 + fuel) s true = Pure.pure z ∧
      z.exit = .success ∧
      z.cycles ≤ 27989 ∧
      z.oracleCalls = 0 ∧
      z.state.getReg .x11 = BitVec.ofNat 64 (488 * p.card + (packBitsLE streamBits).length) ∧
      (packBitsLE streamBits).length ≤ (334 * p.card + 119076 + 7) / 8 ∧
      (∀ j, j < (packBitsLE streamBits).length →
        z.state.getByte (BitVec.ofNat 64 (proofBaseC7 + 488 * p.card + j)) =
          (packBitsLE streamBits).getD j 0) ∧
      (∀ j, j < 488 * p.card →
        z.state.getByte (BitVec.ofNat 64 (proofBaseC7 + j)) =
          s.getByte (BitVec.ofNat 64 (proofBaseC7 + j))) := by
  let ordered := p.sort (· ≤ ·)
  let outBase := proofBaseC7 + 488 * p.card
  have hK : p.card ≤ 16777216 := inv.card_le
  have hord_len : ordered.length = p.card := Finset.length_sort _
  have hpc0 : s.pc = wordPC 4620 := by simpa only [lt_irrefl, ite_false] using inv.pc
  have hpb_le : proofBaseC7 ≤ outBase := by omega
  have hMB : MEMORY_BYTES = 2 ^ 36 := by unfold MEMORY_BYTES; decide
  have hfit_d8 : outBase + 8 * ((bs.length + 238 * (512 - 256) + 63) / 64) + 64 ≤ MEMORY_BYTES := by
    have := inv.bs_len; dsimp only [outBase]; unfold proofBaseC7; omega
  have hleaf0 : ∀ n, 256 ≤ n → n < 512 →
      s.getByte (BitVec.ofNat 64 (4096 + n)) = if markOf ordered n then 1 else 0 := by
    intro n h1 h2
    have := inv.marks (n - 256) (by omega)
    rw [show 4096 + 256 + (n - 256) = 4096 + n by omega,
        show 256 + (n - 256) = n by omega,
        show ordered.take p.card = ordered by rw [← hord_len]; exact List.take_length] at this
    exact this
  obtain ⟨t1, ms', hrun1, hpc1, hleaf1, hprop1, hmarks1, hreg1, hmem1⟩ :=
    prop_loop_run s 4096 (by omega) inv.x26 inv.x23 hpc0 (markOf ordered) hleaf0 (26590 + fuel)
  have hmark_all : ∀ n, 2 ≤ n → n < 512 → ms' n = markOf ordered n :=
    prop_eq_markOf ordered ms' hleaf1 hprop1
  have hcost_tot : capRangeCost ms' 256 512 + capRangeCost ms' 2 256 ≤ 26520 := by
    have h1 := capRangeCost_le_52 ms' 256 512
    have h2 := capRangeCost_le_52 ms' 2 256
    omega
  have hbuf1 : BitBuf t1 outBase bs := by
    refine ⟨inv.buf.aligned, inv.buf.fit,
      (hreg1 .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.buf.x20,
      (hreg1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.buf.x1,
      (hreg1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.buf.x4, ?_⟩
    intro k hk
    rw [hmem1 _ (fun m _ hm2 => align_ne_of_lt (4096 + m) (outBase + 8 * k)
      (by omega) (by dsimp only [outBase]; unfold proofBaseC7; have := inv.bs_len; omega)
      (by dsimp only [outBase]; unfold proofBaseC7; omega))]
    exact inv.buf.mem k hk
  have hheap1 : ∀ n, 2 ≤ n → n < 512 → ∀ k < 4,
      t1.getMem (BitVec.ofNat 64 (4294971424 + 32 * n + 8 * k)) = (heap n).extractLsb' (64 * k) 64 := by
    intro n h1 h2 k hk
    rw [hmem1 _ (fun m _ hm2 => align_ne_of_lt (4096 + m) (4294971424 + 32 * n + 8 * k)
      (by omega) (by omega) (by omega))]
    exact inv.heap_words n (by omega) (by omega) k hk
  have hmark_sib1 : ∀ n, 2 ≤ n → n < 512 →
      t1.getByte (BitVec.ofNat 64 (4096 + (n ^^^ 1))) = if ms' (n ^^^ 1) then 1 else 0 := by
    intro n h1 h2
    have hx : 2 ≤ n ^^^ 1 ∧ n ^^^ 1 < 512 := by rw [nat_xor_one]; split <;> omega
    exact hmarks1 (n ^^^ 1) hx.1 hx.2
  let bs1 := bs ++ capRangeBits ms' heap 229 256 512
  let bs2 := bs1 ++ capRangeBits ms' heap 238 2 256
  have hbits_eq := capRangeBits_eq_nodes ms' heap ordered hmark_all
  have hstream_eq : bs2 = bs ++ (capD8Nodes ordered).flatMap (fun n => bitsOfNat 229 (heap n).toNat) ++
      (capHiNodes ordered).flatMap (fun n => bitsOfNat 238 (heap n).toNat) := by
    dsimp only [bs2, bs1]; rw [hbits_eq.1, hbits_eq.2]
  have hlen_cap1 : bs1.length ≤ bs.length + 229 * 256 := by
    dsimp only [bs1]; rw [List.length_append, capRangeBits_length]
    have hfl : ((List.range (512 - 256)).map (· + 256) |>.filter (fun n => !ms' n && ms' (n ^^^ 1))).length ≤ 256 :=
      (List.length_filter_le _ _).trans (by simp)
    omega
  have hlen_cap2 : bs2.length ≤ bs.length + 119076 := by
    change (bs1 ++ capRangeBits ms' heap 238 2 256).length ≤ bs.length + 119076
    rw [List.length_append, capRangeBits_length]
    have hfl2 : ((List.range (256 - 2)).map (· + 2) |>.filter (fun n => !ms' n && ms' (n ^^^ 1))).length ≤ 254 :=
      (List.length_filter_le _ _).trans (by simp)
    omega
  have hfit_hi : outBase + 8 * ((bs1.length + 238 * (256 - 2) + 63) / 64) + 64 ≤ MEMORY_BYTES := by
    have := inv.bs_len; dsimp only [outBase]; unfold proofBaseC7; omega
  obtain ⟨t2, cyc2, hcyc2, hrun2, hbuf2, hpc2, hreg2, hmem2⟩ :=
    cap_run_split 4633 256 512 37 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) fetch_capD8 4096 4294971424 outBase ms' heap bs
      (by omega) (by decide) (by omega) (by decide) (by dsimp only [outBase]; unfold proofBaseC7; omega)
      (by dsimp only [outBase]; unfold proofBaseC7; omega) hfit_d8 t1 hbuf1
      ((hreg1 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x26)
      ((hreg1 .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x25)
      (fun n h1 h2 => hmarks1 n (by omega) h2)
      (fun n h1 h2 => hmark_sib1 n (by omega) h2)
      (fun n h1 h2 k hk => hheap1 n (by omega) h2 k hk)
      hpc1 26590 fuel (by omega)
  have hmem_byte_t2 (a : Nat) (ha : a < outBase) :
      t2.getByte (BitVec.ofNat 64 a) = t1.getByte (BitVec.ofNat 64 a) := by
    unfold MachineState.getByte
    have halt : (alignToDword (BitVec.ofNat 64 a)).toNat < outBase :=
      (align_le_self a (by omega)).trans_lt ha
    rw [hmem2 _ (Or.inl halt)]
  have hbud3 : 2 + capRangeCost ms' 2 256 ≤ 26590 - cyc2 := by omega
  obtain ⟨t3, cyc3, hcyc3, hrun3, hbuf3, hpc3, hreg3, hmem3⟩ :=
    cap_run_split 4703 2 256 46 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) fetch_capHi 4096 4294971424 outBase ms' heap bs1
      (by omega) (by decide) (by omega) (by decide) (by dsimp only [outBase]; unfold proofBaseC7; omega)
      (by dsimp only [outBase]; unfold proofBaseC7; omega) hfit_hi t2 hbuf2
      ((hreg2 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hreg1 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x26))
      ((hreg2 .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hreg1 .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x25))
      (fun n h1 h2 => (hmem_byte_t2 (4096 + n) (by dsimp only [outBase]; unfold proofBaseC7; omega)).trans (hmarks1 n h1 (by omega)))
      (fun n h1 h2 => (hmem_byte_t2 (4096 + (n ^^^ 1)) (by rw [nat_xor_one]; dsimp only [outBase]; unfold proofBaseC7; split <;> omega)).trans (hmark_sib1 n h1 (by omega)))
      (fun n h1 h2 k hk => by
        rw [hmem2 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp only [outBase]; unfold proofBaseC7; omega))]
        exact hheap1 n h1 (by omega) k hk)
      hpc2 (26590 - cyc2) fuel hbud3
  have h15_3 : t3.getReg .x15 = BitVec.ofNat 64 proofBaseC7 :=
    (hreg3 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hreg2 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hreg1 .x15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x15))
  obtain ⟨z, hrun4, hex, hcycz, hcallz, hx11z, hbytesz, hmem4⟩ :=
    flush_loop_run t3 outBase proofBaseC7 bs2 hbuf3 h15_3 hpb_le hpc3 (26590 - cyc2 - cyc3 - 66 + fuel)
  have hfull : execute img (27989 + fuel) s true = Pure.pure (z.charge (1399 + cyc2 + cyc3) 0) := by
    rw [show 27989 + fuel = 1399 + (26590 + fuel) by omega, hrun1, hrun2, hrun3,
        show 26590 - cyc2 - cyc3 + fuel = 66 + (26590 - cyc2 - cyc3 - 66 + fuel) by omega, hrun4]
    simp only [pure_bind]
    apply congrArg Pure.pure
    cases z; simp [Execution.charge]; omega
  refine ⟨z.charge (1399 + cyc2 + cyc3) 0, hfull, hex, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcc : (z.charge (1399 + cyc2 + cyc3) 0).cycles = z.cycles + (1399 + cyc2 + cyc3) := by
      cases z; simp [Execution.charge]; exact Nat.add_comm _ _
    omega
  · have hco : (z.charge (1399 + cyc2 + cyc3) 0).oracleCalls = z.oracleCalls := by
      cases z; simp [Execution.charge]
    rw [hco]; exact hcallz
  · rw [← hstream_eq]; exact hx11z.trans (congrArg (BitVec.ofNat 64) (by dsimp only [outBase]; omega))
  · rw [← hstream_eq, packBitsLE_length]
    have hbl := inv.bs_len
    exact Nat.div_le_div_right (by omega)
  · intro j hj
    rw [← hstream_eq] at hj ⊢
    exact hbytesz j hj
  · intro j hj
    have ha_lt : proofBaseC7 + j < outBase := by dsimp only [outBase]; omega
    have ha_hi : proofBaseC7 + j < 2 ^ 64 := by dsimp only [outBase] at ha_lt; unfold proofBaseC7 at ha_lt ⊢; have := inv.card_le; omega
    have halt : (alignToDword (BitVec.ofNat 64 (proofBaseC7 + j))).toNat < outBase :=
      (align_le_self (proofBaseC7 + j) ha_hi).trans_lt ha_lt
    have hge_al : 4608 ≤ (alignToDword (BitVec.ofNat 64 (proofBaseC7 + j))).toNat := by
      have hpb_eq : proofBaseC7 = 13824430176 := rfl
      have h1 : proofBaseC7 ≤ (alignToDword (BitVec.ofNat 64 (proofBaseC7 + j))).toNat := by
        have hbv : alignToDword (BitVec.ofNat 64 (proofBaseC7 + j)) = BitVec.ofNat 64 (((proofBaseC7 + j) / 8) * 8) := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hmask : (~~~(7#64)).getLsbD i = decide (3 ≤ i) := by
            simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
            have : (7#64).getLsbD i = decide (i < 3) := by
              rw [BitVec.getLsbD_ofNat]; simp only [hi, decide_true, Bool.true_and]
              by_cases h3 : i < 3
              · interval_cases i <;> decide
              · simp [h3]; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 7 < 2^3) (Nat.pow_le_pow_right (by norm_num) (by omega)))
            rw [this]; by_cases h3 : i < 3 <;> simp [h3, show (3 ≤ i ↔ ¬ i < 3) by omega]
          change (BitVec.ofNat 64 (proofBaseC7 + j) &&& ~~~(7#64)).getLsbD i = _
          rw [BitVec.getLsbD_and, hmask, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
          simp only [hi, decide_true, Bool.true_and]
          by_cases h3 : i < 3
          · have : (((proofBaseC7 + j) / 8) * 8).testBit i = false := by
              rw [show ((proofBaseC7 + j) / 8) * 8 = ((proofBaseC7 + j) / 8) <<< 3 by rw [Nat.shiftLeft_eq], Nat.testBit_shiftLeft]
              simp [h3]
            simp [show ¬ 3 ≤ i by omega, this]
          · have : (((proofBaseC7 + j) / 8) * 8).testBit i = (proofBaseC7 + j).testBit i := by
              rw [show ((proofBaseC7 + j) / 8) * 8 = ((proofBaseC7 + j) >>> 3) <<< 3 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow],
                  Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
              simp [show 3 ≤ i by omega, show 3 + (i - 3) = i by omega]
            simp [show 3 ≤ i by omega, this]
        rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rw [hpb_eq] at ha_hi ⊢; omega
      have h1' : 13824430176 ≤ (alignToDword (BitVec.ofNat 64 (proofBaseC7 + j))).toNat := by
        rw [← hpb_eq]; exact h1
      exact Nat.le_trans (by decide : 4608 ≤ 13824430176) h1'
    have hch : (z.charge (1399 + cyc2 + cyc3) 0).state = z.state := by cases z; rfl
    change (z.charge (1399 + cyc2 + cyc3) 0).state.getByte _ = _
    rw [hch]; unfold MachineState.getByte
    rw [hmem4 _ halt, hmem3 _ (Or.inl halt), hmem2 _ (Or.inl halt)]
    rw [hmem1 _ (fun m _ hm2 => fun eq => by
      have hv := congrArg BitVec.toNat eq
      have hle := align_le_self (4096 + m) (by omega)
      rw [hv] at hle
      exact absurd (Nat.le_trans hge_al hle) (by omega))]

end CommitGolfCandidate.W64C7.OpenTailFinish
