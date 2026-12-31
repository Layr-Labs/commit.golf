import CommitGolfCandidate.W64C7CheckCode
import CommitGolfCandidate.W64C7CheckBits
import CommitGolfCandidate.W64C7CheckHard
import CommitGolfCandidate.W64C7CheckCap

/-! # W64-C7+d14+d8 `check.code` record unpack (`ch[1306..1585)` → `wordPC 494`)

Unpacks one `488`-byte record from `recPtr` (`STATE_BUF+0`) into the normalized `560`-byte
buffer `REC_BUF = 0x50000`, advancing `STATE_BUF+0` by `488`:
- `REC_BUF + 0..15`: salt (`rec + 0..15`)
- `REC_BUF + 16..143`: normalized quartet (`pos^^^1, pos^^^2, pos^^^3, pair`) via `QMAPS[pos % 4]`
- `REC_BUF + 144..175`: `sib1` (`rec + 16..47`)
- `REC_BUF + 176..207`: `l=2` body (`rec + 48..71`) + `48b` tail 0 (`rec[272..277]`)
- `REC_BUF + 208..303`: `bandA` (`l=3,4,5`) bodies (`rec + 200..271`) + `48b` tails 1..3
- `REC_BUF + 304+32*j`: `bandB[j]` body (`rec + 296+24*j`) + bitstream tail (`tailW[j]`)
-/
namespace CommitGolfCandidate.W64C7.CheckUnpack

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.Grouped (wordPC)
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckCap
open CommitGolfCandidate.W64C7.Format

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 800000

def REC_BUF : Nat := 0x50000

theorem hcyc_rec (j : Nat) (hj : j < 279) :
    instructionCycles (.base (unpackRecInstrs.getD j .EBREAK)) = 1 := by
  interval_cases j <;> rfl

theorem lui_80_val :
    (((BitVec.ofNat 20 80).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64) =
      BitVec.ofNat 64 REC_BUF := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
  have hto : ((BitVec.ofNat 20 80).zeroExtend 32 <<< 12 : BitVec 32).toNat = REC_BUF := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; unfold REC_BUF; norm_num
  have hmsb : ((BitVec.ofNat 20 80).zeroExtend 32 <<< 12 : BitVec 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hto]; unfold REC_BUF; norm_num
  rw [hmsb]; simp [BitVec.toNat_setWidth, hto, REC_BUF]

theorem lui_86_val_rec :
    (((BitVec.ofNat 20 86).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64) =
      BitVec.ofNat 64 STATE_BUF := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
  have hto : ((BitVec.ofNat 20 86).zeroExtend 32 <<< 12 : BitVec 32).toNat = STATE_BUF := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; unfold STATE_BUF; norm_num
  have hmsb : ((BitVec.ofNat 20 86).zeroExtend 32 <<< 12 : BitVec 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hto]; unfold STATE_BUF; norm_num
  rw [hmsb]; simp [BitVec.toNat_setWidth, hto, STATE_BUF]

theorem se21_rec_to_494 :
    wordPC 1584 + signExtend21 (BitVec.ofNat 21 2092792) = wordPC 494 := by
  have hval : signExtend21 (BitVec.ofNat 21 2092792) = BitVec.ofNat 64 (2 ^ 64 - 4360) := by
    unfold signExtend21; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 21 2092792).msb = true := by
      rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat]; norm_num
    rw [hmsb]; simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; norm_num
  rw [hval]; unfold wordPC; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; norm_num

/-- Generic dword copy step (`LD x31, soff(x28); SD x21, doff(x31)`) inside `unpackRecInstrs`. -/
theorem copy_pair_step (s : MachineState) (idx recPtr soff doff fuel : Nat)
    (hidx : idx + 2 ≤ 279)
    (hf0 : fetch cimg s = some (.base (.LD .x31 .x28 (BitVec.ofNat 12 soff))))
    (hf1 : ∀ u : MachineState, u.pc = wordPC (1306 + idx + 1) →
      fetch cimg u = some (.base (.SD .x21 .x31 (BitVec.ofNat 12 doff))))
    (hpc : s.pc = wordPC (1306 + idx))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 recPtr)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 REC_BUF)
    (hsoff : soff < 2048) (hdoff : doff < 2048)
    (hsa_al : (recPtr + soff) % 8 = 0) (hda_al : (REC_BUF + doff) % 8 = 0)
    (hsa_fit : recPtr + soff + 8 ≤ MEM_CAP) (hda_fit : REC_BUF + doff + 8 ≤ MEM_CAP) :
    let t := execInstrBr (execInstrBr s (.LD .x31 .x28 (BitVec.ofNat 12 soff)))
      (.SD .x21 .x31 (BitVec.ofNat 12 doff))
    t.pc = wordPC (1306 + idx + 2) ∧
    t.getMem (BitVec.ofNat 64 (REC_BUF + doff)) = s.getMem (BitVec.ofNat 64 (recPtr + soff)) ∧
    (∀ a, a ≠ BitVec.ofNat 64 (REC_BUF + doff) → t.getMem a = s.getMem a) ∧
    (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) ∧
    execute cimg (2 + fuel) s false = (do let z ← execute cimg fuel t false; pure (z.charge 2 0)) := by
  intro t
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  let m := execInstrBr s (.LD .x31 .x28 (BitVec.ofNat 12 soff))
  have hmpc : m.pc = wordPC (1306 + idx + 1) := by
    dsimp only [m, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have hsa_eq : s.getReg .x28 + signExtend12 (BitVec.ofNat 12 soff) = BitVec.ofNat 64 (recPtr + soff) := by
    rw [hx28, se12_ofNat_lt soff hsoff, ← BitVec.ofNat_add]
  have hm21 : m.getReg .x21 = BitVec.ofNat 64 REC_BUF := by
    dsimp only [m, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x31), hx21]
  have hda_eq : m.getReg .x21 + signExtend12 (BitVec.ofNat 12 doff) = BitVec.ofNat 64 (REC_BUF + doff) := by
    rw [hm21, se12_ofNat_lt doff hdoff, ← BitVec.ofNat_add]
  have hsto : (BitVec.ofNat 64 (recPtr + soff)).toNat = recPtr + soff := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdto : (BitVec.ofNat 64 (REC_BUF + doff)).toNat = REC_BUF + doff := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm31 : m.getReg .x31 = s.getMem (BitVec.ofNat 64 (recPtr + soff)) := by
    dsimp only [m, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), hsa_eq]
  have htm : t.mem = (s.setMem (BitVec.ofNat 64 (REC_BUF + doff)) (s.getMem (BitVec.ofNat 64 (recPtr + soff)))).mem := by
    change (execInstrBr m (.SD .x21 .x31 (BitVec.ofNat 12 doff))).mem = _
    dsimp only [execInstrBr]; rw [mem_setPC, hda_eq, hm31]; rfl
  refine ⟨by change (execInstrBr m (.SD .x21 .x31 (BitVec.ofNat 12 doff))).pc = _; dsimp only [execInstrBr]; rw [pc_setPC, hmpc, wordPC_add4],
    by unfold MachineState.getMem; rw [htm]; exact getMem_setMem_self s _ _,
    fun a hne => by unfold MachineState.getMem; rw [htm]; exact MachineState.getMem_setMem_ne hne,
    fun r hr => by dsimp only [t, m, execInstrBr]; simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ hr],
    ?_⟩
  rw [show 2 + fuel = 1 + (1 + fuel) by omega,
      exec_step_one s m _ (1 + fuel) hf0 (ord_ld s _ _ _ (by rw [hsa_eq, hsto]; exact hsa_al) (by rw [hsa_eq, hsto]; exact hsa_fit)),
      exec_step_one m t _ fuel (hf1 m hmpc) (ord_sd m _ _ _ (by rw [hda_eq, hdto]; exact hda_al) (by rw [hda_eq, hdto]; exact hda_fit))]
  simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
    show instructionCycles (.base (.LD .x31 .x28 (BitVec.ofNat 12 soff))) = 1 from rfl,
    show instructionCycles (.base (.SD .x21 .x31 (BitVec.ofNat 12 doff))) = 1 from rfl]

/-- Run a consecutive list of `(soff, doff)` dword copies inside `unpackRecInstrs`. -/
def copyPairsInstrs (pairs : List (Nat × Nat)) : List Instr :=
  pairs.flatMap fun (so, dof) =>
    [.LD .x31 .x28 (BitVec.ofNat 12 so), .SD .x21 .x31 (BitVec.ofNat 12 dof)]

/-- Exact nodup version of `copy_pairs_run`: proves every destination dword equals its source dword. -/
theorem copy_pairs_run_nd (s : MachineState) (idx recPtr : Nat) (pairs : List (Nat × Nat)) (fuel : Nat)
    (hidx : idx + 2 * pairs.length ≤ 279)
    (hfetch : ∀ j < 2 * pairs.length, ∀ u : MachineState, u.pc = wordPC (1306 + idx + j) →
      fetch cimg u = some (.base ((copyPairsInstrs pairs).getD j .EBREAK)))
    (hpc : s.pc = wordPC (1306 + idx))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 recPtr)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 REC_BUF)
    (hrec_al : recPtr % 8 = 0)
    (hrec_hi : recPtr + 488 ≤ MEM_CAP)
    (hdisj : recPtr + 488 ≤ REC_BUF ∨ REC_BUF + 560 ≤ recPtr)
    (hnd : (pairs.map Prod.snd).Nodup)
    (hpairs : ∀ p ∈ pairs, p.1 < 488 ∧ p.1 % 8 = 0 ∧ p.2 < 560 ∧ p.2 % 8 = 0) :
    ∃ t : MachineState,
      t.pc = wordPC (1306 + idx + 2 * pairs.length) ∧
      (∀ p ∈ pairs, t.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1))) ∧
      (∀ a, (∀ p ∈ pairs, a ≠ BitVec.ofNat 64 (REC_BUF + p.2)) → t.getMem a = s.getMem a) ∧
      (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) ∧
      execute cimg (2 * pairs.length + fuel) s false =
        (do let z ← execute cimg fuel t false; pure (z.charge (2 * pairs.length) 0)) := by
  induction pairs generalizing s idx fuel with
  | nil =>
    refine ⟨s, by simpa using hpc, (fun _ h => by cases h), (fun _ _ => rfl), (fun _ _ => rfl), ?_⟩
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    have hc0 : ∀ z : Execution, z.charge 0 0 = z := fun z => by cases z; simp [Execution.charge]
    simp only [hc0, bind_pure]
  | cons p ps ih =>
    have hmc : MEM_CAP = 2 ^ 36 := rfl
    have ⟨hp_notin, hps_nd⟩ := List.nodup_cons.mp hnd
    have hp := hpairs p (List.Mem.head _)
    have hps := fun q hq => hpairs q (List.Mem.tail _ hq)
    have hf0 : fetch cimg s = some (.base (.LD .x31 .x28 (BitVec.ofNat 12 p.1))) := by
      simpa [copyPairsInstrs] using hfetch 0 (by simp) s (by simpa using hpc)
    have hf1 : ∀ u : MachineState, u.pc = wordPC (1306 + idx + 1) →
        fetch cimg u = some (.base (.SD .x21 .x31 (BitVec.ofNat 12 p.2))) := fun u upc => by
      simpa [copyPairsInstrs] using hfetch 1 (by simp; omega) u upc
    let m := execInstrBr (execInstrBr s (.LD .x31 .x28 (BitVec.ofNat 12 p.1)))
      (.SD .x21 .x31 (BitVec.ofNat 12 p.2))
    obtain ⟨mpc, mmem_eq, mmem_fr, mreg, mrun⟩ :=
      copy_pair_step s idx recPtr p.1 p.2 (2 * ps.length + fuel) (by simp at hidx; omega)
        hf0 hf1 hpc hx28 hx21 (by omega) (by omega) (by omega) (by unfold REC_BUF; omega)
        (by omega) (by unfold REC_BUF; omega)
    obtain ⟨t, tpc, tmem_eq, tmem_fr, treg, trun⟩ :=
      ih m (idx + 2) fuel (by simp at hidx; omega)
        (fun j hj u upc => by
          have := hfetch (j + 2) (by simp; omega) u (by rw [upc]; congr 1; omega)
          simpa [copyPairsInstrs, List.getD_eq_getElem?_getD, Nat.add_sub_cancel] using this)
        (by rw [mpc]; congr 1)
        ((mreg .x28 (by decide)).trans hx28)
        ((mreg .x21 (by decide)).trans hx21)
        hps_nd hps
    have hne_dst : ∀ q ∈ ps, BitVec.ofNat 64 (REC_BUF + p.2) ≠ BitVec.ofNat 64 (REC_BUF + q.2) := by
      intro q hq heq; apply hp_notin
      have hq2 := (hps q hq).2.2.1
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold REC_BUF; omega),
          Nat.mod_eq_of_lt (by unfold REC_BUF; omega)] at this
      have : q.2 = p.2 := by omega
      exact this ▸ List.mem_map_of_mem hq
    have hne_src : ∀ q ∈ ps, BitVec.ofNat 64 (recPtr + q.1) ≠ BitVec.ofNat 64 (REC_BUF + p.2) := by
      intro q hq heq; have hq1 := (hps q hq).1
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold REC_BUF; omega)] at this
      rcases hdisj with hd | hd <;> omega
    refine ⟨t, by rw [tpc]; congr 1; simp; omega, ?_,
      fun a ha => (tmem_fr a (fun q hq => ha q (List.Mem.tail _ hq))).trans (mmem_fr a (ha p (List.Mem.head _))),
      fun r hr => (treg r hr).trans (mreg r hr),
      by rw [show 2 * (p :: ps).length + fuel = 2 + (2 * ps.length + fuel) by simp; omega, mrun, trun]
         simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]
         congr 1; funext z; cases z; simp [Execution.charge]; omega⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · rw [tmem_fr _ hne_dst, mmem_eq]
    · rw [tmem_eq q hq', mmem_fr _ (hne_src q hq')]

def prePairs : List (Nat × Nat) :=
  [(0,0),(8,8),(16,144),(24,152),(32,160),(40,168),(48,176),(56,184),(64,192)]

def qmapPairs (r : Nat) : List (Nat × Nat) :=
  let srcs := match r with
    | 0 => [104, 136, 168, 72]
    | 1 => [72, 168, 136, 104]
    | 2 => [168, 72, 104, 136]
    | _ => [136, 104, 72, 168]
  (List.range 4).flatMap fun s =>
    let sb := srcs.getD s 0
    (List.range 4).map fun w => (sb + 8 * w, 16 + 32 * s + 8 * w)

def bandAPairs : List (Nat × Nat) :=
  [(200,208),(208,216),(216,224),(224,240),(232,248),(240,256),(248,272),(256,280),(264,288)]

def bandBPairs : List (Nat × Nat) :=
  (List.range 8).flatMap fun j =>
    (List.range 3).map fun w => (296 + 24 * j + 8 * w, 304 + 32 * j + 8 * w)

/-- Unpacks the four 48-bit `bandA` tails from `rec[272..295]` into `REC_BUF + {200,232,264,296}`. -/
theorem bandA_tails_run (s : MachineState) (recPtr fuel : Nat)
    (hpc : s.pc = wordPC 1490)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 recPtr)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 REC_BUF)
    (hrec_al : recPtr % 8 = 0)
    (hrec_hi : recPtr + 488 ≤ MEM_CAP)
    (hdisj : recPtr + 488 ≤ REC_BUF ∨ REC_BUF + 560 ≤ recPtr) :
    let d0 := s.getMem (BitVec.ofNat 64 (recPtr + 272))
    let d1 := s.getMem (BitVec.ofNat 64 (recPtr + 280))
    let d2 := s.getMem (BitVec.ofNat 64 (recPtr + 288))
    ∃ t : MachineState,
      t.pc = wordPC 1510 ∧
      t.getMem (BitVec.ofNat 64 (REC_BUF + 200)) = (d0 <<< 16) >>> 16 ∧
      t.getMem (BitVec.ofNat 64 (REC_BUF + 232)) = ((d0 >>> 48) ||| (d1 <<< 16)) <<< 16 >>> 16 ∧
      t.getMem (BitVec.ofNat 64 (REC_BUF + 264)) = ((d1 >>> 32) ||| (d2 <<< 32)) <<< 16 >>> 16 ∧
      t.getMem (BitVec.ofNat 64 (REC_BUF + 296)) = d2 >>> 16 ∧
      (∀ a, a ≠ BitVec.ofNat 64 (REC_BUF + 200) → a ≠ BitVec.ofNat 64 (REC_BUF + 232) →
            a ≠ BitVec.ofNat 64 (REC_BUF + 264) → a ≠ BitVec.ofNat 64 (REC_BUF + 296) →
            t.getMem a = s.getMem a) ∧
      (∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x29 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      execute cimg (20 + fuel) s false = (do let z ← execute cimg fuel t false; pure (z.charge 20 0)) := by
  intro d0 d1 d2
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hf : ∀ j < 20, ∀ u : MachineState, u.pc = wordPC (1490 + j) →
      fetch cimg u = some (.base (unpackRecInstrs.getD (184 + j) .EBREAK)) := fun j hj u upc =>
    fetch_unpackRecInstrs (184 + j) (by omega) u (by rw [upc]; congr 1; omega)
  let s1 := execInstrBr s (.LD .x10 .x28 (BitVec.ofNat 12 272))
  let s2 := execInstrBr s1 (.LD .x12 .x28 (BitVec.ofNat 12 280))
  let s3 := execInstrBr s2 (.LD .x29 .x28 (BitVec.ofNat 12 288))
  let s4 := execInstrBr s3 (.SLLI .x31 .x10 (BitVec.ofNat 6 16))
  let s5 := execInstrBr s4 (.SRLI .x31 .x31 (BitVec.ofNat 6 16))
  let s6 := execInstrBr s5 (.SD .x21 .x31 (BitVec.ofNat 12 200))
  let s7 := execInstrBr s6 (.SRLI .x31 .x10 (BitVec.ofNat 6 48))
  let s8 := execInstrBr s7 (.SLLI .x7 .x12 (BitVec.ofNat 6 16))
  let s9 := execInstrBr s8 (.OR .x31 .x31 .x7)
  let s10 := execInstrBr s9 (.SLLI .x31 .x31 (BitVec.ofNat 6 16))
  let s11 := execInstrBr s10 (.SRLI .x31 .x31 (BitVec.ofNat 6 16))
  let s12 := execInstrBr s11 (.SD .x21 .x31 (BitVec.ofNat 12 232))
  let s13 := execInstrBr s12 (.SRLI .x31 .x12 (BitVec.ofNat 6 32))
  let s14 := execInstrBr s13 (.SLLI .x7 .x29 (BitVec.ofNat 6 32))
  let s15 := execInstrBr s14 (.OR .x31 .x31 .x7)
  let s16 := execInstrBr s15 (.SLLI .x31 .x31 (BitVec.ofNat 6 16))
  let s17 := execInstrBr s16 (.SRLI .x31 .x31 (BitVec.ofNat 6 16))
  let s18 := execInstrBr s17 (.SD .x21 .x31 (BitVec.ofNat 12 264))
  let s19 := execInstrBr s18 (.SRLI .x31 .x29 (BitVec.ofNat 6 16))
  let s20 := execInstrBr s19 (.SD .x21 .x31 (BitVec.ofNat 12 296))
  have ha_r : ∀ off, (off = 272 ∨ off = 280 ∨ off = 288) →
      BitVec.ofNat 64 recPtr + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (recPtr + off) ∧
      (BitVec.ofNat 64 (recPtr + off)).toNat % 8 = 0 ∧
      (BitVec.ofNat 64 (recPtr + off)).toNat + 8 ≤ MEM_CAP := by
    intro off hoff
    have hlt : off < 2048 := by rcases hoff with rfl|rfl|rfl <;> omega
    refine ⟨by rw [se12_ofNat_lt off hlt, ← BitVec.ofNat_add], ?_, ?_⟩
    · rcases hoff with rfl|rfl|rfl <;> (rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2 ^ 64 by rw [hmc] at hrec_hi; omega)]; omega)
    · rcases hoff with rfl|rfl|rfl <;> (rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2 ^ 64 by rw [hmc] at hrec_hi; omega)]; rw [hmc] at hrec_hi ⊢; omega)
  have ha_w : ∀ off, (off = 200 ∨ off = 232 ∨ off = 264 ∨ off = 296) →
      BitVec.ofNat 64 REC_BUF + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (REC_BUF + off) ∧
      (BitVec.ofNat 64 (REC_BUF + off)).toNat % 8 = 0 ∧
      (BitVec.ofNat 64 (REC_BUF + off)).toNat + 8 ≤ MEM_CAP := by
    intro off hoff
    have hlt : off < 2048 := by rcases hoff with rfl|rfl|rfl|rfl <;> omega
    refine ⟨by rw [se12_ofNat_lt off hlt, ← BitVec.ofNat_add], ?_, ?_⟩
    · rw [BitVec.toNat_ofNat]; rcases hoff with rfl|rfl|rfl|rfl <;> unfold REC_BUF <;> norm_num
    · rw [BitVec.toNat_ofNat]; rcases hoff with rfl|rfl|rfl|rfl <;> unfold REC_BUF <;> norm_num
  have hreg_pre : ∀ (u : MachineState), u = s20 →
      ∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x29 → r ≠ .x31 → u.getReg r = s.getReg r := by
    rintro _ rfl r h7 h10 h12 h29 h31
    dsimp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr]
    simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ h7, getReg_setReg_ne _ _ _ _ h10,
      getReg_setReg_ne _ _ _ _ h12, getReg_setReg_ne _ _ _ _ h29, getReg_setReg_ne _ _ _ _ h31]
  have hd0 : s3.getReg .x10 = d0 := by
    dsimp only [s3, s2, s1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x29),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x12),
      getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0), hx28, (ha_r 272 (by simp)).1]; rfl
  have hd1 : s3.getReg .x12 = d1 := by
    dsimp only [s3, s2, s1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x29),
      getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x10), hx28, (ha_r 280 (by simp)).1]; rfl
  have hd2 : s3.getReg .x29 = d2 := by
    dsimp only [s3, s2, s1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x12),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x10), hx28, (ha_r 288 (by simp)).1]; rfl
  have hmem_s5 : s5.mem = s.mem := rfl
  have hx21_s5 : s5.getReg .x21 = BitVec.ofNat 64 REC_BUF := by
    dsimp only [s5, s4, s3, s2, s1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x31),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x29),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x12),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x10), hx21]
  have hx21_s11 : s11.getReg .x21 = BitVec.ofNat 64 REC_BUF := by
    dsimp only [s11, s10, s9, s8, s7, s6, execInstrBr]
    simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x31),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x7), hx21_s5]
  have hx21_s17 : s17.getReg .x21 = BitVec.ofNat 64 REC_BUF := by
    dsimp only [s17, s16, s15, s14, s13, s12, execInstrBr]
    simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x31),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x7), hx21_s11]
  have hx21_s19 : s19.getReg .x21 = BitVec.ofNat 64 REC_BUF := by
    dsimp only [s19, s18, execInstrBr]
    simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x31), hx21_s17]
  have hv5 : s5.getReg .x31 = (d0 <<< 16) >>> 16 := by
    dsimp only [s5, s4, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), hd0]
    simp [BitVec.toNat_ofNat]
  have hv11 : s11.getReg .x31 = ((d0 >>> 48) ||| (d1 <<< 16)) <<< 16 >>> 16 := by
    have hs6_10 : s6.getReg .x10 = d0 := by
      dsimp only [s6, s5, s4, execInstrBr]
      simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x31), hd0]
    have hs7_12 : s7.getReg .x12 = d1 := by
      dsimp only [s7, s6, s5, s4, execInstrBr]
      simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x31), hd1]
    have hs7_31 : s7.getReg .x31 = d0 >>> 48 := by
      dsimp only [s7, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), hs6_10]; rfl
    have hs8_7 : s8.getReg .x7 = d1 <<< 16 := by
      dsimp only [s8, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), hs7_12]; rfl
    have hs8_31 : s8.getReg .x31 = d0 >>> 48 := by
      dsimp only [s8, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x7), hs7_31]
    have hs9_31 : s9.getReg .x31 = (d0 >>> 48) ||| (d1 <<< 16) := by
      dsimp only [s9, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), hs8_31, hs8_7]
    have hs10_31 : s10.getReg .x31 = ((d0 >>> 48) ||| (d1 <<< 16)) <<< 16 := by
      dsimp only [s10, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), hs9_31]; rfl
    dsimp only [s11, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), hs10_31]; rfl
  have hv17 : s17.getReg .x31 = ((d1 >>> 32) ||| (d2 <<< 32)) <<< 16 >>> 16 := by
    have hs12_12 : s12.getReg .x12 = d1 := by
      dsimp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr]
      simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x31),
        getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x7), hd1]
    have hs13_29 : s13.getReg .x29 = d2 := by
      dsimp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr]
      simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x31),
        getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x7), hd2]
    have hs13_31 : s13.getReg .x31 = d1 >>> 32 := by
      dsimp only [s13, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), hs12_12]; rfl
    have hs14_7 : s14.getReg .x7 = d2 <<< 32 := by
      dsimp only [s14, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), hs13_29]; rfl
    have hs14_31 : s14.getReg .x31 = d1 >>> 32 := by
      dsimp only [s14, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x7), hs13_31]
    have hs15_31 : s15.getReg .x31 = (d1 >>> 32) ||| (d2 <<< 32) := by
      dsimp only [s15, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), hs14_31, hs14_7]
    have hs16_31 : s16.getReg .x31 = ((d1 >>> 32) ||| (d2 <<< 32)) <<< 16 := by
      dsimp only [s16, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), hs15_31]; rfl
    dsimp only [s17, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), hs16_31]; rfl
  have hv19 : s19.getReg .x31 = d2 >>> 16 := by
    have hs18_29 : s18.getReg .x29 = d2 := by
      dsimp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr]
      simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x31),
        getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x7), hd2]
    dsimp only [s19, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), hs18_29, BitVec.toNat_ofNat]
  have hm6 : ∀ a, s6.getMem a = (s.setMem (BitVec.ofNat 64 (REC_BUF + 200)) ((d0 <<< 16) >>> 16)).getMem a := by
    intro a; dsimp only [s6, execInstrBr]; rw [getMem_setPC_eq, hx21_s5, (ha_w 200 (by simp)).1, hv5]
    simp only [MachineState.getMem, MachineState.setMem, hmem_s5]
  have hm12 : ∀ a, s12.getMem a = (s6.setMem (BitVec.ofNat 64 (REC_BUF + 232)) (((d0 >>> 48) ||| (d1 <<< 16)) <<< 16 >>> 16)).getMem a := by
    intro a; dsimp only [s12, execInstrBr]; rw [getMem_setPC_eq, hx21_s11, (ha_w 232 (by simp)).1, hv11]
    simp only [MachineState.getMem, MachineState.setMem]; rfl
  have hm18 : ∀ a, s18.getMem a = (s12.setMem (BitVec.ofNat 64 (REC_BUF + 264)) (((d1 >>> 32) ||| (d2 <<< 32)) <<< 16 >>> 16)).getMem a := by
    intro a; dsimp only [s18, execInstrBr]; rw [getMem_setPC_eq, hx21_s17, (ha_w 264 (by simp)).1, hv17]
    simp only [MachineState.getMem, MachineState.setMem]; rfl
  have hm20 : ∀ a, s20.getMem a = (s18.setMem (BitVec.ofNat 64 (REC_BUF + 296)) (d2 >>> 16)).getMem a := by
    intro a; dsimp only [s20, execInstrBr]; rw [getMem_setPC_eq, hx21_s19, (ha_w 296 (by simp)).1, hv19]
    simp only [MachineState.getMem, MachineState.setMem]; rfl
  have hne : ∀ o1 o2, (o1 = 200 ∨ o1 = 232 ∨ o1 = 264 ∨ o1 = 296) →
      (o2 = 200 ∨ o2 = 232 ∨ o2 = 264 ∨ o2 = 296) → o1 ≠ o2 →
      BitVec.ofNat 64 (REC_BUF + o1) ≠ BitVec.ofNat 64 (REC_BUF + o2) := by
    intro o1 o2 h1 h2 hno heq; have := congrArg BitVec.toNat heq
    rcases h1 with rfl|rfl|rfl|rfl <;> rcases h2 with rfl|rfl|rfl|rfl <;>
      simp only [REC_BUF, BitVec.toNat_ofNat] at this <;> omega
  have p_eq : s20.pc = wordPC 1510 := by
    dsimp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr]
    simp only [pc_setPC, hpc, wordPC_add4]
  refine ⟨s20, p_eq, ?_, ?_, ?_, ?_, ?_, hreg_pre s20 rfl, ?_⟩
  · rw [hm20, MachineState.getMem_setMem_ne (hne 200 296 (by simp) (by simp) (by decide)),
        hm18, MachineState.getMem_setMem_ne (hne 200 264 (by simp) (by simp) (by decide)),
        hm12, MachineState.getMem_setMem_ne (hne 200 232 (by simp) (by simp) (by decide)),
        hm6, getMem_setMem_self]
  · rw [hm20, MachineState.getMem_setMem_ne (hne 232 296 (by simp) (by simp) (by decide)),
        hm18, MachineState.getMem_setMem_ne (hne 232 264 (by simp) (by simp) (by decide)),
        hm12, getMem_setMem_self]
  · rw [hm20, MachineState.getMem_setMem_ne (hne 264 296 (by simp) (by simp) (by decide)),
        hm18, getMem_setMem_self]
  · rw [hm20, getMem_setMem_self]
  · intro a h0 h1 h2 h3
    rw [hm20, MachineState.getMem_setMem_ne h3,
        hm18, MachineState.getMem_setMem_ne h2,
        hm12, MachineState.getMem_setMem_ne h1,
        hm6, MachineState.getMem_setMem_ne h0]
  · have hp1 : s1.pc = wordPC 1491 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
    have hp2 : s2.pc = wordPC 1492 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, hp1, wordPC_add4]
    have hp3 : s3.pc = wordPC 1493 := by dsimp only [s3, execInstrBr]; rw [pc_setPC, hp2, wordPC_add4]
    have hp4 : s4.pc = wordPC 1494 := by dsimp only [s4, execInstrBr]; rw [pc_setPC, hp3, wordPC_add4]
    have hp5 : s5.pc = wordPC 1495 := by dsimp only [s5, execInstrBr]; rw [pc_setPC, hp4, wordPC_add4]
    have hp6 : s6.pc = wordPC 1496 := by dsimp only [s6, execInstrBr]; rw [pc_setPC, hp5, wordPC_add4]
    have hp7 : s7.pc = wordPC 1497 := by dsimp only [s7, execInstrBr]; rw [pc_setPC, hp6, wordPC_add4]
    have hp8 : s8.pc = wordPC 1498 := by dsimp only [s8, execInstrBr]; rw [pc_setPC, hp7, wordPC_add4]
    have hp9 : s9.pc = wordPC 1499 := by dsimp only [s9, execInstrBr]; rw [pc_setPC, hp8, wordPC_add4]
    have hp10 : s10.pc = wordPC 1500 := by dsimp only [s10, execInstrBr]; rw [pc_setPC, hp9, wordPC_add4]
    have hp11 : s11.pc = wordPC 1501 := by dsimp only [s11, execInstrBr]; rw [pc_setPC, hp10, wordPC_add4]
    have hp12 : s12.pc = wordPC 1502 := by dsimp only [s12, execInstrBr]; rw [pc_setPC, hp11, wordPC_add4]
    have hp13 : s13.pc = wordPC 1503 := by dsimp only [s13, execInstrBr]; rw [pc_setPC, hp12, wordPC_add4]
    have hp14 : s14.pc = wordPC 1504 := by dsimp only [s14, execInstrBr]; rw [pc_setPC, hp13, wordPC_add4]
    have hp15 : s15.pc = wordPC 1505 := by dsimp only [s15, execInstrBr]; rw [pc_setPC, hp14, wordPC_add4]
    have hp16 : s16.pc = wordPC 1506 := by dsimp only [s16, execInstrBr]; rw [pc_setPC, hp15, wordPC_add4]
    have hp17 : s17.pc = wordPC 1507 := by dsimp only [s17, execInstrBr]; rw [pc_setPC, hp16, wordPC_add4]
    have hp18 : s18.pc = wordPC 1508 := by dsimp only [s18, execInstrBr]; rw [pc_setPC, hp17, wordPC_add4]
    have hp19 : s19.pc = wordPC 1509 := by dsimp only [s19, execInstrBr]; rw [pc_setPC, hp18, wordPC_add4]
    have hpc' : ∀ k, k < 20 →
        ([s, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19].getD k s).pc =
          wordPC (1490 + k) := by
      intro k hk; interval_cases k
      · exact hpc
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
      · exact hp10
      · exact hp11
      · exact hp12
      · exact hp13
      · exact hp14
      · exact hp15
      · exact hp16
      · exact hp17
      · exact hp18
      · exact hp19
    have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 recPtr := by
      dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x10), hx28]
    have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 recPtr := by
      dsimp only [s2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x12), hs1_28]
    rw [show 20 + fuel = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + fuel))))))))))))))))))) by omega,
        exec_step_one s s1 _ _ (hf 0 (by decide) s hpc) (ord_ld s _ _ _ (by rw [hx28, (ha_r 272 (by simp)).1]; exact (ha_r 272 (by simp)).2.1) (by rw [hx28, (ha_r 272 (by simp)).1]; exact (ha_r 272 (by simp)).2.2)),
        exec_step_one s1 s2 _ _ (hf 1 (by decide) s1 (by simpa using hpc' 1 (by decide))) (ord_ld s1 _ _ _ (by rw [hs1_28, (ha_r 280 (by simp)).1]; exact (ha_r 280 (by simp)).2.1) (by rw [hs1_28, (ha_r 280 (by simp)).1]; exact (ha_r 280 (by simp)).2.2)),
        exec_step_one s2 s3 _ _ (hf 2 (by decide) s2 (by simpa using hpc' 2 (by decide))) (ord_ld s2 _ _ _ (by rw [hs2_28, (ha_r 288 (by simp)).1]; exact (ha_r 288 (by simp)).2.1) (by rw [hs2_28, (ha_r 288 (by simp)).1]; exact (ha_r 288 (by simp)).2.2)),
        exec_step_one s3 s4 _ _ (hf 3 (by decide) s3 (by simpa using hpc' 3 (by decide))) (ord_slli s3 _ _ _),
        exec_step_one s4 s5 _ _ (hf 4 (by decide) s4 (by simpa using hpc' 4 (by decide))) (ord_srli s4 _ _ _),
        exec_step_one s5 s6 _ _ (hf 5 (by decide) s5 (by simpa using hpc' 5 (by decide))) (ord_sd s5 _ _ _ (by rw [hx21_s5]; exact (ha_w 200 (by simp)).2.1) (by rw [hx21_s5]; exact (ha_w 200 (by simp)).2.2)),
        exec_step_one s6 s7 _ _ (hf 6 (by decide) s6 (by simpa using hpc' 6 (by decide))) (ord_srli s6 _ _ _),
        exec_step_one s7 s8 _ _ (hf 7 (by decide) s7 (by simpa using hpc' 7 (by decide))) (ord_slli s7 _ _ _),
        exec_step_one s8 s9 _ _ (hf 8 (by decide) s8 (by simpa using hpc' 8 (by decide))) (ord_or s8 _ _ _),
        exec_step_one s9 s10 _ _ (hf 9 (by decide) s9 (by simpa using hpc' 9 (by decide))) (ord_slli s9 _ _ _),
        exec_step_one s10 s11 _ _ (hf 10 (by decide) s10 (by simpa using hpc' 10 (by decide))) (ord_srli s10 _ _ _),
        exec_step_one s11 s12 _ _ (hf 11 (by decide) s11 (by simpa using hpc' 11 (by decide))) (ord_sd s11 _ _ _ (by rw [hx21_s11]; exact (ha_w 232 (by simp)).2.1) (by rw [hx21_s11]; exact (ha_w 232 (by simp)).2.2)),
        exec_step_one s12 s13 _ _ (hf 12 (by decide) s12 (by simpa using hpc' 12 (by decide))) (ord_srli s12 _ _ _),
        exec_step_one s13 s14 _ _ (hf 13 (by decide) s13 (by simpa using hpc' 13 (by decide))) (ord_slli s13 _ _ _),
        exec_step_one s14 s15 _ _ (hf 14 (by decide) s14 (by simpa using hpc' 14 (by decide))) (ord_or s14 _ _ _),
        exec_step_one s15 s16 _ _ (hf 15 (by decide) s15 (by simpa using hpc' 15 (by decide))) (ord_slli s15 _ _ _),
        exec_step_one s16 s17 _ _ (hf 16 (by decide) s16 (by simpa using hpc' 16 (by decide))) (ord_srli s16 _ _ _),
        exec_step_one s17 s18 _ _ (hf 17 (by decide) s17 (by simpa using hpc' 17 (by decide))) (ord_sd s17 _ _ _ (by rw [hx21_s17]; exact (ha_w 264 (by simp)).2.1) (by rw [hx21_s17]; exact (ha_w 264 (by simp)).2.2)),
        exec_step_one s18 s19 _ _ (hf 18 (by decide) s18 (by simpa using hpc' 18 (by decide))) (ord_srli s18 _ _ _),
        exec_step_one s19 s20 _ _ (hf 19 (by decide) s19 (by simpa using hpc' 19 (by decide))) (ord_sd s19 _ _ _ (by rw [hx21_s19]; exact (ha_w 296 (by simp)).2.1) (by rw [hx21_s19]; exact (ha_w 296 (by simp)).2.2))]
    simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
      hcyc_rec 184 (by decide), hcyc_rec 185 (by decide), hcyc_rec 186 (by decide),
      hcyc_rec 187 (by decide), hcyc_rec 188 (by decide), hcyc_rec 189 (by decide),
      hcyc_rec 190 (by decide), hcyc_rec 191 (by decide), hcyc_rec 192 (by decide),
      hcyc_rec 193 (by decide), hcyc_rec 194 (by decide), hcyc_rec 195 (by decide),
      hcyc_rec 196 (by decide), hcyc_rec 197 (by decide), hcyc_rec 198 (by decide),
      hcyc_rec 199 (by decide), hcyc_rec 200 (by decide), hcyc_rec 201 (by decide),
      hcyc_rec 202 (by decide), hcyc_rec 203 (by decide)]

theorem se21_rec_rb (j : Nat) (hj : j < 8) :
    wordPC (1559 + 3 * j) + signExtend21 (BitVec.ofNat 21 (2095812 - 12 * j)) = wordPC 1224 := by
  have hlt : 2095812 - 12 * j < 2 ^ 21 := by omega
  have hge : 2 ^ 21 ≤ 2 * (2095812 - 12 * j) := by omega
  have hval : signExtend21 (BitVec.ofNat 21 (2095812 - 12 * j)) =
      BitVec.ofNat 64 (2 ^ 64 - (2097152 - (2095812 - 12 * j))) := by
    unfold signExtend21; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 21 (2095812 - 12 * j)).msb = true := by
      rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hge
    rw [hmsb]; simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  rw [hval]; unfold wordPC; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4096 + 4 * (1559 + 3 * j) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - (2097152 - (2095812 - 12 * j)) < 2 ^ 64),
      show (4096 + 4 * 1224) % 2 ^ 64 = 4096 + 4 * 1224 by norm_num]
  omega

def tailOffset (j : Nat) : Nat := (tailW.take j).sum

theorem tailOffset_le_334 (j : Nat) (hj : j ≤ 8) : tailOffset j ≤ 334 := by
  interval_cases j <;> decide

theorem tailOffset_succ (j : Nat) (hj : j < 8) :
    tailOffset (j + 1) = tailOffset j + tailW.getD j 0 := by
  interval_cases j <;> decide

/-- Reads the `8 - j` remaining `bandB` tails starting at index `j` (`ch[1558 + 3*j .. 1582)`). -/
theorem bandB_tails_loop (s : MachineState) (j streamBase startBit proofBase proofLen : Nat)
    (streamBytes : List Byte) (fuel : Nat)
    (hj : j ≤ 8)
    (hpc : s.pc = wordPC (1558 + 3 * j))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 REC_BUF)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 proofBase)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hxs : s.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase)
    (hxb : s.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (startBit + tailOffset j))
    (hstream_end : proofBase + proofLen = streamBase + streamBytes.length)
    (hbytes : ∀ k < streamBytes.length, s.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0)
    (hs_ge : STATE_BUF + 32 ≤ streamBase)
    (hend_fit : proofBase + proofLen + 8 ≤ MEM_CAP)
    (hbw_fit : startBit + 334 + 7 < 2 ^ 64)
    (hbp_le : startBit + tailOffset j ≤ 8 * streamBytes.length) :
    (¬ (startBit + 334 ≤ 8 * streamBytes.length) →
      ∃ z : Execution, execute cimg (73 * (8 - j) + fuel) s false = pure z ∧
        z.exit = .failure ∧ z.cycles ≤ 73 * (8 - j) ∧ z.oracleCalls = 0) ∧
    (startBit + 334 ≤ 8 * streamBytes.length →
      ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ 73 * (8 - j) ∧
        t.pc = wordPC 1582 ∧
        t.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (startBit + 334) ∧
        (∀ idx, j ≤ idx → idx < 8 →
          t.getMem (BitVec.ofNat 64 (REC_BUF + 304 + 32 * idx + 24)) =
            BitVec.ofNat 64 (natOfBits (capNodeBits streamBytes (startBit + tailOffset idx) (tailW.getD idx 0)))) ∧
        (∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 16) →
              (∀ idx, j ≤ idx → idx < 8 → a ≠ BitVec.ofNat 64 (REC_BUF + 304 + 32 * idx + 24)) →
              t.getMem a = s.getMem a) ∧
        (∀ r, r ≠ .x1 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 →
              r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
        execute cimg (73 * (8 - j) + fuel) s false =
          (do let z ← execute cimg (fuel + (73 * (8 - j) - cyc)) t false; pure (z.charge cyc 0))) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hs_ge_sb : STATE_BUF + 24 ≤ streamBase := by omega
  have hrec_ge : REC_BUF + 560 ≤ streamBase := by
    have : REC_BUF + 560 ≤ STATE_BUF + 32 := by decide
    omega
  have hiter : ∀ (rem cur : Nat) (st : MachineState) (f : Nat),
      cur + rem = 8 →
      st.pc = wordPC (1558 + 3 * cur) →
      st.getReg .x21 = BitVec.ofNat 64 REC_BUF →
      st.getReg .x15 = BitVec.ofNat 64 proofBase →
      st.getReg .x17 = BitVec.ofNat 64 proofLen →
      st.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase →
      st.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (startBit + tailOffset cur) →
      (∀ k < streamBytes.length, st.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0) →
      startBit + tailOffset cur ≤ 8 * streamBytes.length →
      (¬ (startBit + 334 ≤ 8 * streamBytes.length) →
        ∃ z : Execution, execute cimg (73 * rem + f) st false = pure z ∧
          z.exit = .failure ∧ z.cycles ≤ 73 * rem ∧ z.oracleCalls = 0) ∧
      (startBit + 334 ≤ 8 * streamBytes.length →
        ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ 73 * rem ∧
          t.pc = wordPC 1582 ∧
          t.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (startBit + 334) ∧
          (∀ idx, cur ≤ idx → idx < 8 →
            t.getMem (BitVec.ofNat 64 (REC_BUF + 304 + 32 * idx + 24)) =
              BitVec.ofNat 64 (natOfBits (capNodeBits streamBytes (startBit + tailOffset idx) (tailW.getD idx 0)))) ∧
          (∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 16) →
                (∀ idx, cur ≤ idx → idx < 8 → a ≠ BitVec.ofNat 64 (REC_BUF + 304 + 32 * idx + 24)) →
                t.getMem a = st.getMem a) ∧
          (∀ r, r ≠ .x1 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 →
                r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t.getReg r = st.getReg r) ∧
          execute cimg (73 * rem + f) st false =
            (do let z ← execute cimg (f + (73 * rem - cyc)) t false; pure (z.charge cyc 0))) := by
    intro rem; induction rem with
    | zero =>
      intro cur st f hsum stpc _ _ _ _ stxb _ hle
      have hcur : cur = 8 := by omega
      subst hcur
      have h334 : tailOffset 8 = 334 := by decide
      refine ⟨fun hbad => absurd (by rwa [h334] at hle) hbad,
        fun _ => ⟨st, 0, le_refl 0, by simpa using stpc, by simpa [h334] using stxb,
          (fun idx h1 h2 => by omega), (fun _ _ _ => rfl), (fun _ _ _ _ _ _ _ _ _ _ => rfl), ?_⟩⟩
      simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero]
      have hc0 : ∀ z : Execution, z.charge 0 0 = z := fun z => by cases z; simp [Execution.charge]
      simp only [hc0, bind_pure, Nat.add_zero]
    | succ rem ih =>
      intro cur st f hsum stpc stx21 stx15 stx17 stxs stxb stbytes _
      have hcur8 : cur < 8 := by omega
      let w := tailW.getD cur 0
      let bpos := startBit + tailOffset cur
      have hw1 : 1 ≤ w := by dsimp only [w]; interval_cases cur <;> decide
      have hw64 : w ≤ 64 := by dsimp only [w]; interval_cases cur <;> decide
      have hto_next : tailOffset (cur + 1) = tailOffset cur + w := tailOffset_succ cur hcur8
      have hto_le : tailOffset (cur + 1) ≤ 334 := tailOffset_le_334 (cur + 1) (by omega)
      have hfa : fetch cimg st = some (.base (.ADDI .x14 .x0 (BitVec.ofNat 12 w))) := by
        have hf := fetch_unpackRecInstrs (252 + 3 * cur) (by omega) st (by rw [stpc]; congr 1; omega)
        dsimp only [w, tailW] at *; interval_cases cur <;> exact hf
      have hfj : ∀ u : MachineState, u.pc = wordPC (1558 + 3 * cur + 1) →
          fetch cimg u = some (.base (.JAL .x1 (BitVec.ofNat 21 (2095812 - 12 * cur)))) := fun u upc => by
        have hf := fetch_unpackRecInstrs (252 + 3 * cur + 1) (by omega) u (by rw [upc]; congr 1; omega)
        interval_cases cur <;> exact hf
      have hr := read_bits_call_spec st streamBase bpos w proofBase proofLen (1558 + 3 * cur) (1558 + 3 * cur + 2)
        streamBytes (2095812 - 12 * cur) hfa hfj (by simpa [show 1558 + 3 * cur + 1 = 1559 + 3 * cur by omega] using se21_rec_rb cur hcur8)
        stpc rfl stx15 stx17 stxs stxb hstream_end stbytes hw1 hw64 hs_ge_sb (by omega) hend_fit (by omega) (1 + 73 * rem + f)
      constructor
      · intro hbad
        by_cases hthis : bpos + w ≤ 8 * streamBytes.length
        · obtain ⟨m, cm, hcm, mpc, mx31, mreg, mmem, mrun⟩ := hr.2 hthis
          let off_sd := 304 + 32 * cur + 24
          let m' := execInstrBr m (.SD .x21 .x31 (BitVec.ofNat 12 off_sd))
          have hsd_f : fetch cimg m = some (.base (.SD .x21 .x31 (BitVec.ofNat 12 off_sd))) := by
            have hf := fetch_unpackRecInstrs (252 + 3 * cur + 2) (by omega) m (by rw [mpc]; congr 1; omega)
            dsimp only [off_sd] at *; interval_cases cur <;> exact hf
          have hm21 : m.getReg .x21 = BitVec.ofNat 64 REC_BUF :=
            (mreg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stx21
          have hsd_addr : m.getReg .x21 + signExtend12 (BitVec.ofNat 12 off_sd) = BitVec.ofNat 64 (REC_BUF + off_sd) := by
            rw [hm21, se12_ofNat_lt off_sd (by dsimp only [off_sd]; omega), ← BitVec.ofNat_add]
          have hsd_to : (BitVec.ofNat 64 (REC_BUF + off_sd)).toNat = REC_BUF + off_sd := by
            rw [BitVec.toNat_ofNat]; unfold REC_BUF; dsimp only [off_sd]; omega
          have hne_sb : BitVec.ofNat 64 (REC_BUF + off_sd) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := by
            intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold REC_BUF; dsimp only [off_sd]; omega), Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num)] at this; unfold REC_BUF STATE_BUF at this; dsimp only [off_sd] at this; omega
          have hne_s8 : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (REC_BUF + off_sd) := by
            intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num), Nat.mod_eq_of_lt (by unfold REC_BUF; dsimp only [off_sd]; omega)] at this; unfold REC_BUF STATE_BUF at this; dsimp only [off_sd] at this; omega
          have hne_s8_16 : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := by decide
          have hm'_bytes : ∀ k < streamBytes.length, m'.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0 := by
            intro k hk; unfold MachineState.getByte
            have : m'.getMem (alignToDword (BitVec.ofNat 64 (streamBase + k))) = st.getMem (alignToDword (BitVec.ofNat 64 (streamBase + k))) := by
              dsimp only [m', execInstrBr]; rw [getMem_setPC_eq, hsd_addr,
                MachineState.getMem_setMem_ne (alignToDword_ne_of_ge (streamBase + k) (REC_BUF + off_sd) (by omega) (by dsimp only [off_sd]; omega) (by unfold REC_BUF; dsimp only [off_sd]; omega)),
                mmem, MachineState.getMem_setMem_ne (alignToDword_ne_of_ge (streamBase + k) (STATE_BUF + 16) (by omega) (by omega) (by unfold STATE_BUF; norm_num))]
            rw [this]; exact stbytes k hk
          have hnext := ih (cur + 1) m' (f + (73 - (cm + 1))) (by omega)
            (by dsimp only [m', execInstrBr]; rw [pc_setPC, mpc, wordPC_add4]; congr 1)
            (by dsimp only [m', execInstrBr]; rw [getReg_setPC_eq, getReg_setMem_eq, hm21])
            (by dsimp only [m', execInstrBr]; rw [getReg_setPC_eq, getReg_setMem_eq]; exact (mreg .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stx15)
            (by dsimp only [m', execInstrBr]; rw [getReg_setPC_eq, getReg_setMem_eq]; exact (mreg .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stx17)
            (by dsimp only [m', execInstrBr]; rw [getMem_setPC_eq, hsd_addr, MachineState.getMem_setMem_ne hne_s8, mmem, MachineState.getMem_setMem_ne hne_s8_16]; exact stxs)
            (by dsimp only [m', execInstrBr]; rw [getMem_setPC_eq, hsd_addr, MachineState.getMem_setMem_ne hne_sb.symm, mmem, getMem_setMem_self]; congr 1; omega)
            hm'_bytes (by dsimp only [bpos] at hthis; omega)
          obtain ⟨zf, hzf, hze, hzc, hzo⟩ := hnext.1 hbad
          refine ⟨zf.charge (cm + 1) 0, ?_, hze, by dsimp only [Execution.charge]; omega, by dsimp only [Execution.charge]; omega⟩
          rw [show 73 * (rem + 1) + f = 72 + (1 + 73 * rem + f) by omega, mrun,
              show 1 + 73 * rem + f + (72 - cm) = 1 + (73 * rem + (f + (73 - (cm + 1)))) by omega,
              exec_step_one m m' _ _ hsd_f (ord_sd m _ _ _ (by rw [hsd_addr, hsd_to]; unfold REC_BUF; dsimp only [off_sd]; omega) (by rw [hsd_addr, hsd_to]; unfold REC_BUF; dsimp only [off_sd]; omega)),
              hzf]
          simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
            show instructionCycles (.base (.SD .x21 .x31 (BitVec.ofNat 12 off_sd))) = 1 from rfl]
        · obtain ⟨zf, hzf, hze, hzc, hzo⟩ := hr.1 hthis
          refine ⟨zf, ?_, hze, by omega, hzo⟩
          rw [show 73 * (rem + 1) + f = 72 + (1 + 73 * rem + f) by omega, hzf]
      · intro hok
        have hthis : bpos + w ≤ 8 * streamBytes.length := by omega
        obtain ⟨m, cm, hcm, mpc, mx31, mreg, mmem, mrun⟩ := hr.2 hthis
        let off_sd := 304 + 32 * cur + 24
        let m' := execInstrBr m (.SD .x21 .x31 (BitVec.ofNat 12 off_sd))
        have hsd_f : fetch cimg m = some (.base (.SD .x21 .x31 (BitVec.ofNat 12 off_sd))) := by
          have hf := fetch_unpackRecInstrs (252 + 3 * cur + 2) (by omega) m (by rw [mpc]; congr 1; omega)
          dsimp only [off_sd] at *; interval_cases cur <;> exact hf
        have hm21 : m.getReg .x21 = BitVec.ofNat 64 REC_BUF :=
          (mreg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stx21
        have hsd_addr : m.getReg .x21 + signExtend12 (BitVec.ofNat 12 off_sd) = BitVec.ofNat 64 (REC_BUF + off_sd) := by
          rw [hm21, se12_ofNat_lt off_sd (by dsimp only [off_sd]; omega), ← BitVec.ofNat_add]
        have hsd_to : (BitVec.ofNat 64 (REC_BUF + off_sd)).toNat = REC_BUF + off_sd := by
          rw [BitVec.toNat_ofNat]; unfold REC_BUF; dsimp only [off_sd]; omega
        have hne_sb : BitVec.ofNat 64 (REC_BUF + off_sd) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := by
          intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold REC_BUF; dsimp only [off_sd]; omega), Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num)] at this; unfold REC_BUF STATE_BUF at this; dsimp only [off_sd] at this; omega
        have hne_s8 : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (REC_BUF + off_sd) := by
          intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num), Nat.mod_eq_of_lt (by unfold REC_BUF; dsimp only [off_sd]; omega)] at this; unfold REC_BUF STATE_BUF at this; dsimp only [off_sd] at this; omega
        have hne_s8_16 : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := by decide
        have hm'_bytes : ∀ k < streamBytes.length, m'.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0 := by
          intro k hk; unfold MachineState.getByte
          have : m'.getMem (alignToDword (BitVec.ofNat 64 (streamBase + k))) = st.getMem (alignToDword (BitVec.ofNat 64 (streamBase + k))) := by
            dsimp only [m', execInstrBr]; rw [getMem_setPC_eq, hsd_addr,
              MachineState.getMem_setMem_ne (alignToDword_ne_of_ge (streamBase + k) (REC_BUF + off_sd) (by omega) (by dsimp only [off_sd]; omega) (by unfold REC_BUF; dsimp only [off_sd]; omega)),
              mmem, MachineState.getMem_setMem_ne (alignToDword_ne_of_ge (streamBase + k) (STATE_BUF + 16) (by omega) (by omega) (by unfold STATE_BUF; norm_num))]
          rw [this]; exact stbytes k hk
        have hnext := ih (cur + 1) m' (f + (73 - (cm + 1))) (by omega)
          (by dsimp only [m', execInstrBr]; rw [pc_setPC, mpc, wordPC_add4]; congr 1)
          (by dsimp only [m', execInstrBr]; rw [getReg_setPC_eq, getReg_setMem_eq, hm21])
          (by dsimp only [m', execInstrBr]; rw [getReg_setPC_eq, getReg_setMem_eq]; exact (mreg .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stx15)
          (by dsimp only [m', execInstrBr]; rw [getReg_setPC_eq, getReg_setMem_eq]; exact (mreg .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stx17)
          (by dsimp only [m', execInstrBr]; rw [getMem_setPC_eq, hsd_addr, MachineState.getMem_setMem_ne hne_s8, mmem, MachineState.getMem_setMem_ne hne_s8_16]; exact stxs)
          (by dsimp only [m', execInstrBr]; rw [getMem_setPC_eq, hsd_addr, MachineState.getMem_setMem_ne hne_sb.symm, mmem, getMem_setMem_self]; congr 1; omega)
          hm'_bytes (by dsimp only [bpos] at hthis; omega)
        obtain ⟨t, ct, hct, tpc, txb, tvals, tfr, treg, trun⟩ := hnext.2 hok
        refine ⟨t, cm + 1 + ct, by omega, tpc, txb, ?_, ?_, ?_, ?_⟩
        · intro idx h1 h2
          by_cases heq : idx = cur
          · subst heq
            have hne_sb' : BitVec.ofNat 64 (REC_BUF + 304 + 32 * idx + 24) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := by
              intro heq'; have := congrArg BitVec.toNat heq'
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold REC_BUF; omega),
                  Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num)] at this
              unfold REC_BUF STATE_BUF at this; omega
            have hne_later' : ∀ k, idx + 1 ≤ k → k < 8 →
                BitVec.ofNat 64 (REC_BUF + 304 + 32 * idx + 24) ≠ BitVec.ofNat 64 (REC_BUF + 304 + 32 * k + 24) := by
              intro k hk1 hk2 heq'; have := congrArg BitVec.toNat heq'
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold REC_BUF; omega),
                  Nat.mod_eq_of_lt (by unfold REC_BUF; omega)] at this
              unfold REC_BUF at this; omega
            rw [tfr _ hne_sb' hne_later']
            have haddr_eq : REC_BUF + off_sd = REC_BUF + 304 + 32 * idx + 24 := by dsimp only [off_sd]; omega
            dsimp only [m', execInstrBr]; rw [getMem_setPC_eq, hsd_addr, haddr_eq, getMem_setMem_self, mx31]
          · exact tvals idx (by omega) h2
        · intro a ha hidx
          rw [tfr a ha (fun idx h1 h2 => hidx idx (by omega) h2)]
          have hne_cur : a ≠ BitVec.ofNat 64 (REC_BUF + off_sd) := by
            have := hidx cur (le_refl cur) hcur8
            have heq_a : REC_BUF + off_sd = REC_BUF + 304 + 32 * cur + 24 := by dsimp only [off_sd]; omega
            rwa [heq_a]
          dsimp only [m', execInstrBr]; rw [getMem_setPC_eq, hsd_addr, MachineState.getMem_setMem_ne hne_cur, mmem, MachineState.getMem_setMem_ne ha]
        · intro r h1 h7 h10 h12 h14 h28 h29 h30 h31
          exact (treg r h1 h7 h10 h12 h14 h28 h29 h30 h31).trans (by
            dsimp only [m', execInstrBr]; rw [getReg_setPC_eq, getReg_setMem_eq]
            exact mreg r h1 h7 h10 h12 h14 h28 h29 h30 h31)
        · rw [show 73 * (rem + 1) + f = 72 + (1 + 73 * rem + f) by omega, mrun,
              show 1 + 73 * rem + f + (72 - cm) = 1 + (73 * rem + (f + (73 - (cm + 1)))) by omega,
              exec_step_one m m' _ _ hsd_f (ord_sd m _ _ _ (by rw [hsd_addr, hsd_to]; unfold REC_BUF; dsimp only [off_sd]; omega) (by rw [hsd_addr, hsd_to]; unfold REC_BUF; dsimp only [off_sd]; omega)),
              trun]
          simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
            show instructionCycles (.base (.SD .x21 .x31 (BitVec.ofNat 12 off_sd))) = 1 from rfl,
            show f + (73 - (cm + 1)) + (73 * rem - ct) = f + (73 * (rem + 1) - (cm + 1 + ct)) by omega]
          congr 1; funext z; cases z; simp [Execution.charge]; omega
  exact hiter (8 - j) j s fuel (by omega) hpc hx21 hx15 hx17 hxs hxb hbytes hbp_le

theorem se13_136 (base : Nat) (hfit : 4096 + 4 * (base + 34) < 2 ^ 64) :
    wordPC base + signExtend13 (BitVec.ofNat 13 136) = wordPC (base + 34) := by
  rw [se13_ofNat_lt 136 (by omega)]
  exact wordPC_add_words base 34 hfit

theorem qmap_jal_tgt (arm : Nat) (harm : arm < 4) :
    wordPC (1366 + 35 * arm) + signExtend21 (BitVec.ofNat 21 (424 - 140 * arm)) = wordPC 1472 := by
  have hlt : 424 - 140 * arm < 2 ^ 21 := by omega
  have hval : signExtend21 (BitVec.ofNat 21 (424 - 140 * arm)) = BitVec.ofNat 64 (424 - 140 * arm) := by
    interval_cases arm <;> decide
  rw [hval]; unfold wordPC; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  interval_cases arm <;> norm_num

/-- Runs the 4-arm `QMAPS` quartet normalization (`ch[1330..1472)` → `wordPC 1472`). -/
theorem qmap_dispatch_run (s : MachineState) (posPtr pos recPtr fuel : Nat)
    (hpc : s.pc = wordPC 1330)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 posPtr)
    (hpos : s.getMem (BitVec.ofNat 64 posPtr) = BitVec.ofNat 64 pos)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 recPtr)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 REC_BUF)
    (hpos_al : posPtr % 8 = 0) (hpos_fit : posPtr + 8 ≤ MEM_CAP)
    (hrec_al : recPtr % 8 = 0) (hrec_hi : recPtr + 488 ≤ MEM_CAP)
    (hdisj : recPtr + 488 ≤ REC_BUF ∨ REC_BUF + 560 ≤ recPtr) :
    let r := pos % 4
    ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ 43 ∧
      t.pc = wordPC 1472 ∧
      (∀ p ∈ qmapPairs r, t.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1))) ∧
      (∀ a, (∀ p ∈ qmapPairs r, a ≠ BitVec.ofNat 64 (REC_BUF + p.2)) → t.getMem a = s.getMem a) ∧
      (∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x31 → t.getReg reg = s.getReg reg) ∧
      execute cimg (43 + fuel) s false =
        (do let z ← execute cimg (fuel + (43 - cyc)) t false; pure (z.charge cyc 0)) := by
  intro r
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hr4 : r < 4 := Nat.mod_lt _ (by decide)
  -- 24..25: LD x6, 0(x8); ANDI x6, x6, 3
  let s1 := execInstrBr s (.LD .x6 .x8 (BitVec.ofNat 12 0))
  let s2 := execInstrBr s1 (.ANDI .x6 .x6 (BitVec.ofNat 12 3))
  have hp1 : s1.pc = wordPC 1331 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have hp2 : s2.pc = wordPC 1332 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, hp1, wordPC_add4]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 pos := by
    dsimp only [s1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), hx8, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
    exact hpos
  have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 r := by
    dsimp only [s2, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), hs1_x6, se12_ofNat_lt 3 (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (3 : Nat) % 2 ^ 64 = 3 by norm_num, show (3 : Nat) = 2 ^ 2 - 1 by norm_num,
        Nat.and_two_pow_sub_one_eq_mod]
    dsimp only [r]; rw [Nat.mod_eq_of_lt (by omega : pos % 4 < 2 ^ 64)]; omega
  have hs2_mem : s2.mem = s.mem := rfl
  have hs2_reg : ∀ reg, reg ≠ .x6 → s2.getReg reg = s.getReg reg := fun reg h6 => by
    dsimp only [s2, s1, execInstrBr]; simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ h6]
  have hpre2 : ∀ f', execute cimg (2 + f') s false = (do let z ← execute cimg f' s2 false; pure (z.charge 2 0)) := fun f' => by
    rw [show 2 + f' = 1 + (1 + f') by omega,
        exec_step_one s s1 _ _ (fetch_unpackRecInstrs 24 (by decide) s (by rw [hpc]))
          (ord_ld s _ _ _ (by rw [hx8, se12_ofNat_lt 0 (by omega), BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show posPtr < 2 ^ 64 by rw [hmc] at hpos_fit; omega)]; exact hpos_al)
                          (by rw [hx8, se12_ofNat_lt 0 (by omega), BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show posPtr < 2 ^ 64 by rw [hmc] at hpos_fit; omega)]; exact hpos_fit)),
        exec_step_one s1 s2 _ _ (fetch_unpackRecInstrs 25 (by decide) s1 (by rw [hp1])) (ord_andi s1 _ _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero, hcyc_rec 24 (by decide), hcyc_rec 25 (by decide)]
  -- Skip `arm` non-matching arms (2 cycles each)
  have hskip : ∀ (k arm : Nat) (st : MachineState) (f : Nat),
      arm + k = r → st.pc = wordPC (1332 + 35 * arm) → st.getReg .x6 = BitVec.ofNat 64 r →
      ∃ u : MachineState, u.pc = wordPC (1332 + 35 * r) ∧
        (∀ reg, reg ≠ .x7 → u.getReg reg = st.getReg reg) ∧ u.mem = st.mem ∧
        execute cimg (2 * k + f) st false = (do let z ← execute cimg f u false; pure (z.charge (2 * k) 0)) := by
    intro k; induction k with
    | zero =>
      intro arm st f hsum stpc _
      have heq : arm = r := by omega
      subst heq; refine ⟨st, stpc, fun _ _ => rfl, rfl, ?_⟩
      simp only [Nat.mul_zero, Nat.zero_add]
      have hc0 : ∀ z : Execution, z.charge 0 0 = z := fun z => by cases z; simp [Execution.charge]
      simp only [hc0, bind_pure, Nat.add_zero]
    | succ k ih =>
      intro arm st f hsum stpc stx6
      have ha4 : arm < 4 := by omega
      let u1 := execInstrBr st (.ADDI .x7 .x0 (BitVec.ofNat 12 arm))
      let u2 := execInstrBr u1 (.BNE .x6 .x7 (BitVec.ofNat 13 136))
      have hf0 : fetch cimg st = some (.base (.ADDI .x7 .x0 (BitVec.ofNat 12 arm))) := by
        have hf := fetch_unpackRecInstrs (26 + 35 * arm) (by omega) st (by rw [stpc]; congr 1; omega)
        interval_cases arm <;> exact hf
      have hp_u1 : u1.pc = wordPC (1332 + 35 * arm + 1) := by dsimp only [u1, execInstrBr]; rw [pc_setPC, stpc, wordPC_add4]
      have hf1 : fetch cimg u1 = some (.base (.BNE .x6 .x7 (BitVec.ofNat 13 136))) := by
        have hf := fetch_unpackRecInstrs (26 + 35 * arm + 1) (by omega) u1 (by rw [hp_u1]; congr 1; omega)
        interval_cases arm <;> exact hf
      have hu1_x6 : u1.getReg .x6 = BitVec.ofNat 64 r := by
        dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7), stx6]
      have hu1_x7 : u1.getReg .x7 = BitVec.ofNat 64 arm := by
        dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), se12_ofNat_lt arm (by omega)]
        change 0 + _ = _; exact BitVec.zero_add _
      have hbne : (u1.getReg .x6 != u1.getReg .x7) = true := by
        rw [bne_iff_ne, hu1_x6, hu1_x7]; intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64), Nat.mod_eq_of_lt (by omega : arm < 2 ^ 64)] at this
        omega
      have hu2_eq : u2 = u1.setPC (u1.pc + signExtend13 (BitVec.ofNat 13 136)) := by dsimp only [u2, execInstrBr]; exact ite_eq_left hbne
      have hp_u2 : u2.pc = wordPC (1332 + 35 * (arm + 1)) := by
        rw [hu2_eq, pc_setPC, hp_u1]; exact (se13_136 (1332 + 35 * arm + 1) (by omega)).trans (by congr 1)
      have hu2_reg : ∀ reg, reg ≠ .x7 → u2.getReg reg = st.getReg reg := fun reg h7 => by
        rw [hu2_eq, getReg_setPC]; dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
      have hu2_mem : u2.mem = st.mem := by rw [hu2_eq]; rfl
      obtain ⟨v, vpc, vreg, vmem, vrun⟩ := ih (arm + 1) u2 f (by omega) hp_u2 ((hu2_reg .x6 (by decide)).trans stx6)
      refine ⟨v, vpc, fun reg h7 => (vreg reg h7).trans (hu2_reg reg h7), vmem.trans hu2_mem, ?_⟩
      rw [show 2 * (k + 1) + f = 1 + (1 + (2 * k + f)) by omega,
          exec_step_one st u1 _ _ hf0 (ord_addi st _ _ _),
          exec_step_one u1 u2 _ _ hf1 (ord_bne u1 _ _ _), vrun]
      simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
        show instructionCycles (.base (.ADDI .x7 .x0 (BitVec.ofNat 12 arm))) = 1 from rfl,
        show instructionCycles (.base (.BNE .x6 .x7 (BitVec.ofNat 13 136))) = 1 from rfl]
      congr 1; funext z; cases z; simp [Execution.charge]; omega
  obtain ⟨u, upc, ureg, umem, urun⟩ := hskip r 0 s2 (41 - 2 * r + fuel) (by omega) hp2 hs2_x6
  -- Matching arm `r`: ADDI x7, r; BNE (not taken); copyPairs (32); JAL -> 1472
  let a1 := execInstrBr u (.ADDI .x7 .x0 (BitVec.ofNat 12 r))
  let a2 := execInstrBr a1 (.BNE .x6 .x7 (BitVec.ofNat 13 136))
  have hf_a0 : fetch cimg u = some (.base (.ADDI .x7 .x0 (BitVec.ofNat 12 r))) := by
    have hf := fetch_unpackRecInstrs (26 + 35 * r) (by omega) u (by rw [upc]; congr 1; omega)
    interval_cases r <;> exact hf
  have hp_a1 : a1.pc = wordPC (1332 + 35 * r + 1) := by dsimp only [a1, execInstrBr]; rw [pc_setPC, upc, wordPC_add4]
  have hf_a1 : fetch cimg a1 = some (.base (.BNE .x6 .x7 (BitVec.ofNat 13 136))) := by
    have hf := fetch_unpackRecInstrs (26 + 35 * r + 1) (by omega) a1 (by rw [hp_a1]; congr 1; omega)
    interval_cases r <;> exact hf
  have ha1_eq : a1.getReg .x6 = a1.getReg .x7 := by
    dsimp only [a1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0),
        (ureg .x6 (by decide)).trans hs2_x6, se12_ofNat_lt r (by omega)]
    change _ = 0 + _; exact (BitVec.zero_add _).symm
  have hnbne : ¬ ((a1.getReg .x6 != a1.getReg .x7) = true) := by rw [bne_iff_ne, not_not]; exact ha1_eq
  have ha2_eq : a2 = a1.setPC (a1.pc + 4) := by dsimp only [a2, execInstrBr]; exact ite_eq_right hnbne
  have hp_a2 : a2.pc = wordPC (1306 + (28 + 35 * r)) := by
    rw [ha2_eq, pc_setPC, hp_a1, wordPC_add4]; congr 1; omega
  have ha2_reg : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → a2.getReg reg = s.getReg reg := fun reg h6 h7 => by
    rw [ha2_eq, getReg_setPC]; dsimp only [a1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
    exact (ureg reg h7).trans (hs2_reg reg h6)
  have ha2_mem : a2.mem = s.mem := by rw [ha2_eq]; exact umem.trans hs2_mem
  have hq_len : (qmapPairs r).length = 16 := by interval_cases r <;> decide
  have hq_nd : ((qmapPairs r).map Prod.snd).Nodup := by interval_cases r <;> decide
  have hq_ok : ∀ p ∈ qmapPairs r, p.1 < 488 ∧ p.1 % 8 = 0 ∧ p.2 < 560 ∧ p.2 % 8 = 0 := by
    interval_cases r <;> decide
  have hq_fetch : ∀ j < 2 * (qmapPairs r).length, ∀ w : MachineState, w.pc = wordPC (1306 + (28 + 35 * r) + j) →
      fetch cimg w = some (.base ((copyPairsInstrs (qmapPairs r)).getD j .EBREAK)) := by
    intro j hj w wpc
    have hj32 : j < 32 := by omega
    have hf := fetch_unpackRecInstrs (28 + 35 * r + j) (by omega) w (by rw [wpc]; congr 1; omega)
    interval_cases r <;> interval_cases j <;> exact hf
  obtain ⟨c, cpc, cmem_eq, cmem_fr, creg, crun⟩ :=
    copy_pairs_run_nd a2 (28 + 35 * r) recPtr (qmapPairs r) (1 + (fuel + (43 - (2 * r + 37))))
      (by omega) hq_fetch hp_a2
      ((ha2_reg .x28 (by decide) (by decide)).trans hx28)
      ((ha2_reg .x21 (by decide) (by decide)).trans hx21)
      hrec_al hrec_hi hdisj hq_nd hq_ok
  have hc_pc : c.pc = wordPC (1366 + 35 * r) := by rw [cpc]; congr 1; omega
  have hf_jal : fetch cimg c = some (.base (.JAL .x0 (BitVec.ofNat 21 (424 - 140 * r)))) := by
    have hf := fetch_unpackRecInstrs (60 + 35 * r) (by omega) c (by rw [hc_pc]; congr 1; omega)
    interval_cases r <;> exact hf
  let t := execInstrBr c (.JAL .x0 (BitVec.ofNat 21 (424 - 140 * r)))
  have ht_pc : t.pc = wordPC 1472 := by dsimp only [t, execInstrBr]; rw [pc_setPC, hc_pc]; exact qmap_jal_tgt r hr4
  have ht_mem : t.mem = c.mem := rfl
  have ht_reg : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x31 → t.getReg reg = s.getReg reg := fun reg h6 h7 h31 => by
    have : t.getReg reg = c.getReg reg := by dsimp only [t, execInstrBr]; rw [getReg_setPC]; simp [MachineState.setReg, MachineState.getReg]
    exact this.trans ((creg reg h31).trans (ha2_reg reg h6 h7))
  refine ⟨t, 2 * r + 37, by omega, ht_pc,
    fun p hp => by
      have htm : t.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) = c.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) := by simp [MachineState.getMem, ht_mem]
      rw [htm, cmem_eq p hp]; simp [MachineState.getMem, ha2_mem],
    fun a ha => by
      have htm : t.getMem a = c.getMem a := by simp [MachineState.getMem, ht_mem]
      rw [htm, cmem_fr a ha]; simp [MachineState.getMem, ha2_mem],
    ht_reg, ?_⟩
  rw [show 43 + fuel = 2 + (2 * r + (41 - 2 * r + fuel)) by omega,
      hpre2 _, urun,
      show 41 - 2 * r + fuel = 1 + (1 + (2 * (qmapPairs r).length + (1 + (fuel + (43 - (2 * r + 37)))))) by omega,
      exec_step_one u a1 _ _ hf_a0 (ord_addi u _ _ _),
      exec_step_one a1 a2 _ _ hf_a1 (ord_bne a1 _ _ _),
      crun,
      exec_step_one c t _ _ hf_jal (ord_jal c _ _)]
  simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
    show instructionCycles (.base (.ADDI .x7 .x0 (BitVec.ofNat 12 r))) = 1 from rfl,
    show instructionCycles (.base (.BNE .x6 .x7 (BitVec.ofNat 13 136))) = 1 from rfl,
    show instructionCycles (.base (.JAL .x0 (BitVec.ofNat 21 (424 - 140 * r)))) = 1 from rfl]
  congr 1; funext z; cases z; simp [Execution.charge]; omega

private theorem unpack_fetch_prePairs (j : Nat) (hj : j < 2 * prePairs.length) (u : MachineState)
    (upc : u.pc = wordPC (1306 + 6 + j)) :
    fetch cimg u = some (.base ((copyPairsInstrs prePairs).getD j .EBREAK)) := by
  have hj18 : j < 18 := by simpa [prePairs] using hj
  have hf := fetch_unpackRecInstrs (6 + j) (by omega) u (by rw [upc]; congr 1; omega)
  interval_cases j <;> exact hf

private theorem unpack_fetch_bandAPairs (j : Nat) (hj : j < 2 * bandAPairs.length) (u : MachineState)
    (upc : u.pc = wordPC (1306 + 166 + j)) :
    fetch cimg u = some (.base ((copyPairsInstrs bandAPairs).getD j .EBREAK)) := by
  have hj18 : j < 18 := by simpa [bandAPairs] using hj
  have hf := fetch_unpackRecInstrs (166 + j) (by omega) u (by rw [upc]; congr 1; omega)
  interval_cases j <;> exact hf

private theorem unpack_fetch_bandBPairs (j : Nat) (hj : j < 2 * bandBPairs.length) (u : MachineState)
    (upc : u.pc = wordPC (1306 + 204 + j)) :
    fetch cimg u = some (.base ((copyPairsInstrs bandBPairs).getD j .EBREAK)) := by
  have hj48 : j < 48 := by simpa [bandBPairs] using hj
  have hf := fetch_unpackRecInstrs (204 + j) (by omega) u (by rw [upc]; congr 1; omega)
  interval_cases j <;> exact hf

private theorem unpack_entry_to_e6 (s : MachineState) (recPtr retIdx : Nat)
    (hpc : s.pc = wordPC 1306)
    (hx1 : s.getReg .x1 = wordPC retIdx)
    (hrec : s.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 recPtr)
    (hrec_hi : recPtr + 488 ≤ MEM_CAP) :
    ∃ e6 : MachineState,
      e6.pc = wordPC 1312 ∧
      e6.getReg .x21 = BitVec.ofNat 64 REC_BUF ∧
      e6.getReg .x28 = BitVec.ofNat 64 recPtr ∧
      e6.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 (recPtr + 488) ∧
      e6.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) = wordPC retIdx ∧
      (∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 0) → a ≠ BitVec.ofNat 64 (STATE_BUF + 24) →
        e6.getMem a = s.getMem a) ∧
      (∀ reg, reg ≠ .x21 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → e6.getReg reg = s.getReg reg) ∧
      (∀ f', execute cimg (6 + f') s false =
        (do let z ← execute cimg f' e6 false; pure (z.charge 6 0))) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hb0 := state_buf_off_valid 0 (Or.inl rfl)
  have hb24 := state_buf_off_valid 24 (Or.inr (Or.inr (Or.inr rfl)))
  let e1 := execInstrBr s (.LUI .x30 (BitVec.ofNat 20 86))
  let e2 := execInstrBr e1 (.SD .x30 .x1 (BitVec.ofNat 12 24))
  let e3 := execInstrBr e2 (.LD .x28 .x30 (BitVec.ofNat 12 0))
  let e4 := execInstrBr e3 (.ADDI .x29 .x28 (BitVec.ofNat 12 488))
  let e5 := execInstrBr e4 (.SD .x30 .x29 (BitVec.ofNat 12 0))
  let e6 := execInstrBr e5 (.LUI .x21 (BitVec.ofNat 20 80))
  have he1_30 : e1.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    dsimp only [e1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x30 ≠ .x0)]; exact lui_86_val_rec
  have he6_21 : e6.getReg .x21 = BitVec.ofNat 64 REC_BUF := by
    dsimp only [e6, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x21 ≠ .x0)]; exact lui_80_val
  have he6_pc : e6.pc = wordPC 1312 := by
    dsimp only [e6, e5, e4, e3, e2, e1, execInstrBr]; simp only [pc_setPC, hpc, wordPC_add4]
  have hne_sb0_24 : BitVec.ofNat 64 (STATE_BUF + 0) ≠ BitVec.ofNat 64 (STATE_BUF + 24) := by
    intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; unfold STATE_BUF at this; norm_num at this
  have he1_m : e1.mem = s.mem := by dsimp only [e1, execInstrBr]; rw [mem_setPC, mem_setReg]
  have he2_30 : e2.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [e2, execInstrBr]; rw [getReg_setPC, getReg_setMem, he1_30]
  have he2_m : ∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 24) → e2.getMem a = s.getMem a := fun a ha => by
    dsimp only [e2, execInstrBr]; rw [getMem_setPC_eq, he1_30, hb24.1, MachineState.getMem_setMem_ne ha]; simp [MachineState.getMem, he1_m]
  have he2_24 : e2.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) = wordPC retIdx := by
    dsimp only [e2, execInstrBr]; rw [getMem_setPC_eq, he1_30, hb24.1, getMem_setMem_self]
    dsimp only [e1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ .x30), hx1]
  have he3_28 : e3.getReg .x28 = BitVec.ofNat 64 recPtr := by
    dsimp only [e3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), he2_30, hb0.1, he2_m _ hne_sb0_24, hrec]
  have he3_30 : e3.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [e3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x28), he2_30]
  have he3_m : e3.mem = e2.mem := by dsimp only [e3, execInstrBr]; rw [mem_setPC, mem_setReg]
  have he4_29 : e4.getReg .x29 = BitVec.ofNat 64 (recPtr + 488) := by
    dsimp only [e4, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0), he3_28, se12_ofNat_lt 488 (by omega), ← BitVec.ofNat_add]
  have he4_28 : e4.getReg .x28 = BitVec.ofNat 64 recPtr := by dsimp only [e4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x29), he3_28]
  have he4_30 : e4.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [e4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x29), he3_30]
  have he4_m : e4.mem = e3.mem := by dsimp only [e4, execInstrBr]; rw [mem_setPC, mem_setReg]
  have he5_m : ∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 0) → e5.getMem a = e2.getMem a := fun a ha => by
    dsimp only [e5, execInstrBr]; rw [getMem_setPC_eq, he4_30, hb0.1, MachineState.getMem_setMem_ne ha]; simp [MachineState.getMem, he4_m, he3_m]
  have he5_0 : e5.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 (recPtr + 488) := by
    dsimp only [e5, execInstrBr]; rw [getMem_setPC_eq, he4_30, hb0.1, getMem_setMem_self, he4_29]
  have he6_m : e6.mem = e5.mem := by dsimp only [e6, execInstrBr]; rw [mem_setPC, mem_setReg]
  have he6_28 : e6.getReg .x28 = BitVec.ofNat 64 recPtr := by
    dsimp only [e6, e5, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x21), getReg_setPC, getReg_setMem, he4_28]
  have he6_mem : ∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 0) → a ≠ BitVec.ofNat 64 (STATE_BUF + 24) →
      e6.getMem a = s.getMem a := fun a h0 h24 => by
    have h65 : e6.getMem a = e5.getMem a := by simp [MachineState.getMem, he6_m]
    rw [h65, he5_m a h0, he2_m a h24]
  have he6_sb0 : e6.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 (recPtr + 488) := by
    have h65 : e6.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = e5.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) := by simp [MachineState.getMem, he6_m]
    rw [h65, he5_0]
  have he6_sb24 : e6.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) = wordPC retIdx := by
    have h65 : e6.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) = e5.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) := by simp [MachineState.getMem, he6_m]
    rw [h65, he5_m _ hne_sb0_24.symm, he2_24]
  have he6_reg : ∀ reg, reg ≠ .x21 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → e6.getReg reg = s.getReg reg := by
    intro reg h21 h28 h29 h30
    dsimp only [e6, e5, e4, e3, e2, e1, execInstrBr]
    simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ h21, getReg_setReg_ne _ _ _ _ h28,
      getReg_setReg_ne _ _ _ _ h29, getReg_setReg_ne _ _ _ _ h30]
  refine ⟨e6, he6_pc, he6_21, he6_28, he6_sb0, he6_sb24, he6_mem, he6_reg, ?_⟩
  intro f'
  have hp1' : e1.pc = wordPC 1307 := by dsimp only [e1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have hp2' : e2.pc = wordPC 1308 := by dsimp only [e2, execInstrBr]; rw [pc_setPC, hp1', wordPC_add4]
  have hp3' : e3.pc = wordPC 1309 := by dsimp only [e3, execInstrBr]; rw [pc_setPC, hp2', wordPC_add4]
  have hp4' : e4.pc = wordPC 1310 := by dsimp only [e4, execInstrBr]; rw [pc_setPC, hp3', wordPC_add4]
  have hp5' : e5.pc = wordPC 1311 := by dsimp only [e5, execInstrBr]; rw [pc_setPC, hp4', wordPC_add4]
  have h30_2 : e2.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [e2, execInstrBr]; rw [getReg_setPC, getReg_setMem, he1_30]
  have h30_4 : e4.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    dsimp only [e4, e3, execInstrBr]; simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x29), getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x28), h30_2]
  rw [show 6 + f' = 1 + (1 + (1 + (1 + (1 + (1 + f'))))) by omega,
      exec_step_one s e1 _ _ (fetch_unpackRecInstrs 0 (by decide) s hpc) (ord_lui s _ _),
      exec_step_one e1 e2 _ _ (fetch_unpackRecInstrs 1 (by decide) e1 hp1') (ord_sd e1 _ _ _ (by rw [he1_30]; exact hb24.2.1) (by rw [he1_30]; exact hb24.2.2)),
      exec_step_one e2 e3 _ _ (fetch_unpackRecInstrs 2 (by decide) e2 hp2') (ord_ld e2 _ _ _ (by rw [h30_2]; exact hb0.2.1) (by rw [h30_2]; exact hb0.2.2)),
      exec_step_one e3 e4 _ _ (fetch_unpackRecInstrs 3 (by decide) e3 hp3') (ord_addi e3 _ _ _),
      exec_step_one e4 e5 _ _ (fetch_unpackRecInstrs 4 (by decide) e4 hp4') (ord_sd e4 _ _ _ (by rw [h30_4]; exact hb0.2.1) (by rw [h30_4]; exact hb0.2.2)),
      exec_step_one e5 e6 _ _ (fetch_unpackRecInstrs 5 (by decide) e5 hp5') (ord_lui e5 _ _)]
  simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
    hcyc_rec 0 (by decide), hcyc_rec 1 (by decide), hcyc_rec 2 (by decide),
    hcyc_rec 3 (by decide), hcyc_rec 4 (by decide), hcyc_rec 5 (by decide)]

private theorem unpack_epi_from_b4 (b4 : MachineState) (hb4_pc : b4.pc = wordPC 1582) :
    ∃ t : MachineState,
      t.pc = wordPC 494 ∧
      t.mem = b4.mem ∧
      t.getReg .x1 = b4.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) ∧
      (∀ reg, reg ≠ .x1 → reg ≠ .x30 → t.getReg reg = b4.getReg reg) ∧
      (∀ f', execute cimg (3 + f') b4 false =
        (do let z ← execute cimg f' t false; pure (z.charge 3 0))) := by
  have hb24 := state_buf_off_valid 24 (Or.inr (Or.inr (Or.inr rfl)))
  let x1 := execInstrBr b4 (.LUI .x30 (BitVec.ofNat 20 86))
  let x2 := execInstrBr x1 (.LD .x1 .x30 (BitVec.ofNat 12 24))
  let t := execInstrBr x2 (.JAL .x0 (BitVec.ofNat 21 2092792))
  have hx1_30 : x1.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    dsimp only [x1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x30 ≠ .x0)]; exact lui_86_val_rec
  have hx1_pc : x1.pc = wordPC 1583 := by dsimp only [x1, execInstrBr]; rw [pc_setPC, hb4_pc, wordPC_add4]
  have hx2_pc : x2.pc = wordPC 1584 := by dsimp only [x2, execInstrBr]; rw [pc_setPC, hx1_pc, wordPC_add4]
  have ht_pc : t.pc = wordPC 494 := by dsimp only [t, execInstrBr]; rw [pc_setPC, hx2_pc]; exact se21_rec_to_494
  have ht_mem : t.mem = b4.mem := rfl
  have ht_1 : t.getReg .x1 = b4.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) := by
    have h1 : t.getReg .x1 = x2.getReg .x1 := by
      dsimp only [t, execInstrBr]; rw [getReg_setPC]; simp [MachineState.setReg, MachineState.getReg]
    rw [h1]; dsimp only [x2, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x1 ≠ .x0), hx1_30, hb24.1]; rfl
  have ht_reg : ∀ reg, reg ≠ .x1 → reg ≠ .x30 → t.getReg reg = b4.getReg reg := fun reg h1 h30 => by
    dsimp only [t, x2, x1, execInstrBr]
    rw [getReg_setPC, show ∀ (st : MachineState) v, (st.setReg .x0 v).getReg reg = st.getReg reg from fun st v => by simp [MachineState.setReg, MachineState.getReg],
        getReg_setPC, getReg_setReg_ne _ _ _ _ h1, getReg_setPC, getReg_setReg_ne _ _ _ _ h30]
  refine ⟨t, ht_pc, ht_mem, ht_1, ht_reg, ?_⟩
  intro f'
  rw [show 3 + f' = 1 + (1 + (1 + f')) by omega,
      exec_step_one b4 x1 _ _ (fetch_unpackRecInstrs 276 (by decide) b4 (by rw [hb4_pc])) (ord_lui b4 _ _),
      exec_step_one x1 x2 _ _ (fetch_unpackRecInstrs 277 (by decide) x1 (by rw [hx1_pc]))
        (ord_ld x1 _ _ _ (by rw [hx1_30]; exact hb24.2.1) (by rw [hx1_30]; exact hb24.2.2)),
      exec_step_one x2 t _ _ (fetch_unpackRecInstrs 278 (by decide) x2 (by rw [hx2_pc])) (ord_jal x2 _ _)]
  simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
    hcyc_rec 276 (by decide), hcyc_rec 277 (by decide), hcyc_rec 278 (by decide)]

/-- Complete `unpack_rec` execution (`ch[1306..1585)` → `wordPC 494` or `.failure`). -/
theorem unpack_rec_run (s : MachineState) (posPtr pos recPtr streamBase startBit proofBase proofLen retIdx : Nat)
    (streamBytes : List Byte) (fuel : Nat)
    (hpc : s.pc = wordPC 1306)
    (hx1 : s.getReg .x1 = wordPC retIdx)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 posPtr)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 proofBase)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hpos : s.getMem (BitVec.ofNat 64 posPtr) = BitVec.ofNat 64 pos)
    (hrec : s.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 recPtr)
    (hxs : s.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase)
    (hxb : s.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 startBit)
    (hstream_end : proofBase + proofLen = streamBase + streamBytes.length)
    (hbytes : ∀ k < streamBytes.length, s.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0)
    (hpos_al : posPtr % 8 = 0) (hpos_fit : posPtr + 8 ≤ MEM_CAP)
    (hpos_disj_rec : posPtr + 8 ≤ REC_BUF ∨ REC_BUF + 560 ≤ posPtr)
    (hpos_disj_sb : posPtr + 8 ≤ STATE_BUF ∨ STATE_BUF + 32 ≤ posPtr)
    (hrec_al : recPtr % 8 = 0) (hrec_hi : recPtr + 488 ≤ MEM_CAP)
    (hrec_disj_rec : recPtr + 488 ≤ REC_BUF ∨ REC_BUF + 560 ≤ recPtr)
    (hrec_disj_sb : recPtr + 488 ≤ STATE_BUF ∨ STATE_BUF + 32 ≤ recPtr)
    (hs_ge : STATE_BUF + 32 ≤ streamBase)
    (hend_fit : proofBase + proofLen + 8 ≤ MEM_CAP)
    (hbw_fit : startBit + 334 + 7 < 2 ^ 64)
    (hbp_le : startBit ≤ 8 * streamBytes.length) :
    let totalBound := 740
    let r := pos % 4
    let d0 := s.getMem (BitVec.ofNat 64 (recPtr + 272))
    let d1 := s.getMem (BitVec.ofNat 64 (recPtr + 280))
    let d2 := s.getMem (BitVec.ofNat 64 (recPtr + 288))
    (¬ (startBit + 334 ≤ 8 * streamBytes.length) →
      ∃ z : Execution, execute cimg (totalBound + fuel) s false = pure z ∧
        z.exit = .failure ∧ z.cycles ≤ totalBound ∧ z.oracleCalls = 0) ∧
    (startBit + 334 ≤ 8 * streamBytes.length →
      ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ totalBound ∧
        t.pc = wordPC 494 ∧
        t.getReg .x1 = wordPC retIdx ∧
        t.getReg .x21 = BitVec.ofNat 64 REC_BUF ∧
        t.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 (recPtr + 488) ∧
        t.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (startBit + 334) ∧
        (∀ p ∈ prePairs, t.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1))) ∧
        (∀ p ∈ qmapPairs r, t.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1))) ∧
        (∀ p ∈ bandAPairs, t.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1))) ∧
        (∀ p ∈ bandBPairs, t.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1))) ∧
        t.getMem (BitVec.ofNat 64 (REC_BUF + 200)) = (d0 <<< 16) >>> 16 ∧
        t.getMem (BitVec.ofNat 64 (REC_BUF + 232)) = ((d0 >>> 48) ||| (d1 <<< 16)) <<< 16 >>> 16 ∧
        t.getMem (BitVec.ofNat 64 (REC_BUF + 264)) = ((d1 >>> 32) ||| (d2 <<< 32)) <<< 16 >>> 16 ∧
        t.getMem (BitVec.ofNat 64 (REC_BUF + 296)) = d2 >>> 16 ∧
        (∀ idx, idx < 8 →
          t.getMem (BitVec.ofNat 64 (REC_BUF + 304 + 32 * idx + 24)) =
            BitVec.ofNat 64 (natOfBits (capNodeBits streamBytes (startBit + tailOffset idx) (tailW.getD idx 0)))) ∧
        (∀ reg, reg ≠ .x1 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x14 →
                reg ≠ .x21 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → t.getReg reg = s.getReg reg) ∧
        execute cimg (totalBound + fuel) s false =
          (do let z ← execute cimg (fuel + (totalBound - cyc)) t false; pure (z.charge cyc 0))) := by
  intro totalBound r d0 d1 d2
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hb0 := state_buf_off_valid 0 (Or.inl rfl)
  have hb8 := state_buf_off_valid 8 (Or.inr (Or.inl rfl))
  have hb16 := state_buf_off_valid 16 (Or.inr (Or.inr (Or.inl rfl)))
  have hb24 := state_buf_off_valid 24 (Or.inr (Or.inr (Or.inr rfl)))
  -- Entry 0..5: factored helper (breaks let-chain)
  obtain ⟨e6, he6_pc, he6_21, he6_28, he6_sb0, he6_sb24, he6_mem, he6_reg, hpre6⟩ :=
    unpack_entry_to_e6 s recPtr retIdx hpc hx1 hrec hrec_hi
  -- Helper: REC_BUF+off ≠ STATE_BUF+sb and REC_BUF+off ≠ recPtr+so
  have hne_rec_sb : ∀ off sb, off < 560 → (sb = 0 ∨ sb = 8 ∨ sb = 16 ∨ sb = 24) →
      BitVec.ofNat 64 (REC_BUF + off) ≠ BitVec.ofNat 64 (STATE_BUF + sb) := by
    intro off sb h1 h2 heq; have := congrArg BitVec.toNat heq
    rcases h2 with rfl|rfl|rfl|rfl <;> (rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold REC_BUF; omega), Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num)] at this; unfold REC_BUF STATE_BUF at this; omega)
  have hne_rec_src : ∀ off so, off < 560 → so < 488 →
      BitVec.ofNat 64 (REC_BUF + off) ≠ BitVec.ofNat 64 (recPtr + so) := by
    intro off so h1 h2 heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold REC_BUF; omega), Nat.mod_eq_of_lt (by omega)] at this
    rcases hrec_disj_rec with hd | hd <;> omega
  have hne_src_sb : ∀ so sb, so < 488 → (sb = 0 ∨ sb = 8 ∨ sb = 16 ∨ sb = 24) →
      BitVec.ofNat 64 (recPtr + so) ≠ BitVec.ofNat 64 (STATE_BUF + sb) := by
    intro so sb h1 h2 heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold STATE_BUF; rcases h2 with rfl|rfl|rfl|rfl <;> omega)] at this
    rcases hrec_disj_sb with hd | hd <;> rcases h2 with rfl|rfl|rfl|rfl <;> omega
  -- 6..23: prePairs (18 cycles)
  obtain ⟨p1, hp1_pc, hp1_eq, hp1_fr, hp1_reg, hp1_run⟩ :=
    copy_pairs_run_nd e6 6 recPtr prePairs (716 + fuel) (by decide) unpack_fetch_prePairs
      (by rw [he6_pc]) he6_28 he6_21 hrec_al hrec_hi hrec_disj_rec (by decide) (by decide)
  -- 24..165: qmap_dispatch_run (≤ 43 cycles)
  have hne_pos_sb : ∀ sb, (sb = 0 ∨ sb = 24) → BitVec.ofNat 64 posPtr ≠ BitVec.ofNat 64 (STATE_BUF + sb) := by
    intro sb hsb heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by unfold STATE_BUF; rcases hsb with rfl|rfl <;> omega)] at this
    rcases hpos_disj_sb with hd | hd <;> rcases hsb with rfl|rfl <;> omega
  have hne_pos_rec : ∀ off, off < 560 → BitVec.ofNat 64 posPtr ≠ BitVec.ofNat 64 (REC_BUF + off) := by
    intro off hoff heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by unfold REC_BUF; omega)] at this
    rcases hpos_disj_rec with hd | hd <;> omega
  have hp1_x8 : p1.getReg .x8 = BitVec.ofNat 64 posPtr :=
    (hp1_reg .x8 (by decide)).trans ((he6_reg .x8 (by decide) (by decide) (by decide) (by decide)).trans hx8)
  have hp1_pos : p1.getMem (BitVec.ofNat 64 posPtr) = BitVec.ofNat 64 pos := by
    rw [hp1_fr _ (fun p hp => hne_pos_rec p.2 (by exact (by decide : ∀ q ∈ prePairs, q.2 < 560) p hp)),
        he6_mem _ (hne_pos_sb 0 (Or.inl rfl)) (hne_pos_sb 24 (Or.inr rfl))]
    exact hpos
  have hp1_x28 : p1.getReg .x28 = BitVec.ofNat 64 recPtr := (hp1_reg .x28 (by decide)).trans he6_28
  have hp1_x21 : p1.getReg .x21 = BitVec.ofNat 64 REC_BUF := (hp1_reg .x21 (by decide)).trans he6_21
  have hp1_pc' : p1.pc = wordPC 1330 := by rw [hp1_pc]; congr 1
  obtain ⟨q, cq, hcq, hq_pc, hq_eq, hq_fr, hq_reg, hq_run⟩ :=
    qmap_dispatch_run p1 posPtr pos recPtr (673 + fuel) hp1_pc' hp1_x8 hp1_pos hp1_x28 hp1_x21
      hpos_al hpos_fit hrec_al hrec_hi hrec_disj_rec
  -- 166..183: bandAPairs (18 cycles)
  have hq_x28 : q.getReg .x28 = BitVec.ofNat 64 recPtr := (hq_reg .x28 (by decide) (by decide) (by decide)).trans hp1_x28
  have hq_x21 : q.getReg .x21 = BitVec.ofNat 64 REC_BUF := (hq_reg .x21 (by decide) (by decide) (by decide)).trans hp1_x21
  obtain ⟨b1, hb1_pc, hb1_eq, hb1_fr, hb1_reg, hb1_run⟩ :=
    copy_pairs_run_nd q 166 recPtr bandAPairs (655 + fuel + (43 - cq)) (by decide) unpack_fetch_bandAPairs
      (by rw [hq_pc]) hq_x28 hq_x21 hrec_al hrec_hi hrec_disj_rec (by decide) (by decide)
  -- 184..203: bandA_tails_run (20 cycles)
  have hb1_x28 : b1.getReg .x28 = BitVec.ofNat 64 recPtr := (hb1_reg .x28 (by decide)).trans hq_x28
  have hb1_x21 : b1.getReg .x21 = BitVec.ofNat 64 REC_BUF := (hb1_reg .x21 (by decide)).trans hq_x21
  have hb1_pc' : b1.pc = wordPC 1490 := by rw [hb1_pc]; congr 1
  obtain ⟨b2, hb2_pc, hb2_t0, hb2_t1, hb2_t2, hb2_t3, hb2_fr, hb2_reg, hb2_run⟩ :=
    bandA_tails_run b1 recPtr (635 + fuel + (43 - cq)) hb1_pc' hb1_x28 hb1_x21 hrec_al hrec_hi hrec_disj_rec
  -- 204..251: bandBPairs (48 cycles)
  have hb2_x28 : b2.getReg .x28 = BitVec.ofNat 64 recPtr := (hb2_reg .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb1_x28
  have hb2_x21 : b2.getReg .x21 = BitVec.ofNat 64 REC_BUF := (hb2_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb1_x21
  obtain ⟨b3, hb3_pc, hb3_eq, hb3_fr, hb3_reg, hb3_run⟩ :=
    copy_pairs_run_nd b2 204 recPtr bandBPairs (587 + fuel + (43 - cq)) (by decide) unpack_fetch_bandBPairs
      (by rw [hb2_pc]) hb2_x28 hb2_x21 hrec_al hrec_hi hrec_disj_rec (by decide) (by decide)
  -- Helper: frame back to e6 / s for all non-clobbered addresses
  have hne_rec_rec : ∀ a b, a < 560 → b < 560 → a ≠ b →
      BitVec.ofNat 64 (REC_BUF + a) ≠ BitVec.ofNat 64 (REC_BUF + b) := by
    intro a b ha hb hne heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold REC_BUF; omega), Nat.mod_eq_of_lt (by unfold REC_BUF; omega)] at this; omega
  have hdisj_bandA_tail : ∀ off, (off = 200 ∨ off = 232 ∨ off = 264 ∨ off = 296) →
      ∀ p ∈ bandBPairs, BitVec.ofNat 64 (REC_BUF + off) ≠ BitVec.ofNat 64 (REC_BUF + p.2) := by
    intro off hoff p hp; apply hne_rec_rec <;> rcases hoff with rfl|rfl|rfl|rfl <;> (try omega) <;> revert p hp <;> decide
  have hdisj_pre_q : ∀ p ∈ prePairs, ∀ q' ∈ qmapPairs r,
      BitVec.ofNat 64 (REC_BUF + p.2) ≠ BitVec.ofNat 64 (REC_BUF + q'.2) := by
    have hr4 : r < 4 := Nat.mod_lt _ (by decide)
    intro p hp q' hq'; have h1 : ∀ x ∈ prePairs, x.2 < 560 := by decide
    have h2 : ∀ x ∈ qmapPairs r, x.2 < 560 := by interval_cases r <;> decide
    have h3 : p.2 ≠ q'.2 := by
      have hall : ∀ x ∈ prePairs, ∀ y ∈ qmapPairs r, x.2 ≠ y.2 := by interval_cases r <;> decide
      exact hall p hp q' hq'
    exact hne_rec_rec _ _ (h1 p hp) (h2 q' hq') h3
  have hdisj_pre_bA : ∀ p ∈ prePairs, ∀ q' ∈ bandAPairs,
      BitVec.ofNat 64 (REC_BUF + p.2) ≠ BitVec.ofNat 64 (REC_BUF + q'.2) := by
    intro p hp q' hq'
    have h1 : ∀ x ∈ prePairs, x.2 < 560 := by decide
    have h2 : ∀ x ∈ bandAPairs, x.2 < 560 := by decide
    have h3 : ∀ x ∈ prePairs, ∀ y ∈ bandAPairs, x.2 ≠ y.2 := by decide
    exact hne_rec_rec _ _ (h1 p hp) (h2 q' hq') (h3 p hp q' hq')
  have hdisj_pre_t : ∀ p ∈ prePairs, ∀ off, (off = 200 ∨ off = 232 ∨ off = 264 ∨ off = 296) →
      BitVec.ofNat 64 (REC_BUF + p.2) ≠ BitVec.ofNat 64 (REC_BUF + off) := by
    intro p hp off hoff; apply hne_rec_rec <;> rcases hoff with rfl|rfl|rfl|rfl <;> (try omega) <;> revert p hp <;> decide
  have hdisj_pre_bB : ∀ p ∈ prePairs, ∀ q' ∈ bandBPairs,
      BitVec.ofNat 64 (REC_BUF + p.2) ≠ BitVec.ofNat 64 (REC_BUF + q'.2) := by
    intro p hp q' hq'
    have h1 : ∀ x ∈ prePairs, x.2 < 560 := by decide
    have h2 : ∀ x ∈ bandBPairs, x.2 < 560 := by decide
    have h3 : ∀ x ∈ prePairs, ∀ y ∈ bandBPairs, x.2 ≠ y.2 := by decide
    exact hne_rec_rec _ _ (h1 p hp) (h2 q' hq') (h3 p hp q' hq')
  have hdisj_q_bA : ∀ p ∈ qmapPairs r, ∀ q' ∈ bandAPairs,
      BitVec.ofNat 64 (REC_BUF + p.2) ≠ BitVec.ofNat 64 (REC_BUF + q'.2) := by
    have hr4 : r < 4 := Nat.mod_lt _ (by decide)
    intro p hp q' hq'; have h1 : ∀ x ∈ qmapPairs r, x.2 < 560 := by interval_cases r <;> decide
    have h2 : ∀ x ∈ bandAPairs, x.2 < 560 := by decide
    have h3 : p.2 ≠ q'.2 := by
      have hall : ∀ x ∈ qmapPairs r, ∀ y ∈ bandAPairs, x.2 ≠ y.2 := by interval_cases r <;> decide
      exact hall p hp q' hq'
    exact hne_rec_rec _ _ (h1 p hp) (h2 q' hq') h3
  have hdisj_q_t : ∀ p ∈ qmapPairs r, ∀ off, (off = 200 ∨ off = 232 ∨ off = 264 ∨ off = 296) →
      BitVec.ofNat 64 (REC_BUF + p.2) ≠ BitVec.ofNat 64 (REC_BUF + off) := by
    have hr4 : r < 4 := Nat.mod_lt _ (by decide)
    intro p hp off hoff; apply hne_rec_rec <;> rcases hoff with rfl|rfl|rfl|rfl <;> (try omega) <;> interval_cases r <;> revert p hp <;> decide
  have hdisj_q_bB : ∀ p ∈ qmapPairs r, ∀ q' ∈ bandBPairs,
      BitVec.ofNat 64 (REC_BUF + p.2) ≠ BitVec.ofNat 64 (REC_BUF + q'.2) := by
    have hr4 : r < 4 := Nat.mod_lt _ (by decide)
    intro p hp q' hq'; have h1 : ∀ x ∈ qmapPairs r, x.2 < 560 := by interval_cases r <;> decide
    have h2 : ∀ x ∈ bandBPairs, x.2 < 560 := by decide
    have h3 : p.2 ≠ q'.2 := by
      have hall : ∀ x ∈ qmapPairs r, ∀ y ∈ bandBPairs, x.2 ≠ y.2 := by interval_cases r <;> decide
      exact hall p hp q' hq'
    exact hne_rec_rec _ _ (h1 p hp) (h2 q' hq') h3
  have hdisj_bA_t : ∀ p ∈ bandAPairs, ∀ off, (off = 200 ∨ off = 232 ∨ off = 264 ∨ off = 296) →
      BitVec.ofNat 64 (REC_BUF + p.2) ≠ BitVec.ofNat 64 (REC_BUF + off) := by
    intro p hp off hoff; apply hne_rec_rec <;> rcases hoff with rfl|rfl|rfl|rfl <;> (try omega) <;> revert p hp <;> decide
  have hdisj_bA_bB : ∀ p ∈ bandAPairs, ∀ q' ∈ bandBPairs,
      BitVec.ofNat 64 (REC_BUF + p.2) ≠ BitVec.ofNat 64 (REC_BUF + q'.2) := by
    intro p hp q' hq'
    have h1 : ∀ x ∈ bandAPairs, x.2 < 560 := by decide
    have h2 : ∀ x ∈ bandBPairs, x.2 < 560 := by decide
    have h3 : ∀ x ∈ bandAPairs, ∀ y ∈ bandBPairs, x.2 ≠ y.2 := by decide
    exact hne_rec_rec _ _ (h1 p hp) (h2 q' hq') (h3 p hp q' hq')
  have hpre_snd : ∀ x ∈ prePairs, x.2 < 560 := by decide
  have hbandA_snd : ∀ x ∈ bandAPairs, x.2 < 560 := by decide
  have hbandB_snd : ∀ x ∈ bandBPairs, x.2 < 560 := by decide
  have hqmap_snd : ∀ x ∈ qmapPairs r, x.2 < 560 := by
    have hr4 : r < 4 := Nat.mod_lt _ (by decide)
    interval_cases r <;> decide
  have hqmap_fst : ∀ x ∈ qmapPairs r, x.1 < 488 := by
    have hr4 : r < 4 := Nat.mod_lt _ (by decide)
    interval_cases r <;> decide
  have hb3_frame_out : ∀ a, (∀ off, off < 560 → a ≠ BitVec.ofNat 64 (REC_BUF + off)) →
      b3.getMem a = e6.getMem a := by
    intro a ha
    rw [hb3_fr a (fun p hp => ha p.2 (hbandB_snd p hp)),
        hb2_fr a (ha 200 (by decide)) (ha 232 (by decide)) (ha 264 (by decide)) (ha 296 (by decide)),
        hb1_fr a (fun p hp => ha p.2 (hbandA_snd p hp)),
        hq_fr a (fun p hp => ha p.2 (hqmap_snd p hp)),
        hp1_fr a (fun p hp => ha p.2 (hpre_snd p hp))]
  have hb3_src : ∀ so, so < 488 → b3.getMem (BitVec.ofNat 64 (recPtr + so)) = s.getMem (BitVec.ofNat 64 (recPtr + so)) := by
    intro so hso
    rw [hb3_frame_out _ (fun off hoff => (hne_rec_src off so hoff hso).symm),
        he6_mem _ (hne_src_sb so 0 hso (Or.inl rfl)) (hne_src_sb so 24 hso (Or.inr (Or.inr (Or.inr rfl))))]
  have hrec_ge : REC_BUF + 560 ≤ streamBase := by
    have : REC_BUF + 560 ≤ STATE_BUF + 32 := by decide
    omega
  have hb3_bytes : ∀ k < streamBytes.length, b3.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0 := by
    intro k hk; unfold MachineState.getByte
    have hsb_fit : streamBase + k < 2 ^ 64 := by rw [hmc] at hend_fit; omega
    have hgap : REC_BUF + 568 ≤ STATE_BUF + 32 := by decide
    have hge_rec : ∀ off, off < 560 → alignToDword (BitVec.ofNat 64 (streamBase + k)) ≠ BitVec.ofNat 64 (REC_BUF + off) := by
      intro off hoff heq
      have h1 := congrArg BitVec.toNat heq
      rw [alignToDword_ofNat_lt _ hsb_fit, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (show (streamBase + k) - (streamBase + k) % 8 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show REC_BUF + off < 2 ^ 64 by unfold REC_BUF; omega)] at h1
      unfold REC_BUF STATE_BUF at *; omega
    have hge_sb : ∀ sb, (sb = 0 ∨ sb = 24) → alignToDword (BitVec.ofNat 64 (streamBase + k)) ≠ BitVec.ofNat 64 (STATE_BUF + sb) :=
      fun sb hsb => alignToDword_ne_of_ge (streamBase + k) (STATE_BUF + sb) hsb_fit
        (by rcases hsb with rfl|rfl <;> omega)
        (by unfold STATE_BUF; rcases hsb with rfl|rfl <;> omega)
    rw [hb3_frame_out _ hge_rec, he6_mem _ (hge_sb 0 (Or.inl rfl)) (hge_sb 24 (Or.inr rfl))]
    exact hbytes k hk
  have hb3_reg_all : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x12 →
      reg ≠ .x21 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → b3.getReg reg = s.getReg reg := by
    intro reg h6 h7 h10 h12 h21 h28 h29 h30 h31
    exact (hb3_reg reg h31).trans ((hb2_reg reg h7 h10 h12 h29 h31).trans
      ((hb1_reg reg h31).trans ((hq_reg reg h6 h7 h31).trans
        ((hp1_reg reg h31).trans (he6_reg reg h21 h28 h29 h30)))))
  have hb3_pc' : b3.pc = wordPC (1558 + 3 * 0) := by rw [hb3_pc]; congr 1
  have hpre_b3 : execute cimg (153 + (587 + fuel)) s false =
      (do let z ← execute cimg (587 + fuel + (43 - cq)) b3 false; pure (z.charge (6 + 18 + cq + 18 + 20 + 48) 0)) := by
    have hplen : prePairs.length = 9 := by decide
    have halen : bandAPairs.length = 9 := by decide
    have hblen : bandBPairs.length = 24 := by decide
    rw [show 153 + (587 + fuel) = 6 + (2 * prePairs.length + (716 + fuel)) by omega,
        hpre6 _, hp1_run,
        show 716 + fuel = 43 + (673 + fuel) by omega, hq_run,
        show 673 + fuel + (43 - cq) = 2 * bandAPairs.length + (655 + fuel + (43 - cq)) by omega, hb1_run,
        show 655 + fuel + (43 - cq) = 20 + (635 + fuel + (43 - cq)) by omega, hb2_run,
        show 635 + fuel + (43 - cq) = 2 * bandBPairs.length + (587 + fuel + (43 - cq)) by omega, hb3_run]
    simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]
    congr 1; funext z; cases z; simp [Execution.charge]; omega
  -- 252..275: bandB_tails_loop (8 * 73 = 584 cycles max)
  have hne_sb_8_0 : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (STATE_BUF + 0) := by
    intro heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; unfold STATE_BUF at this; norm_num at this
  have hne_sb_8_24 : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (STATE_BUF + 24) := by
    intro heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; unfold STATE_BUF at this; norm_num at this
  have hne_sb_16_0 : BitVec.ofNat 64 (STATE_BUF + 16) ≠ BitVec.ofNat 64 (STATE_BUF + 0) := by
    intro heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; unfold STATE_BUF at this; norm_num at this
  have hne_sb_16_24 : BitVec.ofNat 64 (STATE_BUF + 16) ≠ BitVec.ofNat 64 (STATE_BUF + 24) := by
    intro heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; unfold STATE_BUF at this; norm_num at this
  have hne_sb_24_16 : BitVec.ofNat 64 (STATE_BUF + 24) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := hne_sb_16_24.symm
  have hne_sb_0_16 : BitVec.ofNat 64 (STATE_BUF + 0) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := hne_sb_16_0.symm
  have hb3_xs : b3.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase := by
    rw [hb3_frame_out _ (fun off hoff => (hne_rec_sb off 8 hoff (Or.inr (Or.inl rfl))).symm),
        he6_mem _ hne_sb_8_0 hne_sb_8_24]
    exact hxs
  have hb3_xb : b3.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (startBit + tailOffset 0) := by
    rw [hb3_frame_out _ (fun off hoff => (hne_rec_sb off 16 hoff (Or.inr (Or.inr (Or.inl rfl)))).symm),
        he6_mem _ hne_sb_16_0 hne_sb_16_24]
    simpa [tailOffset] using hxb
  have hb3_x21 : b3.getReg .x21 = BitVec.ofNat 64 REC_BUF := (hb3_reg .x21 (by decide)).trans hb2_x21
  have hbb := bandB_tails_loop b3 0 streamBase startBit proofBase proofLen streamBytes (3 + fuel + (43 - cq))
    (by decide) hb3_pc' hb3_x21
    ((hb3_reg_all .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15)
    ((hb3_reg_all .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx17)
    hb3_xs hb3_xb hstream_end hb3_bytes hs_ge hend_fit hbw_fit (by simpa [tailOffset] using hbp_le)
  -- Split failure vs success
  constructor
  · intro hbad
    obtain ⟨zf, hzf, hze, hzc, hzo⟩ := hbb.1 hbad
    refine ⟨zf.charge (6 + 18 + cq + 18 + 20 + 48) 0, ?_, hze, by dsimp only [Execution.charge]; omega, by dsimp only [Execution.charge]; omega⟩
    rw [show totalBound + fuel = 153 + (587 + fuel) by omega, hpre_b3,
        show 587 + fuel + (43 - cq) = 73 * (8 - 0) + (3 + fuel + (43 - cq)) by omega, hzf]
    simp only [pure_bind]
  · intro hok
    obtain ⟨b4, c4, hc4, hb4_pc, hb4_xb, hb4_tails, hb4_fr, hb4_reg, hb4_run⟩ := hbb.2 hok
    -- Exit 276..278: factored helper (breaks let-chain)
    obtain ⟨t, ht_pc, ht_mem, ht_1_raw, ht_reg_raw, hrun_epi⟩ := unpack_epi_from_b4 b4 hb4_pc
    have hdisj_tail_mem : ∀ off, off < 560 →
        (∀ idx, idx < 8 → off ≠ 304 + 32 * idx + 24) →
        t.getMem (BitVec.ofNat 64 (REC_BUF + off)) = b3.getMem (BitVec.ofNat 64 (REC_BUF + off)) := by
      intro off hoff hne
      have : t.getMem (BitVec.ofNat 64 (REC_BUF + off)) = b4.getMem (BitVec.ofNat 64 (REC_BUF + off)) := by simp [MachineState.getMem, ht_mem]
      rw [this, hb4_fr _ (hne_rec_sb off 16 hoff (Or.inr (Or.inr (Or.inl rfl))))
        (fun idx _ hlt heq => hne idx hlt (by
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold REC_BUF; omega), Nat.mod_eq_of_lt (by unfold REC_BUF; omega)] at this
          omega))]
    have hnot_b4_tail : ∀ idx, idx < 8 →
        BitVec.ofNat 64 (STATE_BUF + 24) ≠ BitVec.ofNat 64 (REC_BUF + (304 + 32 * idx + 24)) :=
      fun idx hlt => (hne_rec_sb (304 + 32 * idx + 24) 24 (by omega) (Or.inr (Or.inr (Or.inr rfl)))).symm
    have htail_val_all : ∀ off, (off = 200 ∨ off = 232 ∨ off = 264 ∨ off = 296) →
        t.getMem (BitVec.ofNat 64 (REC_BUF + off)) = b2.getMem (BitVec.ofNat 64 (REC_BUF + off)) := by
      intro off hoff
      rw [hdisj_tail_mem off (by rcases hoff with rfl|rfl|rfl|rfl <;> omega) (fun idx hlt => by rcases hoff with rfl|rfl|rfl|rfl <;> omega),
          hb3_fr _ (hdisj_bandA_tail off hoff)]
    refine ⟨t, 110 + cq + c4 + 3, by omega, ht_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht_1_raw,
          hb4_fr _ hne_sb_24_16 (fun idx _ hlt => by
            intro heq; have := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num),
                Nat.mod_eq_of_lt (by unfold REC_BUF; omega)] at this
            unfold STATE_BUF REC_BUF at this; omega),
          hb3_frame_out _ (fun off hoff => (hne_rec_sb off 24 hoff (Or.inr (Or.inr (Or.inr rfl)))).symm),
          he6_sb24]
    · rw [ht_reg_raw .x21 (by decide) (by decide),
          hb4_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb3_x21]
    · have : t.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = b4.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) := by simp [MachineState.getMem, ht_mem]
      rw [this, hb4_fr _ hne_sb_0_16
            (fun idx _ hlt => by
              intro heq; have := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num),
                  Nat.mod_eq_of_lt (by unfold REC_BUF; omega)] at this
              unfold STATE_BUF REC_BUF at this; omega),
          hb3_frame_out _ (fun off hoff => (hne_rec_sb off 0 hoff (Or.inl rfl)).symm), he6_sb0]
    · have : t.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = b4.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) := by simp [MachineState.getMem, ht_mem]
      rw [this, hb4_xb]
    · intro p hp
      have hp_ok : ∀ q ∈ prePairs, q.2 < 560 ∧ ∀ idx < 8, q.2 ≠ 304 + 32 * idx + 24 := by decide
      have hp_src : ∀ q ∈ prePairs, q.1 < 488 := by decide
      rw [hdisj_tail_mem p.2 (hp_ok p hp).1 (hp_ok p hp).2,
          hb3_fr _ (hdisj_pre_bB p hp), hb2_fr _ (hdisj_pre_t p hp 200 (by simp)) (hdisj_pre_t p hp 232 (by simp)) (hdisj_pre_t p hp 264 (by simp)) (hdisj_pre_t p hp 296 (by simp)),
          hb1_fr _ (hdisj_pre_bA p hp), hq_fr _ (hdisj_pre_q p hp), hp1_eq p hp,
          he6_mem _ (hne_src_sb p.1 0 (hp_src p hp) (Or.inl rfl))
                    (hne_src_sb p.1 24 (hp_src p hp) (Or.inr (Or.inr (Or.inr rfl))))]
    · intro p hp
      have hr4 : r < 4 := Nat.mod_lt _ (by decide)
      have hp_ok : p.2 < 560 ∧ ∀ idx < 8, p.2 ≠ 304 + 32 * idx + 24 := by
        have hall : ∀ q ∈ qmapPairs r, q.2 < 560 ∧ ∀ idx < 8, q.2 ≠ 304 + 32 * idx + 24 := by
          interval_cases r <;> decide
        exact hall p hp
      have hp_src : p.1 < 488 := hqmap_fst p hp
      rw [hdisj_tail_mem p.2 hp_ok.1 hp_ok.2,
          hb3_fr _ (hdisj_q_bB p hp), hb2_fr _ (hdisj_q_t p hp 200 (by simp)) (hdisj_q_t p hp 232 (by simp)) (hdisj_q_t p hp 264 (by simp)) (hdisj_q_t p hp 296 (by simp)),
          hb1_fr _ (hdisj_q_bA p hp), hq_eq p hp,
          hp1_fr _ (fun q' hq' => (hne_rec_src q'.2 p.1 (hpre_snd q' hq') hp_src).symm),
          he6_mem _ (hne_src_sb p.1 0 hp_src (Or.inl rfl)) (hne_src_sb p.1 24 hp_src (Or.inr (Or.inr (Or.inr rfl))))]
    · intro p hp
      have hp_ok : ∀ q ∈ bandAPairs, q.2 < 560 ∧ ∀ idx < 8, q.2 ≠ 304 + 32 * idx + 24 := by decide
      have hp_src : ∀ q ∈ bandAPairs, q.1 < 488 := by decide
      rw [hdisj_tail_mem p.2 (hp_ok p hp).1 (hp_ok p hp).2,
          hb3_fr _ (hdisj_bA_bB p hp), hb2_fr _ (hdisj_bA_t p hp 200 (by simp)) (hdisj_bA_t p hp 232 (by simp)) (hdisj_bA_t p hp 264 (by simp)) (hdisj_bA_t p hp 296 (by simp)),
          hb1_eq p hp, hq_fr _ (fun q' hq' => (hne_rec_src q'.2 p.1 (hqmap_snd q' hq') (hp_src p hp)).symm),
          hp1_fr _ (fun q' hq' => (hne_rec_src q'.2 p.1 (hpre_snd q' hq') (hp_src p hp)).symm),
          he6_mem _ (hne_src_sb p.1 0 (hp_src p hp) (Or.inl rfl)) (hne_src_sb p.1 24 (hp_src p hp) (Or.inr (Or.inr (Or.inr rfl))))]
    · intro p hp
      have hp_ok : ∀ q ∈ bandBPairs, q.2 < 560 ∧ ∀ idx < 8, q.2 ≠ 304 + 32 * idx + 24 := by decide
      have hp_src : ∀ q ∈ bandBPairs, q.1 < 488 := by decide
      rw [hdisj_tail_mem p.2 (hp_ok p hp).1 (hp_ok p hp).2, hb3_eq p hp,
          hb2_fr _ (hne_rec_src 200 p.1 (by decide) (hp_src p hp)).symm (hne_rec_src 232 p.1 (by decide) (hp_src p hp)).symm
                   (hne_rec_src 264 p.1 (by decide) (hp_src p hp)).symm (hne_rec_src 296 p.1 (by decide) (hp_src p hp)).symm,
          hb1_fr _ (fun q' hq' => (hne_rec_src q'.2 p.1 (hbandA_snd q' hq') (hp_src p hp)).symm),
          hq_fr _ (fun q' hq' => (hne_rec_src q'.2 p.1 (hqmap_snd q' hq') (hp_src p hp)).symm),
          hp1_fr _ (fun q' hq' => (hne_rec_src q'.2 p.1 (hpre_snd q' hq') (hp_src p hp)).symm),
          he6_mem _ (hne_src_sb p.1 0 (hp_src p hp) (Or.inl rfl)) (hne_src_sb p.1 24 (hp_src p hp) (Or.inr (Or.inr (Or.inr rfl))))]
    · rw [htail_val_all 200 (by simp), hb2_t0,
          hb1_fr _ (fun q' hq' => (hne_rec_src q'.2 272 (hbandA_snd q' hq') (by decide)).symm),
          hq_fr _ (fun q' hq' => (hne_rec_src q'.2 272 (hqmap_snd q' hq') (by decide)).symm),
          hp1_fr _ (fun q' hq' => (hne_rec_src q'.2 272 (hpre_snd q' hq') (by decide)).symm),
          he6_mem _ (hne_src_sb 272 0 (by decide) (Or.inl rfl)) (hne_src_sb 272 24 (by decide) (Or.inr (Or.inr (Or.inr rfl))))]
    · rw [htail_val_all 232 (by simp), hb2_t1]
      have hsrc : ∀ so, so < 488 → b1.getMem (BitVec.ofNat 64 (recPtr + so)) = s.getMem (BitVec.ofNat 64 (recPtr + so)) := fun so hso => by
        rw [hb1_fr _ (fun q' hq' => (hne_rec_src q'.2 so (hbandA_snd q' hq') hso).symm),
            hq_fr _ (fun q' hq' => (hne_rec_src q'.2 so (hqmap_snd q' hq') hso).symm),
            hp1_fr _ (fun q' hq' => (hne_rec_src q'.2 so (hpre_snd q' hq') hso).symm),
            he6_mem _ (hne_src_sb so 0 hso (Or.inl rfl)) (hne_src_sb so 24 hso (Or.inr (Or.inr (Or.inr rfl))))]
      rw [hsrc 272 (by decide), hsrc 280 (by decide)]
    · rw [htail_val_all 264 (by simp), hb2_t2]
      have hsrc : ∀ so, so < 488 → b1.getMem (BitVec.ofNat 64 (recPtr + so)) = s.getMem (BitVec.ofNat 64 (recPtr + so)) := fun so hso => by
        rw [hb1_fr _ (fun q' hq' => (hne_rec_src q'.2 so (hbandA_snd q' hq') hso).symm),
            hq_fr _ (fun q' hq' => (hne_rec_src q'.2 so (hqmap_snd q' hq') hso).symm),
            hp1_fr _ (fun q' hq' => (hne_rec_src q'.2 so (hpre_snd q' hq') hso).symm),
            he6_mem _ (hne_src_sb so 0 hso (Or.inl rfl)) (hne_src_sb so 24 hso (Or.inr (Or.inr (Or.inr rfl))))]
      rw [hsrc 280 (by decide), hsrc 288 (by decide)]
    · rw [htail_val_all 296 (by simp), hb2_t3,
          hb1_fr _ (fun q' hq' => (hne_rec_src q'.2 288 (hbandA_snd q' hq') (by decide)).symm),
          hq_fr _ (fun q' hq' => (hne_rec_src q'.2 288 (hqmap_snd q' hq') (by decide)).symm),
          hp1_fr _ (fun q' hq' => (hne_rec_src q'.2 288 (hpre_snd q' hq') (by decide)).symm),
          he6_mem _ (hne_src_sb 288 0 (by decide) (Or.inl rfl)) (hne_src_sb 288 24 (by decide) (Or.inr (Or.inr (Or.inr rfl))))]
    · intro idx hidx
      have : t.getMem (BitVec.ofNat 64 (REC_BUF + 304 + 32 * idx + 24)) = b4.getMem (BitVec.ofNat 64 (REC_BUF + 304 + 32 * idx + 24)) := by simp [MachineState.getMem, ht_mem]
      rw [this]; exact hb4_tails idx (Nat.zero_le _) hidx
    · intro reg h1 h6 h7 h10 h12 h14 h21 h28 h29 h30 h31
      rw [ht_reg_raw reg h1 h30, hb4_reg reg h1 h7 h10 h12 h14 h28 h29 h30 h31, hb3_reg_all reg h6 h7 h10 h12 h21 h28 h29 h30 h31]
    · rw [show totalBound + fuel = 153 + (587 + fuel) by omega, hpre_b3,
          show 587 + fuel + (43 - cq) = 73 * (8 - 0) + (3 + fuel + (43 - cq)) by omega, hb4_run,
          show 3 + fuel + (43 - cq) + (73 * (8 - 0) - c4) = 3 + (fuel + (totalBound - (110 + cq + c4 + 3))) by omega,
          hrun_epi _]
      simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]
      congr 1; funext z; cases z; simp [Execution.charge]; omega

end CommitGolfCandidate.W64C7.CheckUnpack
