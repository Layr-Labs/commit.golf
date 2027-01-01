import CommitGolfCandidate.W64C7OpeningBandB
import CommitGolfCandidate.Layout2FusedHead
import CommitGolfCandidate.K3OpenChainRun
import CommitGolfCandidate.W64OpeningHandoff

/-! # Per-position prefix `4100..4235` + `epi10` (`13154..13161, 4096..4097`) for `W64-C7+d14+d8`

Covers:
- `fetch_k1_mid`: transfers `openingImage` fetch to `img = Artifact.submission.image .opening` on `[4100, 4235)`
- `epi10_run`: `13154..13161, 4096, 4097` → `wordPC 4098` (`10` cycles exact)
- `head_inv_post_run`: `4100..4114` (`headRows 0`, `ECALL` inverse, `postRows 0`, `22` cycles, `1` call),
  parameterized by any aligned `recBase`
- `chain_run_c7`: `4115..4155` (`K3OpenChain` `ph = 0` transferred to `img`)
- `salt4_writer75_run`: `4156..4234` (straight-line, `79` cycles exact), writing exact `c7RecPrefixReal`
  bytes `[0..296)` and exiting at `wordPC 4235` with `x6 = (4194304 + pos/4)/2^5 + 132`.
-/
namespace CommitGolfCandidate.W64C7.OpenPre
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open TwoPermutationPrototype.GroupedOpening
open TwoPermutationPrototype.GroupedOpening.Layout2F
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.OpenStream
open CommitGolfCandidate.W64C7.OpenBandB

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits

@[local simp] private theorem pc_set_local (s : MachineState) (v : Word) : (s.setPC v).pc = v := rfl
@[local simp] private theorem reg_x0_local (s : MachineState) : s.getReg .x0 = 0 := by
  simp [MachineState.getReg]
@[local simp] private theorem sx_0_local : signExtend12 (0#12) = 0#64 := by decide
@[local simp] private theorem sx_2_local : signExtend12 (2#12) = 2#64 := by decide
@[local simp] private theorem sx_8_local : signExtend12 (8#12) = 8#64 := by decide
@[local simp] private theorem sx_16_local : signExtend12 (16#12) = 16#64 := by decide
@[local simp] private theorem sx_24_local : signExtend12 (24#12) = 24#64 := by decide
@[local simp] private theorem sx_132_local : signExtend12 (132#12) = 132#64 := by decide
@[local simp] private theorem gmem_setPC_local (s : MachineState) (v a : Word) : (s.setPC v).getMem a = s.getMem a := rfl
@[local simp] private theorem gmem_setReg_local (s : MachineState) (r : Reg) (v a : Word) : (s.setReg r v).getMem a = s.getMem a := by cases r <;> rfl

/-! ### Fetch transfer on `[4100, 4235)` -/

theorem fetch_k1_mid (s : MachineState) (i : Nat) (lo : 4100 ≤ i) (hi : i < 4235)
    (pc : s.pc = wordPC i) :
    fetch img s = fetch openingImage s := by
  have h := W64C7.Code.openingFetch_eq_ok s i (by omega) (by omega) (by omega) (by omega) (by omega) pc
  exact h.trans (by rw [image_actual])

theorem walk_rows_c7 (s : MachineState) (rows : List Row)
    (ok : legal rows s) (pres : presentRows rows)
    (bounds : ∀ p ∈ rows, 4100 ≤ p.1 ∧ p.1 < 4235)
    (hcy1 : ∀ p ∈ rows, instructionCycles (.base p.2) = 1) (fuel : Nat) :
    execute img (rows.length + fuel) s true =
      (do let z ← execute img fuel (walkRows s rows) true; return z.charge rows.length 0) := by
  induction rows generalizing s with
  | nil => simp [walkRows, Execution.charge]
  | cons p ps ih =>
    obtain ⟨pc, st, rest⟩ := ok
    have b0 := bounds p (List.mem_cons_self ..)
    have hp_img : fetch img s = some (.base p.2) := by
      rw [fetch_k1_mid s p.1 b0.1 b0.2 pc]
      exact pres p (List.mem_cons_self ..) s pc
    have hcy := hcy1 p (List.mem_cons_self ..)
    rw [List.length_cons, show ps.length + 1 + fuel = (ps.length + fuel) + 1 by omega,
        execute_ordinary_step img (.base p.2) s (execInstrBr s p.2) (ps.length + fuel) true hp_img st,
        hcy]
    rw [ih (execInstrBr s p.2) rest
      (fun q hq => pres q (List.mem_cons_of_mem _ hq))
      (fun q hq => bounds q (List.mem_cons_of_mem _ hq))
      (fun q hq => hcy1 q (List.mem_cons_of_mem _ hq))]
    simp only [bind_assoc, pure_bind, walkRows, List.foldl_cons]
    apply bind_congr; intro z; cases z; simp [Execution.charge]; omega

/-! ### `chain_run_c7`: `K3OpenChain` `ph = 0` on `img` -/

private theorem link_run_c7 : ∀ (c : Nat) (s : MachineState), LinkReady s c 0 → c < 34 → ∀ fuel,
    execute img (c + fuel) s true =
      (do let t ← linkTrace c s; let z ← execute img fuel t true
          return z.charge (8 * c) c)
  | 0, s, _, _, fuel => by simp [linkTrace, Execution.charge]
  | c + 1, s, r, hc, fuel => by
    have hf : fetch img s = some (.base .ECALL) := by
      rw [fetch_k1_mid s (linkEnd 0 - (c + 1)) (by unfold linkEnd; omega) (by unfold linkEnd; omega) r.pc]
      exact link_fetch s 0 (by decide) (c + 1) (by omega) hc r.pc
    rw [show c + 1 + fuel = (c + fuel) + 1 by omega,
        execute_permutation_call img _ s true 192 192 (by decide) (by decide) r.input r.output r.selector
          r.width r.primitive hf]
    simp only [linkTrace, bind_assoc, pure_bind]
    apply bind_congr; intro z
    have regs (x : Reg) : (writeBits s (wordAddress 192) z).getReg x = s.getReg x := writeBits_register ..
    have next : LinkReady (writeBits s (wordAddress 192) z) c 0 :=
      ⟨r.phase, by rw [write_pc, r.pc, address_succ]; congr 1; unfold linkEnd; omega,
       (regs _).trans r.input, (regs _).trans r.output, (regs _).trans r.selector,
       (regs _).trans r.width, (regs _).trans r.primitive⟩
    rw [link_run_c7 c _ next (by omega) fuel]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro t; apply bind_congr; intro y
    cases y; simp [Execution.charge]; constructor <;> omega

theorem chain_run_c7 (h : MachineState) (i : Index) (e : ChainEntry h i 0) (fuel : Nat) :
    execute img (chainSteps i + fuel) h true =
      (do let t ← chainTrace h i 0; let z ← execute img fuel t true
          return z.charge (chainCycles i) (chainCalls i)) := by
  have lens := chain_lengths 0
  have lt := links_lt i
  obtain ⟨preOk, bpc, _, _, _, _, bkeep⟩ := chain_before h i 0 e
  have breg (x : Reg) (a : x ≠ .x3) (b : x ≠ .x7) (c : x ≠ .x28) (d : x ≠ .x30) (f : x ≠ .x31) :=
    bkeep x a b c d f
  have hkf : fetch img (chainBefore h) = some (.base .ECALL) := by
    rw [fetch_k1_mid (chainBefore h) 4120 (by decide) (by decide) bpc]
    exact keyed_fetch (chainBefore h) 0 (by decide) bpc
  rw [show chainSteps i + fuel = (chainPreRows 0).length + (((chainEnterRows 0).length + (chainLinks i + fuel)) + 1) by
        unfold chainSteps; rw [lens.1, lens.2.2.1]; omega,
      walk_rows_c7 h (chainPreRows 0) preOk (chain_pre_fetch 0 (by decide)) (by intro p hp; simp [chainPreRows] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide) (by intro p hp; simp [chainPreRows] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide) _,
      pre_walk h 0,
      execute_permutation_call img _ (chainBefore h) true 128 192 (by decide) (by decide)
        ((breg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.input)
        ((breg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.output)
        ((breg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.selector)
        ((breg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.width)
        ((breg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.primitive) hkf]
  simp only [chainTrace, bind_assoc, pure_bind]
  apply bind_congr; intro z
  obtain ⟨apc, akeep, _, a7, _⟩ := after_keyed h i 0 e z
  obtain ⟨ok, epc, e10, ekeep, _⟩ := enter_rows _ 0 (by decide) (chainLinks i) apc (by rw [a7, tab_t_links]) lt
  rw [walk_rows_c7 _ (chainEnterRows 0) ok (chain_enter_fetch 0 (by decide)) (by intro p hp; simp [chainEnterRows] at hp; rcases hp with rfl|rfl <;> decide) (by intro p hp; simp [chainEnterRows] at hp; rcases hp with rfl|rfl <;> decide) _]
  have ready : LinkReady (walkRows (writeBits (chainBefore h) (wordAddress 192) z) (chainEnterRows 0)) (chainLinks i) 0 :=
    ⟨by decide, epc, e10.trans ((akeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.output),
     (ekeep _ (by decide)).trans ((akeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.output),
     (ekeep _ (by decide)).trans ((akeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.selector),
     (ekeep _ (by decide)).trans ((akeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.width),
     (ekeep _ (by decide)).trans ((akeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.primitive)⟩
  rw [link_run_c7 _ _ ready lt fuel]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro t; apply bind_congr; intro y
  cases y; simp [Execution.charge, chainCycles, chainCalls, chainSteps, lens.2.1, lens.2.2.2.1]; omega

/-! ### `epi10_run`: `13154..13161, 4096, 4097` → `wordPC 4098` (`10` cycles exact) -/

def epi10Rows : List Row :=
  [(13154, .SRLI .x1 .x4 48), (13155, .LD .x31 .x22 8), (13156, .SD .x10 .x31 8),
   (13157, .LD .x31 .x22 16), (13158, .SD .x10 .x31 16),
   (13159, .LD .x31 .x22 24), (13160, .SD .x10 .x31 24),
   (13161, .JAL .x0 2060892), (4096, .SRLI .x19 .x19 1), (4097, .ADDI .x19 .x19 132)]

theorem epi10_fetch (p : Row) (hp : p ∈ epi10Rows) (s : MachineState) (pc : s.pc = wordPC p.1) :
    fetch img s = some (.base p.2) := by
  simp only [epi10Rows, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact W64.OpeningCode.fetchAt 825 _ (by decide +kernel) s pc
  · exact W64.OpeningCode.fetchAt 826 _ (by decide +kernel) s pc
  · exact W64.OpeningCode.fetchAt 827 _ (by decide +kernel) s pc
  · exact W64.OpeningCode.fetchAt 828 _ (by decide +kernel) s pc
  · exact W64.OpeningCode.fetchAt 829 _ (by decide +kernel) s pc
  · exact W64.OpeningCode.fetchAt 830 _ (by decide +kernel) s pc
  · exact W64.OpeningCode.fetchAt 831 _ (by decide +kernel) s pc
  · exact W64.OpeningCode.fetchAt 832 _ (by decide +kernel) s pc
  · rw [W64.openingFetch_eq s 4096 (by decide) (by decide) pc, image_actual]; exact Layout2F.cursor_fetch (4096, .SRLI .x19 .x19 1) (by simp [Layout2F.cursorRows]) s pc
  · rw [W64.openingFetch_eq s 4097 (by decide) (by decide) pc, image_actual]; exact Layout2F.cursor_fetch (4097, .ADDI .x19 .x19 132) (by simp [Layout2F.cursorRows]) s pc

theorem epi10_run (s : MachineState) (pc : s.pc = wordPC 13154)
    (h10 : s.getReg .x10 = 1024) (h22 : s.getReg .x22 = 9126809632)
    (h19 : s.getReg .x19 = 4194304) (fuel : Nat) :
    ∃ t : MachineState,
      execute img (10 + fuel) s true = (do let z ← execute img fuel t true; return z.charge 10 0) ∧
      t.pc = wordPC 4098 ∧
      t.getReg .x19 = 2097284 ∧
      (∀ k, 1 ≤ k → k < 4 → t.getMem (BitVec.ofNat 64 (1024 + 8 * k)) =
        s.getMem (BitVec.ofNat 64 (9126809632 + 8 * k))) ∧
      (∀ a : Word, a ≠ 1032 → a ≠ 1040 → a ≠ 1048 → t.getMem a = s.getMem a) ∧
      (∀ q : Reg, q ≠ .x1 → q ≠ .x19 → q ≠ .x31 → t.getReg q = s.getReg q) := by
  have hv_ld (k : Nat) (hk : 1 ≤ k ∧ k < 4) :
      accessValid (BitVec.ofNat 64 9126809632 + signExtend12 (BitVec.ofNat 12 (8 * k))) 8 = true := by
    have ht : (BitVec.ofNat 64 9126809632 + signExtend12 (BitVec.ofNat 12 (8 * k))).toNat = 9126809632 + 8 * k := by
      rw [signExtend12_ofNat_lt _ (by omega), ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [accessValid, rangeValid, ht]; unfold MEMORY_BYTES; simp; omega
  have hv_sd (k : Nat) (hk : 1 ≤ k ∧ k < 4) :
      accessValid (BitVec.ofNat 64 1024 + signExtend12 (BitVec.ofNat 12 (8 * k))) 8 = true := by
    have ht : (BitVec.ofNat 64 1024 + signExtend12 (BitVec.ofNat 12 (8 * k))).toNat = 1024 + 8 * k := by
      rw [signExtend12_ofNat_lt _ (by omega), ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [accessValid, rangeValid, ht]; unfold MEMORY_BYTES; simp; omega
  have hsx8 : signExtend12 (8 : BitVec 12) = 8 := by decide
  have hsx16 : signExtend12 (16 : BitVec 12) = 16 := by decide
  have hsx24 : signExtend12 (24 : BitVec 12) = 24 := by decide
  have hsx132 : signExtend12 (132 : BitVec 12) = 132 := by decide
  have hadd10 (a : Word) : ∀ b, (s.setPC a).getReg b = s.getReg b := fun _ => rfl
  let u1 := execInstrBr s (.SRLI .x1 .x4 48)
  let u2 := execInstrBr u1 (.LD .x31 .x22 8)
  let u3 := execInstrBr u2 (.SD .x10 .x31 8)
  let u4 := execInstrBr u3 (.LD .x31 .x22 16)
  let u5 := execInstrBr u4 (.SD .x10 .x31 16)
  let u6 := execInstrBr u5 (.LD .x31 .x22 24)
  let u7 := execInstrBr u6 (.SD .x10 .x31 24)
  let u8 := execInstrBr u7 (.JAL .x0 2060892)
  let u9 := execInstrBr u8 (.SRLI .x19 .x19 1)
  let u10 := execInstrBr u9 (.ADDI .x19 .x19 132)
  have p0 : s.pc = address 13154 := pc
  have p1 : u1.pc = address 13155 := by simp [u1, execInstrBr, pc, wordPC, address]
  have p2 : u2.pc = address 13156 := by simp [u2, execInstrBr, p1, address]
  have p3 : u3.pc = address 13157 := by simp [u3, execInstrBr, p2, address]
  have p4 : u4.pc = address 13158 := by simp [u4, execInstrBr, p3, address]
  have p5 : u5.pc = address 13159 := by simp [u5, execInstrBr, p4, address]
  have p6 : u6.pc = address 13160 := by simp [u6, execInstrBr, p5, address]
  have p7 : u7.pc = address 13161 := by simp [u7, execInstrBr, p6, address]
  have p8 : u8.pc = address 4096 := by simp [u8, execInstrBr, p7, address, signExtend21]
  have p9 : u9.pc = address 4097 := by simp [u9, execInstrBr, p8, address]
  have p10 : u10.pc = wordPC 4098 := by simp [u10, execInstrBr, p9, wordPC, address]
  have r1_22 : u1.getReg .x22 = 9126809632 := by simp [u1, execInstrBr, getReg_setReg_any, h22]
  have r2_10 : u2.getReg .x10 = 1024 := by simp [u2, u1, execInstrBr, getReg_setReg_any, h10]
  have r3_22 : u3.getReg .x22 = 9126809632 := by simp [u3, u2, u1, execInstrBr, getReg_setReg_any, Opening.getReg_setMem, h22]
  have r4_10 : u4.getReg .x10 = 1024 := by simp [u4, u3, u2, u1, execInstrBr, getReg_setReg_any, Opening.getReg_setMem, h10]
  have r5_22 : u5.getReg .x22 = 9126809632 := by simp [u5, u4, u3, u2, u1, execInstrBr, getReg_setReg_any, Opening.getReg_setMem, h22]
  have r6_10 : u6.getReg .x10 = 1024 := by simp [u6, u5, u4, u3, u2, u1, execInstrBr, getReg_setReg_any, Opening.getReg_setMem, h10]
  have r8_19 : u8.getReg .x19 = 4194304 := by simp [u8, u7, u6, u5, u4, u3, u2, u1, execInstrBr, getReg_setReg_any, Opening.getReg_setMem, h19]
  have o1 : ordinaryStep s (.base (.SRLI .x1 .x4 48)) = some u1 := rfl
  have o2 : ordinaryStep u1 (.base (.LD .x31 .x22 8)) = some u2 := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, r1_22]
    exact if_pos (by simpa [show (9126809632 : Word) = BitVec.ofNat 64 9126809632 from rfl] using hv_ld 1 (by decide))
  have o3 : ordinaryStep u2 (.base (.SD .x10 .x31 8)) = some u3 := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, r2_10]
    exact if_pos (by simpa [show (1024 : Word) = BitVec.ofNat 64 1024 from rfl] using hv_sd 1 (by decide))
  have o4 : ordinaryStep u3 (.base (.LD .x31 .x22 16)) = some u4 := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, r3_22]
    exact if_pos (by simpa [show (9126809632 : Word) = BitVec.ofNat 64 9126809632 from rfl] using hv_ld 2 (by decide))
  have o5 : ordinaryStep u4 (.base (.SD .x10 .x31 16)) = some u5 := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, r4_10]
    exact if_pos (by simpa [show (1024 : Word) = BitVec.ofNat 64 1024 from rfl] using hv_sd 2 (by decide))
  have o6 : ordinaryStep u5 (.base (.LD .x31 .x22 24)) = some u6 := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, r5_22]
    exact if_pos (by simpa [show (9126809632 : Word) = BitVec.ofNat 64 9126809632 from rfl] using hv_ld 3 (by decide))
  have o7 : ordinaryStep u6 (.base (.SD .x10 .x31 24)) = some u7 := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, r6_10]
    exact if_pos (by simpa [show (1024 : Word) = BitVec.ofNat 64 1024 from rfl] using hv_sd 3 (by decide))
  have o8 : ordinaryStep u7 (.base (.JAL .x0 2060892)) = some u8 := rfl
  have o9 : ordinaryStep u8 (.base (.SRLI .x19 .x19 1)) = some u9 := rfl
  have o10 : ordinaryStep u9 (.base (.ADDI .x19 .x19 132)) = some u10 := rfl
  have f1 := epi10_fetch (13154, .SRLI .x1 .x4 48) (by decide) s p0
  have f2 := epi10_fetch (13155, .LD .x31 .x22 8) (by decide) u1 p1
  have f3 := epi10_fetch (13156, .SD .x10 .x31 8) (by decide) u2 p2
  have f4 := epi10_fetch (13157, .LD .x31 .x22 16) (by decide) u3 p3
  have f5 := epi10_fetch (13158, .SD .x10 .x31 16) (by decide) u4 p4
  have f6 := epi10_fetch (13159, .LD .x31 .x22 24) (by decide) u5 p5
  have f7 := epi10_fetch (13160, .SD .x10 .x31 24) (by decide) u6 p6
  have f8 := epi10_fetch (13161, .JAL .x0 2060892) (by decide) u7 p7
  have f9 := epi10_fetch (4096, .SRLI .x19 .x19 1) (by decide) u8 p8
  have f10 := epi10_fetch (4097, .ADDI .x19 .x19 132) (by decide) u9 p9
  refine ⟨u10, ?_, p10, ?_, ?_, ?_, ?_⟩
  · rw [show 10 + fuel = (9 + fuel) + 1 by omega, execute_ordinary_step img _ s u1 _ true f1 o1,
        show 9 + fuel = (8 + fuel) + 1 by omega, execute_ordinary_step img _ u1 u2 _ true f2 o2,
        show 8 + fuel = (7 + fuel) + 1 by omega, execute_ordinary_step img _ u2 u3 _ true f3 o3,
        show 7 + fuel = (6 + fuel) + 1 by omega, execute_ordinary_step img _ u3 u4 _ true f4 o4,
        show 6 + fuel = (5 + fuel) + 1 by omega, execute_ordinary_step img _ u4 u5 _ true f5 o5,
        show 5 + fuel = (4 + fuel) + 1 by omega, execute_ordinary_step img _ u5 u6 _ true f6 o6,
        show 4 + fuel = (3 + fuel) + 1 by omega, execute_ordinary_step img _ u6 u7 _ true f7 o7,
        show 3 + fuel = (2 + fuel) + 1 by omega, execute_ordinary_step img _ u7 u8 _ true f8 o8,
        show 2 + fuel = (1 + fuel) + 1 by omega, execute_ordinary_step img _ u8 u9 _ true f9 o9,
        show 1 + fuel = fuel + 1 by omega, execute_ordinary_step img _ u9 u10 _ true f10 o10]
    simp only [instructionCycles, bind_assoc, pure_bind]
    apply bind_congr; intro z; cases z; simp [Execution.charge]; omega
  · simp [u10, u9, execInstrBr, r8_19, getReg_setReg_any, hsx132]
  · have hstep_ne : ∀ (x : MachineState) (p q : Word) (v : Word), q ≠ p → (x.setMem p v).getMem q = x.getMem q :=
      fun _ _ _ _ h => RiscvZkvm.Rv64.MachineState.getMem_setMem_ne h
    have hstep_eq : ∀ (x : MachineState) (p v : Word), (x.setMem p v).getMem p = v :=
      fun _ _ _ => RiscvZkvm.Rv64.MachineState.getMem_setMem_eq
    have h10_2 : u2.getReg .x10 + signExtend12 8 = 1032 := by rw [r2_10, hsx8]; decide
    have h10_4 : u4.getReg .x10 + signExtend12 16 = 1040 := by rw [r4_10, hsx16]; decide
    have h10_6 : u6.getReg .x10 + signExtend12 24 = 1048 := by rw [r6_10, hsx24]; decide
    have h22_1 : u1.getReg .x22 + signExtend12 8 = 9126809640 := by rw [r1_22, hsx8]; decide
    have h22_3 : u3.getReg .x22 + signExtend12 16 = 9126809648 := by rw [r3_22, hsx16]; decide
    have h22_5 : u5.getReg .x22 + signExtend12 24 = 9126809656 := by rw [r5_22, hsx24]; decide
    have hm : ∀ a, u10.getMem a = u7.getMem a := fun a => by simp [u10, u9, u8, execInstrBr]
    have r2_31 : u2.getReg .x31 = s.getMem 9126809640 := by
      change ((u1.setReg .x31 (u1.getMem (u1.getReg .x22 + signExtend12 8))).setPC _).getReg .x31 = _
      rw [MachineState.getReg_setPC, getReg_setReg_any, if_pos ⟨by decide, rfl⟩, h22_1]; simp [u1, execInstrBr]
    have r4_31 : u4.getReg .x31 = s.getMem 9126809648 := by
      have hm3 : u3.getMem 9126809648 = s.getMem 9126809648 := by
        change ((u2.setMem (u2.getReg .x10 + signExtend12 8) _).setPC _).getMem _ = _
        rw [gmem_setPC_local, h10_2, hstep_ne _ _ _ _ (by decide)]; simp [u2, u1, execInstrBr]
      change ((u3.setReg .x31 (u3.getMem (u3.getReg .x22 + signExtend12 16))).setPC _).getReg .x31 = _
      rw [MachineState.getReg_setPC, getReg_setReg_any, if_pos ⟨by decide, rfl⟩, h22_3, hm3]
    have r6_31 : u6.getReg .x31 = s.getMem 9126809656 := by
      have hm5 : u5.getMem 9126809656 = s.getMem 9126809656 := by
        have h53 : u5.getMem 9126809656 = u3.getMem 9126809656 := by
          change ((u4.setMem (u4.getReg .x10 + signExtend12 16) _).setPC _).getMem _ = _
          rw [gmem_setPC_local, h10_4, hstep_ne _ _ _ _ (by decide)]; simp [u4, execInstrBr]
        rw [h53]
        change ((u2.setMem (u2.getReg .x10 + signExtend12 8) _).setPC _).getMem _ = _
        rw [gmem_setPC_local, h10_2, hstep_ne _ _ _ _ (by decide)]; simp [u2, u1, execInstrBr]
      change ((u5.setReg .x31 (u5.getMem (u5.getReg .x22 + signExtend12 24))).setPC _).getReg .x31 = _
      rw [MachineState.getReg_setPC, getReg_setReg_any, if_pos ⟨by decide, rfl⟩, h22_5, hm5]
    intro k hk1 hk4
    rw [hm]
    interval_cases k
    · show u7.getMem 1032 = s.getMem 9126809640
      have e1 : u7.getMem 1032 = u5.getMem 1032 := by
        change ((u6.setMem (u6.getReg .x10 + signExtend12 24) _).setPC _).getMem _ = _
        rw [gmem_setPC_local, h10_6, hstep_ne _ _ _ _ (by decide)]; simp [u6, execInstrBr]
      have e2 : u5.getMem 1032 = u3.getMem 1032 := by
        change ((u4.setMem (u4.getReg .x10 + signExtend12 16) _).setPC _).getMem _ = _
        rw [gmem_setPC_local, h10_4, hstep_ne _ _ _ _ (by decide)]; simp [u4, execInstrBr]
      have e3 : u3.getMem 1032 = u2.getReg .x31 := by
        change ((u2.setMem (u2.getReg .x10 + signExtend12 8) _).setPC _).getMem _ = _
        rw [gmem_setPC_local, h10_2, hstep_eq]
      rw [e1, e2, e3, r2_31]
    · show u7.getMem 1040 = s.getMem 9126809648
      have e1 : u7.getMem 1040 = u5.getMem 1040 := by
        change ((u6.setMem (u6.getReg .x10 + signExtend12 24) _).setPC _).getMem _ = _
        rw [gmem_setPC_local, h10_6, hstep_ne _ _ _ _ (by decide)]; simp [u6, execInstrBr]
      have e2 : u5.getMem 1040 = u4.getReg .x31 := by
        change ((u4.setMem (u4.getReg .x10 + signExtend12 16) _).setPC _).getMem _ = _
        rw [gmem_setPC_local, h10_4, hstep_eq]
      rw [e1, e2, r4_31]
    · show u7.getMem 1048 = s.getMem 9126809656
      change ((u6.setMem (u6.getReg .x10 + signExtend12 24) _).setPC _).getMem _ = _
      rw [gmem_setPC_local, h10_6, hstep_eq, r6_31]
  · intro a h1 h2 h3
    have hstep_ne : ∀ (x : MachineState) (p q : Word) (v : Word), q ≠ p → (x.setMem p v).getMem q = x.getMem q :=
      fun _ _ _ _ h => RiscvZkvm.Rv64.MachineState.getMem_setMem_ne h
    have h10_2 : u2.getReg .x10 + signExtend12 8 = 1032 := by rw [r2_10, hsx8]; decide
    have h10_4 : u4.getReg .x10 + signExtend12 16 = 1040 := by rw [r4_10, hsx16]; decide
    have h10_6 : u6.getReg .x10 + signExtend12 24 = 1048 := by rw [r6_10, hsx24]; decide
    have e7 : u7.getMem a = u5.getMem a := by
      change ((u6.setMem (u6.getReg .x10 + signExtend12 24) _).setPC _).getMem _ = _
      rw [gmem_setPC_local, h10_6, hstep_ne _ _ _ _ h3]; simp [u6, execInstrBr]
    have e5 : u5.getMem a = u3.getMem a := by
      change ((u4.setMem (u4.getReg .x10 + signExtend12 16) _).setPC _).getMem _ = _
      rw [gmem_setPC_local, h10_4, hstep_ne _ _ _ _ h2]; simp [u4, execInstrBr]
    have e3 : u3.getMem a = s.getMem a := by
      change ((u2.setMem (u2.getReg .x10 + signExtend12 8) _).setPC _).getMem _ = _
      rw [gmem_setPC_local, h10_2, hstep_ne _ _ _ _ h1]; simp [u2, u1, execInstrBr]
    have em : u10.getMem a = u7.getMem a := by simp [u10, u9, u8, execInstrBr]
    rw [em, e7, e5, e3]
  · intro q h1 h19q h31
    simp [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, execInstrBr,
      getReg_setReg_any, Opening.getReg_setMem, h1, h19q, h31]

/-! ### `head_inv_post_run`: `4100..4114` (`headRows 0`, `ECALL` inverse, `postRows 0`) -/

private theorem or_table_eq (n : Nat) (hn : n < 16777216) :
    (BitVec.ofNat 64 n <<< (4 : Nat)) ||| BitVec.ofNat 64 68719411200 =
      wordAddress (tableWord (n % 4096)) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 n <<< (4 : Nat)).toNat = 16 * n := by
    change ((BitVec.ofNat 64 n).toNat <<< 4) % 2^64 = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_or, h1, show (BitVec.ofNat 64 68719411200).toNat = 68719411200 by decide,
      wordAddress, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [tableWord]; omega)]
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_or, show 8 * tableWord (n % 4096) = 68719411200 + 16 * (n % 4096) by simp [tableWord]; omega]
  by_cases h16 : t < 16
  · have hsum : 68719411200 + 16 * (n % 4096) = 2^16 * (2^20 - 1) + 16 * (n % 4096) := by omega
    have hmul : 16 * n = 2^16 * (n / 4096) + 16 * (n % 4096) := by omega
    rw [hsum, hmul, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul_add _ (by omega),
        show (68719411200 : Nat) = 2^16 * (2^20 - 1) + 0 by decide,
        Nat.testBit_two_pow_mul_add _ (by omega), if_pos h16, if_pos h16, if_pos h16]
    simp
  · have hsum : 68719411200 + 16 * (n % 4096) = 2^16 * (2^20 - 1) + 16 * (n % 4096) := by omega
    have hmul : 16 * n = 2^16 * (n / 4096) + 16 * (n % 4096) := by omega
    rw [hsum, hmul, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul_add _ (by omega),
        show (68719411200 : Nat) = 2^16 * (2^20 - 1) + 0 by decide,
        Nat.testBit_two_pow_mul_add _ (by omega), if_neg h16, if_neg h16, if_neg h16]
    by_cases h36 : t - 16 < 20
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_true h36, Bool.or_true]
    · have z1 : (n / 4096).testBit (t - 16) = false := Nat.testBit_lt_two_pow (by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 20 ≤ t - 16 by omega); omega)
      have z2 : (2^20 - 1).testBit (t - 16) = false := Nat.testBit_lt_two_pow (by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 20 ≤ t - 16 by omega); omega)
      rw [z1, z2, Bool.false_or]

theorem head_inv_post_run (s : MachineState) (i : Index) (ord recBase : Nat)
    (hord : ord < 16777216)
    (hrec_al : recBase % 8 = 0) (hrec_hi : recBase + 200 ≤ MEMORY_BYTES)
    (hpc : s.pc = wordPC 4100)
    (h8 : s.getReg .x8 = indexAt ord)
    (hloaded : s.getMem (indexAt ord) = BitVec.ofNat 64 i.val)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 recBase)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 groupSlots)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 tableBase)
    (h5 : s.getReg .x5 = 0) (h11 : s.getReg .x11 = 200)
    (htab : TableAt s) (fuel : Nat) :
    execute img (15 + fuel) s true =
      (do let y ← World.query (.inr (.inr (.inr (inverseQuery s i))))
          let t := walkRows (writeBits (walkRows s (headRows 0)) (BitVec.ofNat 64 recBase) y) (postRows 0)
          let z ← execute img fuel t true
          return z.charge 22 1) := by
  have hi : i.val < 16777216 := i.isLt
  have hmod : i.val % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have hrec_word : BitVec.ofNat 64 recBase = wordAddress (recBase / 8) :=
    congrArg (BitVec.ofNat 64) (by omega : recBase = 8 * (recBase / 8))
  have hld_v : accessValid (s.getReg .x8 + signExtend12 0) 8 = true := by
    rw [h8, show signExtend12 (0 : BitVec 12) = 0 from rfl, show indexAt ord + 0 = indexAt ord from BitVec.add_zero _]
    exact Opening.aligned_access _ (by change (9395245088 + 8 * ord) % 8 = 0; omega)
      (by change 9395245088 + 8 * ord + 8 ≤ MEMORY_BYTES; unfold MEMORY_BYTES; omega)
  have hhe := entry_half s (i.val % 4096) hmod htab
  have hR := GroupedOpening.reply_offset i
  have hG := GroupedOpening.node_offset i
  have hval_r : accessValid (wordAddress (tableWord (i.val % 4096)) + signExtend12 4) 2 = true := by
    have ht : (wordAddress (tableWord (i.val % 4096)) + signExtend12 4).toNat = 8 * tableWord (i.val % 4096) + 4 := by
      rw [show signExtend12 (4 : BitVec 12) = BitVec.ofNat 64 4 by decide, wordAddress, ← BitVec.ofNat_add,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [tableWord]; omega)]
    simp only [accessValid, rangeValid, ht]; unfold MEMORY_BYTES; simp only [tableWord]; simp; omega
  have hval_g : accessValid (wordAddress (tableWord (i.val % 4096)) + signExtend12 6) 2 = true := by
    have ht : (wordAddress (tableWord (i.val % 4096)) + signExtend12 6).toNat = 8 * tableWord (i.val % 4096) + 6 := by
      rw [show signExtend12 (6 : BitVec 12) = BitVec.ofNat 64 6 by decide, wordAddress, ← BitVec.ofNat_add,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [tableWord]; omega)]
    simp only [accessValid, rangeValid, ht]; unfold MEMORY_BYTES; simp only [tableWord]; simp; omega
  have hbv : (BitVec.ofNat 64 i.val <<< (8 : Nat)) + BitVec.ofNat 64 groupSlots =
      BitVec.ofNat 64 (groupSlots + 256 * i.val) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq]
    have hg : groupSlots = 4294971424 + 536870912 := rfl
    rw [hg]; omega
  have hort := or_table_eq i.val hi
  have hsx0 : signExtend12 (0 : BitVec 12) = 0 := by decide
  have hsx2 : signExtend12 (2 : BitVec 12) = 2 := by decide
  -- 11 straight-line instructions of `headRows 0`
  obtain ⟨a1, ha1⟩ : ∃ x, x = execInstrBr s (.LD .x6 .x8 0) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ x, x = execInstrBr a1 (.SLLI .x3 .x6 8) := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ x, x = execInstrBr a2 (.SLLI .x30 .x6 4) := ⟨_, rfl⟩
  obtain ⟨a4, ha4⟩ : ∃ x, x = execInstrBr a3 (.OR .x30 .x30 .x2) := ⟨_, rfl⟩
  obtain ⟨a5, ha5⟩ : ∃ x, x = execInstrBr a4 (.ADD .x7 .x3 .x24) := ⟨_, rfl⟩
  obtain ⟨a6, ha6⟩ : ∃ x, x = execInstrBr a5 (.ADDI .x12 .x21 0) := ⟨_, rfl⟩
  obtain ⟨a7, ha7⟩ : ∃ x, x = execInstrBr a6 (.LH .x10 .x30 4) := ⟨_, rfl⟩
  obtain ⟨a8, ha8⟩ : ∃ x, x = execInstrBr a7 (.ADD .x10 .x10 .x7) := ⟨_, rfl⟩
  obtain ⟨a9, ha9⟩ : ∃ x, x = execInstrBr a8 (.LH .x18 .x30 6) := ⟨_, rfl⟩
  obtain ⟨a10, ha10⟩ : ∃ x, x = execInstrBr a9 (.ADD .x18 .x18 .x7) := ⟨_, rfl⟩
  obtain ⟨a11, ha11⟩ : ∃ x, x = execInstrBr a10 (.ADDI .x13 .x0 2) := ⟨_, rfl⟩
  have hmem_a : ∀ u, u = a1 ∨ u = a2 ∨ u = a3 ∨ u = a4 ∨ u = a5 ∨ u = a6 ∨ u = a7 ∨ u = a8 ∨ u = a9 ∨ u = a10 ∨ u = a11 → u.mem = s.mem := by
    intro u hu; have m1 : a1.mem = s.mem := by rw [ha1]; rfl
    have m2 : a2.mem = a1.mem := by rw [ha2]; rfl
    have m3 : a3.mem = a2.mem := by rw [ha3]; rfl
    have m4 : a4.mem = a3.mem := by rw [ha4]; rfl
    have m5 : a5.mem = a4.mem := by rw [ha5]; rfl
    have m6 : a6.mem = a5.mem := by rw [ha6]; rfl
    have m7 : a7.mem = a6.mem := by rw [ha7]; rfl
    have m8 : a8.mem = a7.mem := by rw [ha8]; rfl
    have m9 : a9.mem = a8.mem := by rw [ha9]; rfl
    have m10 : a10.mem = a9.mem := by rw [ha10]; rfl
    have m11 : a11.mem = a10.mem := by rw [ha11]; rfl
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1]
  have p1 : a1.pc = address 4101 := by simp [ha1, execInstrBr, hpc, wordPC, address]
  have p2 : a2.pc = address 4102 := by simp [ha2, execInstrBr, p1, address]
  have p3 : a3.pc = address 4103 := by simp [ha3, execInstrBr, p2, address]
  have p4 : a4.pc = address 4104 := by simp [ha4, execInstrBr, p3, address]
  have p5 : a5.pc = address 4105 := by simp [ha5, execInstrBr, p4, address]
  have p6 : a6.pc = address 4106 := by simp [ha6, execInstrBr, p5, address]
  have p7 : a7.pc = address 4107 := by simp [ha7, execInstrBr, p6, address]
  have p8 : a8.pc = address 4108 := by simp [ha8, execInstrBr, p7, address]
  have p9 : a9.pc = address 4109 := by simp [ha9, execInstrBr, p8, address]
  have p10 : a10.pc = address 4110 := by simp [ha10, execInstrBr, p9, address]
  have p11 : a11.pc = wordPC 4111 := by simp [ha11, execInstrBr, p10, wordPC, address]
  have r1_6 : a1.getReg .x6 = BitVec.ofNat 64 i.val := by
    simp [ha1, execInstrBr, getReg_setReg_any, h8, hloaded, hsx0]
  have r2_3 : a2.getReg .x3 = BitVec.ofNat 64 i.val <<< (8 : Nat) := by
    simp [ha2, execInstrBr, getReg_setReg_any, r1_6]
  have r3_30 : a3.getReg .x30 = BitVec.ofNat 64 i.val <<< (4 : Nat) := by
    have : a2.getReg .x6 = BitVec.ofNat 64 i.val := by simp [ha2, execInstrBr, getReg_setReg_any, r1_6]
    simp [ha3, execInstrBr, getReg_setReg_any, this]
  have r4_30 : a4.getReg .x30 = wordAddress (tableWord (i.val % 4096)) := by
    have r3_2 : a3.getReg .x2 = BitVec.ofNat 64 tableBase := by
      simp [ha3, ha2, ha1, execInstrBr, getReg_setReg_any, h2]
    simp only [ha4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, ite_true, r3_30, r3_2]
    exact hort
  have r5_7 : a5.getReg .x7 = BitVec.ofNat 64 (groupSlots + 256 * i.val) := by
    have r4_3 : a4.getReg .x3 = BitVec.ofNat 64 i.val <<< (8 : Nat) := by
      simp [ha4, ha3, execInstrBr, getReg_setReg_any, r2_3]
    have r4_24 : a4.getReg .x24 = BitVec.ofNat 64 groupSlots := by
      simp [ha4, ha3, ha2, ha1, execInstrBr, getReg_setReg_any, h24]
    simp only [ha5, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, ite_true, r4_3, r4_24]
    exact hbv
  have r6_12 : a6.getReg .x12 = BitVec.ofNat 64 recBase := by
    have r5_21 : a5.getReg .x21 = BitVec.ofNat 64 recBase := by
      simp [ha5, ha4, ha3, ha2, ha1, execInstrBr, getReg_setReg_any, h21]
    simp [ha6, execInstrBr, getReg_setReg_any, r5_21, hsx0]
  have r6_30 : a6.getReg .x30 = wordAddress (tableWord (i.val % 4096)) := by
    simp [ha6, ha5, execInstrBr, getReg_setReg_any, r4_30]
  have r6_7 : a6.getReg .x7 = BitVec.ofNat 64 (groupSlots + 256 * i.val) := by
    simp [ha6, execInstrBr, getReg_setReg_any, r5_7]
  have r7_10 : a7.getReg .x10 = (BitVec.ofNat 16 (tabR (i.val % 4096))).signExtend 64 := by
    simp only [ha7, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, ite_true, r6_30]
    have hm : a6.getHalfword (wordAddress (tableWord (i.val % 4096)) + signExtend12 4) =
        s.getHalfword (wordAddress (tableWord (i.val % 4096)) + signExtend12 4) := by
      simp only [MachineState.getHalfword, MachineState.getMem, hmem_a a6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]
    rw [hm]; exact hhe.1
  have r8_10 : a8.getReg .x10 = wordAddress (GroupedOpening.replyWord (i.val / 4)) := by
    have r7_7 : a7.getReg .x7 = BitVec.ofNat 64 (groupSlots + 256 * i.val) := by
      simp [ha7, execInstrBr, getReg_setReg_any, r6_7]
    simp only [ha8, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, ite_true, r7_10, r7_7]
    exact hR
  have r8_30 : a8.getReg .x30 = wordAddress (tableWord (i.val % 4096)) := by
    simp [ha8, ha7, execInstrBr, getReg_setReg_any, r6_30]
  have r11_10 : a11.getReg .x10 = wordAddress (GroupedOpening.replyWord (i.val / 4)) := by
    simp [ha11, ha10, ha9, execInstrBr, getReg_setReg_any, r8_10]
  have r11_12 : a11.getReg .x12 = BitVec.ofNat 64 recBase := by
    simp [ha11, ha10, ha9, ha8, ha7, execInstrBr, getReg_setReg_any, r6_12]
  have r11_13 : a11.getReg .x13 = 2 := by
    simp [ha11, execInstrBr, getReg_setReg_any, hsx2]
  have r11_5 : a11.getReg .x5 = 0 := by
    simp [ha11, ha10, ha9, ha8, ha7, ha6, ha5, ha4, ha3, ha2, ha1, execInstrBr, getReg_setReg_any, h5]
  have r11_11 : a11.getReg .x11 = 200 := by
    simp [ha11, ha10, ha9, ha8, ha7, ha6, ha5, ha4, ha3, ha2, ha1, execInstrBr, getReg_setReg_any, h11]
  have hl : legal (headRows 0) s := by
    refine ⟨hpc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · simp only [ordinaryStep, memoryArgumentsValid, memAccess]; exact ite_eq_left hld_v
    · rw [← ha1]; exact p1
    · rw [← ha1]; rfl
    · rw [← ha1, ← ha2]; exact p2
    · rw [← ha1, ← ha2]; rfl
    · rw [← ha1, ← ha2, ← ha3]; exact p3
    · rw [← ha1, ← ha2, ← ha3]; rfl
    · rw [← ha1, ← ha2, ← ha3, ← ha4]; exact p4
    · rw [← ha1, ← ha2, ← ha3, ← ha4]; rfl
    · rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5]; exact p5
    · rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5]; rfl
    · rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6]; exact p6
    · rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6]
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, r6_30, hval_r, ite_true]
    · rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6, ← ha7]; exact p7
    · rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6, ← ha7]; rfl
    · rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6, ← ha7, ← ha8]; exact p8
    · rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6, ← ha7, ← ha8]
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, r8_30, hval_g, ite_true]
    · rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6, ← ha7, ← ha8, ← ha9]; exact p9
    · rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6, ← ha7, ← ha8, ← ha9]; rfl
    · rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6, ← ha7, ← ha8, ← ha9, ← ha10]; exact p10
    · rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6, ← ha7, ← ha8, ← ha9, ← ha10]; rfl
  have hwalk : walkRows s (headRows 0) = a11 := by
    simp only [walkRows, headRows, List.foldl_cons, List.foldl_nil]; rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6, ← ha7, ← ha8, ← ha9, ← ha10, ← ha11]
  have hinv_f : fetch img a11 = some (.base .ECALL) := by
    rw [fetch_k1_mid a11 4111 (by decide) (by decide) p11]
    exact inverse_fetch a11 0 (by decide) p11
  have hsrc : GroupedOpening.replyWord (i.val / 4) + 25 ≤ 2^33 := by unfold GroupedOpening.replyWord blockWord; omega
  have hdst : recBase / 8 + 25 ≤ 2^33 := by unfold MEMORY_BYTES at hrec_hi; omega
  rw [show 15 + fuel = (headRows 0).length + (((postRows 0).length + fuel) + 1) by simp [headRows, postRows]; omega,
      walk_rows_c7 s (headRows 0) hl (head_fetch 0 (by decide))
        (by intro p hp; simp [headRows] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by intro p hp; simp [headRows] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) _,
      hwalk, Nat.add_comm ((postRows 0).length + fuel) 1,
      show 1 + ((postRows 0).length + fuel) = ((postRows 0).length + fuel) + 1 by omega,
      execute_inverse_call img _ a11 true (GroupedOpening.replyWord (i.val / 4)) (recBase / 8)
        hsrc hdst r11_10 (hrec_word ▸ r11_12) r11_5 r11_11 r11_13 hinv_f]
  have hq : packBuffer (window (memoryView a11) (GroupedOpening.replyWord (i.val / 4))) =
      inverseQuery s i := by
    unfold inverseQuery
    rw [show memoryView a11 = memoryView s from funext (view_of_mem (hmem_a a11 (by simp)))]
  rw [hq]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y
  have hppc : (writeBits a11 (BitVec.ofNat 64 recBase) y).pc = wordPC 4112 := by
    rw [write_pc, p11, wordPC_add4]
  have hpl : legal (postRows 0) (writeBits a11 (BitVec.ofNat 64 recBase) y) := by
    refine ⟨hppc, rfl, ?_, rfl, ?_, rfl, trivial⟩
    · simp [execInstrBr, hppc, wordPC, address]
    · simp [execInstrBr, hppc, wordPC, address]
  rw [← hrec_word, walk_rows_c7 _ (postRows 0) hpl (post_fetch 0 (by decide))
      (by intro p hp; simp [postRows] at hp; rcases hp with rfl|rfl|rfl <;> decide)
      (by intro p hp; simp [postRows] at hp; rcases hp with rfl|rfl|rfl <;> decide) fuel]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro z; apply congrArg Pure.pure
  cases z; simp only [Execution.charge, headRows, postRows, List.length_cons, List.length_nil]; congr 1 <;> omega

/-! ### `salt4_writer75_run`: `4156..4234` → `wordPC 4235` (`79` cycles exact) -/

def saltWriterInstrs : List Instr :=
  -- salt (4156..4159)
  [.LD .x31 .x28 0, .SD .x21 .x31 0, .LD .x31 .x28 8, .SD .x21 .x31 8,
   -- l=0 sibling into quartet slot (4160..4169)
   .LHU .x28 .x30 12, .ADD .x28 .x28 .x21,
   .LD .x31 .x18 0, .SD .x28 .x31 72, .LD .x31 .x18 8, .SD .x28 .x31 80,
   .LD .x31 .x18 16, .SD .x28 .x31 88, .LD .x31 .x18 24, .SD .x28 .x31 96,
   -- l=1 sibling (4170..4181)
   .SRLI .x6 .x6 3, .ADD .x6 .x6 .x19, .SLLI .x7 .x6 5, .XOR .x7 .x7 .x9,
   .LD .x31 .x7 4000, .SD .x21 .x31 16, .LD .x31 .x7 4008, .SD .x21 .x31 24,
   .LD .x31 .x7 4016, .SD .x21 .x31 32, .LD .x31 .x7 4024, .SD .x21 .x31 40,
   -- l=2 body + tail into x10 (4182..4191)
   .SRLI .x6 .x6 1, .SLLI .x7 .x6 5, .XOR .x7 .x7 .x9,
   .LD .x31 .x7 2016, .SD .x21 .x31 48, .LD .x31 .x7 2024, .SD .x21 .x31 56,
   .LD .x31 .x7 2032, .SD .x21 .x31 64, .LD .x10 .x7 2040,
   -- l=3 body + pack 272 (4192..4206)
   .SRLI .x6 .x6 1, .ADDI .x6 .x6 99, .SLLI .x7 .x6 5, .XOR .x7 .x7 .x9,
   .LD .x31 .x7 4000, .SD .x21 .x31 200, .LD .x31 .x7 4008, .SD .x21 .x31 208,
   .LD .x31 .x7 4016, .SD .x21 .x31 216, .LD .x31 .x7 4024,
   .SLLI .x28 .x31 48, .OR .x10 .x10 .x28, .SD .x21 .x10 272, .SRLI .x10 .x31 16,
   -- l=4 body + pack 280 (4207..4220)
   .SRLI .x6 .x6 1, .SLLI .x7 .x6 5, .XOR .x7 .x7 .x9,
   .LD .x31 .x7 2016, .SD .x21 .x31 224, .LD .x31 .x7 2024, .SD .x21 .x31 232,
   .LD .x31 .x7 2032, .SD .x21 .x31 240, .LD .x31 .x7 2040,
   .SLLI .x28 .x31 32, .OR .x10 .x10 .x28, .SD .x21 .x10 280, .SRLI .x10 .x31 32,
   -- l=5 body + pack 288 (4221..4234)
   .SRLI .x6 .x6 1, .ADDI .x6 .x6 99, .SLLI .x7 .x6 5, .XOR .x7 .x7 .x9,
   .LD .x31 .x7 4000, .SD .x21 .x31 248, .LD .x31 .x7 4008, .SD .x21 .x31 256,
   .LD .x31 .x7 4016, .SD .x21 .x31 264, .LD .x31 .x7 4024,
   .SLLI .x28 .x31 16, .OR .x10 .x10 .x28, .SD .x21 .x10 288]

theorem saltWriter_len : saltWriterInstrs.length = 79 := by decide

theorem saltWriter_dec :
    checkDec ((List.range 79).map (fun j => word (4156 + j))) saltWriterInstrs = true := by decide +kernel

theorem fetch_sw (j : Nat) (hj : j < 79) (s : MachineState) (pc : s.pc = wordPC (4156 + j)) :
    fetch img s = some (.base (saltWriterInstrs.getD j .EBREAK)) :=
  fetch_from_slice 4156 saltWriterInstrs (by rw [saltWriter_len]; omega)
    (by rw [saltWriter_len]; exact saltWriter_dec) j (by rw [saltWriter_len]; exact hj) s pc

private theorem pack48_word0 (a b : BitVec 48) :
    ((0 : BitVec 16) ++ a) ||| (((0 : BitVec 16) ++ b) <<< (48 : Nat)) =
      b.extractLsb' 0 16 ++ a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
    show i < 64 from hi, decide_true, Bool.true_and]
  by_cases h48 : i < 48
  · simp [h48, show ¬ 48 ≤ i by omega]
  · have : (0 : BitVec 16).getLsbD (i - 48) = false := BitVec.getLsbD_zero
    simp [h48, show 48 ≤ i by omega, this, show i - 48 < 16 by omega, show i - 48 < 48 by omega,
      BitVec.getLsbD_extractLsb']

private theorem pack48_word1 (b c : BitVec 48) :
    (((0 : BitVec 16) ++ b) >>> (16 : Nat)) ||| (((0 : BitVec 16) ++ c) <<< (32 : Nat)) =
      c.extractLsb' 0 32 ++ b.extractLsb' 16 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
    show i < 64 from hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · have : 16 + i < 48 := by omega
    simp [h32, show ¬ 32 ≤ i by omega, this, BitVec.getLsbD_extractLsb']
  · have hge : ¬ 16 + i < 48 := by omega
    have hz : (0 : BitVec 16).getLsbD (16 + i - 48) = false := BitVec.getLsbD_zero
    simp [h32, show 32 ≤ i by omega, hge, hz, show i - 32 < 32 by omega, show i - 32 < 48 by omega,
      BitVec.getLsbD_extractLsb']

private theorem pack48_word2 (c d : BitVec 48) :
    (((0 : BitVec 16) ++ c) >>> (32 : Nat)) ||| (((0 : BitVec 16) ++ d) <<< (16 : Nat)) =
      d ++ c.extractLsb' 32 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
    show i < 64 from hi, decide_true, Bool.true_and]
  by_cases h16 : i < 16
  · have : 32 + i < 48 := by omega
    simp [h16, show ¬ 16 ≤ i by omega, this, BitVec.getLsbD_extractLsb']
  · have hge : ¬ 32 + i < 48 := by omega
    have hz : (0 : BitVec 16).getLsbD (32 + i - 48) = false := BitVec.getLsbD_zero
    simp [h16, show 16 ≤ i by omega, hge, hz, show i - 16 < 48 by omega]

/-! ### Opaque single-step lemmas for `salt4_writer75_run` (zero `simp` blowup!) -/

private theorem sw_step_ld (j : Nat) (hj : j < 79) (rd rs : Reg) (off : BitVec 12)
    (hins : saltWriterInstrs.getD j .EBREAK = .LD rd rs off)
    (s : MachineState) (hpc : s.pc = wordPC (4156 + j))
    (hav : accessValid (s.getReg rs + signExtend12 off) 8 = true) :
    ∃ t : MachineState,
      (∀ f, execute img (1 + f) s true = (do let z ← execute img f t true; return z.charge 1 0)) ∧
      t.pc = wordPC (4156 + (j + 1)) ∧
      t.getReg rd = (if rd ≠ .x0 then s.getMem (s.getReg rs + signExtend12 off) else 0) ∧
      (∀ q : Reg, q ≠ rd → t.getReg q = s.getReg q) ∧
      (∀ a : Word, t.getMem a = s.getMem a) ∧
      t.mem = s.mem := by
  have hf : fetch img s = some (.base (.LD rd rs off)) := by
    have := fetch_sw j hj s hpc; rwa [hins] at this
  have hord : ordinaryStep s (.base (.LD rd rs off)) = some (execInstrBr s (.LD rd rs off)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, hav, ite_true]
  refine ⟨execInstrBr s (.LD rd rs off), fun f => ?_, ?_, ?_, ?_, fun _ => by change ((s.setReg rd _).setPC _).getMem _ = _; rw [gmem_setPC_local, gmem_setReg_local], by change ((s.setReg rd _).setPC _).mem = _; cases rd <;> rfl⟩
  · rw [Nat.add_comm 1 f, execute_ordinary_step img (.base (.LD rd rs off)) s _ f true hf hord]
    rfl
  · change ((s.setReg rd _).setPC (s.pc + 4)).pc = _
    rw [pc_set_local, hpc, wordPC_add4]; simp only [Nat.add_assoc]
  · change ((s.setReg rd _).setPC _).getReg rd = _
    rw [MachineState.getReg_setPC, getReg_setReg_any]
    by_cases h0 : rd = .x0
    · subst h0; simp
    · simp [h0]
  · intro q hq
    change ((s.setReg rd _).setPC _).getReg q = s.getReg q
    rw [MachineState.getReg_setPC, getReg_setReg_any]; simp [hq]

private theorem sw_step_lhu (j : Nat) (hj : j < 79) (rd rs : Reg) (off : BitVec 12)
    (hins : saltWriterInstrs.getD j .EBREAK = .LHU rd rs off)
    (s : MachineState) (hpc : s.pc = wordPC (4156 + j))
    (hav : accessValid (s.getReg rs + signExtend12 off) 2 = true) :
    ∃ t : MachineState,
      (∀ f, execute img (1 + f) s true = (do let z ← execute img f t true; return z.charge 1 0)) ∧
      t.pc = wordPC (4156 + (j + 1)) ∧
      t.getReg rd = (if rd ≠ .x0 then (s.getHalfword (s.getReg rs + signExtend12 off)).zeroExtend 64 else 0) ∧
      (∀ q : Reg, q ≠ rd → t.getReg q = s.getReg q) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  have hf : fetch img s = some (.base (.LHU rd rs off)) := by
    have := fetch_sw j hj s hpc; rwa [hins] at this
  have hord : ordinaryStep s (.base (.LHU rd rs off)) = some (execInstrBr s (.LHU rd rs off)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, hav, ite_true]
  refine ⟨execInstrBr s (.LHU rd rs off), fun f => ?_, ?_, ?_, ?_, fun _ => by change ((s.setReg rd _).setPC _).getMem _ = _; rw [gmem_setPC_local, gmem_setReg_local]⟩
  · rw [Nat.add_comm 1 f, execute_ordinary_step img (.base (.LHU rd rs off)) s _ f true hf hord]
    rfl
  · change ((s.setReg rd _).setPC (s.pc + 4)).pc = _
    rw [pc_set_local, hpc, wordPC_add4]; simp only [Nat.add_assoc]
  · change ((s.setReg rd _).setPC _).getReg rd = _
    rw [MachineState.getReg_setPC, getReg_setReg_any]
    by_cases h0 : rd = .x0
    · subst h0; simp
    · simp [h0]
  · intro q hq
    change ((s.setReg rd _).setPC _).getReg q = s.getReg q
    rw [MachineState.getReg_setPC, getReg_setReg_any]; simp [hq]

private theorem sw_step_sd (j : Nat) (hj : j < 79) (rs1 rs2 : Reg) (off : BitVec 12)
    (hins : saltWriterInstrs.getD j .EBREAK = .SD rs1 rs2 off)
    (s : MachineState) (hpc : s.pc = wordPC (4156 + j))
    (hav : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    ∃ t : MachineState,
      (∀ f, execute img (1 + f) s true = (do let z ← execute img f t true; return z.charge 1 0)) ∧
      t.pc = wordPC (4156 + (j + 1)) ∧
      t.getMem (s.getReg rs1 + signExtend12 off) = s.getReg rs2 ∧
      (∀ a : Word, a ≠ s.getReg rs1 + signExtend12 off → t.getMem a = s.getMem a) ∧
      (∀ q : Reg, t.getReg q = s.getReg q) := by
  have hf : fetch img s = some (.base (.SD rs1 rs2 off)) := by
    have := fetch_sw j hj s hpc; rwa [hins] at this
  have hord : ordinaryStep s (.base (.SD rs1 rs2 off)) = some (execInstrBr s (.SD rs1 rs2 off)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, hav, ite_true]
  refine ⟨execInstrBr s (.SD rs1 rs2 off), fun f => ?_, ?_, ?_, ?_, fun q => ?_⟩
  · rw [Nat.add_comm 1 f, execute_ordinary_step img (.base (.SD rs1 rs2 off)) s _ f true hf hord]
    rfl
  · change ((s.setMem _ _).setPC (s.pc + 4)).pc = _
    rw [pc_set_local, hpc, wordPC_add4]; simp only [Nat.add_assoc]
  · change ((s.setMem _ _).setPC _).getMem _ = _
    rw [gmem_setPC_local, RiscvZkvm.Rv64.MachineState.getMem_setMem_eq]
  · intro a ha
    change ((s.setMem _ _).setPC _).getMem a = s.getMem a
    rw [gmem_setPC_local, RiscvZkvm.Rv64.MachineState.getMem_setMem_ne ha]
  · change ((s.setMem _ _).setPC _).getReg q = s.getReg q
    rw [MachineState.getReg_setPC, Opening.getReg_setMem]

private theorem sw_step_alu (j : Nat) (hj : j < 79) (op : Instr) (rd : Reg) (hrd : rd ≠ .x0) (val : MachineState → Word)
    (hins : saltWriterInstrs.getD j .EBREAK = op)
    (hstep : ∀ x, ordinaryStep x (.base op) = some ((x.setReg rd (val x)).setPC (x.pc + 4)))
    (hcy : instructionCycles (.base op) = 1)
    (s : MachineState) (hpc : s.pc = wordPC (4156 + j)) :
    ∃ t : MachineState,
      (∀ f, execute img (1 + f) s true = (do let z ← execute img f t true; return z.charge 1 0)) ∧
      t.pc = wordPC (4156 + (j + 1)) ∧
      t.getReg rd = val s ∧
      (∀ q : Reg, q ≠ rd → t.getReg q = s.getReg q) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  have hf : fetch img s = some (.base op) := by
    have := fetch_sw j hj s hpc; rwa [hins] at this
  have hord := hstep s
  refine ⟨(s.setReg rd (val s)).setPC (s.pc + 4), fun f => ?_, ?_, ?_, ?_, fun a => ?_⟩
  · rw [Nat.add_comm 1 f, execute_ordinary_step img (.base op) s _ f true hf hord]
    rw [hcy]
  · rw [pc_set_local, hpc, wordPC_add4]; simp only [Nat.add_assoc]
  · rw [MachineState.getReg_setPC, getReg_setReg_any, if_pos ⟨hrd, rfl⟩]
  · intro q hq; rw [MachineState.getReg_setPC, getReg_setReg_any, if_neg (by intro h; exact hq h.2)]
  · rw [gmem_setPC_local, gmem_setReg_local]

private theorem sw_step_ld_sd (j : Nat) (hj : j + 1 < 79) (rs rd : Reg) (off1 off2 : BitVec 12)
    (h1 : saltWriterInstrs.getD j .EBREAK = .LD .x31 rs off1)
    (h2 : saltWriterInstrs.getD (j + 1) .EBREAK = .SD rd .x31 off2)
    (s : MachineState) (hpc : s.pc = wordPC (4156 + j))
    (hav1 : accessValid (s.getReg rs + signExtend12 off1) 8 = true)
    (hav2 : accessValid (s.getReg rd + signExtend12 off2) 8 = true)
    (hrd : rd ≠ .x31) :
    ∃ t : MachineState,
      (∀ f, execute img (2 + f) s true = (do let z ← execute img f t true; return z.charge 2 0)) ∧
      t.pc = wordPC (4156 + (j + 2)) ∧
      t.getMem (s.getReg rd + signExtend12 off2) = s.getMem (s.getReg rs + signExtend12 off1) ∧
      (∀ a : Word, a ≠ s.getReg rd + signExtend12 off2 → t.getMem a = s.getMem a) ∧
      (∀ q : Reg, q ≠ .x31 → t.getReg q = s.getReg q) := by
  obtain ⟨u, hu_run, hu_pc, hu_31, hu_reg, hu_mem, _⟩ := sw_step_ld j (by omega) .x31 rs off1 h1 s hpc hav1
  have hru : u.getReg rd = s.getReg rd := hu_reg rd hrd
  obtain ⟨t, ht_run, ht_pc, ht_wr, ht_mem, ht_reg⟩ := sw_step_sd (j + 1) hj rd .x31 off2 h2 u hu_pc (hru ▸ hav2)
  refine ⟨t, fun f => ?_, ht_pc, ?_, ?_, ?_⟩
  · rw [show 2 + f = 1 + (1 + f) by omega, hu_run, ht_run]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro z; cases z; simp [Execution.charge]; omega
  · rw [← hru, ht_wr, hu_31, if_pos (by decide)]
  · intro a ha; rw [ht_mem a (by rwa [hru]), hu_mem a]
  · intro q hq; rw [ht_reg q, hu_reg q hq]

private theorem sw_seq {c1 c2 : Nat} {s u t : MachineState}
    (h1 : ∀ f, execute img (c1 + f) s true = (do let z ← execute img f u true; return z.charge c1 0))
    (h2 : ∀ f, execute img (c2 + f) u true = (do let z ← execute img f t true; return z.charge c2 0)) :
    ∀ f, execute img ((c1 + c2) + f) s true = (do let z ← execute img f t true; return z.charge (c1 + c2) 0) := by
  intro f
  rw [show c1 + c2 + f = c1 + (c2 + f) by omega, h1, h2]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro z; cases z; simp [Execution.charge]; omega

theorem salt4_writer75_run (s : MachineState) (i : Index) (recBase : Nat)
    (hrec_al : recBase % 8 = 0) (hrec_lo : 13824430176 ≤ recBase)
    (hrec_hi : recBase + 296 ≤ 68719411200)
    (heap : Nat → BitVec 256) (salt : BitVec 128)
    (hpc : s.pc = wordPC 4156)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 i.val)
    (h9 : s.getReg .x9 = 4294967328)
    (h19 : s.getReg .x19 = 2097284)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 recBase)
    (h28 : s.getReg .x28 = readAt i)
    (h30 : s.getReg .x30 = wordAddress (tableWord (i.val % 4096)))
    (h18 : s.getReg .x18 = wordAddress (nodeWordOf (i.val / 4 ^^^ 1)))
    (hsalt : ∀ k < 2, s.getMem (readAt i + BitVec.ofNat 64 (8 * k)) = salt.extractLsb' (64 * k) 64)
    (hl0 : ∀ k < 4, s.getMem (wordAddress (nodeWordOf (i.val / 4 ^^^ 1)) + BitVec.ofNat 64 (8 * k)) =
      (heap (4194304 + (i.val / 4 ^^^ 1))).extractLsb' (64 * k) 64)
    (htab_m : s.getHalfword (wordAddress (tableWord (i.val % 4096)) + signExtend12 12) =
      BitVec.ofNat 16 (32 * (i.val % 4)))
    (hheap : ∀ l, 1 ≤ l → l ≤ 5 → ∀ k < 4,
      s.getMem (BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 8 * k)) =
        (heap (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' (64 * k) 64)
    (h240 : ∀ l, 2 ≤ l → l ≤ 5 →
      (heap (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' 192 64 =
        (0 : BitVec 16) ++ (heap (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' 192 48)
    (fuel : Nat) :
    ∃ t : MachineState,
      execute img (79 + fuel) s true = (do let z ← execute img fuel t true; return z.charge 79 0) ∧
      t.pc = wordPC 4235 ∧
      t.getReg .x6 = BitVec.ofNat 64 ((4194304 + i.val / 4) / 2^5 + 132) ∧
      (∀ k < 2, t.getMem (BitVec.ofNat 64 (recBase + 8 * k)) = salt.extractLsb' (64 * k) 64) ∧
      (∀ k < 4, t.getMem (BitVec.ofNat 64 (recBase + 16 + 8 * k)) =
        (heap (((4194304 + i.val / 4) / 2) ^^^ 1)).extractLsb' (64 * k) 64) ∧
      (∀ k < 3, t.getMem (BitVec.ofNat 64 (recBase + 48 + 8 * k)) =
        (heap (((4194304 + i.val / 4) / 4) ^^^ 1)).extractLsb' (64 * k) 64) ∧
      (∀ k < 4, t.getMem (BitVec.ofNat 64 (recBase + 72 + 32 * (i.val % 4) + 8 * k)) =
        (heap (4194304 + (i.val / 4 ^^^ 1))).extractLsb' (64 * k) 64) ∧
      (∀ o, o < 3 → ∀ k < 3, t.getMem (BitVec.ofNat 64 (recBase + 200 + 24 * o + 8 * k)) =
        (heap (((4194304 + i.val / 4) / 2 ^ (3 + o)) ^^^ 1)).extractLsb' (64 * k) 64) ∧
      (let a := (heap (((4194304 + i.val / 4) / 4) ^^^ 1)).extractLsb' 192 48
       let b := (heap (((4194304 + i.val / 4) / 8) ^^^ 1)).extractLsb' 192 48
       let c := (heap (((4194304 + i.val / 4) / 16) ^^^ 1)).extractLsb' 192 48
       let d := (heap (((4194304 + i.val / 4) / 32) ^^^ 1)).extractLsb' 192 48
       t.getMem (BitVec.ofNat 64 (recBase + 272)) = b.extractLsb' 0 16 ++ a ∧
       t.getMem (BitVec.ofNat 64 (recBase + 280)) = c.extractLsb' 0 32 ++ b.extractLsb' 16 32 ∧
       t.getMem (BitVec.ofNat 64 (recBase + 288)) = d ++ c.extractLsb' 32 16) ∧
      (∀ a : Word,
        (a.toNat < recBase ∨ recBase + 296 ≤ a.toNat ∨
          (recBase + 72 ≤ a.toNat ∧ a.toNat < recBase + 200 ∧
            ¬ (recBase + 72 + 32 * (i.val % 4) ≤ a.toNat ∧ a.toNat < recBase + 72 + 32 * (i.val % 4) + 32))) →
        t.getMem a = s.getMem a) ∧
      (∀ q : Reg, q ≠ .x6 → q ≠ .x7 → q ≠ .x10 → q ≠ .x28 → q ≠ .x31 → t.getReg q = s.getReg q) := by
  have hi : i.val < 16777216 := i.isLt
  have hmod : i.val % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have hMB : MEMORY_BYTES = 2^36 := by unfold MEMORY_BYTES; decide
  have hrec_hi' : recBase + 296 ≤ 2^36 := by omega
  have hrec_ok (off : Nat) (hoff : off % 8 = 0) (hlt : off + 8 ≤ 296) :
      accessValid (BitVec.ofNat 64 (recBase + off)) 8 = true := by
    simp only [accessValid, rangeValid, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), hMB]; simp; omega
  have hsd_rec (off : Nat) (hoff : off < 2048) :
      BitVec.ofNat 64 recBase + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (recBase + off) := by
    rw [signExtend12_ofNat_lt off hoff, ← BitVec.ofNat_add]
  have hne_rec_nat (a b : Nat) (ha : a < MEMORY_BYTES) (hb : b < MEMORY_BYTES) (h : a ≠ b) :
      BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
    intro eq; have := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact h this
  have htoNat_rec (off : Nat) (hoff : off < 296) : (BitVec.ofNat 64 (recBase + off)).toNat = recBase + off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htoNat_rec_eq (a : Nat) (h1 : recBase ≤ a) (h2 : a < recBase + 296) : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hread_ok (k : Nat) (hk : k < 2) : accessValid (readAt i + BitVec.ofNat 64 (8 * k)) 8 = true := by
    have hr : GroupedOpening.rank i.val < 11 := by unfold GroupedOpening.rank; omega
    have hoff : offAt i < 200 ∧ offAt i % 8 = 0 := by unfold offAt; split_ifs <;> constructor <;> omega
    have heq : readAt i + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (1536 + offAt i + 8 * k) := by
      unfold readAt; rw [← BitVec.ofNat_add]
    rw [heq]; simp only [accessValid, rangeValid, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), hMB]; simp; omega
  have h0_ok (k : Nat) (hk : k < 4) :
      accessValid (wordAddress (nodeWordOf (i.val / 4 ^^^ 1)) + BitVec.ofNat 64 (8 * k)) 8 = true := by
    have hqx : i.val / 4 ^^^ 1 < 4194304 := by rw [OpenBandB.nat_xor_one]; split <;> omega
    have hnw : nodeWordOf (i.val / 4 ^^^ 1) < 603980292 + 128 * 4194304 := by unfold nodeWordOf blockWord; omega
    have hlt_w := hnw
    have heq : wordAddress (nodeWordOf (i.val / 4 ^^^ 1)) + BitVec.ofNat 64 (8 * k) =
        BitVec.ofNat 64 (8 * nodeWordOf (i.val / 4 ^^^ 1) + 8 * k) := by unfold wordAddress; rw [← BitVec.ofNat_add]
    rw [heq]; simp only [accessValid, rangeValid, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), hMB]; simp; omega
  have hheap_ok (l : Nat) (hl1 : 1 ≤ l) (hl5 : l ≤ 5) (k : Nat) (hk : k < 4) :
      accessValid (BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 8 * k)) 8 = true := by
    have hlt_n : ((4194304 + i.val / 4) / 2 ^ l) ^^^ 1 < 4194304 := by
      have hp : 2 ≤ 2 ^ l := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hl1; simpa using this
      have hdv : (4194304 + i.val / 4) / 2 ^ l ≤ (4194304 + i.val / 4) / 2 := Nat.div_le_div_left hp (by decide)
      have hlt2 : (4194304 + i.val / 4) / 2 < 4194304 := by omega
      have : (4194304 + i.val / 4) / 2 ^ l < 4194304 := by omega
      rw [OpenBandB.nat_xor_one]; split <;> omega
    simp only [accessValid, rangeValid, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), hMB]; simp; omega
  have htab_ok : accessValid (wordAddress (tableWord (i.val % 4096)) + signExtend12 12) 2 = true := by
    have ht : (wordAddress (tableWord (i.val % 4096)) + signExtend12 12).toNat = 8 * tableWord (i.val % 4096) + 12 := by
      rw [show signExtend12 (12 : BitVec 12) = BitVec.ofNat 64 12 by decide, wordAddress, ← BitVec.ofNat_add,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [tableWord]; omega)]
    simp only [accessValid, rangeValid, ht]; unfold MEMORY_BYTES; simp only [tableWord]; simp; omega
  have hba (l : Nat) (hl1 : 1 ≤ l) (hl5 : l ≤ 5) (k : Nat) (hk : k < 4) :
      (BitVec.ofNat 64 ((4194304 + i.val / 4) / 2 ^ l + (if l % 2 = 1 then 132 else 66)) <<< (5 : Nat) ^^^ 4294967328) +
        signExtend12 ((if l % 2 = 1 then (4000 : BitVec 12) else 2016) + BitVec.ofNat 12 (8 * k)) =
      BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 8 * k) := by
    have hlt_n : (4194304 + i.val / 4) / 2 ^ l < 4194304 := by
      have hp : 2 ≤ 2 ^ l := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hl1; simpa using this
      have hdv : (4194304 + i.val / 4) / 2 ^ l ≤ (4194304 + i.val / 4) / 2 := Nat.div_le_div_left hp (by decide)
      omega
    by_cases hodd : l % 2 = 1
    · simp only [hodd, ite_true]
      have hse : signExtend12 ((4000 : BitVec 12) + BitVec.ofNat 12 (8 * k)) =
          signExtend12 (BitVec.ofNat 12 (4096 - 96)) + BitVec.ofNat 64 (8 * k) := by interval_cases k <;> decide
      rw [hse, ← BitVec.add_assoc,
          OpenBandB.bias_addr_neg _ 132 96 (by decide) (by omega) (by decide) (by decide) (by decide) (by omega),
          ← BitVec.ofNat_add]
    · simp only [hodd, ite_false]
      have hse : signExtend12 ((2016 : BitVec 12) + BitVec.ofNat 12 (8 * k)) =
          signExtend12 (BitVec.ofNat 12 2016) + BitVec.ofNat 64 (8 * k) := by interval_cases k <;> decide
      rw [hse, ← BitVec.add_assoc, signExtend12_ofNat_lt 2016 (by decide),
          OpenBandB.bias_addr_eq _ 66 2016 (by decide) (by omega) (by decide) (by omega),
          ← BitVec.ofNat_add]
  have hmem_src_lt (l : Nat) (hl1 : 1 ≤ l) (hl5 : l ≤ 5) (k : Nat) (hk : k < 4) :
      4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 8 * k < recBase := by
    have hlt_n : ((4194304 + i.val / 4) / 2 ^ l) ^^^ 1 < 4194304 := by
      have hp : 2 ≤ 2 ^ l := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hl1; simpa using this
      have hdv : (4194304 + i.val / 4) / 2 ^ l ≤ (4194304 + i.val / 4) / 2 := Nat.div_le_div_left hp (by decide)
      have hlt2 : (4194304 + i.val / 4) / 2 < 4194304 := by omega
      have : (4194304 + i.val / 4) / 2 ^ l < 4194304 := by omega
      rw [OpenBandB.nat_xor_one]; split <;> omega
    omega
  have hmem_disj_s (u : MachineState)
      (hm : ∀ a : Word, (a.toNat < recBase ∨ recBase + 296 ≤ a.toNat) → u.getMem a = s.getMem a) :
      (∀ l, 1 ≤ l → l ≤ 5 → ∀ k < 4,
        u.getMem (BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 8 * k)) =
          (heap (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' (64 * k) 64) ∧
      (∀ k < 4, u.getMem (wordAddress (nodeWordOf (i.val / 4 ^^^ 1)) + BitVec.ofNat 64 (8 * k)) =
        (heap (4194304 + (i.val / 4 ^^^ 1))).extractLsb' (64 * k) 64) ∧
      u.getHalfword (wordAddress (tableWord (i.val % 4096)) + signExtend12 12) = BitVec.ofNat 16 (32 * (i.val % 4)) := by
    refine ⟨fun l hl1 hl5 k hk => ?_, fun k hk => ?_, ?_⟩
    · rw [hm _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hmem_src_lt l hl1 hl5 k hk; omega)]; exact hmem_src_lt l hl1 hl5 k hk))]
      exact hheap l hl1 hl5 k hk
    · have hqx : i.val / 4 ^^^ 1 < 4194304 := by rw [OpenBandB.nat_xor_one]; split <;> omega
      have hnw : nodeWordOf (i.val / 4 ^^^ 1) < 603980292 + 128 * 4194304 := by unfold nodeWordOf blockWord; omega
      have hlt : (wordAddress (nodeWordOf (i.val / 4 ^^^ 1)) + BitVec.ofNat 64 (8 * k)).toNat < recBase := by
        unfold wordAddress; rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hm _ (Or.inl hlt)]; exact hl0 k hk
    · have hgt : recBase + 296 ≤ (alignToDword (wordAddress (tableWord (i.val % 4096)) + signExtend12 12)).toNat := by
        have ht : (wordAddress (tableWord (i.val % 4096)) + signExtend12 12).toNat = 8 * tableWord (i.val % 4096) + 12 := by
          rw [show signExtend12 (12 : BitVec 12) = BitVec.ofNat 64 12 by decide, wordAddress, ← BitVec.ofNat_add,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [tableWord]; omega)]
        have hal_eq : (alignToDword (wordAddress (tableWord (i.val % 4096)) + signExtend12 12)).toNat =
            (8 * tableWord (i.val % 4096) + 12) - (8 * tableWord (i.val % 4096) + 12) % 8 := by
          have hw : wordAddress (tableWord (i.val % 4096)) + signExtend12 12 = BitVec.ofNat 64 (8 * tableWord (i.val % 4096) + 12) := by
            rw [show signExtend12 (12 : BitVec 12) = BitVec.ofNat 64 12 by decide, wordAddress, ← BitVec.ofNat_add]
          rw [hw]; unfold alignToDword; rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [tableWord]; omega)]
          have hmask : (~~~(7#64 : Word)).toNat = 2^64 - 8 := by decide
          rw [hmask]; have hq : 8 * tableWord (i.val % 4096) + 12 < 2^64 := by simp only [tableWord]; omega
          have hlo : ∀ x : Nat, x < 2^64 → x &&& (2^64 - 8) = x - x % 8 := by
            intro x hx; apply Nat.eq_of_testBit_eq; intro b
            rw [Nat.testBit_and]
            by_cases hb : b < 3
            · have hm : (2^64 - 8).testBit b = false := by
                have : (2^64 - 8) = (2^61 - 1) * 2^3 := by decide
                rw [this, Nat.testBit_mul_two_pow]; simp [show ¬ 3 ≤ b by omega]
              rw [hm, Bool.and_false]
              have hd : x - x % 8 = (x / 8) * 2^3 := by omega
              rw [hd, Nat.testBit_mul_two_pow]; simp [show ¬ 3 ≤ b by omega]
            · by_cases h64 : b < 64
              · have hm : (2^64 - 8).testBit b = true := by
                  have : (2^64 - 8) = (2^61 - 1) * 2^3 := by decide
                  rw [this, Nat.testBit_mul_two_pow, decide_eq_true (by omega), Bool.true_and, Nat.testBit_two_pow_sub_one]
                  exact decide_eq_true (by omega)
                rw [hm, Bool.and_true]
                have hx1 : x = 2^3 * (x / 8) + x % 8 := by omega
                have hx2 : x - x % 8 = 2^3 * (x / 8) + 0 := by omega
                rw [hx2, Nat.testBit_two_pow_mul_add _ (by decide), if_neg hb]
                conv_lhs => rw [hx1]
                rw [Nat.testBit_two_pow_mul_add _ (by omega), if_neg hb]
              · have hx1 : x.testBit b = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
                have hx2 : (x - x % 8).testBit b = false := Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 64 ≤ b by omega); omega)
                rw [hx1, hx2, Bool.false_and]
          exact hlo _ hq
        have htw : (8 * tableWord (i.val % 4096) + 12) % 8 = 4 := by unfold tableWord; omega
        rw [hal_eq, htw]; unfold tableWord; omega
      change extractHalfword (u.getMem _) _ = _
      rw [hm _ (Or.inr hgt)]; exact htab_m
  -- Chunk 1: `salt` (j=0..3)
  have hc1 : ∃ s1 : MachineState,
      (∀ f, execute img (4 + f) s true = (do let z ← execute img f s1 true; return z.charge 4 0)) ∧
      s1.pc = wordPC 4160 ∧
      (∀ k < 2, s1.getMem (BitVec.ofNat 64 (recBase + 8 * k)) = salt.extractLsb' (64 * k) 64) ∧
      (∀ a : Word, (a.toNat < recBase ∨ recBase + 16 ≤ a.toNat) → s1.getMem a = s.getMem a) ∧
      (∀ q : Reg, q ≠ .x31 → s1.getReg q = s.getReg q) := by
    have hv0 : accessValid (s.getReg .x28 + signExtend12 0) 8 = true := by
      rw [h28, (show signExtend12 (0 : BitVec 12) = 0 from rfl), show readAt i + 0 = readAt i from BitVec.add_zero _]; simpa using hread_ok 0 (by decide)
    have hv1 : accessValid (s.getReg .x21 + signExtend12 0) 8 = true := by
      rw [h21, (show signExtend12 (0 : BitVec 12) = 0 from rfl), show BitVec.ofNat 64 recBase + 0 = BitVec.ofNat 64 recBase from BitVec.add_zero _]; simpa using hrec_ok 0 (by decide) (by decide)
    obtain ⟨u1, hu1_r, hu1_p, hu1_w, hu1_m, hu1_g⟩ :=
      sw_step_ld_sd 0 (by decide) .x28 .x21 0 0 rfl rfl s hpc hv0 hv1 (by decide)
    have hu1_28 : u1.getReg .x28 = readAt i := (hu1_g .x28 (by decide)).trans h28
    have hu1_21 : u1.getReg .x21 = BitVec.ofNat 64 recBase := (hu1_g .x21 (by decide)).trans h21
    have hv2 : accessValid (u1.getReg .x28 + signExtend12 8) 8 = true := by
      rw [hu1_28, (show signExtend12 (8 : BitVec 12) = 8 by decide)]; exact hread_ok 1 (by decide)
    have hv3 : accessValid (u1.getReg .x21 + signExtend12 8) 8 = true := by
      rw [hu1_21, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, hsd_rec 8 (by decide)]
      exact hrec_ok 8 (by decide) (by decide)
    obtain ⟨s1, hs1_r, hs1_p, hs1_w, hs1_m, hs1_g⟩ :=
      sw_step_ld_sd 2 (by decide) .x28 .x21 8 8 rfl rfl u1 hu1_p hv2 hv3 (by decide)
    have hdisj_r1 : readAt i + 8 ≠ BitVec.ofNat 64 recBase := by
      intro eq; have := congrArg BitVec.toNat eq
      have hr : GroupedOpening.rank i.val < 11 := by unfold GroupedOpening.rank; omega
      have hoff : offAt i < 200 := by unfold offAt; split_ifs <;> omega
      have h1 : (readAt i + 8).toNat = 1536 + offAt i + 8 := by
        unfold readAt; rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show (BitVec.ofNat 64 recBase).toNat = recBase from htoNat_rec_eq recBase (le_refl _) (by omega)] at this; omega
    refine ⟨s1, sw_seq hu1_r hs1_r, hs1_p, ?_, ?_, ?_⟩
    · intro k hk; interval_cases k
      · rw [hs1_m _ (by rw [hu1_21, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, hsd_rec 8 (by decide)]; exact hne_rec_nat _ _ (by omega) (by omega) (by omega))]
        have hw0 := hu1_w
        rw [h21, h28, show signExtend12 (0 : BitVec 12) = 0 from rfl, show BitVec.ofNat 64 recBase + 0 = BitVec.ofNat 64 recBase from BitVec.add_zero _, show readAt i + 0 = readAt i from BitVec.add_zero _] at hw0
        simpa using hw0.trans (by simpa using hsalt 0 (by decide))
      · have := hs1_w
        rw [hu1_21, hu1_28, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, hsd_rec 8 (by decide), show signExtend12 (8#12) = 8#64 by decide] at this
        rw [this, hu1_m _ (by rw [h21, (show signExtend12 (0 : BitVec 12) = 0 from rfl), show BitVec.ofNat 64 recBase + 0 = BitVec.ofNat 64 recBase from BitVec.add_zero _]; exact hdisj_r1)]
        exact hsalt 1 (by decide)
    · intro a ha
      rw [hs1_m a (by rw [hu1_21, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, hsd_rec 8 (by decide)]; intro eq; rw [eq, htoNat_rec 8 (by decide)] at ha; omega),
          hu1_m a (by rw [h21, (show signExtend12 (0 : BitVec 12) = 0 from rfl), show BitVec.ofNat 64 recBase + 0 = BitVec.ofNat 64 recBase from BitVec.add_zero _]; intro eq; rw [eq, show (BitVec.ofNat 64 recBase).toNat = recBase from htoNat_rec_eq recBase (le_refl _) (by omega)] at ha; omega)]
    · intro q hq; exact (hs1_g q hq).trans (hu1_g q hq)
  obtain ⟨s1, hs1_r, hs1_p, hs1_salt, hs1_m, hs1_g⟩ := hc1
  -- Chunk 2: `l=0` sib (j=4..13, 10 insns)
  have hc2 : ∃ s2 : MachineState,
      (∀ f, execute img (10 + f) s1 true = (do let z ← execute img f s2 true; return z.charge 10 0)) ∧
      s2.pc = wordPC 4170 ∧
      (∀ k < 4, s2.getMem (BitVec.ofNat 64 (recBase + 72 + 32 * (i.val % 4) + 8 * k)) =
        (heap (4194304 + (i.val / 4 ^^^ 1))).extractLsb' (64 * k) 64) ∧
      (∀ a : Word, (a.toNat < recBase + 72 + 32 * (i.val % 4) ∨ recBase + 72 + 32 * (i.val % 4) + 32 ≤ a.toNat) → s2.getMem a = s1.getMem a) ∧
      (∀ q : Reg, q ≠ .x28 → q ≠ .x31 → s2.getReg q = s1.getReg q) := by
    have hs1_30 := (hs1_g .x30 (by decide)).trans h30
    have hs1_21 := (hs1_g .x21 (by decide)).trans h21
    have hs1_18 := (hs1_g .x18 (by decide)).trans h18
    have htm := (hmem_disj_s s1 (fun a ha => hs1_m a (by rcases ha with h|h <;> [exact Or.inl h; exact Or.inr (by omega)]))).2.2
    have h0s := (hmem_disj_s s1 (fun a ha => hs1_m a (by rcases ha with h|h <;> [exact Or.inl h; exact Or.inr (by omega)]))).2.1
    obtain ⟨u5, hu5_r, hu5_p, hu5_28, hu5_g, hu5_m⟩ :=
      sw_step_lhu 4 (by decide) .x28 .x30 12 rfl s1 hs1_p (hs1_30 ▸ htab_ok)
    have h28_5 : u5.getReg .x28 = BitVec.ofNat 64 (32 * (i.val % 4)) := by
      rw [hu5_28, if_pos (by decide), hs1_30, htm]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 32 * (i.val % 4) < 65536 by omega), Nat.mod_eq_of_lt (show 32 * (i.val % 4) < 2^64 by omega)]
    have hu5_21 : u5.getReg .x21 = BitVec.ofNat 64 recBase := (hu5_g .x21 (by decide)).trans hs1_21
    obtain ⟨u6, hu6_r, hu6_p, hu6_28, hu6_g, hu6_m⟩ :=
      sw_step_alu 5 (by decide) (.ADD .x28 .x28 .x21) .x28 (by decide) (fun x => x.getReg .x28 + x.getReg .x21) rfl (fun _ => rfl) rfl u5 hu5_p
    have h28_6 : u6.getReg .x28 = BitVec.ofNat 64 (recBase + 32 * (i.val % 4)) := by
      rw [hu6_28, h28_5, hu5_21, ← BitVec.ofNat_add]; congr 1; omega
    have h18_6 : u6.getReg .x18 = wordAddress (nodeWordOf (i.val / 4 ^^^ 1)) := (hu6_g .x18 (by decide)).trans ((hu5_g .x18 (by decide)).trans hs1_18)
    have hmem_6 : ∀ a, u6.getMem a = s1.getMem a := fun a => (hu6_m a).trans (hu5_m a)
    have hstep_copy (k : Nat) (hk : k < 4) (u : MachineState)
        (hp : u.pc = wordPC (4156 + (6 + 2 * k)))
        (h28u : u.getReg .x28 = BitVec.ofNat 64 (recBase + 32 * (i.val % 4)))
        (h18u : u.getReg .x18 = wordAddress (nodeWordOf (i.val / 4 ^^^ 1)))
        (hl : saltWriterInstrs.getD (6 + 2 * k) .EBREAK = .LD .x31 .x18 (BitVec.ofNat 12 (8 * k)))
        (hs : saltWriterInstrs.getD (6 + 2 * k + 1) .EBREAK = .SD .x28 .x31 (BitVec.ofNat 12 (72 + 8 * k)))
        (hsrc : u.getMem (wordAddress (nodeWordOf (i.val / 4 ^^^ 1)) + BitVec.ofNat 64 (8 * k)) =
          (heap (4194304 + (i.val / 4 ^^^ 1))).extractLsb' (64 * k) 64) :
        ∃ v : MachineState,
          (∀ f, execute img (2 + f) u true = (do let z ← execute img f v true; return z.charge 2 0)) ∧
          v.pc = wordPC (4156 + (6 + 2 * k + 2)) ∧
          v.getMem (BitVec.ofNat 64 (recBase + 72 + 32 * (i.val % 4) + 8 * k)) =
            (heap (4194304 + (i.val / 4 ^^^ 1))).extractLsb' (64 * k) 64 ∧
          (∀ a : Word, a ≠ BitVec.ofNat 64 (recBase + 72 + 32 * (i.val % 4) + 8 * k) → v.getMem a = u.getMem a) ∧
          (∀ q : Reg, q ≠ .x31 → v.getReg q = u.getReg q) := by
      have ha1 : u.getReg .x18 + signExtend12 (BitVec.ofNat 12 (8 * k)) = wordAddress (nodeWordOf (i.val / 4 ^^^ 1)) + BitVec.ofNat 64 (8 * k) := by
        rw [h18u, signExtend12_ofNat_lt _ (by omega)]
      have ha2 : u.getReg .x28 + signExtend12 (BitVec.ofNat 12 (72 + 8 * k)) = BitVec.ofNat 64 (recBase + 72 + 32 * (i.val % 4) + 8 * k) := by
        rw [h28u, signExtend12_ofNat_lt _ (by omega), ← BitVec.ofNat_add]; congr 1; omega
      obtain ⟨v, vr, vp, vw, vm, vg⟩ := sw_step_ld_sd (6 + 2 * k) (by omega) .x18 .x28 _ _ hl hs u hp
        (ha1 ▸ h0_ok k hk) (by rw [ha2, show recBase + 72 + 32 * (i.val % 4) + 8 * k = recBase + (72 + 32 * (i.val % 4) + 8 * k) by omega]; exact hrec_ok (72 + 32 * (i.val % 4) + 8 * k) (by omega) (by omega)) (by decide)
      exact ⟨v, vr, vp, by rw [← ha2, vw, ha1, hsrc], fun a ha => vm a (by rwa [ha2]), vg⟩
    obtain ⟨v0, v0r, v0p, v0w, v0m, v0g⟩ := hstep_copy 0 (by decide) u6 hu6_p h28_6 h18_6 rfl rfl (by rw [hmem_6]; exact h0s 0 (by decide))
    have h0_src (k : Nat) (hk : k < 4) (u : MachineState) (hm : ∀ a, a.toNat < recBase → u.getMem a = s1.getMem a) :
        u.getMem (wordAddress (nodeWordOf (i.val / 4 ^^^ 1)) + BitVec.ofNat 64 (8 * k)) =
          (heap (4194304 + (i.val / 4 ^^^ 1))).extractLsb' (64 * k) 64 := by
      have hqx : i.val / 4 ^^^ 1 < 4194304 := by rw [OpenBandB.nat_xor_one]; split <;> omega
      have hnw : nodeWordOf (i.val / 4 ^^^ 1) < 603980292 + 128 * 4194304 := by unfold nodeWordOf blockWord; omega
      have hlt : (wordAddress (nodeWordOf (i.val / 4 ^^^ 1)) + BitVec.ofNat 64 (8 * k)).toNat < recBase := by
        unfold wordAddress; rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hm _ hlt]; exact h0s k hk
    obtain ⟨v1, v1r, v1p, v1w, v1m, v1g⟩ := hstep_copy 1 (by decide) v0 v0p ((v0g .x28 (by decide)).trans h28_6) ((v0g .x18 (by decide)).trans h18_6) rfl rfl
      (h0_src 1 (by decide) v0 (fun a ha => (v0m a (fun eq => by rw [eq, htoNat_rec_eq _ (by omega) (by omega)] at ha; omega)).trans (hmem_6 a)))
    obtain ⟨v2, v2r, v2p, v2w, v2m, v2g⟩ := hstep_copy 2 (by decide) v1 v1p ((v1g .x28 (by decide)).trans ((v0g .x28 (by decide)).trans h28_6))
      ((v1g .x18 (by decide)).trans ((v0g .x18 (by decide)).trans h18_6)) rfl rfl
      (h0_src 2 (by decide) v1 (fun a ha => (v1m a (fun eq => by rw [eq, htoNat_rec_eq _ (by omega) (by omega)] at ha; omega)).trans ((v0m a (fun eq => by rw [eq, htoNat_rec_eq _ (by omega) (by omega)] at ha; omega)).trans (hmem_6 a))))
    obtain ⟨s2, v3r, v3p, v3w, v3m, v3g⟩ := hstep_copy 3 (by decide) v2 v2p
      ((v2g .x28 (by decide)).trans ((v1g .x28 (by decide)).trans ((v0g .x28 (by decide)).trans h28_6)))
      ((v2g .x18 (by decide)).trans ((v1g .x18 (by decide)).trans ((v0g .x18 (by decide)).trans h18_6))) rfl rfl
      (h0_src 3 (by decide) v2 (fun a ha => (v2m a (fun eq => by rw [eq, htoNat_rec_eq _ (by omega) (by omega)] at ha; omega)).trans ((v1m a (fun eq => by rw [eq, htoNat_rec_eq _ (by omega) (by omega)] at ha; omega)).trans ((v0m a (fun eq => by rw [eq, htoNat_rec_eq _ (by omega) (by omega)] at ha; omega)).trans (hmem_6 a)))))
    have hrun := sw_seq hu5_r (sw_seq hu6_r (sw_seq v0r (sw_seq v1r (sw_seq v2r v3r))))
    refine ⟨s2, hrun, v3p, ?_, ?_, ?_⟩
    · intro k hk; interval_cases k
      · rw [v3m _ (hne_rec_nat _ _ (by omega) (by omega) (by omega)),
            v2m _ (hne_rec_nat _ _ (by omega) (by omega) (by omega)),
            v1m _ (hne_rec_nat _ _ (by omega) (by omega) (by omega)), v0w]
      · rw [v3m _ (hne_rec_nat _ _ (by omega) (by omega) (by omega)),
            v2m _ (hne_rec_nat _ _ (by omega) (by omega) (by omega)), v1w]
      · rw [v3m _ (hne_rec_nat _ _ (by omega) (by omega) (by omega)), v2w]
      · exact v3w
    · intro a ha
      rw [v3m a (fun eq => by rw [eq, htoNat_rec_eq _ (by omega) (by omega)] at ha; omega),
          v2m a (fun eq => by rw [eq, htoNat_rec_eq _ (by omega) (by omega)] at ha; omega),
          v1m a (fun eq => by rw [eq, htoNat_rec_eq _ (by omega) (by omega)] at ha; omega),
          v0m a (fun eq => by rw [eq, htoNat_rec_eq _ (by omega) (by omega)] at ha; omega), hmem_6 a]
    · intro q h28q h31q
      exact (v3g q h31q).trans ((v2g q h31q).trans ((v1g q h31q).trans ((v0g q h31q).trans ((hu6_g q h28q).trans (hu5_g q h28q)))))
  obtain ⟨s2, hs2_r, hs2_p, hs2_l0, hs2_m, hs2_g⟩ := hc2
  -- Helper: compute biased address into x7 for l = 1..5 (`j` is start of `SRLI .x6 .x6 ...`)
  have hcopy_body (j : Nat) (hj : j + 5 < 79) (dstOff l : Nat) (hl1 : 1 ≤ l) (hl5 : l ≤ 5) (hdst : dstOff + 24 ≤ 296) (hda : dstOff % 8 = 0)
      (off : BitVec 12) (hoff_eq : off = if l % 2 = 1 then 4000 else 2016)
      (h0 : saltWriterInstrs.getD j .EBREAK = .LD .x31 .x7 off)
      (h1 : saltWriterInstrs.getD (j + 1) .EBREAK = .SD .x21 .x31 (BitVec.ofNat 12 dstOff))
      (h2 : saltWriterInstrs.getD (j + 2) .EBREAK = .LD .x31 .x7 (off + 8))
      (h3 : saltWriterInstrs.getD (j + 3) .EBREAK = .SD .x21 .x31 (BitVec.ofNat 12 (dstOff + 8)))
      (h4 : saltWriterInstrs.getD (j + 4) .EBREAK = .LD .x31 .x7 (off + 16))
      (h5 : saltWriterInstrs.getD (j + 5) .EBREAK = .SD .x21 .x31 (BitVec.ofNat 12 (dstOff + 16)))
      (u : MachineState) (hp : u.pc = wordPC (4156 + j))
      (h21u : u.getReg .x21 = BitVec.ofNat 64 recBase)
      (h7u : u.getReg .x7 = BitVec.ofNat 64 ((4194304 + i.val / 4) / 2 ^ l + (if l % 2 = 1 then 132 else 66)) <<< (5 : Nat) ^^^ 4294967328)
      (hhu : ∀ k < 4, u.getMem (BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 8 * k)) =
        (heap (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' (64 * k) 64) :
      ∃ v : MachineState,
        (∀ f, execute img (6 + f) u true = (do let z ← execute img f v true; return z.charge 6 0)) ∧
        v.pc = wordPC (4156 + (j + 6)) ∧
        (∀ k < 3, v.getMem (BitVec.ofNat 64 (recBase + dstOff + 8 * k)) =
          (heap (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' (64 * k) 64) ∧
        (∀ a : Word, (a.toNat < recBase + dstOff ∨ recBase + dstOff + 24 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
        (∀ q : Reg, q ≠ .x31 → v.getReg q = u.getReg q) := by
    have haddr (k : Nat) (hk : k < 4) :
        u.getReg .x7 + signExtend12 (off + BitVec.ofNat 12 (8 * k)) =
          BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 8 * k) := by
      rw [h7u, hoff_eq]; exact hba l hl1 hl5 k hk
    have hdst_a (k : Nat) (hk : k < 3) :
        u.getReg .x21 + signExtend12 (BitVec.ofNat 12 (dstOff + 8 * k)) = BitVec.ofNat 64 (recBase + dstOff + 8 * k) := by
      rw [h21u, hsd_rec (dstOff + 8 * k) (by omega)]; congr 1; omega
    obtain ⟨v0, v0r, v0p, v0w, v0m, v0g⟩ := sw_step_ld_sd j (by omega) .x7 .x21 off (BitVec.ofNat 12 dstOff) h0 h1 u hp
      (by have := haddr 0 (by decide); simp only [Nat.mul_zero, show BitVec.ofNat 12 0 = 0 from rfl] at this; rw [show off + 0 = off from BitVec.add_zero off] at this; rw [this]; exact hheap_ok l hl1 hl5 0 (by decide))
      (by have := hdst_a 0 (by decide); simp only [Nat.mul_zero, Nat.add_zero] at this; rw [this]; exact hrec_ok dstOff hda (by omega)) (by decide)
    have h7_0 := (v0g .x7 (by decide)).trans h7u
    have h21_0 := (v0g .x21 (by decide)).trans h21u
    have ha1 := haddr 1 (by decide)
    have hd1 := hdst_a 1 (by decide)
    have hdisj (k : Nat) (hk : k < 4) (o : Nat) (ho : o < 296) :
        BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 8 * k) ≠
          BitVec.ofNat 64 (recBase + o) :=
      hne_rec_nat _ _ (by have := hmem_src_lt l hl1 hl5 k hk; omega)
        (by omega) (by have := hmem_src_lt l hl1 hl5 k hk; omega)
    have ha1' : u.getReg .x7 + signExtend12 (off + 8) =
        BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 8 * 1) := ha1
    have ha2 := haddr 2 (by decide)
    have hd2 := hdst_a 2 (by decide)
    have ha2' : u.getReg .x7 + signExtend12 (off + 16) =
        BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 8 * 2) := ha2
    obtain ⟨v1, v1r, v1p, v1w, v1m, v1g⟩ := sw_step_ld_sd (j + 2) (by omega) .x7 .x21 (off + 8) (BitVec.ofNat 12 (dstOff + 8)) h2 h3 v0 v0p
      (by rw [v0g .x7 (by decide), ha1']; exact hheap_ok l hl1 hl5 1 (by decide))
      (by rw [v0g .x21 (by decide), hd1, show recBase + dstOff + 8 * 1 = recBase + (dstOff + 8) by omega]; exact hrec_ok (dstOff + 8) (by omega) (by omega)) (by decide)
    have h7_1 := (v1g .x7 (by decide)).trans h7_0
    have h21_1 := (v1g .x21 (by decide)).trans h21_0
    obtain ⟨v2, v2r, v2p, v2w, v2m, v2g⟩ := sw_step_ld_sd (j + 4) (by omega) .x7 .x21 (off + 16) (BitVec.ofNat 12 (dstOff + 16)) h4 h5 v1 v1p
      (by rw [v1g .x7 (by decide), v0g .x7 (by decide), ha2']; exact hheap_ok l hl1 hl5 2 (by decide))
      (by rw [v1g .x21 (by decide), v0g .x21 (by decide), hd2, show recBase + dstOff + 8 * 2 = recBase + (dstOff + 16) by omega]; exact hrec_ok (dstOff + 16) (by omega) (by omega)) (by decide)
    refine ⟨v2, sw_seq v0r (sw_seq v1r v2r), v2p, ?_, ?_, ?_⟩
    · intro k hk; interval_cases k
      · rw [v2m _ (by rw [h21_1, hsd_rec _ (by omega)]; exact hne_rec_nat _ _ (by omega) (by omega) (by omega)),
            v1m _ (by rw [h21_0, hsd_rec _ (by omega)]; exact hne_rec_nat _ _ (by omega) (by omega) (by omega))]
        have h0w := v0w
        have hd0 : u.getReg .x21 + signExtend12 (BitVec.ofNat 12 dstOff) = BitVec.ofNat 64 (recBase + dstOff) := by
          simpa using hdst_a 0 (by decide)
        have ha0 : u.getReg .x7 + signExtend12 off =
            BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 8 * 0) := by
          simpa using haddr 0 (by decide)
        rw [hd0, ha0, hhu 0 (by decide)] at h0w
        simpa using h0w
      · rw [v2m _ (by rw [h21_1, hsd_rec _ (by omega)]; exact hne_rec_nat _ _ (by omega) (by omega) (by omega))]
        have hv1w := v1w
        rw [h21_0, ← h21u, hd1, h7_0, ← h7u, ha1',
            v0m _ (by rw [h21u, hsd_rec _ (by omega)]; exact hdisj 1 (by decide) dstOff (by omega)), hhu 1 (by decide)] at hv1w
        simpa [Nat.add_assoc] using hv1w
      · have hv2w := v2w
        rw [h21_1, ← h21u, hd2, h7_1, ← h7u, ha2',
            v1m _ (by rw [h21_0, hsd_rec _ (by omega)]; exact hdisj 2 (by decide) (dstOff + 8) (by omega)),
            v0m _ (by rw [h21u, hsd_rec _ (by omega)]; exact hdisj 2 (by decide) dstOff (by omega)), hhu 2 (by decide)] at hv2w
        simpa [Nat.add_assoc] using hv2w
    · intro a ha
      rw [v2m a (by rw [h21_1, hsd_rec _ (by omega)]; intro eq; rw [eq, htoNat_rec_eq _ (by omega) (by omega)] at ha; omega),
          v1m a (by rw [h21_0, hsd_rec _ (by omega)]; intro eq; rw [eq, htoNat_rec_eq _ (by omega) (by omega)] at ha; omega),
          v0m a (by rw [h21u, hsd_rec _ (by omega)]; intro eq; rw [eq, htoNat_rec_eq _ (by omega) (by omega)] at ha; omega)]
    · intro q hq; exact (v2g q hq).trans ((v1g q hq).trans (v0g q hq))
  -- Helper: compute `x6, x7` for odd level (`SRLI, ADDI 99, SLLI 5, XOR x9`) or even (`SRLI, SLLI 5, XOR x9`)
  have hbias_odd (j : Nat) (hj : j + 3 < 79) (sh : BitVec 6) (n : Nat) (hn : n < 2^25) (hadd99 : n / 2^sh.toNat + 99 < 2^64)
      (h0 : saltWriterInstrs.getD j .EBREAK = .SRLI .x6 .x6 sh)
      (h1 : saltWriterInstrs.getD (j + 1) .EBREAK = .ADDI .x6 .x6 99)
      (h2 : saltWriterInstrs.getD (j + 2) .EBREAK = .SLLI .x7 .x6 5)
      (h3 : saltWriterInstrs.getD (j + 3) .EBREAK = .XOR .x7 .x7 .x9)
      (u : MachineState) (hp : u.pc = wordPC (4156 + j))
      (h6u : u.getReg .x6 = BitVec.ofNat 64 n) (h9u : u.getReg .x9 = 4294967328) :
      ∃ v : MachineState,
        (∀ f, execute img (4 + f) u true = (do let z ← execute img f v true; return z.charge 4 0)) ∧
        v.pc = wordPC (4156 + (j + 4)) ∧
        v.getReg .x6 = BitVec.ofNat 64 (n / 2^sh.toNat + 99) ∧
        v.getReg .x7 = BitVec.ofNat 64 (n / 2^sh.toNat + 99) <<< (5 : Nat) ^^^ 4294967328 ∧
        (∀ q : Reg, q ≠ .x6 → q ≠ .x7 → v.getReg q = u.getReg q) ∧
        (∀ a : Word, v.getMem a = u.getMem a) := by
    obtain ⟨v0, r0, p0, g0, rg0, m0⟩ := sw_step_alu j (by omega) (.SRLI .x6 .x6 sh) .x6 (by decide) (fun x => x.getReg .x6 >>> sh.toNat) h0 (fun _ => rfl) rfl u hp
    have h6_0 : v0.getReg .x6 = BitVec.ofNat 64 (n / 2^sh.toNat) := by
      rw [g0, h6u]; apply BitVec.eq_of_toNat_eq
      change ((BitVec.ofNat 64 n).toNat >>> sh.toNat) = (BitVec.ofNat 64 (n / 2^sh.toNat)).toNat
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    obtain ⟨v1, r1, p1, g1, rg1, m1⟩ := sw_step_alu (j + 1) (by omega) (.ADDI .x6 .x6 99) .x6 (by decide) (fun x => x.getReg .x6 + signExtend12 99) h1 (fun _ => rfl) rfl v0 p0
    have h6_1 : v1.getReg .x6 = BitVec.ofNat 64 (n / 2^sh.toNat + 99) := by
      rw [g1, h6_0, show signExtend12 (99 : BitVec 12) = BitVec.ofNat 64 99 by decide, ← BitVec.ofNat_add]
    obtain ⟨v2, r2, p2, g2, rg2, m2⟩ := sw_step_alu (j + 2) (by omega) (.SLLI .x7 .x6 5) .x7 (by decide) (fun x => x.getReg .x6 <<< (5 : Nat)) h2 (fun _ => rfl) rfl v1 p1
    have h7_2 : v2.getReg .x7 = BitVec.ofNat 64 (n / 2^sh.toNat + 99) <<< (5 : Nat) := by
      rw [g2, h6_1]
    obtain ⟨v3, r3, p3, g3, rg3, m3⟩ := sw_step_alu (j + 3) hj (.XOR .x7 .x7 .x9) .x7 (by decide) (fun x => x.getReg .x7 ^^^ x.getReg .x9) h3 (fun _ => rfl) rfl v2 p2
    have h9_2 : v2.getReg .x9 = 4294967328 := (rg2 .x9 (by decide)).trans ((rg1 .x9 (by decide)).trans ((rg0 .x9 (by decide)).trans h9u))
    refine ⟨v3, sw_seq r0 (sw_seq r1 (sw_seq r2 r3)), p3, (rg3 .x6 (by decide)).trans ((rg2 .x6 (by decide)).trans h6_1), by rw [g3, h7_2, h9_2],
      fun q h6q h7q => (rg3 q h7q).trans ((rg2 q h7q).trans ((rg1 q h6q).trans (rg0 q h6q))),
      fun a => (m3 a).trans ((m2 a).trans ((m1 a).trans (m0 a)))⟩
  have hbias_even (j : Nat) (hj : j + 2 < 79) (n : Nat) (hn : n < 2^25)
      (h0 : saltWriterInstrs.getD j .EBREAK = .SRLI .x6 .x6 1)
      (h1 : saltWriterInstrs.getD (j + 1) .EBREAK = .SLLI .x7 .x6 5)
      (h2 : saltWriterInstrs.getD (j + 2) .EBREAK = .XOR .x7 .x7 .x9)
      (u : MachineState) (hp : u.pc = wordPC (4156 + j))
      (h6u : u.getReg .x6 = BitVec.ofNat 64 n) (h9u : u.getReg .x9 = 4294967328) :
      ∃ v : MachineState,
        (∀ f, execute img (3 + f) u true = (do let z ← execute img f v true; return z.charge 3 0)) ∧
        v.pc = wordPC (4156 + (j + 3)) ∧
        v.getReg .x6 = BitVec.ofNat 64 (n / 2) ∧
        v.getReg .x7 = BitVec.ofNat 64 (n / 2) <<< (5 : Nat) ^^^ 4294967328 ∧
        (∀ q : Reg, q ≠ .x6 → q ≠ .x7 → v.getReg q = u.getReg q) ∧
        (∀ a : Word, v.getMem a = u.getMem a) := by
    obtain ⟨v0, r0, p0, g0, rg0, m0⟩ := sw_step_alu j (by omega) (.SRLI .x6 .x6 1) .x6 (by decide) (fun x => x.getReg .x6 >>> (1 : Nat)) h0 (fun _ => rfl) rfl u hp
    have h6_0 : v0.getReg .x6 = BitVec.ofNat 64 (n / 2) := by
      rw [g0, h6u]; apply BitVec.eq_of_toNat_eq
      change ((BitVec.ofNat 64 n).toNat >>> 1) = (BitVec.ofNat 64 (n / 2)).toNat
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    obtain ⟨v1, r1, p1, g1, rg1, m1⟩ := sw_step_alu (j + 1) (by omega) (.SLLI .x7 .x6 5) .x7 (by decide) (fun x => x.getReg .x6 <<< (5 : Nat)) h1 (fun _ => rfl) rfl v0 p0
    have h7_1 : v1.getReg .x7 = BitVec.ofNat 64 (n / 2) <<< (5 : Nat) := by rw [g1, h6_0]
    obtain ⟨v2, r2, p2, g2, rg2, m2⟩ := sw_step_alu (j + 2) hj (.XOR .x7 .x7 .x9) .x7 (by decide) (fun x => x.getReg .x7 ^^^ x.getReg .x9) h2 (fun _ => rfl) rfl v1 p1
    have h9_1 : v1.getReg .x9 = 4294967328 := (rg1 .x9 (by decide)).trans ((rg0 .x9 (by decide)).trans h9u)
    refine ⟨v2, sw_seq r0 (sw_seq r1 r2), p2, (rg2 .x6 (by decide)).trans ((rg1 .x6 (by decide)).trans h6_0), by rw [g2, h7_1, h9_1],
      fun q h6q h7q => (rg2 q h7q).trans ((rg1 q h7q).trans (rg0 q h6q)),
      fun a => (m2 a).trans ((m1 a).trans (m0 a))⟩
  -- Helper: tail pack (`LD x31, SLLI x28, OR x10, SD 21 x10 dst`) + optional `SRLI x10`
  have hpack4 (j : Nat) (hj : j + 3 < 79) (dstOff : Nat) (hdst : dstOff + 8 ≤ 296) (hda : dstOff % 8 = 0)
      (shL : BitVec 6) (off : BitVec 12) (l : Nat) (hl1 : 1 ≤ l) (hl5 : l ≤ 5)
      (hoff_eq : off = if l % 2 = 1 then 4024 else 2040)
      (h0 : saltWriterInstrs.getD j .EBREAK = .LD .x31 .x7 off)
      (h1 : saltWriterInstrs.getD (j + 1) .EBREAK = .SLLI .x28 .x31 shL)
      (h2 : saltWriterInstrs.getD (j + 2) .EBREAK = .OR .x10 .x10 .x28)
      (h3 : saltWriterInstrs.getD (j + 3) .EBREAK = .SD .x21 .x10 (BitVec.ofNat 12 dstOff))
      (u : MachineState) (hp : u.pc = wordPC (4156 + j))
      (h21u : u.getReg .x21 = BitVec.ofNat 64 recBase)
      (h7u : u.getReg .x7 = BitVec.ofNat 64 ((4194304 + i.val / 4) / 2 ^ l + (if l % 2 = 1 then 132 else 66)) <<< (5 : Nat) ^^^ 4294967328)
      (hhu : u.getMem (BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 24)) =
        (heap (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' 192 64) :
      ∃ v : MachineState,
        (∀ f, execute img (4 + f) u true = (do let z ← execute img f v true; return z.charge 4 0)) ∧
        v.pc = wordPC (4156 + (j + 4)) ∧
        v.getReg .x31 = (heap (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' 192 64 ∧
        v.getMem (BitVec.ofNat 64 (recBase + dstOff)) =
          u.getReg .x10 ||| ((heap (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' 192 64 <<< shL.toNat) ∧
        (∀ a : Word, a ≠ BitVec.ofNat 64 (recBase + dstOff) → v.getMem a = u.getMem a) ∧
        (∀ q : Reg, q ≠ .x10 → q ≠ .x28 → q ≠ .x31 → v.getReg q = u.getReg q) := by
    have ha3 : u.getReg .x7 + signExtend12 off =
        BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1) + 24) := by
      have h3 := hba l hl1 hl5 3 (by decide)
      rw [← h7u] at h3
      have hbo : (if l % 2 = 1 then (4000 : BitVec 12) else 2016) + BitVec.ofNat 12 (8 * 3) = off := by
        rw [hoff_eq]; by_cases ho : l % 2 = 1 <;> simp [ho] <;> decide
      rwa [hbo] at h3
    obtain ⟨v0, r0, p0, g0, rg0, m0, _⟩ := sw_step_ld j (by omega) .x31 .x7 off h0 u hp (ha3 ▸ hheap_ok l hl1 hl5 3 (by decide))
    have h31_0 : v0.getReg .x31 = (heap (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' 192 64 := by
      rw [g0, if_pos (by decide), ha3, hhu]
    obtain ⟨v1, r1, p1, g1, rg1, m1⟩ := sw_step_alu (j + 1) (by omega) (.SLLI .x28 .x31 shL) .x28 (by decide) (fun x => x.getReg .x31 <<< shL.toNat) h1 (fun _ => rfl) rfl v0 p0
    have h28_1 : v1.getReg .x28 = (heap (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' 192 64 <<< shL.toNat := by rw [g1, h31_0]
    obtain ⟨v2, r2, p2, g2, rg2, m2⟩ := sw_step_alu (j + 2) (by omega) (.OR .x10 .x10 .x28) .x10 (by decide) (fun x => x.getReg .x10 ||| x.getReg .x28) h2 (fun _ => rfl) rfl v1 p1
    have h10_2 : v2.getReg .x10 = u.getReg .x10 ||| ((heap (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1)).extractLsb' 192 64 <<< shL.toNat) := by
      rw [g2, (rg1 .x10 (by decide)).trans (rg0 .x10 (by decide)), h28_1]
    have h21_2 : v2.getReg .x21 = BitVec.ofNat 64 recBase := (rg2 .x21 (by decide)).trans ((rg1 .x21 (by decide)).trans ((rg0 .x21 (by decide)).trans h21u))
    have hd_a : v2.getReg .x21 + signExtend12 (BitVec.ofNat 12 dstOff) = BitVec.ofNat 64 (recBase + dstOff) := by
      rw [h21_2, hsd_rec dstOff (by omega)]
    obtain ⟨v3, r3, p3, w3, m3, rg3⟩ := sw_step_sd (j + 3) hj .x21 .x10 (BitVec.ofNat 12 dstOff) h3 v2 p2 (hd_a ▸ hrec_ok dstOff hda hdst)
    refine ⟨v3, sw_seq r0 (sw_seq r1 (sw_seq r2 r3)), p3,
      (rg3 .x31).trans ((rg2 .x31 (by decide)).trans ((rg1 .x31 (by decide)).trans h31_0)),
      by rw [← hd_a, w3, h10_2],
      fun a ha => (m3 a (by rwa [hd_a])).trans ((m2 a).trans ((m1 a).trans (m0 a))),
      fun q h10q h28q h31q => (rg3 q).trans ((rg2 q h10q).trans ((rg1 q h28q).trans (rg0 q h31q)))⟩
  -- Abbreviations for level nodes & tails
  let n1 := (4194304 + i.val / 4) / 2
  let n2 := (4194304 + i.val / 4) / 4
  let n3 := (4194304 + i.val / 4) / 8
  let n4 := (4194304 + i.val / 4) / 16
  let n5 := (4194304 + i.val / 4) / 32
  -- Chunk 3: `l=1` (j=14..25)
  have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 i.val := (hs2_g .x6 (by decide) (by decide)).trans ((hs1_g .x6 (by decide)).trans h6)
  have hs2_9 : s2.getReg .x9 = 4294967328 := (hs2_g .x9 (by decide) (by decide)).trans ((hs1_g .x9 (by decide)).trans h9)
  have hs2_19 : s2.getReg .x19 = 2097284 := (hs2_g .x19 (by decide) (by decide)).trans ((hs1_g .x19 (by decide)).trans h19)
  have hs2_21 : s2.getReg .x21 = BitVec.ofNat 64 recBase := (hs2_g .x21 (by decide) (by decide)).trans ((hs1_g .x21 (by decide)).trans h21)
  have hs2_disj (a : Word) (ha : a.toNat < recBase ∨ recBase + 296 ≤ a.toNat) : s2.getMem a = s.getMem a := by
    rw [hs2_m a (by rcases ha with h|h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]),
        hs1_m a (by rcases ha with h|h <;> [exact Or.inl h; exact Or.inr (by omega)])]
  obtain ⟨a14, a14r, a14p, a14_6, a14_g, a14_m⟩ := sw_step_alu 14 (by decide) (.SRLI .x6 .x6 3) .x6 (by decide) (fun x => x.getReg .x6 >>> (3 : Nat)) rfl (fun _ => rfl) rfl s2 hs2_p
  have ha14_6 : a14.getReg .x6 = BitVec.ofNat 64 (i.val / 8) := by
    rw [a14_6, hs2_6]; apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 64 i.val).toNat >>> 3) = (BitVec.ofNat 64 (i.val / 8)).toNat
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  obtain ⟨a15, a15r, a15p, a15_6, a15_g, a15_m⟩ := sw_step_alu 15 (by decide) (.ADD .x6 .x6 .x19) .x6 (by decide) (fun x => x.getReg .x6 + x.getReg .x19) rfl (fun _ => rfl) rfl a14 a14p
  have ha15_6 : a15.getReg .x6 = BitVec.ofNat 64 (n1 + 132) := by
    rw [a15_6, ha14_6, (a14_g .x19 (by decide)).trans hs2_19, show (2097284 : Word) = BitVec.ofNat 64 2097284 from rfl, ← BitVec.ofNat_add]
    congr 1; dsimp only [n1]; omega
  obtain ⟨a16, a16r, a16p, a16_7, a16_g, a16_m⟩ := sw_step_alu 16 (by decide) (.SLLI .x7 .x6 5) .x7 (by decide) (fun x => x.getReg .x6 <<< (5 : Nat)) rfl (fun _ => rfl) rfl a15 a15p
  obtain ⟨a17, a17r, a17p, a17_7, a17_g, a17_m⟩ := sw_step_alu 17 (by decide) (.XOR .x7 .x7 .x9) .x7 (by decide) (fun x => x.getReg .x7 ^^^ x.getReg .x9) rfl (fun _ => rfl) rfl a16 a16p
  have ha17_6 : a17.getReg .x6 = BitVec.ofNat 64 (n1 + 132) := (a17_g .x6 (by decide)).trans ((a16_g .x6 (by decide)).trans ha15_6)
  have ha17_7 : a17.getReg .x7 = BitVec.ofNat 64 (n1 + 132) <<< (5 : Nat) ^^^ 4294967328 := by
    rw [a17_7, a16_7, ha15_6, (a16_g .x9 (by decide)).trans ((a15_g .x9 (by decide)).trans ((a14_g .x9 (by decide)).trans hs2_9))]
  have ha17_21 : a17.getReg .x21 = BitVec.ofNat 64 recBase := (a17_g .x21 (by decide)).trans ((a16_g .x21 (by decide)).trans ((a15_g .x21 (by decide)).trans ((a14_g .x21 (by decide)).trans hs2_21)))
  have ha17_9 : a17.getReg .x9 = 4294967328 := (a17_g .x9 (by decide)).trans ((a16_g .x9 (by decide)).trans ((a15_g .x9 (by decide)).trans ((a14_g .x9 (by decide)).trans hs2_9)))
  have ha17_m : ∀ a, a17.getMem a = s2.getMem a := fun a => (a17_m a).trans ((a16_m a).trans ((a15_m a).trans (a14_m a)))
  have hl1_h : ∀ k < 4, a17.getMem (BitVec.ofNat 64 (4294971424 + 32 * (n1 ^^^ 1) + 8 * k)) = (heap (n1 ^^^ 1)).extractLsb' (64 * k) 64 := by
    intro k hk; rw [ha17_m]; exact (hmem_disj_s s2 hs2_disj).1 1 (by decide) (by decide) k hk
  obtain ⟨b1, b1r, b1p, b1w, b1m, b1g⟩ := hcopy_body 18 (by decide) 16 1 (by decide) (by decide) (by decide) (by decide) 4000 (by decide) rfl rfl rfl rfl rfl rfl a17 a17p ha17_21 ha17_7 hl1_h
  have hb1_7 : b1.getReg .x7 = BitVec.ofNat 64 (n1 + 132) <<< (5 : Nat) ^^^ 4294967328 := (b1g .x7 (by decide)).trans ha17_7
  have hb1_21 : b1.getReg .x21 = BitVec.ofNat 64 recBase := (b1g .x21 (by decide)).trans ha17_21
  have hb1_dst3 : b1.getReg .x21 + signExtend12 40 = BitVec.ofNat 64 (recBase + 40) := by rw [hb1_21, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, hsd_rec 40 (by decide)]
  have hb1_src3 : b1.getReg .x7 + signExtend12 4024 = BitVec.ofNat 64 (4294971424 + 32 * (n1 ^^^ 1) + 24) := by
    have := hba 1 (by decide) (by decide) 3 (by decide); rw [hb1_7]; simpa using this
  obtain ⟨s3, b13r, b13p, b13w, b13m, b13g⟩ := sw_step_ld_sd 24 (by decide) .x7 .x21 4024 40 rfl rfl b1 b1p (hb1_src3 ▸ hheap_ok 1 (by decide) (by decide) 3 (by decide)) (hb1_dst3 ▸ hrec_ok 40 (by decide) (by decide)) (by decide)
  have hs3_l1 : ∀ k < 4, s3.getMem (BitVec.ofNat 64 (recBase + 16 + 8 * k)) = (heap (n1 ^^^ 1)).extractLsb' (64 * k) 64 := by
    intro k hk; by_cases h3 : k < 3
    · rw [b13m _ (by rw [hb1_dst3]; exact hne_rec_nat _ _ (by omega) (by omega) (by omega))]
      exact b1w k h3
    · have hk3 : k = 3 := by omega
      have hb13' := b13w; rw [hb1_dst3, hb1_src3] at hb13'
      rw [hk3, show recBase + 16 + 8 * 3 = recBase + 40 by omega, hb13',
          b1m _ (Or.inl (by have hlt : 4294971424 + 32 * (n1 ^^^ 1) + 24 < recBase := hmem_src_lt 1 (by decide) (by decide) 3 (by decide); rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
          hl1_h 3 (by decide)]
  have hs3_m (a : Word) (ha : a.toNat < recBase + 16 ∨ recBase + 48 ≤ a.toNat) : s3.getMem a = s2.getMem a := by
    rw [b13m a (by rw [hb1_dst3]; intro eq; rw [eq, htoNat_rec 40 (by decide)] at ha; omega), b1m a (by rcases ha with h|h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]), ha17_m a]
  have hs3_6 : s3.getReg .x6 = BitVec.ofNat 64 (n1 + 132) := (b13g .x6 (by decide)).trans ((b1g .x6 (by decide)).trans ha17_6)
  have hs3_9 : s3.getReg .x9 = 4294967328 := (b13g .x9 (by decide)).trans ((b1g .x9 (by decide)).trans ha17_9)
  have hs3_21 : s3.getReg .x21 = BitVec.ofNat 64 recBase := (b13g .x21 (by decide)).trans hb1_21
  have hs3_g (q : Reg) (h6q : q ≠ .x6) (h7q : q ≠ .x7) (h31q : q ≠ .x31) : s3.getReg q = s2.getReg q :=
    (b13g q h31q).trans ((b1g q h31q).trans ((a17_g q h7q).trans ((a16_g q h7q).trans ((a15_g q h6q).trans (a14_g q h6q)))))
  have hs3_disj (a : Word) (ha : a.toNat < recBase ∨ recBase + 296 ≤ a.toNat) : s3.getMem a = s.getMem a :=
    (hs3_m a (by rcases ha with h|h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans (hs2_disj a ha)
  have hs3_h := (hmem_disj_s s3 hs3_disj).1
  -- Chunk 4: `l=2` body + tail into x10 (j=26..35)
  obtain ⟨c2a, c2ar, c2ap, c2a_6, c2a_7, c2a_g, c2a_m⟩ := hbias_even 26 (by decide) (n1 + 132) (by dsimp only [n1]; omega) rfl rfl rfl s3 b13p hs3_6 hs3_9
  have hn2_eq : (n1 + 132) / 2 = n2 + 66 := by dsimp only [n1, n2]; omega
  rw [hn2_eq] at c2a_6 c2a_7
  obtain ⟨c2b, c2br, c2bp, c2b_w, c2b_m, c2b_g⟩ := hcopy_body 29 (by decide) 48 2 (by decide) (by decide) (by decide) (by decide) 2016 (by decide) rfl rfl rfl rfl rfl rfl c2a c2ap ((c2a_g .x21 (by decide) (by decide)).trans hs3_21) c2a_7 (fun k hk => by rw [c2a_m]; exact hs3_h 2 (by decide) (by decide) k hk)
  have hc2b_7 : c2b.getReg .x7 = BitVec.ofNat 64 (n2 + 66) <<< (5 : Nat) ^^^ 4294967328 := (c2b_g .x7 (by decide)).trans c2a_7
  have hc2b_src3 : c2b.getReg .x7 + signExtend12 2040 = BitVec.ofNat 64 (4294971424 + 32 * (n2 ^^^ 1) + 24) := by
    have := hba 2 (by decide) (by decide) 3 (by decide); simpa [hc2b_7, show (2016 : BitVec 12) + 24 = 2040 by decide] using this
  obtain ⟨s4, c2lr, c2lp, c2l_10, c2l_g, c2l_m, _⟩ := sw_step_ld 35 (by decide) .x10 .x7 2040 rfl c2b c2bp (hc2b_src3 ▸ hheap_ok 2 (by decide) (by decide) 3 (by decide))
  have hs4_10 : s4.getReg .x10 = (0 : BitVec 16) ++ (heap (n2 ^^^ 1)).extractLsb' 192 48 := by
    rw [c2l_10, if_pos (by decide), hc2b_src3, c2b_m _ (Or.inl (by have hlt : 4294971424 + 32 * (n2 ^^^ 1) + 24 < recBase := hmem_src_lt 2 (by decide) (by decide) 3 (by decide); rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
        c2a_m]; rw [show (24 : Nat) = 8 * 3 from rfl, show BitVec.ofNat 64 (4294971424 + 32 * (n2 ^^^ 1) + 8 * 3) = BitVec.ofNat 64 (4294971424 + 32 * ((4194304 + i.val / 4) / 2 ^ 2 ^^^ 1) + 8 * 3) from rfl, hs3_h 2 (by decide) (by decide) 3 (by decide)]
    exact h240 2 (by decide) (by decide)
  have hs4_m (a : Word) (ha : a.toNat < recBase + 48 ∨ recBase + 72 ≤ a.toNat) : s4.getMem a = s3.getMem a := by
    rw [c2l_m a, c2b_m a ha, c2a_m a]
  have hs4_disj (a : Word) (ha : a.toNat < recBase ∨ recBase + 296 ≤ a.toNat) : s4.getMem a = s.getMem a :=
    (hs4_m a (by rcases ha with h|h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans (hs3_disj a ha)
  have hs4_h := (hmem_disj_s s4 hs4_disj).1
  have hs4_6 : s4.getReg .x6 = BitVec.ofNat 64 (n2 + 66) := (c2l_g .x6 (by decide)).trans ((c2b_g .x6 (by decide)).trans c2a_6)
  have hs4_9 : s4.getReg .x9 = 4294967328 := (c2l_g .x9 (by decide)).trans ((c2b_g .x9 (by decide)).trans ((c2a_g .x9 (by decide) (by decide)).trans hs3_9))
  have hs4_21 : s4.getReg .x21 = BitVec.ofNat 64 recBase := (c2l_g .x21 (by decide)).trans ((c2b_g .x21 (by decide)).trans ((c2a_g .x21 (by decide) (by decide)).trans hs3_21))
  have hs4_g (q : Reg) (h6q : q ≠ .x6) (h7q : q ≠ .x7) (h10q : q ≠ .x10) (h31q : q ≠ .x31) : s4.getReg q = s3.getReg q :=
    (c2l_g q h10q).trans ((c2b_g q h31q).trans (c2a_g q h6q h7q))
  -- Chunk 5: `l=3` body + pack 272 + SRLI 16 (j=36..50)
  obtain ⟨c3a, c3ar, c3ap, c3a_6, c3a_7, c3a_g, c3a_m⟩ := hbias_odd 36 (by decide) 1 (n2 + 66) (by dsimp only [n2]; omega) (by change (n2 + 66) / 2 + 99 < 2^64; dsimp only [n2]; omega) rfl rfl rfl rfl s4 c2lp hs4_6 hs4_9
  have hn3_eq : (n2 + 66) / 2 ^ (1 : BitVec 6).toNat + 99 = n3 + 132 := by change (n2 + 66) / 2 + 99 = n3 + 132; dsimp only [n2, n3]; omega
  rw [hn3_eq] at c3a_6 c3a_7
  obtain ⟨c3b, c3br, c3bp, c3b_w, c3b_m, c3b_g⟩ := hcopy_body 40 (by decide) 200 3 (by decide) (by decide) (by decide) (by decide) 4000 (by decide) rfl rfl rfl rfl rfl rfl c3a c3ap ((c3a_g .x21 (by decide) (by decide)).trans hs4_21) c3a_7 (fun k hk => by rw [c3a_m]; exact hs4_h 3 (by decide) (by decide) k hk)
  obtain ⟨c3p, c3pr, c3pp, c3p_31, c3p_w, c3p_m, c3p_g⟩ := hpack4 46 (by decide) 272 (by decide) (by decide) 48 4024 3 (by decide) (by decide) (by decide) rfl rfl rfl rfl c3b c3bp
    ((c3b_g .x21 (by decide)).trans ((c3a_g .x21 (by decide) (by decide)).trans hs4_21))
    ((c3b_g .x7 (by decide)).trans c3a_7)
    (by rw [c3b_m _ (Or.inl (by have hlt := hmem_src_lt 3 (by decide) (by decide) 3 (by decide); rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), c3a_m]; exact hs4_h 3 (by decide) (by decide) 3 (by decide))
  obtain ⟨s5, c3sr, c3sp, c3s_10, c3s_g, c3s_m⟩ := sw_step_alu 50 (by decide) (.SRLI .x10 .x31 16) .x10 (by decide) (fun x => x.getReg .x31 >>> (16 : Nat)) rfl (fun _ => rfl) rfl c3p c3pp
  have hs5_272 : s5.getMem (BitVec.ofNat 64 (recBase + 272)) =
      ((heap (n3 ^^^ 1)).extractLsb' 192 48).extractLsb' 0 16 ++ (heap (n2 ^^^ 1)).extractLsb' 192 48 := by
    rw [c3s_m, c3p_w, (c3b_g .x10 (by decide)).trans ((c3a_g .x10 (by decide) (by decide)).trans hs4_10), h240 3 (by decide) (by decide)]
    simpa using pack48_word0 _ _
  have hs5_10 : s5.getReg .x10 = ((0 : BitVec 16) ++ (heap (n3 ^^^ 1)).extractLsb' 192 48) >>> (16 : Nat) := by
    rw [c3s_10, c3p_31]; exact congrArg (fun x : BitVec 64 => x >>> (16 : Nat)) (h240 3 (by decide) (by decide))
  have hs5_m (a : Word) (ha : a.toNat < recBase + 200 ∨ (recBase + 224 ≤ a.toNat ∧ a.toNat < recBase + 272) ∨ recBase + 280 ≤ a.toNat) : s5.getMem a = s4.getMem a := by
    rw [c3s_m, c3p_m a (by intro eq; rw [eq, htoNat_rec 272 (by decide)] at ha; omega), c3b_m a (by rcases ha with h|⟨h1,h2⟩|h <;> [exact Or.inl h; exact Or.inr (by omega); exact Or.inr (by omega)]), c3a_m]
  have hs5_disj (a : Word) (ha : a.toNat < recBase ∨ recBase + 296 ≤ a.toNat) : s5.getMem a = s.getMem a :=
    (hs5_m a (by rcases ha with h|h <;> [exact Or.inl (by omega); exact Or.inr (Or.inr (by omega))])).trans (hs4_disj a ha)
  have hs5_h := (hmem_disj_s s5 hs5_disj).1
  have hs5_6 : s5.getReg .x6 = BitVec.ofNat 64 (n3 + 132) := (c3s_g .x6 (by decide)).trans ((c3p_g .x6 (by decide) (by decide) (by decide)).trans ((c3b_g .x6 (by decide)).trans c3a_6))
  have hs5_9 : s5.getReg .x9 = 4294967328 := (c3s_g .x9 (by decide)).trans ((c3p_g .x9 (by decide) (by decide) (by decide)).trans ((c3b_g .x9 (by decide)).trans ((c3a_g .x9 (by decide) (by decide)).trans hs4_9)))
  have hs5_21 : s5.getReg .x21 = BitVec.ofNat 64 recBase := (c3s_g .x21 (by decide)).trans ((c3p_g .x21 (by decide) (by decide) (by decide)).trans ((c3b_g .x21 (by decide)).trans ((c3a_g .x21 (by decide) (by decide)).trans hs4_21)))
  have hs5_g (q : Reg) (h6q : q ≠ .x6) (h7q : q ≠ .x7) (h10q : q ≠ .x10) (h28q : q ≠ .x28) (h31q : q ≠ .x31) : s5.getReg q = s4.getReg q :=
    (c3s_g q h10q).trans ((c3p_g q h10q h28q h31q).trans ((c3b_g q h31q).trans (c3a_g q h6q h7q)))
  -- Chunk 6: `l=4` body + pack 280 + SRLI 32 (j=51..64)
  obtain ⟨c4a, c4ar, c4ap, c4a_6, c4a_7, c4a_g, c4a_m⟩ := hbias_even 51 (by decide) (n3 + 132) (by dsimp only [n3]; omega) rfl rfl rfl s5 c3sp hs5_6 hs5_9
  have hn4_eq : (n3 + 132) / 2 = n4 + 66 := by dsimp only [n3, n4]; omega
  rw [hn4_eq] at c4a_6 c4a_7
  obtain ⟨c4b, c4br, c4bp, c4b_w, c4b_m, c4b_g⟩ := hcopy_body 54 (by decide) 224 4 (by decide) (by decide) (by decide) (by decide) 2016 (by decide) rfl rfl rfl rfl rfl rfl c4a c4ap ((c4a_g .x21 (by decide) (by decide)).trans hs5_21) c4a_7 (fun k hk => by rw [c4a_m]; exact hs5_h 4 (by decide) (by decide) k hk)
  obtain ⟨c4p, c4pr, c4pp, c4p_31, c4p_w, c4p_m, c4p_g⟩ := hpack4 60 (by decide) 280 (by decide) (by decide) 32 2040 4 (by decide) (by decide) (by decide) rfl rfl rfl rfl c4b c4bp
    ((c4b_g .x21 (by decide)).trans ((c4a_g .x21 (by decide) (by decide)).trans hs5_21))
    ((c4b_g .x7 (by decide)).trans c4a_7)
    (by rw [c4b_m _ (Or.inl (by have hlt := hmem_src_lt 4 (by decide) (by decide) 3 (by decide); rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), c4a_m]; exact hs5_h 4 (by decide) (by decide) 3 (by decide))
  obtain ⟨s6, c4sr, c4sp, c4s_10, c4s_g, c4s_m⟩ := sw_step_alu 64 (by decide) (.SRLI .x10 .x31 32) .x10 (by decide) (fun x => x.getReg .x31 >>> (32 : Nat)) rfl (fun _ => rfl) rfl c4p c4pp
  have hs6_280 : s6.getMem (BitVec.ofNat 64 (recBase + 280)) =
      ((heap (n4 ^^^ 1)).extractLsb' 192 48).extractLsb' 0 32 ++ ((heap (n3 ^^^ 1)).extractLsb' 192 48).extractLsb' 16 32 := by
    rw [c4s_m, c4p_w, (c4b_g .x10 (by decide)).trans ((c4a_g .x10 (by decide) (by decide)).trans hs5_10), h240 4 (by decide) (by decide)]
    simpa using pack48_word1 _ _
  have hs6_10 : s6.getReg .x10 = ((0 : BitVec 16) ++ (heap (n4 ^^^ 1)).extractLsb' 192 48) >>> (32 : Nat) := by
    rw [c4s_10, c4p_31]; exact congrArg (fun x : BitVec 64 => x >>> (32 : Nat)) (h240 4 (by decide) (by decide))
  have hs6_m (a : Word) (ha : a.toNat < recBase + 224 ∨ (recBase + 248 ≤ a.toNat ∧ a.toNat < recBase + 280) ∨ recBase + 288 ≤ a.toNat) : s6.getMem a = s5.getMem a := by
    rw [c4s_m, c4p_m a (by intro eq; rw [eq, htoNat_rec 280 (by decide)] at ha; omega), c4b_m a (by rcases ha with h|⟨h1,h2⟩|h <;> [exact Or.inl h; exact Or.inr (by omega); exact Or.inr (by omega)]), c4a_m]
  have hs6_disj (a : Word) (ha : a.toNat < recBase ∨ recBase + 296 ≤ a.toNat) : s6.getMem a = s.getMem a :=
    (hs6_m a (by rcases ha with h|h <;> [exact Or.inl (by omega); exact Or.inr (Or.inr (by omega))])).trans (hs5_disj a ha)
  have hs6_h := (hmem_disj_s s6 hs6_disj).1
  have hs6_6 : s6.getReg .x6 = BitVec.ofNat 64 (n4 + 66) := (c4s_g .x6 (by decide)).trans ((c4p_g .x6 (by decide) (by decide) (by decide)).trans ((c4b_g .x6 (by decide)).trans c4a_6))
  have hs6_9 : s6.getReg .x9 = 4294967328 := (c4s_g .x9 (by decide)).trans ((c4p_g .x9 (by decide) (by decide) (by decide)).trans ((c4b_g .x9 (by decide)).trans ((c4a_g .x9 (by decide) (by decide)).trans hs5_9)))
  have hs6_21 : s6.getReg .x21 = BitVec.ofNat 64 recBase := (c4s_g .x21 (by decide)).trans ((c4p_g .x21 (by decide) (by decide) (by decide)).trans ((c4b_g .x21 (by decide)).trans ((c4a_g .x21 (by decide) (by decide)).trans hs5_21)))
  have hs6_g (q : Reg) (h6q : q ≠ .x6) (h7q : q ≠ .x7) (h10q : q ≠ .x10) (h28q : q ≠ .x28) (h31q : q ≠ .x31) : s6.getReg q = s5.getReg q :=
    (c4s_g q h10q).trans ((c4p_g q h10q h28q h31q).trans ((c4b_g q h31q).trans (c4a_g q h6q h7q)))
  -- Chunk 7: `l=5` body + pack 288 (j=65..78)
  obtain ⟨c5a, c5ar, c5ap, c5a_6, c5a_7, c5a_g, c5a_m⟩ := hbias_odd 65 (by decide) 1 (n4 + 66) (by dsimp only [n4]; omega) (by change (n4 + 66) / 2 + 99 < 2^64; dsimp only [n4]; omega) rfl rfl rfl rfl s6 c4sp hs6_6 hs6_9
  have hn5_eq : (n4 + 66) / 2 ^ (1 : BitVec 6).toNat + 99 = n5 + 132 := by change (n4 + 66) / 2 + 99 = n5 + 132; dsimp only [n4, n5]; omega
  rw [hn5_eq] at c5a_6 c5a_7
  obtain ⟨c5b, c5br, c5bp, c5b_w, c5b_m, c5b_g⟩ := hcopy_body 69 (by decide) 248 5 (by decide) (by decide) (by decide) (by decide) 4000 (by decide) rfl rfl rfl rfl rfl rfl c5a c5ap ((c5a_g .x21 (by decide) (by decide)).trans hs6_21) c5a_7 (fun k hk => by rw [c5a_m]; exact hs6_h 5 (by decide) (by decide) k hk)
  obtain ⟨t, c5pr, c5pp, _, c5p_w, c5p_m, c5p_g⟩ := hpack4 75 (by decide) 288 (by decide) (by decide) 16 4024 5 (by decide) (by decide) (by decide) rfl rfl rfl rfl c5b c5bp
    ((c5b_g .x21 (by decide)).trans ((c5a_g .x21 (by decide) (by decide)).trans hs6_21))
    ((c5b_g .x7 (by decide)).trans c5a_7)
    (by rw [c5b_m _ (Or.inl (by have hlt := hmem_src_lt 5 (by decide) (by decide) 3 (by decide); rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), c5a_m]; exact hs6_h 5 (by decide) (by decide) 3 (by decide))
  have ht_m (a : Word) (ha : a.toNat < recBase + 248 ∨ (recBase + 272 ≤ a.toNat ∧ a.toNat < recBase + 288) ∨ recBase + 296 ≤ a.toNat) : t.getMem a = s6.getMem a := by
    rw [c5p_m a (by intro eq; rw [eq, htoNat_rec 288 (by decide)] at ha; omega), c5b_m a (by rcases ha with h|⟨h1,h2⟩|h <;> [exact Or.inl h; exact Or.inr (by omega); exact Or.inr (by omega)]), c5a_m]
  have ht_288 : t.getMem (BitVec.ofNat 64 (recBase + 288)) =
      (heap (n5 ^^^ 1)).extractLsb' 192 48 ++ ((heap (n4 ^^^ 1)).extractLsb' 192 48).extractLsb' 32 16 := by
    rw [c5p_w, (c5b_g .x10 (by decide)).trans ((c5a_g .x10 (by decide) (by decide)).trans hs6_10), h240 5 (by decide) (by decide)]
    simpa using pack48_word2 _ _
  have hrun_all := sw_seq hs1_r (sw_seq hs2_r (sw_seq a14r (sw_seq a15r (sw_seq a16r (sw_seq a17r
    (sw_seq b1r (sw_seq b13r (sw_seq c2ar (sw_seq c2br (sw_seq c2lr
    (sw_seq c3ar (sw_seq c3br (sw_seq c3pr (sw_seq c3sr
    (sw_seq c4ar (sw_seq c4br (sw_seq c4pr (sw_seq c4sr
    (sw_seq c5ar (sw_seq c5br c5pr))))))))))))))))))))
  have ht_rec_ne (o1 o2 : Nat) (h1 : o1 < 296) (h2 : o2 < 296) : (BitVec.ofNat 64 (recBase + o1)).toNat = recBase + o1 := htoNat_rec o1 h1
  refine ⟨t, hrun_all fuel, c5pp,
    (c5p_g .x6 (by decide) (by decide) (by decide)).trans ((c5b_g .x6 (by decide)).trans c5a_6),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [ht_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
        hs6_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
        hs5_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
        hs4_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
        hs3_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
        hs2_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega))]
    exact hs1_salt k hk
  · intro k hk
    rw [ht_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
        hs6_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
        hs5_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
        hs4_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega))]
    exact hs3_l1 k hk
  · intro k hk
    rw [ht_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
        hs6_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
        hs5_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)), c2l_m]
    simpa [Nat.add_assoc] using c2b_w k hk
  · intro k hk
    rw [ht_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
        hs6_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
        hs5_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
        hs4_m _ (Or.inr (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
        hs3_m _ (Or.inr (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega))]
    exact hs2_l0 k hk
  · intro o ho k hk; interval_cases o
    · rw [ht_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
          hs6_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
          c3s_m, c3p_m _ (hne_rec_nat _ _ (by omega) (by omega) (by omega))]
      exact by simpa [Nat.add_assoc] using c3b_w k hk
    · rw [ht_m _ (Or.inl (by rw [htoNat_rec_eq _ (by omega) (by omega)]; omega)),
          c4s_m, c4p_m _ (hne_rec_nat _ _ (by omega) (by omega) (by omega))]
      exact by simpa [Nat.add_assoc] using c4b_w k hk
    · rw [c5p_m _ (hne_rec_nat _ _ (by omega) (by omega) (by omega))]
      exact by simpa [Nat.add_assoc] using c5b_w k hk
  · refine ⟨?_, ?_, ht_288⟩
    · rw [ht_m _ (Or.inr (Or.inl (by rw [htoNat_rec 272 (by decide)]; omega))),
          hs6_m _ (Or.inr (Or.inl (by rw [htoNat_rec 272 (by decide)]; omega)))]
      exact hs5_272
    · rw [ht_m _ (Or.inr (Or.inl (by rw [htoNat_rec 280 (by decide)]; omega)))]
      exact hs6_280
  · intro a ha
    rcases ha with hlo | hhi | ⟨h72, h200, hns⟩
    · rw [ht_m a (Or.inl (by omega)), hs6_m a (Or.inl (by omega)), hs5_m a (Or.inl (by omega)),
          hs4_m a (Or.inl (by omega)), hs3_m a (Or.inl (by omega)), hs2_m a (Or.inl (by omega)),
          hs1_m a (Or.inl hlo)]
    · rw [ht_m a (Or.inr (Or.inr hhi)), hs6_m a (Or.inr (Or.inr (by omega))), hs5_m a (Or.inr (Or.inr (by omega))),
          hs4_m a (Or.inr (by omega)), hs3_m a (Or.inr (by omega)), hs2_m a (Or.inr (by omega)),
          hs1_m a (Or.inr (by omega))]
    · rw [ht_m a (Or.inl (by omega)), hs6_m a (Or.inl (by omega)), hs5_m a (Or.inl (by omega)),
          hs4_m a (Or.inr (by omega)), hs3_m a (Or.inr (by omega)), hs2_m a (by omega),
          hs1_m a (Or.inr (by omega))]
  · intro q h6q h7q h10q h28q h31q
    exact (c5p_g q h10q h28q h31q).trans ((c5b_g q h31q).trans ((c5a_g q h6q h7q).trans
      ((hs6_g q h6q h7q h10q h28q h31q).trans ((hs5_g q h6q h7q h10q h28q h31q).trans
        ((hs4_g q h6q h7q h10q h31q).trans ((hs3_g q h6q h7q h31q).trans
          ((hs2_g q h28q h31q).trans (hs1_g q h31q))))))))

end CommitGolfCandidate.W64C7.OpenPre
