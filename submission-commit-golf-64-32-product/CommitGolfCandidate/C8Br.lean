import CommitGolfCandidate.C8Exec
import CommitGolfCandidate.TwoPermutationSyscall

/-! # C8: control transfers, the inverse-permutation call and halting in the opening image

`ORuns c Q`: from configuration `c` the opening image runs (any number of steps, none halting,
faulting or drawing a coin) to a configuration satisfying `Q`, which also sees the exact cycle and
call charges of the run. Branches, jumps and the `ECALL` of the record loop are single steps whose
successor is stated through the abstract machine; the oracle's answer is an arbitrary stream entry. -/

namespace CommitGolfCandidate.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64
open CommitGolfCandidate.C7 (AS Sim MEq sim_setPC window_congr writeBits_pc)

set_option autoImplicit false

/-! ### Runs with charges -/

def ORuns (c : GC) (Q : GC → Nat → Nat → Prop) : Prop :=
  ∃ m c' cy k, GRun oimg m c c' cy k ∧ Q c' cy k

theorem ORuns.refl {c : GC} {Q : GC → Nat → Nat → Prop} (h : Q c 0 0) : ORuns c Q := ⟨0, c, 0, 0, .refl c, h⟩

theorem ORuns.mono {c : GC} {Q R : GC → Nat → Nat → Prop} (h : ORuns c Q) (f : ∀ c' cy k, Q c' cy k → R c' cy k) :
    ORuns c R := by
  obtain ⟨m, c', cy, k, g, q⟩ := h
  exact ⟨m, c', cy, k, g, f c' cy k q⟩

theorem ORuns.bind {c : GC} {Q R : GC → Nat → Nat → Prop} (h : ORuns c Q)
    (f : ∀ c' cy k, Q c' cy k → ORuns c' (fun c'' cy' k' => R c'' (cy + cy') (k + k'))) : ORuns c R := by
  obtain ⟨m, c', cy, k, r, q⟩ := h
  obtain ⟨m', c'', cy', k', r', q'⟩ := f c' cy k q
  exact ⟨m + m', c'', cy + cy', k + k', r.trans r', q'⟩

theorem ORuns.step {c c₁ : GC} {cy k : Nat} {R : GC → Nat → Nat → Prop} (h : gstep oimg c = some (c₁, cy, k))
    (r : ORuns c₁ (fun c' cy' k' => R c' (cy + cy') (k + k'))) : ORuns c R := by
  obtain ⟨m, c', cy', k', g, q⟩ := r
  exact ⟨m + 1, c', cy + cy', k + k', GRun.step h g, q⟩

/-- Straight code of the opening image. -/
theorem oruns_straight {ops : List Instr} {st : MachineState} {a : AS} {ans : Ans} {cs : Coins} {k : Nat}
    {R : GC → Nat → Nat → Prop} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hv : OValid a ops)
    (hS : ops.all OStraight = true) (hc : OCodeAt k ops) (hk : k + ops.length ≤ 5012)
    (f : ∀ st', Sim st' (orun a ops) → st'.pc.toNat = 4096 + 4 * (k + ops.length) →
      R ⟨st', ans, cs⟩ (ocost ops) 0) :
    ORuns ⟨st, ans, cs⟩ R := by
  obtain ⟨st', g, hs', hpc'⟩ := orun_abs ops st a ans cs k hs hv hS hc hk hpc
  exact ⟨_, _, _, _, g, f st' hs' hpc'⟩

/-- Straight code followed by more of the run. -/
theorem oruns_straight_then {ops : List Instr} {st : MachineState} {a : AS} {ans : Ans} {cs : Coins} {k : Nat}
    {R : GC → Nat → Nat → Prop} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hv : OValid a ops)
    (hS : ops.all OStraight = true) (hc : OCodeAt k ops) (hk : k + ops.length ≤ 5012)
    (f : ∀ st', Sim st' (orun a ops) → st'.pc.toNat = 4096 + 4 * (k + ops.length) →
      ORuns ⟨st', ans, cs⟩ (fun c' cy k' => R c' (ocost ops + cy) k')) :
    ORuns ⟨st, ans, cs⟩ R := by
  obtain ⟨st', g, hs', hpc'⟩ := orun_abs ops st a ans cs k hs hv hS hc hk hpc
  obtain ⟨m, c', cy, k', g', q⟩ := f st' hs' hpc'
  exact ⟨_, c', ocost ops + cy, 0 + k', g.trans g', by rwa [Nat.zero_add]⟩

/-- A step without a call, followed by more of the run. -/
theorem ORuns.step0 {c c₁ : GC} {cy : Nat} {R : GC → Nat → Nat → Prop} (h : gstep oimg c = some (c₁, cy, 0))
    (r : ORuns c₁ (fun c' cy' k' => R c' (cy + cy') k')) : ORuns c R := by
  obtain ⟨m, c', cy', k', g, q⟩ := r
  exact ⟨m + 1, c', cy + cy', 0 + k', GRun.step h g, by rwa [Nat.zero_add]⟩

/-! ### Steps are charged at least one cycle -/

theorem instructionCycles_pos (i : Instruction) : 1 ≤ instructionCycles i := by
  unfold instructionCycles; split <;> decide

theorem oracleCycles_pos (q : PublicSpec.Domain) : 1 ≤ oracleCycles q := by
  cases q <;> simp [oracleCycles, COMPRESSION_CYCLES, PERMUTATION_CYCLES]

theorem gstep_ord_none {img : Image} {c : GC} {ins : Instruction}
    (hf : fetch img c.st = some ins) (hE : ins ≠ .base .ECALL) (ho : ordinaryStep c.st ins = none) :
    gstep img c = none := by
  unfold gstep
  rw [hf]
  split
  · rfl
  · rename_i heq; exact absurd (Option.some.inj heq) hE
  · rename_i j _ heq; cases Option.some.inj heq; rw [ho]; rfl

theorem gstep_cost_pos {img : Image} {c c' : GC} {cy k : Nat} (h : gstep img c = some (c', cy, k)) : 1 ≤ cy := by
  rcases hf : fetch img c.st with _ | i
  · simp [gstep, hf] at h
  · by_cases hE : i = .base .ECALL
    · subst hE
      by_cases h5 : c.st.getReg .x5 = 0
      · rcases hq : oracleInput c.st with _ | q
        · simp [gstep, hf, hq] at h
        · simp only [gstep, hf, eq_true h5, ite_true, hq, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2.1]; exact oracleCycles_pos q
      · simp [gstep, hf] at h; exact absurd h.1 h5
    · rcases ho : ordinaryStep c.st i with _ | nx
      · rw [gstep_ord_none hf hE ho] at h; exact absurd h (by simp)
      · rw [gstep_ord hf hE ho] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2.1]; exact instructionCycles_pos i

theorem GRun.steps_le {img : Image} {m : Nat} {c c' : GC} {cy k : Nat} (h : GRun img m c c' cy k) : m ≤ cy := by
  induction h with
  | refl => exact le_refl 0
  | step hs _ ih => have := gstep_cost_pos hs; omega

/-! ### Single steps -/

theorem fetch_oat {st : MachineState} {k : Nat} {i : Instr} (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5012)
    (hi : oprog.getD k .ECALL = i) : fetch oimg st = some (.base i) := by
  rw [← hi]; exact fetch_open st k hk hpc

theorem gstep_beq {st : MachineState} {a : AS} {ans : Ans} {cs : Coins} {k : Nat} {r1 r2 : Reg} {off : BitVec 13}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5012) (hi : oprog.getD k .ECALL = .BEQ r1 r2 off) :
    gstep oimg ⟨st, ans, cs⟩ =
      some (⟨st.setPC (if a.get r1 == a.get r2 then st.pc + signExtend13 off else st.pc + 4), ans, cs⟩, 1, 0) := by
  have e : ordinaryStep st (.base (.BEQ r1 r2 off)) =
      some (st.setPC (if a.get r1 == a.get r2 then st.pc + signExtend13 off else st.pc + 4)) := by
    show (if memoryArgumentsValid st (.BEQ r1 r2 off) then some (execInstrBr st (.BEQ r1 r2 off)) else none) = _
    rw [show memoryArgumentsValid st (.BEQ r1 r2 off) = true from rfl]
    simp only [↓reduceIte, execInstrBr, hs.1]
    split <;> rfl
  exact gstep_ord (c := ⟨st, ans, cs⟩) (fetch_oat hpc hk hi) (by simp) e

theorem gstep_bne {st : MachineState} {a : AS} {ans : Ans} {cs : Coins} {k : Nat} {r1 r2 : Reg} {off : BitVec 13}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5012) (hi : oprog.getD k .ECALL = .BNE r1 r2 off) :
    gstep oimg ⟨st, ans, cs⟩ =
      some (⟨st.setPC (if a.get r1 != a.get r2 then st.pc + signExtend13 off else st.pc + 4), ans, cs⟩, 1, 0) := by
  have e : ordinaryStep st (.base (.BNE r1 r2 off)) =
      some (st.setPC (if a.get r1 != a.get r2 then st.pc + signExtend13 off else st.pc + 4)) := by
    show (if memoryArgumentsValid st (.BNE r1 r2 off) then some (execInstrBr st (.BNE r1 r2 off)) else none) = _
    rw [show memoryArgumentsValid st (.BNE r1 r2 off) = true from rfl]
    simp only [↓reduceIte, execInstrBr, hs.1]
    split <;> rfl
  exact gstep_ord (c := ⟨st, ans, cs⟩) (fetch_oat hpc hk hi) (by simp) e

theorem gstep_bltu {st : MachineState} {a : AS} {ans : Ans} {cs : Coins} {k : Nat} {r1 r2 : Reg} {off : BitVec 13}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5012) (hi : oprog.getD k .ECALL = .BLTU r1 r2 off) :
    gstep oimg ⟨st, ans, cs⟩ =
      some (⟨st.setPC (if BitVec.ult (a.get r1) (a.get r2) then st.pc + signExtend13 off else st.pc + 4), ans, cs⟩,
        1, 0) := by
  have e : ordinaryStep st (.base (.BLTU r1 r2 off)) =
      some (st.setPC (if BitVec.ult (a.get r1) (a.get r2) then st.pc + signExtend13 off else st.pc + 4)) := by
    show (if memoryArgumentsValid st (.BLTU r1 r2 off) then some (execInstrBr st (.BLTU r1 r2 off)) else none) = _
    rw [show memoryArgumentsValid st (.BLTU r1 r2 off) = true from rfl]
    simp only [↓reduceIte, execInstrBr, hs.1]
    split <;> rfl
  exact gstep_ord (c := ⟨st, ans, cs⟩) (fetch_oat hpc hk hi) (by simp) e

theorem gstep_jal {st : MachineState} {ans : Ans} {cs : Coins} {k : Nat} {off : BitVec 21}
    (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5012) (hi : oprog.getD k .ECALL = .JAL .x0 off) :
    gstep oimg ⟨st, ans, cs⟩ = some (⟨st.setPC (st.pc + signExtend21 off), ans, cs⟩, 1, 0) := by
  have e : ordinaryStep st (.base (.JAL .x0 off)) = some (st.setPC (st.pc + signExtend21 off)) := by
    show (if memoryArgumentsValid st (.JAL .x0 off) then some (execInstrBr st (.JAL .x0 off)) else none) = _
    rw [show memoryArgumentsValid st (.JAL .x0 off) = true from rfl]
    rfl
  exact gstep_ord (c := ⟨st, ans, cs⟩) (fetch_oat hpc hk hi) (by simp) e

/-! ### Program-counter arithmetic -/

theorem opc_next {p : Word} {k : Nat} (h : p.toNat = 4096 + 4 * k) (hk : k < 5012) :
    (p + 4).toNat = 4096 + 4 * (k + 1) := pc_next' h hk

theorem opc_fwd {p x : Word} {k d : Nat} (h : p.toNat = 4096 + 4 * k) (hx : x.toNat = 4 * d)
    (hb : k + d < 5012) : (p + x).toNat = 4096 + 4 * (k + d) := by
  rw [BitVec.toNat_add, h, hx]
  show (4096 + 4 * k + 4 * d) % 18446744073709551616 = _
  omega

theorem opc_back {p x : Word} {k d : Nat} (h : p.toNat = 4096 + 4 * k)
    (hx : x.toNat = 18446744073709551616 - 4 * d) (hd : d ≤ k) (hk : k < 5012) :
    (p + x).toNat = 4096 + 4 * (k - d) := by
  rw [BitVec.toNat_add, h, hx]
  show (4096 + 4 * k + (18446744073709551616 - 4 * d)) % 18446744073709551616 = _
  omega

/-! ### The inverse-permutation call -/

theorem oracle_input_inv (state : MachineState) (src dst : Nat)
    (srcBound : src + 25 ≤ 2 ^ 33) (dstBound : dst + 25 ≤ 2 ^ 33)
    (input : state.getReg .x10 = wordAddress src) (output : state.getReg .x12 = wordAddress dst)
    (size : state.getReg .x11 = 200) (primitive : state.getReg .x13 = 2) :
    oracleInput state = some (.inr (.inr (packBuffer (window (memoryView state) src)))) := by
  have srcValue := word_address_value (word := src) (by omega)
  have dstValue := word_address_value (word := dst) (by omega)
  have fitsSrc : 8 * src + 200 ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
  have fitsDst : 8 * dst + 200 ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
  have kind : (state.getReg .x13).toNat = 2 := by rw [primitive]; rfl
  unfold oracleInput
  dsimp only
  rw [kind]
  simp [input, output, size, srcValue, dstValue, rangeValid,
    fitsSrc, fitsDst, PERMUTATION_WIDTH, read_permutation_window]

/-- The query of the record loop's call. -/
def invQ (m : Memory) (src : Nat) : PublicSpec.Domain := .inr (.inr (packBuffer (window m src)))

/-- **The record loop's `ECALL`**: an inverse-permutation query on the 25 words at `src`, its
answer (the stream's next entry, whatever it is) written as 25 words at `dst`. -/
theorem gstep_inv {st : MachineState} {a : AS} {ans : Ans} {cs : Coins} {k src dst : Nat}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5012) (hi : oprog.getD k .ECALL = .ECALL)
    (h5 : a.get .x5 = 0) (h10 : a.get .x10 = wordAddress src) (h11 : a.get .x11 = 200)
    (h12 : a.get .x12 = wordAddress dst) (h13 : a.get .x13 = 2) (bs : src + 25 ≤ 2 ^ 33) (bd : dst + 25 ≤ 2 ^ 33) :
    ∃ st', gstep oimg ⟨st, ans, cs⟩ = some (⟨st', fun j => ans (j + 1), cs⟩, 30, 1) ∧
      Sim st' ⟨a.r, writeWindow a.m dst (replyWords (BitVec.ofNat 1600 (ans 0 (invQ a.m src))))⟩ ∧
      st'.pc.toNat = 4096 + 4 * (k + 1) := by
  have hq := oracle_input_inv st src dst bs bd ((hs.1 _).trans h10) ((hs.1 _).trans h12)
    ((hs.1 _).trans h11) ((hs.1 _).trans h13)
  rw [window_congr hs.2 bs] at hq
  have hf := fetch_oat hpc hk hi
  have h5' : st.getReg .x5 = 0 := (hs.1 _).trans h5
  have h12' := (hs.1 _).trans h12
  refine ⟨writeBits st (wordAddress dst) (BitVec.ofNat 1600 (ans 0 (invQ a.m src))), ?_, ⟨fun r => ?_, fun w hw => ?_⟩, ?_⟩
  · simp only [gstep, hf, eq_true h5', ite_true, hq, h12']
    rfl
  · rw [CommitGolfCandidate.writeBits_register]; exact hs.1 r
  · refine (permutation_write_memory st dst w _ bd hw).trans ?_
    show _ = writeWindow a.m dst (replyWords (BitVec.ofNat 1600 (ans 0 (invQ a.m src)))) w
    unfold writeWindow
    split
    · rfl
    · exact hs.2 w hw
  · rw [writeBits_pc]; exact opc_next hpc hk

/-! ### Halting -/

/-- A run ending at the halting `ECALL` of the opening image is the stream run with the run's
charges plus one cycle for the halt; it draws no coin. -/
theorem gexec_of_run {c c' : GC} {m cy k : Nat} (h : GRun oimg m c c' cy k) (n : Nat) (b : Bool)
    (hf : fetch oimg c'.st = some (.base .ECALL)) (h1 : c'.st.getReg .x5 = 1) :
    gexec oimg c.ans c.cs (m + (n + 1)) c.st b =
      ((⟨if c'.st.getReg .x10 = 0 then .success else .failure, c'.st, 1, 0⟩ : Execution).charge cy k, false) := by
  rw [gexec_run h, gexec_halt n b hf h1]

end CommitGolfCandidate.C8
