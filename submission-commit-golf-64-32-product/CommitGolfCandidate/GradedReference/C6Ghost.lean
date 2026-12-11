import CommitGolfCandidate.GradedReference.C6Table
import CommitGolfCandidate.GradedReference.C6Bytes
import CommitGolfCandidate.GradedReference.C5Budget

/-! # C6: ghost facts and the call potential on the table region (words 4879–5829)

Regions (the `region` field of a table entry):

| id | words | ghost facts | potential |
|----|-------|-------------|-----------|
| 1 | 4879 | `s2 = k`, `8 ∣ t1` | `90k + Cap` |
| 2 | 4880–4913 | `s2 = k`, `8 ∣ gp` | `90k + Cap` |
| 3 | 4914 | `s2 = k`, `8 ∣ gp`, `a5 = 8k` | `90k + Cap` |
| 4 | 4915 | `8 ∣ gp`, `a5 = IDX + 8k` | `90k + Cap` |
| 5 | 4916–5747 (record loop body) | `8 ∣ gp`, `a5 = IDX + 8k`, `a4 = IDX + 8j`, `j < k` | `90(k-1-j) + Cap + w` |
| 6 | 5748 | as 5 with `j ≤ k` | `90(k-j) + Cap` |
| 7 | 5749 | as 5 | `90(k-j) + Cap` |
| 8 | 5750–5753, 5789–5794 | `8 ∣ gp` | `Cap` |
| 9 | 5754–5787 (frontier records) | `8 ∣ gp`, `8 ∣ t1`, `512 ≤ t1 < gp` | `Cap` |
| 10 | 5788 | `8 ∣ gp`, `8 ∣ t1`, `512 ≤ t1 ≤ gp` | `Cap` |
| 11 | 5795 (cap loop head) | `t1 = t2 ∈ [1,255]` | `#marks[1,t2]` |
| 12 | 5796 | as 11, `t3 = M[t2]` | `#marks[1,t2]` |
| 13 | 5797–5801 (to the call) | as 11, `M[t2] ≠ 0` | `#marks[1,t2]` |
| 14 | 5802–5805 (after the call) | as 11 | `#marks[1,t2-1]` |
| 15 | 5806 | `t1 + 1 = t2 ∈ [1,255]` | `#marks[1,t2-1]` |
| 16 | 5807 | `t1 = t2 ≤ 254` | `#marks[1,t2]` |
| 0 | exits | — | `0` |

In regions 1–16 also `Cap ≤ 8k` and `1 ≤ k`, where `Cap = #marks[1,255]` counts the nonzero mark
bytes `1 … 255`. The potential falls by exactly one at the cap loop's call (word 5801: pre-call
regions 11–13 count `[1,t2]`, post-call regions 14–15 count `[1,t2-1]`, and `M[t2] ≠ 0` there), and
by the table weight at each record-loop call. -/

namespace GradedParent.C6
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

set_option autoImplicit false

/-- `layout.indices` of the C4 submission. -/
def IDX : Nat := 8187289632

abbrev reg (st : MachineState) (r : Reg) : Nat := (st.getReg r).toNat

def capCnt (st : MachineState) (t : Nat) : Nat := ((Finset.Icc 1 t).filter (fun m => mb st m ≠ 0)).card

def Cap (st : MachineState) : Nat := capCnt st 255

/-- The record-loop position counter, read from `a4`. -/
def jOf (st : MachineState) : Nat := (reg st .x14 - IDX) / 8

def ghost (K : Nat) : Nat → MachineState → Prop
  | 1, st => reg st .x18 = K ∧ reg st .x6 % 8 = 0
  | 2, st => reg st .x18 = K ∧ reg st .x3 % 8 = 0
  | 3, st => reg st .x18 = K ∧ reg st .x3 % 8 = 0 ∧ reg st .x15 = 8 * K
  | 4, st => reg st .x3 % 8 = 0 ∧ reg st .x15 = IDX + 8 * K
  | 5, st => reg st .x3 % 8 = 0 ∧ reg st .x15 = IDX + 8 * K ∧ ∃ j, j < K ∧ reg st .x14 = IDX + 8 * j
  | 6, st => reg st .x3 % 8 = 0 ∧ reg st .x15 = IDX + 8 * K ∧ ∃ j, j ≤ K ∧ reg st .x14 = IDX + 8 * j
  | 7, st => reg st .x3 % 8 = 0 ∧ reg st .x15 = IDX + 8 * K ∧ ∃ j, j < K ∧ reg st .x14 = IDX + 8 * j
  | 8, st => reg st .x3 % 8 = 0
  | 9, st => reg st .x3 % 8 = 0 ∧ reg st .x6 % 8 = 0 ∧ 512 ≤ reg st .x6 ∧ reg st .x6 < reg st .x3
  | 10, st => reg st .x3 % 8 = 0 ∧ reg st .x6 % 8 = 0 ∧ 512 ≤ reg st .x6 ∧ reg st .x6 ≤ reg st .x3
  | 11, st => reg st .x6 = reg st .x7 ∧ 1 ≤ reg st .x7 ∧ reg st .x7 ≤ 255
  | 12, st => (reg st .x6 = reg st .x7 ∧ 1 ≤ reg st .x7 ∧ reg st .x7 ≤ 255) ∧
      reg st .x28 = (mb st (reg st .x7)).toNat
  | 13, st => (reg st .x6 = reg st .x7 ∧ 1 ≤ reg st .x7 ∧ reg st .x7 ≤ 255) ∧ mb st (reg st .x7) ≠ 0
  | 14, st => reg st .x6 = reg st .x7 ∧ 1 ≤ reg st .x7 ∧ reg st .x7 ≤ 255
  | 15, st => reg st .x6 + 1 = reg st .x7 ∧ 1 ≤ reg st .x7 ∧ reg st .x7 ≤ 255
  | 16, st => reg st .x6 = reg st .x7 ∧ reg st .x7 ≤ 254
  | _, _ => True

def pot (K : Nat) : Nat → Nat → MachineState → Nat
  | 1, _, st => 90 * K + Cap st
  | 2, _, st => 90 * K + Cap st
  | 3, _, st => 90 * K + Cap st
  | 4, _, st => 90 * K + Cap st
  | 5, w, st => 90 * (K - 1 - jOf st) + Cap st + w
  | 6, _, st => 90 * (K - jOf st) + Cap st
  | 7, _, st => 90 * (K - jOf st) + Cap st
  | 8, _, st => Cap st
  | 9, _, st => Cap st
  | 10, _, st => Cap st
  | 11, _, st => capCnt st (reg st .x7)
  | 12, _, st => capCnt st (reg st .x7)
  | 13, _, st => capCnt st (reg st .x7)
  | 14, _, st => capCnt st (reg st .x7 - 1)
  | 15, _, st => capCnt st (reg st .x7 - 1)
  | 16, _, st => capCnt st (reg st .x7)
  | _, _, _ => 0

/-- The invariant at a table entry. -/
def AInv (K : Nat) (e : Entry) (st : MachineState) : Prop :=
  Holds e.st st ∧ G2 st ∧ (e.region ≠ 0 → Cap st ≤ 8 * K ∧ 1 ≤ K ∧ ghost K e.region st)

/-! ### Frames -/

theorem mb_frame {st nxt : MachineState} (f : LowFrame st nxt) {m : Nat} (hm : m < 2560) :
    mb nxt m = mb st m := by
  unfold mb MachineState.getByte MachineState.getMem
  rw [align_ofNat (by omega), f _ (by rw [BitVec.toNat_ofNat]; omega)]

theorem capCnt_frame {st nxt : MachineState} (f : LowFrame st nxt) {t : Nat} (ht : t < 2560) :
    capCnt nxt t = capCnt st t := by
  unfold capCnt
  congr 1
  apply Finset.filter_congr
  intro m hm
  rw [Finset.mem_Icc] at hm
  rw [mb_frame f (by omega)]

theorem Cap_frame {st nxt : MachineState} (f : LowFrame st nxt) : Cap nxt = Cap st :=
  capCnt_frame f (by norm_num)

theorem regEq {rg : Nat} {st nxt : MachineState}
    (regs : ∀ r : Reg, r.toNat ∈ foot rg → nxt.getReg r = st.getReg r) (r : Reg) (h : r.toNat ∈ foot rg) :
    reg nxt r = reg st r := by
  show (nxt.getReg r).toNat = (st.getReg r).toNat
  rw [regs r h]

set_option maxRecDepth 4096 in
theorem tab_regions : ∀ e ∈ Data.tab, e.region ≤ 16 := by decide +kernel

theorem ghost_frame (K : Nat) {rg : Nat} (hrg : rg ≤ 16) {st nxt : MachineState}
    (regs : ∀ r : Reg, r.toNat ∈ foot rg → nxt.getReg r = st.getReg r) (f : LowFrame st nxt)
    (h : ghost K rg st) : ghost K rg nxt := by
  interval_cases rg <;> simp only [ghost] at h ⊢
  · rw [regEq regs .x18 (by decide), regEq regs .x6 (by decide)]; exact h
  · rw [regEq regs .x18 (by decide), regEq regs .x3 (by decide)]; exact h
  · rw [regEq regs .x18 (by decide), regEq regs .x3 (by decide), regEq regs .x15 (by decide)]; exact h
  · rw [regEq regs .x3 (by decide), regEq regs .x15 (by decide)]; exact h
  · rw [regEq regs .x3 (by decide), regEq regs .x15 (by decide), regEq regs .x14 (by decide)]; exact h
  · rw [regEq regs .x3 (by decide), regEq regs .x15 (by decide), regEq regs .x14 (by decide)]; exact h
  · rw [regEq regs .x3 (by decide), regEq regs .x15 (by decide), regEq regs .x14 (by decide)]; exact h
  · rw [regEq regs .x3 (by decide)]; exact h
  · rw [regEq regs .x3 (by decide), regEq regs .x6 (by decide)]; exact h
  · rw [regEq regs .x3 (by decide), regEq regs .x6 (by decide)]; exact h
  · rw [regEq regs .x6 (by decide), regEq regs .x7 (by decide)]; exact h
  · rw [regEq regs .x6 (by decide), regEq regs .x7 (by decide), regEq regs .x28 (by decide),
      mb_frame f (by omega)]; exact h
  · rw [regEq regs .x6 (by decide), regEq regs .x7 (by decide), mb_frame f (by omega)]; exact h
  · rw [regEq regs .x6 (by decide), regEq regs .x7 (by decide)]; exact h
  · rw [regEq regs .x6 (by decide), regEq regs .x7 (by decide)]; exact h
  · rw [regEq regs .x6 (by decide), regEq regs .x7 (by decide)]; exact h

theorem pot_frame (K : Nat) {rg : Nat} (hrg : rg ≤ 16) {w w' : Nat} (hw : w' ≤ w) {st nxt : MachineState}
    (regs : ∀ r : Reg, r.toNat ∈ foot rg → nxt.getReg r = st.getReg r) (f : LowFrame st nxt)
    (h : ghost K rg st) : pot K rg w' nxt ≤ pot K rg w st := by
  interval_cases rg
  · simp [pot]
  · simp only [pot]; rw [Cap_frame f]
  · simp only [pot]; rw [Cap_frame f]
  · simp only [pot]; rw [Cap_frame f]
  · simp only [pot]; rw [Cap_frame f]
  · simp only [pot, jOf]; rw [regEq regs .x14 (by decide), Cap_frame f]; omega
  · simp only [pot, jOf]; rw [regEq regs .x14 (by decide), Cap_frame f]
  · simp only [pot, jOf]; rw [regEq regs .x14 (by decide), Cap_frame f]
  · simp only [pot]; rw [Cap_frame f]
  · simp only [pot]; rw [Cap_frame f]
  · simp only [pot]; rw [Cap_frame f]
  all_goals
    simp only [ghost] at h
    simp only [pot]
    rw [regEq regs .x7 (by decide)]
  · rw [capCnt_frame f (t := reg st .x7) (by omega)]
  · rw [capCnt_frame f (t := reg st .x7) (by omega)]
  · rw [capCnt_frame f (t := reg st .x7) (by obtain ⟨⟨_, _, h3⟩, _⟩ := h; omega)]
  · rw [capCnt_frame f (t := reg st .x7 - 1) (by omega)]
  · rw [capCnt_frame f (t := reg st .x7 - 1) (by omega)]
  · rw [capCnt_frame f (t := reg st .x7) (by omega)]

end GradedParent.C6
