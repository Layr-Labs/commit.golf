import CommitGolfCandidate.C20A.Mask
import CommitGolfCandidate.C20A.Prefix

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! For each of the 63 postorder calls, labels (r,j) denote heap address
r*(262144+g)+j. This checks the overwrite schedule, including aliases. -/
attribute [local irreducible] rd put
abbrev Cells := Nat → Option (Nat × Nat)
def factor (h : Nat) := 2^(6-h)
def labelAt (g r j : Nat) := r*(262144+g)+j
def next (c : Cells) (r : Row) : Cells :=
  fun i => if r.d=i then some (factor r.h,r.j) else c i
def valid (c : Cells) (r : Row) : Bool :=
  decide (1 ≤ r.h ∧ r.h ≤ 6 ∧ r.d < 18 ∧ r.j < factor r.h ∧
    (r.h ≠ 1 → r.k < 17 ∧ c r.k = some (2*factor r.h,2*r.j) ∧
      c (r.k+1) = some (2*factor r.h,2*r.j+1)))

def schedule (ρ : Nat) : List Row → Cells → Bool
  | [],c => decide (c ρ = some (1,0) ∧
      c 8 = some (4,if ρ=17 then 2 else 0) ∧ c 9 = some (4,if ρ=17 then 3 else 1) ∧
      c (if ρ=17 then 16 else 1) = some (2,if ρ=17 then 0 else 1))
  | r::rs,c => valid c r && schedule ρ rs (next c r)

theorem verifiedSchedule : schedule 0 rows (fun _ => none) = true := by decide +kernel
theorem verifiedScheduleE : schedule 17 rowsE (fun _ => none) = true := by decide +kernel

/-- Scratch cells of group `g`: an odd group grows upward from its root, an even group
ends at its root (cell 17), so both roots are adjacent in the middle of the block hole. -/
def rootIx (g : Nat) := if g%2=0 then 17 else 0
def dig (g j : Nat) := blockAt (g/2) + 78848*(g%2) + 176 + 416*j
theorem rootCell (g : Nat) : cell g (rootIx g) = nodeAt (262144+g) := by
  rw [nodeSix]; unfold cell cellBase rootIx; split <;> omega
def Labels (g : Nat) (tree : Tree) (m : Mem) (c : Cells) :=
  ∀ i r j, c i = some (r,j) → rd m (cell g i) 256 = tree (labelAt g r j)
def Pairs (g : Nat) (tree : Tree) (m : Mem) :=
  ∀ j, j < 32 → rd m (dig g j) 256 = tree (2*labelAt g 32 j) ∧
    rd m (dig g j+32) 256 = tree (2*labelAt g 32 j+1)

structure Bottom (b : Ctx) (msg : MessageAt) (tree : Tree) : Prop where
  leaf : ∀ i, i < 16777216 →
    tree (16777216+i) = leafVal b (msg i) i
  full : ∀ n, 8388608 ≤ n → n < 16777216 → tree n = pairHash b tree n
  low : ∀ n, 524288 ≤ n → n < 8388608 → tree n = keepLow 240 (pairHash b tree n)
  six : ∀ n, 262144 ≤ n → n < 524288 → tree n = keepLow 238 (pairHash b tree n)

theorem fromPairs {b : Ctx} {msg : MessageAt} {tree : Tree} (law : Bottom b msg tree)
    {m : Mem} {g : Nat} (bound : g < 262144)
    (h : ∀ i, i < 64*g+64 → Saved b msg m i) : Pairs g tree m := by
  intro j hj
  obtain ⟨er,es⟩ := h (64*g+2*j) (by omega)
  obtain ⟨or,os⟩ := h (64*g+2*j+1) (by omega)
  unfold labelAt
  rw [show 2*(32*(262144+g)+j)=16777216+(64*g+2*j) by omega,
      show 16777216+(64*g+2*j)+1=16777216+(64*g+2*j+1) by omega,
      law.leaf _ (by omega),law.leaf _ (by omega)]
  unfold leafVal
  rw [if_pos (by omega), if_neg (by omega)]
  constructor
  · refine splitAt (w := 64) (l := 192) _ (dig g j) (dig g j + 24) _ _ (by omega) ?_ ?_
    · rw [show dig g j + 24 = savedAt (64*g+2*j) by unfold dig savedAt blockAt;omega];exact es
    · rw [show dig g j = outAt (64*g+2*j)+176 by unfold dig outAt blockAt;omega]
      exact part er 176 (by decide)
  · refine splitAt (w := 192) (l := 64) _ (dig g j + 32) (dig g j + 32 + 8) _ _ (by omega) ?_ ?_
    · rw [show dig g j + 32 + 8 = outAt (64*g+2*j+1)+0 by unfold dig outAt blockAt;omega]
      exact part or 0 (by decide)
    · rw [show dig g j + 32 = savedAt (64*g+2*j+1) by unfold dig savedAt blockAt;omega];exact os

theorem cellAddrO {t i : Nat} (ht : t ≤ 4095) (hi : i ≤ 31)
    (k j : Nat) (hk : k < 18) (hj : j ≤ 32) :
    (cellFO (32*k+j)).val t i = cell (64*t+2*i+1) k + j := by
  simp only [cellFO,F.val,F.raw,modulus,cell,cellBase,blockAt];omega
theorem cellAddrE {t i : Nat} (ht : t ≤ 4095) (hi : i ≤ 31)
    (k j : Nat) (hk : k < 18) (hj : j ≤ 32) :
    (cellFE (32*k+j)).val t i = cell (64*t+2*i) k + j := by
  simp only [cellFE,F.val,F.raw,modulus,cell,cellBase,blockAt];omega
theorem digAddrO {t i : Nat} (ht : t ≤ 4095) (hi : i ≤ 31)
    (j : Nat) (hj : j < 32) : (evenFO j).val t i = dig (64*t+2*i+1) j := by
  simp only [evenFO,F.val,F.raw,modulus,dig,blockAt];omega
theorem digAddrE {t i : Nat} (ht : t ≤ 4095) (hi : i ≤ 31)
    (j : Nat) (hj : j < 32) : (evenFE j).val t i = dig (64*t+2*i) j := by
  simp only [evenFE,F.val,F.raw,modulus,dig,blockAt];omega

/-- The address forms of one group's code, read at loop indices `(t,i)`, name group `g`. -/
structure Addr (cf ef : Nat → F) (t i g : Nat) : Prop where
  cell : ∀ k j, k < 18 → j ≤ 32 → (cf (32*k+j)).val t i = cell g k + j
  dig : ∀ j, j < 32 → (ef j).val t i = dig g j

theorem addrO {t i : Nat} (ht : t ≤ 4095) (hi : i ≤ 31) : Addr cellFO evenFO t i (64*t+2*i+1) :=
  ⟨fun k j hk hj => cellAddrO ht hi k j hk hj, fun j hj => digAddrO ht hi j hj⟩
theorem addrE {t i : Nat} (ht : t ≤ 4095) (hi : i ≤ 31) : Addr cellFE evenFE t i (64*t+2*i) :=
  ⟨fun k j hk hj => cellAddrE ht hi k j hk hj, fun j hj => digAddrE ht hi j hj⟩

/-- A group's 576 scratch bytes lie strictly inside its block's hole. -/
theorem cellIn (g : Nat) :
    blockAt (g/2) + 45488 ≤ cellBase g ∧ cellBase g + 576 ≤ blockAt (g/2) + 46640 := by
  unfold cellBase; omega

def src (g : Nat) (r : Row) := if r.h=1 then dig g r.j else cell g r.k

theorem rowHash {g : Nat} {tree : Tree} {m : Mem} {c : Cells} {r : Row}
    (b : Ctx) (ok : valid c r = true) (p : Pairs g tree m) (l : Labels g tree m c) :
    b.o.compression (rd m (src g r) 512) = pairHash b tree (labelAt g (factor r.h) r.j) := by
  apply softHash
  · unfold src;split
    · rename_i e;rw [e];exact (p _ (by simpa [e,factor] using (of_decide_eq_true ok).2.2.2.1)).1
    · rename_i e;have h := (of_decide_eq_true ok).2.2.2.2 e
      rw [l _ _ _ h.2.1];unfold labelAt;rw [Nat.mul_assoc,Nat.mul_add 2 _ r.j]
  · unfold src;split
    · rename_i e;rw [e];exact (p _ (by simpa [e,factor] using (of_decide_eq_true ok).2.2.2.1)).2
    · rename_i e;have h := (of_decide_eq_true ok).2.2.2.2 e
      rw [show cell g r.k+32=cell g (r.k+1) by unfold cell;omega,l _ _ _ h.2.2]
      unfold labelAt;rw [Nat.mul_assoc,Nat.mul_add 2 _ r.j];congr 1

theorem rowRange {h j g : Nat} (hg : g < 262144)
    (lo : 1 ≤ h) (hi : h ≤ 6) (hj : j < factor h) :
    let n := labelAt g (factor h) j
    if h = 1 then 8388608 ≤ n ∧ n < 16777216 else if h = 6 then 262144 ≤ n ∧ n < 524288
      else 524288 ≤ n ∧ n < 8388608 := by
  have : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [labelAt,factor] at * <;> omega

end C20A
