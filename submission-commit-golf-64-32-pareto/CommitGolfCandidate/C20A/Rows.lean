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

def schedule : List Row → Cells → Bool
  | [],c => decide (c 0 = some (1,0))
  | r::rs,c => valid c r && schedule rs (next c r)

theorem verifiedSchedule : schedule rows (fun _ => none) = true := by decide +kernel

def cell (g i : Nat) := nodeAt (262144+g) + 32*i
def dig (g j : Nat) := 9126805680 + 13312*g + 416*j
def Labels (g : Nat) (tree : Tree) (m : Mem) (c : Cells) :=
  ∀ i r j, c i = some (r,j) → rd m (cell g i) 256 = tree (labelAt g r j)
def Pairs (g : Nat) (tree : Tree) (m : Mem) :=
  ∀ j, j < 32 → rd m (dig g j) 256 = tree (2*labelAt g 32 j) ∧
    rd m (dig g j+32) 256 = tree (2*labelAt g 32 j+1)

structure Bottom (b : Ctx) (msg : MessageAt) (tree : Tree) : Prop where
  leaf : ∀ i, i < 16777216 → tree (16777216+i) = leafVal b (msg i) i
  branch : ∀ n, 262144 ≤ n → n < 16777216 → tree n = pairHash b tree n

theorem fromPairs {b : Ctx} {msg : MessageAt} {tree : Tree} (law : Bottom b msg tree)
    {m : Mem} {g : Nat} (bound : g < 262144)
    (h : ∀ i, i < 64*g+64 → Saved b msg m i) : Pairs g tree m := by
  intro j hj
  have even := h (64*g+2*j) (by omega)
  have odd := h (64*g+2*j+1) (by omega)
  unfold labelAt
  rw [show 2*(32*(262144+g)+j)=16777216+(64*g+2*j) by omega,
      show 16777216+(64*g+2*j)+1=16777216+(64*g+2*j+1) by omega,
      law.leaf _ (by omega),law.leaf _ (by omega)]
  unfold leafVal
  rw [if_pos (show (64*g+2*j)%2=0 by omega), if_neg (show ¬ (64*g+2*j+1)%2=0 by omega)]
  constructor
  · have lo := part (l := 192) even.1 176 (by decide)
    rw [show outAt (64*g+2*j)+176 = dig g j by unfold dig outAt;omega] at lo
    exact splitAt m (dig g j) (foldAt (64*g+2*j)) _ _ (by unfold dig foldAt;omega) even.2 lo
  · have hi' := part (l := 192) odd.1 0 (by decide)
    rw [show outAt (64*g+2*j+1)+0 = outAt (64*g+2*j+1) by omega] at hi'
    have lo := odd.2
    rw [show foldAt (64*g+2*j+1) = dig g j+32 by unfold dig foldAt;omega] at lo
    exact splitAt m (dig g j+32) (outAt (64*g+2*j+1)) _ _ (by unfold dig outAt;omega) hi' lo

theorem cellAddr {t i : Nat} (ht : t ≤ 4095) (hi : i ≤ 63)
    (k j : Nat) (hk : k < 18) (hj : j ≤ 32) :
    (cellF (32*k+j)).val t i = cell (64*t+i) k + j := by
  simp only [cellF,F.val,F.raw,modulus,cell,nodeAt];omega
theorem digAddr {t i : Nat} (ht : t ≤ 4095) (hi : i ≤ 63)
    (j : Nat) (hj : j < 32) : (evenF j).val t i = dig (64*t+i) j := by
  simp only [evenF,F.val,F.raw,modulus,dig];omega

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
    262144 ≤ n ∧ n < 16777216 := by
  have : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [labelAt,factor] at * <;> omega

end C20A
