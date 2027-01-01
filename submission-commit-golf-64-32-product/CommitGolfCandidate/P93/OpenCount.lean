import CommitGolfCandidate.GradedReference.TwoPermutationTranscript
import CommitGolfCandidate.P93.OpenLedger

/-! Pure counting for the P93 generator G (worker OPEN). The emissions of G are sums, over the
loop structure of the generator (5 U blocks, their T blocks, their height-17 blocks), of functions
of the marks `capIsMarked gs n h` (heights 0 = nodes 512..1023, 1 = nodes 256..511, 2 = nodes 128..255).
`counts_of` turns them into `Counts93`. -/
namespace P93.Open
set_option autoImplicit false
open GradedTwoPermutation.Sampling

def bt (b : Bool) : Nat := if b then 1 else 0

/-- `sumR f a m = f a + .. + f (a+m-1)`. -/
def sumR (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => sumR f a m + f (a+m)

theorem sumR_add (f : Nat → Nat) (a m n : Nat) : sumR f a (m+n) = sumR f a m + sumR f (a+m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,sumR,sumR,ih,Nat.add_assoc a m n]; omega

theorem sumR_le {f g : Nat → Nat} (a m : Nat) (h : ∀ i, f i ≤ g i) : sumR f a m ≤ sumR g a m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih => simp only [sumR]; exact Nat.add_le_add ih (h _)

theorem sumR_plus (f g : Nat → Nat) (a m : Nat) :
    sumR (fun i => f i + g i) a m = sumR f a m + sumR g a m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumR,ih]; omega

theorem sumR_mul (f : Nat → Nat) (c a m : Nat) : sumR (fun i => c * f i) a m = c * sumR f a m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumR,ih,Nat.mul_add]

theorem sumR_congr {f g : Nat → Nat} (a m : Nat) (h : ∀ i, a ≤ i → i < a+m → f i = g i) :
    sumR f a m = sumR g a m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumR]
    rw [ih (fun i h1 h2 => h i h1 (by omega)),h (a+m) (by omega) (by omega)]

theorem sumR_const (c a m : Nat) : sumR (fun _ => c) a m = c * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumR,ih]; rw [Nat.mul_succ]

theorem sumR_zero (a m : Nat) : sumR (fun _ => 0) a m = 0 := by
  rw [sumR_const]; simp

theorem sumR_pair3 {f g g' h : Nat → Nat} (a m : Nat) (e : ∀ i, f i + (g i + g' i) = 1 + h i) :
    sumR f a m + (sumR g a m + sumR g' a m) = m + sumR h a m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumR]; have := e (a+m); omega

/-! ### Shape of the cap -/

def nC (j : Nat) : Nat := min 6 (128 - 6*j)
def nT (u : Nat) : Nat := min 5 (22 - 5*u)

/-- Double sums over the T blocks are single sums over the 128 height-17 nodes. -/
theorem sum_T (f : Nat → Nat) : sumR (fun j => sumR f (6*j) (nC j)) 0 22 = sumR f 0 128 := by
  have six : ∀ J, J ≤ 21 → sumR (fun j => sumR f (6*j) (nC j)) 0 J = sumR f 0 (6*J) := by
    intro J
    induction J with
    | zero => intro _; rfl
    | succ J ih =>
      intro hJ
      rw [sumR,ih (by omega),show nC (0+J) = 6 by unfold nC; omega,Nat.zero_add,
        show 6*(J+1) = 6*J+6 by omega,sumR_add,Nat.zero_add]
  rw [sumR,six 21 (by omega),show nC (0+21) = 2 by decide,show (128:Nat) = 6*21+2 by rfl,
    sumR_add f 0 (6*21) 2]

theorem sum_U (f : Nat → Nat) : sumR (fun u => sumR f (5*u) (nT u)) 0 5 = sumR f 0 22 := by
  rw [show (22:Nat) = 5+5+5+5+2 by rfl,sumR_add f 0 (5+5+5+5) 2,sumR_add f 0 (5+5+5) 5,
    sumR_add f 0 (5+5) 5,sumR_add f 0 5 5]
  norm_num [sumR,nT]
  try ring

/-! ### Marks -/

section
variable (gs : List Nat)

def cMk (c : Nat) : Bool := capIsMarked gs (128+c) 2
def tMk (j : Nat) : Bool := (List.range (nC j)).any (fun i => cMk gs (6*j+i))
def uMk (u : Nat) : Bool := (List.range (nT u)).any (fun i => tMk gs (5*u+i))

def cA (c : Nat) : Nat := bt (capIsMarked gs (256+2*c) 1)
def cB (c : Nat) : Nat := bt (capIsMarked gs (257+2*c) 1)
def cX (c i : Nat) : Nat := bt (capIsMarked gs (512+4*c+i) 0)

def neq (a b : Nat) : Nat := if a = b then 0 else 1

/-- Height-15/16 nodes emitted in the block of `128+c`. -/
def e230 (c : Nat) : Nat :=
  (if cA gs c = 1 then neq (cX gs c 0) (cX gs c 1) else 0) + neq (cA gs c) (cB gs c) +
  (if cB gs c = 1 then neq (cX gs c 2) (cX gs c 3) else 0)
def m16c (c : Nat) : Nat := cA gs c + cB gs c
def h15c (c : Nat) : Nat := cX gs c 0 + cX gs c 1 + cX gs c 2 + cX gs c 3
/-- The node `128+c` is emitted below a marked T. -/
def e238 (t : Bool) (c : Nat) : Nat := if t = true ∧ cMk gs c = false then 1 else 0

/-- Totals. -/
def N230 : Nat := sumR (e230 gs) 0 128
def M16 : Nat := sumR (m16c gs) 0 128
def H15 : Nat := sumR (h15c gs) 0 128
def A17 : Nat := sumR (fun c => bt (cMk gs c)) 0 128
def N238 : Nat := sumR (fun j => sumR (e238 gs (tMk gs j)) (6*j) (nC j)) 0 22
def NTm : Nat := sumR (fun j => bt (tMk gs j) * nC j) 0 22
def TM : Nat := sumR (fun j => bt (tMk gs j)) 0 22
def UM : Nat := sumR (fun u => bt (uMk gs u)) 0 5
def SU : Nat := sumR (fun u => bt (uMk gs u) * nT u) 0 5
def N256 : Nat := sumR (fun u => bt (!uMk gs u) +
  sumR (fun j => if uMk gs u = true ∧ tMk gs j = false then 1 else 0) (5*u) (nT u)) 0 5
end

theorem bt_le_one (b : Bool) : bt b ≤ 1 := by cases b <;> decide

theorem block_facts (gs : List Nat) (c : Nat) :
    m16c gs c ≤ h15c gs c ∧ h15c gs c ≤ 2*m16c gs c ∧ bt (cMk gs c) ≤ m16c gs c ∧
    m16c gs c ≤ 2*bt (cMk gs c) ∧ e230 gs c + h15c gs c = 2*bt (cMk gs c) + m16c gs c := by
  have hc : cMk gs c = (capIsMarked gs (256+2*c) 1 || capIsMarked gs (257+2*c) 1) := by
    unfold cMk
    rw [cap_marked_children,show 2*(128+c) = 256+2*c by omega,show 256+2*c+1 = 257+2*c by omega]
  have ha : capIsMarked gs (256+2*c) 1 =
      (capIsMarked gs (512+4*c+0) 0 || capIsMarked gs (512+4*c+1) 0) := by
    rw [cap_marked_children,show 2*(256+2*c) = 512+4*c+0 by omega,show 512+4*c+0+1 = 512+4*c+1 by omega]
  have hb : capIsMarked gs (257+2*c) 1 =
      (capIsMarked gs (512+4*c+2) 0 || capIsMarked gs (512+4*c+3) 0) := by
    rw [cap_marked_children,show 2*(257+2*c) = 512+4*c+2 by omega,show 512+4*c+2+1 = 512+4*c+3 by omega]
  unfold e230 m16c h15c cA cB cX
  rw [hc,ha,hb]
  cases capIsMarked gs (512+4*c+0) 0 <;> cases capIsMarked gs (512+4*c+1) 0 <;>
    cases capIsMarked gs (512+4*c+2) 0 <;> cases capIsMarked gs (512+4*c+3) 0 <;> decide

theorem any_range_false {n : Nat} {p : Nat → Bool} (h : (List.range n).any p = false) {i : Nat}
    (hi : i < n) : p i = false := by
  rw [List.any_eq_false] at h
  cases e : p i
  · rfl
  · exact absurd e (h i (List.mem_range.mpr hi))

theorem any_range_true {n : Nat} {p : Nat → Bool} {i : Nat} (hi : i < n) (e : p i = true) :
    (List.range n).any p = true :=
  List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,e⟩

theorem bt_any_le (n : Nat) (p : Nat → Bool) (a : Nat) (h : ∀ i, i < n → p i = true → True) :
    bt ((List.range n).any (fun i => p (a+i))) ≤ sumR (fun j => bt (p j)) a n := by
  induction n with
  | zero => simp [bt,sumR]
  | succ n ih =>
    rw [List.range_succ,List.any_append,sumR]
    have := ih (fun _ _ _ => trivial)
    cases e : (List.range n).any (fun i => p (a+i)) <;> cases f : p (a+n) <;>
      simp only [List.any_cons,List.any_nil,f,e,Bool.or_false,Bool.false_or,Bool.or_true,bt] at this ⊢ <;>
      simp at this ⊢ <;> omega

theorem tblock (gs : List Nat) (j : Nat) :
    sumR (e238 gs (tMk gs j)) (6*j) (nC j) + sumR (fun c => bt (cMk gs c)) (6*j) (nC j) =
      bt (tMk gs j) * nC j ∧ sumR (fun c => bt (cMk gs c)) (6*j) (nC j) ≤ bt (tMk gs j) * nC j ∧
      bt (tMk gs j) ≤ sumR (fun c => bt (cMk gs c)) (6*j) (nC j) := by
  have low := bt_any_le (nC j) (cMk gs) (6*j) (fun _ _ _ => trivial)
  rw [← sumR_plus]
  cases ht : tMk gs j
  · have z : ∀ i, 6*j ≤ i → i < 6*j + nC j → cMk gs i = false := by
      intro i h1 h2
      have := any_range_false ht (i := i - 6*j) (by omega)
      rwa [show 6*j + (i-6*j) = i by omega] at this
    have e1 : sumR (fun i => e238 gs false i + bt (cMk gs i)) (6*j) (nC j) = sumR (fun _ => 0) (6*j) (nC j) :=
      sumR_congr _ _ (fun i h1 h2 => by simp [e238,z i h1 h2,bt])
    have e2 : sumR (fun c => bt (cMk gs c)) (6*j) (nC j) = sumR (fun _ => 0) (6*j) (nC j) :=
      sumR_congr _ _ (fun i h1 h2 => by simp [z i h1 h2,bt])
    rw [e1,e2,sumR_zero]
    simp [bt]
  · have e1 : sumR (fun i => e238 gs true i + bt (cMk gs i)) (6*j) (nC j) = sumR (fun _ => 1) (6*j) (nC j) :=
      sumR_congr _ _ (fun i _ _ => by unfold e238 bt; cases cMk gs i <;> simp)
    rw [e1,sumR_const]
    have u : sumR (fun c => bt (cMk gs c)) (6*j) (nC j) ≤ sumR (fun _ => 1) (6*j) (nC j) :=
      sumR_le _ _ (fun i => bt_le_one _)
    rw [sumR_const] at u
    unfold tMk at ht
    rw [ht] at low
    rw [show bt true = 1 from rfl] at low ⊢
    omega

theorem ublock (gs : List Nat) (u : Nat) :
    bt (!uMk gs u) + sumR (fun j => if uMk gs u = true ∧ tMk gs j = false then 1 else 0) (5*u) (nT u) +
      (bt (uMk gs u) + sumR (fun j => bt (tMk gs j)) (5*u) (nT u)) =
      1 + bt (uMk gs u) * nT u ∧ sumR (fun j => bt (tMk gs j)) (5*u) (nT u) ≤ bt (uMk gs u) * nT u ∧
      bt (uMk gs u) ≤ sumR (fun j => bt (tMk gs j)) (5*u) (nT u) := by
  have low := bt_any_le (nT u) (tMk gs) (5*u) (fun _ _ _ => trivial)
  cases hu : uMk gs u
  · have z : ∀ i, 5*u ≤ i → i < 5*u + nT u → tMk gs i = false := by
      intro i h1 h2
      have := any_range_false hu (i := i - 5*u) (by omega)
      rwa [show 5*u + (i-5*u) = i by omega] at this
    have e1 : sumR (fun j => if false = true ∧ tMk gs j = false then 1 else 0) (5*u) (nT u) = 0 := by
      exact (sumR_congr _ _ (fun i _ _ => by simp)).trans (sumR_zero _ _)
    have e2 : sumR (fun c => bt (tMk gs c)) (5*u) (nT u) = 0 := by
      exact (sumR_congr _ _ (fun i h1 h2 => by simp [z i h1 h2,bt])).trans (sumR_zero _ _)
    rw [e1,e2]; simp [bt]
  · have e1 : sumR (fun j => if true = true ∧ tMk gs j = false then 1 else 0) (5*u) (nT u) +
        sumR (fun j => bt (tMk gs j)) (5*u) (nT u) = nT u := by
      rw [← sumR_plus]
      refine ((sumR_congr _ _ (fun i _ _ => ?_)).trans (sumR_const 1 _ _)).trans (Nat.one_mul _)
      unfold bt; cases tMk gs i <;> simp
    unfold uMk at hu
    rw [hu] at low
    simp only [show bt true = 1 from rfl, show bt (!true) = 0 from rfl] at low e1 ⊢
    omega

/-- The number of marked height-15 nodes is at most the number of groups. -/
theorem filter_sum (g : List Nat) (f : Nat → Nat) (a m : Nat) :
    sumR (fun n => (g.filter (fun x => f x == n)).length) a m ≤ g.length := by
  induction g with
  | nil => simp only [List.filter_nil,List.length_nil]; rw [sumR_zero]
  | cons x g ih =>
    have split : ∀ n, (List.filter (fun x => f x == n) (x :: g)).length =
        (g.filter (fun x => f x == n)).length + (if f x = n then 1 else 0) := by
      intro n; simp only [List.filter_cons,beq_iff_eq]; split <;> simp
    rw [sumR_congr a m (fun n _ _ => split n),sumR_plus]
    have one : sumR (fun n => if f x = n then 1 else 0) a m ≤ 1 := by
      clear ih split
      induction m with
      | zero => simp [sumR]
      | succ m ihm =>
        simp only [sumR]
        by_cases h : f x = a + m
        · have z : sumR (fun n => if f x = n then 1 else 0) a m = 0 := by
            exact (sumR_congr _ _ (fun i _ h2 => by rw [if_neg (by omega)])).trans (sumR_zero _ _)
          rw [z,if_pos h]
        · rw [if_neg h]; exact ihm
    simp only [List.length_cons]; omega

theorem marked_le (gs : List Nat) (n : Nat) : bt (capIsMarked gs n 0) ≤ (gs.filter (fun x => x == n)).length := by
  unfold capIsMarked bt
  induction gs with
  | nil => simp
  | cons x g ih =>
    simp only [List.any_cons,List.filter_cons,Nat.pow_zero,Nat.div_one] at ih ⊢
    by_cases h : x = n
    · simp [h]
    · have hb : (x == n) = false := by simpa using h
      simp only [hb,Bool.false_or,Bool.false_eq_true,↓reduceIte]; exact ih

theorem h15_le (gs : List Nat) : H15 gs ≤ gs.length := by
  have e : H15 gs = sumR (fun n => bt (capIsMarked gs n 0)) 512 512 := by
    unfold H15 h15c cX
    have q : ∀ M, M ≤ 128 → sumR (fun c => bt (capIsMarked gs (512+4*c+0) 0) + bt (capIsMarked gs (512+4*c+1) 0) +
        bt (capIsMarked gs (512+4*c+2) 0) + bt (capIsMarked gs (512+4*c+3) 0)) 0 M =
        sumR (fun n => bt (capIsMarked gs n 0)) 512 (4*M) := by
      intro M
      induction M with
      | zero => intro _; rfl
      | succ M ih =>
        intro hM
        rw [sumR,ih (by omega),show 4*(M+1) = 4*M+1+1+1+1 by omega]
        simp only [sumR]
        simp only [Nat.zero_add,Nat.add_assoc,Nat.add_zero]
    exact q 128 (by omega)
  rw [e]
  exact (sumR_le _ _ (marked_le gs)).trans (filter_sum gs id 512 512)

/-- A nonempty list of groups in range marks some U. -/
theorem um_pos (gs : List Nat) (ne : gs ≠ []) (range : ∀ g ∈ gs, 512 ≤ g ∧ g < 1024) : 1 ≤ UM gs := by
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil gs ne
  have r := range g hg
  let c := g/4 - 128
  have hc : cMk gs c = true := by
    unfold cMk capIsMarked
    exact List.any_eq_true.mpr ⟨g,hg,by simp only [beq_iff_eq]; show g / 4 = 128 + (g/4-128); omega⟩
  let j := c/6
  have ht : tMk gs j = true := by
    unfold tMk
    refine any_range_true (i := c - 6*j) (by unfold nC; omega) ?_
    rw [show 6*j + (c-6*j) = c by omega]; exact hc
  let u := j/5
  have hu : uMk gs u = true := by
    unfold uMk
    refine any_range_true (i := j - 5*u) (by unfold nT; omega) ?_
    rw [show 5*u + (j-5*u) = j by omega]; exact ht
  have pos : 1 ≤ bt (uMk gs u) := by rw [hu]; decide
  have hu5 : u < 5 := by omega
  unfold UM
  have : ∀ v, v < 5 → bt (uMk gs v) ≤ sumR (fun u => bt (uMk gs u)) 0 5 := by
    intro v hv
    simp only [sumR]
    interval_cases v <;> simp <;> omega
  exact pos.trans (this u hu5)

theorem counts_of (gs : List Nat) (k : Nat) (len : gs.length ≤ k) (ne : gs ≠ [])
    (range : ∀ g ∈ gs, 512 ≤ g ∧ g < 1024) :
    Counts93 k (N256 gs) (N238 gs) (N230 gs) (M16 gs) := by
  have hk := h15_le gs
  have um1 := um_pos gs ne range
  -- per height-17 node
  have f1 : M16 gs ≤ H15 gs := sumR_le _ _ (fun c => (block_facts gs c).1)
  have f2 : H15 gs ≤ 2*M16 gs := by
    unfold M16; rw [← sumR_mul]; exact sumR_le _ _ (fun c => (block_facts gs c).2.1)
  have f3 : A17 gs ≤ M16 gs := sumR_le _ _ (fun c => (block_facts gs c).2.2.1)
  have f4 : M16 gs ≤ 2*A17 gs := by
    unfold A17; rw [← sumR_mul]; exact sumR_le _ _ (fun c => (block_facts gs c).2.2.2.1)
  have f5 : N230 gs + H15 gs = 2*A17 gs + M16 gs := by
    unfold N230 H15 A17 M16
    rw [← sumR_plus,← sumR_mul,← sumR_plus]
    exact sumR_congr _ _ (fun c _ _ => (block_facts gs c).2.2.2.2)
  -- per T
  have t1 : N238 gs + A17 gs = NTm gs := by
    unfold N238 A17 NTm
    rw [← sum_T,← sumR_plus]
    exact sumR_congr _ _ (fun j _ _ => (tblock gs j).1)
  have t2 : A17 gs ≤ NTm gs := by
    unfold A17 NTm; rw [← sum_T]; exact sumR_le _ _ (fun j => (tblock gs j).2.1)
  have t3 : TM gs ≤ A17 gs := by
    unfold TM A17; rw [← sum_T]; exact sumR_le _ _ (fun j => (tblock gs j).2.2)
  have t4 : NTm gs ≤ 128 := by
    have h := sum_T (fun _ => 1)
    rw [sumR_const] at h
    unfold NTm
    calc _ ≤ sumR (fun j => sumR (fun _ => 1) (6*j) (nC j)) 0 22 :=
          sumR_le _ _ (fun j => by rw [sumR_const]; have := bt_le_one (tMk gs j); nlinarith)
      _ = 128 := by rw [h]
  have t5 : TM gs ≤ 22 := by
    have := sumR_le (f := fun j => bt (tMk gs j)) 0 22 (fun j => bt_le_one _)
    rw [sumR_const] at this; unfold TM; omega
  have t6 : NTm gs + 6*(22 - TM gs) ≤ 132 := by
    have : NTm gs ≤ 6 * TM gs := by
      unfold NTm TM; rw [← sumR_mul]
      exact sumR_le _ _ (fun j => by
        have hn : nC j ≤ 6 := by unfold nC; omega
        rw [Nat.mul_comm 6]; exact Nat.mul_le_mul_left _ hn)
    omega
  -- per U
  have u1 : N256 gs + (UM gs + TM gs) = 5 + SU gs := by
    have key := sumR_pair3 (f := fun u => bt (!uMk gs u) +
        sumR (fun j => if uMk gs u = true ∧ tMk gs j = false then 1 else 0) (5*u) (nT u))
      (g := fun u => bt (uMk gs u)) (g' := fun u => sumR (fun j => bt (tMk gs j)) (5*u) (nT u))
      (h := fun u => bt (uMk gs u) * nT u) 0 5 (fun u => (ublock gs u).1)
    rw [sum_U] at key
    unfold N256 UM TM SU; omega
  have u2 : TM gs ≤ SU gs := by
    unfold TM SU; rw [← sum_U]; exact sumR_le _ _ (fun u => (ublock gs u).2.1)
  have u3 : UM gs ≤ TM gs := by
    unfold UM TM; rw [← sum_U]; exact sumR_le _ _ (fun u => (ublock gs u).2.2)
  have u4 : SU gs ≤ 22 := by
    have h := sum_U (fun _ => 1)
    rw [sumR_const] at h
    unfold SU
    calc _ ≤ sumR (fun u => sumR (fun _ => 1) (5*u) (nT u)) 0 5 :=
          sumR_le _ _ (fun u => by rw [sumR_const]; have := bt_le_one (uMk gs u); nlinarith)
      _ = 22 := by rw [h]
  have u5 : UM gs ≤ 5 := by
    have := sumR_le (f := fun u => bt (uMk gs u)) 0 5 (fun u => bt_le_one _)
    rw [sumR_const] at this; unfold UM; omega
  have u6 : SU gs + 5*(5 - UM gs) ≤ 25 := by
    have : SU gs ≤ 5 * UM gs := by
      unfold SU UM
      rw [← sumR_mul]
      exact sumR_le _ _ (fun u => by
        have hn : nT u ≤ 5 := by unfold nT; omega
        rw [Nat.mul_comm 5]; exact Nat.mul_le_mul_left _ hn)
    omega
  exact ⟨H15 gs, A17 gs, NTm gs, TM gs, UM gs, SU gs, by omega, f1, f2, f3, f4, t2, t4, t3, t5, t6, u3, u2,
    u4, u5, u6, um1, by omega, by omega, by omega⟩

end P93.Open
