import CommitGolf.Programs

/-! # H21: the squeezed proof

The depth-21 sibling of every record now has two zero top bytes (the level-21 parents keep 240 bits). In the
opener's wire format record `j` holds them at bytes `holeBase j = 534 j + 40 + 2 ((j+3) % 4)` and `holeBase j + 1`.
The opener's postpass moves the last `2 m` proof bytes into the holes of records `0..m-1`
(`m = holeCount L = min 128 ((L - 3807) / 534)`, `0` for `L < 3807`) and appends the byte `m`: `squeeze`.
The checker's prepass puts them back and zeroes the holes: `restore`. -/
namespace CommitGolfCandidate.H21
open CommitGolf

def holeBase (j : Nat) : Nat := 534*j+40+2*((j+3)%4)

/-- The hole index `2 j + b` of byte address `a`, if `a = holeBase j + b` with `b < 2`. -/
def holeOf (a : Nat) : Option Nat :=
  if 40+2*((a/534+3)%4) ≤ a%534 ∧ a%534 < 40+2*((a/534+3)%4)+2 then
    some (2*(a/534)+(a%534-(40+2*((a/534+3)%4))))
  else none

def holeCount (L : Nat) : Nat := if L < 3807 then 0 else min 128 ((L-3807)/534)

def at' (P : Proof) (a : Nat) : Byte := P[a]?.getD 0

def sqByte (P : Proof) (n m a : Nat) : Byte :=
  match holeOf a with
  | some t => if t < 2*m then at' P (n+t) else at' P a
  | none => at' P a

def squeeze (P : Proof) : Proof :=
  List.ofFn (fun a : Fin (P.length-2*holeCount P.length) =>
    sqByte P (P.length-2*holeCount P.length) (holeCount P.length) a.val) ++ [BitVec.ofNat 8 (holeCount P.length)]

/-- The proof capacity. -/
def CAP : Nat := 8959041024

def restoreByte (P : Proof) (n m a : Nat) : Byte :=
  if a < n then
    (match holeOf a with
     | some t => if t < 2*m then 0 else at' P a
     | none => at' P a)
  else at' P (holeBase ((a-n)/2) + (a-n)%2)

/-- The marker byte (the final byte). -/
def marker (P : Proof) : Nat := (at' P (P.length-1)).toNat

def accepts (k : Nat) (P : Proof) : Prop :=
  P.length ≠ 0 ∧ marker P ≤ 128 ∧ marker P ≤ k ∧ 534*marker P ≤ P.length+485 ∧ P.length-1+2*marker P ≤ CAP
instance (k : Nat) (P : Proof) : Decidable (accepts k P) := by unfold accepts; infer_instance

def restore (P : Proof) : Proof :=
  List.ofFn (fun a : Fin (P.length-1+2*marker P) => restoreByte P (P.length-1) (marker P) a.val)

/-- The checker's view: `k = 0` or an oversized proof is read as is; a rejected proof as the empty proof. -/
def unsq (i : CheckInput) : CheckInput :=
  if i.positions.card = 0 ∨ CAP < i.proof.length then i
  else if accepts i.positions.card i.proof then { i with proof := restore i.proof }
  else { i with proof := [] }

def HolesZero (P : Proof) (m : Nat) : Prop := ∀ j, j < m → ∀ b, b < 2 → at' P (holeBase j + b) = 0

/-! ### Facts -/

theorem hole_of_base (j b : Nat) (hb : b < 2) : holeOf (holeBase j + b) = some (2*j+b) := by
  have q : (534*j+40+2*((j+3)%4)+b)/534 = j := by omega
  have r : (534*j+40+2*((j+3)%4)+b)%534 = 40+2*((j+3)%4)+b := by omega
  unfold holeOf holeBase
  rw [q, r]
  simp only [show 40+2*((j+3)%4) ≤ 40+2*((j+3)%4)+b by omega, show 40+2*((j+3)%4)+b < 40+2*((j+3)%4)+2 by omega,
    and_self, ite_true]
  congr 2
  omega

theorem hole_of_some {a t : Nat} (h : holeOf a = some t) : a = holeBase (t/2) + t%2 ∧ t%2 < 2 := by
  unfold holeOf at h
  split at h
  · rename_i inside
    simp only [Option.some.injEq] at h
    subst h
    have q : (2*(a/534)+(a%534-(40+2*((a/534+3)%4))))/2 = a/534 := by omega
    have r : (2*(a/534)+(a%534-(40+2*((a/534+3)%4))))%2 = a%534-(40+2*((a/534+3)%4)) := by omega
    rw [q, r]
    unfold holeBase
    omega
  · cases h

theorem hole_count_le (L : Nat) : holeCount L ≤ 128 := by
  unfold holeCount; split <;> omega

theorem hole_count_room (L : Nat) : 536*holeCount L ≤ L := by
  unfold holeCount; split
  · omega
  · have := Nat.min_le_left 128 ((L-3807)/534)
    have := Nat.min_le_right 128 ((L-3807)/534)
    have := Nat.div_mul_le_self (L-3807) 534
    omega

theorem hole_count_card (L k : Nat) (fit : L ≤ 534*k+3808) : holeCount L ≤ k := by
  unfold holeCount; split
  · omega
  · have := Nat.min_le_right 128 ((L-3807)/534)
    have : (L-3807)/534 ≤ k := by
      rw [Nat.div_le_iff_le_mul_add_pred (by decide)]
      omega
    omega

theorem squeeze_length (P : Proof) : (squeeze P).length = P.length-2*holeCount P.length+1 := by
  simp [squeeze]

theorem at_squeeze_last (P : Proof) :
    at' (squeeze P) (P.length-2*holeCount P.length) = BitVec.ofNat 8 (holeCount P.length) := by
  unfold at' squeeze
  rw [List.getElem?_append_right (by simp)]
  simp

theorem at_squeeze_body (P : Proof) (a : Nat) (h : a < P.length-2*holeCount P.length) :
    at' (squeeze P) a = sqByte P (P.length-2*holeCount P.length) (holeCount P.length) a := by
  unfold at' squeeze
  rw [List.getElem?_append_left (by simpa using h)]
  simp [h]

theorem marker_squeeze (P : Proof) : marker (squeeze P) = holeCount P.length := by
  unfold marker
  rw [squeeze_length, Nat.add_sub_cancel, at_squeeze_last, BitVec.toNat_ofNat]
  have := hole_count_le P.length
  omega

theorem squeeze_accepts (P : Proof) (k : Nat) (cap : P.length ≤ CAP) (card : holeCount P.length ≤ k) :
    accepts k (squeeze P) := by
  have room := hole_count_room P.length
  have le := hole_count_le P.length
  unfold accepts
  rw [marker_squeeze, squeeze_length]
  refine ⟨by omega, le, card, by omega, by omega⟩

theorem restore_get (Q : Proof) (a : Nat) (h : a < (restore Q).length) :
    (restore Q)[a] = restoreByte Q (Q.length-1) (marker Q) a := by
  simp [restore]

theorem restore_squeeze (P : Proof) (zero : HolesZero P (holeCount P.length)) :
    restore (squeeze P) = P := by
  let m := holeCount P.length
  let n := P.length-2*m
  have room := hole_count_room P.length
  have mk : marker (squeeze P) = m := marker_squeeze P
  have sl : (squeeze P).length-1 = n := by rw [squeeze_length]; omega
  apply List.ext_getElem
  · unfold restore; rw [List.length_ofFn, mk, sl]; omega
  · intro a h1 h2
    have ra : (restore (squeeze P))[a] = restoreByte (squeeze P) n m a := by
      rw [restore_get, mk, sl]
    rw [ra]
    have pa : P[a] = at' P a := by unfold at'; rw [List.getElem?_eq_getElem h2]; rfl
    rw [pa]
    unfold restoreByte
    by_cases low : a < n
    · rw [if_pos low]
      have body := at_squeeze_body P a low
      cases hh : holeOf a with
      | some t =>
        simp only
        have shape := hole_of_some hh
        by_cases small : t < 2*m
        · rw [if_pos small]
          have z := zero (t/2) (by omega) (t%2) shape.2
          rw [← shape.1] at z
          exact z.symm
        · rw [if_neg small, body]
          unfold sqByte; rw [hh]; simp only; rw [if_neg small]
      | none =>
        simp only
        rw [body]
        unfold sqByte; rw [hh]
    · rw [if_neg low]
      have j2 : (a-n)/2 < m := by omega
      have b2 : (a-n)%2 < 2 := Nat.mod_lt _ (by decide)
      have inside : holeBase ((a-n)/2) + (a-n)%2 < n := by unfold holeBase; omega
      rw [at_squeeze_body P _ inside]
      unfold sqByte
      rw [hole_of_base _ _ b2]
      simp only
      rw [if_pos (by omega)]
      congr 1
      omega

theorem unsq_squeeze (i : CheckInput) (P : Proof) (proof : i.proof = squeeze P) (card : i.positions.card ≠ 0)
    (cap : P.length+1 ≤ CAP) (fit : P.length ≤ 534*i.positions.card+3808)
    (zero : HolesZero P (holeCount P.length)) :
    unsq i = { i with proof := P } := by
  have room := hole_count_room P.length
  have small : ¬ CAP < i.proof.length := by rw [proof, squeeze_length]; omega
  unfold unsq
  have acc : accepts i.positions.card i.proof := by
    rw [proof]; exact squeeze_accepts P _ (by omega) (hole_count_card _ _ fit)
  rw [if_neg (by rintro (h|h) <;> contradiction), if_pos acc, proof, restore_squeeze P zero]

end CommitGolfCandidate.H21
