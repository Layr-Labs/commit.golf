import CommitGolfCandidate.C19B.OpenFinish
import CommitGolfCandidate.C19B.OpenGenCode

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Queue stores of the generator: a halfword append adds the price of its id to `qprice`. -/

theorem extract_replace_ne (x : Word) (v : BitVec 16) {p q : Nat} (hp : p < 4) (hq : q < 4) (ne : p ≠ q) :
    extractHalfword (replaceHalfword x p v) q = extractHalfword x q := by
  interval_cases p <;> interval_cases q <;> (try exact absurd rfl ne) <;>
    (apply BitVec.eq_of_getLsbD_eq; intro bit hb; interval_cases bit <;>
      simp [extractHalfword, replaceHalfword])

theorem extract_replace_same (x : Word) (v : BitVec 16) {p : Nat} (hp : p < 4) :
    extractHalfword (replaceHalfword x p v) p = v := by
  interval_cases p <;>
    (apply BitVec.eq_of_getLsbD_eq; intro bit hb; interval_cases bit <;>
      simp [extractHalfword, replaceHalfword])

theorem hw_set {s : MachineState} {a b : Nat} (v : BitVec 16) (ea : a % 2 = 0) (eb : b % 2 = 0)
    (ha : a < 2^40) (hb : b < 2^40) :
    hw (s.setHalfword (bv a) v) b = if b = a then v.toNat else hw s b := by
  have ha' : a < 18446744073709551616 := by omega
  have hb' : b < 18446744073709551616 := by omega
  unfold hw MachineState.getHalfword MachineState.setHalfword
  rw [align_ofNat ha',byteOffset_ofNat ha',align_ofNat hb',byteOffset_ofNat hb']
  by_cases same : b - b % 8 = a - a % 8
  · have m : ((s.setMem (bv (a - a % 8)) (replaceHalfword (s.getMem (bv (a - a % 8))) (a % 8 / 2) v)).getMem
        (BitVec.ofNat 64 (b - b % 8))) = replaceHalfword (s.getMem (bv (a - a % 8))) (a % 8 / 2) v := by
      rw [same]; simp [MachineState.getMem,MachineState.setMem]
    rw [m]
    by_cases e : b = a
    · subst e; rw [extract_replace_same _ _ (by omega),if_pos rfl]
    · rw [extract_replace_ne _ _ (by omega) (by omega) (by omega),if_neg e,← same]
  · have ne : BitVec.ofNat 64 (b - b % 8) ≠ bv (a - a % 8) := by
      intro h
      have := congrArg BitVec.toNat h
      simp only [bv,BitVec.toNat_ofNat,two_pow_64] at this
      omega
    have m : ((s.setMem (bv (a - a % 8)) (replaceHalfword (s.getMem (bv (a - a % 8))) (a % 8 / 2) v)).getMem
        (BitVec.ofNat 64 (b - b % 8))) = s.getMem (BitVec.ofNat 64 (b - b % 8)) := by
      simp [MachineState.getMem,MachineState.setMem,ne]
    rw [m,if_neg (by omega)]

theorem qprice_snoc (s : MachineState) (r : Nat) :
    ∀ i, qprice s i (r+1) = qprice s i r + nodePrice (hw s (i+2*r)) := by
  induction r with
  | zero => intro i; simp [qprice]
  | succ r ih =>
    intro i
    rw [qprice,ih (i+2),qprice,show i+2+2*r = i+2*(r+1) by omega]; omega

theorem qprice_set_low {s : MachineState} {a : Nat} (v : BitVec 16) (ea : a % 2 = 0) (ha : a < 2^40) (r : Nat) :
    ∀ i, i % 2 = 0 → i + 2*r ≤ a → qprice (s.setHalfword (bv a) v) i r = qprice s i r := by
  induction r with
  | zero => intro _ _ _; rfl
  | succ r ih =>
    intro i ei hi
    simp only [qprice]
    rw [hw_set v ea ei ha (by omega),if_neg (by omega),ih (i+2) (by omega) (by omega)]

/-- Appending the id `y` at the end of a queue of `r` ids. -/
theorem qprice_push {s : MachineState} {i r y : Nat} (ei : i % 2 = 0) (lim : i + 2*r < 2^40) (hy : y < 65536) :
    qprice (s.setHalfword (bv (i+2*r)) (BitVec.ofNat 16 y)) i (r+1) = qprice s i r + nodePrice y := by
  rw [qprice_snoc,qprice_set_low _ (by omega) (by omega) r i ei (by omega),
    hw_set _ (by omega) (by omega) (by omega) (by omega),if_pos rfl]
  congr 2
  simp only [BitVec.toNat_ofNat]; omega

/-- The queued ids from byte address `i`, `r` of them. -/
def qlist (s : MachineState) : Nat → Nat → List Nat
  | _, 0 => []
  | i, r+1 => hw s i :: qlist s (i+2) r

theorem qlist_snoc (s : MachineState) (r : Nat) :
    ∀ i, qlist s i (r+1) = qlist s i r ++ [hw s (i+2*r)] := by
  induction r with
  | zero => intro i; simp [qlist]
  | succ r ih =>
    intro i
    rw [qlist,ih (i+2),qlist,show i+2+2*r = i+2*(r+1) by omega]; rfl

theorem qlist_set_low {s : MachineState} {a : Nat} (v : BitVec 16) (ea : a % 2 = 0) (ha : a < 2^40) (r : Nat) :
    ∀ i, i % 2 = 0 → i + 2*r ≤ a → qlist (s.setHalfword (bv a) v) i r = qlist s i r := by
  induction r with
  | zero => intro _ _ _; rfl
  | succ r ih =>
    intro i ei hi
    simp only [qlist]
    rw [hw_set v ea ei ha (by omega),if_neg (by omega),ih (i+2) (by omega) (by omega)]

theorem qlist_push {s : MachineState} {i r y : Nat} (ei : i % 2 = 0) (lim : i + 2*r < 2^40) (hy : y < 65536) :
    qlist (s.setHalfword (bv (i+2*r)) (BitVec.ofNat 16 y)) i (r+1) = qlist s i r ++ [y] := by
  rw [qlist_snoc,qlist_set_low _ (by omega) (by omega) r i ei (by omega),
    hw_set _ (by omega) (by omega) (by omega) (by omega),if_pos rfl]
  congr 2
  simp only [BitVec.toNat_ofNat]; omega

end C19B.Op
