import CommitGolfCandidate.C19B.Execution

/-! A small affine register domain for the commitment loops. Unknown payload
registers are explicitly forgotten. Known registers are evaluated modulo 2^64.
Memory access checks use non-wrapping upper bounds and alignment. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Prover


abbrev modulus : Nat := 18446744073709551616

structure F where
  b : Nat
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

def con (v : Nat) : F := ⟨v,0,0⟩
def F.raw (a : F) (t i : Nat) := a.b + a.x*t + a.y*i
def F.val (a : F) (t i : Nat) := a.raw t i % modulus
def F.sum (a d : F) : F := ⟨(a.b+d.b)%modulus,a.x+d.x,a.y+d.y⟩
def F.off (a : F) (u : BitVec 12) : F := a.sum (con (sx12 u))
def F.shr (a : F) (sh : Nat) : Option F :=
  if a.x = 0 ∧ a.y = 0 then some (con ((a.b%modulus) / 2^sh)) else none

theorem val_con {n : Nat} (h : n < modulus) (t i : Nat) : (con n).val t i = n := by
  simp [F.val,F.raw,con,Nat.mod_eq_of_lt h]

theorem val_sum (a d : F) (t i : Nat) :
    (a.sum d).val t i = (a.val t i + d.val t i) % modulus := by
  unfold F.val F.raw
  rw [← Nat.add_mod]
  simp only [F.sum, Nat.add_mul]
  rw [Nat.add_assoc ((a.b+d.b)%modulus),Nat.mod_add_mod]
  ac_rfl

/-- Subtract a fixed displacement from a moving center. The slopes stay unchanged;
    subtracting another moving value is not part of this instruction certificate. -/
def F.diff (a d : F) : Option F :=
  if d.x = 0 ∧ d.y = 0 then some (a.sum (con (modulus - d.b % modulus))) else none

theorem val_diff {s : MachineState} {a d f : F} {r j : Reg} {t i : Nat}
    (ha : regs s r = a.val t i) (hd : regs s j = d.val t i) (ok : a.diff d = some f) :
    (s.getReg r - s.getReg j).toNat = f.val t i := by
  unfold F.diff at ok
  split at ok
  · rename_i hc
    cases ok
    have hv : d.val t i = d.b % modulus := by simp [F.val,F.raw,hc.1,hc.2]
    unfold regs at ha hd
    rw [BitVec.toNat_sub,two_pow_64,ha,hd,hv,val_sum]
    simp only [con,F.val,F.raw,Nat.zero_mul,Nat.add_zero,Nat.add_mod_mod,Nat.mod_add_mod]
    rw [Nat.add_comm (modulus - d.b % modulus)]
  · contradiction

theorem val_off {s : MachineState} {a : F} {r : Reg} {t i : Nat}
    (e : regs s r = a.val t i) (u : BitVec 12) :
    (s.getReg r + signExtend12 u).toNat = (a.off u).val t i := by
  unfold regs at e
  rw [BitVec.toNat_add,e,two_pow_64,F.off,val_sum,sx12,val_con (word_lt (signExtend12 u))]

def aligned (t i w len : Nat) (f : F) : Bool :=
  decide (f.b % w = 0 ∧ f.x % w = 0 ∧ f.y % w = 0 ∧ f.raw t i + len ≤ 68719476736)

theorem aligned_sound {x y t i w len : Nat} {f : F} (ht : t ≤ x) (hi : i ≤ y)
    (h : aligned x y w len f = true) :
    f.val t i % w = 0 ∧ f.val t i + len ≤ 68719476736 := by
  obtain ⟨b,u,v,k⟩ := of_decide_eq_true h
  have le : f.raw t i ≤ f.raw x y :=
    Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _) (Nat.mul_le_mul_left _ hi)
  unfold F.val
  have small : f.raw t i < modulus := by unfold modulus; omega
  rw [Nat.mod_eq_of_lt small]
  refine ⟨?_,by omega⟩
  apply Nat.mod_eq_zero_of_dvd
  exact dvd_add (dvd_add (Nat.dvd_of_mod_eq_zero b)
    (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero u) _))
    (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero v) _)

abbrev Env := List (Reg × Option F)

def lookup : Env → Reg → Option F
  | [], _ => none
  | z::zs,r => if r = z.1 then z.2 else lookup zs r

def get (a : Env) (r : Reg) := if r = .x0 then some (con 0) else lookup a r

def Fit (a : Env) (t i : Nat) (s : MachineState) : Prop :=
  ∀ r v, get a r = some v → regs s r = v.val t i

theorem Fit.same {a : Env} {t i : Nat} {s n : MachineState} (h : Fit a t i s)
    (e : ∀ r, n.getReg r = s.getReg r) : Fit a t i n := by
  intro r v hv; rw [← h r v hv]; exact congrArg BitVec.toNat (e r)

theorem Fit.set {a : Env} {t i : Nat} {s : MachineState} (h : Fit a t i s)
    (r : Reg) (v : Option F) (w : Word) (p : Word)
    (e : ∀ f, v = some f → w.toNat = f.val t i) :
    Fit ((r,v)::a) t i ((s.setReg r w).setPC p) := by
  intro d f hf
  by_cases z : d = .x0
  · subst d
    simp [get] at hf
    subst f; simp [regs,MachineState.getReg,F.val,F.raw,con]
  simp only [get,z,↓reduceIte,lookup] at hf
  simp only [regs,MachineState.getReg_setPC]
  by_cases hd : d = r
  · subst d
    rw [MachineState.getReg_setReg_eq z]
    exact e f (by simpa using hf)
  rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hd)]
  exact h d f (by simpa [get,z,hd] using hf)

theorem Fit.fixed {a : Env} {t i : Nat} {s : MachineState} (h : Fit a t i s)
    {r : Reg} {v : Nat} (hg : get a r = some (con v)) (lt : v < modulus) :
    regs s r = v := (h _ _ hg).trans (val_con lt _ _)

theorem addr_ok {s : MachineState} {a : Env} {x y t i w : Nat} {r : Reg} {u : BitVec 12}
    (h : Fit a t i s) (ht : t ≤ x) (hi : i ≤ y)
    (ok : (get a r).any (fun f => aligned x y w w (f.off u)) = true) :
    accessValid (s.getReg r + signExtend12 u) w = true := by
  cases hg : get a r with
  | none => simp [hg] at ok
  | some v =>
    rw [hg] at ok
    have k := aligned_sound (f := v.off u) (w := w) (len := w) ht hi ok
    simp only [accessValid,rangeValid,val_off (h _ _ hg),Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨k.2,k.1⟩

end Prover
end C19B
