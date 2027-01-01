import CommitGolfCandidate.C19B.Affine

/-! Checked symbolic execution of commitment basic blocks. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Prover


structure Result where
  env : Env
  cycles : Nat
  calls : Nat

def prep (x y k : Nat) (a : Env) : Bool :=
  decide (get a .x5 = some (con 0)) && decide (get a .x13 = some (con k)) &&
  decide (get a .x11 = some (con (if k = 0 then 64 else 200))) &&
  (get a .x10).any (aligned x y 8 (if k = 0 then 64 else 200)) &&
  (get a .x12).any (aligned x y 8 (if k = 0 then 32 else 200))

def coins (x y : Nat) (a : Env) : Bool :=
  decide (get a .x5 = some (con 2)) && decide (get a .x11 = some (con 24)) &&
  (get a .x10).any (aligned x y 8 24)

def syscall (x y : Nat) (a : Env) : Option Result :=
  if prep x y 0 a then some ⟨a,8,1⟩ else
  if prep x y 1 a then some ⟨a,8,1⟩ else
  if coins x y a then some ⟨a,4,0⟩ else none

def addr (x y w : Nat) (a : Env) (r : Reg) (u : BitVec 12) :=
  (get a r).any fun f => aligned x y w w (f.off u)

def effect (x y : Nat) (a : Env) : Instr → Option Result
  | .ECALL => syscall x y a
  | .ADD d r j => some ⟨(d,(get a r).bind (fun f => (get a j).map f.sum))::a,1,0⟩
  | .SUB d r j => some ⟨(d,(get a r).bind (fun f => (get a j).bind (fun g => g.neg.map f.sum)))::a,1,0⟩
  | .ADDI d r u => some ⟨(d,(get a r).map (fun f => f.off u))::a,1,0⟩
  | .LUI d u => some ⟨(d,some (con (luiWord u).toNat))::a,1,0⟩
  | .SRLI d r u => some ⟨(d,(get a r).bind (fun f => f.shr u.toNat))::a,1,0⟩
  | .SLLI d r u => some ⟨(d,(get a r).bind (fun f => f.shl u.toNat))::a,1,0⟩
  | .XOR d _ _ | .AND d _ _ => some ⟨(d,none)::a,1,0⟩
  | .LHU d r u => if addr x y 2 a r u then some ⟨(d,none)::a,1,0⟩ else none
  | .LD d r u => if addr x y 8 a r u then some ⟨(d,none)::a,1,0⟩ else none
  | .SH r _ u => if addr x y 2 a r u then some ⟨a,1,0⟩ else none
  | .SW r _ u => if addr x y 4 a r u then some ⟨a,1,0⟩ else none
  | .SD r _ u => if addr x y 8 a r u then some ⟨a,1,0⟩ else none
  | _ => none

theorem any_sound {a : Env} {s : MachineState} {x y t i len : Nat} {r : Reg}
    (h : Fit a t i s) (ht : t ≤ x) (hi : i ≤ y)
    (ok : (get a r).any (aligned x y 8 len) = true) :
    regs s r % 8 = 0 ∧ regs s r + len ≤ 68719476736 := by
  cases g : get a r with
  | none => simp [g] at ok
  | some v =>
    rw [g] at ok
    rw [h _ _ g]
    exact aligned_sound ht hi ok

theorem public_step {a : Env} {s : MachineState} {x y t i k c q : Nat}
    (h : Fit a t i s) (ht : t ≤ x) (hi : i ≤ y)
    (hf : fetch img s = some (.base .ECALL)) (hk : k ≤ 1) (ok : prep x y k a = true)
    (tail : ∀ n, n.pc = s.pc + 4 → Fit a t i n → Good n c q) :
    Good s ((if k = 0 then 8 else 8)+c) (1+q) := by
  simp only [prep,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨tag,kind⟩,len⟩,src⟩,dst⟩ := ok
  have l := any_sound h ht hi src
  have r := any_sound h ht hi dst
  apply query hf (h.fixed tag (by decide))
    (oracle_ok (h.fixed kind (by unfold modulus; omega)) hk
      (h.fixed len (by split <;> decide)) l.1 r.1 l.2 r.2)
  exact fun n pc reg => tail n pc (h.same reg)

theorem sys_step {a : Env} {s : MachineState} {x y t i c q : Nat} {b : Result}
    (h : Fit a t i s) (ht : t ≤ x) (hi : i ≤ y)
    (hf : fetch img s = some (.base .ECALL)) (ok : syscall x y a = some b)
    (tail : ∀ n, n.pc = s.pc + 4 → Fit b.env t i n → Good n c q) :
    Good s (b.cycles+c) (b.calls+q) := by
  unfold syscall at ok
  split at ok
  · rename_i a₀; cases ok; exact public_step h ht hi hf (by decide) a₀ tail
  split at ok
  · rename_i a₁; cases ok; exact public_step h ht hi hf (by decide) a₁ tail
  split at ok
  · rename_i h₀; cases ok
    simp only [coins,Bool.and_eq_true,decide_eq_true_eq] at h₀
    obtain ⟨⟨tag,len⟩,src⟩ := h₀
    have d := any_sound h ht hi src
    have valid : randomArgumentsValid s = true := by
      simp only [randomArgumentsValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq]
      change regs s .x10 % 8 = 0 ∧ regs s .x10 + regs s .x11 ≤ MEMORY_BYTES
      rw [h.fixed len (by decide)]
      exact d
    simp only [Nat.zero_add]
    exact random24 hf (h.fixed tag (by decide)) (h.fixed len (by decide)) valid
      fun n pc reg => tail n pc (h.same reg)
  contradiction

theorem eff_sound {a : Env} {s : MachineState} {x y t i c q : Nat} {b : Result} {op : Instr}
    (h : Fit a t i s) (ht : t ≤ x) (hi : i ≤ y)
    (hf : fetch img s = some (.base op)) (ok : effect x y a op = some b)
    (tail : ∀ n, n.pc = s.pc + 4 → Fit b.env t i n → Good n c q) :
    Good s (b.cycles+c) (b.calls+q) := by
  cases op with
  | ECALL => exact sys_step h ht hi hf ok tail
  | ADD d r j =>
    simp only [effect,Option.some.injEq] at ok; subst b
    simp only [Nat.zero_add]
    apply basic hf (by simp) rfl (n := execInstrBr s (.ADD d r j)) rfl
    apply tail _ rfl
    apply h.set
    intro f e
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨l,hl,r',hr',rfl⟩ := e
    rw [BitVec.toNat_add,val_sum,← h _ _ hl,← h _ _ hr',two_pow_64]
    rfl
  | SUB d r j =>
    simp only [effect,Option.some.injEq] at ok; subst b
    simp only [Nat.zero_add]
    apply basic hf (by simp) rfl (n := execInstrBr s (.SUB d r j)) rfl
    apply tail _ rfl
    apply h.set
    intro f e
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨l,hl,g,hg,n,hn,rfl⟩ := e
    rw [BitVec.toNat_sub,val_sum,neg_val hn,← h _ _ hl,← h _ _ hg,two_pow_64]
    have b1 := (s.getReg r).isLt
    have b2 := (s.getReg j).isLt
    simp only [regs,modulus]
    omega
  | ADDI d r u =>
    simp only [effect,Option.some.injEq] at ok; subst b
    simp only [Nat.zero_add]
    apply basic hf (by simp) rfl (n := execInstrBr s (.ADDI d r u)) rfl
    apply tail _ rfl
    apply h.set
    intro f e
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp e
    exact val_off (h _ _ hv) _
  | LUI d u =>
    simp only [effect,Option.some.injEq] at ok; subst b
    simp only [Nat.zero_add]
    apply basic hf (by simp) rfl (n := execInstrBr s (.LUI d u)) rfl
    apply tail _ rfl
    apply h.set
    intro f e; cases e
    exact (val_con (word_lt _) _ _).symm
  | SLLI d r u =>
    simp only [effect,Option.some.injEq] at ok; subst b
    simp only [Nat.zero_add]
    apply basic hf (by simp) rfl (n := execInstrBr s (.SLLI d r u)) rfl
    apply tail _ rfl
    apply h.set
    intro f e
    obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp e
    unfold F.shl at he; split at he
    · rename_i eq
      cases he
      have reg := h _ _ hv
      unfold regs at reg
      rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,reg]
      simp [F.val,F.raw,eq.1,eq.2,con,modulus]
    contradiction
  | SRLI d r u =>
    simp only [effect,Option.some.injEq] at ok; subst b
    simp only [Nat.zero_add]
    apply basic hf (by simp) rfl (n := execInstrBr s (.SRLI d r u)) rfl
    apply tail _ rfl
    apply h.set
    intro f e
    obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp e
    unfold F.shr at he; split at he
    · rename_i eq
      cases he
      have reg := h _ _ hv
      unfold regs at reg
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,reg]
      simp only [F.val,F.raw,eq.1,eq.2,con,Nat.zero_mul,Nat.add_zero]
      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
        (Nat.mod_lt _ (by decide : 0 < modulus)))]
    contradiction
  | XOR d r j =>
    simp only [effect,Option.some.injEq] at ok; subst b
    simp only [Nat.zero_add]
    apply basic hf (by simp) rfl (n := execInstrBr s (.XOR d r j)) rfl
    apply tail _ rfl
    exact h.set _ none _ _ (fun _ e => by contradiction)
  | AND d r j =>
    simp only [effect,Option.some.injEq] at ok; subst b
    simp only [Nat.zero_add]
    apply basic hf (by simp) rfl (n := execInstrBr s (.AND d r j)) rfl
    apply tail _ rfl
    exact h.set _ none _ _ (fun _ e => by contradiction)
  | LD d r u =>
    simp only [effect] at ok
    split at ok
    · rename_i mem
      cases ok
      simp only [Nat.zero_add]
      have hmem : memoryArgumentsValid s (.LD d r u) = true :=
        addr_ok (u := u) (r := r) (w := 8) h ht hi mem
      apply basic hf (by simp) rfl (n := execInstrBr s (.LD d r u)) (by simp [ordinaryStep,hmem])
      apply tail _ rfl
      exact h.set _ none _ _ (fun _ e => by contradiction)
    contradiction
  | LHU d r u =>
    simp only [effect] at ok
    split at ok
    · rename_i mem
      cases ok
      simp only [Nat.zero_add]
      have hmem : memoryArgumentsValid s (.LHU d r u) = true :=
        addr_ok (u := u) (r := r) (w := 2) h ht hi mem
      apply basic hf (by simp) rfl (n := execInstrBr s (.LHU d r u)) (by simp [ordinaryStep,hmem])
      apply tail _ rfl
      exact h.set _ none _ _ (fun _ e => by contradiction)
    contradiction
  | SH r d u =>
    simp only [effect] at ok
    split at ok
    · rename_i mem
      cases ok
      simp only [Nat.zero_add]
      have hmem : memoryArgumentsValid s (.SH r d u) = true :=
        addr_ok (u := u) (r := r) (w := 2) h ht hi mem
      apply basic hf (by simp) rfl (n := execInstrBr s (.SH r d u)) (by simp [ordinaryStep,hmem])
      apply tail _ rfl
      exact h.same (fun r => by simp [execInstrBr,getReg_setHalfword])
    contradiction
  | SD r d u =>
    simp only [effect] at ok
    split at ok
    · rename_i mem
      cases ok
      simp only [Nat.zero_add]
      have hmem : memoryArgumentsValid s (.SD r d u) = true :=
        addr_ok (u := u) (r := r) (w := 8) h ht hi mem
      apply basic hf (by simp) rfl (n := execInstrBr s (.SD r d u)) (by simp [ordinaryStep,hmem])
      apply tail _ rfl
      exact h.same (fun r => by simp [execInstrBr,getReg_setMem])
    contradiction
  | SW r d u =>
    simp only [effect] at ok
    split at ok
    · rename_i mem
      cases ok
      simp only [Nat.zero_add]
      have hmem : memoryArgumentsValid s (.SW r d u) = true :=
        addr_ok (u := u) (r := r) (w := 4) h ht hi mem
      apply basic hf (by simp) rfl (n := execInstrBr s (.SW r d u)) (by simp [ordinaryStep,hmem])
      apply tail _ rfl
      exact h.same (fun r => by simp [execInstrBr,getReg_setWord32])
    contradiction
  | _ => simp [effect] at ok

end Prover
end C19B
