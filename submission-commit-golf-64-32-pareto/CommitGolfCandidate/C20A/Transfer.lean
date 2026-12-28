import CommitGolfCandidate.C20A.Trace

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! The control part follows C19B.Transfer. Every successful effect now
also determines the exact memory, tape cursor and live payload words. -/
theorem view_pc (s : MachineState) (p : Word) : view (s.setPC p) = view s := rfl
theorem view_reg (s : MachineState) (r : Reg) (v : Word) : view (s.setReg r v) = view s := by
  cases r <;> rfl

theorem seeFree (s : MachineState) (r : Reg) (v p : Word) (q : Nat) (h : freeReg r = true) :
    see ((s.setReg r v).setPC p) q = see s q := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  simp only [see,view_pc,view_reg,MachineState.getReg_setPC,
    MachineState.getReg_setReg_ne _ _ _ _ a,MachineState.getReg_setReg_ne _ _ _ _ b,
    MachineState.getReg_setReg_ne _ _ _ _ c]

theorem transfer {a : Env} {s : MachineState} {x y t i c q : Nat} {z : Result} {b : Ctx} {op : Instr}
    (h : Fit a t i s) (ht : t ≤ x) (hi : i ≤ y)
    (hf : fetch img s = some (.base op)) (ok : effect x y a op = some z) (ex : extra a op = true)
    (tail : ∀ n j, n.pc = s.pc + 4 → Fit z.env t i n →
      see n j = play b t i (see s q) (emit x y a op) → Runs b n c j) :
    Runs b s (z.cycles+c) q := by
  cases op with
  | ECALL => exact sysTrace h ht hi hf ok tail
  | ADD d r j =>
    simp only [effect,Option.some.injEq] at ok; subst z
    apply ordinary hf (by simp) (n := execInstrBr s (.ADD d r j)) rfl
    apply tail _ q rfl
    apply h.set
    intro f e
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨l,hl,r',hr',rfl⟩ := e
    rw [BitVec.toNat_add,val_sum,← h _ _ hl,← h _ _ hr',two_pow_64]
    rfl
    exact seeFree _ _ _ _ _ ex
  | SUB d r j =>
    simp only [effect,Option.some.injEq] at ok; subst z
    apply ordinary hf (by simp) (n := execInstrBr s (.SUB d r j)) rfl
    apply tail _ q rfl
    apply h.set
    intro f e
    obtain ⟨l,hl,e'⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨w,hw,eq⟩ := Option.bind_eq_some_iff.mp e'
    exact val_subConst (h _ _ hl) (h _ _ hw) eq
    exact seeFree _ _ _ _ _ ex
  | ADDI d r u =>
    simp only [effect,Option.some.injEq] at ok; subst z
    apply ordinary hf (by simp) (n := execInstrBr s (.ADDI d r u)) rfl
    apply tail _ q rfl
    apply h.set
    intro f e
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp e
    exact val_off (h _ _ hv) _
    simp only [extra,emit] at ex ⊢
    split at ex
    · rename_i e;subst d
      have wr := val_off (ptr_eq (r := r) h ex) u
      simp only [ite_true,see,play,List.foldl_cons,List.foldl_nil,tick,execInstrBr,
        view_pc,view_reg,MachineState.getReg_setPC,←wr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      rfl
    · rename_i h29
      rw [if_neg h29]
      split at ex
      · rename_i e;subst d
        have wr := val_off (ptr_eq (r := r) h ex) u
        simp only [ite_true,see,play,List.foldl_cons,List.foldl_nil,tick,execInstrBr,
          view_pc,view_reg,MachineState.getReg_setPC,←wr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
        rfl
      · rename_i h30
        rw [if_neg h30]
        split at ex
        · rename_i e;subst d
          have wr := val_off (ptr_eq (r := r) h ex) u
          simp only [ite_true,see,play,List.foldl_cons,List.foldl_nil,tick,execInstrBr,
            view_pc,view_reg,MachineState.getReg_setPC,←wr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
          rfl
        · rename_i e;rw [ite_eq_right e];exact seeFree _ _ _ _ _ ex
  | LUI d u =>
    simp only [effect,Option.some.injEq] at ok; subst z
    apply ordinary hf (by simp) (n := execInstrBr s (.LUI d u)) rfl
    apply tail _ q rfl
    apply h.set
    intro f e; cases e
    exact (val_con (word_lt _) _ _).symm
    exact seeFree _ _ _ _ _ ex
  | SRLI d r u =>
    simp only [effect,Option.some.injEq] at ok; subst z
    apply ordinary hf (by simp) (n := execInstrBr s (.SRLI d r u)) rfl
    apply tail _ q rfl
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
    exact seeFree _ _ _ _ _ ex
  | XOR d r j =>
    simp only [effect,Option.some.injEq] at ok; subst z
    apply ordinary hf (by simp) (n := execInstrBr s (.XOR d r j)) rfl
    apply tail _ q rfl
    exact h.set _ none _ _ (fun _ e => by contradiction)
    simp only [extra,decide_eq_true_eq] at ex
    obtain ⟨rfl,rfl,rfl⟩ := ex
    rfl
  | AND d r j =>
    simp only [effect,Option.some.injEq] at ok; subst z
    apply ordinary hf (by simp) (n := execInstrBr s (.AND d r j)) rfl
    apply tail _ q rfl
    exact h.set _ none _ _ (fun _ e => by contradiction)
    simp only [extra,Bool.and_eq_true,decide_eq_true_eq] at ex
    obtain ⟨⟨rfl,rfl⟩,hj⟩ := ex
    have e : BitVec.ofNat 64 ((ptr a j).val t i) = s.getReg j := by
      rw [←ptr_eq h hj,regs,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    simp only [emit,play,tick,List.foldl_cons,List.foldl_nil,e]
    rfl
  | LD d r u =>
    simp only [effect] at ok
    split at ok
    · rename_i mem
      cases ok
      have hmem : memoryArgumentsValid s (.LD d r u) = true :=
        addr_ok (u := u) (r := r) (w := 8) h ht hi mem
      apply ordinary hf (by simp) (n := execInstrBr s (.LD d r u)) (by simp [ordinaryStep,hmem])
      apply tail _ q rfl
      exact h.set _ none _ _ (fun _ e => by contradiction)
      obtain ⟨ea,al,hi'⟩ := addrFacts (w := 8) (u := u) (r := r) h ht hi mem
      simp only [extra,decide_eq_true_eq] at ex
      rcases ex with rfl|rfl|rfl <;>
        simp [execInstrBr,see,play,emit,tick,view_pc,view_reg,load64 s _ al hi',ea] <;> exact ⟨rfl,rfl,rfl⟩
    contradiction
  | LHU d r u =>
    simp only [effect] at ok
    split at ok
    · rename_i mem
      cases ok
      have hmem : memoryArgumentsValid s (.LHU d r u) = true :=
        addr_ok (u := u) (r := r) (w := 2) h ht hi mem
      apply ordinary hf (by simp) (n := execInstrBr s (.LHU d r u)) (by simp [ordinaryStep,hmem])
      apply tail _ q rfl
      exact h.set _ none _ _ (fun _ e => by contradiction)
      obtain ⟨ea,al,hi'⟩ := addrFacts (w := 2) (u := u) (r := r) h ht hi mem
      simp only [extra,decide_eq_true_eq] at ex
      subst d
      simp [execInstrBr,see,play,emit,tick,view_pc,view_reg,load16 s _ al hi',ea]
      exact ⟨rfl,rfl,rfl⟩
    contradiction
  | SH r d u =>
    simp only [effect] at ok
    split at ok
    · rename_i mem
      cases ok
      have hmem : memoryArgumentsValid s (.SH r d u) = true :=
        addr_ok (u := u) (r := r) (w := 2) h ht hi mem
      apply ordinary hf (by simp) (n := execInstrBr s (.SH r d u)) (by simp [ordinaryStep,hmem])
      apply tail _ q rfl
      exact h.same (fun r => by simp [execInstrBr,getReg_setHalfword])
      obtain ⟨ea,al,hi'⟩ := addrFacts (w := 2) (u := u) (r := r) h ht hi mem
      have ed := ptr_eq (r := d) h ex
      have wr : (s.getReg d).truncate 16 = BitVec.ofNat 16 ((ptr a d).val t i) := by
        rw [←ed];rfl
      simp only [execInstrBr,see,MachineState.getReg_setPC,getReg_setHalfword,play,List.foldl_cons,List.foldl_nil,
        tick,emit,view_pc,store16 _ _ _ al hi',ea,wr]
    contradiction
  | SD r d u =>
    simp only [effect] at ok
    split at ok
    · rename_i mem
      cases ok
      have hmem : memoryArgumentsValid s (.SD r d u) = true :=
        addr_ok (u := u) (r := r) (w := 8) h ht hi mem
      apply ordinary hf (by simp) (n := execInstrBr s (.SD r d u)) (by simp [ordinaryStep,hmem])
      apply tail _ q rfl
      exact h.same (fun r => by simp [execInstrBr,getReg_setMem])
      obtain ⟨ea,al,hi'⟩ := addrFacts (w := 8) (u := u) (r := r) h ht hi mem
      simp only [extra,decide_eq_true_eq] at ex
      rcases ex with rfl|rfl|rfl <;>
        simp [execInstrBr,see,play,emit,tick,view_pc,getReg_setMem,store64 s _ _ al hi',ea]
    contradiction
  | SW r d u =>
    simp only [effect] at ok
    split at ok
    · rename_i mem
      cases ok
      have hmem : memoryArgumentsValid s (.SW r d u) = true :=
        addr_ok (u := u) (r := r) (w := 4) h ht hi mem
      apply ordinary hf (by simp) (n := execInstrBr s (.SW r d u)) (by simp [ordinaryStep,hmem])
      apply tail _ q rfl
      exact h.same (fun r => by simp [execInstrBr,getReg_setWord32])
      obtain ⟨ea,al,hi'⟩ := addrFacts (w := 4) (u := u) (r := r) h ht hi mem
      simp only [extra,decide_eq_true_eq] at ex
      subst d;
        simp [execInstrBr,see,play,emit,tick,view_pc,getReg_setWord32,store32 s _ _ al hi',ea]
    contradiction
  | _ => simp [effect] at ok


end C20A
