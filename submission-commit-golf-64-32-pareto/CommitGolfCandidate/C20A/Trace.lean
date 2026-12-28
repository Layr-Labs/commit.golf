import CommitGolfCandidate.C20A.Trail

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! The affine effect from C19-B checks control, alignment and bounds.
An extra check excludes instructions outside the payload language. -/
def ptr (a : Env) (r : Reg) : F := (get a r).getD (con 0)

def freeReg (d : Reg) := decide (d ≠ .x29 ∧ d ≠ .x30 ∧ d ≠ .x7)
def extra (a : Env) : Instr → Bool
  | .ADD d _ _ | .SUB d _ _ | .LUI d _ | .SRLI d _ _ => freeReg d
  | .ADDI d r _ => if d = .x29 then (get a r).isSome else
      if d = .x30 then (get a r).isSome else if d = .x7 then (get a r).isSome else freeReg d
  | .LD d _ _ | .SD _ d _ => decide (d = .x7 ∨ d = .x29 ∨ d = .x30)
  | .LHU d _ _ | .SW _ d _ => decide (d = .x7)
  | .SH _ d _ => (get a d).isSome
  | .XOR d r j => decide (d = .x30 ∧ r = .x30 ∧ j = .x29)
  | .AND d r j => decide (d = .x7 ∧ r = .x7) && (get a j).isSome
  | _ => true

def emit (x y : Nat) (a : Env) : Instr → List Act
  | .ECALL => if prep x y 0 a then [.hash (ptr a .x10) (ptr a .x12)]
      else if prep x y 1 a then [.perm (ptr a .x10) (ptr a .x12)] else [.coin (ptr a .x10)]
  | .ADDI d r u => if d = .x29 then [.set29 ((ptr a r).off u)] else
      if d = .x30 then [.set30 ((ptr a r).off u)] else if d = .x7 then [.set7 ((ptr a r).off u)] else []
  | .LD d r u => let f := (ptr a r).off u
                  if d = .x7 then [.ld7 f] else if d = .x29 then [.ld29 f] else [.ld30 f]
  | .SD r d u => let f := (ptr a r).off u
                  if d = .x7 then [.sd7 f] else if d = .x29 then [.sd29 f] else [.sd30 f]
  | .LHU _ r u => [.lh7 ((ptr a r).off u)]
  | .SW r _ u => [.sw7 ((ptr a r).off u)]
  | .SH r d u => [.sh ((ptr a r).off u) (ptr a d)]
  | .XOR .. => [.xor]
  | .AND _ _ j => [.mask (ptr a j)]
  | _ => []

theorem ptr_eq {a : Env} {s : MachineState} {t i : Nat} {r : Reg}
    (h : Fit a t i s) (ok : (get a r).isSome = true) : regs s r = (ptr a r).val t i := by
  obtain ⟨v,e⟩ := Option.isSome_iff_exists.mp ok
  simpa only [ptr,e,Option.getD_some] using h r v e

theorem addrFacts {a : Env} {s : MachineState} {x y t i w : Nat} {r : Reg} {u : BitVec 12}
    (h : Fit a t i s) (ht : t ≤ x) (hi : i ≤ y) (ok : addr x y w a r u = true) :
    (s.getReg r + signExtend12 u).toNat = ((ptr a r).off u).val t i ∧
    (s.getReg r + signExtend12 u).toNat % w = 0 ∧
    (s.getReg r + signExtend12 u).toNat + w ≤ 68719476736 := by
  unfold addr at ok
  cases e : get a r with
  | none => simp [e] at ok
  | some v =>
    rw [e] at ok
    rw [val_off (h r v e),ptr,e,Option.getD_some]
    exact ⟨rfl,aligned_sound (f := v.off u) (w := w) (len := w) ht hi ok⟩

theorem seeSame {s n : MachineState} (q : Nat) (m : Mem)
    (reg : ∀ r, n.getReg r = s.getReg r) (eq : view n = m) :
    see n q = {see s q with m := m} := by simp only [see,reg,eq]

theorem sysTrace {a : Env} {s : MachineState} {x y t i c q : Nat} {z : Result} {b : Ctx}
    (h : Fit a t i s) (ht : t ≤ x) (hi : i ≤ y)
    (hf : fetch img s = some (.base .ECALL)) (ok : syscall x y a = some z)
    (tail : ∀ n j, n.pc = s.pc + 4 → Fit z.env t i n →
      see n j = play b t i (see s q) (emit x y a .ECALL) → Runs b n c j) :
    Runs b s (z.cycles+c) q := by
  unfold syscall at ok
  simp only [emit] at tail
  split at ok
  · rename_i h₀;cases ok
    rw [ite_eq_left h₀] at tail
    simp only [prep,Bool.and_eq_true,decide_eq_true_eq] at h₀
    obtain ⟨⟨⟨⟨tag,kind⟩,len⟩,src⟩,dst⟩ := h₀
    have l := any_sound h ht hi src
    have r := any_sound h ht hi dst
    have a₀ := ptr_eq h (r := .x10) (by cases e : get a .x10 <;> simp_all only [Option.any_none,Option.isSome_some,Bool.false_eq_true])
    have a₂ := ptr_eq h (r := .x12) (by cases e : get a .x12 <;> simp_all only [Option.any_none,Option.isSome_some,Bool.false_eq_true])
    have kd := h.fixed kind (by decide)
    have sz := h.fixed len (by decide)
    change regs s .x11 = 64 at sz
    change regs s .x10 % 8 = 0 ∧ regs s .x10 + 64 ≤ 68719476736 at l
    change regs s .x12 % 8 = 0 ∧ regs s .x12 + 32 ≤ 68719476736 at r
    unfold regs at kd sz l r a₀ a₂
    let u : PublicSpec.Domain := .inl (rd (view s) (s.getReg .x10).toNat 512)
    have hu : oracleInput s = some u := by
      unfold oracleInput
      rw [kd]
      simp [rangeValid,sz,l.1,r.1,COMPRESSION_INPUT_LENGTH,COMPRESSION_OUTPUT_LENGTH,
        MEMORY_BYTES,l.2,r.2,u,read_view s _ _ l.2]
    apply publicRun hf (h.fixed tag (by decide)) hu (by change 0<8;decide)
    obtain ⟨pc,reg⟩ := after_reply s (s.getReg .x12) u (b.o.answer (m := Id) u)
    apply tail _ _ pc (h.same reg)
    apply seeSame _ _ reg
    change view (writeBits s (s.getReg .x12) (b.o.compression (rd (view s) (s.getReg .x10).toNat 512))) =
      put (view s) ((ptr a .x12).val t i) (b.o.compression (rd (view s) ((ptr a .x10).val t i) 512))
    rw [write_view _ _ _ (by decide) (by unfold COMPRESSION_OUTPUT_LENGTH; omega),a₀,a₂]
  split at ok
  · rename_i h₀ h₁;cases ok
    rw [ite_eq_right h₀,ite_eq_left h₁] at tail
    simp only [prep,Bool.and_eq_true,decide_eq_true_eq] at h₁
    obtain ⟨⟨⟨⟨tag,kind⟩,len⟩,src⟩,dst⟩ := h₁
    have l := any_sound h ht hi src
    have r := any_sound h ht hi dst
    have a₀ := ptr_eq h (r := .x10) (by cases e : get a .x10 <;> simp_all only [Option.any_none,Option.isSome_some,Bool.false_eq_true])
    have a₂ := ptr_eq h (r := .x12) (by cases e : get a .x12 <;> simp_all only [Option.any_none,Option.isSome_some,Bool.false_eq_true])
    have kd := h.fixed kind (by decide)
    have sz := h.fixed len (by decide)
    change regs s .x11 = 200 at sz
    change regs s .x10 % 8 = 0 ∧ regs s .x10 + 200 ≤ 68719476736 at l
    change regs s .x12 % 8 = 0 ∧ regs s .x12 + 200 ≤ 68719476736 at r
    unfold regs at kd sz l r a₀ a₂
    let u : PublicSpec.Domain := .inr (.inl (rd (view s) (s.getReg .x10).toNat 1600))
    have hu : oracleInput s = some u := by
      unfold oracleInput
      rw [kd]
      simp [rangeValid,sz,l.1,r.1,PERMUTATION_WIDTH,
        MEMORY_BYTES,l.2,r.2,u,read_view s _ _ l.2]
    apply publicRun hf (h.fixed tag (by decide)) hu (by change 0<30;decide)
    obtain ⟨pc,reg⟩ := after_reply s (s.getReg .x12) u (b.o.answer (m := Id) u)
    apply tail _ _ pc (h.same reg)
    apply seeSame _ _ reg
    change view (writeBits s (s.getReg .x12) (b.o.permutation (rd (view s) (s.getReg .x10).toNat 1600))) =
      put (view s) ((ptr a .x12).val t i) (b.o.permutation (rd (view s) ((ptr a .x10).val t i) 1600))
    rw [write_view _ _ _ (by decide) (by unfold PERMUTATION_WIDTH; omega),a₀,a₂]
  split at ok
  · rename_i h₀ h₁ h₂;cases ok
    rw [ite_eq_right h₀,ite_eq_right h₁] at tail
    simp only [coins,Bool.and_eq_true,decide_eq_true_eq] at h₂
    obtain ⟨⟨tag,len⟩,src⟩ := h₂
    have l := any_sound h ht hi src
    have a₀ := ptr_eq h (r := .x10) (by cases e : get a .x10 <;> simp_all only [Option.any_none,Option.isSome_some,Bool.false_eq_true])
    have valid : randomArgumentsValid s = true := by
      simp only [randomArgumentsValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq]
      change regs s .x10 % 8 = 0 ∧ regs s .x10 + regs s .x11 ≤ MEMORY_BYTES
      rw [h.fixed len (by decide)]
      exact l
    apply privateRun hf (h.fixed tag (by decide)) (h.fixed len (by decide)) valid
    obtain ⟨pc,reg⟩ := after_bits s (s.getReg .x10) (b.w (q+1) ++ b.w q)
    apply tail _ _ pc (h.same reg)
    unfold regs at a₀ l
    simp only [play,List.foldl_cons,List.foldl_nil,tick,see,reg,
      write_view s (s.getReg .x10) (b.w (q+1) ++ b.w q) (by decide : 256%8=0) (by omega),a₀]
  contradiction

end C20A
