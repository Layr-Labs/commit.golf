import CommitGolfCandidate.C20B.Fixed

/-! `SegR`: a `Seg` (budget, all fuels and oracles) that is also a fixed-oracle value cut
(`C20B.FixedCut`) for every oracle, so the same machine proof serves both the cost bound
and the output meaning. -/

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 GradedParent
set_option autoImplicit false

def SegR (s : MachineState) (c q : Nat) (post : MachineState → Prop) : Prop :=
  Seg s c q post ∧ ∀ o, ∃ n, C20B.FixedCut o s n c q post

variable {s t : MachineState} {c q a b : Nat} {P Q : MachineState → Prop}

theorem SegR.refl (h : P s) : SegR s 0 0 P :=
  ⟨Seg.refl h, fun _ => ⟨0, s, h, fun _ => by simp [Execution.charge]⟩⟩

theorem SegR.bind (h : SegR s c q P) (k : ∀ n, P n → SegR n a b Q) : SegR s (c+a) (q+b) Q := by
  refine ⟨h.1.bind (fun n hn => (k n hn).1), fun o => ?_⟩
  obtain ⟨m, t, ht, run⟩ := h.2 o
  obtain ⟨m', v, hv, run'⟩ := (k t ht).2 o
  refine ⟨m+m', v, hv, fun fuel => ?_⟩
  rw [show fuel + (m+m') = (fuel+m')+m by omega, run, run']
  simp [Execution.charge, Nat.add_assoc]

theorem SegR.imp (h : SegR s c q P) (k : ∀ n, P n → Q n) : SegR s c q Q :=
  ⟨h.1.imp k, fun o => let ⟨m, hm⟩ := h.2 o; ⟨m, hm.imp k⟩⟩

theorem ordR {p : Nat} {i : Instr} (pc : At p s) (op : atWord p = some i)
    (ne : i ≠ .ECALL) (st : ordinaryStep s (.base i) = some t)
    (cost : instructionCycles (.base i) = c) (pos : 1 ≤ c) (h : P t) :
    SegR s c 0 P :=
  ⟨ord pc op ne st cost pos h, fun o => ⟨1, by
    subst cost; exact (C20B.fixedOrd (o := o) pc op ne st).imp (fun _ e => e ▸ h)⟩⟩

theorem straightR {p : Nat} {l : List Instr} (pc : At p s) (code : covers p l = true)
    (ok : linearOK s l) : SegR s (price l) 0 (fun n => At (p+l.length) n ∧ n = seq s l) :=
  ⟨straight pc code ok, fun o => ⟨l.length, C20B.fixedStraight pc code ok⟩⟩

theorem SegR.seg (h : SegR s c q P) : Seg s c q P := h.1

end C19B.Op
