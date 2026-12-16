import CommitGolfCandidate.C19B.OpenFinish

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Frame for one full path record. It deliberately leaves the salt, sibling
values, carry word and scratch memory unrestricted. Only lengths and control
are used for the execution budget. -/
structure Rest (s t : MachineState) : Prop where
  frame : Protect s t
  x5 : t.getReg .x5 = s.getReg .x5
  x9 : t.getReg .x9 = s.getReg .x9
  x16 : t.getReg .x16 = s.getReg .x16
  x18 : t.getReg .x18 = s.getReg .x18
  x20 : t.getReg .x20 = s.getReg .x20
  x21 : t.getReg .x21 = s.getReg .x21
  x25 : t.getReg .x25 = s.getReg .x25
  x28 : t.getReg .x28 = s.getReg .x28

theorem Rest.trans {s t v : MachineState} (a : Rest s t) (b : Rest t v) : Rest s v :=
  ⟨a.frame.trans b.frame,b.x5.trans a.x5,b.x9.trans a.x9,b.x16.trans a.x16,
   b.x18.trans a.x18,b.x20.trans a.x20,b.x21.trans a.x21,b.x25.trans a.x25,b.x28.trans a.x28⟩
theorem Stable.rest {s t : MachineState} (a : Stable s t) : Rest s t :=
  ⟨a.frame,a.x5,a.x9,a.x16,a.x18,a.x20,a.x21,a.x25,a.x28⟩

def Space (a n : Nat) : Prop :=
  34359738368 ≤ a ∧ a+n+40 ≤ 68719476736 ∧ a%8=0

theorem Space.front {a n : Nat} (h : Space a n) : Window a :=
  ⟨h.1,by have := h.2.1; omega,h.2.2⟩

theorem Space.next {a n : Nat} (h : Space a n) (d r : Nat)
    (bound : d+r ≤ n) (align : d%8=0) : Space (a+d) r := by
  obtain ⟨x,y,z⟩ := h; exact ⟨by omega,by omega,by omega⟩

def RecordBody : Prop :=
  ∀ {s : MachineState} {a b u i : Nat}, At 4396 s → Cursor a b u s →
   s.getReg .x5 = 0 → s.getReg .x9 = 8589934592 → s.getReg .x28 = 9126805504 →
   s.getReg .x18 = bv i → Readable i → (s.getMem (s.getReg .x18)).toNat < 16777216 →
   u < 64 → Space a 416 → Space b 80 →
   Seg s (1176+5*((u+610)/64)) 63 (fun v => At 4859 v ∧ Rest s v ∧
      Cursor (a+416) (b+8*((u+610)/64)) ((u+610)%64) v)

end C19B.Op
