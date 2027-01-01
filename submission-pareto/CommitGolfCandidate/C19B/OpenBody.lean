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
  x14 : t.getReg .x14 = s.getReg .x14
  x17 : t.getReg .x17 = s.getReg .x17
  hi : Hi t = Hi s

theorem Rest.trans {s t v : MachineState} (a : Rest s t) (b : Rest t v) : Rest s v :=
  ⟨a.frame.trans b.frame,b.x5.trans a.x5,b.x9.trans a.x9,b.x16.trans a.x16,
   b.x18.trans a.x18,b.x20.trans a.x20,b.x21.trans a.x21,b.x25.trans a.x25,b.x28.trans a.x28,
   b.x14.trans a.x14,b.x17.trans a.x17,b.hi.trans a.hi⟩
theorem Stable.rest {s t : MachineState} (a : Stable s t) : Rest s t :=
  ⟨a.frame,a.x5,a.x9,a.x16,a.x18,a.x20,a.x21,a.x25,a.x28,a.x14,a.x17,a.hi⟩

/-- The loop constants, set once before the record loop: the heap base offset by one
node (`x17`, so a sibling address is one `XOR`), the 48-bit tag mask (`x14`), and in `Hi` the salt
residue constants `x29 = 11`, `x31 = 4095` and the field constants `x30`, `x7`. -/
def Consts (s : MachineState) : Prop :=
  s.getReg .x17 = 8589934624 ∧ s.getReg .x14 = 281474976710655 ∧
    s.getReg .x29 = 11#64 ∧ s.getReg .x31 = 4095#64 ∧ s.getReg .x30 = 16777216#64 ∧
    s.getReg .x7 = 26#64

theorem Consts.pc {s : MachineState} (h : Consts s) (x : Word) : Consts (s.setPC x) := h

theorem Consts.move {s t : MachineState} (h : Consts s) (r : Rest s t) : Consts t := by
  have e29 : t.getReg .x29 = s.getReg .x29 :=
    congrArg (fun h : Word × Word × Word × Word × Word × Word => h.2.1) r.hi
  have e31 : t.getReg .x31 = s.getReg .x31 :=
    congrArg (fun h : Word × Word × Word × Word × Word × Word => h.2.2.1) r.hi
  have e30 : t.getReg .x30 = s.getReg .x30 :=
    congrArg (fun h : Word × Word × Word × Word × Word × Word => h.2.2.2.2.1) r.hi
  have e7 : t.getReg .x7 = s.getReg .x7 :=
    congrArg (fun h : Word × Word × Word × Word × Word × Word => h.2.2.2.2.2) r.hi
  exact ⟨r.x17.trans h.1,r.x14.trans h.2.1,e29.trans h.2.2.1,e31.trans h.2.2.2.1,
    e30.trans h.2.2.2.2.1,e7.trans h.2.2.2.2.2⟩

theorem Consts.x29 {s : MachineState} (k : Consts s) : s.getReg .x29 = 11#64 := k.2.2.1
theorem Consts.x31 {s : MachineState} (k : Consts s) : s.getReg .x31 = 4095#64 := k.2.2.2.1
theorem Consts.x30 {s : MachineState} (k : Consts s) : s.getReg .x30 = 16777216#64 := k.2.2.2.2.1
theorem Consts.x7 {s : MachineState} (k : Consts s) : s.getReg .x7 = 26#64 := k.2.2.2.2.2


def Space (a n : Nat) : Prop :=
  34359738368 ≤ a ∧ a+n+40 ≤ 68719476736 ∧ a%8=0

theorem Space.front {a n : Nat} (h : Space a n) : Window a :=
  ⟨h.1,by have := h.2.1; omega,h.2.2⟩

theorem Space.next {a n : Nat} (h : Space a n) (d r : Nat)
    (bound : d+r ≤ n) (align : d%8=0) : Space (a+d) r := by
  obtain ⟨x,y,z⟩ := h; exact ⟨by omega,by omega,by omega⟩

def RecordBody : Prop :=
  ∀ {s : MachineState} {a b u i : Nat}, At 2947 s → Cursor a b u s →
   s.getReg .x5 = 0 → s.getReg .x9 = 8589934592 → s.getReg .x28 = 9126805504 →
   s.getReg .x18 = bv i → Readable i → (s.getMem (s.getReg .x18)).toNat < 16777216 →
   Consts s → u < 64 → Space a 392 → Space b 80 →
   ∃ d, d ≤ 829+5*((u+575)/64) ∧ Seg s d 59 (fun v => At 3425 v ∧ Rest s v ∧
      Cursor a (b+8*((u+575)/64)) ((u+575)%64) v)

end C19B.Op
