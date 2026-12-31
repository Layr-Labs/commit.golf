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
node (`x17`, so a sibling address above height 6 is one `XOR`), the 46-bit remainder mask (`x14`)
and `Hi`: the block stride 92160 (`x4`), the pair stride with bit 63 set, the first digest address, the
address of block 0's even height-6 root (`x8`), the leaf heap offset and a shift constant. -/
def Consts (s : MachineState) : Prop :=
  s.getReg .x17 = 4311744544 ∧ s.getReg .x14 = 70368744177663 ∧
    Hi s = (92160#64, 9223372036854776016#64, 4848615600#64, 4848661456#64, 16777216#64, 26#64)

theorem Consts.pc {s : MachineState} (h : Consts s) (x : Word) : Consts (s.setPC x) :=
  ⟨h.1,h.2.1,h.2.2⟩

theorem Consts.move {s t : MachineState} (h : Consts s) (r : Rest s t) : Consts t :=
  ⟨r.x17.trans h.1,r.x14.trans h.2.1,r.hi.trans h.2.2⟩

theorem Consts.x29 {s : MachineState} (k : Consts s) : s.getReg .x29 = 9223372036854776016#64 :=
  congrArg (fun h : Word × Word × Word × Word × Word × Word => h.2.1) k.2.2
theorem Consts.x31 {s : MachineState} (k : Consts s) : s.getReg .x31 = 4848615600#64 :=
  congrArg (fun h : Word × Word × Word × Word × Word × Word => h.2.2.1) k.2.2
theorem Consts.x4 {s : MachineState} (k : Consts s) : s.getReg .x4 = 92160#64 :=
  congrArg (fun h : Word × Word × Word × Word × Word × Word => h.1) k.2.2
theorem Consts.x8 {s : MachineState} (k : Consts s) : s.getReg .x8 = 4848661456#64 :=
  congrArg (fun h : Word × Word × Word × Word × Word × Word => h.2.2.2.1) k.2.2
theorem Consts.x30 {s : MachineState} (k : Consts s) : s.getReg .x30 = 16777216#64 :=
  congrArg (fun h : Word × Word × Word × Word × Word × Word => h.2.2.2.2.1) k.2.2
theorem Consts.x7 {s : MachineState} (k : Consts s) : s.getReg .x7 = 26#64 :=
  congrArg (fun h : Word × Word × Word × Word × Word × Word => h.2.2.2.2.2) k.2.2


def Space (a n : Nat) : Prop :=
  34359738368 ≤ a ∧ a+n+40 ≤ 68719476736 ∧ a%8=0

theorem Space.front {a n : Nat} (h : Space a n) : Window a :=
  ⟨h.1,by have := h.2.1; omega,h.2.2⟩

theorem Space.next {a n : Nat} (h : Space a n) (d r : Nat)
    (bound : d+r ≤ n) (align : d%8=0) : Space (a+d) r := by
  obtain ⟨x,y,z⟩ := h; exact ⟨by omega,by omega,by omega⟩

def RecordBody : Prop :=
  ∀ {s : MachineState} {a b u i : Nat}, At 3014 s → Cursor a b u s →
   s.getReg .x5 = 0 → s.getReg .x9 = 4311744512 → s.getReg .x28 = 9223372036854775976 →
   s.getReg .x18 = bv i → Readable i → (s.getMem (s.getReg .x18)).toNat < 16777216 →
   Consts s → u < 64 → Space a 392 → Space b 80 →
   ∃ d, d ≤ 543+5*((u+575)/64) ∧ Seg s d 29 (fun v => At 3422 v ∧ Rest s v ∧
      Cursor a (b+8*((u+575)/64)) ((u+575)%64) v)

end C19B.Op
