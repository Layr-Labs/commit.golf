import CommitGolfCandidate.C20Q.Height
namespace C20Q
open C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open GradedParent.C2

def slot (i : Index) (k : Nat) : Nat :=
  if k = 0 then (1-i.val%2)*184+120 else 128

def sibling (f : Nat → Digest) (i : Index) (k : Nat) : Nat × Digest :=
  (GradedParent.P93.levelWidth93 k, f (nodeAt i.val k ^^^ 1))

structure Path (f : Nat → Digest) (i : Index) (k p A Q : Nat) (fs : Fields) (s : MachineState) : Prop where
  pc : At p s
  x19 : s.getReg .x19 = bv i.val
  x26 : s.getReg .x26 = bv (slot i k)
  x15 : s.getReg .x15 = bv A
  x22 : s.getReg .x22 = bv (8*(Q/64))
  x23 : s.getReg .x23 = bv (Q%64)
  x5 : s.getReg .x5 = 0
  x11 : s.getReg .x11 = 64
  x13 : s.getReg .x13 = 0
  pad : k ≠ 0 → PadOK s
  decode : Decoder s A Q fs
  value : nw s (slot i k) 4 = (f (nodeAt i.val k)).toNat

structure LevelFrame (s t : MachineState) : Prop where
  reg : ∀ q, Kept q → t.getReg q = s.getReg q
  mem : ∀ a, a%8=0 → a+8 ≤ W64 → 192 ≤ a → t.getMem (bv a) = s.getMem (bv a)

theorem LevelFrame.trans {s t u : MachineState} (a : LevelFrame s t) (b : LevelFrame t u) :
    LevelFrame s u :=
  ⟨fun q h => (b.reg q h).trans (a.reg q h),
   fun n h l r => (b.mem n h l r).trans (a.mem n h l r)⟩

theorem _root_.C20E.Decoder.room {s : MachineState} {A Q : Nat} {fs : Fields} (h : Decoder s A Q fs) (present : 128 ≤ (fastBits fs).length) :
    32768 ≤ A ∧ A+32 ≤ 68719476736 ∧ 32768*8 ≤ Q ∧ 8*(Q/64)+16 ≤ 68719476736 := by
  have a := h.sep
  have b := h.lim
  have c := h.low
  unfold proofBase at c
  omega

def Advance (o : Oracle) (f : Nat → Digest) (i : Index)
    (p k p' k' : Nat) (xs : Fields) : Prop :=
  ∀ {s A Q fs}, Path f i k p A Q (xs ++ fs) s →
    ∃ t L, Reach o s t L ∧ LevelFrame s t ∧
      Path f i k' p' (A+8*widths (· / 64) xs) (Q+widths (· % 64) xs) fs t

theorem Advance.trans {o : Oracle} {f : Nat → Digest} {i : Index}
    {p k p' k' p'' k'' : Nat} {xs ys : Fields}
    (a : Advance o f i p k p' k' xs) (b : Advance o f i p' k' p'' k'' ys) :
    Advance o f i p k p'' k'' (xs++ys) := by
  intro s A Q fs g
  rw [List.append_assoc] at g
  obtain ⟨t,L,r,e,u⟩ := a g
  obtain ⟨v,M,r',e',w⟩ := b u
  refine ⟨v,_,r.trans r',e.trans e',?_⟩
  rw [widths_append,widths_append,Nat.mul_add,← Nat.add_assoc,← Nat.add_assoc]
  exact w

theorem next_level {f : Nat → Digest} {i : Index} {k p p' A Q : Nat}
    {s t : MachineState} {fs : Fields}
    (g : Path f i k p A Q ([sibling f i k]++fs) s)
    (pc : At p' t) (value : nw t 128 4 = (f (nodeAt i.val (k+1))).toNat)
    (x26 : t.getReg .x26 = bv 128)
    (x15 : t.getReg .x15 = bv (A+8*(GradedParent.P93.levelWidth93 k/64)))
    (x22 : t.getReg .x22 = bv (8*((Q+GradedParent.P93.levelWidth93 k%64)/64)))
    (x23 : t.getReg .x23 = bv ((Q+GradedParent.P93.levelWidth93 k%64)%64))
    (pad : PadOK t) (fr : LevelFrame s t) :
    LevelFrame s t ∧ Path f i (k+1) p' (A+8*widths (· / 64) [sibling f i k])
      (Q+widths (· % 64) [sibling f i k]) fs t := by
  refine ⟨fr,pc,?_,?_,?_,?_,?_,?_,?_,?_,fun _ => pad,?_,?_⟩
  · exact (fr.reg _ (by unfold Kept;decide)).trans g.x19
  · simpa [slot] using x26
  · simpa [widths,sibling] using x15
  · simpa [widths,sibling] using x22
  · simpa [widths,sibling] using x23
  · exact (fr.reg _ (by unfold Kept;decide)).trans g.x5
  · exact (fr.reg _ (by unfold Kept;decide)).trans g.x11
  · exact (fr.reg _ (by unfold Kept;decide)).trans g.x13
  · exact g.decode.drop.move fun a h l r => fr.mem a h l (by unfold proofBase at r;omega)
  · simpa [slot] using value

end C20Q
