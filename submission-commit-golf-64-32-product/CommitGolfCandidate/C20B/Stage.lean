import CommitGolfCandidate.C20B.Copies
import CommitGolfCandidate.C20B.InverseCut

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


/-- A record stage preserves both the frontier halfwords and every
trapdoor and position word. Scratch memory can be overwritten. -/
structure Frame (s t : MachineState) : Prop where
  rest : Rest s t
  mem : ∀ x : Word, 8192 ≤ x.toNat → x.toNat < proofBase → t.mem x = s.mem x

theorem Frame.trans {s t v : MachineState} (h : Frame s t) (g : Frame t v) : Frame s v :=
  ⟨h.rest.trans g.rest,fun x l u => (g.mem x l u).trans (h.mem x l u)⟩

theorem Frame.stored {td : TD} {s t : MachineState} (h : Frame s t) (g : Stored td s) :
    Stored td t := g.frame fun x l u => h.mem x (by omega) (by unfold proofBase;omega)

theorem Copied.frame {s t : MachineState} {a b u y n : Nat} (h : Copied s t a b u y n)
    (lo : proofBase ≤ a) : Frame s t :=
  ⟨h.stable.rest, fun x _ u => h.keep x (Or.inl (u.trans_le lo))⟩

def Stage (o : Oracle) (td : TD) (P Q : MachineState → Prop) (p q : Nat) (more : Fields) : Prop :=
  ∀ {s : MachineState} {b : Nat} {fs : Fields}, At p s → P s → Stored td s →
    Streams s b fs → Room b (fs++more) →
    Reaches o s (fun t => At q t ∧ Q t ∧ Frame s t ∧ Streams t b (fs++more))

theorem Stage.join {o : Oracle} {td : TD} {P Q R : MachineState → Prop} {p q z : Nat}
    {l r : Fields} (h : Stage o td P Q p q l) (g : Stage o td Q R q z r) :
    Stage o td P R p z (l++r) := by
  intro s b fs pc pre stored stream room
  rw [← List.append_assoc] at room ⊢
  refine (h pc pre stored stream room.left).bind ?_
  rintro t ⟨pt,qt,fr,wt⟩
  apply (g pt qt (fr.stored stored) wt room).imp
  rintro v ⟨pv,rv,gv,wv⟩
  exact ⟨pv,rv,fr.trans gv,wv⟩

def sibling (td : TD) (o : Oracle) (i : Index) (h : Nat) : Nat × Digest :=
  (levelWidth h, if h = 0 then leaves (sparse td) (mate i)
    else nodes (sparse td) o.compression (((LENGTH+i.val)/2^h) ^^^ 1))

def saltField (td : TD) (o : Oracle) (i : Index) : Nat × Digest :=
  (128,(recoverSalt (sparse td) (perm o) i).setWidth 256)

structure Chosen (i : Index) (s : MachineState) : Prop where
  env : WithIndex s
  idx : s.getReg .x19 = bv i.val

theorem Chosen.stable {s v : MachineState} {i : Index} (h : Chosen i s) (f : Stable s v) :
    Chosen i v := ⟨h.env.stable f,f.x19.trans h.idx⟩

def OnPair (i : Index) (s : MachineState) : Prop :=
  Chosen i s ∧ s.getReg .x26 = bv (8589934592+pairAt i) ∧
    s.getReg .x27 = bv (8589934592+pairAt i-32*(i.val%2))

structure Incoming (i : Index) (addr : Nat) (s : MachineState) : Prop where
  tag : s.getReg .x5 = 0
  trap : s.getReg .x9 = 8589934592
  pairs : s.getReg .x28 = 9126805504
  loc : s.getReg .x18 = bv addr
  valid : Readable addr
  value : wordAt s addr = bv i.val


def StageD (d : Nat) (o : Oracle) (td : TD) (P Q : MachineState → Prop) (p q : Nat) (more : Fields) : Prop :=
  ∀ {s : MachineState} {a0 b : Nat} {fs : Fields}, At p s → P s → Stored td s →
    s.getReg .x15 = bv a0 → proofBase ≤ a0 → a0 + d = fastEnd fs → Streams (shiftF d s) b fs → Room b (fs++more) →
    Reaches o s (fun t => At q t ∧ Q t ∧ Frame s t ∧ t.getReg .x15 = bv a0 ∧
      Streams (shiftF (d + 8 * widths (· / 64) more) t) b (fs++more))

theorem StageD.join {d d2 : Nat} {o : Oracle} {td : TD} {P Q R : MachineState → Prop} {p q z : Nat}
    {l r : Fields} (h : StageD d o td P Q p q l) (g : StageD d2 o td Q R q z r)
    (hd2 : d + 8 * widths (· / 64) l = d2 := by simp [widths, sibling, levelWidth]) :
    StageD d o td P R p z (l++r) := by
  subst d2
  intro s a0 b fs pc pre stored f0 hlo ha0 stream room
  rw [← List.append_assoc] at room ⊢
  refine (h pc pre stored f0 hlo ha0 stream room.left).bind ?_
  rintro t ⟨pt,qt,fr,ft,wt⟩
  have ha1 : a0 + (d + 8 * widths (· / 64) l) = fastEnd (fs ++ l) := by
    rw [fastEnd_append]; omega
  apply (g pt qt (fr.stored stored) ft hlo ha1 wt room).imp
  rintro v ⟨pv,rv,gv,fv,wv⟩
  rw [widths_append, Nat.mul_add, ← Nat.add_assoc]
  exact ⟨pv,rv,fr.trans gv,fv,wv⟩

theorem StageD.mono {d : Nat} {o : Oracle} {td : TD} {P Q P' Q' : MachineState → Prop} {p q : Nat} {l : Fields}
    (h : StageD d o td P Q p q l) (f : ∀ s, P' s → P s) (g : ∀ s, Q s → Q' s) :
    StageD d o td P' Q' p q l := by
  intro s a0 b fs pc pre stored f0 hlo ha0 stream room
  apply (h pc (f s pre) stored f0 hlo ha0 stream room).imp
  rintro t ⟨pt,qt,fr,ft,wt⟩
  exact ⟨pt,g t qt,fr,ft,wt⟩

end C20B
