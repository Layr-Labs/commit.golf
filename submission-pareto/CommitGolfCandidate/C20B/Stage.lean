import CommitGolfCandidate.C20B.Copies
import CommitGolfCandidate.C20B.Storage

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open CommitGolfCandidate.Graft
open CommitGolfCandidate.Permutation.NonceChain (Key)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


/-- A record stage preserves both the frontier halfwords and every
trapdoor and position word. Scratch memory can be overwritten. -/
structure Frame (s t : MachineState) : Prop where
  rest : Rest s t
  mem : ∀ x : Word, 8192 ≤ x.toNat → x.toNat < proofBase → t.mem x = s.mem x
  /-- The key block at 344..535 (behind the counter word at 336) is kept. -/
  low : ∀ x : Word, 344 ≤ x.toNat → x.toNat < 536 → t.mem x = s.mem x

theorem Frame.trans {s t v : MachineState} (h : Frame s t) (g : Frame t v) : Frame s v :=
  ⟨h.rest.trans g.rest,fun x l u => (g.mem x l u).trans (h.mem x l u),
    fun x l u => (g.low x l u).trans (h.low x l u)⟩

theorem Frame.stored {td : TD} {s t : MachineState} (h : Frame s t) (g : Stored td s) :
    Stored td t := g.frame fun x l u => h.mem x (by omega) (by unfold proofBase;omega)

theorem Copied.frame {s t : MachineState} {e a b u y n : Nat} (h : Copied e s t a b u y n)
    (lo : proofBase ≤ a) : Frame s t :=
  ⟨h.stable.rest, fun x _ u => h.keep x (Or.inl (u.trans_le lo)),
    fun x _ u => h.keep x (Or.inl (by unfold proofBase at lo; omega))⟩

/-- One part of a record. The fast cursor lags the full-word stream by `l` bytes on entry
and by `l'` bytes on exit. -/
def Stage (l l' : Nat) (o : Oracle) (td : TD) (P Q : MachineState → Prop) (p q : Nat) (more : Fields) : Prop :=
  ∀ {s : MachineState} {b : Nat} {fs : Fields}, At p s → P s → Stored td s →
    StreamsL l s b fs → Room b (fs++more) →
    Reaches o s (fun t => At q t ∧ Q t ∧ Frame s t ∧ StreamsL l' t b (fs++more))

theorem Stage.join {l₁ l₂ l₃ : Nat} {o : Oracle} {td : TD} {P Q R : MachineState → Prop} {p q z : Nat}
    {l r : Fields} (h : Stage l₁ l₂ o td P Q p q l) (g : Stage l₂ l₃ o td Q R q z r) :
    Stage l₁ l₃ o td P R p z (l++r) := by
  intro s b fs pc pre stored stream room
  rw [← List.append_assoc] at room ⊢
  refine (h pc pre stored stream room.left).bind ?_
  rintro t ⟨pt,qt,fr,wt⟩
  apply (g pt qt (fr.stored stored) wt room).imp
  rintro v ⟨pv,rv,gv,wv⟩
  exact ⟨pv,rv,fr.trans gv,wv⟩

/-- A stage keeps the path constants: they are part of `Rest`. -/
theorem Stage.keep {l₁ l₂ : Nat} {o : Oracle} {td : TD} {P Q : MachineState → Prop} {p q : Nat} {l : Fields}
    (h : Stage l₁ l₂ o td P Q p q l) :
    Stage l₁ l₂ o td (fun s => P s ∧ Consts s) (fun s => Q s ∧ Consts s) p q l := by
  intro s b fs pc pre stored stream room
  apply (h pc pre.1 stored stream room).imp
  rintro t ⟨pt,qt,fr,wt⟩
  exact ⟨pt,⟨qt,pre.2.move fr.rest⟩,fr,wt⟩

def sibling (td : TD) (o : Oracle) (i : Index) (h : Nat) : Nat × Digest :=
  (levelWidth h, if h = 0 then (gsparse td).row (mate i)
    else gnodes (gsparse td) o.compression (((LENGTH+i.val)/2^h) ^^^ 1))

noncomputable def saltField (td : TD) (o : Oracle) (i : Index) : Nat × Digest :=
  (128,(gsalt (gsparse td) o.permutation i).setWidth 256)

structure Chosen (i : Index) (s : MachineState) : Prop where
  env : WithIndex s
  idx : s.getReg .x19 = bv i.val

theorem Chosen.stable {s v : MachineState} {i : Index} (h : Chosen i s) (f : Stable s v) :
    Chosen i v := ⟨h.env.stable f,f.x19.trans h.idx⟩

/-- After the graft record head: `x27` points at the mate's row slot. -/
def OnPair (i : Index) (s : MachineState) : Prop :=
  Chosen i s ∧ s.getReg .x27 = bv (8589934592+rowOffset (mate i).val)

structure Incoming (i : Index) (addr : Nat) (s : MachineState) : Prop where
  tag : s.getReg .x5 = 0
  trap : s.getReg .x9 = 8589934592
  pairs : s.getReg .x28 = 9126805504
  loc : s.getReg .x18 = bv addr
  valid : Readable addr
  value : wordAt s addr = bv i.val

end C20B
