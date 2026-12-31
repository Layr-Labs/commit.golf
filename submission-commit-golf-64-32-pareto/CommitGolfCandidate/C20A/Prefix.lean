import CommitGolfCandidate.C20A.Wires

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! Values shared by all tile cuts. The literal suffix and the saved
prefix have different endpoints during the three streaming passes. -/
structure Record (b : Ctx) (msg : MessageAt) (tree : Tree) (m : Mem)
    (future done groups : Nat) : Prop where
  pad : rd m 32 256 = 0
  raw : ∀ i, future ≤ i → i < 16777216 → Literal msg m i
  past : ∀ i, i < done → Saved b msg m i
  level : ∀ i, i < groups → Node tree m (262144+i) ∧ Cached tree m i

variable {b : Ctx} {msg : MessageAt} {tree : Tree} {m y : Mem} {s l g : Nat}

theorem Record.drop (p : Record b msg tree m s l g) (n : Nat) (le : s ≤ n) :
    Record b msg tree m n l g :=
  ⟨p.pad,fun i hi => p.raw i (by omega),p.past,p.level⟩

theorem Record.entry (p : Record b msg tree m s l g) {a z : Nat}
    (e : Frame m y a z) (lo : 4096 ≤ a) (hi : z ≤ msgAt s) (endM : z ≤ 4294971392) :
    Record b msg tree y s l g := by
  refine ⟨(e.read (by omega)).trans p.pad,?_,?_,?_⟩
  · intro i hi' bound
    exact e.literal (p.raw i hi' bound) (by unfold msgAt at *;omega)
  · intro i hi'
    exact e.saved (p.past i hi') (by unfold spanAt;omega)
  · intro i hi'
    obtain ⟨v,c⟩ := p.level i hi'
    exact ⟨e.node v (by have := nodeSix i; unfold blockAt at this; omega),
      c.move e (by unfold cellBase blockAt;omega)⟩

def start (b : Ctx) (msg : MessageAt) (tree : Tree) (t : Nat) : Inv :=
  fun m q => q = 4096*t ∧ Record b msg tree m (4096*t) (4096*t) (64*t)
def pass1 (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat) : Inv :=
  fun m q => q = 4096*t ∧ Record b msg tree m (4096*t+j) (4096*t) (64*t) ∧
    ∀ n, 4096*t ≤ n → n < 4096*t+j → Mixed b msg m n
def pass2 (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat) : Inv :=
  fun m q => q = 4096*t+j ∧ Record b msg tree m (4096*t+4096) (4096*t) (64*t) ∧
    (∀ n, 4096*t+j ≤ n → n < 4096*t+4096 → Mixed b msg m n) ∧
    ∀ n, 4096*t ≤ n → n < 4096*t+j → Salted b msg m n
def pass3 (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat) : Inv :=
  fun m q => q = 4096*t+4096 ∧ Record b msg tree m (4096*t+4096) (4096*t+2*j) (64*t) ∧
    ∀ n, 4096*t+2*j ≤ n → n < 4096*t+4096 → Salted b msg m n
def pass4 (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat) : Inv :=
  fun m q => q = 4096*t+4096 ∧ Record b msg tree m (4096*t+4096) (4096*t+4096) (64*t+j)

/-! Two-tile block invariants: tiles `t` and `t+1` share the streaming
passes, so the literal suffix starts at `4096*t+8192` (= `L`). -/
def pass2D (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat) : Inv :=
  fun m q => q = 4096*t+j ∧ Record b msg tree m (4096*t+8192) (4096*t) (64*t) ∧
    (∀ n, 4096*t+j ≤ n → n < 4096*t+8192 → Mixed b msg m n) ∧
    ∀ n, 4096*t ≤ n → n < 4096*t+j → Salted b msg m n
def pass3D (b : Ctx) (msg : MessageAt) (tree : Tree) (L g t j : Nat) : Inv :=
  fun m q => q = L ∧ Record b msg tree m L (4096*t+2*j) g ∧
    ∀ n, 4096*t+2*j ≤ n → n < L → Salted b msg m n
def pass4D (b : Ctx) (msg : MessageAt) (tree : Tree) (L t j : Nat) : Inv :=
  fun m q => q = L ∧ Record b msg tree m L L (64*t+j)

/-! Global pass invariants (lane 26): the compression and draw passes run over all
2^24 leaves before any permutation, so nothing is saved yet. -/
def gPass1 (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat) : Inv :=
  fun m q => q = 0 ∧ Record b msg tree m (4096*t+j) 0 0 ∧
    ∀ n, n < 4096*t+j → Mixed b msg m n
def gPass2 (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat) : Inv :=
  fun m q => q = 4096*t+j ∧ Record b msg tree m 16777216 0 0 ∧
    (∀ n, 4096*t+j ≤ n → n < 16777216 → Mixed b msg m n) ∧
    ∀ n, n < 4096*t+j → Salted b msg m n

end C20A
