import CommitGolfCandidate.C20E.Frame
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- Interface of the common backward jump and pointer update (pc 5216). -/
def Advances (o : Oracle) : Prop :=
  ∀ {u : MachineState} {X v c : Nat}, At 5216 u →
    u.getReg .x14 = bv v → u.getReg .x18 = bv X → u.getReg .x16 = bv c →
    1 ≤ c → c < W64 →
    ∃ t, Reach o u t [] ∧ At (if c = 1 then 5221 else 4398) t ∧
      t.getReg .x14 = bv (v + 256) ∧ t.getReg .x18 = bv (X + 8) ∧ t.getReg .x16 = bv (c - 1) ∧
      (∀ q, q ≠ .x14 → q ≠ .x18 → q ≠ .x16 → t.getReg q = u.getReg q) ∧
      (∀ a, t.getMem a = u.getMem a) ∧ (∀ a, t.getByte a = u.getByte a)

abbrev tree (o : Oracle) (m : Message) (z : CompleteSaltTape120) :=
  gradedHeap o.compression (honestTape o m z)

structure Common (s : MachineState) (A Q : Nat) : Prop where
  x8 : s.getReg .x8 = bv 4294971392
  x9 : s.getReg .x9 = bv 16384
  x5 : s.getReg .x5 = 0
  x15 : s.getReg .x15 = bv A
  x22 : s.getReg .x22 = bv (8*(Q/64))
  x23 : s.getReg .x23 = bv (Q%64)

structure Bordered (s : MachineState) (f : Nat → Digest) (p : Positions) (A Q : Nat)
    (a : Nat) (ns : List Nat) : Prop where
  pc : At 5221 s
  common : Common s A Q
  x20 : s.getReg .x20 = bv a
  x21 : s.getReg .x21 = bv (a+2*ns.length)
  queue : C20B.Queue s a ns
  dec : Decoder s A Q (border f ns)
  lock : Locked f p s
  groups : ∀ n ∈ sortedGroups p, Stored f s n
  pad : PadOK s

structure Loop (o : Oracle) (m : Message) (p : Positions) (z : CompleteSaltTape120)
    (xs : List {i // i ∈ p}) (done : List Nat) (s : MachineState) (j A Q : Nat) : Prop where
  pc : At (if xs.length = 0 then 5221 else 4398) s
  common : Common s A Q
  x14 : s.getReg .x14 = bv (valptr j)
  x18 : s.getReg .x18 = bv (ix j)
  x16 : s.getReg .x16 = bv xs.length
  x20 : s.getReg .x20 = bv 8192
  x21 : s.getReg .x21 = bv (8192+2*(frontier p).length)
  queue : C20B.Queue s 8192 (frontier p)
  dec : Decoder s A Q (records (tree o m z) z xs ++ border (tree o m z) (frontier p))
  lock : Locked (tree o m z) p s
  incoming : Incoming m s j xs
  count : j+xs.length = p.card
  saved : Saved (tree o m z) done s
  cover : ∀ n, n ∈ sortedGroups p ↔ n ∈ done ∨ ∃ i ∈ xs, c4Group i.val = n
  pad : 0 < j → PadOK s

theorem group_range (p : Positions) (n : Nat) (h : n ∈ sortedGroups p) : 512 ≤ n ∧ n < 1024 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  change 512 ≤ c4Group i.val ∧ c4Group i.val < 1024
  rw [c4_val]
  have : i.val.val < 16777216 := i.val.isLt
  omega

theorem Loop.empty {o : Oracle} {m : Message} {p : Positions} {z : CompleteSaltTape120}
    {done : List Nat} {s : MachineState} {j A Q : Nat} (pos : 0 < p.card)
    (h : Loop o m p z [] done s j A Q) :
    Bordered s (tree o m z) p A Q 8192 (frontier p) := by
  refine ⟨h.pc,h.common,h.x20,h.x21,h.queue,h.dec,h.lock,?_,h.pad (by have := h.count; simp at this; omega)⟩
  intro n hn
  apply h.saved.values
  simpa using (h.cover n).mp hn

theorem front_limit (p : Positions) : (frontier p).length ≤ 256 :=
  C4.frontier_count_le (sortedGroups p)

end C20E
