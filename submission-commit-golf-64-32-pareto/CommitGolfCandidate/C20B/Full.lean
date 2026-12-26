import CommitGolfCandidate.C20B.Emit

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


/-- A whole-word copy of `bytes` bytes to `a`; `e` is the value left in `x15`. -/
structure Copied (e : Nat) (s t : MachineState) (a b u y bytes : Nat) : Prop where
  stable : Stable s t
  carry : t.getReg .x24 = s.getReg .x24
  cur : Cursor e b u t
  keep : Away s t a bytes
  words : ∀ k, 8*k < bytes → wordAt t (a+8*k) = wordAt s (y+8*k)

theorem Copied.streams {lag lag' e : Nat} {s t : MachineState} {fs : Fields} {b y bytes : Nat} {v : Digest}
    (h : Copied e s t (fastEnd fs) (slowEnd b fs) (fill fs) y bytes)
    (prev : StreamsL lag s b fs) (he : e+lag' = fastEnd fs+bytes)
    (al : bytes%8=0 ∧ ¬(192 ≤ 8*bytes ∧ 8*bytes < 256))
    (room : Room b (fs++[(8*bytes,v)]))
    (src : ∀ k, 8*k < bytes → wordAt s (y+8*k) = v.extractLsb' (64*k) 64) :
    StreamsL lag' t b (fs++[(8*bytes,v)]) := by
  have fa : fastEnd (fs++[(8*bytes,v)]) = fastEnd fs + bytes := by
    rw [fastEnd_append]
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  have limit := room.fits
  rw [fa] at limit
  have lim := room.left.hi
  have r : restPart (8*bytes) v = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [restPart,fieldBits,List.length_drop,List.length_map,List.length_range]
    omega
  have sl : slowBits (fs++[(8*bytes,v)]) = slowBits fs := by simp [slowBits,r]
  have fr : fastBits (fs++[(8*bytes,v)]) = fastBits fs ++ wordPart (8*bytes) v := by simp [fastBits]
  constructor
  · rw [fr]
    apply fast_extend (fs := fs)
    · apply prev.fast.move
      intro x _ hx
      apply h.keep (bv x)
      rw [bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold slowEnd cursorAt at lim;unfold fastEnd at limit;omega : x < 2^64)]
      exact Or.inl hx
    intro k hk
    rw [h.words _ (by omega),src _ (by omega), encodeVal, ite_eq_right al.2]
  · rw [sl]
    apply prev.slow.move
    intro x lo hi
    apply h.keep (bv x)
    rw [bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold slowEnd at lim;omega : x < 2^64)]
    exact Or.inr (by omega)
  · rw [sl,h.carry]; exact prev.carry
  · rw [sl]
    change Cursor (fastEnd (fs++[(8*bytes,v)]) - lag') _ _ _
    rw [fa,← he,Nat.add_sub_cancel]
    exact h.cur

theorem add_small (base off : Nat) (h : off < 2048) :
    bv base + signExtend12 (BitVec.ofNat 12 off) = bv (base+off) := by
  rw [smallOff h]
  exact BitVec.ofNat_add_ofNat _ _

theorem neq_out {q : Word} {a k n : Nat} (sep : q.toNat < a ∨ a+n ≤ q.toNat)
    (hi : a+n < 2^64) (u : k < n) : q ≠ bv (a+k) := by
  intro eq
  rw [eq,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a+k < 2^64)] at sep
  omega

end C20B
