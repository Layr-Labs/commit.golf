import CommitGolfCandidate.C20B.Append
import CommitGolfCandidate.C20B.FieldCut

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem fast_frame (s : MachineState) (a y x : Nat) (hi : a+24 < 2^64)
    (lim : x < 2^64) (far : x < a ∨ a+24 ≤ x) :
    wordAt (storeFast s a y) x = wordAt s x := by
  unfold storeFast wordAt
  rw [MachineState.getMem_setMem_ne (address_ne lim (by omega : a+16 < 2^64) (by omega)),
    MachineState.getMem_setMem_ne (address_ne lim (by omega : a+8 < 2^64) (by omega)),
    MachineState.getMem_setMem_ne (address_ne lim (by omega : a < 2^64) (by omega))]

theorem fast_copy (s : MachineState) (a y k : Nat) (hi : a+24 < 2^64) (hk : k < 3) :
    wordAt (storeFast s a y) (a+8*k) = wordAt s (y + if k = 2 then 24 else 8*k) := by
  have lt : a < 2^64 := by omega
  have h8 : a+8 < 2^64 := by omega
  have h16 : a+16 < 2^64 := by omega
  unfold storeFast wordAt
  interval_cases k <;>
    simp only [Nat.reduceMul, Nat.add_zero, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne (address_ne lt h8 (by omega)),
      MachineState.getMem_setMem_ne (address_ne lt h16 (by omega)),
      MachineState.getMem_setMem_ne (address_ne h8 h16 (by omega)),
      show (0 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 2 by decide, ↓reduceIte]

theorem swapW23_word (v : Digest) (k : Nat) (hk : k < 3) :
    (GradedParent.C2.T.swapW23 v).extractLsb' (64*k) 64 =
      v.extractLsb' (64*(if k = 2 then 3 else k)) 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
    GradedParent.C2.T.swapW23_getLsbD _ (64*k + j) (by omega)]
  interval_cases k
  · simp [hj, show j < 128 by omega]
  · simp [hj, show 64 + j < 128 by omega]
  · simp [hj, show ¬(128 + j < 128) by omega, show 128 + j < 192 by omega,
      show 128 + j + 64 = 192 + j by omega]

theorem Emitted.below {s t : MachineState} {e₀ a b u y r : Nat}
    (e : Emitted e₀ s t a b u y r) {x : Nat} (small : x < b) (bound : b < 2^64) :
    wordAt t x = wordAt (storeFast s a y) x := by
  unfold wordAt MachineState.getMem
  by_cases h : u+r < 64
  · rw [(e.small h).1]
  · rw [(e.full (by omega)).1]
    exact memFar _ _ (address_ne (small.trans bound) bound small.ne)

theorem Emitted.slow {s t : MachineState} {base e₀ a y r : Nat} {bs : List Bool}
    (e : Emitted e₀ s t a (cursorAt base bs) (bs.length%64) y r)
    (prev : Written s base bs) (prior : WordBits (s.getReg .x24) (remainder bs))
    (hr : 0 < r) (bound : r < 64) (apart : a+24 ≤ base)
    (high : cursorAt base bs < 2^64)
    (al : y%8=0) :
    let more := bs ++ restPart (192+r) (readBuffer s y 32)
    Written t base more ∧ WordBits (t.getReg .x24) (remainder more) := by
  have prev' : Written t base bs := by
    apply prev.move
    intro x lo hi
    rw [e.below hi high]
    unfold cursorAt at high
    exact fast_frame _ _ _ _ (by omega) (hi.trans high) (Or.inr (by omega))
  dsimp only
  rw [reference_remainder _ _ bound]
  have source : (readBuffer s y 32).extractLsb' 128 64 = s.getMem (bv (y+16)) :=
    read_digest_word s y 2 al (by decide)
  rw [source]
  apply slow_extend prev' prior hr bound
  · exact fun h => (e.small h).2
  · intro ge
    refine ⟨?_,(e.full ge).2⟩
    unfold wordAt MachineState.getMem
    rw [(e.full ge).1]
    exact MachineState.getMem_setMem_eq

/-- One physical split-field operation extends both reference streams.
The separation requirement is exactly that the full words fit before B; `he` says how
far the fast cursor lags the new end of the full-word stream. -/
theorem extend_field {lag lag' e₀ : Nat} {s t : MachineState} {base y r : Nat} {fs : Fields}
    (h : StreamsL lag s base fs) (he : e₀+lag' = cursorAt proofBase (fastBits fs) + 24) (hr : 0 < r) (bound : r < 64)
    (apart : cursorAt proofBase (fastBits fs) + 24 ≤ base)
    (high : cursorAt base (slowBits fs) < 2^64) (al : y%8=0)
    (e : Emitted e₀ s t (cursorAt proofBase (fastBits fs)) (cursorAt base (slowBits fs))
      ((slowBits fs).length%64) y r) :
    StreamsL lag' t base (fs ++ [(192+r,readBuffer s y 32)]) := by
  let a := cursorAt proofBase (fastBits fs)
  let b := cursorAt base (slowBits fs)
  have room : a+24 ≤ b := apart.trans (Nat.le_add_right _ _)
  have hi : a+24 < 2^64 := room.trans_lt high
  have fast : Written t proofBase (fastBits fs) := by
    apply h.fast.move
    intro x _ lt
    have lx : x < a := lt
    rw [e.below (by change x < b; omega) high]
    exact fast_frame _ _ _ _ hi (by omega) (Or.inl lx)
  have wa : fastBits (fs ++ [(192+r,readBuffer s y 32)]) =
      fastBits fs ++ wordPart (192+r) (readBuffer s y 32) := by simp [fastBits]
  have wb : slowBits (fs ++ [(192+r,readBuffer s y 32)]) =
      slowBits fs ++ restPart (192+r) (readBuffer s y 32) := by simp [slowBits]
  obtain ⟨sl,cr⟩ := e.slow h.slow h.carry hr bound apart high al
  constructor
  · rw [wa]
    apply fast_extend fast
    intro k hk
    have small : k < 3 := by omega
    rw [e.below (by change a+8*k < b; omega) high, fast_copy _ _ _ _ hi small,
      encodeVal, ite_eq_left (show 192 ≤ 192+r ∧ 192+r < 256 by omega), swapW23_word _ k small]
    interval_cases k
    · exact (read_digest_word s y 0 al (by decide)).symm
    · exact (read_digest_word s y 1 al (by decide)).symm
    · exact (read_digest_word s y 3 al (by decide)).symm
  · rw [wb]; exact sl
  · rw [wb]; exact cr
  · have size : (wordPart (192+r) (readBuffer s y 32)).length = 192 := by
      simp only [wordPart,fieldBits,List.length_take,List.length_map,List.length_range]
      omega
    have tail : (restPart (192+r) (readBuffer s y 32)).length = r := by
      rw [reference_remainder _ _ bound]; simp
    rw [wa, wb]
    simp only [cursorAt,List.length_append,size,tail]
    have cur := e.cursor
    unfold cursorAt at cur he
    convert cur using 1 <;> omega

end C20B
