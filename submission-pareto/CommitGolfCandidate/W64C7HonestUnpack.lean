import CommitGolfCandidate.W64C7HonestUnpackFields

namespace CommitGolfCandidate.W64C7.HonestUnpack
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.Sampling.Quartet
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckUnpack
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.CheckBits (natOfBits MEM_CAP)
open CommitGolfCandidate.W64C7.CheckCap (capNodeBits)
open CommitGolfCandidate.W64C7.OpenLaw (c7RecPrefixPhys)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


private theorem qmap (r k w : Nat) (hr : r < 4) (hk : k < 4) (hw : w < 4) :
    (72 + 32 * (r ^^^ ((k + 1) % 4)) + 8 * w, 16 + 32 * k + 8 * w) ∈ qmapPairs r := by
  have h : ∀ r k w : Fin 4,
      (72 + 32 * (r.val ^^^ ((k.val + 1) % 4)) + 8 * w.val, 16 + 32 * k.val + 8 * w.val) ∈
        qmapPairs r.val := by decide +kernel
  exact h ⟨r, hr⟩ ⟨k, hk⟩ ⟨w, hw⟩

private theorem band (j w : Nat) (hlo : 2 ≤ j) (hhi : j < 14) (hw : w < 3) :
    let p := (bodyOffset j + 8 * w, 112 + 32 * j + 8 * w)
    p ∈ prePairs ∨ p ∈ bandAPairs ∨ p ∈ bandBPairs := by
  have h : ∀ j : Fin 14, ∀ w : Fin 3, 2 ≤ j.val →
      let p := (bodyOffset j.val + 8 * w.val, 112 + 32 * j.val + 8 * w.val)
      p ∈ prePairs ∨ p ∈ bandAPairs ∨ p ∈ bandBPairs := by decide +kernel
  exact h ⟨j, hhi⟩ ⟨w, hw⟩ hlo

private theorem read_quart (s t : MachineState) (recPtr : Nat)
    (leaves : DigestTape) (heap : Nat → BitVec 256) (pos : Index) (salt : BitVec 128)
    (src : Source s recPtr (c7RecPrefixPhys leaves heap pos salt))
    (hqmap : ∀ p ∈ qmapPairs (pos.val % 4), t.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1)))
    (k : Nat) (hk : k < 4) :
    readBuf32 t (REC_BUF + 16 + 32 * k) =
      quartSlot leaves heap pos (pos.val % 4 ^^^ ((k + 1) % 4)) := by
  let a := pos.val % 4 ^^^ ((k + 1) % 4)
  have ha : a < 4 := Nat.xor_lt_two_pow (by omega : pos.val % 4 < 2 ^ 2) (by omega)
  have hwin := (fields leaves heap pos salt).slot a ha
  rw [Nat.add_assoc]
  apply read_words t _ 32 _ (by omega) (by omega) _ (by decide)
  intro w hw
  exact (hqmap _ (qmap (pos.val % 4) k w (by omega) hk hw)).trans
    (src.digest hwin (by omega) (by omega) w hw)

theorem contents (s t : MachineState) (recPtr : Nat)
    (leaves : DigestTape) (heap : Nat → BitVec 256) (pos : Index) (salt : BitVec 128)
    (ordered : List Index) (i : Nat) (hi : i < ordered.length) (hpos : pos = ordered[i])
    (hal : recPtr % 8 = 0) (hfit : recPtr + 488 ≤ MEM_CAP)
    (hrec : ∀ j < 488, s.getByte (BitVec.ofNat 64 (recPtr + j)) = (c7RecPrefixPhys leaves heap pos salt).getD j 0)
    (hbound : ∀ j, 2 ≤ j → j < 14 → (heap (((4194304 + pos.val / 4) / 2 ^ j) ^^^ 1)).toNat <
      2 ^ (192 + if j < 6 then 48 else tailW.getD (j - 6) 0))
    (hpre : ∀ p ∈ prePairs, t.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1)))
    (hqmap : ∀ p ∈ qmapPairs (pos.val % 4), t.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1)))
    (hbandA : ∀ p ∈ bandAPairs, t.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1)))
    (hbandB : ∀ p ∈ bandBPairs, t.getMem (BitVec.ofNat 64 (REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1)))
    (hd0 : t.getMem (BitVec.ofNat 64 (REC_BUF + 200)) = (s.getMem (BitVec.ofNat 64 (recPtr + 272)) <<< 16) >>> 16)
    (hd1 : t.getMem (BitVec.ofNat 64 (REC_BUF + 232)) = ((s.getMem (BitVec.ofNat 64 (recPtr + 272)) >>> 48) ||| (s.getMem (BitVec.ofNat 64 (recPtr + 280)) <<< 16)) <<< 16 >>> 16)
    (hd2 : t.getMem (BitVec.ofNat 64 (REC_BUF + 264)) = ((s.getMem (BitVec.ofNat 64 (recPtr + 280)) >>> 32) ||| (s.getMem (BitVec.ofNat 64 (recPtr + 288)) <<< 32)) <<< 16 >>> 16)
    (hd3 : t.getMem (BitVec.ofNat 64 (REC_BUF + 296)) = s.getMem (BitVec.ofNat 64 (recPtr + 288)) >>> 16)
    (htail : ∀ idx, idx < 8 →
          t.getMem (BitVec.ofNat 64 (REC_BUF + 304 + 32 * idx + 24)) =
            BitVec.ofNat 64 (natOfBits (capNodeBits (packBitsLE (c7StreamBits heap ordered)) (334 * i + tailOffset idx) (tailW.getD idx 0))))
    : Contents t leaves heap pos salt := by
  have src : Source s recPtr (c7RecPrefixPhys leaves heap pos salt) := ⟨hal, hfit, hrec⟩
  have hf := fields leaves heap pos salt
  have hq := read_quart s t recPtr leaves heap pos salt src hqmap
  constructor
  · apply read_words t 0 16 salt (by decide) (by decide) _ (by decide)
    intro w hw
    have hp : (0 + 8 * w, 0 + 8 * w) ∈ prePairs := by interval_cases w <;> decide
    exact (hpre _ hp).trans (src.salt hf.nonce w hw)
  · intro k lo hi'
    rw [hq (k - 1) (by omega), show (k - 1 + 1) % 4 = k by omega]
    unfold quartSlot
    have hne : pos.val % 4 ^^^ k ≠ pos.val % 4 := by
      have hlt : pos.val % 4 < 4 := by omega
      interval_cases k <;> interval_cases pos.val % 4 <;> decide
    simp [hne]
  intro j hj
  by_cases j0 : j = 0
  · subst j
    have h := hq 3 (by decide)
    simp only [quartSlot, show (3 + 1) % 4 = 0 from rfl, Nat.xor_zero, beq_self_eq_true, ite_true] at h
    exact h
  rw [ite_eq_right j0]
  by_cases j1 : j = 1
  · subst j
    apply read_words t 144 32 _ (by decide) (by decide) _ (by decide)
    intro w hw
    have hp : (16 + 8 * w, 144 + 8 * w) ∈ prePairs := by interval_cases w <;> decide
    exact (hpre _ hp).trans (src.digest hf.first (by decide) (by decide) w hw)
  have lo : 2 ≤ j := by omega
  rw [Nat.add_assoc]
  apply read_short t (112 + 32 * j) _ (by omega) (by omega)
  · intro w hw
    have hmem : t.getMem (BitVec.ofNat 64 (REC_BUF + (112 + 32 * j + 8 * w))) =
        s.getMem (BitVec.ofNat 64 (recPtr + (bodyOffset j + 8 * w))) := by
      rcases band j w lo hj hw with hp | hp | hp
      · exact hpre _ hp
      · exact hbandA _ hp
      · exact hbandB _ hp
    rw [hmem]
    exact src.short (hf.low j lo hj) (by unfold bodyOffset; split_ifs <;> omega)
      (by unfold bodyOffset; split_ifs <;> omega) w hw
  by_cases ja : j < 6
  · have hwords := src.short hf.packed (by decide) (by decide)
    have hb : ∀ n, 2 ≤ n → n < 6 → (sibling heap pos n).toNat < 2 ^ 240 := by
      intro n h2 h6
      have h := hbound n h2 (by omega)
      rw [ite_eq_left h6] at h
      exact h
    obtain ⟨a,b,c,d⟩ := unpack_tails (sibling heap pos) hb
    have h0 := hwords 0 (by decide)
    have h1 := hwords 1 (by decide)
    have h2 := hwords 2 (by decide)
    interval_cases j
    · rw [show 112 + 32 * 2 + 24 = 200 from rfl, hd0, h0]
      exact a
    · rw [show 112 + 32 * 3 + 24 = 232 from rfl, hd1, h0, h1]
      exact b
    · rw [show 112 + 32 * 4 + 24 = 264 from rfl, hd2, h1, h2]
      exact c
    · rw [show 112 + 32 * 5 + 24 = 296 from rfl, hd3, h2]
      exact d
  · have hb := hbound j lo hj
    rw [ite_eq_right ja, hpos] at hb
    have hs := tail_slice heap ordered i hi (j - 6) (by omega)
    rw [show 6 + (j - 6) = j by omega] at hs
    rw [show REC_BUF + (112 + 32 * j + 24) = REC_BUF + 304 + 32 * (j - 6) + 24 by omega,
        htail _ (by omega), hs hb, hpos]
    rfl

end CommitGolfCandidate.W64C7.HonestUnpack
