import CommitGolfCandidate.C20B.Stage

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem salt_extract0 (x : Salt120) :
    (x.setWidth 256).extractLsb' 0 64 = x.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,decide_eq_true (by omega : 0+j < 256),
    Bool.true_and]

theorem salt_extract1 (x : Salt120) :
    (x.setWidth 256).extractLsb' 64 64 = x.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,decide_eq_true (by omega : 64+j < 256),
    Bool.true_and]

theorem SaltEmitted.frame {s t : MachineState} {a b u y : Nat}
    (e : SaltEmitted s t a b u y) (ha : proofBase ≤ a) (hb : proofBase ≤ b) (hi : b < 2^64)
    (hiA : a + 8 < 2^64) : Frame s t := by
  refine ⟨e.stable.rest, fun z _ hz => ?_⟩
  have ez : z = bv z.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt z.isLt]
  rw [ez]
  change wordAt t z.toNat = wordAt s z.toNat
  rw [e.below z.toNat]
  unfold storeSalt wordAt
  rw [MachineState.getMem_setMem_ne (address_ne ((hz.trans_le hb).trans hi) hiA (by omega)),
      MachineState.getMem_setMem_ne (address_ne ((hz.trans_le hb).trans hi) (by omega) (by omega))]

theorem SaltEmitted.streams {s t : MachineState} {base y : Nat} {fs : Fields} {v : Digest}
    (e : SaltEmitted s t (fastEnd fs) (slowEnd base fs) (fill fs) y)
    (h : Streams s base fs) (room : Room base (fs ++ [(128, v)]))
    (src0 : wordAt s y = v.extractLsb' 0 64)
    (src1 : wordAt s (y+8) = v.extractLsb' 64 64) :
    StreamsL 16 t base (fs ++ [(128, v)]) := by
  let a := fastEnd fs
  let b := slowEnd base fs
  have apart : a + 16 ≤ base := by
    have hf := room.fits
    rw [fastEnd_append] at hf
    simp only [widths, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hf
    unfold a; omega
  have high : b < 2^64 := by
    have hhi := room.left.hi
    unfold b slowEnd cursorAt at hhi ⊢; omega
  have roomab : a + 16 ≤ b := apart.trans (Nat.le_add_right _ _)
  have hiA : a + 8 < 2^64 := by omega
  have dA : bv a ≠ bv (a+8) := address_ne (by omega) hiA (by omega)
  have fast : Written t proofBase (fastBits fs) := by
    apply h.fast.move
    intro x _ lt
    have hlt : x < a := lt
    rw [e.below x]
    unfold storeSalt wordAt
    rw [MachineState.getMem_setMem_ne (address_ne (by omega) hiA (by omega)),
        MachineState.getMem_setMem_ne (address_ne (by omega) (by omega) (by omega))]
  have wa : fastBits (fs ++ [(128, v)]) = fastBits fs ++ wordPart 128 v := by simp [fastBits]
  have wb : slowBits (fs ++ [(128, v)]) = slowBits fs := by
    simp [slowBits, restPart, fieldBits]
  have prev' : Written t base (slowBits fs) := by
    apply h.slow.move
    intro x _ hi
    rw [e.below x]
    unfold storeSalt wordAt
    rw [MachineState.getMem_setMem_ne (address_ne (hi.trans high) hiA (by omega)),
        MachineState.getMem_setMem_ne (address_ne (hi.trans high) (by omega) (by omega))]
  constructor
  · rw [wa]
    apply fast_extend fast
    intro k hk
    rw [encodeVal, ite_eq_right (show ¬(192 ≤ 128 ∧ 128 < 256) by decide)]
    have lt2 : k < 2 := by omega
    interval_cases k
    · rw [Nat.mul_zero, Nat.add_zero, e.below a]
      unfold storeSalt wordAt
      rw [MachineState.getMem_setMem_ne dA, MachineState.getMem_setMem_eq]
      exact src0
    · rw [Nat.mul_one, e.below (a+8)]
      unfold storeSalt wordAt
      rw [MachineState.getMem_setMem_eq]
      exact src1
  · rw [wb]; exact prev'
  · rw [wb, e.carry]; exact h.carry
  · have size : (wordPart 128 v).length = 128 := by
      simp only [wordPart, fieldBits, List.length_take, List.length_map, List.length_range]; omega
    rw [wa, wb]
    change Cursor (cursorAt proofBase (fastBits fs ++ wordPart 128 v) - 16)
      (cursorAt base (slowBits fs))
      ((slowBits fs).length % 64) t
    simp only [cursorAt, List.length_append, size]
    have cur := e.cursor
    unfold fastEnd slowEnd fill cursorAt at cur
    convert cur using 1 <;> omega

theorem salt_stage {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (addr : Nat) :
    Stage 0 16 o r.2 (fun s => Incoming i addr s ∧ Consts s) (fun s => (OnPair i s ∧ HoleOffset s ∧ s.getReg .x12 = bv 1024) ∧ Consts s)
      3014 3047 [saltField r.2 o i] := by
  intro s b fs pc ⟨pre,k⟩ stored stream room
  refine (recover_record o ok pc stored pre.tag pre.trap pre.pairs pre.loc pre.valid pre.value
    stream.cursor k).bind ?_
  rintro v ⟨pv,salt,dst,_,mem,rest,cur,carry,idx,wi,hole,bud⟩
  have kv := k.move rest
  have sv := stream.move room.left (fun z hz => mem z (by unfold proofBase at hz;omega)) cur carry
  have aw := room.left.fast
  have bw := room.left.slow
  have rs : recoverSalt (sparse r.2) (perm o) i = salts i := read_salt ok.2 i
  have fr : Frame s v := ⟨rest,fun z lo _ => mem z (by omega)⟩
  have hiA : fastEnd fs + 8 < 2^64 := by have := aw.2.1; omega
  have hiB : slowEnd b fs < 2^64 := by have := bw.2.1; omega
  unfold SaltAt at salt
  by_cases he : i.val % 2 = 0
  · simp only [he, ↓reduceIte] at pv salt
    apply (saltEvenTail_cut o pv cur aw).reaches.imp
    rintro t ⟨pt,ct,kt⟩
    refine ⟨pt,⟨⟨⟨⟨wi.stable ct.stable,ct.stable.x19.trans idx⟩,kt.trans bud⟩,
      hole.move ct.stable.x19 ct.x6,ct.stable.x12.trans dst⟩,kv.move ct.stable.rest⟩,
      fr.trans (ct.frame aw.1 bw.1 hiB hiA),?_⟩
    exact ct.streams sv room (by rw [salt_extract0, rs]; exact salt.1)
      (by rw [salt_extract1, rs]; exact salt.2)
  · simp only [he, ↓reduceIte] at pv salt
    apply (saltOddTail_cut o pv cur aw).reaches.imp
    rintro t ⟨pt,ct,kt⟩
    refine ⟨pt,⟨⟨⟨⟨wi.stable ct.stable,ct.stable.x19.trans idx⟩,kt.trans bud⟩,
      hole.move ct.stable.x19 ct.x6,ct.stable.x12.trans dst⟩,kv.move ct.stable.rest⟩,
      fr.trans (ct.frame aw.1 bw.1 hiB hiA),?_⟩
    exact ct.streams sv room (by rw [salt_extract0, rs]; exact salt.1)
      (by rw [salt_extract1, rs]; exact salt.2)

/-- x27 after parity selection. Adding 32 addresses the buddy digest. -/
def buddyLow (i : Index) := 4311744512+pairAt i+176-32*(i.val%2)

theorem buddy_eq (i : Index) : buddyLow i + 32 = 4311744512+digestAt (mate i) := by
  unfold buddyLow digestAt pairAt mate
  dsimp only
  by_cases e : i.val%2=0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr e),e];omega
  · have odd : i.val%2=1 := by omega
    rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr odd),odd];omega

theorem buddy_stage (o : Oracle) (td : TD) (i : Index) :
    Stage 16 48 o td (fun s => OnPair i s ∧ HoleOffset s ∧ s.getReg .x12 = bv 1024)
      (fun s => OnPair i s ∧ HoleOffset s ∧ s.getReg .x12 = bv 1024) 3047 3055 [sibling td o i 0] := by
  intro s b fs pc ⟨pre,hole,dst⟩ stored stream room
  have eq := buddy_eq i
  have limit : (mate i).val < 16777216 := (mate i).isLt
  have al : buddyLow i%8=0 := by unfold buddyLow pairAt;omega
  have hi : buddyLow i+64 ≤ proofBase := by
    have lim2 : i.val < 16777216 := i.isLt
    unfold buddyLow pairAt; unfold proofBase; omega
  have aw := room.left.fast
  have low := aw.1
  have back : fastEnd fs - 16 + 16 = fastEnd fs :=
    Nat.sub_add_cancel (by omega)
  apply (pairWords_cut o (y := buddyLow i) pc stream.cursor pre.2 (by unfold proofBase at hi;omega) al aw back
    (hi.trans aw.1)).reaches.imp
  rintro v ⟨pv,cv,keep,k27⟩
  refine ⟨pv,⟨⟨pre.1.stable cv.stable,k27.trans pre.2⟩,hole.move cv.stable.x19 keep,cv.stable.x12.trans dst⟩,cv.frame aw.1,?_⟩
  apply cv.streams (v := leaves (sparse td) (mate i)) stream
    (by change fastEnd fs - 16 + 48 = _; omega) (by decide) room
  intro k hk
  rw [eq,← stored.digest (mate i)]
  exact (read_digest_word _ _ _ (by omega) (by omega)).symm

end C20B
