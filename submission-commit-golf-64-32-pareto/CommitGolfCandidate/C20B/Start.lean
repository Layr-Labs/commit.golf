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
    (x.setWidth 256).extractLsb' 64 56 = x.extractLsb' 64 56 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,decide_eq_true (by omega : 64+j < 256),
    Bool.true_and]

theorem SaltEmitted.frame {s t : MachineState} {a b u y : Nat}
    (e : SaltEmitted s t a b u y) (ha : proofBase ≤ a) (hb : proofBase ≤ b) (hi : b < 2^64)
    (hiA : a < 2^64) : Frame s t := by
  refine ⟨e.stable.rest, fun z _ hz => ?_⟩
  have ez : z = bv z.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt z.isLt]
  rw [ez]
  change wordAt t z.toNat = wordAt s z.toNat
  rw [e.below (hz.trans_le hb) hi]
  unfold storeSalt wordAt
  exact MachineState.getMem_setMem_ne (address_ne ((hz.trans_le hb).trans hi) hiA (by omega))

theorem SaltEmitted.streams {s t : MachineState} {base y : Nat} {fs : Fields} {v : Digest}
    (e : SaltEmitted s t (fastEnd fs) (slowEnd base fs) (fill fs) y)
    (h : Streams s base fs) (room : Room base (fs ++ [(120, v)]))
    (src0 : wordAt s (y+312) = v.extractLsb' 0 64)
    (src1 : (wordAt s (y+320)).extractLsb' 0 56 = v.extractLsb' 64 56) :
    StreamsL 8 t base (fs ++ [(120, v)]) := by
  let a := fastEnd fs
  let b := slowEnd base fs
  have apart : a + 8 ≤ base := by
    have hf := room.fits
    rw [fastEnd_append] at hf
    simp only [widths, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hf
    unfold a; omega
  have high : b < 2^64 := by
    have hhi := room.left.hi
    unfold b slowEnd cursorAt at hhi ⊢; omega
  have roomab : a + 8 ≤ b := apart.trans (Nat.le_add_right _ _)
  have hiA : a < 2^64 := by omega
  have fast : Written t proofBase (fastBits fs) := by
    apply h.fast.move
    intro x _ lt
    have hlt : x < a := lt
    rw [e.below (by omega) high]
    unfold storeSalt wordAt
    exact MachineState.getMem_setMem_ne (address_ne (by omega) hiA (by omega))
  have wa : fastBits (fs ++ [(120, v)]) = fastBits fs ++ wordPart 120 v := by simp [fastBits]
  have wb : slowBits (fs ++ [(120, v)]) = slowBits fs ++ restPart 120 v := by simp [slowBits]
  have rem_eq : restPart 120 v = (List.range 56).map (s.getMem (bv (y+320))).getLsbD := by
    apply List.ext_getElem
    · simp [restPart, fieldBits]
    · intro j hj1 hj2
      simp only [restPart, fieldBits, List.getElem_drop, List.getElem_map, List.getElem_range]
      have hj : j < 56 := by simpa using hj2
      have hb := congrArg (fun w => w.getLsbD j) src1
      simp only [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and, Nat.zero_add] at hb
      exact hb.symm
  have prev' : Written t base (slowBits fs) := by
    apply h.slow.move
    intro x lo hi
    rw [e.below hi high]
    unfold storeSalt wordAt
    exact MachineState.getMem_setMem_ne (address_ne (hi.trans high) hiA (by omega))
  have ⟨sl, cr⟩ : Written t base (slowBits fs ++ restPart 120 v) ∧
      WordBits (t.getReg .x24) (remainder (slowBits fs ++ restPart 120 v)) := by
    rw [rem_eq]
    apply slow_extend prev' h.carry (by decide : 0 < 56) (by decide : 56 < 64)
    · exact fun lt => (e.small lt).2
    · intro ge
      refine ⟨?_, (e.full ge).2⟩
      unfold wordAt MachineState.getMem
      rw [(e.full ge).1]
      exact MachineState.getMem_setMem_eq
  constructor
  · rw [wa]
    apply fast_extend fast
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [Nat.mul_zero, Nat.add_zero, e.below (by change a < b; omega) high]
    unfold storeSalt wordAt
    rw [MachineState.getMem_setMem_eq]
    exact src0
  · rw [wb]; exact sl
  · rw [wb]; exact cr
  · have size : (wordPart 120 v).length = 64 := by
      simp only [wordPart, fieldBits, List.length_take, List.length_map, List.length_range]; omega
    have tail : (restPart 120 v).length = 56 := by
      simp only [restPart, fieldBits, List.length_drop, List.length_map, List.length_range]
    rw [wa, wb]
    change Cursor (cursorAt proofBase (fastBits fs ++ wordPart 120 v) - 8)
      (cursorAt base (slowBits fs ++ restPart 120 v))
      ((slowBits fs ++ restPart 120 v).length % 64) t
    simp only [cursorAt, List.length_append, size, tail]
    have cur := e.cursor
    unfold fastEnd slowEnd fill cursorAt at cur
    convert cur using 1 <;> omega

theorem salt_stage {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (addr : Nat) :
    Stage 0 8 o r.2 (fun s => Incoming i addr s ∧ Consts s) (fun s => OnPair i s ∧ Consts s)
      2943 2969 [saltField r.2 o i] := by
  intro s b fs pc ⟨pre,k⟩ stored stream room
  refine (recover_record o ok pc stored pre.tag pre.trap pre.pairs pre.loc pre.valid pre.value
    stream.cursor k).bind ?_
  rintro v ⟨pv,salt,_,mem,rest,cur,carry,idx,wi,bud⟩
  have kv := k.move rest
  have sv := stream.move room.left (fun z hz => mem z (by unfold proofBase at hz;omega)) cur carry
  have aw := room.left.fast
  have bw := room.left.slow
  apply (saltWords_cut o (y := 0) pv cur (Nat.mod_lt _ (by decide)) rfl (by decide) (by decide) aw bw
    (le_trans (by decide : 0+328 ≤ proofBase) aw.1) kv.x4 kv.x8).reaches.imp
  rintro t ⟨pt,ct,kt⟩
  have fr : Frame s v := ⟨rest,fun z lo _ => mem z (by omega)⟩
  have hiA : fastEnd fs < 2^64 := by have := aw.2.1; omega
  have hiB : slowEnd b fs < 2^64 := by have := bw.2.1; omega
  refine ⟨pt,⟨⟨⟨wi.stable ct.stable,ct.stable.x19.trans idx⟩,kt.trans bud⟩,kv.move ct.stable.rest⟩,
    fr.trans (ct.frame aw.1 bw.1 hiB hiA),?_⟩
  apply ct.streams sv room
  · rw [salt_extract0, show recoverSalt (sparse r.2) (perm o) i = salts i from read_salt ok.2 i]
    exact salt.1
  · rw [salt_extract1, show recoverSalt (sparse r.2) (perm o) i = salts i from read_salt ok.2 i]
    exact salt.2

/-- The buddy's base minus 32, as computed by `sub x27,x26,x2` with `x2 = 32·(i mod 2)`. -/
def buddyLow (i : Index) := 8589934592+pairAt i-32*(i.val%2)

theorem buddy_eq (i : Index) : buddyLow i + 208 = 8589934592+digestAt (mate i) := by
  unfold buddyLow digestAt pairAt mate
  dsimp only
  by_cases e : i.val%2=0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr e),e];omega
  · have odd : i.val%2=1 := by omega
    rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr odd),odd];omega

theorem buddy_stage (o : Oracle) (td : TD) (i : Index) :
    Stage 8 40 o td (OnPair i) (Chosen i) 2969 2977 [sibling td o i 0] := by
  intro s b fs pc pre stored stream room
  have eq := buddy_eq i
  have limit : (mate i).val < 16777216 := (mate i).isLt
  have al : buddyLow i%8=0 := by unfold buddyLow pairAt;omega
  have hi : buddyLow i+240 ≤ proofBase := by
    have lim2 : i.val < 16777216 := i.isLt
    unfold buddyLow pairAt; unfold proofBase; omega
  have aw := room.left.fast
  have low := aw.1
  have back : fastEnd fs - 8 + 8 = fastEnd fs :=
    Nat.sub_add_cancel (by omega)
  apply (pairWords_cut o (y := buddyLow i) pc stream.cursor pre.2 (by unfold proofBase at hi;omega) al aw back
    (hi.trans aw.1)).reaches.imp
  rintro v ⟨pv,cv⟩
  refine ⟨pv,pre.1.stable cv.stable,cv.frame aw.1,?_⟩
  apply cv.streams (v := leaves (sparse td) (mate i)) stream
    (by change fastEnd fs - 8 + 40 = _; omega) (by decide) room
  intro k hk
  rw [eq,← stored.digest (mate i)]
  exact (read_digest_word _ _ _ (by omega) (by omega)).symm

end C20B
