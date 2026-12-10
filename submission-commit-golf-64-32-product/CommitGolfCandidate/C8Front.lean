import CommitGolfCandidate.C8Marks

/-! # C8: the front of the opener (words 0–4636)

From the official initial state of the opening program:

* with no positions, words 0–10 halt with `a1 = 0` (`open_empty`);
* otherwise the register copies, the group-marking loop (words 15–20, one group mark per
  position), mark propagation, the frontier scan and the record-loop setup run to word 4637 in
  `4630 + 6k` cycles with no call, establishing `RI td P 0` (`open_front`).

Every access is checked: the front cannot fault on any trapdoor or position set. -/

namespace CommitGolfCandidate.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec TwoPermutationPrototype TwoPermutationPrototype.RV64
open CommitGolfCandidate.C7 (AS Sim MEq arun AValid mbA IDXw ww_same ww_ne mark_addr astep_lbu astep_sb
  mbA_store sb_addr arun_append flPre flPre_length arun_get_of_not_mem sim_setPC)

set_option autoImplicit false

/-! ### Code placement -/

theorem OCodeAt.of_split {xs ys zs : List Instr} (h : oprog = xs ++ (ys ++ zs)) : OCodeAt xs.length ys := by
  intro i hi
  rw [h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi]

theorem OCodeAt.sub {k m : Nat} {big ops : List Instr} (hk : OCodeAt k big) (hm : m + ops.length ≤ big.length)
    (h : (big.drop m).take ops.length = ops) : OCodeAt (k + m) ops := by
  intro i hi
  have := hk (m + i) (by omega)
  rw [← Nat.add_assoc] at this
  rw [this]
  conv_rhs => rw [← h]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop]

theorem ofsCode_length : ∀ l : List Nat, (ofsCode l).length = 7 * l.length
  | [] => rfl
  | n :: rest => by
    show (ofsBlock n ++ ofsCode rest).length = _
    rw [List.length_append, ofsCode_length rest, List.length_cons]
    show 7 + 7 * rest.length = _
    ring

theorem codeAt_oFront : OCodeAt 0 OData.oFront :=
  OCodeAt.of_split (xs := []) (zs := C6.mpCode 255 ++ (OData.oHead ++ (ofsCode C6.fsOrder ++ OData.oTail))) rfl

theorem oprog_tail_split : oprog = (OData.oFront ++ C6.mpCode 255 ++ OData.oHead ++ ofsCode C6.fsOrder) ++
    (OData.oTail ++ []) := by
  simp only [oprog, List.append_assoc, List.append_nil]

theorem codeAt_oTail : OCodeAt 4612 OData.oTail := by
  have h := OCodeAt.of_split oprog_tail_split
  have hl : (OData.oFront ++ C6.mpCode 255 ++ OData.oHead ++ ofsCode C6.fsOrder).length = 4612 := by
    simp only [List.length_append, C6.mpCode_length, ofsCode_length, C6.fsOrder_len]
    rfl
  rwa [hl] at h

/-- Words 21–4636: mark propagation, the scan head, the frontier scan, the record-loop setup. -/
def setupS : List Instr := OData.oTail.take 25

def frontS : List Instr := C6.mpCode 255 ++ (OData.oHead ++ (ofsCode C6.fsOrder ++ setupS))

theorem codeAt_frontS : OCodeAt 21 frontS := by
  have h := OCodeAt.of_split (xs := OData.oFront) (ys := frontS) (zs := OData.oTail.drop 25)
    (by simp only [oprog, frontS, setupS, List.append_assoc, List.take_append_drop])
  exact h

set_option maxRecDepth 65536 in
theorem frontS_length : frontS.length = 4616 := by decide +kernel

set_option maxRecDepth 65536 in
theorem frontS_straight : frontS.all C7.Straight = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem frontS_cost : ocost frontS = 4619 := by decide +kernel

/-! ### Frame registers and the group-marking loop -/

/-- Word index of the proof buffer. -/
def PRw : Nat := 1577059340

/-- Registers fixed by words 0–5. -/
structure FO (P : Positions) (a : AS) : Prop where
  x8 : a.get .x8 = BitVec.ofNat 64 (8 * TDw)
  x9 : a.get .x9 = BitVec.ofNat 64 (8 * IDXw)
  x18 : a.get .x18 = BitVec.ofNat 64 P.card
  x19 : a.get .x19 = BitVec.ofNat 64 (8 * PRw)
  x20 : a.get .x20 = 2048#64

def foRegs : List Reg := [.x8, .x9, .x18, .x19, .x20]

theorem FO.of {P : Positions} {a b : AS} (f : FO P a) (h : ∀ g, g ∈ foRegs → b.get g = a.get g) : FO P b :=
  ⟨(h _ (by decide)).trans f.x8, (h _ (by decide)).trans f.x9, (h _ (by decide)).trans f.x18,
    (h _ (by decide)).trans f.x19, (h _ (by decide)).trans f.x20⟩

theorem fnf {g r : Reg} (hg : g ∈ foRegs) (hr : r ∉ foRegs) : g ≠ r := fun e => hr (e ▸ hg)

/-- Groups marked after `i` positions. -/
def GiO (P : Positions) (i : Nat) : Finset Nat := (Finset.range i).image fun j => 256 + (posO P j).val / 2 ^ 16

theorem GiO_succ (P : Positions) (i : Nat) : GiO P (i + 1) = insert (256 + (posO P i).val / 2 ^ 16) (GiO P i) := by
  unfold GiO
  rw [Finset.range_add_one, Finset.image_insert]

theorem GiO_card (P : Positions) : GiO P P.card = grpO P := rfl

/-- Group-marking loop state at word 15, before position `i`. -/
structure OL (td : TD) (P : Positions) (i : Nat) (a : AS) : Prop where
  fo : FO P a
  il : i < P.card
  x6 : a.get .x6 = BitVec.ofNat 64 (8 * (IDXw + i))
  x7 : a.get .x7 = BitVec.ofNat 64 (8 * (IDXw + P.card))
  x30 : a.get .x30 = 1#64
  mem : ∀ X, 64 ≤ X → a.m X = memoryView (ost0 td P) X
  marks : ∀ n, n < 512 → mbA a.m n = C6.b2 (decide (n ∈ GiO P i))

/-- State at word 21, ready for mark propagation. -/
structure MS (td : TD) (P : Positions) (a : AS) : Prop where
  fo : FO P a
  mem : ∀ X, 64 ≤ X → a.m X = memoryView (ost0 td P) X
  marks : MPm (grpO P) 255 a.m

def mlA : List Instr := [.LD .x28 .x6 0#12, .SRLI .x28 .x28 16#6, .ADD .x28 .x28 .x20, .SB .x28 .x30 2304#12,
  .ADDI .x6 .x6 8#12]

theorem ml_facts {td : TD} {P : Positions} {i : Nat} {a : AS} (ol : OL td P i a) :
    AValid a mlA ∧
    (arun a mlA).m = writeWord a.m ((256 + (posO P i).val / 65536) / 8)
        (replaceByte (a.m ((256 + (posO P i).val / 65536) / 8)) ((256 + (posO P i).val / 65536) % 8) 1#8) ∧
      (arun a mlA).get .x6 = BitVec.ofNat 64 (8 * (IDXw + (i + 1))) ∧
      ∀ r, r ≠ .x28 → r ≠ .x6 → (arun a mlA).get r = a.get r := by
  have hK := cardO_le P
  have il := ol.il
  have hp := posO_lt P i
  have vq := oview_pos td P il
  generalize hP : (posO P i).val = p at hp vq ⊢
  have hI : 8 * (IDXw + i) < 2 ^ 64 := by unfold IDXw; omega
  have hld : a.m ((C7.ea a .x6 0#12).toNat / 8) = BitVec.ofNat 64 p := by
    unfold C7.ea
    rw [ol.x6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hI, show 8 * (IDXw + i) / 8 = IDXw + i by omega, ol.mem _ (by unfold IDXw; omega), vq]
  set b1 := C7.astep a (.LD .x28 .x6 0#12) with hb1
  have b1e : b1 = a.set .x28 (BitVec.ofNat 64 p) := by rw [hb1, ← hld]; rfl
  set b3 := C7.astep (C7.astep b1 (.SRLI .x28 .x28 16#6)) (.ADD .x28 .x28 .x20) with hb3
  have b3m : b3.m = a.m := by rw [hb3, b1e]; simp only [C7.astep, AS.m_set]
  have b3x28 : b3.get .x28 = BitVec.ofNat 64 (p / 65536 + 2048) := by
    rw [hb3, b1e]
    simp only [C7.astep, AS.get_set_self _ _ (show Reg.x28 ≠ .x0 by decide),
      AS.get_set_ne _ _ (show Reg.x20 ≠ .x28 by decide), ol.fo.x20]
    rw [show (16#6 : BitVec 6).toNat = 16 from rfl, C7.shr_ofNat _ _ (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have b3o : ∀ r, r ≠ .x28 → b3.get r = a.get r := by
    intro r hr
    rw [hb3, b1e]
    simp only [C7.astep]
    rw [AS.get_set_ne _ _ hr, AS.get_set_ne _ _ hr, AS.get_set_ne _ _ hr]
  have hA : b3.get .x28 + signExtend12 2304#12 = BitVec.ofNat 64 (256 + p / 65536) := by
    rw [b3x28]; exact sb_addr (p / 65536)
  have e : arun a mlA = C7.astep (C7.astep b3 (.SB .x28 .x30 2304#12)) (.ADDI .x6 .x6 8#12) := rfl
  have x30 : b3.get .x30 = 1#64 := (b3o _ (by decide)).trans ol.x30
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, trivial, trivial, ?_, trivial, trivial⟩
    · show (C7.ea a .x6 0#12).toNat + 8 ≤ 2 ^ 36 ∧ (C7.ea a .x6 0#12).toNat % 8 = 0
      unfold C7.ea
      rw [ol.x6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hI]
      unfold IDXw; omega
    · show (C7.ea b3 .x28 2304#12).toNat + 1 ≤ 2 ^ 36
      unfold C7.ea
      rw [hA, BitVec.toNat_ofNat]
      omega
  · rw [e, astep_sb b3 _ _ _ hA (by omega), x30]
    simp only [C7.astep, AS.m_set, AS.st8, b3m]
    rfl
  · rw [e]
    simp only [C7.astep]
    rw [AS.get_set_self _ _ (by decide), AS.get_st8, b3o _ (by decide), ol.x6]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold IDXw at hI ⊢
    rw [show signExtend12 8#12 = 8#64 from rfl]
    simp only [BitVec.toNat_ofNat]
    omega
  · intro r h28 h6
    rw [e]
    simp only [C7.astep]
    rw [AS.get_set_ne _ _ h6, AS.get_st8, b3o r h28]

theorem mlA_straight : mlA.all C7.Straight = true := rfl

theorem ocost_mlA : ocost mlA = 5 := rfl

/-- **The group-marking loop** from position `i` to its end at word 21. -/
theorem ml_loop (td : TD) (P : Positions) (ans : Ans) (cs : Coins) :
    ∀ d i (st : MachineState) (a : AS), i + d = P.card → Sim st a → st.pc.toNat = 4096 + 4 * 15 → OL td P i a →
    ORuns ⟨st, ans, cs⟩ (fun c' cy k => k = 0 ∧ cy = 6 * d ∧ c'.ans = ans ∧ c'.cs = cs ∧
      ∃ a', Sim c'.st a' ∧ c'.st.pc.toNat = 4096 + 4 * 21 ∧ MS td P a')
  | 0, i, _, _, hd, _, _, ol => absurd ol.il (by omega)
  | d + 1, i, st, a, hd, hs, hpc, ol => by
    obtain ⟨v, fm, f6, fo⟩ := ml_facts ol
    have hc : OCodeAt 15 mlA := OCodeAt.sub (k := 0) (m := 15) codeAt_oFront (by decide) (by decide)
    have c20 : oprog.getD 20 .ECALL = .BNE .x6 .x7 8172#13 := codeAt_oFront 20 (by decide)
    rw [← orun_arun a mlA mlA_straight] at fm f6 fo
    have hK := cardO_le P
    have il := ol.il
    refine oruns_straight_then hs hpc (ovalid_of_avalid a mlA mlA_straight v) (ostraight_all mlA_straight) hc
      (by decide) ?_
    intro st1 hs1 hpc1
    have hpc1' : st1.pc.toNat = 4096 + 4 * 20 := hpc1
    set a1 := orun a mlA
    have x7 : a1.get .x7 = BitVec.ofNat 64 (8 * (IDXw + P.card)) := (fo .x7 (by decide) (by decide)).trans ol.x7
    have hp := posO_lt P i
    have mem1 : ∀ X, 64 ≤ X → a1.m X = memoryView (ost0 td P) X := by
      intro X hX; rw [fm, ww_ne _ _ (by omega)]; exact ol.mem X hX
    have marks1 : ∀ n, n < 512 → mbA a1.m n = C6.b2 (decide (n ∈ GiO P (i + 1))) := by
      intro n hn
      rw [fm, mbA_store, GiO_succ]
      by_cases h : n = 256 + (posO P i).val / 65536
      · rw [ite_eq_left h, h]; simp [C6.b2]
      · rw [ite_eq_right h, ol.marks n hn, show (2 : ℕ) ^ 16 = 65536 from rfl]
        simp [Finset.mem_insert, h]
    have fo1 : FO P a1 := ol.fo.of fun g hg => fo g (fnf hg (by decide)) (fnf hg (by decide))
    refine ORuns.step0 (gstep_bne hs1 hpc1' (by decide) c20) ?_
    rw [f6, x7]
    by_cases hlast : i + 1 = P.card
    · -- the last position: fall through to mark propagation
      have hb : (BitVec.ofNat 64 (8 * (IDXw + (i + 1))) != BitVec.ofNat 64 (8 * (IDXw + P.card))) = false := by
        rw [hlast]; simp
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      refine ORuns.refl ⟨rfl, by rw [ocost_mlA]; omega, rfl, rfl, a1, sim_setPC hs1 _, ?_, fo1, mem1, ?_⟩
      · show (st1.pc + 4).toNat = _
        exact opc_next hpc1' (by decide)
      · intro n hn
        rw [marks1 n hn, hlast, GiO_card]
        by_cases h : 255 < n
        · rw [ite_eq_left h, C6.cm_leaf _ (by omega)]
        · rw [ite_eq_right h]
          have : n ∉ grpO P := fun hm => by have := (grpO_ok P n hm).1; omega
          simp [this, C6.b2]
    · have hb : (BitVec.ofNat 64 (8 * (IDXw + (i + 1))) != BitVec.ofNat 64 (8 * (IDXw + P.card))) = true := by
        rw [bne_iff_ne]
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold IDXw; omega),
          Nat.mod_eq_of_lt (by unfold IDXw; omega)] at this
        omega
      simp only [hb, ↓reduceIte]
      have hpc2 : (st1.setPC (st1.pc + signExtend13 8172#13)).pc.toNat = 4096 + 4 * 15 := by
        show (st1.pc + signExtend13 8172#13).toNat = _
        exact (opc_back hpc1' (d := 5) (by decide) (by decide) (by decide)).trans (by decide)
      have ol' : OL td P (i + 1) a1 := ⟨fo1, by omega, f6, x7, (fo _ (by decide) (by decide)).trans ol.x30, mem1, marks1⟩
      refine (ml_loop td P ans cs d (i + 1) _ a1 (by omega) (sim_setPC hs1 _) hpc2 ol').mono ?_
      rintro c' cy k ⟨hk, hcy, ha, hcs, rest⟩
      exact ⟨hk, by rw [hcy, ocost_mlA]; omega, ha, hcs, rest⟩

end CommitGolfCandidate.C8
