import CommitGolfCandidate.GradedReference.C8Load
import CommitGolfCandidate.GradedReference.C7Init

/-! # C8: the opener's mark computation, on the abstract machine

The opener's front shares its mark propagation (`C6.mpCode 255`) with the checker and its frontier
scan with the checker's minus the height-16 count. Here both are evaluated as whole straight runs
by induction over the generated code, together with every access check (the opener must not fault
on any input, so validity is proved, not assumed). -/

namespace GradedParent.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedTwoPermutation GradedTwoPermutation.RV64
open GradedParent.C7 (AS Sim MEq arun AValid mbA IDXw ww_same ww_ne mark_addr astep_lbu astep_sb
  mbA_store sb_addr arun_append flPre flPre_length flPre_succ fs_pre fsPre one_shl3 arun_get_of_not_mem)

set_option autoImplicit false

/-! ### Straight code on C7's abstract machine -/

theorem orun_arun : ∀ (a : AS) (ops : List Instr), ops.all C7.Straight = true → orun a ops = arun a ops
  | _, [], _ => rfl
  | a, i :: is, h => by
    have h' : C7.Straight i = true ∧ is.all C7.Straight = true := by simpa using h
    rw [orun_cons, C7.arun_cons, ostep_straight h'.1]
    exact orun_arun _ is h'.2

theorem ovalid_of_avalid : ∀ (a : AS) (ops : List Instr), ops.all C7.Straight = true → AValid a ops → OValid a ops
  | _, [], _, _ => trivial
  | a, i :: is, h, ⟨h1, h2⟩ => by
    have h' : C7.Straight i = true ∧ is.all C7.Straight = true := by simpa using h
    refine ⟨h1, ?_⟩
    rw [ostep_straight h'.1]
    exact ovalid_of_avalid _ is h'.2 h2

theorem ostraight_all {ops : List Instr} (h : ops.all C7.Straight = true) : ops.all OStraight = true := by
  rw [List.all_eq_true] at h ⊢
  intro i hi
  simp [OStraight, h i hi]

theorem AValid.app : ∀ {a : AS} {xs ys : List Instr}, AValid a xs → AValid (arun a xs) ys → AValid a (xs ++ ys)
  | _, [], _, _, h => h
  | _, _ :: _, _, ⟨h1, h2⟩, h => ⟨h1, AValid.app h2 h⟩

theorem ea_mark {a : AS} (x20 : a.get .x20 = 2048#64) {x : Nat} (hx : x < 512) :
    (C7.ea a .x20 (BitVec.ofNat 12 (2048 + x))).toNat = x := by
  unfold C7.ea; rw [x20, mark_addr x hx, BitVec.toNat_ofNat]; omega

/-! ### Mark propagation (opener words 21–1040) -/

/-- Marks before propagation block `n`: final above `n`, zero at and below. -/
def MPm (G : Finset Nat) (n : Nat) (m : Memory) : Prop :=
  ∀ p, p < 512 → mbA m p = if n < p then C6.b2 (C5.capMarked G p) else 0

theorem mp_block (G : Finset Nat) {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 255) {a : AS} (x20 : a.get .x20 = 2048#64)
    (mk : MPm G n a.m) :
    AValid a (C6.mpBlock n) ∧
    (arun a (C6.mpBlock n)).m = writeWord a.m (n / 8) (replaceByte (a.m (n / 8)) (n % 8) (C6.b2 (C5.capMarked G n))) ∧
    ∀ r, r ≠ .x28 → r ≠ .x29 → (arun a (C6.mpBlock n)).get r = a.get r := by
  have m2 : mbA a.m (2 * n) = C6.b2 (C5.capMarked G (2 * n)) := by
    rw [mk _ (by omega), ite_eq_left (by omega)]
  have m3 : mbA a.m (2 * n + 1) = C6.b2 (C5.capMarked G (2 * n + 1)) := by
    rw [mk _ (by omega), ite_eq_left (by omega)]
  have g1 : ∀ v : Word, (a.set .x28 v).get .x20 = 2048#64 := fun v => (AS.get_set_ne _ _ (by decide)).trans x20
  have g2 : ∀ v w : Word, ((a.set .x28 v).set .x29 w).get .x20 = 2048#64 := fun v w =>
    (AS.get_set_ne _ _ (by decide)).trans (g1 v)
  have g3 : ∀ v w u : Word, (((a.set .x28 v).set .x29 w).set .x28 u).get .x20 = 2048#64 := fun v w u =>
    (AS.get_set_ne _ _ (by decide)).trans (g2 v w)
  have v : AValid a (C6.mpBlock n) := by
    refine ⟨?_, ?_, trivial, ?_, trivial⟩
    · show (C7.ea a .x20 _).toNat + 1 ≤ 2 ^ 36
      rw [ea_mark x20 (by omega)]; omega
    · show (C7.ea (a.set .x28 _) .x20 _).toNat + 1 ≤ 2 ^ 36
      rw [show (2048 + 2 * n + 1 : Nat) = 2048 + (2 * n + 1) by omega, ea_mark (g1 _) (by omega)]; omega
    · show (C7.ea (((a.set .x28 _).set .x29 _).set .x28 _) .x20 _).toNat + 1 ≤ 2 ^ 36
      rw [ea_mark (g3 _ _ _) (by omega)]; omega
  refine ⟨v, ?_⟩
  have e : arun a (C6.mpBlock n) = C7.astep (C7.astep (C7.astep (C7.astep a
      (.LBU .x28 .x20 (BitVec.ofNat 12 (2048 + 2 * n)))) (.LBU .x29 .x20 (BitVec.ofNat 12 (2048 + 2 * n + 1))))
      (.OR .x28 .x28 .x29)) (.SB .x20 .x28 (BitVec.ofNat 12 (2048 + n))) := rfl
  rw [e, astep_lbu a _ _ _ (A := 2 * n) (by rw [x20]; exact mark_addr _ (by omega)) (by omega), m2,
    astep_lbu _ _ _ _ (A := 2 * n + 1) (by
      rw [AS.get_set_ne _ _ (by decide), x20, show 2048 + 2 * n + 1 = 2048 + (2 * n + 1) by omega]
      exact mark_addr _ (by omega)) (by omega), AS.m_set, m3]
  simp only [C7.astep, C7.ea, AS.m_set, AS.get_set_self _ _ (show Reg.x28 ≠ .x0 by decide),
    AS.get_set_self _ _ (show Reg.x29 ≠ .x0 by decide), AS.get_set_ne _ _ (show Reg.x28 ≠ .x29 by decide),
    AS.get_set_ne _ _ (show Reg.x20 ≠ .x28 by decide), AS.get_set_ne _ _ (show Reg.x20 ≠ .x29 by decide), x20]
  rw [mark_addr n (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), C6.or_b2,
    ← C6.cm_int _ h1 (by omega)]
  refine ⟨by simp only [AS.st8, AS.m_set], fun r h28 h29 => ?_⟩
  rw [AS.get_st8, AS.get_set_ne _ _ h28, AS.get_set_ne _ _ h29, AS.get_set_ne _ _ h28]

/-- **Mark propagation, blocks `n … 1`.** -/
theorem mp_run (G : Finset Nat) : ∀ n, n ≤ 255 → ∀ (a : AS), a.get .x20 = 2048#64 → MPm G n a.m →
    AValid a (C6.mpCode n) ∧ MPm G 0 (arun a (C6.mpCode n)).m ∧
    (∀ X, 64 ≤ X → (arun a (C6.mpCode n)).m X = a.m X) ∧
    ∀ r, r ≠ .x28 → r ≠ .x29 → (arun a (C6.mpCode n)).get r = a.get r
  | 0, _, _, _, mk => ⟨trivial, mk, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | n + 1, hn, a, x20, mk => by
    obtain ⟨v, fm, fo⟩ := mp_block G (n := n + 1) (by omega) hn x20 mk
    have x20b : (arun a (C6.mpBlock (n + 1))).get .x20 = 2048#64 := (fo _ (by decide) (by decide)).trans x20
    have mkb : MPm G n (arun a (C6.mpBlock (n + 1))).m := by
      intro p hp
      rw [fm, mbA_store]
      by_cases hpn : p = n + 1
      · rw [ite_eq_left hpn, hpn, ite_eq_left (by omega)]
      · rw [ite_eq_right hpn, mk p hp]
        by_cases h : n + 1 < p
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
    obtain ⟨v', mk', mem', fo'⟩ := mp_run G n (by omega) _ x20b mkb
    have e : arun a (C6.mpCode (n + 1)) = arun (arun a (C6.mpBlock (n + 1))) (C6.mpCode n) := by
      show arun a (C6.mpBlock (n + 1) ++ C6.mpCode n) = _
      rw [arun_append]
    refine ⟨AValid.app v v', ?_, ?_, ?_⟩
    · rw [e]; exact mk'
    · intro X hX; rw [e, mem' X hX, fm, ww_ne _ _ (by omega)]
    · intro r h28 h29; rw [e, fo' r h28 h29, fo r h28 h29]

/-! ### The frontier scan (opener words 1042–4611) -/

theorem ofsBlock_eq (n : Nat) : ofsBlock n = fsPre n := rfl

/-- Scan state before block `b`: final marks, the frontier list so far at words `64 …`. -/
structure FS (G : Finset Nat) (b : Nat) (a : AS) : Prop where
  x20 : a.get .x20 = 2048#64
  marks : ∀ p, p < 512 → mbA a.m p = if 0 < p then C6.b2 (C5.capMarked G p) else 0
  x6 : a.get .x6 = BitVec.ofNat 64 (8 * (64 + C6.cntP G b))
  fl : ∀ i < C6.cntP G b, a.m (64 + i) = BitVec.ofNat 64 ((flPre G b).getD i 0)

theorem fs_block (G : Finset Nat) {b : Nat} (hb : b < 510) {a : AS} (fs : FS G b a) :
    AValid a (ofsBlock (C6.node b)) ∧ FS G (b + 1) (arun a (ofsBlock (C6.node b))) ∧
    (∀ X, X ≠ 64 + C6.cntP G b → (arun a (ofsBlock (C6.node b))).m X = a.m X) ∧
    ∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → r ≠ .x6 → (arun a (ofsBlock (C6.node b))).get r = a.get r := by
  obtain ⟨hn1, hn2⟩ := C6.node_range hb
  have hcnt := C6.cntP_le G b
  have m1 : mbA a.m (C6.node b) = C6.b2 (C5.capMarked G (C6.node b)) := by
    rw [fs.marks _ hn2, ite_eq_left (by omega)]
  have m2 : mbA a.m (C6.node b / 2) = C6.b2 (C5.capMarked G (C6.node b / 2)) := by
    rw [fs.marks _ (by omega), ite_eq_left (by omega)]
  obtain ⟨pm, p6, po⟩ := fs_pre a (W := 64 + C6.cntP G b) hn1 hn2 (by omega) fs.x20 fs.x6 m1 m2
  have x20 := fs.x20
  have v : AValid a (ofsBlock (C6.node b)) := by
    have g1 : ∀ v : Word, (a.set .x28 v).get .x20 = 2048#64 := fun v => (AS.get_set_ne _ _ (by decide)).trans x20
    have h6 : ∀ (v w u t : Word), ((((a.set .x28 v).set .x29 w).set .x30 u).set .x31 t).get .x6 =
        BitVec.ofNat 64 (8 * (64 + C6.cntP G b)) := fun v w u t => by
      rw [AS.get_set_ne _ _ (by decide), AS.get_set_ne _ _ (by decide), AS.get_set_ne _ _ (by decide),
        AS.get_set_ne _ _ (by decide)]; exact fs.x6
    refine ⟨?_, ?_, trivial, trivial, ?_, trivial, trivial, trivial⟩
    · show (C7.ea a .x20 _).toNat + 1 ≤ 2 ^ 36
      rw [ea_mark x20 hn2]; omega
    · show (C7.ea (a.set .x28 _) .x20 _).toNat + 1 ≤ 2 ^ 36
      rw [ea_mark (g1 _) (by omega)]; omega
    · show (C7.ea ((((a.set .x28 _).set .x29 _).set .x30 _).set .x31 _) .x6 _).toNat + 8 ≤ 2 ^ 36 ∧
        (C7.ea ((((a.set .x28 _).set .x29 _).set .x30 _).set .x31 _) .x6 _).toNat % 8 = 0
      unfold C7.ea
      rw [h6, show signExtend12 (BitVec.ofNat 12 0) = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat]
      omega
  refine ⟨v, ⟨(po _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans x20, ?_, ?_, ?_⟩, ?_, po⟩
  · intro p hp
    unfold mbA
    rw [ofsBlock_eq, pm, ww_ne _ _ (by omega)]
    exact fs.marks p hp
  · rw [ofsBlock_eq, p6, C6.cntP_succ _ hb, ← Nat.add_assoc]
    rfl
  · intro i hi
    rw [ofsBlock_eq, pm, flPre_succ _ hb]
    rw [C6.cntP_succ _ hb] at hi
    by_cases hlt : i < C6.cntP G b
    · rw [ww_ne _ _ (by omega), fs.fl i hlt, List.getD_append _ _ _ _ (by rw [flPre_length]; exact hlt)]
    · have hfr : C6.fr G (C6.node b) = true := by
        by_contra h
        rw [ite_eq_right h] at hi
        omega
      have hi' : i = C6.cntP G b := by rw [ite_eq_left hfr] at hi; omega
      rw [hi', ww_same, List.getD_append_right _ _ _ _ (by rw [flPre_length]), flPre_length, Nat.sub_self,
        ite_eq_left hfr]
      rfl
  · intro X hX
    rw [ofsBlock_eq, pm, ww_ne _ _ hX]

theorem fsOrder_drop {b : Nat} (hb : b < 510) : C6.fsOrder.drop b = C6.node b :: C6.fsOrder.drop (b + 1) := by
  have hl : b < C6.fsOrder.length := by rw [C6.fsOrder_len]; exact hb
  rw [List.drop_eq_getElem_cons hl]
  congr 1
  unfold C6.node
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]

/-- **The frontier scan, blocks `b …`.** -/
theorem fs_run (G : Finset Nat) : ∀ d b, b + d = 510 → ∀ (a : AS), FS G b a →
    AValid a (ofsCode (C6.fsOrder.drop b)) ∧ FS G 510 (arun a (ofsCode (C6.fsOrder.drop b))) ∧
    (∀ X, 320 ≤ X → (arun a (ofsCode (C6.fsOrder.drop b))).m X = a.m X) ∧
    ∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → r ≠ .x6 → (arun a (ofsCode (C6.fsOrder.drop b))).get r = a.get r
  | 0, b, hb, a, fs => by
    have e : C6.fsOrder.drop b = [] := List.drop_eq_nil_of_le (by rw [C6.fsOrder_len]; omega)
    rw [e, show b = 510 by omega] at *
    exact ⟨trivial, fs, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  | d + 1, b, hb, a, fs => by
    have hcnt := C6.cntP_le G b
    obtain ⟨v, fs', fm, fo⟩ := fs_block G (b := b) (by omega) fs
    obtain ⟨v', fs'', fm', fo'⟩ := fs_run G d (b + 1) (by omega) _ fs'
    have e : arun a (ofsCode (C6.fsOrder.drop b)) =
        arun (arun a (ofsBlock (C6.node b))) (ofsCode (C6.fsOrder.drop (b + 1))) := by
      rw [fsOrder_drop (by omega)]
      show arun a (ofsBlock (C6.node b) ++ ofsCode (C6.fsOrder.drop (b + 1))) = _
      rw [arun_append]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [fsOrder_drop (by omega)]
      exact AValid.app v v'
    · rw [e]; exact fs''
    · intro X hX; rw [e, fm' X hX, fm X (by omega)]
    · intro r h28 h29 h30 h31 h6; rw [e, fo' r h28 h29 h30 h31 h6, fo r h28 h29 h30 h31 h6]

end GradedParent.C8
