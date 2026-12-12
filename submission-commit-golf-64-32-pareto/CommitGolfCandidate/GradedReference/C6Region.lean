import CommitGolfCandidate.GradedReference.C6Manual

/-! # C6: one step from the table region

`A_step` (ordinary instructions) and `A_call` (public calls, every reply) combine the kernel-checked
table (`entry_ok`), its soundness (`step_sound`, `call_sound`), the region frame lemmas and the
hand-proved edges of `C6Manual`. -/

namespace GradedParent.C6
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

set_option autoImplicit false

theorem manualOv_mem {man : List Manual} {s d : Nat} {ov : AState} (h : manualOv man s d = some ov) :
    ∃ m ∈ man, m.src = s ∧ m.dst = d ∧ m.ov = ov := by
  unfold manualOv at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨m, hm, rfl⟩ := h
  have hp := List.find?_some hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨m, List.mem_of_find?_eq_some hm, hp.1, hp.2, rfl⟩

theorem instr_at {k : Nat} {i : Instr} (h : Data.progA.getD k .ECALL = i) : prog.getD (base + k) .ECALL = i :=
  (prog_getD_A k).trans h

theorem tab_lt {k : Nat} {e : Entry} (he : Data.tab[k]? = some e) : k < 951 := by
  have := (List.getElem?_eq_some_iff.mp he).1
  rwa [tab_length] at this

theorem tab_region_le {k : Nat} {e : Entry} (he : Data.tab[k]? = some e) : e.region ≤ 16 :=
  tab_regions e (List.mem_of_getElem? he)

set_option maxRecDepth 4096 in
theorem tab_w0 : ∀ e ∈ Data.tab, e.region ≠ 5 → e.w = 0 := by decide +kernel

theorem pot_call (K : Nat) {w w' : Nat} (hw : w' + 1 ≤ w) {st nxt : MachineState}
    (regs : ∀ r : Reg, r.toNat ∈ foot 5 → nxt.getReg r = st.getReg r) (f : LowFrame st nxt) :
    pot K 5 w' nxt + 1 ≤ pot K 5 w st := by
  simp only [pot, jOf]
  rw [regEq regs .x14 (by decide), Cap_frame f]
  omega

/-- The generic (not hand-proved) part of a successor. -/
theorem generic_succ (K : Nat) {e e' : Entry} {st nxt : MachineState} {call : Bool} (hrg : e.region ≤ 16)
    (hw0 : e.region ≠ 5 → e.w = 0)
    (hinv : AInv K e st) (hH : Holds e'.st nxt) (frame : LowFrame st nxt)
    (hreg : (call = false ∧ e'.region = 0) ∨ (e'.region = e.region ∧
      (if call then e'.w + 1 ≤ e.w else e'.w ≤ e.w) ∧
      ∀ r : Reg, r.toNat ∈ foot e.region → nxt.getReg r = st.getReg r)) :
    AInv K e' nxt ∧ (if call then pot K e'.region e'.w nxt + 1 ≤ pot K e.region e.w st
      else pot K e'.region e'.w nxt ≤ pot K e.region e.w st) := by
  have G := G2.of_frame hinv.2.1 frame
  rcases hreg with ⟨hc, z⟩ | ⟨hr, hw, regs⟩
  · subst hc
    refine ⟨⟨hH, G, fun h => absurd z h⟩, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    rw [z]; simp [pot]
  · cases call
    · simp only [Bool.false_eq_true, ite_false] at hw ⊢
      by_cases h0 : e.region = 0
      · refine ⟨⟨hH, G, fun h => absurd (hr.trans h0) h⟩, ?_⟩
        rw [hr, h0]; simp [pot]
      · obtain ⟨hcap, hK1, g⟩ := hinv.2.2 h0
        refine ⟨⟨hH, G, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
        · rw [hr]; exact ghost_frame K hrg regs frame g
        · rw [hr]; exact pot_frame K hrg hw regs frame g
    · simp only [ite_true] at hw ⊢
      by_cases h5 : e.region = 5
      · obtain ⟨hcap, hK1, g⟩ := hinv.2.2 (by rw [h5]; decide)
        refine ⟨⟨hH, G, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
        · rw [hr]; exact ghost_frame K hrg regs frame g
        · rw [hr, h5]; rw [h5] at regs; exact pot_call K hw regs frame
      · have := hw0 h5; omega

theorem foldl_setByte_regs (f : Nat → BitVec 8) (addr : Word) :
    ∀ (l : List Nat) (st : MachineState),
      (l.foldl (fun s i => s.setByte (addr + BitVec.ofNat 64 i) (f i)) st).regs = st.regs := by
  intro l
  induction l with
  | nil => intro st; rfl
  | cons i rest ih => intro st; simp only [List.foldl_cons]; rw [ih]; rfl

theorem writeBits_getReg {bits : Nat} (st : MachineState) (addr : Word) (answer : BitVec bits) (r : Reg) :
    (writeBits st addr answer).getReg r = st.getReg r := by
  unfold writeBits
  rw [MachineState.getReg_setPC]
  cases r <;> simp only [MachineState.getReg, foldl_setByte_regs]

theorem writeOracleAnswer_getReg (st : MachineState) (addr : Word) (input : PublicSpec.Domain)
    (answer : PublicSpec.Range input) (r : Reg) :
    (writeOracleAnswer st addr input answer).getReg r = st.getReg r := by
  rcases input with q | q | q
  · exact writeBits_getReg st addr answer r
  · exact writeBits_getReg st addr answer r
  · exact writeBits_getReg st addr answer r

theorem tab_small {k : Nat} {e : Entry} (he : Data.tab[k]? = some e) :
    4096 + 4 * (base + k) + 4 < 18446744073709551616 := by
  have := tab_lt he
  show 4096 + 4 * (4879 + k) + 4 < _
  omega

theorem tab_w0_of {k : Nat} {e : Entry} (he : Data.tab[k]? = some e) : e.region ≠ 5 → e.w = 0 :=
  tab_w0 e (List.mem_of_getElem? he)

/-- **One ordinary step from the table region** keeps the invariant and does not raise the potential. -/
theorem A_step (K : Nat) (hK : K ≤ 16777216) {k : Nat} {e : Entry} {st nxt : MachineState}
    (he : Data.tab[k]? = some e) (hpc : st.pc.toNat = 4096 + 4 * (base + k)) (hinv : AInv K e st)
    (hstep : ordinaryStep st (.base (prog.getD (base + k) .ECALL)) = some nxt) :
    ∃ k' e', Data.tab[k']? = some e' ∧ nxt.pc.toNat = 4096 + 4 * (base + k') ∧
      AInv K e' nxt ∧ pot K e'.region e'.w nxt ≤ pot K e.region e.w st := by
  obtain ⟨q, e', hb, he', hq, frame, rest⟩ :=
    step_sound (entry_ok he) hpc (tab_small he) hinv.1 hinv.2.1 hstep
  refine ⟨q - base, e', he', by rw [hq]; omega, ?_⟩
  rcases rest with ⟨ov, a, hov, hHa, hale⟩ | ⟨hov, hH, hreg⟩
  · obtain ⟨m, hm, hs, hd, hov'⟩ := manualOv_mem hov
    simp only [Data.manual, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hk : k = 0 := by change 4879 = 4879 + k at hs; omega
      subst hk
      change 4880 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[1]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 0) (i := .ADDI .x3 .x6 0#12) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_4879 K he he2 hinv hst frame hH
    · have hk : k = 34 := by change 4913 = 4879 + k at hs; omega
      subst hk
      change 4914 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[35]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 34) (i := .SLLI .x15 .x18 3#6) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_4913 K hK he he2 hinv hst frame hH
    · have hk : k = 35 := by change 4914 = 4879 + k at hs; omega
      subst hk
      change 4915 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[36]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 35) (i := .ADD .x15 .x15 .x9) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_4914 K hK he he2 hinv hst frame hH
    · have hk : k = 36 := by change 4915 = 4879 + k at hs; omega
      subst hk
      change 4916 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[37]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 36) (i := .ADDI .x5 .x0 0#12) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_4915 K he he2 hinv hst frame hH
    · have hk : k = 868 := by change 5747 = 4879 + k at hs; omega
      subst hk
      change 5748 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[869]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 868) (i := .ADDI .x14 .x14 8#12) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_5747 K hK he he2 hinv hst frame hH
    · have hk : k = 869 := by change 5748 = 4879 + k at hs; omega
      subst hk
      change 5749 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[870]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 869) (i := .BEQ .x14 .x15 8#13) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_5748_fall K he he2 hinv (hpc.trans rfl) hq hst frame hH
    · have hk : k = 869 := by change 5748 = 4879 + k at hs; omega
      subst hk
      change 5750 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[871]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 869) (i := .BEQ .x14 .x15 8#13) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_5748_taken K he he2 hinv (hpc.trans rfl) hq hst frame hH
    · have hk : k = 870 := by change 5749 = 4879 + k at hs; omega
      subst hk
      change 4916 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[37]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 870) (i := .JAL .x0 2093820#21) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_5749 K he he2 hinv hst frame hH
    · have hk : k = 874 := by change 5753 = 4879 + k at hs; omega
      subst hk
      change 5754 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[875]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 874) (i := .BEQ .x6 .x3 144#13) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_5753 K he he2 hinv (hpc.trans rfl) hq hst frame hH
    · have hk : k = 908 := by change 5787 = 4879 + k at hs; omega
      subst hk
      change 5788 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[909]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 908) (i := .ADDI .x6 .x6 8#12) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_5787 K he he2 hinv hst frame hH
    · have hk : k = 909 := by change 5788 = 4879 + k at hs; omega
      subst hk
      change 5754 = q at hd
      subst hd
      change ([(6, ⟨512, 2544⟩)] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[875]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 909) (i := .BNE .x6 .x3 8056#13) (by decide +kernel)] at hst
      exact edge_5788_taken K he he2 hinv (hpc.trans rfl) hq hst frame hHa hale
    · have hk : k = 909 := by change 5788 = 4879 + k at hs; omega
      subst hk
      change 5789 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[910]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 909) (i := .BNE .x6 .x3 8056#13) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_5788_fall K he he2 hinv hst frame hH
    · have hk : k = 915 := by change 5794 = 4879 + k at hs; omega
      subst hk
      change 5795 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[916]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 915) (i := .ADDI .x6 .x20 2303#12) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_5794 K he he2 hinv hst frame hH
    · have hk : k = 916 := by change 5795 = 4879 + k at hs; omega
      subst hk
      change 5796 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[917]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 916) (i := .LBU .x28 .x6 0#12) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_5795 K he he2 hinv hst frame hH
    · have hk : k = 917 := by change 5796 = 4879 + k at hs; omega
      subst hk
      change 5797 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[918]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 917) (i := .BEQ .x28 .x0 36#13) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_5796_fall K he he2 hinv (hpc.trans rfl) hq hst frame hH
    · have hk : k = 917 := by change 5796 = 4879 + k at hs; omega
      subst hk
      change 5805 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[926]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 917) (i := .BEQ .x28 .x0 36#13) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_5796_taken K he he2 hinv (hpc.trans rfl) hq hst frame hH
    · have hk : k = 922 := by change 5801 = 4879 + k at hs; omega
      subst hk
      change 5802 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[923]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 922) (i := .ECALL) (by decide +kernel)] at hst
      rw [show ordinaryStep st (.base .ECALL) = none from rfl] at hst; cases hst
    · have hk : k = 926 := by change 5805 = 4879 + k at hs; omega
      subst hk
      change 5806 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[927]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 926) (i := .ADDI .x6 .x6 4095#12) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_5805 K he he2 hinv hst frame hH
    · have hk : k = 927 := by change 5806 = 4879 + k at hs; omega
      subst hk
      change 5807 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[928]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 927) (i := .ADDI .x7 .x7 4095#12) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_5806 K he he2 hinv hst frame hH
    · have hk : k = 928 := by change 5807 = 4879 + k at hs; omega
      subst hk
      change 5795 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[916]? = some e' := he'
      have hst := hstep
      rw [instr_at (k := 928) (i := .BNE .x7 .x0 8144#13) (by decide +kernel)] at hst
      have hH : Holds e'.st nxt := holds_of_ale hHa (by simpa using hale)
      exact edge_5807 K he he2 hinv (hpc.trans rfl) hq hst frame hH
  · obtain ⟨h1, h2⟩ := generic_succ K (call := false) (tab_region_le he) (tab_w0_of he) hinv hH frame hreg
    exact ⟨h1, by simpa using h2⟩

/-- **One public call from the table region**, for every reply: the potential falls by one. -/
theorem A_call (K : Nat) {k : Nat} {e : Entry} {st : MachineState}
    (he : Data.tab[k]? = some e) (hpc : st.pc.toNat = 4096 + 4 * (base + k)) (hinv : AInv K e st)
    (hi : prog.getD (base + k) .ECALL = .ECALL) (hx5 : st.getReg .x5 = 0)
    (input : PublicSpec.Domain) (answer : PublicSpec.Range input) :
    ∃ k' e', Data.tab[k']? = some e' ∧
      (writeOracleAnswer st (st.getReg .x12) input answer).pc.toNat = 4096 + 4 * (base + k') ∧
      AInv K e' (writeOracleAnswer st (st.getReg .x12) input answer) ∧
      pot K e'.region e'.w (writeOracleAnswer st (st.getReg .x12) input answer) + 1 ≤ pot K e.region e.w st := by
  have hok := entry_ok he
  rw [hi] at hok
  obtain ⟨q, e', hb, he', hq, frame, rest⟩ := call_sound hok hpc (tab_small he) hinv.1 hx5 input answer
  refine ⟨q - base, e', he', by rw [hq]; omega, ?_⟩
  rcases rest with ⟨ov, a, hov, hHa, hale⟩ | ⟨hov, hH, hreg⟩
  · obtain ⟨m, hm, hs, hd, hov'⟩ := manualOv_mem hov
    simp only [Data.manual, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hk : k = 0 := by change 4879 = 4879 + k at hs; omega
      subst hk
      change 4880 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[1]? = some e' := he'
      rw [instr_at (k := 0) (i := .ADDI .x3 .x6 0#12) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 34 := by change 4913 = 4879 + k at hs; omega
      subst hk
      change 4914 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[35]? = some e' := he'
      rw [instr_at (k := 34) (i := .SLLI .x15 .x18 3#6) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 35 := by change 4914 = 4879 + k at hs; omega
      subst hk
      change 4915 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[36]? = some e' := he'
      rw [instr_at (k := 35) (i := .ADD .x15 .x15 .x9) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 36 := by change 4915 = 4879 + k at hs; omega
      subst hk
      change 4916 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[37]? = some e' := he'
      rw [instr_at (k := 36) (i := .ADDI .x5 .x0 0#12) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 868 := by change 5747 = 4879 + k at hs; omega
      subst hk
      change 5748 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[869]? = some e' := he'
      rw [instr_at (k := 868) (i := .ADDI .x14 .x14 8#12) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 869 := by change 5748 = 4879 + k at hs; omega
      subst hk
      change 5749 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[870]? = some e' := he'
      rw [instr_at (k := 869) (i := .BEQ .x14 .x15 8#13) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 869 := by change 5748 = 4879 + k at hs; omega
      subst hk
      change 5750 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[871]? = some e' := he'
      rw [instr_at (k := 869) (i := .BEQ .x14 .x15 8#13) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 870 := by change 5749 = 4879 + k at hs; omega
      subst hk
      change 4916 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[37]? = some e' := he'
      rw [instr_at (k := 870) (i := .JAL .x0 2093820#21) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 874 := by change 5753 = 4879 + k at hs; omega
      subst hk
      change 5754 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[875]? = some e' := he'
      rw [instr_at (k := 874) (i := .BEQ .x6 .x3 144#13) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 908 := by change 5787 = 4879 + k at hs; omega
      subst hk
      change 5788 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[909]? = some e' := he'
      rw [instr_at (k := 908) (i := .ADDI .x6 .x6 8#12) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 909 := by change 5788 = 4879 + k at hs; omega
      subst hk
      change 5754 = q at hd
      subst hd
      change ([(6, ⟨512, 2544⟩)] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[875]? = some e' := he'
      rw [instr_at (k := 909) (i := .BNE .x6 .x3 8056#13) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 909 := by change 5788 = 4879 + k at hs; omega
      subst hk
      change 5789 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[910]? = some e' := he'
      rw [instr_at (k := 909) (i := .BNE .x6 .x3 8056#13) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 915 := by change 5794 = 4879 + k at hs; omega
      subst hk
      change 5795 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[916]? = some e' := he'
      rw [instr_at (k := 915) (i := .ADDI .x6 .x20 2303#12) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 916 := by change 5795 = 4879 + k at hs; omega
      subst hk
      change 5796 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[917]? = some e' := he'
      rw [instr_at (k := 916) (i := .LBU .x28 .x6 0#12) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 917 := by change 5796 = 4879 + k at hs; omega
      subst hk
      change 5797 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[918]? = some e' := he'
      rw [instr_at (k := 917) (i := .BEQ .x28 .x0 36#13) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 917 := by change 5796 = 4879 + k at hs; omega
      subst hk
      change 5805 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[926]? = some e' := he'
      rw [instr_at (k := 917) (i := .BEQ .x28 .x0 36#13) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 922 := by change 5801 = 4879 + k at hs; omega
      subst hk
      change 5802 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[923]? = some e' := he'
      have hH : Holds e'.st _ := holds_of_ale hHa (by simpa using hale)
      exact edge_5801 K he he2 hinv (writeOracleAnswer_getReg st _ input answer) frame hH
    · have hk : k = 926 := by change 5805 = 4879 + k at hs; omega
      subst hk
      change 5806 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[927]? = some e' := he'
      rw [instr_at (k := 926) (i := .ADDI .x6 .x6 4095#12) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 927 := by change 5806 = 4879 + k at hs; omega
      subst hk
      change 5807 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[928]? = some e' := he'
      rw [instr_at (k := 927) (i := .ADDI .x7 .x7 4095#12) (by decide +kernel)] at hi
      exact absurd hi (by decide)
    · have hk : k = 928 := by change 5807 = 4879 + k at hs; omega
      subst hk
      change 5795 = q at hd
      subst hd
      change ([] : AState) = ov at hov'
      subst hov'
      have he2 : Data.tab[916]? = some e' := he'
      rw [instr_at (k := 928) (i := .BNE .x7 .x0 8144#13) (by decide +kernel)] at hi
      exact absurd hi (by decide)
  · obtain ⟨h1, h2⟩ := generic_succ K (call := true) (tab_region_le he) (tab_w0_of he) hinv hH frame hreg
    exact ⟨h1, by simpa using h2⟩

end GradedParent.C6
