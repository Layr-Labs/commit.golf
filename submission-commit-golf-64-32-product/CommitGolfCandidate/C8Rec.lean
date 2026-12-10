import CommitGolfCandidate.C8Seg

/-! # C8: one record of the opener and the record loop -/

namespace CommitGolfCandidate.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec TwoPermutationPrototype TwoPermutationPrototype.RV64
open CommitGolfCandidate.C7 (AS Sim arun AValid IDXw ww_same ww_ne arun_append arun_get_of_not_mem sim_setPC
  wwin_out)

set_option autoImplicit false

/-- State at word 4975, after the last record. -/
structure RE (P : Positions) (a : AS) : Prop where
  x3 : a.get .x3 = BitVec.ofNat 64 (8 * (64 + FC P))
  x5 : a.get .x5 = 0
  x8 : a.get .x8 = BitVec.ofNat 64 (8 * TDw)
  x19 : a.get .x19 = BitVec.ofNat 64 (8 * PRw)
  x20 : a.get .x20 = 2048#64
  x21 : a.get .x21 = BitVec.ofNat 64 (8 * PRw + 416 * P.card)
  x22 : a.get .x22 = BitVec.ofNat 64 (8 * PRw + 416 * P.card + 24 * FC P + 8 * (610 * P.card / 64))
  x24 : a.get .x24 = BitVec.ofNat 64 (610 * P.card % 64)
  x25 : a.get .x25 = BitVec.ofNat 64 64
  fl : ∀ i < FC P, a.m (64 + i) = BitVec.ofNat 64 ((flL P).getD i 0)

/-- Registers one record may change. -/
def bRegs : List Reg := [.x6, .x7, .x10, .x14, .x16, .x17, .x21, .x22, .x23, .x24, .x28, .x29]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
/-- **One record**: from `RI j` at word 4637, `285` cycles (`+1` for the back jump) plus 6 per
completed section-B word, exactly one call, to `RI (j+1)` at word 4637 or `RE` at word 4975. -/
theorem rec_step (td : TD) (P : Positions) (j : Nat) (ans : Ans) (cs : Coins) {st : MachineState} {a : AS}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 4637) (ri : RI td P j a) :
    ORuns ⟨st, ans, cs⟩ (fun c' cy k => k = 1 ∧
      cy = 285 + (if j + 1 = P.card then 0 else 1) + 6 * (610 * (j + 1) / 64 - 610 * j / 64) ∧
      ∃ a', Sim c'.st a' ∧ ((j + 1 = P.card ∧ c'.st.pc.toNat = 4096 + 4 * 4975 ∧ RE P a') ∨
        (j + 1 < P.card ∧ c'.st.pc.toNat = 4096 + 4 * 4637 ∧ RI td P (j + 1) a'))) := by
  have hK := cardO_le P
  have jl := ri.jl
  have hF := FC_le P
  have hIDX : IDXw = 1023411204 := rfl
  have hTD : TDw = 536871428 := rfl
  have hPR : PRw = 1577059340 := rfl
  have hp : (posO P j).val < 16777216 := posO_lt P j
  generalize hpd : (posO P j).val = p at hp
  have c1 : OCodeAt 4637 s1R := OCodeAt.sub (k := 4612) (m := 25) codeAt_oTail (by decide) (by decide)
  have cE : oprog.getD 4645 .ECALL = .ECALL := (codeAt_oTail 33 (by decide)).trans (by decide)
  have c2 : OCodeAt 4646 s2 := OCodeAt.sub (k := 4612) (m := 34) codeAt_oTail (by decide) (by decide)
  have cL : OCodeAt 4665 l1 := OCodeAt.sub (k := 4612) (m := 53) codeAt_oTail (by decide) (by decide)
  have cV : OCodeAt 4677 (lvCode lvTab) := OCodeAt.sub (k := 4612) (m := 65) codeAt_oTail (by decide) (by decide)
  have cT : OCodeAt 4971 tlS := OCodeAt.sub (k := 4612) (m := 359) codeAt_oTail (by decide) (by decide)
  have cB : oprog.getD 4973 .ECALL = .BEQ .x14 .x15 8#13 := (codeAt_oTail 361 (by decide)).trans (by decide)
  have cJ : oprog.getD 4974 .ECALL = .JAL .x0 2095804#21 := (codeAt_oTail 362 (by decide)).trans (by decide)
  -- segment 1
  have hm : a.m (IDXw + j) = BitVec.ofNat 64 p := by
    rw [← hpd]; exact (ri.mem _ (by omega) (by omega)).trans (oview_pos td P jl)
  obtain ⟨v1, s10, s16, s7, s6, s1m, s1o⟩ := s1_facts a (X := IDXw + j) hp ri.x14 (by omega) hm ri.x26 ri.x27
  refine oruns_straight_then hs hpc (ovalid_of_avalid _ _ rfl v1) (ostraight_all rfl) c1 (by decide) ?_
  intro st1 hs1 hpc1
  rw [orun_arun _ _ rfl] at hs1
  have hpc1' : st1.pc.toNat = 4096 + 4 * 4645 := hpc1
  -- the inverse-permutation call
  obtain ⟨st2, hg, hs2, hpc2⟩ := gstep_inv (ans := ans) (cs := cs) (src := TDw + 67108885 + 25 * p) (dst := 320)
    hs1 hpc1' (by decide) cE ((s1o .x5 (by decide)).trans ri.x5) s10 ((s1o .x11 (by decide)).trans ri.x11)
    ((s1o .x12 (by decide)).trans ri.x12) ((s1o .x13 (by decide)).trans ri.x13) (by omega) (by norm_num)
  refine ORuns.step hg ?_
  set a1 := arun a s1R with ha1
  set a2 : AS := ⟨a1.r, writeWindow a1.m 320 (replyWords (BitVec.ofNat 1600 (ans 0 (invQ a1.m (TDw + 67108885 + 25 * p)))))⟩
    with ha2
  have a2g : ∀ g, a2.get g = a1.get g := fun _ => rfl
  have hpc2' : st2.pc.toNat = 4096 + 4 * 4646 := hpc2
  -- segment 2
  have x21a : a.get .x21 = BitVec.ofNat 64 (8 * (PRw + 52 * j)) := ri.x21.trans (congrArg _ (by ring))
  obtain ⟨v2, s2x17, s2o, s2m⟩ := s2_facts a2 (J := PRw + 52 * j) hp ((a2g _).trans s7) ((a2g _).trans s6)
    ((a2g _).trans ((s1o .x12 (by decide)).trans ri.x12)) ((a2g _).trans s16)
    ((a2g _).trans ((s1o .x1 (by decide)).trans ri.x1)) ((a2g _).trans ((s1o .x21 (by decide)).trans x21a))
    (by omega)
  refine oruns_straight_then hs2 hpc2' v2 rfl c2 (by decide) ?_
  intro st3 hs3 hpc3
  set a3 := orun a2 s2 with ha3
  have hpc3' : st3.pc.toNat = 4096 + 4 * 4665 := hpc3
  have f3 : ∀ g, g ∉ [Reg.x6, .x7, .x10, .x16, .x17, .x28, .x29] → a3.get g = a.get g := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    rw [s2o g (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto), a2g,
      s1o g (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto)]
  -- level 1
  obtain ⟨v3, l1o, l1m⟩ := l1_facts a3 (J := PRw + 52 * j) hp ((f3 .x8 (by decide)).trans ri.x8) s2x17
    ((f3 .x21 (by decide)).trans x21a) (by omega)
  refine oruns_straight_then hs3 hpc3' v3 rfl cL (by decide) ?_
  intro st4 hs4 hpc4
  set a4 := orun a3 l1 with ha4
  have hpc4' : st4.pc.toNat = 4096 + 4 * 4677 := hpc4
  have f4 : ∀ g, g ∉ [Reg.x6, .x7, .x10, .x16, .x17, .x28, .x29] → a4.get g = a.get g := by
    intro g hg
    have hg' := hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg'
    rw [l1o g (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto), f3 g hg]
  have a4x17 : a4.get .x17 = BitVec.ofNat 64 (16777216 + p) :=
    (l1o .x17 (by decide)).trans s2x17
  -- the level units
  have hB8 : (8 * PRw + 416 * P.card + 24 * FC P) % 8 = 0 := by omega
  have ba4 : BA (8 * PRw + 416 * P.card + 24 * FC P) (610 * j) a4 :=
    ⟨(f4 .x22 (by decide)).trans ri.x22, (f4 .x24 (by decide)).trans ri.x24, (f4 .x25 (by decide)).trans ri.x25⟩
  refine (levels_run (fun i => ans (i + 1)) cs (p := p) (J := PRw + 52 * j) (B := 8 * PRw + 416 * P.card + 24 * FC P)
    (L := PRw) (by omega) (by omega) (by omega) (by omega) (by omega) hB8 lvTab 4677 (610 * j) st4 a4 lvTab_ok cV
    (by decide) (by rw [wsum_tab]; omega) hs4 hpc4' ((f4 .x8 (by decide)).trans ri.x8) a4x17
    ((f4 .x21 (by decide)).trans x21a) ba4).bind ?_
  rintro ⟨st5, ans5, cs5⟩ cy5 k5 ⟨hk5, hcy5, -, -, a5, hs5, hpc5, ba5, f5, m5⟩
  change Sim st5 a5 at hs5
  change st5.pc.toNat = 4096 + 4 * (4677 + 21 * lvTab.length) at hpc5
  rw [wsum_tab] at ba5 hcy5
  have hpc5' : st5.pc.toNat = 4096 + 4 * 4971 := by rw [hpc5]; rfl
  -- the tail
  refine oruns_straight_then hs5 hpc5' (ovalid_of_avalid a5 tlS rfl ⟨trivial, trivial, trivial⟩) rfl cT (by decide) ?_
  intro st6 hs6 hpc6
  rw [orun_arun _ _ rfl] at hs6
  set a6 := arun a5 tlS with ha6
  have hpc6' : st6.pc.toNat = 4096 + 4 * 4973 := hpc6
  have f6 : ∀ g, g ∉ bRegs → a6.get g = a.get g := by
    intro g hg
    simp only [bRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    rw [ha6, get_of_not_mem (by simp [tlS, C7.Dsts, C7.dst]; tauto),
      f5 g (by simp only [uRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto),
      f4 g (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto)]
  have m6 : ∀ X, (X < 320 ∨ (345 ≤ X ∧ X < PRw)) → a6.m X = a.m X := by
    intro X hX
    have e6 : a6.m = a5.m := by simp only [ha6, tlS, C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set]
    rw [e6, m5 X (by omega), ha4, l1m X (by omega), ha3, s2m X (by omega)]
    show writeWindow a1.m 320 _ X = a.m X
    rw [wwin_out _ _ _ X (by omega), ha1, s1m]
  have x21f : a6.get .x21 = BitVec.ofNat 64 (8 * PRw + 416 * (j + 1)) := by
    simp (disch := decide) only [ha6, tlS, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne]
    rw [(f5 .x21 (by decide)).trans ((f4 .x21 (by decide)).trans x21a), add_ofNat12 _ _ (by norm_num)]
    exact congrArg _ (by ring)
  have x14f : a6.get .x14 = BitVec.ofNat 64 (8 * (IDXw + (j + 1))) := by
    simp (disch := decide) only [ha6, tlS, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne]
    rw [(f5 .x14 (by decide)).trans ((f4 .x14 (by decide)).trans ri.x14), add_ofNat12 _ _ (by norm_num)]
    exact congrArg _ (by ring)
  have x22f : a6.get .x22 = BitVec.ofNat 64 (8 * PRw + 416 * P.card + 24 * FC P + 8 * (610 * (j + 1) / 64)) := by
    rw [ha6, get_of_not_mem (by simp [tlS, C7.Dsts, C7.dst]), ba5.x22]
    exact congrArg _ (by ring_nf)
  have x24f : a6.get .x24 = BitVec.ofNat 64 (610 * (j + 1) % 64) := by
    rw [ha6, get_of_not_mem (by simp [tlS, C7.Dsts, C7.dst]), ba5.x24]
    exact congrArg _ (by ring_nf)
  have x15f : a6.get .x15 = BitVec.ofNat 64 (8 * (IDXw + P.card)) := (f6 .x15 (by decide)).trans ri.x15
  refine ORuns.step0 (gstep_beq hs6 hpc6' (by decide) cB) ?_
  rw [x14f, x15f]
  have cyE : ocost s1R + (30 + (ocost s2 + (ocost l1 + cy5))) = 72 + cy5 := by
    rw [show ocost s1R = 11 from rfl, show ocost s2 = 19 from rfl, show ocost l1 = 12 from rfl]; omega
  by_cases hlast : j + 1 = P.card
  · have hb : (BitVec.ofNat 64 (8 * (IDXw + (j + 1))) == BitVec.ofNat 64 (8 * (IDXw + P.card))) = true := by
      rw [hlast]; simp
    simp only [hb, ↓reduceIte]
    refine ORuns.refl ⟨by omega, ?_, a6, sim_setPC hs6 _, Or.inl ⟨hlast, ?_, ?_⟩⟩
    · rw [ite_eq_left hlast]
      rw [show ocost tlS = 2 from rfl]
      omega
    · show (st6.pc + signExtend13 8#13).toNat = _
      exact (opc_fwd hpc6' (d := 2) (by decide) (by decide)).trans (by decide)
    · refine ⟨(f6 .x3 (by decide)).trans ri.x3, (f6 .x5 (by decide)).trans ri.x5, (f6 .x8 (by decide)).trans ri.x8,
        (f6 .x19 (by decide)).trans ri.x19, (f6 .x20 (by decide)).trans ri.x20, by rw [x21f, hlast],
        by rw [x22f, hlast], by rw [x24f, hlast], (f6 .x25 (by decide)).trans ri.x25, ?_⟩
      intro i hi
      rw [m6 _ (by omega)]
      exact ri.fl i hi
  · have hb : (BitVec.ofNat 64 (8 * (IDXw + (j + 1))) == BitVec.ofNat 64 (8 * (IDXw + P.card))) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hpc7 : (st6.setPC (st6.pc + 4)).pc.toNat = 4096 + 4 * 4974 := by
      show (st6.pc + 4).toNat = _
      exact opc_next hpc6' (by decide)
    refine ORuns.step0 (gstep_jal hpc7 (by decide) cJ) ?_
    refine ORuns.refl ⟨by omega, ?_, a6, sim_setPC (sim_setPC hs6 _) _, Or.inr ⟨by omega, ?_, ?_⟩⟩
    · rw [ite_eq_right hlast]
      rw [show ocost tlS = 2 from rfl]
      omega
    · show ((st6.setPC (st6.pc + 4)).pc + signExtend21 2095804#21).toNat = _
      exact (opc_back hpc7 (d := 337) (by decide) (by decide) (by decide)).trans (by decide)
    · refine ⟨by omega, (f6 .x1 (by decide)).trans ri.x1, (f6 .x3 (by decide)).trans ri.x3,
        (f6 .x5 (by decide)).trans ri.x5, (f6 .x8 (by decide)).trans ri.x8, (f6 .x9 (by decide)).trans ri.x9,
        (f6 .x11 (by decide)).trans ri.x11, (f6 .x12 (by decide)).trans ri.x12, (f6 .x13 (by decide)).trans ri.x13,
        x14f, x15f, (f6 .x19 (by decide)).trans ri.x19, (f6 .x20 (by decide)).trans ri.x20, x21f, x22f, x24f,
        (f6 .x25 (by decide)).trans ri.x25, (f6 .x26 (by decide)).trans ri.x26, (f6 .x27 (by decide)).trans ri.x27,
        ?_, ?_⟩
      · intro i hi
        rw [m6 _ (by omega)]
        exact ri.fl i hi
      · intro X h1 h2
        rw [m6 _ (by omega)]
        exact ri.mem X h1 h2

end CommitGolfCandidate.C8
