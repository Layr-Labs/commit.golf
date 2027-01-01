import CommitGolfCandidate.C20B.DFS
import CommitGolfCandidate.C19B.OpenScanT

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! Value refinement of the pair scan (opening words 4937..10881) with Cuts S1 and S2. -/

structure ScanningT (k : Nat) (g ns : List Nat) (s : MachineState) : Prop where
  regs : ScanP k g ns.length (uppers ns) s
  values : Queue s 8192 ns

theorem ScanningT.pc {k : Nat} {g ns : List Nat} {s : MachineState}
    (h : ScanningT k g ns s) (x : Word) : ScanningT k g ns (s.setPC x) :=
  ⟨h.regs.pc x,h.values.congr rfl⟩

private theorem half_high {s : MachineState} {f c : Nat} (size : f ≤ 1000) :
    high s (s.setHalfword (w (8192+2*f)) (BitVec.ofNat 16 c)) := by
  intro x hx
  rw [MachineState.setHalfword]
  apply memFar
  intro e'
  rw [e', align_toNat] at hx
  simp only [w, BitVec.toNat_ofNat] at hx
  omega

theorem scan_emitConst (o : Oracle) {s : MachineState} {K c p : Nat} {g ns : List Nat}
    (pc : At p s) (cov : covers p (emitConst c) = true) (hc : c < 1024) (hup : ¬ (c < 256))
    (h : ScanningT K g ns s) (lim : K ≤ 16777216) (size : ns.length ≤ 1000) :
    Reaches o s (fun v => At (p+3) v ∧ ScanningT K g (ns ++ [c]) v ∧ high s v) := by
  apply (fixedStraight pc cov (emitConst_ok c size h.regs.endPtr)).reaches.imp
  rintro _ ⟨pv, rfl⟩
  have eq := emitConst_mem hc h.regs.endPtr
  refine ⟨by unfold At at pv ⊢; simpa [emitConst] using pv, ⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [List.length_append, List.length_singleton, uppers_app,
      show uppers [c] = 0 by simp [uppers, hup], Nat.add_zero]
    exact emitConst_state h.regs lim size
  · exact (queue_store h.values (by omega) hc true).congr eq
  · rw [eq]; exact half_high size x hx

theorem scan_emitUpperTail (o : Oracle) {s : MachineState} {K c p : Nat} {g ns : List Nat}
    (pc : At p s) (cov : covers p emitUpperTail = true) (hc : c < 256)
    (hx3 : s.getReg .x3 = w c) (h : ScanningT K g ns s) (lim : K ≤ 16777216)
    (size : ns.length ≤ 1000) :
    Reaches o s (fun v => At (p+3) v ∧ ScanningT K g (ns ++ [c]) v ∧ high s v) := by
  apply (fixedStraight pc cov (emitUpperTail_ok size h.regs.endPtr)).reaches.imp
  rintro _ ⟨pv, rfl⟩
  have eq := emitUpperTail_mem h.regs.endPtr hx3
  refine ⟨by unfold At at pv ⊢; simpa [emitUpperTail] using pv, ⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [List.length_append, List.length_singleton, uppers_app,
      show uppers [c] = 1 by simp [uppers, hc]]
    exact emitUpperTail_state h.regs lim size
  · exact (queue_store h.values (by omega) (by omega) true).congr eq
  · rw [eq]; exact half_high size x hx

theorem scan_branch (o : Oracle) {t : MachineState} {a b : Reg} {K k e q : Nat} {g ns : List Nat}
    (pt : At q t) (op : atWord q = some (.BEQ a b (pairSkip k)))
    (covT : covers (q+1) (pairTail a k) = true) (bound : q < 30000) (hk : k < 512)
    (r1 : t.getReg a = w (if capIsMarked g (2*k) e then 1 else 0))
    (r2 : t.getReg b = w (if capIsMarked g (2*k+1) e then 1 else 0))
    (h : ScanningT K g ns t) (lim : K ≤ 16777216) (size : ns.length ≤ 1000) :
    Reaches o t (fun v => At (q+4+(if k < 128 then 1 else 0)) v ∧
      ScanningT K g (ns ++ pick g k e) v ∧ high t v) := by
  have hn := pair_branch (k := k) r1 r2
  refine (fixedOrd (i := .BEQ a b (pairSkip k)) pt op (by simp)
    (t := execInstrBr t (.BEQ a b (pairSkip k))) rfl).reaches.bind ?_
  rintro _ rfl
  by_cases same : capIsMarked g (2*k) e = capIsMarked g (2*k+1) e
  · have none : pick g k e = [] := by unfold pick; rw [ite_eq_left same]
    rw [none,List.append_nil,hn,ite_eq_left same]
    have pv : At (q+4+(if k < 128 then 1 else 0))
        (t.setPC (t.pc + signExtend13 (pairSkip k))) :=
      pc_branch pt (signExtend13 (pairSkip k)) rfl (skip_target bound)
    apply (fixedStraight (code := []) pv rfl trivial).reaches.imp
    rintro _ ⟨_,rfl⟩
    exact ⟨pv,h.pc _,fun _ _ => rfl⟩
  · have one : pick g k e = [2*k + (if capIsMarked g (2*k) e then 1 else 0)] := by
      unfold pick; rw [ite_eq_right same]
    rw [hn,ite_eq_right same]
    have pn : At (q+1) (t.setPC (t.pc + 4)) := pc_next pt (by omega)
    have stN := h.regs.pc (t.pc + 4)
    have qN : Queue (t.setPC (t.pc + 4)) 8192 ns := h.values.congr rfl
    apply (fixedStraight pn covT (tail_ok size stN.endPtr)).reaches.imp
    rintro _ ⟨pv,rfl⟩
    have small : (if capIsMarked g (2*k) e then 1 else 0) ≤ 1 := by split <;> omega
    have eq := tail_mem (k := k) hk small stN.endPtr
      ((MachineState.getReg_setPC ..).trans r1)
    refine ⟨by rw [tail_len] at pv; unfold At at pv ⊢; omega,⟨?_,?_⟩,?_⟩
    · rw [List.length_append,uppers_app,(pick_len g k e).2,one]
      simp only [List.length_singleton]
      exact tail_state stN lim size
    · rw [one]
      have q := queue_store qN (by omega)
        (show 2*k + (if capIsMarked g (2*k) e then 1 else 0) < 1024 by omega) true
      exact q.congr eq
    · intro x hx
      rw [eq]; exact half_high size x hx

theorem scan_widePair (o : Oracle) {s : MachineState} {K k j p : Nat} {g ns : List Nat}
    (pc : At p s) (cov : covers p (widePairB j k) = true)
    (h : ScanningT K g ns s) (lim : K ≤ 16777216) (size : ns.length ≤ 1000)
    (hk : k < 128) (h1 : 1 ≤ j) (h3 : j ≤ 3) (lv : lvl (j+2) k) :
    Reaches o s (fun v => At (p+11) v ∧ ScanningT K g (ns ++ pick g k (j+1)) v ∧ high s v) := by
  obtain ⟨op0, op1, op2, op3, op4, op5, op6, op7, cov8, bnd⟩ := widePair_parts cov
  obtain ⟨l0, l1⟩ := pair_lvl (e := j+1) (by omega) lv
  have low : ∀ c, lvl 1 c → flag s c = lit (capIsMarked g c 1) :=
    fun c lc => h.regs.flags 1 c (by decide) (Or.inl le_rfl) lc
  obtain ⟨ba, pa⟩ := lowSum_spec low j (by omega) l0
  obtain ⟨bb, pb⟩ := lowSum_spec low j (by omega) l1
  have big : 2^(8*2^j) ≤ 18446744073709551616 := by
    obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals norm_num
  let a := lowSum s (2*k) j
  let b := lowSum s (2*k+1) j
  have ha : a < 18446744073709551616 := by omega
  have hb : b < 18446744073709551616 := by omega
  obtain ⟨e0, o0⟩ := ld_step s .x1 h1 h3 l0
  let s1 := (s.setReg .x1 (w a)).setPC (s.pc+4)
  have p1 : At (p+1) s1 := pc_next pc (by omega)
  obtain ⟨e1, o1⟩ := ld_step s1 .x2 h1 h3 l1
  rw [lowSum_congr (show s1.mem = s.mem from rfl)] at e1
  let s2 := (s1.setReg .x2 (w b)).setPC (s1.pc+4)
  have p2 : At (p+2) s2 := pc_next p1 (by omega)
  have h2 : ScanningT K g ns s2 :=
    ⟨h.regs.move rfl (fun r r1 r2 _ _ _ => by
      simp only [s2, s1, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm r2),
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm r1)]),
     h.values.congr rfl⟩
  refine (fixedOrd pc op0 (ld_cost ..).2 (o0.trans (congrArg some e0))).reaches.bind ?_; rintro _ rfl
  refine (fixedOrd p1 op1 (ld_cost ..).2 (o1.trans (congrArg some e1))).reaches.bind ?_; rintro _ rfl
  cases m0 : capIsMarked g (2*k) (j+1) <;> cases m1 : capIsMarked g (2*k+1) (j+1)
  · have za : a = 0 := by
      by_contra nz; have t := pa.mp (Nat.pos_of_ne_zero nz); rw [m0] at t; cases t
    have zb : b = 0 := by
      by_contra nz; have t := pb.mp (Nat.pos_of_ne_zero nz); rw [m1] at t; cases t
    have hp : pick g k (j+1) = [] := by unfold pick; rw [m0, m1]; rfl
    rw [hp, List.append_nil]
    let s3 := s2.setPC (s2.pc + signExtend13 16)
    have br1 : execInstrBr s2 (.BEQ .x1 .x0 16) = s3 := by
      simp only [execInstrBr]
      rw [show s2.getReg .x1 = w a from rfl, show s2.getReg .x0 = 0#64 from rfl, w_beq_zero ha]
      simp [za, s3]
    have d1 : tgt (p+2) (signExtend13 16).toNat = some (p+6) := by
      unfold tgt; rw [show (signExtend13 16).toNat = 16 by decide, ite_eq_left (by omega)]; congr 1; omega
    have p6 : At (p+6) s3 := pc_branch p2 (signExtend13 16) rfl d1
    refine (fixedOrd p2 op2 (by simp) (congrArg some br1)).reaches.bind ?_; rintro _ rfl
    let s4 := s3.setPC (s3.pc + signExtend13 20)
    have br2 : execInstrBr s3 (.BEQ .x2 .x0 20) = s4 := by
      simp only [execInstrBr]
      rw [show s3.getReg .x2 = w b from rfl, show s3.getReg .x0 = 0#64 from rfl, w_beq_zero hb]
      simp [zb, s4]
    have d2 : tgt (p+6) (signExtend13 20).toNat = some (p+11) := by
      unfold tgt; rw [show (signExtend13 20).toNat = 20 by decide, ite_eq_left (by omega)]; congr 1; omega
    apply (fixedOrd p6 op6 (by simp) (congrArg some br2)).reaches.imp
    rintro _ rfl
    exact ⟨pc_branch p6 (signExtend13 20) rfl d2, (h2.pc (s2.pc + signExtend13 16)).pc (s3.pc + signExtend13 20), fun _ _ => rfl⟩
  · have za : a = 0 := by
      by_contra nz; have t := pa.mp (Nat.pos_of_ne_zero nz); rw [m0] at t; cases t
    have pb_pos : 0 < b := pb.mpr m1
    have hp : pick g k (j+1) = [2*k] := by unfold pick; rw [m0, m1]; simp
    rw [hp]
    let s3 := s2.setPC (s2.pc + signExtend13 16)
    have br1 : execInstrBr s2 (.BEQ .x1 .x0 16) = s3 := by
      simp only [execInstrBr]
      rw [show s2.getReg .x1 = w a from rfl, show s2.getReg .x0 = 0#64 from rfl, w_beq_zero ha]
      simp [za, s3]
    have d1 : tgt (p+2) (signExtend13 16).toNat = some (p+6) := by
      unfold tgt; rw [show (signExtend13 16).toNat = 16 by decide, ite_eq_left (by omega)]; congr 1; omega
    have p6 : At (p+6) s3 := pc_branch p2 (signExtend13 16) rfl d1
    refine (fixedOrd p2 op2 (by simp) (congrArg some br1)).reaches.bind ?_; rintro _ rfl
    let s4 := s3.setPC (s3.pc + 4)
    have br2 : execInstrBr s3 (.BEQ .x2 .x0 20) = s4 := by
      simp only [execInstrBr]
      rw [show s3.getReg .x2 = w b from rfl, show s3.getReg .x0 = 0#64 from rfl, w_beq_zero hb]
      simp [show ¬ (b = 0) by omega, s4]
    have p7 : At (p+7) s4 := pc_next p6 (by omega)
    refine (fixedOrd p6 op6 (by simp) (congrArg some br2)).reaches.bind ?_; rintro _ rfl
    let s5 := execInstrBr s4 (.ADDI .x3 .x0 (BitVec.ofNat 12 (2*k)))
    have p8 : At (p+8) s5 := pc_next p7 (by omega)
    have h4_st : ScanningT K g ns s4 := (h2.pc (s2.pc + signExtend13 16)).pc (s3.pc + 4)
    have h5 : ScanningT K g ns s5 :=
      ⟨h4_st.regs.move rfl (fun r _ _ r3 _ _ => by
        simp only [s5, execInstrBr, MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm r3)]),
       h.values.congr rfl⟩
    have hx3 : s5.getReg .x3 = w (2*k) := by
      change s4.getReg .x0 + signExtend12 (BitVec.ofNat 12 (2*k)) = w (2*k)
      rw [show s4.getReg .x0 = 0#64 from rfl, BitVec.zero_add, offset_of_small (by omega)]
    refine (fixedOrd p7 op7 (by simp) (t := s5) rfl).reaches.bind ?_; rintro _ rfl
    apply (scan_emitUpperTail o p8 cov8 (by omega) hx3 h5 lim size).imp
    rintro v ⟨pv, sv, mv⟩
    exact ⟨by unfold At at pv ⊢; omega, sv, mv⟩
  · have pa_pos : 0 < a := pa.mpr m0
    have zb : b = 0 := by
      by_contra nz; have t := pb.mp (Nat.pos_of_ne_zero nz); rw [m1] at t; cases t
    have hp : pick g k (j+1) = [2*k+1] := by unfold pick; rw [m0, m1]; simp
    rw [hp]
    let s3 := s2.setPC (s2.pc + 4)
    have br1 : execInstrBr s2 (.BEQ .x1 .x0 16) = s3 := by
      simp only [execInstrBr]
      rw [show s2.getReg .x1 = w a from rfl, show s2.getReg .x0 = 0#64 from rfl, w_beq_zero ha]
      simp [show ¬ (a = 0) by omega, s3]
    have p3 : At (p+3) s3 := pc_next p2 (by omega)
    refine (fixedOrd p2 op2 (by simp) (congrArg some br1)).reaches.bind ?_; rintro _ rfl
    let s4 := s3.setPC (s3.pc + 4)
    have br2 : execInstrBr s3 (.BNE .x2 .x0 32) = s4 := by
      simp only [execInstrBr]
      rw [show s3.getReg .x2 = w b from rfl, show s3.getReg .x0 = 0#64 from rfl, w_bne_zero hb]
      simp [zb, s4]
    have p4 : At (p+4) s4 := pc_next p3 (by omega)
    refine (fixedOrd p3 op3 (by simp) (congrArg some br2)).reaches.bind ?_; rintro _ rfl
    let s5 := execInstrBr s4 (.ADDI .x3 .x0 (BitVec.ofNat 12 (2*k+1)))
    have p5 : At (p+5) s5 := pc_next p4 (by omega)
    have h4_st : ScanningT K g ns s4 := (h2.pc (s2.pc + 4)).pc (s3.pc + 4)
    have h5 : ScanningT K g ns s5 :=
      ⟨h4_st.regs.move rfl (fun r _ _ r3 _ _ => by
        simp only [s5, execInstrBr, MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm r3)]),
       h.values.congr rfl⟩
    have hx3 : s5.getReg .x3 = w (2*k+1) := by
      change s4.getReg .x0 + signExtend12 (BitVec.ofNat 12 (2*k+1)) = w (2*k+1)
      rw [show s4.getReg .x0 = 0#64 from rfl, BitVec.zero_add, offset_of_small (by omega)]
    refine (fixedOrd p4 op4 (by simp) (t := s5) rfl).reaches.bind ?_; rintro _ rfl
    let s6 := s5.setPC (s5.pc + signExtend21 12)
    have dj : tgt (p+5) (signExtend21 12).toNat = some (p+8) := by
      unfold tgt; rw [show (signExtend21 12).toNat = 12 by decide, ite_eq_left (by omega)]; congr 1; omega
    have p8 : At (p+8) s6 := pc_branch p5 (signExtend21 12) rfl dj
    refine (fixedOrd p5 op5 (by simp) (t := s6) rfl).reaches.bind ?_; rintro _ rfl
    apply (scan_emitUpperTail o p8 cov8 (by omega) hx3 (h5.pc (s5.pc + signExtend21 12)) lim size).imp
    rintro v ⟨pv, sv, mv⟩
    exact ⟨by unfold At at pv ⊢; omega, sv, mv⟩
  · have pa_pos : 0 < a := pa.mpr m0
    have pb_pos : 0 < b := pb.mpr m1
    have hp : pick g k (j+1) = [] := by unfold pick; rw [m0, m1]; rfl
    rw [hp, List.append_nil]
    let s3 := s2.setPC (s2.pc + 4)
    have br1 : execInstrBr s2 (.BEQ .x1 .x0 16) = s3 := by
      simp only [execInstrBr]
      rw [show s2.getReg .x1 = w a from rfl, show s2.getReg .x0 = 0#64 from rfl, w_beq_zero ha]
      simp [show ¬ (a = 0) by omega, s3]
    have p3 : At (p+3) s3 := pc_next p2 (by omega)
    refine (fixedOrd p2 op2 (by simp) (congrArg some br1)).reaches.bind ?_; rintro _ rfl
    let s4 := s3.setPC (s3.pc + signExtend13 32)
    have br2 : execInstrBr s3 (.BNE .x2 .x0 32) = s4 := by
      simp only [execInstrBr]
      rw [show s3.getReg .x2 = w b from rfl, show s3.getReg .x0 = 0#64 from rfl, w_bne_zero hb]
      simp [show b ≠ 0 by omega, s4]
    have d2 : tgt (p+3) (signExtend13 32).toNat = some (p+11) := by
      unfold tgt; rw [show (signExtend13 32).toNat = 32 by decide, ite_eq_left (by omega)]; congr 1; omega
    apply (fixedOrd p3 op3 (by simp) (congrArg some br2)).reaches.imp
    rintro _ rfl
    exact ⟨pc_branch p3 (signExtend13 32) rfl d2, (h2.pc (s2.pc + 4)).pc (s3.pc + signExtend13 32), fun _ _ => rfl⟩

theorem scan_pair (o : Oracle) {s : MachineState} {K k e p : Nat} {g ns : List Nat}
    (pc : At p s) (cov : covers p (pairB k) = true)
    (h : ScanningT K g ns s) (lim : K ≤ 16777216) (size : ns.length ≤ 1000)
    (he : e ≤ 8) (lv : lvl (e+1) k) :
    Reaches o s (fun v => At (p+(pairB k).length) v ∧
      ScanningT K g (ns ++ pick g k e) v ∧ high s v) := by
  rcases pair_kind he lv with ⟨e2, e4, hk, hwide⟩ | ⟨ok, n1, n2, n3⟩
  · obtain ⟨j, rfl⟩ : ∃ j, e = j+1 := ⟨e-1, by omega⟩
    rw [Nat.add_sub_cancel] at hwide
    rw [hwide] at cov ⊢
    exact scan_widePair o pc cov h lim size hk (by omega) (by omega) lv
  · obtain ⟨covH, op, covT, bound⟩ := stored_pair_parts n1 n2 n3 cov
    obtain ⟨l0, l1⟩ := pair_lvl he lv
    have hk : 2*k+1 < 1024 := lvl_lt l1
    obtain ⟨r1, r2, mem, keep⟩ := head_state h.regs.flags (by omega) ok l0 l1
    have hlen : (pairB k).length = 6 + (if k < 128 then 1 else 0) := by
      unfold pairB; rw [if_neg n1, if_neg n2, if_neg n3]
      simp only [List.length_append, List.length_cons, List.length_nil, tail_len, pairHead]; omega
    rw [hlen]
    refine (fixedStraight pc covH (head_ok s hk)).reaches.bind ?_
    rintro _ ⟨pt, rfl⟩
    have hT : ScanningT K g ns (seq s (pairHead k)) :=
      ⟨h.regs.move mem (fun r h1 h2 _ _ _ => keep r h1 h2), h.values.congr mem⟩
    apply (scan_branch o (q := p+2) pt op covT (by omega) (by omega) r1 r2 hT lim size).imp
    rintro v ⟨pv, sv, mv⟩
    exact ⟨by unfold At at pv ⊢; omega, sv, fun x hx => (mv x hx).trans (congrFun mem x)⟩

theorem scan_gate (o : Oracle) {s : MachineState} {K k p : Nat} {g ns : List Nat}
    (pc : At p s) (cov : covers p (gateB k) = true)
    (h : ScanningT K g ns s) (lim : K ≤ 16777216) (size : ns.length+3 ≤ 1000) (lv : lvl 2 k) :
    Reaches o s (fun v => At (p+36) v ∧ ScanningT K g (ns ++ emitP g k 1) v ∧ high s v) := by
  have hk : 128 ≤ k ∧ k < 256 := by unfold lvl at lv; norm_num at lv; exact lv
  obtain ⟨o0, o1, o2, o3, cb1, cb2, oj1, cl1, ce1, oj2, ce0, cr1, bnd⟩ := gate_parts hk.1 cov
  obtain ⟨l0, l1⟩ := pair_lvl (e := 1) (by decide) lv
  obtain ⟨e0, step_lhu⟩ := ld_step s .x4 (j := 1) le_rfl (by decide) lv
  have op0' : atWord p = some (ldI 1 .x4 (BitVec.ofNat 12 (1024+span 1*k))) := o0
  let s1 := (s.setReg .x4 (w (lowSum s k 1))).setPC (s.pc+4)
  have p1 : At (p+1) s1 := pc_next pc (by omega)
  have h1 : ScanningT K g ns s1 :=
    ⟨h.regs.move rfl (fun r _ _ _ r4 _ => by
      simp only [s1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm r4)]),
     h.values.congr rfl⟩
  have hsum := lowSum_gate h.regs.flags l0 l1
  have ll : (pairB (2*k)).length = 6 := leaf_length (by omega)
  have lr : (pairB (2*k+1)).length = 6 := leaf_length (by omega)
  refine (fixedOrd pc op0' (ld_cost ..).2 (step_lhu.trans (congrArg some e0))).reaches.bind ?_; rintro _ rfl
  rw [emit_one]
  cases m0 : capIsMarked g (2*k) 1 <;> cases m1 : capIsMarked g (2*k+1) 1
  · have ul := unmarked_pick g (2*k) m0
    have ur := unmarked_pick g (2*k+1) m1
    have uk : pick g k 1 = [] := by unfold pick; rw [m0, m1]; rfl
    rw [ul, ur, uk]; simp only [List.nil_append, List.append_nil]
    have hx4 : s1.getReg .x4 = 0#64 := by show w (lowSum s k 1) = 0#64; rw [hsum, m0, m1]; rfl
    let s2 := s1.setPC (s1.pc + 4)
    have br1 : execInstrBr s1 (.BEQ .x4 .x6 64) = s2 := by
      have h6 : s1.getReg .x6 = 1#64 := h1.regs.one6
      have h4 : s1.getReg .x4 = 0#64 := hx4
      simp only [execInstrBr, h4, h6]; rfl
    have p2 : At (p+2) s2 := pc_next p1 (by omega)
    refine (fixedOrd p1 o1 (by simp) (congrArg some br1)).reaches.bind ?_; rintro _ rfl
    let s3 := s2.setPC (s2.pc + 4)
    have br2 : execInstrBr s2 (.BEQ .x4 .x7 100) = s3 := by
      have h7 : s2.getReg .x7 = 256#64 := (h1.regs.pc _).hi7
      have h4 : s2.getReg .x4 = 0#64 := hx4
      simp only [execInstrBr, h4, h7]; rfl
    have p3 : At (p+3) s3 := pc_next p2 (by omega)
    refine (fixedOrd p2 o2 (by simp) (congrArg some br2)).reaches.bind ?_; rintro _ rfl
    let s4 := s3.setPC (s3.pc + signExtend13 132)
    have br3 : execInstrBr s3 (.BEQ .x4 .x0 132) = s4 := by
      have h0 : s3.getReg .x0 = 0#64 := rfl
      have h4 : s3.getReg .x4 = 0#64 := hx4
      simp only [execInstrBr, h4, h0]; rfl
    have d3 : tgt (p+3) (signExtend13 132).toNat = some (p+36) := by
      unfold tgt; rw [show (signExtend13 132).toNat = 132 by decide, ite_eq_left (by omega)]; congr 1; omega
    have p36 : At (p+36) s4 := pc_branch p3 (signExtend13 132) rfl d3
    apply (fixedOrd p3 o3 (by simp) (congrArg some br3)).reaches.imp
    rintro _ rfl
    exact ⟨p36, (((h1.pc (s1.pc + 4)).pc (s2.pc + 4)).pc (s3.pc + signExtend13 132)), fun _ _ => rfl⟩
  · have ul := unmarked_pick g (2*k) m0
    have uk : pick g k 1 = [2*k] := by unfold pick; rw [m0, m1]; simp
    rw [ul, uk]; simp only [List.nil_append]
    have hx4 : s1.getReg .x4 = 256#64 := by show w (lowSum s k 1) = 256#64; rw [hsum, m0, m1]; rfl
    let s2 := s1.setPC (s1.pc + 4)
    have br1 : execInstrBr s1 (.BEQ .x4 .x6 64) = s2 := by
      have h6 : s1.getReg .x6 = 1#64 := h1.regs.one6
      have h4 : s1.getReg .x4 = 256#64 := hx4
      simp only [execInstrBr, h4, h6]; rfl
    have p2 : At (p+2) s2 := pc_next p1 (by omega)
    refine (fixedOrd p1 o1 (by simp) (congrArg some br1)).reaches.bind ?_; rintro _ rfl
    let s3 := s2.setPC (s2.pc + signExtend13 100)
    have br2 : execInstrBr s2 (.BEQ .x4 .x7 100) = s3 := by
      have h7 : s2.getReg .x7 = 256#64 := (h1.regs.pc _).hi7
      have h4 : s2.getReg .x4 = 256#64 := hx4
      simp only [execInstrBr, h4, h7]; rfl
    have d2 : tgt (p+2) (signExtend13 100).toNat = some (p+27) := by
      unfold tgt; rw [show (signExtend13 100).toNat = 100 by decide, ite_eq_left (by omega)]; congr 1; omega
    have p27 : At (p+27) s3 := pc_branch p2 (signExtend13 100) rfl d2
    refine (fixedOrd p2 o2 (by simp) (congrArg some br2)).reaches.bind ?_; rintro _ rfl
    have h3_st : ScanningT K g ns s3 := ((h1.pc (s1.pc + 4)).pc (s2.pc + signExtend13 100))
    refine (scan_emitConst o p27 ce0 (by omega) (by omega) h3_st lim (by omega)).bind ?_
    rintro u ⟨pu, su, mu⟩
    have p30 : At (p+30) u := by unfold At at pu ⊢; omega
    apply (scan_pair o (e := 0) p30 cr1 su lim (by simp only [List.length_append, List.length_singleton]; omega)
      (by decide) l1).imp
    rintro v ⟨pv, sv, mv⟩
    rw [lr] at pv
    exact ⟨by unfold At at pv ⊢; omega, by simpa only [List.append_assoc] using sv, high_trans mu mv⟩
  · have ur := unmarked_pick g (2*k+1) m1
    have uk : pick g k 1 = [2*k+1] := by unfold pick; rw [m0, m1]; simp
    rw [ur, uk]; simp only [List.append_nil]
    have hx4 : s1.getReg .x4 = 1#64 := by show w (lowSum s k 1) = 1#64; rw [hsum, m0, m1]; rfl
    have le_l := (pick_len g (2*k) 0).1
    let s2 := s1.setPC (s1.pc + signExtend13 64)
    have br1 : execInstrBr s1 (.BEQ .x4 .x6 64) = s2 := by
      have h6 : s1.getReg .x6 = 1#64 := h1.regs.one6
      have h4 : s1.getReg .x4 = 1#64 := hx4
      simp only [execInstrBr, h4, h6]; rfl
    have d1 : tgt (p+1) (signExtend13 64).toNat = some (p+17) := by
      unfold tgt; rw [show (signExtend13 64).toNat = 64 by decide, ite_eq_left (by omega)]; congr 1; omega
    have p17 : At (p+17) s2 := pc_branch p1 (signExtend13 64) rfl d1
    refine (fixedOrd p1 o1 (by simp) (congrArg some br1)).reaches.bind ?_; rintro _ rfl
    have h2_st : ScanningT K g ns s2 := (h1.pc (s1.pc + signExtend13 64))
    refine (scan_pair o (e := 0) p17 cl1 h2_st lim (by omega) (by decide) l0).bind ?_
    rintro u ⟨pu, su, mu⟩
    rw [ll] at pu
    have p23 : At (p+23) u := by unfold At at pu ⊢; omega
    refine (scan_emitConst o p23 ce1 (by omega) (by omega) su lim
      (by rw [List.length_append]; omega)).bind ?_
    rintro v ⟨pv, sv, mv⟩
    have p26 : At (p+26) v := by unfold At at pv ⊢; omega
    let z := v.setPC (v.pc + signExtend21 40)
    have dj : tgt (p+26) (signExtend21 40).toNat = some (p+36) := by
      unfold tgt; rw [show (signExtend21 40).toNat = 40 by decide, ite_eq_left (by omega)]; congr 1; omega
    apply (fixedOrd p26 oj2 (by simp) (t := z) rfl).reaches.imp
    rintro _ rfl
    exact ⟨pc_branch p26 (signExtend21 40) rfl dj,
      by simpa only [List.append_assoc] using sv.pc _, high_trans mu mv⟩
  · have uk : pick g k 1 = [] := by unfold pick; rw [m0, m1]; rfl
    rw [uk]; simp only [List.nil_append]
    have hx4 : s1.getReg .x4 = 257#64 := by show w (lowSum s k 1) = 257#64; rw [hsum, m0, m1]; rfl
    have le_l := (pick_len g (2*k) 0).1
    let s2 := s1.setPC (s1.pc + 4)
    have br1 : execInstrBr s1 (.BEQ .x4 .x6 64) = s2 := by
      have h6 : s1.getReg .x6 = 1#64 := h1.regs.one6
      have h4 : s1.getReg .x4 = 257#64 := hx4
      simp only [execInstrBr, h4, h6]; rfl
    have p2 : At (p+2) s2 := pc_next p1 (by omega)
    refine (fixedOrd p1 o1 (by simp) (congrArg some br1)).reaches.bind ?_; rintro _ rfl
    let s3 := s2.setPC (s2.pc + 4)
    have br2 : execInstrBr s2 (.BEQ .x4 .x7 100) = s3 := by
      have h7 : s2.getReg .x7 = 256#64 := (h1.regs.pc _).hi7
      have h4 : s2.getReg .x4 = 257#64 := hx4
      simp only [execInstrBr, h4, h7]; rfl
    have p3 : At (p+3) s3 := pc_next p2 (by omega)
    refine (fixedOrd p2 o2 (by simp) (congrArg some br2)).reaches.bind ?_; rintro _ rfl
    let s4 := s3.setPC (s3.pc + 4)
    have br3 : execInstrBr s3 (.BEQ .x4 .x0 132) = s4 := by
      have h0 : s3.getReg .x0 = 0#64 := rfl
      have h4 : s3.getReg .x4 = 257#64 := hx4
      simp only [execInstrBr, h4, h0]; rfl
    have p4 : At (p+4) s4 := pc_next p3 (by omega)
    refine (fixedOrd p3 o3 (by simp) (congrArg some br3)).reaches.bind ?_; rintro _ rfl
    have h4_st : ScanningT K g ns s4 := (((h1.pc (s1.pc + 4)).pc (s2.pc + 4)).pc (s3.pc + 4))
    refine (scan_pair o (e := 0) p4 cb1 h4_st lim (by omega) (by decide) l0).bind ?_
    rintro u ⟨pu, su, mu⟩
    rw [ll] at pu
    have p10 : At (p+10) u := by unfold At at pu ⊢; omega
    refine (scan_pair o (e := 0) p10 cb2 su lim (by rw [List.length_append]; omega) (by decide) l1).bind ?_
    rintro v ⟨pv, sv, mv⟩
    rw [lr] at pv
    have p16 : At (p+16) v := by unfold At at pv ⊢; omega
    let z := v.setPC (v.pc + signExtend21 80)
    have dj : tgt (p+16) (signExtend21 80).toNat = some (p+36) := by
      unfold tgt; rw [show (signExtend21 80).toNat = 80 by decide, ite_eq_left (by omega)]; congr 1; omega
    apply (fixedOrd p16 oj1 (by simp) (t := z) rfl).reaches.imp
    rintro _ rfl
    exact ⟨pc_branch p16 (signExtend21 80) rfl dj,
      by simpa only [List.append_assoc] using sv.pc _, high_trans mu mv⟩

theorem scan_values (o : Oracle) (d : Nat) {s : MachineState} {g ns : List Nat} {K p k : Nat}
    (pc : At p s) (cov : covers p (scanP k d) = true) (h : ScanningT K g ns s)
    (lim : K ≤ 16777216) (space : 7*ns.length+(scanP k d).length ≤ 7000)
    (hd : d ≤ 7) (lv : lvl (d+2) k) :
    Reaches o s (fun v => At (p+(scanP k d).length) v ∧
      ScanningT K g (ns++emitP g k (d+1)) v ∧ high s v ∧
      7*(emitP g k (d+1)).length ≤ (scanP k d).length) := by
  induction d generalizing s ns p k with
  | zero =>
    have hk : 128 ≤ k := by unfold lvl at lv; omega
    rw [scanP] at cov space ⊢
    rw [gate_length hk] at space ⊢
    apply (scan_gate o pc cov h lim (by omega) lv).imp
    rintro v ⟨pv,sv,mem⟩
    refine ⟨pv,sv,mem,?_⟩
    have a := (pick_len g (2*k) 0).1
    have b := (pick_len g k 1).1
    have c := (pick_len g (2*k+1) 0).1
    rw [emit_one]
    simp only [List.length_append]
    omega
  | succ d ih =>
    have hk128 : k < 128 := by
      unfold lvl at lv
      rw [show 9 - (d + 1 + 2) = 6 - d by omega] at lv
      have hpow : 2^(6 - d) ≤ 2^6 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at hpow
      omega
    have len := pair_min_upper hk128
    have sel := (pick_len g k (d+2)).1
    have lv' : lvl (d+2+1) k := lv
    rw [scanP,covers_append] at cov
    simp only [covers_append] at cov
    rw [scanP,List.length_append,List.length_append] at space ⊢
    obtain ⟨lb,rb⟩ := pair_lvl (by omega) lv'
    rw [show emitP g k (d+1+1) = emitP g (2*k) (d+1) ++ (pick g k (d+2) ++ emitP g (2*k+1) (d+1))
      by rw [emitP]]
    refine (ih pc cov.1 h (by omega) (by omega) lb).bind ?_
    rintro v ⟨pv,hv,mv,c⟩
    refine (scan_pair o pv cov.2.1 hv lim (by rw [List.length_append];omega) (by omega) lv').bind ?_
    rintro t ⟨pt,ht,mt⟩
    apply (ih pt cov.2.2 ht (by simp only [List.length_append];omega) (by omega) rb).imp
    rintro u ⟨pu,hu,mu,c'⟩
    refine ⟨by unfold At at *;omega,?_,high_trans (high_trans mv mt) mu,?_⟩
    · simpa only [List.append_assoc] using hu
    · simp only [List.length_append];omega

theorem begin_scanT (o : Oracle) {s : MachineState} {k : Nat} {gs : List Nat}
    (pc : At 144 s) (base : Base k s) (h : WMarks s gs) (_lim : k ≤ 16777216) :
    Reaches o s (fun v => At 149 v ∧ ScanningT k gs [] v ∧ high s v) := by
  apply (fixedStraight pc startP_code (start_ok s)).reaches.imp
  rintro _ ⟨a,rfl⟩
  obtain ⟨st,mem⟩ := start_state base h
  exact ⟨a,⟨st,trivial⟩,fun x _ => congrFun mem x⟩

theorem scan_bothT (o : Oracle) {s : MachineState} {k : Nat} {g : List Nat}
    (pc : At 149 s) (lim : k ≤ 16777216) (h : ScanningT k g [] s)
    (root : capIsMarked g 1 9 = true) :
    Reaches o s (fun t => At 2976 t ∧ Scanning k g (capFrontierNodes g 1 9) t ∧ high s t) := by
  have e0 : capFrontierNodes g 1 9 = picked g 2 8 ++ picked g 3 8 := by
    rw [show (9:Nat) = 8+1 by rfl,capFrontierNodes,ite_eq_left root,picked,picked,
      ite_eq_left root,ite_eq_left root]
  have e : capFrontierNodes g 1 9 = emitP g 1 8 := e0.trans (emit_root g).symm
  have hfc : (emitP g 1 8).length ≤ 256 := by
    have fc := C4.frontier_count_le g
    rw [e] at fc
    exact fc
  refine (fixedOrd (i := .JAL .x0 19152) pc (by decide +kernel) (by simp)
    (t := s.setPC (s.pc + signExtend21 19152)) rfl).reaches.bind ?_
  rintro _ rfl
  have ps : At 4937 (s.setPC (s.pc + signExtend21 19152)) := pc_branch pc (signExtend21 19152) rfl (by decide +kernel)
  have h' : ScanningT k g [] (s.setPC (s.pc + signExtend21 19152)) := h.pc _
  have l := scan_values o 7 ps scanP_code h' lim (by rw [scanP_len];decide)
    (by decide) (by unfold lvl;decide)
  rw [scanP_len] at l
  refine l.bind ?_
  rintro t ⟨pt,ht,mt,bound⟩
  rw [List.nil_append] at ht
  have pt' : At 10882 t := pt
  obtain ⟨fs,fm⟩ := finish_state ht.regs (by omega)
    ((seq t finishP).pc + signExtend21 2065516)
  refine (fixedStraight pt' finishP_code (finish_ok t)).reaches.bind ?_
  rintro _ ⟨pa,rfl⟩
  have pa' : At 10885 (seq t finishP) := pa
  apply (fixedOrd (i := .JAL .x0 2065516) pa' (by decide +kernel) (by simp)
    (t := (seq t finishP).setPC ((seq t finishP).pc + signExtend21 2065516)) rfl).reaches.imp
  rintro _ rfl
  refine ⟨pc_branch pa' (signExtend21 2065516) rfl (by decide +kernel),?_,?_⟩
  · rw [e]; exact ⟨fs,ht.values.congr fm⟩
  · intro x hx
    rw [fm]
    exact mt x hx

end C20B
