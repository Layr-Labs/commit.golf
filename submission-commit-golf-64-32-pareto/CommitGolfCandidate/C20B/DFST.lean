import CommitGolfCandidate.C20B.DFS
import CommitGolfCandidate.C19B.OpenScanT

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-! The pair scan (opening words 4937..8609) writes the canonical frontier to the queue
at 8192. It counts upper nodes during traversal and subtracts their count from the queue
length before passing the lower-node count to the length calculation. -/

structure ScanningT (k : Nat) (g ns : List Nat) (s : MachineState) : Prop where
  regs : ScanP k g ns.length (uppers ns) s
  values : Queue s 8192 ns

theorem ScanningT.pc {k : Nat} {g ns : List Nat} {s : MachineState}
    (h : ScanningT k g ns s) (x : Word) : ScanningT k g ns (s.setPC x) :=
  ⟨h.regs.pc x,h.values.congr rfl⟩

/-- The compare and append of a pair whose two flags are in the registers `a` and `b`: the
selected node, if any, is appended to the queue. -/
theorem scan_branch (o : Oracle) {t : MachineState} {a b : Reg} {K k e q : Nat} {g ns : List Nat}
    (pt : At q t) (op : atWord q = some (.BEQ a b (pairSkip k)))
    (covT : covers (q+1) (pairTail a k) = true) (bound : q < 30000) (hk : k < 512)
    (r1 : t.getReg a = w (if capIsMarked g (2*k) e then 1 else 0))
    (r2 : t.getReg b = w (if capIsMarked g (2*k+1) e then 1 else 0))
    (h : ScanningT K g ns t) (lim : K ≤ 16777216) (size : ns.length ≤ 1000) :
    Reaches o t (fun v => At (q+4+(if k < 128 then 1 else 0)) v ∧
      ScanningT K g (ns ++ pick g k e) v ∧ high t v ∧
      v.getReg .x4 = t.getReg .x4 ∧ v.getReg .x5 = t.getReg .x5) := by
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
    exact ⟨pv,h.pc _,fun _ _ => rfl,MachineState.getReg_setPC ..,MachineState.getReg_setPC ..⟩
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
    refine ⟨by rw [tail_len] at pv; unfold At at pv ⊢; omega,⟨?_,?_⟩,?_,?_,?_⟩
    · rw [List.length_append,uppers_app,(pick_len g k e).2,one]
      simp only [List.length_singleton]
      exact tail_state stN lim size
    · rw [one]
      have q := queue_store qN (by omega)
        (show 2*k + (if capIsMarked g (2*k) e then 1 else 0) < 1024 by omega) true
      exact q.congr eq
    · intro x hx
      rw [eq,MachineState.setHalfword]
      apply memFar
      intro e'
      rw [e',align_toNat] at hx
      simp only [w,BitVec.toNat_ofNat] at hx
      omega
    · unfold pairTail; split <;> rfl
    · unfold pairTail; split <;> rfl

/-- One pair: the selected node, if any, is appended to the queue. -/
theorem scan_pair (o : Oracle) {s : MachineState} {K k e p : Nat} {g ns : List Nat}
    (pc : At p s) (cov : covers p (pairB k) = true)
    (h : ScanningT K g ns s) (lim : K ≤ 16777216) (size : ns.length ≤ 1000)
    (he : e ≤ 8) (lv : lvl (e+1) k) :
    Reaches o s (fun v => At (p+(pairB k).length) v ∧
      ScanningT K g (ns ++ pick g k e) v ∧ high s v ∧
      v.getReg .x4 = s.getReg .x4 ∧ v.getReg .x5 = s.getReg .x5) := by
  obtain ⟨covH,op,covT,bound⟩ := pair_parts cov
  obtain ⟨l0,l1⟩ := pair_lvl he lv
  have hk : 2*k+1 < 1024 := lvl_lt l1
  obtain ⟨ok,_,_,r1,r2,mem,keep⟩ := headP_state (s := s) h.regs.flags he lv
  refine (fixedStraight pc covH ok).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  have hT : ScanningT K g ns (seq s (headP k)) :=
    ⟨h.regs.move mem (fun r h1 h2 _ _ _ => keep r h1 h2),h.values.congr mem⟩
  apply (scan_branch o (q := p+(headP k).length) pt op covT (by omega) (by omega) r1 r2 hT lim
    size).imp
  rintro v ⟨pv,sv,mv,k4,k5⟩
  exact ⟨by rw [pair_length]; unfold At at pv ⊢; omega,sv,
    fun x hx => (mv x hx).trans (congrFun mem x),
    k4.trans (keep _ (by decide) (by decide)),k5.trans (keep _ (by decide) (by decide))⟩

/-- A leaf pair behind its guard. -/
theorem scan_guard (o : Oracle) {s : MachineState} {r : Reg} {K j p : Nat} {g ns : List Nat}
    (pc : At p s) (op : atWord p = some (.BEQ r .x0 28)) (cov : covers (p+1) (pairB j) = true)
    (hr : s.getReg r = w (if capIsMarked g j 1 then 1 else 0))
    (h : ScanningT K g ns s) (lim : K ≤ 16777216) (size : ns.length ≤ 1000) (lv : lvl 1 j) :
    Reaches o s (fun v => At (p+7) v ∧ ScanningT K g (ns ++ pick g j 0) v ∧ high s v ∧
      v.getReg .x4 = s.getReg .x4 ∧ v.getReg .x5 = s.getReg .x5) := by
  have hj : 128 ≤ j := by unfold lvl at lv; omega
  have len : (pairB j).length = 6 := leaf_length hj
  have hn := guard_branch hr
  have bound : p < 22080 := by
    by_contra h
    simp [atWord,h] at op
  refine (fixedOrd (i := .BEQ r .x0 28) pc op (by simp)
    (t := execInstrBr s (.BEQ r .x0 28)) rfl).reaches.bind ?_
  rintro _ rfl
  rw [hn]
  cases m : capIsMarked g j 1
  · rw [unmarked_pick g j m,List.append_nil]
    simp only [Bool.false_eq_true,↓reduceIte]
    have dest : tgt p (signExtend13 28).toNat = some (p+7) := by
      unfold tgt
      rw [show (signExtend13 28).toNat = 28 by decide,ite_eq_left (by omega)]; congr 1; omega
    have pv : At (p+7) (s.setPC (s.pc + signExtend13 28)) :=
      pc_branch pc (signExtend13 28) rfl dest
    apply (fixedStraight (code := []) pv rfl trivial).reaches.imp
    rintro _ ⟨_,rfl⟩
    exact ⟨pv,h.pc _,fun _ _ => rfl,MachineState.getReg_setPC ..,MachineState.getReg_setPC ..⟩
  · simp only [↓reduceIte]
    have pn : At (p+1) (s.setPC (s.pc + 4)) := pc_next pc (by omega)
    apply (scan_pair o (e := 0) pn cov (h.pc _) lim size (by decide) lv).imp
    rintro v ⟨pv,sv,mv,k4,k5⟩
    exact ⟨by rw [len] at pv; unfold At at pv ⊢; omega,sv,fun x hx => mv x hx,
      k4.trans (MachineState.getReg_setPC ..),k5.trans (MachineState.getReg_setPC ..)⟩

/-- A gated pair: both leaf pairs and the pair of their parents append in order. -/
theorem scan_gate (o : Oracle) {s : MachineState} {K k p : Nat} {g ns : List Nat}
    (pc : At p s) (cov : covers p (gateB k) = true)
    (h : ScanningT K g ns s) (lim : K ≤ 16777216) (size : ns.length+3 ≤ 1000) (lv : lvl 2 k) :
    Reaches o s (fun v => At (p+20) v ∧ ScanningT K g (ns ++ emitP g k 1) v ∧ high s v) := by
  have hk : 128 ≤ k := by unfold lvl at lv; omega
  obtain ⟨cH,o1,cL,o2,cT,o3,cR,bound⟩ := gate_parts hk cov
  obtain ⟨l0,l1⟩ := pair_lvl (e := 1) (by decide) lv
  have lt := lvl_lt l1
  obtain ⟨r4,r5,mem,keep⟩ := ghead_state h.regs.flags (by decide) (Or.inl (Nat.le_refl 1)) l0 l1
  have a := (pick_len g (2*k) 0).1
  have b := (pick_len g k 1).1
  refine (fixedStraight pc cH (ghead_ok s lt)).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  have hT : ScanningT K g ns (seq s (gateHead k)) :=
    ⟨h.regs.move mem (fun r _ _ _ h4 h5 => keep r h4 h5),h.values.congr mem⟩
  refine (scan_guard o (p := p+2) pt o1 cL r4 hT lim (by omega) l0).bind ?_
  rintro u ⟨pu,su,mu,u4,u5⟩
  have mu' : high s u := fun x hx => (mu x hx).trans (congrFun mem x)
  refine (scan_branch o (e := 1) (q := p+9) pu o2 cT (by omega) (by omega) (u4.trans r4)
    (u5.trans r5) su lim (by rw [List.length_append]; omega)).bind ?_
  rintro v ⟨pv,sv,mv,_,v5⟩
  have pv' : At (p+13) v := by rw [if_neg (show ¬ k < 128 by omega)] at pv; exact pv
  apply (scan_guard o pv' o3 cR ((v5.trans u5).trans r5) sv lim
    (by simp only [List.length_append]; omega) l1).imp
  rintro z ⟨pz,sz,mz,_,_⟩
  refine ⟨pz,?_,high_trans (high_trans mu' mv) mz⟩
  rw [emit_one]
  simpa only [List.append_assoc] using sz

theorem scan_values (o : Oracle) (d : Nat) {s : MachineState} {g ns : List Nat} {K p k : Nat}
    (pc : At p s) (cov : covers p (scanP k d) = true) (h : ScanningT K g ns s)
    (lim : K ≤ 16777216) (space : 6*ns.length+(scanP k d).length ≤ 6000)
    (hd : d ≤ 7) (lv : lvl (d+2) k) :
    Reaches o s (fun v => At (p+(scanP k d).length) v ∧
      ScanningT K g (ns++emitP g k (d+1)) v ∧ high s v ∧
      6*(emitP g k (d+1)).length ≤ (scanP k d).length) := by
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
    have len := pair_min k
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
    rintro t ⟨pt,ht,mt,_,_⟩
    apply (ih pt cov.2.2 ht (by simp only [List.length_append];omega) (by omega) rb).imp
    rintro u ⟨pu,hu,mu,c'⟩
    refine ⟨by unfold At at *;omega,?_,high_trans (high_trans mv mt) mu,?_⟩
    · simpa only [List.append_assoc] using hu
    · simp only [List.length_append];omega

theorem begin_scanT (o : Oracle) {s : MachineState} {k : Nat} {gs : List Nat}
    (pc : At 144 s) (base : Base k s) (h : WMarks s gs) (_lim : k ≤ 16777216) :
    Reaches o s (fun v => At 147 v ∧ ScanningT k gs [] v ∧ high s v) := by
  apply (fixedStraight pc startP_code (start_ok s)).reaches.imp
  rintro _ ⟨a,rfl⟩
  obtain ⟨st,mem⟩ := start_state base h
  exact ⟨a,⟨st,trivial⟩,fun x _ => congrFun mem x⟩

theorem scan_bothT (o : Oracle) {s : MachineState} {k : Nat} {g : List Nat}
    (pc : At 147 s) (lim : k ≤ 16777216) (h : ScanningT k g [] s)
    (root : capIsMarked g 1 9 = true) :
    Reaches o s (fun t => At 2978 t ∧ Scanning k g (capFrontierNodes g 1 9) t ∧ high s t) := by
  have e0 : capFrontierNodes g 1 9 = picked g 2 8 ++ picked g 3 8 := by
    rw [show (9:Nat) = 8+1 by rfl,capFrontierNodes,ite_eq_left root,picked,picked,
      ite_eq_left root,ite_eq_left root]
  have e : capFrontierNodes g 1 9 = emitP g 1 8 := e0.trans (emit_root g).symm
  have hfc : (emitP g 1 8).length ≤ 256 := by
    have fc := C4.frontier_count_le g
    rw [e] at fc
    exact fc
  refine (fixedOrd (i := .JAL .x0 19160) pc rfl (by simp)
    (t := s.setPC (s.pc + signExtend21 19160)) rfl).reaches.bind ?_
  rintro _ rfl
  have ps : At 4937 (s.setPC (s.pc + signExtend21 19160)) := pc_branch pc (signExtend21 19160) rfl (by decide)
  have h' : ScanningT k g [] (s.setPC (s.pc + signExtend21 19160)) := h.pc _
  have l := scan_values o 7 ps scanP_code h' lim (by rw [scanP_len];decide)
    (by decide) (by unfold lvl;decide)
  rw [scanP_len] at l
  refine l.bind ?_
  rintro t ⟨pt,ht,mt,bound⟩
  rw [List.nil_append] at ht
  have pt' : At 8610 t := pt
  obtain ⟨fs,fm⟩ := finish_state ht.regs (by omega)
    ((seq t finishP).pc + signExtend21 2074612)
  refine (fixedStraight pt' finishP_code (finish_ok t)).reaches.bind ?_
  rintro _ ⟨pa,rfl⟩
  apply (fixedOrd (i := .JAL .x0 2074612) pa rfl (by simp)
    (t := (seq t finishP).setPC ((seq t finishP).pc + signExtend21 2074612)) rfl).reaches.imp
  rintro _ rfl
  refine ⟨pc_branch pa (signExtend21 2074612) rfl (by decide),?_,?_⟩
  · rw [e]; exact ⟨fs,ht.values.congr fm⟩
  · intro x hx
    rw [fm]
    exact mt x hx

end C20B
