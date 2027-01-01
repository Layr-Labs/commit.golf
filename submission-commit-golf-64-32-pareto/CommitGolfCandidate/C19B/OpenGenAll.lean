import CommitGolfCandidate.C19B.OpenGenMark

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
variable {M : MachineState}
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
open GradedTwoPermutation.Sampling P93.Open

/-! G from its first word to the sizes block: marks, queue init, the U loop. -/

theorem init_run {k : Nat} {gs : List Nat} {s0 s : MachineState} {p : Nat}
    (low0 : ∀ d n, d ≤ 1 → lvl d n → flag s0 n = lit (capIsMarked gs n d))
    (pc : At p s) (cov : covers p genInit = true) (h : UInv k gs s0 5 s) :
    SegR s 4 0 (fun v => At (p+4) v ∧ GQ s0 k gs 0 0 0 0 [] v) := by
  obtain ⟨base,tm,um,fr,hh⟩ := h
  have ok : linearOK s genInit := by
    simp only [genInit,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  apply (straightR pc cov ok).imp
  rintro _ ⟨pv,rfl⟩
  have keep : ∀ r, r ≠ .x20 → r ≠ .x21 → r ≠ .x27 → r ≠ .x6 → (seq s genInit).getReg r = s.getReg r := by
    intro r a b c d
    simp only [genInit,seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm a),MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm b),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm c),MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm d)]
  have mem : (seq s genInit).mem = s.mem := by
    simp only [genInit,seq,List.foldl_cons,List.foldl_nil,execInstrBr,mem_setPC',mem_setReg']
  refine ⟨pv,⟨⟨(keep _ (by decide) (by decide) (by decide) (by decide)).trans base.trap,
    (keep _ (by decide) (by decide) (by decide) (by decide)).trans base.out,
    (keep _ (by decide) (by decide) (by decide) (by decide)).trans base.size,
    (keep _ (by decide) (by decide) (by decide) (by decide)).trans base.start,?_⟩,?_,⟨?_,?_⟩,?_,?_,?_,?_,rfl,rfl,fun a ha => (congrFun mem a).trans (hh a ha)⟩⟩
  · intro j hj; simpa [MachineState.getMem,mem] using base.loaded j hj
  · intro d n hd lv
    have := lvl_lt lv
    have n256 : 256 ≤ n := by unfold lvl at lv; interval_cases d <;> norm_num at lv <;> omega
    unfold flag
    rw [mb_congr mem,fr _ (by omega) (fun j hj => by have := TA_lt j hj; omega) (fun v hv => by omega)]
    exact low0 d n hd lv
  · intro j hj; rw [mb_congr mem]; exact tm j hj
  · intro u hu; rw [mb_congr mem]; exact um u hu
  · simp (disch := decide) only [genInit,seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq,MachineState.getReg_setReg_ne]; decide
  · simp (disch := decide) only [genInit,seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq,MachineState.getReg_setReg_ne]; decide
  · simp (disch := decide) only [genInit,seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq,MachineState.getReg_setReg_ne]; rfl
  · simp (disch := decide) only [genInit,seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq,MachineState.getReg_setReg_ne]; rfl

theorem uMarks_len5 : (uMarks 5).length = 15 := by decide
theorem tMarks_len22 : (tMarks 22).length = 108 := by decide
theorem uBlocks_len5 : (uBlocks 5).length = 3746 := by decide +kernel

/-- G from word 4937 to the sizes block (word 8810). -/
theorem gen_emit {k : Nat} {gs : List Nat} {s : MachineState} (lim : k ≤ 16777216)
    (pc : At 4937 s) (base : Base k s) (low : LowMarks s gs) :
    SegR s (1077 + 4*N256 gs + 3*N238 gs + 3*M16 gs + 4*N230 gs) 0 (fun v => At 8810 v ∧
      GQ s k gs (N256 gs + N238 gs + N230 gs) (N256 gs) (N230 gs)
        (1088*N256 gs + 1574*N238 gs + 1406*N230 gs) (lcat (uQ gs) 0 5) v) := by
  have cov := gen_code
  unfold genCode at cov
  simp only [covers_append,List.append_assoc] at cov
  obtain ⟨cT,cU,cI,cB,_⟩ := cov
  rw [tMarks_len22] at cU cI cB
  rw [uMarks_len5] at cI cB
  rw [show genInit.length = 4 from rfl] at cB
  have low0 : ∀ n, 256 ≤ n → n < 512 → mb s (1024+n) = lit (capIsMarked gs n 1) := by
    intro n h1 h2; exact low.1 1 n (by decide) (by unfold lvl; norm_num; omega)
  have zero0 : ∀ n, 2 ≤ n → n < 256 → mb s (1024+n) = 0 := low.2.2.2
  rw [show 1077 + 4*N256 gs + 3*N238 gs + 3*M16 gs + 4*N230 gs =
    108 + (3*5 + (4 + sumR (uCost gs) 0 5)) by rw [uCost_total]; omega]
  have t0 : TInv k gs s 0 s := ⟨base,fun i hi => absurd hi (Nat.not_lt_zero _),fun _ _ _ => rfl,fun _ _ => rfl⟩
  have r1 := tmarks_run 22 lim (le_refl _) low0 pc cT t0
  rw [tMarks_len22] at r1
  refine r1.bind (b := 0) ?_
  rintro v ⟨pv,⟨vb,vt,vf,vh⟩⟩
  have u0 : UInv k gs s 0 v := ⟨vb,vt,fun _ h => absurd h (Nat.not_lt_zero _),fun a ha n1 _ => vf a ha n1,vh⟩
  refine (umarks_run 5 lim (le_refl _) zero0 pv cU u0).bind (b := 0) ?_
  rintro u ⟨pu,hu⟩
  refine (init_run low.1 pu cI hu).bind (b := 0) ?_
  rintro x ⟨px,hx⟩
  apply (ublocks_run 5 px cB hx lim (by decide) (le_refl _)).imp
  rintro y ⟨py,hy,_⟩
  have e : sumR uLen 0 5 = 3746 := by rw [← ublocks_len]; exact uBlocks_len5
  rw [e] at py
  refine ⟨py,?_⟩
  exact hy.cast (by rw [uF_total]; omega) (by rw [uA_total]; omega) (by rw [uL_total]; omega)
    (by rw [uP_total]; omega) (by simp)

end C19B.Op
