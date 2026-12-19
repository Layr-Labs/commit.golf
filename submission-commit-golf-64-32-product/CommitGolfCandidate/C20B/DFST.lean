import CommitGolfCandidate.C20B.DFS
import CommitGolfCandidate.C19B.OpenScanT

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-! The table-driven scan (opening words 34..2850) under one fixed oracle: the same
frontier list is written to the queue at 8192, and the exit state at word 4374 is the one
the byte-pair scan produced. -/

structure ScanningT (k : Nat) (g ns : List Nat) (s : MachineState) : Prop where
  regs : ScanT k g ns.length (leaves16 ns) s
  values : Queue s 8192 ns

theorem ScanningT.pc {k : Nat} {g ns : List Nat} {s : MachineState}
    (h : ScanningT k g ns s) (x : Word) : ScanningT k g ns (s.setPC x) := by
  have hr : ∀ r, (s.setPC x).getReg r = s.getReg r := fun r => MachineState.getReg_setPC ..
  have hm : (s.setPC x).mem = s.mem := rfl
  have hmb : ∀ a, mb (s.setPC x) a = mb s a := fun a => by
    simp only [mb, MachineState.getByte, MachineState.getMem, hm]
  exact ⟨⟨⟨by rw [hr]; exact h.regs.trap, by rw [hr]; exact h.regs.out,
    by rw [hr]; exact h.regs.size, by rw [hr]; exact h.regs.start,
    fun j hj => by simpa [Loaded, MachineState.getMem, hm] using h.regs.loaded j hj⟩,
    fun d n hd b' => by unfold flag; rw [hmb]; exact h.regs.flags d n hd b',
    by obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7⟩ := h.regs.table
       exact ⟨(hmb _).trans t0,(hmb _).trans t1,(hmb _).trans t2,(hmb _).trans t3,
         (hmb _).trans t4,(hmb _).trans t5,(hmb _).trans t6,(hmb _).trans t7⟩,
    by rw [hr]; exact h.regs.begin, by rw [hr]; exact h.regs.endPtr, by rw [hr]; exact h.regs.lower⟩,
    h.values.congr hm⟩

theorem slot_storeT {s : MachineState} {k n : Nat} {g ns : List Nat}
    (h : ScanningT k g ns s) (hn : n < 1024) :
    (seq s (scanStepT n)).mem =
      (s.setHalfword (bv (8192+2*ns.length)) (BitVec.ofNat 16 n)).mem := by
  have addr : s.getReg .x21 + signExtend12 0 = bv (8192+2*ns.length) := by
    rw [h.regs.endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
  have val : (s.getReg .x0 + signExtend12 (BitVec.ofNat 12 n)).truncate 16 = BitVec.ofNat 16 n := by
    rw [smallOff (by omega),show s.getReg .x0=0#64 by rfl,BitVec.zero_add]
    simp [bv,BitVec.truncate]
  rw [← addr,← val]
  unfold scanStepT
  split <;> rfl

theorem slot_valuesT {s : MachineState} {k n d : Nat} {g ns : List Nat} (h : ScanningT k g ns s)
    (lim : k ≤ 16777216) (size : ns.length ≤ 1000) (hd : d < 9) (b : lvl d n) :
    ScanningT k g (ns ++ selectedNodes g n d) (seq s (scanStepT n)) ∧
      high s (seq s (scanStepT n)) := by
  have lt := lvl_lt b
  have eq := slot_storeT h lt
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [List.length_append,leaves_append,(selected_length g n d).1,(selected_length g n d).2]
    exact slot_effectT h.regs lim size hd b
  · exact (queue_store h.values (by omega) lt _).congr eq
  · intro x hx
    rw [eq,MachineState.setHalfword]
    apply memFar
    intro e
    rw [e,align_toNat,bv,BitVec.toNat_ofNat] at hx
    omega

theorem scan_slotT (o : Oracle) {s : MachineState} {k n d p : Nat} {g ns : List Nat}
    (pc : At p s) (cov : covers p (scanStepT n) = true)
    (h : ScanningT k g ns s) (lim : k ≤ 16777216) (size : ns.length ≤ 1000)
    (hd : d < 9) (b : lvl d n) :
    Reaches o s (fun v => At (p+(scanStepT n).length) v ∧
      ScanningT k g (ns ++ selectedNodes g n d) v ∧ high s v) := by
  apply (fixedStraight pc cov (slot_okT (lvl_lt b) size h.regs.endPtr)).reaches.imp
  rintro _ ⟨pv,rfl⟩
  exact ⟨pv,slot_valuesT h lim size hd b⟩

theorem dfs_valuesT (o : Oracle) {s : MachineState} {g ns : List Nat} {k p n : Nat} (d : Nat)
    (pc : At p s) (cov : covers p (dfsT n d) = true) (h : ScanningT k g ns s)
    (lim : k ≤ 16777216) (space : 5*ns.length+(dfsT n d).length ≤ 5000)
    (hd : d < 9) (b : lvl d n) :
    Reaches o s (fun v => At (p+(dfsT n d).length) v ∧
      ScanningT k g (ns++picked g n d) v ∧ high s v ∧ 5*(picked g n d).length ≤ (dfsT n d).length) := by
  induction d generalizing s ns p n with
  | zero =>
    rw [dfsT] at cov space ⊢
    rw [picked_leaf]
    apply (scan_slotT o pc cov h lim (by omega) hd b).imp
    rintro v ⟨pv,sv,mem⟩
    refine ⟨pv,sv,mem,?_⟩
    have len : 5 ≤ (scanStepT n).length := by unfold scanStepT;split <;> simp
    rw [(selected_length g n 0).1]
    unfold addSlot; split <;> omega
  | succ d ih =>
    have len : 5 ≤ (scanStepT n).length := by unfold scanStepT;split <;> simp
    have sel : (selectedNodes g n (d+1)).length ≤ 1 := by unfold selectedNodes;split <;> simp
    rw [dfsT,covers_append] at cov
    simp only [covers_append] at cov
    rw [dfsT,List.length_append,List.length_append] at space ⊢
    obtain ⟨lb,rb⟩ := child_bounds hd b
    refine (scan_slotT o pc cov.1 h lim (by omega) hd b).bind ?_
    rintro v ⟨pv,hv,mem⟩
    refine (ih pv cov.2.1 hv (by rw [List.length_append];omega) (by omega) lb).bind ?_
    rintro t ⟨pt,ht,mt,c⟩
    apply (ih pt cov.2.2 ht (by simp only [List.length_append];omega) (by omega) rb).imp
    rintro u ⟨pu,hu,mu,c'⟩
    rw [picked_branch]
    refine ⟨by unfold At at *;omega,?_,high_trans (high_trans mem mt) mu,?_⟩
    · simpa only [List.append_assoc] using hu
    · simp only [List.length_append];omega

theorem begin_scanT (o : Oracle) {s : MachineState} {k : Nat} {gs : List Nat}
    (pc : At 36 s) (base : Base k s) (h : Marks s gs) (lim : k ≤ 16777216) :
    Reaches o s (fun v => At 43 v ∧ ScanningT k gs [] v ∧ high s v) := by
  apply (fixedStraight pc startT_code (start_ok s)).reaches.imp
  rintro _ ⟨a,rfl⟩
  obtain ⟨st,hi⟩ := start_state base h lim
  exact ⟨a,⟨st,trivial⟩,hi⟩

theorem scan_bothT (o : Oracle) {s : MachineState} {k : Nat} {g : List Nat}
    (pc : At 43 s) (lim : k ≤ 16777216) (h : ScanningT k g [] s)
    (root : capIsMarked g 1 9 = true) :
    Reaches o s (fun t => At 4374 t ∧ Scanning k g (capFrontierNodes g 1 9) t ∧ high s t) := by
  have e : capFrontierNodes g 1 9 = picked g 2 8 ++ picked g 3 8 := by
    rw [show (9:Nat) = 8+1 by rfl,capFrontierNodes,ite_eq_left root,picked,picked,
      ite_eq_left root,ite_eq_left root]
  have hfc : (picked g 2 8).length + (picked g 3 8).length ≤ 256 := by
    have fc := C4.frontier_count_le g
    rw [e,List.length_append] at fc
    exact fc
  refine (fixedOrd (i := .JAL .x0 19576) pc rfl (by simp)
    (t := s.setPC (s.pc + signExtend21 19576)) rfl).reaches.bind ?_
  rintro _ rfl
  have ps : At 4937 (s.setPC (s.pc + signExtend21 19576)) := pc_branch pc (signExtend21 19576) rfl (by decide)
  have h' : ScanningT k g [] (s.setPC (s.pc + signExtend21 19576)) := h.pc _
  have l := dfs_valuesT o 8 ps leftT_code h' lim (by rw [leftT_len];decide)
    (by decide) (by unfold lvl;decide)
  rw [leftT_len] at l
  refine l.bind ?_
  rintro v ⟨pv,hv,mv,bound⟩
  rw [List.nil_append] at hv
  have r := dfs_valuesT o 8 (show At 7876 v from pv) rightT_code hv lim (by rw [rightT_len];omega)
    (by decide) (by unfold lvl;decide)
  rw [rightT_len] at r
  refine r.bind ?_
  rintro t ⟨pt,ht,mt,bound'⟩
  have pt' : At 10815 t := pt
  have len : (picked g 2 8 ++ picked g 3 8).length ≤ 1000 := by
    rw [List.length_append]; omega
  have lv : leaves16 (picked g 2 8 ++ picked g 3 8) ≤ 1000 := by
    unfold leaves16; exact (List.length_filter_le _ _).trans len
  obtain ⟨fs,fm⟩ := finish_state ht.regs len lv
  refine (fixedStraight pt' finish_code (finish_ok t)).reaches.bind ?_
  rintro _ ⟨pa,rfl⟩
  apply (fixedOrd (i := .JAL .x0 2071376) pa rfl (by simp)
    (t := execInstrBr (seq t finishScan) (.JAL .x0 2071376)) rfl).reaches.imp
  rintro _ rfl
  refine ⟨pc_branch pa (signExtend21 2071376) rfl (by decide),?_,?_⟩
  · rw [e]; exact ⟨fs,ht.values.congr fm⟩
  · intro x hx
    rw [fm]
    exact high_trans mv mt x hx

end C20B
