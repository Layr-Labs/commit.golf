import CommitGolfCandidate.C19B.OpenGenRun

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
variable {M : MachineState}
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
open GradedTwoPermutation.Sampling P93.Open

/-! Loops of G: the height-17 blocks of one T, the T blocks of one U, the U blocks. -/

theorem GQ.cast {k f a l P f' a' l' P' : Nat} {L L' : List Nat} {gs : List Nat} {s : MachineState}
    (h : GQ M k gs f a l P L s)
    (e1 : f = f') (e2 : a = a') (e3 : l = l') (e4 : P = P') (e5 : L = L') : GQ M k gs f' a' l' P' L' s := by
  subst e1 e2 e3 e4 e5; exact h

/-- Concatenation over `c0, …, c0+m-1`, in order. -/
def lcat (F : Nat → List Nat) (c0 : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => lcat F c0 m ++ F (c0+m)

def cCost (gs : List Nat) (t : Bool) (c : Nat) : Nat := 7 + 3*e238 gs t c + 3*m16c gs c + 4*e230 gs c
def cF (gs : List Nat) (t : Bool) (c : Nat) : Nat := e238 gs t c + e230 gs c
def cP (gs : List Nat) (t : Bool) (c : Nat) : Nat := 1574*e238 gs t c + 1406*e230 gs c

theorem cblock_len (c : Nat) : (cBlock c).length = 28 := by
  unfold cBlock em leafPair; simp

theorem cblocks_len (c0 m : Nat) : (cBlocks c0 m).length = 28*m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [cBlocks,List.length_append,ih,cblock_len]; ring

theorem e_le (gs : List Nat) (t : Bool) (c : Nat) : e238 gs t c + e230 gs c ≤ 4 := by
  have : e238 gs t c ≤ 1 := by unfold e238; split <;> omega
  have : e230 gs c ≤ 3 := by
    unfold e230 neq; split <;> split <;> split <;> (try split) <;> (try split) <;> omega
  omega

theorem cblocks_run (m : Nat) {s : MachineState} {gs : List Nat} {k f a l P p c0 : Nat} {t : Bool} {L : List Nat}
    (pc : At p s) (cov : covers p (cBlocks c0 m) = true) (h : GQ M k gs f a l P L s)
    (lim : k ≤ 16777216) (size : f + 4*m ≤ 1000) (hc : c0 + m ≤ 128)
    (x7 : s.getReg .x7 = w (bt t)) (ht : ∀ c, c0 ≤ c → c < c0+m → cMk gs c = true → t = true) :
    SegR s (sumR (cCost gs t) c0 m) 0 (fun v => At (p+28*m) v ∧
      GQ M k gs (f + sumR (cF gs t) c0 m) a (l + sumR (e230 gs) c0 m) (P + sumR (cP gs t) c0 m)
        (L ++ lcat (cQ gs t) c0 m) v ∧
      v.getReg .x7 = s.getReg .x7 ∧ v.getReg .x8 = s.getReg .x8 ∧ sumR (cF gs t) c0 m ≤ 4*m) := by
  induction m generalizing s f a l P p L with
  | zero => exact .refl ⟨pc,by simpa [sumR,lcat] using h,rfl,rfl,by simp [sumR]⟩
  | succ m ih =>
    rw [cBlocks,covers_append] at cov
    obtain ⟨c1,c2⟩ := cov
    rw [cblocks_len] at c2
    refine (ih pc c1 h (by omega) (by omega) x7 (fun c a1 a2 => ht c a1 (by omega))).bind (b := 0) ?_
    rintro v ⟨pv,hv,v7,v8,vb⟩
    have bnd := e_le gs t (c0+m)
    apply (cblock_run (t := t) pv c2 hv lim (by omega) (by omega) (v7.trans x7)
      (ht (c0+m) (by omega) (by omega))).imp
    rintro u ⟨pu,hu,u7,u8⟩
    refine ⟨by unfold At at pu ⊢; omega,?_,u7.trans v7,u8.trans v8,?_⟩
    · exact hu.cast (by simp only [sumR,cF]; omega) rfl (by simp only [sumR]; omega)
        (by simp only [sumR,cP]; omega) (by simp [lcat,List.append_assoc])
    · simp only [sumR,cF] at vb ⊢; omega
theorem loadx7 {s : MachineState} {n : Nat} {b : Bool} (hn : n < 1024) (hb : mb s (1024+n) = lit b) :
    linearOK s [.LBU .x7 .x0 (BitVec.ofNat 12 (1024+n))] ∧
    (seq s [.LBU .x7 .x0 (BitVec.ofNat 12 (1024+n))]).getReg .x7 = w (bt b) ∧
    (seq s [.LBU .x7 .x0 (BitVec.ofNat 12 (1024+n))]).mem = s.mem ∧
    ∀ r, r ≠ .x7 → (seq s [.LBU .x7 .x0 (BitVec.ofNat 12 (1024+n))]).getReg r = s.getReg r := by
  have v := byte_valid s n hn
  have a : (s.getByte (s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+n)))).zeroExtend 64 = w (bt b) := by
    rw [byte_addr s n hn]
    unfold mb at hb
    change (s.getByte (BitVec.ofNat 64 (1024+n))).zeroExtend 64 = _
    rw [hb]; unfold bt lit; cases b <;> rfl
  refine ⟨?_,?_,rfl,?_⟩
  · simp (disch := decide) only [linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,instructionCycles,pcPut,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      v,↓reduceIte] <;> simp
  · simp (disch := decide) only [seq,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_eq]
    exact a
  · intro r h1
    simp only [seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1)]

theorem loadx8 {s : MachineState} {n : Nat} {b : Bool} (hn : n < 1024) (hb : mb s (1024+n) = lit b) :
    linearOK s [.LBU .x8 .x0 (BitVec.ofNat 12 (1024+n))] ∧
    (seq s [.LBU .x8 .x0 (BitVec.ofNat 12 (1024+n))]).getReg .x8 = w (bt b) ∧
    (seq s [.LBU .x8 .x0 (BitVec.ofNat 12 (1024+n))]).mem = s.mem ∧
    ∀ r, r ≠ .x8 → (seq s [.LBU .x8 .x0 (BitVec.ofNat 12 (1024+n))]).getReg r = s.getReg r := by
  have v := byte_valid s n hn
  have a : (s.getByte (s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+n)))).zeroExtend 64 = w (bt b) := by
    rw [byte_addr s n hn]
    unfold mb at hb
    change (s.getByte (BitVec.ofNat 64 (1024+n))).zeroExtend 64 = _
    rw [hb]; unfold bt lit; cases b <;> rfl
  refine ⟨?_,?_,rfl,?_⟩
  · simp (disch := decide) only [linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,instructionCycles,pcPut,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      v,↓reduceIte] <;> simp
  · simp (disch := decide) only [seq,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_eq]
    exact a
  · intro r h1
    simp only [seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1)]

theorem em_wide (n : Nat) : em n true = push .x0 n ++ [.ADDI .x6 .x6 1] := by
  unfold em push; simp

theorem tMk_cover (gs : List Nat) {j c : Nat} (h1 : 6*j ≤ c) (h2 : c < 6*j + P93.Open.nC j) (hc : cMk gs c = true) :
    tMk gs j = true := by
  unfold tMk
  exact any_range_true (i := c - 6*j) (by omega) (by rw [show 6*j + (c-6*j) = c by omega]; exact hc)

theorem uMk_cover (gs : List Nat) {u j : Nat} (h1 : 5*u ≤ j) (h2 : j < 5*u + P93.Open.nT u) (hc : tMk gs j = true) :
    uMk gs u = true := by
  unfold uMk
  exact any_range_true (i := j - 5*u) (by omega) (by rw [show 5*u + (j-5*u) = j by omega]; exact hc)

theorem nC_eq (j : Nat) : C19B.Op.nC j = P93.Open.nC j := rfl
theorem nT_eq (u : Nat) : C19B.Op.nT u = P93.Open.nT u := rfl

theorem bool_gate {T ub : Bool} (same : ¬ T = ub) (hu : T = true → ub = true) : ub = true ∧ T = false := by
  cases ub <;> cases T <;> simp_all

def tE (gs : List Nat) (ub : Bool) (j : Nat) : Nat := if ub = true ∧ tMk gs j = false then 1 else 0
def tQ (gs : List Nat) (ub : Bool) (j : Nat) : List Nat :=
  List.replicate (tE gs ub j) (32+j) ++ lcat (cQ gs (tMk gs j)) (6*j) (P93.Open.nC j)
def tCost (gs : List Nat) (ub : Bool) (j : Nat) : Nat := 2 + 4*tE gs ub j + sumR (cCost gs (tMk gs j)) (6*j) (P93.Open.nC j)
def tF (gs : List Nat) (ub : Bool) (j : Nat) : Nat := tE gs ub j + sumR (cF gs (tMk gs j)) (6*j) (P93.Open.nC j)
def tL (gs : List Nat) (j : Nat) : Nat := sumR (e230 gs) (6*j) (P93.Open.nC j)
def tP (gs : List Nat) (ub : Bool) (j : Nat) : Nat := 1088*tE gs ub j + sumR (cP gs (tMk gs j)) (6*j) (P93.Open.nC j)

theorem tblock_len (j : Nat) : (tBlock j).length = 6 + 28*P93.Open.nC j := by
  unfold tBlock; rw [em_wide]; simp [cblocks_len,push,nC_eq]; omega

/-- One T block: load the mark of `T_j`, emit `32+j` when unmarked below a marked U (`x8`), then its height-17 blocks. -/
theorem tblock_run {s : MachineState} {gs : List Nat} {k f a l P p j : Nat} {ub : Bool} {L : List Nat}
    (pc : At p s) (cov : covers p (tBlock j) = true) (h : GQ M k gs f a l P L s)
    (lim : k ≤ 16777216) (size : f + 25 ≤ 1000) (hj : j < 22)
    (x8 : s.getReg .x8 = w (bt ub)) (hu : tMk gs j = true → ub = true) :
    SegR s (tCost gs ub j) 0 (fun v => At (p+6+28*P93.Open.nC j) v ∧
      GQ M k gs (f + tF gs ub j) (a + tE gs ub j) (l + tL gs j) (P + tP gs ub j) (L ++ tQ gs ub j) v ∧
      v.getReg .x8 = s.getReg .x8 ∧ tF gs ub j ≤ 25) := by
  have hn : P93.Open.nC j ≤ 6 := by unfold P93.Open.nC; omega
  have hn2 : 6*j + P93.Open.nC j ≤ 128 := by unfold P93.Open.nC; omega
  unfold tBlock at cov
  rw [em_wide,nC_eq] at cov
  simp only [List.cons_append,List.nil_append,List.append_assoc] at cov
  obtain ⟨oL,c1⟩ := covers_at cov
  obtain ⟨oB,c2⟩ := covers_at c1
  rw [covers_append] at c2
  obtain ⟨cE,c3⟩ := c2
  rw [show (push .x0 (32+j)).length = 3 from rfl] at c3
  obtain ⟨oI,c4⟩ := covers_at c3
  have bound := word_bound oL
  have ta : TA j = 1024 + (TA j - 1024) := by unfold TA; omega
  have tab : TA j - 1024 < 1024 := by unfold TA; omega
  have hb : mb s (1024 + (TA j - 1024)) = lit (tMk gs j) := by rw [← ta]; exact h.tu.1 j hj
  obtain ⟨ok,v7,mem,keep⟩ := loadx7 tab hb
  rw [ta] at oL
  have s1 := straightR pc (show covers p [.LBU .x7 .x0 (BitVec.ofNat 12 (1024 + (TA j - 1024)))] = true by
    simp [covers,oL]) ok
  unfold tCost
  have bE : tE gs ub j ≤ 1 := by unfold tE; split <;> omega
  generalize hE : tE gs ub j = E at bE
  rw [show 2 + 4*E + sumR (cCost gs (tMk gs j)) (6*j) (P93.Open.nC j) =
    1 + (1 + (3*E + (E + sumR (cCost gs (tMk gs j)) (6*j) (P93.Open.nC j)))) by omega]
  refine s1.bind (b := 0) ?_
  rintro _ ⟨p1,rfl⟩
  set v := seq s [.LBU .x7 .x0 (BitVec.ofNat 12 (1024 + (TA j - 1024)))]
  have hv : GQ M k gs f a l P L v := h.move mem (fun q _ _ _ _ _ a7 _ => keep q a7)
  have v8 : v.getReg .x8 = s.getReg .x8 := keep _ (by decide)
  have p1' : At (p+1) v := p1
  refine (beq_run (d := 5) p1' oB (by decide) (by omega)).bind (b := 0) ?_
  rintro y ⟨py,my,ry⟩
  have hy : GQ M k gs f a l P L y := hv.move my (fun q _ _ _ _ _ _ _ => ry q)
  simp only [v7,v8,x8,bt_w_eq] at py
  -- the T emission, to state `z` at `p+6`
  have gate : SegR y (3*E + E) 0 (fun z => At (p+6) z ∧ GQ M k gs (f+E) (a+E) l (P+1088*E) (L ++ List.replicate E (32+j)) z ∧
      ∀ q, q ≠ .x3 → q ≠ .x21 → q ≠ .x6 → z.getReg q = y.getReg q) := by
    by_cases same : tMk gs j = ub
    · have e0 : E = 0 := by
        rw [← hE]; unfold tE; rw [if_neg]; rintro ⟨a1,a2⟩; rw [same,a1] at a2; exact Bool.noConfusion a2
      rw [if_pos same] at py
      subst e0
      exact .refl ⟨by unfold At at py ⊢; omega,by simpa using hy,fun q _ _ _ => rfl⟩
    · have tt : ub = true ∧ tMk gs j = false := bool_gate same hu
      have e1 : E = 1 := by rw [← hE]; unfold tE; rw [if_pos tt]
      rw [if_neg same] at py
      subst e1
      have z : y.getReg .x0 = w 0 := rfl
      have py' : At (p+2) y := by unfold At at py ⊢; omega
      refine (straightR py' cE (push_ok (r := .x0) (m := 32+j) (by omega) hy.endPtr)).bind (b := 0) ?_
      rintro _ ⟨pz,rfl⟩
      have hz := push_state (m := 32+j) hy lim (by omega) (by omega) (by decide) z (by decide) (by decide)
      have pr : nodePrice (32+j+0) = 1088 := by unfold nodePrice; rw [if_pos (by omega)]
      rw [pr] at hz
      have pz' : At (p+2+3) (seq y (push .x0 (32+j))) := pz
      apply (straightR pz' (show covers (p+2+3) [.ADDI .x6 .x6 1] = true by simp [covers,oI]) (inc_ok _ _)).imp
      rintro _ ⟨pw,rfl⟩
      obtain ⟨hw,kw⟩ := inc6_state hz
      refine ⟨by unfold At at pw ⊢; simp at pw; omega,by simpa using hw,fun q a3 a21 a6 => ?_⟩
      rw [kw q a6,push_reg q a3 a21]
  rw [← Nat.add_assoc]
  refine gate.bind (b := 0) ?_
  rintro z ⟨pz,hz,rz⟩
  have z7 : z.getReg .x7 = w (bt (tMk gs j)) := (rz _ (by decide) (by decide) (by decide)).trans ((ry _).trans v7)
  have z8 : z.getReg .x8 = s.getReg .x8 := (rz _ (by decide) (by decide) (by decide)).trans ((ry _).trans v8)
  have c4' : covers (p+6) (cBlocks (6*j) (P93.Open.nC j)) = true := by
    rw [show p+6 = p+1+1+3+1 by omega]; exact c4
  have cb := cblocks_run (P93.Open.nC j) (c0 := 6*j) (t := tMk gs j) pz c4' hz lim (by omega) hn2 z7
    (fun c a1 a2 hc => tMk_cover gs a1 a2 hc)
  apply cb.imp
  rintro e ⟨pe,he,_,e8,eb⟩
  refine ⟨pe,he.cast (by unfold tF; rw [hE]; omega) rfl (by unfold tL; rfl) (by unfold tP; rw [hE]; omega)
    (by unfold tQ; rw [hE]; simp [List.append_assoc]),
    e8.trans z8,by unfold tF; rw [hE]; omega⟩

theorem tblocks_len (j0 m : Nat) : (tBlocks j0 m).length = sumR (fun j => 6 + 28*P93.Open.nC j) j0 m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [tBlocks,List.length_append,ih,tblock_len,sumR]

theorem tblocks_run (m : Nat) {s : MachineState} {gs : List Nat} {k f a l P p j0 : Nat} {ub : Bool} {L : List Nat}
    (pc : At p s) (cov : covers p (tBlocks j0 m) = true) (h : GQ M k gs f a l P L s)
    (lim : k ≤ 16777216) (size : f + 25*m ≤ 1000) (hj : j0 + m ≤ 22)
    (x8 : s.getReg .x8 = w (bt ub)) (hu : ∀ j, j0 ≤ j → j < j0+m → tMk gs j = true → ub = true) :
    SegR s (sumR (tCost gs ub) j0 m) 0 (fun v => At (p + sumR (fun j => 6 + 28*P93.Open.nC j) j0 m) v ∧
      GQ M k gs (f + sumR (tF gs ub) j0 m) (a + sumR (tE gs ub) j0 m) (l + sumR (tL gs) j0 m)
        (P + sumR (tP gs ub) j0 m) (L ++ lcat (tQ gs ub) j0 m) v ∧
      v.getReg .x8 = s.getReg .x8 ∧ sumR (tF gs ub) j0 m ≤ 25*m) := by
  induction m generalizing s f a l P p L with
  | zero => exact .refl ⟨pc,by simpa [sumR,lcat] using h,rfl,by simp [sumR]⟩
  | succ m ih =>
    rw [tBlocks,covers_append] at cov
    obtain ⟨c1,c2⟩ := cov
    rw [tblocks_len] at c2
    refine (ih pc c1 h (by omega) (by omega) x8 (fun j a1 a2 => hu j a1 (by omega))).bind (b := 0) ?_
    rintro v ⟨pv,hv,v8,vb⟩
    apply (tblock_run (ub := ub) pv c2 hv lim (by omega) (by omega) (v8.trans x8)
      (hu (j0+m) (by omega) (by omega))).imp
    rintro u ⟨pu,hu',u8,ub'⟩
    refine ⟨by unfold At at pu ⊢; simp only [sumR]; omega,
      hu'.cast (by simp only [sumR]; omega) (by simp only [sumR]; omega) (by simp only [sumR]; omega)
        (by simp only [sumR]; omega) (by simp [lcat,List.append_assoc]),u8.trans v8,by simp only [sumR]; omega⟩

def uE (gs : List Nat) (u : Nat) : Nat := bt (!uMk gs u)
def uCost (gs : List Nat) (u : Nat) : Nat := 2 + 4*uE gs u + sumR (tCost gs (uMk gs u)) (5*u) (P93.Open.nT u)
def uF (gs : List Nat) (u : Nat) : Nat := uE gs u + sumR (tF gs (uMk gs u)) (5*u) (P93.Open.nT u)
def uA (gs : List Nat) (u : Nat) : Nat := uE gs u + sumR (tE gs (uMk gs u)) (5*u) (P93.Open.nT u)
def uL (gs : List Nat) (u : Nat) : Nat := sumR (tL gs) (5*u) (P93.Open.nT u)
def uP (gs : List Nat) (u : Nat) : Nat := 1088*uE gs u + sumR (tP gs (uMk gs u)) (5*u) (P93.Open.nT u)
def uQ (gs : List Nat) (u : Nat) : List Nat :=
  List.replicate (uE gs u) (16+u) ++ lcat (tQ gs (uMk gs u)) (5*u) (P93.Open.nT u)
def uLen (u : Nat) : Nat := 6 + sumR (fun j => 6 + 28*P93.Open.nC j) (5*u) (P93.Open.nT u)

theorem ublock_len (u : Nat) : (uBlock u).length = uLen u := by
  unfold uBlock uLen; rw [em_wide]; simp [tblocks_len,push,nT_eq]; omega

theorem ublock_run {s : MachineState} {gs : List Nat} {k f a l P p u : Nat} {L : List Nat}
    (pc : At p s) (cov : covers p (uBlock u) = true) (h : GQ M k gs f a l P L s)
    (lim : k ≤ 16777216) (size : f + 126 ≤ 1000) (hu : u < 5) :
    SegR s (uCost gs u) 0 (fun v => At (p + uLen u) v ∧
      GQ M k gs (f + uF gs u) (a + uA gs u) (l + uL gs u) (P + uP gs u) (L ++ uQ gs u) v ∧ uF gs u ≤ 126) := by
  have hn : P93.Open.nT u ≤ 5 := by unfold P93.Open.nT; omega
  have hn2 : 5*u + P93.Open.nT u ≤ 22 := by unfold P93.Open.nT; omega
  unfold uBlock at cov
  rw [em_wide,nT_eq] at cov
  simp only [List.cons_append,List.nil_append,List.append_assoc] at cov
  obtain ⟨oL,c1⟩ := covers_at cov
  obtain ⟨oB,c2⟩ := covers_at c1
  rw [covers_append] at c2
  obtain ⟨cE,c3⟩ := c2
  rw [show (push .x0 (16+u)).length = 3 from rfl] at c3
  obtain ⟨oI,c4⟩ := covers_at c3
  have bound := word_bound oL
  have hb : mb s (1024 + (16+u)) = lit (uMk gs u) := by rw [show 1024+(16+u) = 1040+u by omega]; exact h.tu.2 u hu
  obtain ⟨ok,v8,mem,keep⟩ := loadx8 (show 16+u < 1024 by omega) hb
  rw [show 1040+u = 1024+(16+u) by omega] at oL
  have s1 := straightR pc (show covers p [.LBU .x8 .x0 (BitVec.ofNat 12 (1024 + (16+u)))] = true by
    simp [covers,oL]) ok
  unfold uCost
  have bE : uE gs u ≤ 1 := by unfold uE; exact bt_le_one _
  generalize hE : uE gs u = E at bE
  rw [show 2 + 4*E + sumR (tCost gs (uMk gs u)) (5*u) (P93.Open.nT u) =
    1 + (1 + (3*E + E + sumR (tCost gs (uMk gs u)) (5*u) (P93.Open.nT u))) by omega]
  refine s1.bind (b := 0) ?_
  rintro _ ⟨p1,rfl⟩
  set v := seq s [.LBU .x8 .x0 (BitVec.ofNat 12 (1024 + (16+u)))]
  have hv : GQ M k gs f a l P L v := h.move mem (fun q _ _ _ _ _ _ a8 => keep q a8)
  have p1' : At (p+1) v := p1
  refine (bne_run (d := 5) p1' oB (by decide) (by omega)).bind (b := 0) ?_
  rintro y ⟨py,my,ry⟩
  have hy : GQ M k gs f a l P L y := hv.move my (fun q _ _ _ _ _ _ _ => ry q)
  have z0 : v.getReg .x0 = w (bt false) := rfl
  simp only [v8,z0,bt_w_eq] at py
  have gate : SegR y (3*E + E) 0 (fun z => At (p+6) z ∧ GQ M k gs (f+E) (a+E) l (P+1088*E) (L ++ List.replicate E (16+u)) z ∧
      ∀ q, q ≠ .x3 → q ≠ .x21 → q ≠ .x6 → z.getReg q = y.getReg q) := by
    cases mk : uMk gs u
    · have e1 : E = 1 := by rw [← hE]; unfold uE; rw [mk]; rfl
      rw [mk,if_pos rfl] at py
      subst e1
      have z : y.getReg .x0 = w 0 := rfl
      have py' : At (p+2) y := by unfold At at py ⊢; omega
      refine (straightR py' cE (push_ok (r := .x0) (m := 16+u) (by omega) hy.endPtr)).bind (b := 0) ?_
      rintro _ ⟨pz,rfl⟩
      have hz := push_state (m := 16+u) hy lim (by omega) (by omega) (by decide) z (by decide) (by decide)
      have pr : nodePrice (16+u+0) = 1088 := by unfold nodePrice; rw [if_pos (by omega)]
      rw [pr] at hz
      have pz' : At (p+2+3) (seq y (push .x0 (16+u))) := pz
      apply (straightR pz' (show covers (p+2+3) [.ADDI .x6 .x6 1] = true by simp [covers,oI]) (inc_ok _ _)).imp
      rintro _ ⟨pw,rfl⟩
      obtain ⟨hw,kw⟩ := inc6_state hz
      refine ⟨by unfold At at pw ⊢; simp at pw; omega,by simpa using hw,fun q a3 a21 a6 => ?_⟩
      rw [kw q a6,push_reg q a3 a21]
    · have e0 : E = 0 := by rw [← hE]; unfold uE; rw [mk]; rfl
      rw [mk,if_neg (by decide)] at py
      subst e0
      exact .refl ⟨by unfold At at py ⊢; omega,by simpa using hy,fun q _ _ _ => rfl⟩
  refine gate.bind (b := 0) ?_
  rintro z ⟨pz,hz,rz⟩
  have z8 : z.getReg .x8 = w (bt (uMk gs u)) := (rz _ (by decide) (by decide) (by decide)).trans ((ry _).trans v8)
  have c4' : covers (p+6) (tBlocks (5*u) (P93.Open.nT u)) = true := by
    rw [show p+6 = p+1+1+3+1 by omega]; exact c4
  have tb := tblocks_run (P93.Open.nT u) (j0 := 5*u) (ub := uMk gs u) pz c4' hz lim (by omega) hn2 z8
    (fun j a1 a2 hc => uMk_cover gs a1 a2 hc)
  apply tb.imp
  rintro e ⟨pe,he,_,eb⟩
  refine ⟨by unfold uLen; unfold At at pe ⊢; omega,
    he.cast (by unfold uF; rw [hE]; omega) (by unfold uA; rw [hE]; omega) (by unfold uL; rfl)
      (by unfold uP; rw [hE]; omega) (by unfold uQ; rw [hE]; simp [List.append_assoc]),by unfold uF; rw [hE]; omega⟩

theorem ublocks_len (m : Nat) : (uBlocks m).length = sumR uLen 0 m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [uBlocks,List.length_append,ih,ublock_len,sumR,Nat.zero_add]

theorem ublocks_run (m : Nat) {s : MachineState} {gs : List Nat} {k f a l P p : Nat} {L : List Nat}
    (pc : At p s) (cov : covers p (uBlocks m) = true) (h : GQ M k gs f a l P L s)
    (lim : k ≤ 16777216) (size : f + 126*m ≤ 1000) (hm : m ≤ 5) :
    SegR s (sumR (uCost gs) 0 m) 0 (fun v => At (p + sumR uLen 0 m) v ∧
      GQ M k gs (f + sumR (uF gs) 0 m) (a + sumR (uA gs) 0 m) (l + sumR (uL gs) 0 m) (P + sumR (uP gs) 0 m)
        (L ++ lcat (uQ gs) 0 m) v ∧
      sumR (uF gs) 0 m ≤ 126*m) := by
  induction m generalizing s f a l P p L with
  | zero => exact .refl ⟨pc,by simpa [sumR,lcat] using h,by simp [sumR]⟩
  | succ m ih =>
    rw [uBlocks,covers_append] at cov
    obtain ⟨c1,c2⟩ := cov
    rw [ublocks_len] at c2
    refine (ih pc c1 h (by omega) (by omega)).bind (b := 0) ?_
    rintro v ⟨pv,hv,vb⟩
    have c2' : covers (p + sumR uLen 0 m) (uBlock (0+m)) = true := by rw [Nat.zero_add]; exact c2
    apply (ublock_run pv c2' hv lim (by omega) (by omega)).imp
    rintro u ⟨pu,hu',ub'⟩
    refine ⟨by unfold At at pu ⊢; simp only [sumR]; omega,
      hu'.cast (by simp only [sumR]; omega) (by simp only [sumR]; omega) (by simp only [sumR]; omega)
        (by simp only [sumR]; omega) (by simp [lcat,List.append_assoc]),by simp only [sumR]; omega⟩

end C19B.Op
