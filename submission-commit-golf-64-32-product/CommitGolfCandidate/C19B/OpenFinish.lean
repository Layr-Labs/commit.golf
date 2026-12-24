import CommitGolfCandidate.C19B.OpenFront

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Each frontier element costs at most `19` cycles plus the amortized carry: four to
load and advance, the threshold branch, the 12-instruction unmasked internal field
or the 13-instruction masked leaf field (whose stored top bits may carry a commit
tag), and the closing BNE. The 13-instruction leaf field is 39 bits wide and the 46-bit
internal field takes 12 instructions, so in units of 1/64 cycle an element is charged at most
`64*19+5*39 = 1411` (leaf); the internal element costs `64*18+5*46 = 1382`. -/

def EdgeAt (i r a b u len bits : Nat) (v : MachineState) : Prop :=
  EdgeK i r (a+24) (b+8*((u+bits)/64)) ((u+bits)%64) len v

/-- The threshold branch and the field: the leaf branch ends at 4891, the internal one at 4913. -/
theorem routeK {s : MachineState} {i r a b u len y : Nat} (pc : At 4872 s)
    (h : EdgeK i r a b u len s) (src : s.getReg .x27 = bv y) (yw : Readable y)
    (hu : u < 64) (aw : Window a) (bw : Window b) :
    ∃ bits p c, bits ≤ 47 ∧ c ≤ 15 ∧ 64*c+5*bits ≤ 1027 ∧ (p = 4891 ∨ p = 4913) ∧
      Seg s (1+(c+5*((u+bits)/64))) 0 (fun v => At p v ∧ EdgeAt i r a b u len bits v) := by
  have fin : ∀ {p q : Nat} {bits : Nat} {t : MachineState}, At p t → EdgeK i r a b u len t →
      t.getReg .x27 = bv y → covers p (fieldNI bits .x16) = true → p+17 ≤ 4937 → bits < 64 → q = p+17 →
      Seg t (12+5*((u+bits)/64)) 0 (fun v => At q v ∧ EdgeAt i r a b u len bits v) := by
    intro p q bits t pt ht yt cov bd sm hq
    subst hq
    apply (field_stepNI .x16 pt cov bd hu sm ht.k64 ht.edge.cursor yt aw bw yw).imp
    rintro v ⟨pv,sv,cv⟩
    exact ⟨pv,⟨⟨cv,sv.x9.trans ht.edge.td,sv.x20.trans ht.edge.start,sv.x21.trans ht.edge.last,
      sv.x25.trans ht.edge.report⟩,sv.x11.trans ht.k64,sv.x12.trans ht.k256,
      sv.x13.trans ht.k103,sv.x16.trans ht.k110⟩⟩
  have finK : ∀ {p q : Nat} {bits : Nat} {t : MachineState}, At p t → EdgeK i r a b u len t →
      t.getReg .x27 = bv y → covers p (fieldMI 0 bits .x13) = true → covers (p+17) bumpF = true →
      p+18 ≤ 4937 → bits < 64 → q = p+18 →
      Seg t (13+5*((u+bits)/64)) 0 (fun v => At q v ∧ EdgeAt i r a b u len bits v) := by
    intro p q bits t pt ht yt cov covB bd sm hq
    subst hq
    rw [show 13+5*((u+bits)/64) = (12+5*((u+bits)/64))+1 by omega]
    refine (field_stepMI .x13 pt cov (by omega) hu sm ht.k64 ht.edge.cursor yt aw (by decide) (by decide)
      bw yw).bind (a := 1) (b := 0) ?_
    rintro v ⟨pv,sv,cv⟩
    have ok : linearOK v bumpF := by
      simp only [bumpF,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        instructionCycles,↓reduceIte,pcSet]; simp
    apply (straight pv covB ok).imp
    rintro _ ⟨pw,rfl⟩
    have fx : v.getReg .x15 + signExtend12 24 = bv (a+24) := by
      rw [cv.fast]; exact BitVec.ofNat_add_ofNat a 24
    exact ⟨pw,⟨⟨⟨fx,cv.slow,cv.used⟩,sv.x9.trans ht.edge.td,sv.x20.trans ht.edge.start,
      sv.x21.trans ht.edge.last,sv.x25.trans ht.edge.report⟩,sv.x11.trans ht.k64,sv.x12.trans ht.k256,
      sv.x13.trans ht.k103,sv.x16.trans ht.k110⟩⟩
  have hp : ∀ w : Word, EdgeK i r a b u len (s.setPC w) := fun w => h.pc w
  by_cases lt : (s.getReg .x26).ult (s.getReg .x12) = true
  · let n := s.setPC (s.pc+signExtend13 96)
    have branch : Seg s 1 0 (fun v => v=n) := ord (i := .BLTU .x26 .x12 96) pc rfl (by simp)
      (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,↓reduceIte,n])
      rfl (by decide) rfl
    have pn : At 4896 n := pc_branch pc (signExtend13 96) rfl rfl
    refine ⟨47,4913,12,le_rfl,by decide,by decide,Or.inr rfl,branch.bind (a := 12+5*((u+47)/64)) (b := 0) ?_⟩
    rintro _ rfl
    exact fin pn (hp _) src internalN (by decide) (by decide) rfl
  · let n := s.setPC (s.pc+4)
    have branch : Seg s 1 0 (fun v => v=n) := ord (i := .BLTU .x26 .x12 96) pc rfl (by simp)
      (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,
        Bool.false_eq_true,↓reduceIte,n]) rfl (by decide) rfl
    have pn : At 4873 n := pc_next pc (by decide)
    refine ⟨39,4891,13,by decide,by decide,by decide,Or.inl rfl,branch.bind (a := 13+5*((u+39)/64)) (b := 0) ?_⟩
    rintro _ rfl
    exact finK pn (hp _) src leafK leafBump (by decide) (by decide) rfl

/-- The closing BNE at 4891 (leaf) or 4913 (internal): back to 4868 while elements remain. -/
theorem closeK {s : MachineState} {i r a b u len p : Nat} (pc : At p s) (hp : p = 4891 ∨ p = 4913)
    (h : EdgeK i (r+1) a b u len s) (lim : i+2*(r+1) ≤ 8704) :
    Seg s 1 0 (fun v => At 4868 v ∧ EdgeK i (r+1) a b u len v) := by
  have ne : s.getReg .x20 ≠ s.getReg .x21 := by
    rw [h.edge.start,h.edge.last]
    intro e; have g := congrArg BitVec.toNat e
    simp only [bv,BitVec.toNat_ofNat,two_pow_64] at g; omega
  have nb : (s.getReg .x20 != s.getReg .x21) = true := by simpa using ne
  rcases hp with rfl | rfl
  · let n := s.setPC (s.pc+signExtend13 8100)
    apply ord (i := .BNE .x20 .x21 8100) pc rfl (by simp) (t := n)
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,↓reduceIte,n]) rfl
      (by decide)
    exact ⟨pc_branch pc (signExtend13 8100) rfl (by decide +kernel),h.pc _⟩
  · let n := s.setPC (s.pc+signExtend13 8012)
    apply ord (i := .BNE .x20 .x21 8012) pc rfl (by simp) (t := n)
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,↓reduceIte,n]) rfl
      (by decide)
    exact ⟨pc_branch pc (signExtend13 8012) rfl (by decide +kernel),h.pc _⟩

/-- The last element: the BNE falls through, the leaf branch jumps to the flush. -/
theorem lastK {s : MachineState} {i a b u len p : Nat} (pc : At p s) (hp : p = 4891 ∨ p = 4913)
    (h : EdgeK i 0 a b u len s) (win : Window b) : Budget s 448 0 len := by
  have eq : s.getReg .x20 = s.getReg .x21 := h.edge.start.trans h.edge.last.symm
  have nb : (s.getReg .x20 != s.getReg .x21) = false := by simp [eq]
  let n := s.setPC (s.pc+4)
  have hn : Edge i 0 a b u len n := h.edge.pc _
  rcases hp with rfl | rfl
  · have br : Seg s 1 0 (fun v => v=n) := ord (i := .BNE .x20 .x21 8100) pc rfl (by simp) (t := n)
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,
        Bool.false_eq_true,↓reduceIte,n]) rfl (by decide) rfl
    have pn : At 4892 n := pc_next pc (by decide)
    refine (before br (cost := 64*1+320) (calls := 0) ?_).weaken (by omega)
    rintro _ rfl
    refine before (jump0 (q := 4914) (off := 88) pn rfl rfl) (calls := 0) (cost := 320) ?_
    rintro _ ⟨pv,rfl⟩
    exact flush_run pv hn.report hn.cursor.slow win
  · have br : Seg s 1 0 (fun v => v=n) := ord (i := .BNE .x20 .x21 8012) pc rfl (by simp) (t := n)
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,
        Bool.false_eq_true,↓reduceIte,n]) rfl (by decide) rfl
    have pn : At 4914 n := pc_next pc (by decide)
    refine (before br (cost := 320) (calls := 0) ?_).weaken (by omega)
    rintro _ rfl
    exact flush_run pn hn.report hn.cursor.slow win

theorem front_runK {r i a b u len : Nat} {s : MachineState} (pc : At 4868 s)
    (h : EdgeK i (r+1) a b u len s) (even : i%2=0) (lim : i+2*(r+1) ≤ 8704)
    (hu : u < 64) (aw : Window a) (bw : Window b)
    (ar : a+24*(r+1)+40 ≤ 68719476736) (br : b+8*(r+1)+40 ≤ 68719476736) :
    Budget s (384+1411*(r+1)+5*u) 0 len := by
  induction r generalizing i a b u s with
  | zero =>
    refine (before (locateK pc h even lim) (calls := 0) (cost := 384+1411+5*u-64*4) ?_).weaken (by omega)
    rintro n ⟨pn,hn,y,src,yw⟩
    obtain ⟨bits,p,c,sm,hc,hq,hp,seg⟩ := routeK pn hn src yw hu aw bw
    have carry : (u+bits)/64 ≤ 1 := by omega
    have ba := bw.1; have bb := bw.2.2
    refine (before seg (calls := 0) (cost := 448) ?_).weaken (by omega)
    rintro t ⟨pt,ht⟩
    exact lastK pt hp ht (by unfold Window; exact ⟨by omega,by omega,by omega⟩)
  | succ r ih =>
    refine (before (locateK pc h even lim) (calls := 0) (cost := 384+1411*(r+2)+5*u-64*4) ?_).weaken
      (by omega)
    rintro n ⟨pn,hn,y,src,yw⟩
    obtain ⟨bits,p,c,sm,hc,hq,hp,seg⟩ := routeK pn hn src yw hu aw bw
    have carry : (u+bits)/64 ≤ 1 := by omega
    have aa := aw.1; have ab := aw.2.2; have ba := bw.1; have bb := bw.2.2
    refine (before seg (calls := 0) (cost := 64+(384+1411*(r+1)+5*((u+bits)%64))) ?_).weaken (by omega)
    rintro t ⟨pt,ht⟩
    refine before (closeK pt hp ht (by omega)) (calls := 0) (cost := 384+1411*(r+1)+5*((u+bits)%64)) ?_
    rintro v ⟨pv,hv⟩
    exact ih pv hv (by omega) (by omega) (by omega)
      (by unfold Window; exact ⟨by omega,by omega,by omega⟩)
      (by unfold Window; exact ⟨by omega,by omega,by omega⟩) (by omega) (by omega)

theorem front_run {r i a b u len : Nat} {s : MachineState} (pc : At 4863 s)
    (h : Edge i r a b u len s) (even : i%2=0) (lim : i+2*r ≤ 8704)
    (hu : u < 64) (aw : Window a) (bw : Window b)
    (ar : a+24*r+40 ≤ 68719476736) (br : b+8*r+40 ≤ 68719476736) :
    Budget s (allowance r u) 0 len := by
  cases r with
  | zero => exact front_empty pc h bw
  | succ r =>
    refine (before (enter pc h lim) (calls := 0) (cost := 384+1411*(r+1)+5*u) ?_).weaken
      (by unfold allowance; omega)
    rintro n ⟨pn,hn⟩
    exact front_runK pn hn even lim hu aw bw ar br

end C19B.Op
