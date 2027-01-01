import CommitGolfCandidate.C19B.OpenFront

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! P93 frontier writer (opening words 4863..4932). The queued node id `y` selects one of three
fields: `y ≥ 256` the masked 38-bit leaf field (4873..4891, as in R1), `128 ≤ y < 256` the stub at
4919 (`addi x4,x0,128; bltu x26,x4; jal 4896`) followed by the internal 46-bit field (4896..4913),
and `y < 128` the stub followed by the 256-bit field of four aligned words (4922..4931).
With the load (4 cycles) and the closing branch (1), an element costs 19, 21 or 17 cycles plus 5 per
carried section-B word; in units of 1/64 cycle the prices are 1406, 1574 and 1088 (`nodePrice`).
Because the price depends on the stored id, the loop keeps the queue (below `2^35`) unchanged:
every store of the writer goes to the proof area (`LowKeep`). -/

def nodePrice (y : Nat) : Nat := if y < 128 then 1088 else if y < 256 then 1574 else 1406

/-- The queued id at byte address `i`. -/
def hw (s : MachineState) (i : Nat) : Nat := (s.getHalfword (bv i)).toNat

/-- The price of the `r` queued ids from byte address `i`. -/
def qprice (s : MachineState) : Nat → Nat → Nat
  | _, 0 => 0
  | i, r+1 => nodePrice (hw s i) + qprice s (i+2) r

/-- Memory below the proof area is unchanged. -/
def LowKeep (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 34359738368 → t.mem a = s.mem a

theorem LowKeep.refl (s : MachineState) : LowKeep s s := fun _ _ => rfl
theorem LowKeep.trans {s t v : MachineState} (a : LowKeep s t) (b : LowKeep t v) : LowKeep s v :=
  fun x h => (b x h).trans (a x h)
theorem LowKeep.ofMem {s t : MachineState} (e : t.mem = s.mem) : LowKeep s t :=
  fun x _ => by rw [e]

theorem hw_keep {s t : MachineState} (h : LowKeep s t) {i : Nat} (hi : i < 34359738368) :
    hw t i = hw s i := by
  unfold hw MachineState.getHalfword MachineState.getMem
  rw [h _ (by rw [align_ofNat (by omega),BitVec.toNat_ofNat,two_pow_64]; omega)]

theorem qprice_keep {s t : MachineState} (h : LowKeep s t) (r : Nat) :
    ∀ i, i+2*r ≤ 8704 → qprice t i r = qprice s i r := by
  induction r with
  | zero => intro i _; rfl
  | succ r ih =>
    intro i hi
    simp only [qprice]
    rw [hw_keep h (by omega),ih (i+2) (by omega)]

/-! ### Low frames of the two R1 field writers and of the 256-bit writer -/

theorem lowMI {s : MachineState} {a d : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window (a+d)) (ds : d+24 < 2048) : LowKeep s (seq s (writeFirstMI d r)) := by
  intro p u
  have ne0 : p ≠ s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d) :=
    fastNe (k := 0) h aw ds (by decide) u
  have ne8 := fastNe (k := 8) h aw ds (by decide) u
  have ne16 := fastNe (k := 16) h aw ds (by decide) u
  simp (disch := decide) only [seq,writeFirstMI,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem lowNI {s : MachineState} {a : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window a) : LowKeep s (seq s (writeFirstNI r)) := by
  obtain ⟨lo,ha,al⟩ := aw
  intro p u
  have ne0 : p ≠ s.getReg .x15 + signExtend12 0 := by
    rw [h,show signExtend12 0 = bv 0 by rfl]
    intro eq; unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
    rw [eq,BitVec.toNat_ofNat,two_pow_64] at u; omega
  have ne8 : p ≠ s.getReg .x15 + signExtend12 8 := by
    rw [h,show signExtend12 8 = bv 8 by rfl]
    intro eq; unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
    rw [eq,BitVec.toNat_ofNat,two_pow_64] at u; omega
  have ne16 : p ≠ s.getReg .x15 + signExtend12 16 := by
    rw [h,show signExtend12 16 = bv 16 by rfl]
    intro eq; unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
    rw [eq,BitVec.toNat_ofNat,two_pow_64] at u; omega
  simp (disch := decide) only [seq,writeFirstNI,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem lowSpill {s : MachineState} {b : Nat} (c : Reg) (sl : s.getReg .x22 = bv b) (bw : Window b) :
    LowKeep s (seq s (spillI c)) := by
  obtain ⟨lo,hi,_⟩ := bw
  intro p u
  have ne : p ≠ s.getReg .x22 + signExtend12 0 := by
    rw [sl,show signExtend12 0 = bv 0 by rfl]
    intro eq; unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
    rw [eq,BitVec.toNat_ofNat,two_pow_64] at u; omega
  simp (disch := decide) only [seq,spillI,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne]

/-- The comparison and the optional spill, with the low frame. -/
theorem tail_stepI_low {p a b x : Nat} {s : MachineState} (c : Reg)
    (pc : At p s) (cov : covers p (tailI c) = true) (bd : p+6 ≤ 4937)
    (hx : x < 128) (cur : Cursor a b x s) (k64 : s.getReg .x11 = 64) (bw : Window b) :
    Seg s (1+5*(x/64)) 0 (fun v => At (p+6) v ∧ Stable s v ∧ LowKeep s v ∧
      Cursor a (b+8*(x/64)) (x%64) v) := by
  obtain ⟨br,code⟩ := covers_at cov
  have iff' : (s.getReg .x23).ult (s.getReg .x11) = true ↔ x < 64 := by
    rw [BitVec.ult_iff_toNat_lt,cur.used,k64]
    change x%18446744073709551616 < 64 ↔ _
    omega
  have mid (w : Word) : Stable s (s.setPC w) := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  by_cases lt : x < 64
  · rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
    let n := s.setPC (s.pc+signExtend13 24)
    have hp : At (p+6) n := by
      change (s.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,pc,show (signExtend13 24).toNat=24 by decide,two_pow_64]; omega
    apply ord pc br (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide)
    exact ⟨hp,mid _,LowKeep.refl _,⟨cur.fast,cur.slow,cur.used⟩⟩
  · rw [show x/64=1 by omega,show x%64=x-64 by omega]
    let n := s.setPC (s.pc+4)
    have step : Seg s 1 0 (fun v => v=n) :=
      ord pc br (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide) rfl
    have hp : At (p+1) n := pc_next pc (by omega)
    refine step.bind (a := 5) (b := 0) ?_
    rintro _ rfl
    have cn : Cursor a b x n := ⟨cur.fast,cur.slow,cur.used⟩
    -- rerun the spill with its exact final state to obtain the low frame
    obtain ⟨lo,hi,al⟩ := bw
    have ok := offset8 (i := 0) (x := 0) cn.slow rfl (by omega) al (by decide)
    have valid : linearOK n (spillI c) := by
      simp (disch := decide) only [spillI,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
        MachineState.getReg_setReg_eq,getReg_setMem,ok,↓reduceIte]
      simp
    apply (straight hp code valid).imp
    rintro _ ⟨hq,rfl⟩
    have lk : LowKeep n (seq n (spillI c)) := lowSpill c cn.slow ⟨lo,hi,al⟩
    have sub : (seq n (spillI c)).getReg .x23 = bv (x-64) := by
      simp (disch := decide) only [seq,spillI,List.foldl_cons,List.foldl_nil,execInstrBr,
        MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
      change n.getReg .x23 + signExtend12 4032 = _
      rw [cn.used]
      conv_lhs => rw [show x=x-64+64 by omega]
      unfold bv
      rw [← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
        show BitVec.ofNat 64 64 + signExtend12 4032 = 0#64 by rfl,BitVec.add_zero]
    have add : (seq n (spillI c)).getReg .x22 = bv (b+8) := by
      simp (disch := decide) only [seq,spillI,List.foldl_cons,List.foldl_nil,execInstrBr,
        MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
      change n.getReg .x22 + signExtend12 8 = _
      rw [cn.slow]; exact BitVec.ofNat_add_ofNat b 8
    have fa : (seq n (spillI c)).getReg .x15 = bv a := by
      simp (disch := decide) only [seq,spillI,List.foldl_cons,List.foldl_nil,execInstrBr,
        MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
      exact cn.fast
    have stab : Stable n (seq n (spillI c)) := by
      have pr : Protect n (n.setMem (n.getReg .x22 + signExtend12 0) (n.getReg .x24)) :=
        store8 (x := 0) cn.slow rfl (by omega) (by omega) _
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (disch := decide) only [seq,spillI,List.foldl_cons,List.foldl_nil,execInstrBr,Hi,
          MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
      intro q l u
      simp only [memPC,memReg]
      exact pr q l u
    have e5 : (spillI c).length = 5 := rfl
    rw [e5,show p+1+5 = p+6 by omega] at hq
    exact ⟨hq,(mid _).trans stab,lk,⟨fa,add,sub⟩⟩

theorem field_stepMI_low {p a d b u y r : Nat} {s : MachineState} (c : Reg)
    (pc : At p s) (cov : covers p (fieldMI d r c) = true) (bd : p+17 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (cu : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window b)
    (yw : Readable y) :
    Seg s (12+5*((u+r)/64)) 0 (fun v => At (p+17) v ∧ Stable s v ∧ LowKeep s v ∧
      Cursor a (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldMI,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  have first : Seg s 11 0 (fun v => At (p+11) v ∧ Stable s v ∧ LowKeep s v ∧ Cursor a b (u+r) v) := by
    apply (straight pc cov.1 (firstMI_ok r cu.fast hy aw dal ds yw)).imp
    rintro _ ⟨pt,rfl⟩
    have used : s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
      rw [cu.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
    exact ⟨pt,⟨frameMI r cu.fast aw ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      lowMI r cu.fast aw ds,⟨cu.fast,cu.slow,used⟩⟩
  refine first.bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,low,cur⟩
  apply (tail_stepI_low c ht cov.2 (by omega) (by omega) cur (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,lv,cv⟩
  exact ⟨pv,keep.trans sv,low.trans lv,cv⟩

theorem field_stepNI_low {p a b u y r : Nat} {s : MachineState} (c : Reg)
    (pc : At p s) (cov : covers p (fieldNI r c) = true) (bd : p+17 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (cu : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) :
    Seg s (12+5*((u+r)/64)) 0 (fun v => At (p+17) v ∧ Stable s v ∧ LowKeep s v ∧
      Cursor (a+24) (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldNI,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  have first : Seg s 11 0 (fun v => At (p+11) v ∧ Stable s v ∧ LowKeep s v ∧ Cursor (a+24) b (u+r) v) := by
    apply (straight pc cov.1 (firstNI_ok r cu.fast hy aw yw)).imp
    rintro _ ⟨pt,rfl⟩
    have used : s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
      rw [cu.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
    have fx : s.getReg .x15 + signExtend12 24 = bv (a+24) := by
      rw [cu.fast]; exact BitVec.ofNat_add_ofNat a 24
    exact ⟨pt,⟨frameNI r cu.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      lowNI r cu.fast aw,⟨fx,cu.slow,used⟩⟩
  refine first.bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,low,cur⟩
  apply (tail_stepI_low c ht cov.2 (by omega) (by omega) cur (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,lv,cv⟩
  exact ⟨pv,keep.trans sv,low.trans lv,cv⟩

/-- The 256-bit field: four aligned words copied from the trapdoor slot, no section-B bits. -/
def wide4 : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 0, .LD .x1 .x27 8, .SD .x15 .x1 8,
   .LD .x1 .x27 16, .SD .x15 .x1 16, .LD .x1 .x27 24, .SD .x15 .x1 24, .ADDI .x15 .x15 32]
theorem wide4_code : covers 4922 wide4 = true := by decide +kernel

theorem wide4_ok {s : MachineState} {a y : Nat} (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (yw : Readable y) : linearOK s wide4 := by
  obtain ⟨_,ha,al⟩ := aw
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 := offset8 (i := 0) (x := 0) h rfl (by omega) al (by decide)
  have w8 := offset8 (i := 8) (x := 8) h rfl (by omega) al (by decide)
  have w16 := offset8 (i := 16) (x := 16) h rfl (by omega) al (by decide)
  have w24 := offset8 (i := 24) (x := 24) h rfl (by omega) al (by decide)
  simp (disch := decide) only [wide4,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,w24,↓reduceIte]
  simp

theorem wide4_low {s : MachineState} {a : Nat} (h : s.getReg .x15 = bv a) (aw : Window a) :
    LowKeep s (seq s wide4) := by
  obtain ⟨lo,ha,al⟩ := aw
  intro p u
  have ne0 : p ≠ s.getReg .x15 + signExtend12 0 := by
    rw [h,show signExtend12 0 = bv 0 by rfl]
    intro eq; unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
    rw [eq,BitVec.toNat_ofNat,two_pow_64] at u; omega
  have ne8 : p ≠ s.getReg .x15 + signExtend12 8 := by
    rw [h,show signExtend12 8 = bv 8 by rfl]
    intro eq; unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
    rw [eq,BitVec.toNat_ofNat,two_pow_64] at u; omega
  have ne16 : p ≠ s.getReg .x15 + signExtend12 16 := by
    rw [h,show signExtend12 16 = bv 16 by rfl]
    intro eq; unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
    rw [eq,BitVec.toNat_ofNat,two_pow_64] at u; omega
  have ne24 : p ≠ s.getReg .x15 + signExtend12 24 := by
    rw [h,show signExtend12 24 = bv 24 by rfl]
    intro eq; unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
    rw [eq,BitVec.toNat_ofNat,two_pow_64] at u; omega
  simp (disch := decide) only [seq,wide4,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne24,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem wide4_regs {s : MachineState} (r : Reg) (h1 : r ≠ .x1) (h15 : r ≠ .x15) :
    (seq s wide4).getReg r = s.getReg r := by
  cases r <;> simp_all [seq,wide4,List.foldl_cons,List.foldl_nil,execInstrBr,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,getReg_setMem]

theorem wide4_fast {s : MachineState} {a : Nat} (h : s.getReg .x15 = bv a) :
    (seq s wide4).getReg .x15 = bv (a+32) := by
  simp (disch := decide) only [seq,wide4,List.foldl_cons,List.foldl_nil,execInstrBr,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  change s.getReg .x15 + signExtend12 32 = _
  rw [h]; exact BitVec.ofNat_add_ofNat a 32

/-! ### One element -/

/-- The load of an element, keeping the id itself. -/
theorem locate93 {s : MachineState} {i r a b u len : Nat} (pc : At 4868 s)
    (h : EdgeK i (r+1) a b u len s) (even : i%2=0) (lim : i+2*(r+1) ≤ 8704) :
    Seg s 4 0 (fun v => At 4872 v ∧ EdgeK (i+2) r a b u len v ∧ v.mem = s.mem ∧
      (v.getReg .x26).toNat = hw s i ∧ v.getReg .x27 = bv (4311744512+32*hw s i)) := by
  have ok : accessValid (s.getReg .x20 + signExtend12 0) 2 = true := by
    rw [show s.getReg .x20 = bv i from h.edge.start,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
    simp [accessValid,rangeValid,bv,MEMORY_BYTES,BitVec.toNat_ofNat];omega
  have valid : linearOK s frLoadK := by
    simp only [frLoadK,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ok,
      pcSet,instructionCycles,↓reduceIte]; simp
  apply (straight pc frLoadK_code valid).imp
  rintro _ ⟨p,rfl⟩
  have addr : s.getReg .x20 + signExtend12 0 = bv i := by
    rw [h.edge.start,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
  let x := (s.getHalfword (s.getReg .x20+signExtend12 0)).zeroExtend 64
  have xv : x.toNat = hw s i := by
    unfold x hw; rw [BitVec.toNat_setWidth_of_le (by decide),addr]
  have e := h.edge
  refine ⟨p,⟨⟨⟨e.cursor.fast,e.cursor.slow,e.cursor.used⟩,e.td,?_,?_,e.report⟩,h.k64,h.k256,h.k103,h.k110⟩,
      ?_,xv,?_⟩
  · change s.getReg .x20 + signExtend12 2 = _
    rw [e.start]; exact BitVec.ofNat_add_ofNat _ _
  · change s.getReg .x21 = _
    rw [e.last,show i+2+2*r = i+2*(r+1) by omega]
  · simp only [seq,frLoadK,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg]
  · change s.getReg .x9 + (x <<< (5 : Nat)) = _
    rw [show s.getReg .x9 = bv 4311744512 from e.td,shift5,xv]
    exact BitVec.ofNat_add_ofNat _ _

/-- The state after an element's field: fast cursor advanced by `da`, carried bits `bits`. -/
def EdgeAt93 (i r a b u len bits da : Nat) (v : MachineState) : Prop :=
  EdgeK i r (a+da) (b+8*((u+bits)/64)) ((u+bits)%64) len v

theorem hw_lt (s : MachineState) (i : Nat) : hw s i < 65536 := by
  unfold hw; exact BitVec.isLt _

/-- The field of one element, selected by its id `y`. The price identity ties the cycles to `nodePrice`. -/
theorem route93 {s : MachineState} {i r a b u len y : Nat} (pc : At 4872 s)
    (h : EdgeK i r a b u len s) (hy : (s.getReg .x26).toNat = y) (yl : y < 65536)
    (src : s.getReg .x27 = bv (4311744512+32*y))
    (hu : u < 64) (aw : Window a) (bw : Window b) :
    ∃ bits c p da, bits ≤ 46 ∧ da ≤ 32 ∧ da%8 = 0 ∧ 64*(c+5)+5*bits = nodePrice y ∧
      (p = 4891 ∨ p = 4913 ∨ p = 4931) ∧
      Seg s (c+5*((u+bits)/64)) 0 (fun v => At p v ∧ EdgeAt93 i r a b u len bits da v ∧ LowKeep s v) := by
  have yw : Readable (4311744512+32*y) := ⟨by omega,by omega⟩
  have e := h.edge
  by_cases big : y < 256
  · have lt : (s.getReg .x26).ult (s.getReg .x12) = true := by
      rw [BitVec.ult_iff_toNat_lt,hy,h.k256]; exact big
    let n := s.setPC (s.pc+signExtend13 188)
    have branch : Seg s 1 0 (fun v => v=n) := ord (i := .BLTU .x26 .x12 188) pc rfl (by simp)
      (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,↓reduceIte,n])
      rfl (by decide) rfl
    have pn : At 4919 n := pc_branch pc (signExtend13 188) rfl rfl
    let m := seq n [.ADDI .x4 .x0 128]
    have set4 : Seg n 1 0 (fun v => At 4920 v ∧ v = m) :=
      straight pn (show covers 4919 [.ADDI .x4 .x0 128] = true by decide +kernel)
        (by simp only [linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
          instructionCycles,↓reduceIte,pcSet]; simp)
    have m4 : m.getReg .x4 = 128#64 := by
      simp only [m,seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
        MachineState.getReg_setReg_eq (by decide : Reg.x4 ≠ .x0)]
      rfl
    have mr : ∀ r, r ≠ .x4 → m.getReg r = s.getReg r := by
      intro r hr
      simp only [m,n,seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    have mmem : m.mem = s.mem := by
      simp only [m,n,seq,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg]
    have pm : At 4920 m := by
      have e : m = (n.setReg .x4 (n.getReg .x0 + signExtend12 128)).setPC (n.pc+4) := rfl
      rw [e]; exact pc_next pn (by decide)
    have mk : EdgeK i r a b u len m :=
      ⟨⟨⟨(mr .x15 (by decide)).trans e.cursor.fast,(mr .x22 (by decide)).trans e.cursor.slow,
        (mr .x23 (by decide)).trans e.cursor.used⟩,(mr .x9 (by decide)).trans e.td,
        (mr .x20 (by decide)).trans e.start,(mr .x21 (by decide)).trans e.last,
        (mr .x25 (by decide)).trans e.report⟩,(mr .x11 (by decide)).trans h.k64,
        (mr .x12 (by decide)).trans h.k256,(mr .x13 (by decide)).trans h.k103,
        (mr .x16 (by decide)).trans h.k110⟩
    by_cases small : y < 128
    · -- 256-bit field
      have lt2 : (m.getReg .x26).ult (m.getReg .x4) = true := by
        rw [BitVec.ult_iff_toNat_lt,mr .x26 (by decide),hy,m4]; exact small
      let q := m.setPC (m.pc+signExtend13 8)
      have br2 : Seg m 1 0 (fun v => v=q) := ord (i := .BLTU .x26 .x4 8) pm rfl (by simp)
        (t := q) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt2,↓reduceIte,q])
        rfl (by decide) rfl
      have pq : At 4922 q := pc_branch pm (signExtend13 8) rfl rfl
      have qr : ∀ r, r ≠ .x4 → q.getReg r = s.getReg r := fun r hr => mr r hr
      have qf : q.getReg .x15 = bv a := (qr .x15 (by decide)).trans e.cursor.fast
      have qy : q.getReg .x27 = bv (4311744512+32*y) := (qr .x27 (by decide)).trans src
      refine ⟨0,12,4931,32,by omega,le_rfl,rfl,by unfold nodePrice; simp [small],Or.inr (Or.inr rfl),?_⟩
      rw [show 12+5*((u+0)/64) = 1+(1+(1+(9+0))) by omega]
      refine branch.bind (a := 1+(1+(9+0))) (b := 0) ?_; rintro _ rfl
      refine set4.bind (a := 1+(9+0)) (b := 0) ?_; rintro _ ⟨_,rfl⟩
      refine br2.bind (a := 9+0) (b := 0) ?_; rintro _ rfl
      apply ((straight pq wide4_code (wide4_ok qf qy aw yw)).bind (a := 0) (b := 0)
        (fun v hv => Seg.refl hv)).imp
      rintro _ ⟨pv,rfl⟩
      have keep : ∀ r, r ≠ .x1 → r ≠ .x15 → r ≠ .x4 → (seq q wide4).getReg r = s.getReg r := by
        intro r h1 h15 h4
        rw [wide4_regs r h1 h15]
        exact qr r h4
      refine ⟨pv,⟨⟨⟨wide4_fast qf,?_,?_⟩,(keep .x9 (by decide) (by decide) (by decide)).trans e.td,
        (keep .x20 (by decide) (by decide) (by decide)).trans e.start,
        (keep .x21 (by decide) (by decide) (by decide)).trans e.last,
        (keep .x25 (by decide) (by decide) (by decide)).trans e.report⟩,
        (keep .x11 (by decide) (by decide) (by decide)).trans h.k64,
        (keep .x12 (by decide) (by decide) (by decide)).trans h.k256,
        (keep .x13 (by decide) (by decide) (by decide)).trans h.k103,
        (keep .x16 (by decide) (by decide) (by decide)).trans h.k110⟩,
        (LowKeep.ofMem (show q.mem = s.mem from mmem)).trans (wide4_low qf aw)⟩
      · rw [keep .x22 (by decide) (by decide) (by decide),e.cursor.slow,show (u+0)/64 = 0 by omega]; rfl
      · rw [keep .x23 (by decide) (by decide) (by decide),e.cursor.used,show (u+0)%64 = u by omega]
    · -- internal 46-bit field
      have nlt2 : (m.getReg .x26).ult (m.getReg .x4) = false := by
        rw [Bool.eq_false_iff]; intro c
        rw [BitVec.ult_iff_toNat_lt,mr .x26 (by decide),hy,m4] at c
        exact small (by simpa using c)
      let q := m.setPC (m.pc+4)
      have br2 : Seg m 1 0 (fun v => v=q) := ord (i := .BLTU .x26 .x4 8) pm rfl (by simp)
        (t := q) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nlt2,
          Bool.false_eq_true,↓reduceIte,q]) rfl (by decide) rfl
      have pq : At 4921 q := pc_next pm (by decide)
      have qk : EdgeK i r a b u len q := mk.pc _
      refine ⟨46,16,4913,24,le_rfl,by decide,rfl,by unfold nodePrice; simp [small,big],Or.inr (Or.inl rfl),?_⟩
      rw [show 16+5*((u+46)/64) = 1+(1+(1+(1+(12+5*((u+46)/64))))) by omega]
      refine branch.bind (a := 1+(1+(1+(12+5*((u+46)/64))))) (b := 0) ?_; rintro _ rfl
      refine set4.bind (a := 1+(1+(12+5*((u+46)/64)))) (b := 0) ?_; rintro _ ⟨_,rfl⟩
      refine br2.bind (a := 1+(12+5*((u+46)/64))) (b := 0) ?_; rintro _ rfl
      refine (jump0 (q := 4896) (off := 2097052) pq rfl (by decide +kernel)).bind (a := 12+5*((u+46)/64)) (b := 0) ?_
      rintro t ⟨pt,rfl⟩
      have tk : EdgeK i r a b u len (q.setPC (q.pc + signExtend21 2097052)) := qk.pc _
      have ty : (q.setPC (q.pc + signExtend21 2097052)).getReg .x27 = bv (4311744512+32*y) := by
        rw [MachineState.getReg_setPC]
        exact (mr .x27 (by decide)).trans src
      apply (field_stepNI_low .x16 pt internalN (by decide) hu (by decide) tk.k64 tk.edge.cursor ty aw bw yw).imp
      rintro v ⟨pv,sv,lv,cv⟩
      exact ⟨pv,⟨⟨cv,sv.x9.trans tk.edge.td,sv.x20.trans tk.edge.start,sv.x21.trans tk.edge.last,
        sv.x25.trans tk.edge.report⟩,sv.x11.trans tk.k64,sv.x12.trans tk.k256,
        sv.x13.trans tk.k103,sv.x16.trans tk.k110⟩,(LowKeep.ofMem (show (q.setPC (q.pc + signExtend21 2097052)).mem = s.mem from mmem)).trans lv⟩
  · -- leaf field, as in R1
    have nlt : (s.getReg .x26).ult (s.getReg .x12) = false := by
      rw [Bool.eq_false_iff]; intro c
      rw [BitVec.ult_iff_toNat_lt,hy,h.k256] at c
      exact big (by simpa using c)
    let n := s.setPC (s.pc+4)
    have branch : Seg s 1 0 (fun v => v=n) := ord (i := .BLTU .x26 .x12 188) pc rfl (by simp)
      (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nlt,
        Bool.false_eq_true,↓reduceIte,n]) rfl (by decide) rfl
    have pn : At 4873 n := pc_next pc (by decide)
    have nk : EdgeK i r a b u len n := h.pc _
    refine ⟨38,14,4891,24,by decide,by decide,rfl,by unfold nodePrice; simp [big]; omega,Or.inl rfl,?_⟩
    rw [show 14+5*((u+38)/64) = 1+((12+5*((u+38)/64))+1) by omega]
    refine branch.bind (a := (12+5*((u+38)/64))+1) (b := 0) ?_; rintro _ rfl
    refine (field_stepMI_low .x13 pn leafK (by decide) hu (by decide) nk.k64 nk.edge.cursor src
      (by simpa using aw) (by decide) (by decide) bw yw).bind (a := 1) (b := 0) ?_
    rintro v ⟨pv,sv,lv,cv⟩
    have ok : linearOK v bumpF := by
      simp only [bumpF,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        instructionCycles,↓reduceIte,pcSet]; simp
    apply (straight pv leafBump ok).imp
    rintro _ ⟨pw,rfl⟩
    have fx : v.getReg .x15 + signExtend12 24 = bv (a+24) := by
      rw [cv.fast]; exact BitVec.ofNat_add_ofNat a 24
    refine ⟨pw,⟨⟨⟨fx,cv.slow,cv.used⟩,sv.x9.trans nk.edge.td,sv.x20.trans nk.edge.start,
      sv.x21.trans nk.edge.last,sv.x25.trans nk.edge.report⟩,sv.x11.trans nk.k64,sv.x12.trans nk.k256,
      sv.x13.trans nk.k103,sv.x16.trans nk.k110⟩,?_⟩
    have e2 : (seq v bumpF).mem = v.mem := by simp only [seq,bumpF,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg]
    exact (LowKeep.ofMem (show n.mem = s.mem from rfl)).trans (lv.trans (LowKeep.ofMem e2))

/-- The closing BNE at 4891 (leaf), 4913 (internal) or 4931 (256-bit): back to 4868 while elements remain. -/
theorem close93 {s : MachineState} {i r a b u len p : Nat} (pc : At p s)
    (hp : p = 4891 ∨ p = 4913 ∨ p = 4931)
    (h : EdgeK i (r+1) a b u len s) (lim : i+2*(r+1) ≤ 8704) :
    Seg s 1 0 (fun v => At 4868 v ∧ EdgeK i (r+1) a b u len v ∧ v.mem = s.mem) := by
  have ne : s.getReg .x20 ≠ s.getReg .x21 := by
    rw [h.edge.start,h.edge.last]
    intro e; have g := congrArg BitVec.toNat e
    simp only [bv,BitVec.toNat_ofNat,two_pow_64] at g; omega
  have nb : (s.getReg .x20 != s.getReg .x21) = true := by simpa using ne
  rcases hp with rfl | rfl | rfl
  · let n := s.setPC (s.pc+signExtend13 8100)
    apply ord (i := .BNE .x20 .x21 8100) pc rfl (by simp) (t := n)
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,↓reduceIte,n]) rfl
      (by decide)
    exact ⟨pc_branch pc (signExtend13 8100) rfl (by decide +kernel),h.pc _,memPC _ _⟩
  · let n := s.setPC (s.pc+signExtend13 8012)
    apply ord (i := .BNE .x20 .x21 8012) pc rfl (by simp) (t := n)
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,↓reduceIte,n]) rfl
      (by decide)
    exact ⟨pc_branch pc (signExtend13 8012) rfl (by decide +kernel),h.pc _,memPC _ _⟩
  · let n := s.setPC (s.pc+signExtend13 7940)
    apply ord (i := .BNE .x20 .x21 7940) pc rfl (by simp) (t := n)
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,↓reduceIte,n]) rfl
      (by decide)
    exact ⟨pc_branch pc (signExtend13 7940) rfl (by decide +kernel),h.pc _,memPC _ _⟩

/-- The last element: the BNE falls through; the leaf and 256-bit branches jump to the flush. -/
theorem last93 {s : MachineState} {i a b u len p : Nat} (pc : At p s)
    (hp : p = 4891 ∨ p = 4913 ∨ p = 4931)
    (h : EdgeK i 0 a b u len s) (win : Window b) : Budget s 448 0 len := by
  have eq : s.getReg .x20 = s.getReg .x21 := h.edge.start.trans h.edge.last.symm
  have nb : (s.getReg .x20 != s.getReg .x21) = false := by simp [eq]
  let n := s.setPC (s.pc+4)
  have hn : Edge i 0 a b u len n := h.edge.pc _
  rcases hp with rfl | rfl | rfl
  · have br : Seg s 1 0 (fun v => v=n) := ord (i := .BNE .x20 .x21 8100) pc rfl (by simp) (t := n)
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,
        Bool.false_eq_true,↓reduceIte,n]) rfl (by decide) rfl
    have pn : At 4892 n := pc_next pc (by decide)
    refine (before br (cost := 64*1+320) (calls := 0) ?_).weaken (by omega)
    rintro _ rfl
    refine before (jump0 (q := 4914) (off := 88) pn rfl rfl) (calls := 0) (cost := 320) ?_
    rintro _ ⟨pv,rfl⟩
    exact flush_run pv (hn.pc _).report (hn.pc _).cursor.slow win
  · have br : Seg s 1 0 (fun v => v=n) := ord (i := .BNE .x20 .x21 8012) pc rfl (by simp) (t := n)
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,
        Bool.false_eq_true,↓reduceIte,n]) rfl (by decide) rfl
    have pn : At 4914 n := pc_next pc (by decide)
    refine (before br (cost := 320) (calls := 0) ?_).weaken (by omega)
    rintro _ rfl
    exact flush_run pn hn.report hn.cursor.slow win
  · have br : Seg s 1 0 (fun v => v=n) := ord (i := .BNE .x20 .x21 7940) pc rfl (by simp) (t := n)
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,
        Bool.false_eq_true,↓reduceIte,n]) rfl (by decide) rfl
    have pn : At 4932 n := pc_next pc (by decide)
    refine (before br (cost := 64*1+320) (calls := 0) ?_).weaken (by omega)
    rintro _ rfl
    refine before (jump0 (q := 4914) (off := 2097080) pn rfl (by decide +kernel)) (calls := 0) (cost := 320) ?_
    rintro _ ⟨pv,rfl⟩
    exact flush_run pv (hn.pc _).report (hn.pc _).cursor.slow win

theorem nodePrice_le (y : Nat) : 1088 ≤ nodePrice y ∧ nodePrice y ≤ 1574 := by
  unfold nodePrice; split
  · omega
  · split <;> omega

theorem front_runK93 {r i a b u len : Nat} {s : MachineState} (pc : At 4868 s)
    (h : EdgeK i (r+1) a b u len s) (even : i%2=0) (lim : i+2*(r+1) ≤ 8704)
    (hu : u < 64) (aw : Window a) (bw : Window b)
    (ar : a+32*(r+1)+40 ≤ 68719476736) (br : b+8*(r+1)+40 ≤ 68719476736) :
    Budget s (384+qprice s i (r+1)+5*u) 0 len := by
  induction r generalizing i a b u s with
  | zero =>
    simp only [qprice]
    have np := nodePrice_le (hw s i)
    refine (before (locate93 pc h even lim) (calls := 0)
      (cost := 384+(nodePrice (hw s i)+0)+5*u-64*4) ?_).weaken (by omega)
    rintro n ⟨pn,hn,_,hy,src⟩
    obtain ⟨bits,c,p,da,sm,hda,dal,pr,hp,seg⟩ := route93 pn hn hy (hw_lt s i) src hu aw bw
    have carry : (u+bits)/64 ≤ 1 := by omega
    have ba := bw.1; have bb := bw.2.2
    refine (before seg (calls := 0) (cost := 448) ?_).weaken (by omega)
    rintro t ⟨pt,ht,_⟩
    exact last93 pt hp ht (by unfold Window; exact ⟨by omega,by omega,by omega⟩)
  | succ r ih =>
    rw [show qprice s i (r+1+1) = nodePrice (hw s i) + qprice s (i+2) (r+1) from rfl]
    have np := nodePrice_le (hw s i)
    refine (before (locate93 pc h even lim) (calls := 0)
      (cost := 384+(nodePrice (hw s i)+qprice s (i+2) (r+1))+5*u-64*4) ?_).weaken (by omega)
    rintro n ⟨pn,hn,mn,hy,src⟩
    obtain ⟨bits,c,p,da,sm,hda,dal,pr,hp,seg⟩ := route93 pn hn hy (hw_lt s i) src hu aw bw
    have carry : (u+bits)/64 ≤ 1 := by omega
    have aa := aw.1; have ab := aw.2.2; have ba := bw.1; have bb := bw.2.2
    refine (before seg (calls := 0) (cost := 64+(384+qprice s (i+2) (r+1)+5*((u+bits)%64))) ?_).weaken
      (by omega)
    rintro t ⟨pt,ht,lt⟩
    refine before (close93 pt hp ht (by omega)) (calls := 0)
      (cost := 384+qprice s (i+2) (r+1)+5*((u+bits)%64)) ?_
    rintro v ⟨pv,hv,mv⟩
    have lv : LowKeep s v :=
      (LowKeep.ofMem mn).trans (lt.trans (LowKeep.ofMem mv))
    have same := qprice_keep lv (r+1) (i+2) (by omega)
    have run := ih pv hv (by omega) (by omega) (by omega)
      (by unfold Window; exact ⟨by omega,by omega,by omega⟩)
      (by unfold Window; exact ⟨by omega,by omega,by omega⟩) (by omega) (by omega)
    rw [same] at run
    exact run

theorem enter93 {s : MachineState} {i r a b u len : Nat} (pc : At 4863 s)
    (h : Edge i (r+1) a b u len s) (lim : i+2*(r+1) ≤ 8704) :
    Seg s 5 0 (fun v => At 4868 v ∧ EdgeK i (r+1) a b u len v ∧ v.mem = s.mem) := by
  have ne : s.getReg .x20 ≠ s.getReg .x21 := by
    rw [h.start,h.last]
    intro e; have g := congrArg BitVec.toNat e
    simp only [bv,BitVec.toNat_ofNat,two_pow_64] at g; omega
  let t := s.setPC (s.pc+4)
  have branch : Seg s 1 0 (fun n => n=t) := ord (i := .BEQ .x20 .x21 204) pc rfl (by simp)
    (t := t) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,beq_iff_eq,
      ne,↓reduceIte,t]) rfl (by decide) rfl
  have pt : At 4864 t := pc_next pc (by decide)
  have valid : linearOK t frConst := by
    simp only [frConst,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      pcSet,instructionCycles,↓reduceIte]; simp
  refine branch.bind (a := 4) (b := 0) ?_
  rintro _ rfl
  apply (straight pt frConst_code valid).imp
  rintro _ ⟨p,rfl⟩
  refine ⟨p,⟨⟨⟨h.cursor.fast,h.cursor.slow,h.cursor.used⟩,h.td,h.start,h.last,h.report⟩,rfl,rfl,rfl,rfl⟩,?_⟩
  simp only [seq,frConst,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,t]

/-- The writer's allowance: entry (5 cycles), the flush and halt (5), one spare cycle for the final
jump, the prices of the queued ids and the amortized carry of the initial bit count. -/
def allowance93 (s : MachineState) (i r u : Nat) := 704+qprice s i r+5*u

theorem front_run93 {r i a b u len : Nat} {s : MachineState} (pc : At 4863 s)
    (h : Edge i r a b u len s) (even : i%2=0) (lim : i+2*r ≤ 8704)
    (hu : u < 64) (aw : Window a) (bw : Window b)
    (ar : a+32*r+40 ≤ 68719476736) (br : b+8*r+40 ≤ 68719476736) :
    Budget s (allowance93 s i r u) 0 len := by
  cases r with
  | zero =>
    exact (front_empty pc h bw).weaken (by unfold allowance allowance93 qprice; omega)
  | succ r =>
    refine (before (enter93 pc h lim) (calls := 0) (cost := 384+qprice s i (r+1)+5*u) ?_).weaken
      (by unfold allowance93; omega)
    rintro n ⟨pn,hn,mn⟩
    have q := front_runK93 pn hn even lim hu aw bw ar br
    rw [qprice_keep (LowKeep.ofMem mn) (r+1) i (by omega)] at q
    exact q

end C19B.Op
