import CommitGolfCandidate.C19B.OpenBody
import CommitGolfCandidate.C19B.OpenLength

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

open CommitGolf.C18
theorem Loaded.protected {k : Nat} {s t : MachineState} (src : Loaded s k)
    (lim : k ≤ 16777216) (pr : Protect s t) : Loaded t k := by
  intro j lt
  unfold MachineState.getMem
  rw [pr _ (by rw [BitVec.toNat_ofNat,two_pow_64]; omega)
    (by rw [BitVec.toNat_ofNat,two_pow_64]; omega)]
  exact src j lt

def moveNext : List Instr := [.ADDI .x15 .x15 392, .ADDI .x18 .x18 8]
theorem moveNext_code : covers 3425 moveNext = true := by decide +kernel

def chargeRecords (j n : Nat) := 832*n + 1 + 5*(575*(j+n)/64 - 575*j/64)

/-- Bounded-cycle segment used for records whose salt copy cost depends on index parity. -/
def SegLe (s : MachineState) (c q : Nat) (post : MachineState → Prop) : Prop :=
  ∀ enable f, c ≤ f → ∀ e ∈ support (execute im f s enable),
    ∃ n g z d, d ≤ c ∧ post n ∧ f ≤ g+d ∧ z ∈ support (execute im g n enable) ∧ e = z.charge d q

theorem SegLe.ofSeg {s : MachineState} {c d q : Nat} {P : MachineState → Prop}
    (le : d ≤ c) (h : Seg s d q P) : SegLe s c q P := by
  intro enable f hf e he
  obtain ⟨n,g,z,hn,hg,hz,rfl⟩ := h enable f (le.trans hf) e he
  exact ⟨n,g,z,d,le,hn,hg,hz,rfl⟩

theorem SegLe.bind {s : MachineState} {c q a b : Nat} {P Q : MachineState → Prop}
    (l : SegLe s c q P) (r : ∀ n, P n → SegLe n a b Q) : SegLe s (c+a) (q+b) Q := by
  intro enable f hf e he
  obtain ⟨n,g,z,d1,hd1,hn,hg,hz,rfl⟩ := l enable f (by omega) e he
  obtain ⟨m,g',z',d2,hd2,hm,hg',hz',rfl⟩ := r n hn enable g (by omega) z hz
  refine ⟨m,g',z',d1+d2,by omega,hm,by omega,hz',?_⟩
  simp [Execution.charge, Nat.add_assoc]

theorem record_step {s : MachineState} {k f l j : Nat} (body : RecordBody)
    (pc : At 2947 s) (live : Live k f l j s) (consts : Consts s) (lt : j < k) (lim : k ≤ 16777216) (cap : Caps f l) :
    SegLe s (831+5*((575*j%64+575)/64)) 59 (fun v => At 3427 v ∧ Live k f l (j+1) v ∧ Consts v) := by
  have readable : Readable (17179869184+8*j) := ⟨by omega,by omega⟩
  have src : (s.getMem (s.getReg .x18)).toNat < 16777216 := live.index.symm ▸ live.loaded j lt
  have hf := cap.count
  obtain ⟨d,hd,h⟩ := body pc ⟨live.fast,live.slow,live.bit⟩ live.tag live.trap live.pairs live.index
    readable src consts (by omega) ⟨by omega,by omega,by omega⟩
    (by unfold Space origin; exact ⟨by omega,by omega,by omega⟩)
  refine SegLe.ofSeg (d := d+2) (by omega) ?_
  refine h.bind (a := 2) (b := 0) ?_
  rintro t ⟨pt,r,c⟩
  have ok : linearOK t moveNext := by
    simp only [moveNext,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  apply (straight pt moveNext_code ok).imp
  rintro _ ⟨pn,rfl⟩
  refine ⟨pn,⟨(live.loaded.protected lim r.frame),r.x5.trans live.tag,r.x9.trans live.trap,
    ?_,?_,r.x20.trans live.begin,r.x21.trans live.endPtr,r.x25.trans live.len,r.x28.trans live.pairs,
    ?_,?_,?_⟩,by have c := consts.move r; exact ⟨c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2.1,c.2.2.2.2.2⟩⟩
  · exact r.x16.trans live.left
  · exact (congrArg (· + signExtend12 8) (r.x18.trans live.index)).trans (addr8 j)
  · rw [show 34359738368+392*(j+1)=34359738368+392*j+392 by omega]
    exact (congrArg (· + signExtend12 392) c.fast).trans (BitVec.ofNat_add_ofNat _ 392)
  · rw [show origin k f+8*(575*(j+1)/64) =
        origin k f+8*(575*j/64)+8*((575*j%64+575)/64) by omega]; exact c.slow
  · rw [show (575*(j+1))%64=(575*j%64+575)%64 by omega]; exact c.used

theorem LiveAt.pc {s : MachineState} {e k f l j : Nat} (h : LiveAt e k f l j s) (x : Word) :
    LiveAt e k f l j (s.setPC x) :=
  ⟨h.loaded,h.tag,h.trap,h.left,h.index,h.begin,h.endPtr,h.len,h.pairs,h.fast,h.slow,h.bit⟩

theorem rec_more {s : MachineState} {k f l j : Nat} (pc : At 3427 s) (h : Live k f l j s)
    (consts : Consts s) (lt : j < k) (lim : k ≤ 16777216) :
    Seg s 1 0 (fun t => At 2947 t ∧ Live k f l j t ∧ Consts t) := by
  apply ord (i := .BNE .x18 .x16 6272) (t := execInstrBr s (.BNE .x18 .x16 6272))
    pc rfl (by simp) rfl rfl (by decide)
  have ne : (s.getReg .x18 != s.getReg .x16) = true := by
    rw [h.left,h.index]
    simp only [bne_iff_ne,ne_eq]
    intro e; have he := congrArg BitVec.toNat e
    change (17179869184+8*j)%18446744073709551616 = (17179869184+8*k)%18446744073709551616 at he; omega
  simp only [execInstrBr,ne,↓reduceIte]
  exact ⟨pc_branch pc (signExtend13 6272) rfl (by decide +kernel),h.pc _,consts.pc _⟩

theorem rec_last {s : MachineState} {k f l : Nat} (pc : At 3427 s) (h : Live k f l k s) :
    Seg s 2 0 (fun t => At 4863 t ∧ Live k f l k t) := by
  have eq : (s.getReg .x18 != s.getReg .x16) = false := by
    rw [h.left,h.index]; simp
  let t := s.setPC (s.pc+4)
  have br : Seg s 1 0 (fun v => v = t) := ord (i := .BNE .x18 .x16 6272) pc rfl (by simp) (t := t)
    (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq,
      Bool.false_eq_true,↓reduceIte,t]) rfl (by decide) rfl
  have pt : At 3428 t := pc_next pc (by decide)
  refine br.bind (a := 1) (b := 0) ?_
  rintro _ rfl
  apply (jump0 (q := 4863) (off := 5740) pt rfl rfl).imp
  rintro _ ⟨p,rfl⟩
  exact ⟨p,(h.pc _).pc _⟩

/-- The lengths block ends at 4396. The batch size in `x16` becomes the end of the index buffer,
the path and salt-residue constants are set, the 24-byte key (trapdoor + 0x50000008) is copied once to
344..367 behind the counter word of the salt block at 336, and one jump enters the record loop at 2947. -/
def loopSetup : List Instr := [.SLLI .x16 .x16 3, .ADD .x16 .x16 .x18,
  .ADDI .x17 .x9 32, .LUI .x31 1, .ADDI .x14 .x0 4095, .ADDI .x31 .x31 4095, .SRLI .x14 .x14 16,
  .ADDI .x29 .x0 11, .LUI .x6 327680, .ADD .x6 .x9 .x6, .LUI .x30 4096, .ADDI .x7 .x0 26]
theorem loopSetup_code : covers 4396 loopSetup = true := by decide +kernel
def keyCopy : List Instr := [.LD .x1 .x6 8, .SD .x0 .x1 344, .LD .x1 .x6 16, .SD .x0 .x1 352,
  .LD .x1 .x6 24, .SD .x0 .x1 360]
theorem keyCopy_code : covers 4408 keyCopy = true := by decide +kernel

/-- The constants computed by `loopSetup`. -/
theorem loopSetup_consts {s : MachineState} (h : s.getReg .x9 = 8589934592) :
    Consts (seq s loopSetup) ∧ (seq s loopSetup).getReg .x6 = 9932111872#64 := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals
    simp (disch := decide) only [seq,loopSetup,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      show s.getReg .x0 = 0#64 from rfl,h]
    decide

theorem x0zero (t : MachineState) : t.getReg .x0 = 0#64 := rfl

theorem keyCopy_run {s : MachineState} (pc : At 4408 s) (h6 : s.getReg .x6 = 9932111872#64) :
    Seg s 6 0 (fun v => At 4414 v ∧ Protect s v ∧ (∀ r, r ≠ .x1 → v.getReg r = s.getReg r)) := by
  have l8 : accessValid (9932111872#64 + signExtend12 8) 8 = true := by decide
  have l16 : accessValid (9932111872#64 + signExtend12 16) 8 = true := by decide
  have l24 : accessValid (9932111872#64 + signExtend12 24) 8 = true := by decide
  have w0 : accessValid (0#64 + signExtend12 344) 8 = true := by decide
  have w8 : accessValid (0#64 + signExtend12 352) 8 = true := by decide
  have w16 : accessValid (0#64 + signExtend12 360) 8 = true := by decide
  have ok : linearOK s keyCopy := by
    simp (disch := decide) only [keyCopy,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,x0zero,h6,l8,l16,l24,w0,w8,w16,↓reduceIte]
    simp
  apply (straight pc keyCopy_code ok).imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,?_,?_⟩
  · intro q lo _
    have n0 : q ≠ 0#64 + signExtend12 344 := by intro e; rw [e] at lo; revert lo; decide
    have n8 : q ≠ 0#64 + signExtend12 352 := by intro e; rw [e] at lo; revert lo; decide
    have n16 : q ≠ 0#64 + signExtend12 360 := by intro e; rw [e] at lo; revert lo; decide
    simp (disch := decide) only [seq,keyCopy,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem,
      x0zero]
    simp only [memPC,memReg,memFar _ _ n0,memFar _ _ n8,memFar _ _ n16]
  · intro r hr
    simp only [seq,keyCopy,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,getReg_setMem,MachineState.getReg_setReg_ne _ _ _ _ hr.symm]

theorem endIndex_value (k : Nat) : (w k <<< (3 : Nat)) + w (17179869184+8*0) = w (17179869184+8*k) := by
  have h : w k <<< (3 : Nat) = w (8*k) := by
    unfold w
    rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 from rfl,BitVec.ofNat_mul_ofNat]
    congr 1; exact Nat.mul_comm k 8
  rw [h]
  unfold w
  rw [BitVec.ofNat_add_ofNat]
  congr 1; exact Nat.add_comm _ _

theorem enter_records {s : MachineState} {k f l : Nat} (pc : At 4396 s) (h : LiveAt k k f l 0 s)
    (lim : k ≤ 16777216) :
    Seg s 19 0 (fun t => At 2947 t ∧ Live k f l 0 t ∧ Consts t) := by
  have ok : linearOK s loopSetup := by
    simp only [loopSetup,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  rw [show (19:Nat) = 12 + (6 + 1) from rfl, show (0:Nat) = 0 + (0 + 0) from rfl]
  refine (straight pc loopSetup_code ok).bind ?_
  rintro _ ⟨pt,rfl⟩
  let t := seq s loopSetup
  obtain ⟨kt,h6⟩ := loopSetup_consts (s := s) h.trap
  have live : Live k f l 0 t := by
    refine ⟨h.loaded,h.tag,h.trap,?_,h.index,h.begin,h.endPtr,h.len,h.pairs,h.fast,h.slow,h.bit⟩
    change (s.getReg .x16 <<< (3 : Nat)) + s.getReg .x18 = _
    rw [h.left,h.index]; exact endIndex_value k
  refine (keyCopy_run pt h6).bind ?_
  rintro v ⟨pv,fr,rg⟩
  have lv : Live k f l 0 v := by
    refine ⟨live.loaded.protected lim fr,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals rw [rg _ (by decide)]
    exacts [live.tag,live.trap,live.left,live.index,live.begin,live.endPtr,live.len,live.pairs,
      live.fast,live.slow,live.bit]
  have kv : Consts v := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals rw [rg _ (by decide)]
    exacts [kt.1,kt.2.1,kt.2.2.1,kt.2.2.2.1,kt.2.2.2.2.1,kt.2.2.2.2.2]
  apply (jump0 (q := 2947) (off := 2091284) pv (by decide +kernel) (by decide +kernel)).imp
  rintro _ ⟨p,rfl⟩
  exact ⟨p,lv.pc _,kv.pc _⟩

theorem to_loop {s : MachineState} {k : Nat} {gs : List Nat} (pc : At 144 s) (base : Base k s)
    (marks : WMarks s gs) (lim : k ≤ 16777216) :
    ∃ f l m, Caps f l ∧ m ≤ gs.length ∧
      Seg s (1299 + 3*m + (3*f + l)) 0 (fun v => At 2947 v ∧ Live k f l 0 v ∧ Consts v) := by
  obtain ⟨f,l,m,cap,le,run⟩ := to_record pc base marks lim
  refine ⟨f,l,m,cap,le,?_⟩
  have e : ∀ y x, 1299 + y + x = 1280 + y + x + 19 := by intro y x; omega
  rw [e]
  refine run.bind (a := 19) (b := 0) ?_
  rintro n ⟨pn,h⟩
  exact enter_records pn h lim

theorem records (body : RecordBody) {k f l : Nat} (lim : k ≤ 16777216) (cap : Caps f l)
    (n j : Nat) (eq : j+(n+1)=k) (s : MachineState) (pc : At 2947 s) (h : Live k f l j s)
    (consts : Consts s) :
    SegLe s (chargeRecords j (n+1)) (59*(n+1)) (fun v => At 4863 v ∧ Live k f l k v) := by
  induction n generalizing j s with
  | zero =>
    have len : chargeRecords j (0+1) = 831+5*((575*j%64+575)/64)+2 := by
      unfold chargeRecords; omega
    rw [len]
    refine (record_step body pc h consts (by omega) lim cap).bind (a := 2) (b := 0) ?_
    rintro t ⟨pt,ht,_⟩
    have last : j+1=k := by omega
    rw [last] at ht
    exact SegLe.ofSeg le_rfl (rec_last pt ht)
  | succ n ih =>
    have len : chargeRecords j (n+1+1) = 831+5*((575*j%64+575)/64)+(1+chargeRecords (j+1) (n+1)) := by
      unfold chargeRecords
      rw [show j+1+(n+1)=j+(n+1+1) by omega,show 575*(j+1)/64=575*j/64+(575*j%64+575)/64 by omega]
      have monotone : 575*(j+1)/64 ≤ 575*(j+(n+1+1))/64 := Nat.div_le_div_right (by omega)
      rw [show 575*(j+1)/64=575*j/64+(575*j%64+575)/64 by omega] at monotone
      omega
    rw [len,show 59*(n+1+1)=59+(0+59*(n+1)) by omega]
    refine (record_step body pc h consts (by omega) lim cap).bind ?_
    rintro t ⟨pt,ht,ct⟩
    refine (SegLe.ofSeg le_rfl (rec_more pt ht ct (by omega) lim)).bind ?_
    rintro x ⟨px,hx,cx⟩
    exact ih (j+1) (by omega) _ px hx cx

end C19B.Op
