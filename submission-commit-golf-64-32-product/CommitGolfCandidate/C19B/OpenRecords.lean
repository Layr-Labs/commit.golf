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
theorem moveNext_code : covers 3422 moveNext = true := by decide +kernel

def chargeRecords (j n : Nat) := 555*n + 1 + 5*(575*(j+n)/64 - 575*j/64)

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
    (pc : At 3014 s) (live : Live k f l j s) (consts : Consts s) (lt : j < k) (lim : k ≤ 16777216) (cap : Caps f l) :
    SegLe s (554+5*((575*j%64+575)/64)) 30 (fun v => At 3424 v ∧ Live k f l (j+1) v ∧ Consts v) := by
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
    ?_,?_,?_⟩,r.x17.trans consts.1,r.x14.trans consts.2.1,r.hi.trans consts.2.2⟩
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

theorem rec_more {s : MachineState} {k f l j : Nat} (pc : At 3424 s) (h : Live k f l j s)
    (consts : Consts s) (lt : j < k) (lim : k ≤ 16777216) :
    Seg s 1 0 (fun t => At 3014 t ∧ Live k f l j t ∧ Consts t) := by
  apply ord (i := .BNE .x18 .x16 6552) (t := execInstrBr s (.BNE .x18 .x16 6552))
    pc rfl (by simp) rfl rfl (by decide)
  have ne : (s.getReg .x18 != s.getReg .x16) = true := by
    rw [h.left,h.index]
    simp only [bne_iff_ne,ne_eq]
    intro e; have he := congrArg BitVec.toNat e
    change (17179869184+8*j)%18446744073709551616 = (17179869184+8*k)%18446744073709551616 at he; omega
  simp only [execInstrBr,ne,↓reduceIte]
  exact ⟨pc_branch pc (signExtend13 6552) rfl (by decide +kernel),h.pc _,consts.pc _⟩

theorem rec_last {s : MachineState} {k f l : Nat} (pc : At 3424 s) (h : Live k f l k s) :
    Seg s 2 0 (fun t => At 4863 t ∧ Live k f l k t) := by
  have eq : (s.getReg .x18 != s.getReg .x16) = false := by
    rw [h.left,h.index]; simp
  let t := s.setPC (s.pc+4)
  have br : Seg s 1 0 (fun v => v = t) := ord (i := .BNE .x18 .x16 6552) pc rfl (by simp) (t := t)
    (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq,
      Bool.false_eq_true,↓reduceIte,t]) rfl (by decide) rfl
  have pt : At 3425 t := pc_next pc (by decide)
  refine br.bind (a := 1) (b := 0) ?_
  rintro _ rfl
  apply (jump0 (q := 4863) (off := 5752) pt rfl rfl).imp
  rintro _ ⟨p,rfl⟩
  exact ⟨p,(h.pc _).pc _⟩

/-- The lengths block ends at 4395. Register `x16` already holds the index buffer
size in bytes. Reuse the low bit of the mask in `x14` to tag the stride in `x29`.
After computing the two base addresses, reuse `x28` for the odd-path bias. -/
def loopSetup : List Instr := [.ADD .x16 .x16 .x18,
  .ADDI .x17 .x9 32, .ADDI .x14 .x0 4095, .LUI .x4 23, .SRLI .x14 .x14 18,
  .SLLI .x29 .x14 63, .ADDI .x29 .x29 208, .ADDI .x31 .x28 176, .ADDI .x4 .x4 2048, .LUI .x30 4096,
  .ADDI .x7 .x0 26, .SRLI .x8 .x4 1, .ADD .x8 .x8 .x28, .ADDI .x8 .x8 4048,
  .ADDI .x28 .x29 4056]
theorem loopSetup_code : covers 4395 loopSetup = true := by decide +kernel

/-- The constants computed by `loopSetup`: `x4 = 0x17000 - 2048 = 92160` (block stride) and
`x8 = x28 + 92160/2 - 48` (block 0's even height-6 root). -/
theorem loopSetup_consts {s : MachineState} (h : s.getReg .x9 = 4311744512)
    (p : s.getReg .x28 = 4848615424) : Consts (seq s loopSetup) := by
  refine ⟨?_,?_,?_⟩
  · change s.getReg .x9 + signExtend12 32 = _
    rw [h]; decide
  · change (s.getReg .x0 + signExtend12 4095) >>> 18 = _
    rw [show s.getReg .x0 = 0#64 from rfl]; decide
  · change (bv 94208 + signExtend12 2048,
      (((s.getReg .x0 + signExtend12 4095) >>> (18 : Nat)) <<< (63 : Nat)) + signExtend12 208,
      s.getReg .x28 + signExtend12 176,
      ((bv 94208 + signExtend12 2048) >>> 1) + s.getReg .x28 + signExtend12 4048, bv 16777216,
      s.getReg .x0 + signExtend12 26) = _
    rw [show s.getReg .x0 = 0#64 from rfl,p]; decide

theorem loopSetup_bias (s : MachineState) :
    (seq s loopSetup).getReg .x28 = 9223372036854775976#64 := by
  change (((s.getReg .x0 + signExtend12 4095) >>> (18 : Nat)) <<< (63 : Nat)) +
    signExtend12 208 + signExtend12 4056 = _
  rw [show s.getReg .x0 = 0#64 from rfl]
  decide

theorem endIndex_value (k : Nat) : w (8*k) + w (17179869184+8*0) = w (17179869184+8*k) := by
  unfold w
  rw [BitVec.ofNat_add_ofNat]
  congr 1; exact Nat.add_comm _ _

theorem enter_records {s : MachineState} {k f l : Nat} (pc : At 4395 s) (h : LiveAt (8*k) k f l 0 s 4848615424) :
    Seg s 16 0 (fun t => At 3014 t ∧ Live k f l 0 t ∧ Consts t) := by
  have ok : linearOK s loopSetup := by
    simp only [loopSetup,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  refine (straight pc loopSetup_code ok).bind (a := 1) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  have live : Live k f l 0 (seq s loopSetup) := by
    refine ⟨h.loaded,h.tag,h.trap,?_,h.index,h.begin,h.endPtr,h.len,loopSetup_bias s,h.fast,h.slow,h.bit⟩
    change s.getReg .x16 + s.getReg .x18 = _
    rw [h.left,h.index]; exact endIndex_value k
  apply (jump0 (q := 3014) (off := 2091568) pt (by decide +kernel) (by decide +kernel)).imp
  rintro _ ⟨p,rfl⟩
  exact ⟨p,live.pc _,(loopSetup_consts h.trap h.pairs).pc _⟩

theorem to_loop {s : MachineState} {k : Nat} {gs : List Nat} (pc : At 144 s) (base : Base k s)
    (marks : WMarks s gs) (lim : k ≤ 16777216) :
    ∃ f l m, Caps f l ∧ m ≤ gs.length ∧
      Seg s (1292 + 3*m + (3*f + l)) 0 (fun v => At 3014 v ∧ Live k f l 0 v ∧ Consts v) := by
  obtain ⟨f,l,m,cap,le,run⟩ := to_record pc base marks lim
  refine ⟨f,l,m,cap,le,?_⟩
  have e : ∀ y x, 1292 + y + x = 1276 + y + x + 16 := by intro y x; omega
  rw [e]
  refine run.bind (a := 16) (b := 0) ?_
  rintro n ⟨pn,h⟩
  exact enter_records pn h

theorem records (body : RecordBody) {k f l : Nat} (lim : k ≤ 16777216) (cap : Caps f l)
    (n j : Nat) (eq : j+(n+1)=k) (s : MachineState) (pc : At 3014 s) (h : Live k f l j s)
    (consts : Consts s) :
    SegLe s (chargeRecords j (n+1)) (30*(n+1)) (fun v => At 4863 v ∧ Live k f l k v) := by
  induction n generalizing j s with
  | zero =>
    have len : chargeRecords j (0+1) = 554+5*((575*j%64+575)/64)+2 := by
      unfold chargeRecords; omega
    rw [len]
    refine (record_step body pc h consts (by omega) lim cap).bind (a := 2) (b := 0) ?_
    rintro t ⟨pt,ht,_⟩
    have last : j+1=k := by omega
    rw [last] at ht
    exact SegLe.ofSeg le_rfl (rec_last pt ht)
  | succ n ih =>
    have len : chargeRecords j (n+1+1) = 554+5*((575*j%64+575)/64)+(1+chargeRecords (j+1) (n+1)) := by
      unfold chargeRecords
      rw [show j+1+(n+1)=j+(n+1+1) by omega,show 575*(j+1)/64=575*j/64+(575*j%64+575)/64 by omega]
      have monotone : 575*(j+1)/64 ≤ 575*(j+(n+1+1))/64 := Nat.div_le_div_right (by omega)
      rw [show 575*(j+1)/64=575*j/64+(575*j%64+575)/64 by omega] at monotone
      omega
    rw [len,show 30*(n+1+1)=30+(0+30*(n+1)) by omega]
    refine (record_step body pc h consts (by omega) lim cap).bind ?_
    rintro t ⟨pt,ht,ct⟩
    refine (SegLe.ofSeg le_rfl (rec_more pt ht ct (by omega) lim)).bind ?_
    rintro x ⟨px,hx,cx⟩
    exact ih (j+1) (by omega) _ px hx cx

end C19B.Op
