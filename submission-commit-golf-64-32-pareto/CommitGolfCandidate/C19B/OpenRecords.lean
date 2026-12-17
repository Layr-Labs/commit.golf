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

def moveNext : List Instr := [.ADDI .x18 .x18 8, .ADDI .x16 .x16 4095]
theorem moveNext_code : covers 4859 moveNext = true := by decide +kernel

def chargeRecords (j n : Nat) := 1180*n - 1 + 5*(610*(j+n)/64 - 610*j/64)

theorem record_step {s : MachineState} {k f l j : Nat} (body : RecordBody)
    (pc : At 4396 s) (live : Live k f l j s) (lt : j < k) (lim : k ≤ 16777216) (cap : Caps f l) :
    Seg s (1178+5*((610*j%64+610)/64)) 63 (fun v => At 4861 v ∧ Live k f l (j+1) v) := by
  have readable : Readable (17179869184+8*j) := ⟨by omega,by omega⟩
  have src : (s.getMem (s.getReg .x18)).toNat < 16777216 := live.index.symm ▸ live.loaded j lt
  have hf := cap.count
  have h := body pc ⟨live.fast,live.slow,live.bit⟩ live.tag live.trap live.pairs live.index
    readable src (by omega) ⟨by omega,by omega,by omega⟩
    (by unfold Space origin; exact ⟨by omega,by omega,by omega⟩)
  rw [show 1178+5*((610*j%64+610)/64)=1176+5*((610*j%64+610)/64)+2 by omega]
  refine h.bind (a := 2) (b := 0) ?_
  rintro t ⟨pt,r,c⟩
  have ok : linearOK t moveNext := by
    simp only [moveNext,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  apply (straight pt moveNext_code ok).imp
  rintro _ ⟨pn,rfl⟩
  refine ⟨pn,(live.loaded.protected lim r.frame),r.x5.trans live.tag,r.x9.trans live.trap,
    ?_,?_,r.x20.trans live.begin,r.x21.trans live.endPtr,r.x25.trans live.len,r.x28.trans live.pairs,
    ?_,?_,?_⟩
  · exact (congrArg (· + signExtend12 4095) (r.x16.trans live.left)).trans (sub1 k j lt lim)
  · exact (congrArg (· + signExtend12 8) (r.x18.trans live.index)).trans (addr8 j)
  · rw [show 34359738368+416*(j+1)=34359738368+416*j+416 by omega]; exact c.fast
  · rw [show origin k f+8*(610*(j+1)/64) =
        origin k f+8*(610*j/64)+8*((610*j%64+610)/64) by omega]; exact c.slow
  · rw [show (610*(j+1))%64=(610*j%64+610)%64 by omega]; exact c.used

theorem Live.pc {s : MachineState} {k f l j : Nat} (h : Live k f l j s) (x : Word) :
    Live k f l j (s.setPC x) :=
  ⟨h.loaded,h.tag,h.trap,h.left,h.index,h.begin,h.endPtr,h.len,h.pairs,h.fast,h.slow,h.bit⟩

theorem rec_latch {s : MachineState} {k f l j : Nat} (pc : At 4861 s) (h : Live k f l j s)
    (lt : j ≤ k) (lim : k ≤ 16777216) :
    Seg s 1 0 (fun t => At (if j=k then 4863 else 4862) t ∧ Live k f l j t) := by
  apply ord (i := .BEQ .x16 .x0 8) (t := execInstrBr s (.BEQ .x16 .x0 8))
    pc rfl (by simp) rfl rfl (by decide)
  have eq : s.getReg .x16 = s.getReg .x0 ↔ j=k := by
    rw [h.left]
    change w (k-j) = 0#64 ↔ _
    constructor
    · intro e; have he := congrArg BitVec.toNat e
      change (k-j)%18446744073709551616 = 0 at he; omega
    · intro e; rw [e,Nat.sub_self]
  simp only [execInstrBr,beq_iff_eq,eq]
  by_cases same : j=k
  · subst j; simp only [↓reduceIte]; exact ⟨pc_branch pc (signExtend13 8) rfl rfl,h.pc _⟩
  · simp only [same,↓reduceIte]; exact ⟨pc_next pc (by decide),h.pc _⟩

theorem records (body : RecordBody) {k f l : Nat} (lim : k ≤ 16777216) (cap : Caps f l)
    (n j : Nat) (eq : j+(n+1)=k) (s : MachineState) (pc : At 4396 s) (h : Live k f l j s) :
    Seg s (chargeRecords j (n+1)) (63*(n+1)) (fun v => At 4863 v ∧ Live k f l k v) := by
  induction n generalizing j s with
  | zero =>
    have len : chargeRecords j (0+1) = 1178+5*((610*j%64+610)/64)+1 := by
      unfold chargeRecords; omega
    rw [len]
    refine (record_step body pc h (by omega) lim cap).bind (a := 1) (b := 0) ?_
    rintro t ⟨pt,ht⟩
    have last : j+1=k := by omega
    have r := rec_latch pt ht last.le lim
    rw [last,ite_eq_left rfl] at r
    exact r
  | succ n ih =>
    have len : chargeRecords j (n+1+1) = 1178+5*((610*j%64+610)/64)+(1+(1+chargeRecords (j+1) (n+1))) := by
      unfold chargeRecords
      rw [show j+1+(n+1)=j+(n+1+1) by omega,show 610*(j+1)/64=610*j/64+(610*j%64+610)/64 by omega]
      have monotone : 610*(j+1)/64 ≤ 610*(j+(n+1+1))/64 := Nat.div_le_div_right (by omega)
      rw [show 610*(j+1)/64=610*j/64+(610*j%64+610)/64 by omega] at monotone
      omega
    rw [len,show 63*(n+1+1)=63+(0+(0+63*(n+1))) by omega]
    refine (record_step body pc h (by omega) lim cap).bind ?_
    rintro t ⟨pt,ht⟩
    refine (rec_latch pt ht (by omega) lim).bind ?_
    rintro x ⟨px,hx⟩
    rw [ite_eq_right (by omega : j+1≠k)] at px
    refine (jump0 (q := 4396) (off := 2095288) px rfl rfl).bind ?_
    rintro _ ⟨pn,rfl⟩
    exact ih (j+1) (by omega) _ pn (hx.pc _)

end C19B.Op
