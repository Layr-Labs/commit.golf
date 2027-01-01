import CommitGolfCandidate.C19B.OpenRecords
import CommitGolfCandidate.C19B.Residual

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

open CommitGolf.C18 GradedParent.C18Machine

theorem beforeLe {s : MachineState} {c q cost calls len : Nat} {P : MachineState → Prop}
    (seg : SegLe s c q P) (next : ∀ n, P n → Budget n cost calls len) :
    Budget s (64*c+cost) (q+calls) len := by
  intro enable f hf z hz
  obtain ⟨n,g,v,d,hd,hn,hg,hv,rfl⟩ := seg enable f (by omega) z hz
  obtain ⟨e,a,b,d'⟩ := next n hn enable g (by omega) v hv
  exact ⟨e,show 64*(d+v.cycles) ≤ _ by omega,congrArg (q+·) b,d'⟩

theorem from_record {s : MachineState} {k f l : Nat} (body : RecordBody)
    (pc : At 3014 s) (h : Live k f l 0 s) (consts : Consts s) (cap : Caps f l) (pos : 0 < k) (lim : k ≤ 16777216) :
    Budget s (64*(507*k+1+2*(575*k/64))+allowance f (575*k%64)) (29*k) (wire k f l) := by
  have run := records body lim cap (k-1) 0 (by omega) s pc h consts
  rw [show k-1+1=k by omega,chargeRecords,Nat.zero_add,Nat.mul_zero,Nat.zero_div,Nat.sub_zero] at run
  refine beforeLe run (calls := 0) (cost := allowance f (575*k%64)) ?_
  rintro v ⟨pv,live⟩
  have b := cap.count
  have e : Edge 8192 f (34359738368+392*k) (origin k f+8*(575*k/64)) (575*k%64) (wire k f l) v :=
    ⟨⟨live.fast,live.slow,live.bit⟩,live.trap,live.begin,live.endPtr,live.len⟩
  exact front_run pv e (by decide) (by omega) (by omega) ⟨by omega,by omega,by omega⟩
    (by unfold Window origin; exact ⟨by omega,by omega,by omega⟩) (by omega) (by unfold origin; omega)

theorem enabled_run (enable : Bool) (body : RecordBody) (d : candidate.scheme.Trapdoor) (p : Positions)
    (pos : 0 < p.card) (e : Execution) (he : e ∈ support (execute im 1099511627776 (init d p) enable)) :
    e.exit = .success ∧ e.oracleCalls = 29*p.card ∧ ∃ f l, Caps f l ∧
    (e.state.getReg .x11).toNat = wire p.card f l ∧
    64*e.cycles ≤ 64*(1323+519*p.card+f+4*(f-l))+1150*p.card+3*(575*p.card%64)+1406*f := by
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  obtain ⟨s0,fuel0,z0,⟨pc0,base,gs,short,marks⟩,hf0,hz0,rfl⟩ :=
    to_scan d p pos enable 1099511627776 (by omega) e he
  obtain ⟨f,l,m,cap,few,run⟩ := to_loop pc0 base marks lim
  have b := cap.count
  have b' := cap.subset
  obtain ⟨s,fuel,z,d_loop,hd_loop,⟨pc,h,consts⟩,hf,hz,rfl⟩ := run enable fuel0 (by omega) z0 hz0
  obtain ⟨ok,t,calls,len⟩ := from_record body pc h consts cap pos lim enable fuel (by unfold allowance; omega) z hz
  refine ⟨ok,(Nat.zero_add _).trans ((Nat.zero_add _).trans calls),f,l,cap,?_,?_⟩
  · change (z.state.getReg .x11).toNat = _
    rw [len,bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by unfold wire tailBits;omega)]
  · change 64*(130+7*p.card+(d_loop+z.cycles)) ≤ _
    unfold allowance at t; omega

theorem positive (body : RecordBody) : PositiveOpening := by
  intro d p pos e he
  rw [as_open] at he
  obtain ⟨ok,calls,f,l,cap,len,cycles⟩ := enabled_run true body d p pos e he
  obtain ⟨b,sub,bit⟩ := cap
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  have valid : (e.state.getReg .x11).toNat ≤ candidate.sizes.proof := by
    change _ ≤ 8589934592
    rw [len]; unfold wire tailBits; omega
  have good : candidate.openingSucceeded e = true := by simp [Submission.openingSucceeded,ok,valid]
  refine ⟨ok,good,by unfold OPEN_BUDGET; omega,?_⟩
  intro batch
  change p.card = 128 at batch
  refine ⟨by omega,?_⟩
  simp only [Submission.readProof,good,↓reduceIte,List.length_map,List.length_range,len]
  unfold wire tailBits; omega

theorem opening (body : RecordBody) : OpenRuns candidate :=
  opening_of_positive (positive body)

end C19B.Op
