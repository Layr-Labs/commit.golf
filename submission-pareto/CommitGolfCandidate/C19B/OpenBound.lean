import CommitGolfCandidate.C19B.OpenRecords
import CommitGolfCandidate.C19B.OpenEmpty
import CommitGolfCandidate.Graft.Machines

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
    (pc : At 2947 s) (h : Live k f l 0 s) (consts : Consts s) (cap : Caps f l) (pos : 0 < k) (lim : k ≤ 16777216) :
    Budget s (64*(832*k+1+5*(575*k/64))+allowance f (575*k%64)) (59*k) (wire k f l) := by
  have run := records body lim cap (k-1) 0 (by omega) s pc h consts
  rw [show k-1+1=k by omega,chargeRecords,Nat.zero_add,Nat.mul_zero,Nat.zero_div,Nat.sub_zero] at run
  refine beforeLe run (calls := 0) (cost := allowance f (575*k%64)) ?_
  rintro v ⟨pv,live⟩
  have b := cap.count
  have e : Edge 8192 f (34359738368+392*k) (origin k f+8*(575*k/64)) (575*k%64) (wire k f l) v :=
    ⟨⟨live.fast,live.slow,live.bit⟩,live.trap,live.begin,live.endPtr,live.len⟩
  exact front_run pv e (by decide) (by omega) (by omega) ⟨by omega,by omega,by omega⟩
    (by unfold Window origin; exact ⟨by omega,by omega,by omega⟩) (by omega) (by unfold origin; omega)

theorem enabled_run (enable : Bool) (body : RecordBody) (d : Artifact.submission.scheme.Trapdoor) (p : Positions)
    (pos : 0 < p.card) (e : Execution) (he : e ∈ support (execute im 1099511627776 (init d p) enable)) :
    e.exit = .success ∧ e.oracleCalls = 59*p.card ∧ ∃ f l, Caps f l ∧
    (e.state.getReg .x11).toNat = wire p.card f l ∧
    64*e.cycles ≤ 64*(1441+842*p.card+3*f+l)+2875*p.card+1406*f := by
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  obtain ⟨s0,fuel0,z0,⟨pc0,base,gs,short,marks⟩,hf0,hz0,rfl⟩ :=
    to_scan d p pos enable 1099511627776 (by omega) e he
  obtain ⟨f,l,m,cap,few,run⟩ := to_loop pc0 base marks lim
  have b := cap.count
  have b' := cap.subset
  obtain ⟨s,fuel,z,⟨pc,h,consts⟩,hf,hz,rfl⟩ := run enable fuel0 (by omega) z0 hz0
  obtain ⟨ok,t,calls,len⟩ := from_record body pc h consts cap pos lim enable fuel (by unfold allowance; omega) z hz
  refine ⟨ok,(Nat.zero_add _).trans ((Nat.zero_add _).trans calls),f,l,cap,?_,?_⟩
  · change (z.state.getReg .x11).toNat = _
    rw [len,bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by unfold wire tailBits;omega)]
  · change 64*(130+7*p.card+(1299+3*m+(3*f+l)+z.cycles)) ≤ _
    unfold allowance at t; omega

/-- The positive-batch opener facts at the graft constants (121,615 cycles at a full batch). -/
def GraftPositiveOpening (O : Nat) : Prop :=
  ∀ (d : Artifact.submission.scheme.Trapdoor) (p : Positions), 0 < p.card →
    ∀ e ∈ support (Artifact.submission.run .opening (d,p)), e.exit = .success ∧
      Artifact.submission.openingSucceeded e = true ∧ e.oracleCalls ≤ OPEN_BUDGET p.card ∧
      (p.card = BATCH → e.cycles ≤ O ∧ (Artifact.submission.readProof e).length ≤ 66736)

theorem graft_opening_of_positive {O : Nat} (h : GraftPositiveOpening O) :
    GradedParent.GraftMachine.GraftOpenRuns Artifact.submission O 66736 := by
  intro d p e he
  by_cases z : p.card = 0
  · obtain ⟨ok,good,calls,_,_⟩ := gopen_empty d p z e he
    exact ⟨ok,good,calls.le.trans (Nat.zero_le _),fun k =>
      False.elim ((show (0:Nat) ≠ BATCH by decide) (z.symm.trans k))⟩
  · exact h d p (by omega) e he

theorem positive (body : RecordBody) : GraftPositiveOpening 121615 := by
  intro d p pos e he
  rw [gas_open] at he
  obtain ⟨ok,calls,f,l,cap,len,cycles⟩ := enabled_run true body d p pos e he
  obtain ⟨b,sub,bit⟩ := cap
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  have valid : (e.state.getReg .x11).toNat ≤ Artifact.submission.sizes.proof := by
    change _ ≤ 8589934592
    rw [len]; unfold wire tailBits; omega
  have good : Artifact.submission.openingSucceeded e = true := by simp [Submission.openingSucceeded,ok,valid]
  refine ⟨ok,good,by unfold OPEN_BUDGET; omega,?_⟩
  intro batch
  change p.card = 128 at batch
  refine ⟨by omega,?_⟩
  simp only [Submission.readProof,good,↓reduceIte,List.length_map,List.length_range,len]
  unfold wire tailBits; omega

/-- `GraftOpenRuns` for the graft build A opener (field `opening` of `GraftObligations`). -/
theorem opening (body : RecordBody) : GradedParent.GraftMachine.GraftOpenRuns Artifact.submission 121615 66736 :=
  graft_opening_of_positive (positive body)

end C19B.Op
