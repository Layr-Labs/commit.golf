import CommitGolfCandidate.C19B.OpenGenTail
import CommitGolfCandidate.C19B.OpenFinish
import CommitGolfCandidate.C19B.OpenEmpty93

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
open GradedTwoPermutation.Sampling P93.Open C19B.E93

/-! P93 opening assembly: mark loop (w0..w21), jump to G (w22), generator G (w4937..w8828),
length tail (w4388..w4395), loop setup, records, frontier writer.

The one fact used below that is not proven yet is the queue clause of the record phase,
`RecordsKeepQueue`: the record loop leaves the generator's id queue (bytes 8192..8704) unchanged,
so the writer's queue price equals the price the generator accumulated. The rest of the record phase
is proven (`records93`). -/

theorem beforeLe93 {s : MachineState} {c q cost calls len : Nat} {P : MachineState → Prop}
    (seg : SegLe s c q P) (next : ∀ n, P n → Budget n cost calls len) :
    Budget s (64*c+cost) (q+calls) len := by
  intro enable f hf z hz
  obtain ⟨n,g,v,d,hd,hn,hg,hv,rfl⟩ := seg enable f (by omega) z hz
  obtain ⟨e,a,b,d'⟩ := next n hn enable g (by omega) v hv
  exact ⟨e,show 64*(d+v.cycles) ≤ _ by omega,congrArg (q+·) b,d'⟩

/-- The record phase from the end of the length tail (proven, without the queue clause). -/
theorem records93 (body : RecordBody) {k f o ln : Nat} (s : MachineState) (pos : 0 < k)
    (lim : k ≤ 16777216) (org : OrgOK k o) (pc : At 4396 s) (h : LiveAt k k f o ln 0 s) :
    SegLe s (15 + chargeRecords 0 k) (0 + 59*k) (fun v => At 4863 v ∧ Live k f o ln k v) := by
  refine (SegLe.ofSeg le_rfl (enter_records pc h)).bind (fun n hn => ?_)
  obtain ⟨pn,ln',cn⟩ := hn
  have r := records body lim org (k-1) 0 (by omega) n pn ln' cn
  rwa [show k-1+1 = k by omega] at r

/-- The missing clause: the record phase also keeps the queue price. -/
def RecordsKeepQueue : Prop :=
  ∀ (k f o ln : Nat) (s : MachineState), 0 < k → k ≤ 16777216 → OrgOK k o → f ≤ 256 →
    At 4396 s → LiveAt k k f o ln 0 s →
    SegLe s (15 + chargeRecords 0 k) (0 + 59*k)
      (fun v => At 4863 v ∧ Live k f o ln k v ∧ qprice v 8192 f = qprice s 8192 f)

theorem tail_eq (k f a l : Nat) (ha : a ≤ f) (hl : l ≤ f - a) :
    gLen k f a l = wire93 k a (f-a-l) l := by
  unfold gLen wire93 tailBits93
  have : 572*k + 46*(f-a) - 8*l + 7 = 572*k + 46*(f-a-l) + 38*l + 7 := by omega
  rw [this]; omega

theorem Base.pc' {k : Nat} {s : MachineState} (h : Base k s) (x : Word) : Base k (s.setPC x) :=
  ⟨h.trap,h.out,h.size,h.start,h.loaded⟩
theorem LowMarks.pc' {gs : List Nat} {s : MachineState} (h : LowMarks s gs) (x : Word) :
    LowMarks (s.setPC x) gs := h

/-- The worst case in 1/64 cycles at 128 positions. -/
theorem batch64 {n256 n238 n230 m16 : Nat} (c : Counts93 128 n256 n238 n230 m16) :
    64*(9 + 7*128 + genCycles n256 n238 n230 m16 + 23 + chargeRecords 0 128) + 704 + 1088*n256 +
      1574*n238 + 1406*n230 + 5*(572*128%64) ≤ 64*125898 := by
  have bits := frontier_bits93 c
  obtain ⟨h,a,nT,tm,um,sU,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,e1,e2,e3⟩ := c
  subst e1 e2 e3
  unfold genCycles chargeRecords
  omega

/-- One enabled opening run with `k > 0` positions. -/
theorem enabled93 (enable : Bool) (q : RecordsKeepQueue) (d : Artifact.submission.scheme.Trapdoor) (p : Positions)
    (pos : 0 < p.card) (e : Execution) (he : e ∈ support (execute im 1099511627776 (init d p) enable)) :
    e.exit = .success ∧ e.oracleCalls = 59*p.card ∧ ∃ gs : List Nat,
      Counts93 p.card (N256 gs) (N238 gs) (N230 gs) (M16 gs) ∧
      (e.state.getReg .x11).toNat = wire93 p.card (N256 gs) (N238 gs) (N230 gs) ∧
      64*e.cycles ≤ 64*(9 + 7*p.card + genCycles (N256 gs) (N238 gs) (N230 gs) (M16 gs) + 23 +
        chargeRecords 0 p.card) + 704 + 1088*N256 gs + 1574*N238 gs + 1406*N230 gs + 5*(572*p.card%64) := by
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  obtain ⟨s1,fuel1,z1,⟨pc1,mi,sh⟩,hf1,hz1,rfl⟩ :=
    marked93 d p pos lim enable 1099511627776 (by omega) e he
  obtain ⟨gs,low,glen,gne⟩ := sh
  have ne := gne pos
  have cnt := counts_of gs p.card glen ne low.2.2.1
  have bits := frontier_bits93 cnt
  generalize hk : p.card = k at *
  generalize hA : N256 gs = A at *
  generalize hB : N238 gs = B at *
  generalize hC : N230 gs = C at *
  generalize hM : M16 gs = M at *
  have hfr : A + B + C ≤ 256 := by omega
  have hMk : M ≤ k := by obtain ⟨h,_,_,_,_,_,h1,h2,_⟩ := cnt; omega
  have run : Budget s1 (64*1 + (64*(1077 + 4*A + 3*B + 3*M + 4*C) + (64*33 + (64*(15 + chargeRecords 0 k)
      + (704 + (1088*A + 1574*B + 1406*C) + 5*(572*k%64))))))
      (0 + (0 + (0 + (0 + 59*k + 0)))) (gLen k (A+B+C) A C) := by
    refine before (jump0 (q := 4937) pc1 (covers_at gen_entry).1 (by decide +kernel)) (fun t ht => ?_)
    obtain ⟨pt,et⟩ := ht
    have bt : Base k t := by rw [et]; exact Base.pc' mi.toBase _
    have lt : LowMarks t gs := by rw [et]; exact LowMarks.pc' low _
    have ge := (gen_emit lim pt bt lt).1
    rw [hA,hB,hC,hM] at ge
    refine before ge (fun v hv => ?_)
    obtain ⟨pv,gq⟩ := hv
    refine before (gen_live lim pv gq (by omega) (by omega) (by omega)).1 (fun x hx => ?_)
    obtain ⟨px,mx,lx,_⟩ := hx
    have org : OrgOK k (gOrg k (A+B+C) A) := by unfold OrgOK gOrg; omega
    refine beforeLe93 (q k (A+B+C) _ _ x (by omega) lim org (by omega) px lx) (fun y hy => ?_)
    obtain ⟨py,ly,qy⟩ := hy
    have edge : Edge 8192 (A+B+C) (34359738368+392*k) (gOrg k (A+B+C) A+8*(572*k/64)) (572*k%64)
        (gLen k (A+B+C) A C) y :=
      ⟨⟨ly.fast,ly.slow,ly.bit⟩,ly.trap,ly.begin,ly.endPtr,ly.len⟩
    have fr := front_run93 py edge (by decide) (by omega) (Nat.mod_lt _ (by decide))
      (by unfold Window; omega) (by unfold Window gOrg; omega) (by omega) (by unfold gOrg; omega)
    have pr : allowance93 y 8192 (A+B+C) (572*k%64) = 704 + (1088*A + 1574*B + 1406*C) + 5*(572*k%64) := by
      unfold allowance93; rw [qy,qprice_mem mx,gq.price]
    rw [pr] at fr
    exact fr
  obtain ⟨ok,cyc,calls,len⟩ := run enable fuel1 (by unfold chargeRecords at *; omega) z1 hz1
  refine ⟨ok,?_,gs,?_,?_,?_⟩
  · change 0 + z1.oracleCalls = _; rw [calls]; omega
  · simp only [hA,hB,hC,hM]; exact cnt
  · simp only [hA,hB,hC]
    change (z1.state.getReg .x11).toNat = _
    rw [len,bv,BitVec.toNat_ofNat,two_pow_64,tail_eq k _ _ _ (by omega) (by omega),
      Nat.mod_eq_of_lt (by unfold wire93 tailBits93; omega)]
    congr 1; omega
  · simp only [hA,hB,hC,hM]
    change 64*(8+7*k+z1.cycles) ≤ _
    unfold genCycles; omega

/-- The P93 opener facts in the shape of `P93.Machine.OpenRunsAt Artifact.submission 125898 66688`
(swarm/integ/Machines93.lean), given the queue clause of the record phase. -/
theorem opening93 (q : RecordsKeepQueue) :
    ∀ (trapdoor : Artifact.submission.scheme.Trapdoor) (positions : Positions) (result : Execution),
      result ∈ support (Artifact.submission.run .opening (trapdoor, positions)) → result.exit = .success ∧
      Artifact.submission.openingSucceeded result = true ∧ result.oracleCalls ≤ OPEN_BUDGET positions.card ∧
      (positions.card = BATCH → result.cycles ≤ 125898 ∧ (Artifact.submission.readProof result).length ≤ 66688) := by
  intro d p e he
  by_cases z : p.card = 0
  · obtain ⟨ok,good,calls,_,_⟩ := open_empty d p z e he
    exact ⟨ok,good,calls.le.trans (Nat.zero_le _),fun k =>
      False.elim ((show (0:Nat) ≠ BATCH by decide) (z.symm.trans k))⟩
  have pos : 0 < p.card := by omega
  rw [as_open] at he
  obtain ⟨ok,calls,gs,cnt,len,cycles⟩ := enabled93 true q d p pos e he
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  have bits := frontier_bits93 cnt
  have valid : (e.state.getReg .x11).toNat ≤ Artifact.submission.sizes.proof := by
    change _ ≤ 8589934592
    rw [len]; unfold wire93 tailBits93; omega
  have good : Artifact.submission.openingSucceeded e = true := by
    simp [Submission.openingSucceeded,ok,valid]
  refine ⟨ok,good,by unfold OPEN_BUDGET; omega,?_⟩
  intro batch
  change p.card = 128 at batch
  have b64 := batch64 (batch ▸ cnt)
  have bw := (batch_bound93 (batch ▸ cnt)).1
  rw [batch] at cycles
  refine ⟨by omega,?_⟩
  simp only [Submission.readProof,good,↓reduceIte,List.length_map,List.length_range,len]
  rw [batch]; exact bw

end C19B.Op
