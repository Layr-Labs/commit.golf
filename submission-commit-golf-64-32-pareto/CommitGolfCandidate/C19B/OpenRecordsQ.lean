import CommitGolfCandidate.C19B.OpenBound93
import CommitGolfCandidate.C19B.OpenRecordProof

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
open GradedTwoPermutation.Sampling P93.Open

/-! The record phase keeps the generator's id queue (bytes 8192..8704): `Protect` covers
[8192, 2^35) (OpenStream), so the record loop's frames carry the queue, and the writer's price is
the generator's. This discharges `RecordsKeepQueue`. -/

theorem Protect.ofMem {s t : MachineState} (h : t.mem = s.mem) : Protect s t :=
  fun a _ _ => by rw [h]

theorem SegLe.imp' {s : MachineState} {c q : Nat} {P Q : MachineState → Prop}
    (h : SegLe s c q P) (f : ∀ n, P n → Q n) : SegLe s c q Q := by
  intro enable fu hf e he
  obtain ⟨n,g,z,d,hd,hn,hg,hz,rfl⟩ := h enable fu hf e he
  exact ⟨n,g,z,d,hd,f n hn,hg,hz,rfl⟩

theorem hw_protect {s t : MachineState} (pr : Protect s t) {b : Nat} (lo : 8192 ≤ b)
    (hi : b < 34359738368) : hw t b = hw s b := by
  have hb' : b < 18446744073709551616 := by omega
  unfold hw MachineState.getHalfword
  rw [align_ofNat hb',byteOffset_ofNat hb']
  unfold MachineState.getMem
  rw [pr _ (by rw [BitVec.toNat_ofNat,two_pow_64]; omega) (by rw [BitVec.toNat_ofNat,two_pow_64]; omega)]

theorem qprice_protect {s t : MachineState} (pr : Protect s t) (r : Nat) :
    ∀ i, 8192 ≤ i → i + 2*r ≤ 34359738368 → qprice t i r = qprice s i r := by
  induction r with
  | zero => intro _ _ _; rfl
  | succ r ih =>
    intro i lo hi
    simp only [qprice]
    rw [hw_protect pr lo (by omega),ih (i+2) (by omega) (by omega)]

theorem enter_q {s : MachineState} {k f o ln : Nat} (pc : At 4396 s) (h : LiveAt k k f o ln 0 s) :
    Seg s 15 0 (fun t => At 2939 t ∧ Live k f o ln 0 t ∧ Consts t ∧ Protect s t) := by
  have ok : linearOK s loopSetup := by
    simp only [loopSetup,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  refine (straight pc loopSetup_code ok).bind (a := 1) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  have live : Live k f o ln 0 (seq s loopSetup) := by
    refine ⟨h.loaded,h.tag,h.trap,?_,h.index,h.begin,h.endPtr,h.len,h.pairs,h.fast,h.slow,h.bit⟩
    change (s.getReg .x16 <<< (3 : Nat)) + s.getReg .x18 = _
    rw [h.left,h.index]; exact endIndex_value k
  have m : (seq s loopSetup).mem = s.mem := by
    simp only [loopSetup,seq,List.foldl_cons,List.foldl_nil,execInstrBr,mem_setPC',mem_setReg']
  apply (jump0 (q := 2939) (off := 2091268) pt (by decide +kernel) (by decide +kernel)).imp
  rintro _ ⟨p,rfl⟩
  exact ⟨p,live.pc _,(loopSetup_consts h.trap h.pairs).pc _,Protect.ofMem m⟩

theorem record_step_q {s : MachineState} {k f o ln j : Nat} (body : RecordBody)
    (pc : At 2939 s) (live : Live k f o ln j s) (consts : Consts s) (lt : j < k) (lim : k ≤ 16777216) (org : OrgOK k o) :
    SegLe s (865+5*((572*j%64+572)/64)) 59
      (fun v => At 3430 v ∧ Live k f o ln (j+1) v ∧ Consts v ∧ Protect s v) := by
  have readable : Readable (17179869184+8*j) := ⟨by omega,by omega⟩
  have src : (s.getMem (s.getReg .x18)).toNat < 16777216 := live.index.symm ▸ live.loaded j lt
  obtain ⟨o1,o2,o3⟩ := org
  obtain ⟨d,hd,h⟩ := body pc ⟨live.fast,live.slow,live.bit⟩ live.tag live.trap live.pairs live.index
    readable src consts (by omega) ⟨by omega,by omega,by omega⟩
    (by unfold Space; exact ⟨by omega,by omega,by omega⟩)
  refine SegLe.ofSeg (d := d+2) (by omega) ?_
  refine h.bind (a := 2) (b := 0) ?_
  rintro t ⟨pt,r,c⟩
  have ok : linearOK t moveNext := by
    simp only [moveNext,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  apply (straight pt moveNext_code ok).imp
  rintro _ ⟨pn,rfl⟩
  have m : (seq t moveNext).mem = t.mem := by
    simp only [moveNext,seq,List.foldl_cons,List.foldl_nil,execInstrBr,mem_setPC',mem_setReg']
  refine ⟨pn,⟨(live.loaded.protected lim r.frame),r.x5.trans live.tag,r.x9.trans live.trap,
    ?_,?_,r.x20.trans live.begin,r.x21.trans live.endPtr,r.x25.trans live.len,r.x28.trans live.pairs,
    ?_,?_,?_⟩,⟨r.x17.trans consts.1,r.x14.trans consts.2.1,r.hi.trans consts.2.2⟩,
    r.frame.trans (Protect.ofMem m)⟩
  · exact r.x16.trans live.left
  · exact (congrArg (· + signExtend12 8) (r.x18.trans live.index)).trans (addr8 j)
  · rw [show 34359738368+392*(j+1)=34359738368+392*j+392 by omega]
    exact (congrArg (· + signExtend12 392) c.fast).trans (BitVec.ofNat_add_ofNat _ 392)
  · rw [show o+8*(572*(j+1)/64) =
        o+8*(572*j/64)+8*((572*j%64+572)/64) by omega]; exact c.slow
  · rw [show (572*(j+1))%64=(572*j%64+572)%64 by omega]; exact c.used

theorem rec_more_q {s : MachineState} {k f o ln j : Nat} (pc : At 3430 s) (h : Live k f o ln j s)
    (consts : Consts s) (lt : j < k) (lim : k ≤ 16777216) :
    Seg s 1 0 (fun t => At 2939 t ∧ Live k f o ln j t ∧ Consts t ∧ Protect s t) := by
  apply ord (i := .BNE .x18 .x16 6228) (t := execInstrBr s (.BNE .x18 .x16 6228))
    pc rfl (by simp) rfl rfl (by decide)
  have ne : (s.getReg .x18 != s.getReg .x16) = true := by
    rw [h.left,h.index]
    simp only [bne_iff_ne,ne_eq]
    intro e; have he := congrArg BitVec.toNat e
    change (17179869184+8*j)%18446744073709551616 = (17179869184+8*k)%18446744073709551616 at he; omega
  simp only [execInstrBr,ne,↓reduceIte]
  exact ⟨pc_branch pc (signExtend13 6228) rfl (by decide +kernel),h.pc _,consts.pc _,Protect.ofMem (memPC _ _)⟩

theorem rec_last_q {s : MachineState} {k f o ln : Nat} (pc : At 3430 s) (h : Live k f o ln k s) :
    Seg s 2 0 (fun t => At 4863 t ∧ Live k f o ln k t ∧ Protect s t) := by
  have eq : (s.getReg .x18 != s.getReg .x16) = false := by
    rw [h.left,h.index]; simp
  let t := s.setPC (s.pc+4)
  have br : Seg s 1 0 (fun v => v = t) := ord (i := .BNE .x18 .x16 6228) pc rfl (by simp) (t := t)
    (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq,
      Bool.false_eq_true,↓reduceIte,t]) rfl (by decide) rfl
  have pt : At 3431 t := pc_next pc (by decide)
  refine br.bind (a := 1) (b := 0) ?_
  rintro _ rfl
  apply (jump0 (q := 4863) (off := 5728) pt rfl rfl).imp
  rintro _ ⟨p,rfl⟩
  exact ⟨p,(h.pc _).pc _,Protect.ofMem ((memPC _ _).trans (memPC _ _))⟩

theorem records_q (body : RecordBody) {k f o ln : Nat} (lim : k ≤ 16777216) (org : OrgOK k o)
    (n j : Nat) (eq : j+(n+1)=k) (s : MachineState) (pc : At 2939 s) (h : Live k f o ln j s)
    (consts : Consts s) :
    SegLe s (chargeRecords j (n+1)) (59*(n+1)) (fun v => At 4863 v ∧ Live k f o ln k v ∧ Protect s v) := by
  induction n generalizing j s with
  | zero =>
    have len : chargeRecords j (0+1) = 865+5*((572*j%64+572)/64)+2 := by
      unfold chargeRecords; omega
    rw [len]
    refine (record_step_q body pc h consts (by omega) lim org).bind (a := 2) (b := 0) ?_
    rintro t ⟨pt,ht,_,pr⟩
    have last : j+1=k := by omega
    rw [last] at ht
    exact (SegLe.ofSeg le_rfl (rec_last_q pt ht)).imp' (fun v ⟨a,b,c⟩ => ⟨a,b,pr.trans c⟩)
  | succ n ih =>
    have len : chargeRecords j (n+1+1) = 865+5*((572*j%64+572)/64)+(1+chargeRecords (j+1) (n+1)) := by
      unfold chargeRecords
      rw [show j+1+(n+1)=j+(n+1+1) by omega,show 572*(j+1)/64=572*j/64+(572*j%64+572)/64 by omega]
      have monotone : 572*(j+1)/64 ≤ 572*(j+(n+1+1))/64 := Nat.div_le_div_right (by omega)
      rw [show 572*(j+1)/64=572*j/64+(572*j%64+572)/64 by omega] at monotone
      omega
    rw [len,show 59*(n+1+1)=59+(0+59*(n+1)) by omega]
    refine (record_step_q body pc h consts (by omega) lim org).bind ?_
    rintro t ⟨pt,ht,ct,p1⟩
    refine (SegLe.ofSeg le_rfl (rec_more_q pt ht ct (by omega) lim)).bind ?_
    rintro x ⟨px,hx,cx,p2⟩
    exact (ih (j+1) (by omega) _ px hx cx).imp' (fun v ⟨a,b,c⟩ => ⟨a,b,p1.trans (p2.trans c)⟩)

/-- The queue clause, proven. -/
theorem recordsKeepQueue : RecordsKeepQueue := by
  intro k f o ln s pos lim org hf pc h
  refine (SegLe.ofSeg le_rfl (enter_q pc h)).bind (fun n hn => ?_)
  obtain ⟨pn,ln',cn,p1⟩ := hn
  have r := records_q record_body lim org (k-1) 0 (by omega) n pn ln' cn
  rw [show k-1+1 = k by omega] at r
  exact r.imp' (fun v ⟨a,b,c⟩ => ⟨a,b,qprice_protect (p1.trans c) f 8192 le_rfl (by omega)⟩)

/-- `P93.Machine.OpenRunsAt Artifact.submission 125642 66688`, unfolded. -/
theorem opening93_final :
    ∀ (trapdoor : Artifact.submission.scheme.Trapdoor) (positions : Positions) (result : Execution),
      result ∈ support (Artifact.submission.run .opening (trapdoor, positions)) → result.exit = .success ∧
      Artifact.submission.openingSucceeded result = true ∧ result.oracleCalls ≤ OPEN_BUDGET positions.card ∧
      (positions.card = BATCH → result.cycles ≤ 125642 ∧ (Artifact.submission.readProof result).length ≤ 66688) :=
  opening93 recordsKeepQueue

end C19B.Op
