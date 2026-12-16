import CommitGolfCandidate.ReconstructedCommitSchedule

/-! Costed fragments that also track the heap anchor x19.

The leaf loop's exit test compares the anchor x19 with x20, so the cost proof of the leaf
loop follows x19 as well as the selector x5 and x20. Straight-line chunks that never write
x19 keep it; the anchor rebases `ADDI x19,x19,imm` are separate single steps. -/

namespace CommitGolfCandidate.Reconstruction.CommitTrack
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp
open CommitControl CommitBlocks CommitSlices CommitSetup CommitSchedule

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
attribute [local irreducible] ArtifactEncoding.decode

def At19 (pc counter anchor : Word) (s : MachineState) : Prop :=
  At pc counter s ∧ s.getReg .x19 = anchor ∧ s.getReg .x14 = 4096#64

def keeps19 (i : Instr) : Bool :=
  match i with
  | .LUI rd _ | .ADDI rd _ _ | .ADDIW rd _ _ | .SLLI rd _ _
  | .ADD rd _ _ | .OR rd _ _ | .REMU rd _ _ | .LD rd _ _ | .LHU rd _ _ =>
    rd != .x5 && rd != .x20 && rd != .x19 && rd != .x14
  | .SB .. | .SH .. | .SW .. | .SD .. => true
  | _ => false

theorem keeps19_ordinary (i : Instr) (h : keeps19 i = true) : ordinary i = true := by
  cases i <;> simp_all [keeps19, ordinary]

theorem keeps19_anchor (s t : MachineState) (i : Instr) (allowed : keeps19 i = true)
    (step : ordinaryStep s (.base i) = some t) :
    t.getReg .x19 = s.getReg .x19 ∧ t.getReg .x14 = s.getReg .x14 := by
  have reg (rd : Reg) (value : Word) (h : rd ≠ .x19) (h' : rd ≠ .x14) :
      ((s.setReg rd value).setPC (s.pc+4)).getReg .x19 = s.getReg .x19 ∧
      ((s.setReg rd value).setPC (s.pc+4)).getReg .x14 = s.getReg .x14 := by
    cases rd <;> simp_all [MachineState.setReg, MachineState.getReg, MachineState.setPC]
  cases i <;> simp only [keeps19, Bool.and_eq_true, bne_iff_ne, Bool.false_eq_true] at allowed
  all_goals simp only [ordinaryStep] at step
  all_goals split at step <;> simp_all only [Option.some.injEq, reduceCtorEq]
  all_goals subst t
  all_goals first | exact reg _ _ allowed.1.2 allowed.2 | exact ⟨rfl,rfl⟩

theorem plain19 (im : Image) (pc counter anchor : Word) (op : Instr)
    (word : ∀ s : MachineState, s.pc = pc → fetch im s = some (.base op))
    (ok : keeps19 op = true) :
    Fragment im 1 (instructionCycles (.base op)) 0 (At19 pc counter anchor) (At19 (pc+4) counter anchor) := by
  intro s hs r hr
  have fetchOp := word s hs.1.1
  have notCall : op ≠ .ECALL := by intro h; subst op; cases ok
  have price : 1 ≤ instructionCycles (.base op) := by cases op <;> simp [instructionCycles]
  cases hop : ordinaryStep s (.base op) with
  | none =>
    have stop : execute im 1 s true = pure ⟨.failure,s,1,0⟩ := by
      cases op <;> simp_all [execute]
    rw [stop] at hr
    simp only [support_pure, Set.mem_singleton_iff] at hr
    subst r
    exact ⟨price,Nat.zero_le _,fun e => by cases e⟩
  | some next =>
    have pres := ordinary_preserves s next op (keeps19_ordinary op ok) hop
    have kept := keeps19_anchor s next op ok hop
    have anchor' : next.getReg .x19 = anchor ∧ next.getReg .x14 = 4096#64 :=
      ⟨kept.1.trans hs.2.1,kept.2.trans hs.2.2⟩
    rw [execute_ordinary_step im (.base op) s next 0 true fetchOp hop] at hr
    simp only [execute, pure_bind,support_pure,Set.mem_singleton_iff] at hr
    subst r; simp [Execution.charge]
    exact ⟨⟨pres.1.trans (congrArg (·+4) hs.1.1), pres.2.1.trans hs.1.2.1, pres.2.2.trans hs.1.2.2⟩,anchor'⟩

theorem public19 (im : Image) (pc counter anchor : Word)
    (word : ∀ s : MachineState, s.pc = pc → fetch im s = some (.base .ECALL)) :
    Fragment im 1 8 1 (At19 pc counter anchor) (At19 (pc+4) counter anchor) := by
  intro s hs r hr
  have base := public_step im pc counter word s hs.1 r hr
  refine ⟨base.1,base.2.1,fun e => ⟨base.2.2 e,?_⟩⟩
  rw [execute,word _ hs.1.1] at hr
  simp only [hs.1.2.1, ite_true] at hr
  cases o : oracleInput s with
  | none =>
    simp only [o,support_pure,Set.mem_singleton_iff] at hr
    subst r; cases e
  | some q =>
    simp only [o,mem_support_bind_iff] at hr
    obtain ⟨ans, _, hr⟩ := hr
    simp only [execute,pure_bind,support_pure,Set.mem_singleton_iff] at hr
    obtain ⟨_,rfl,rfl⟩ := hr
    have keep : ∀ (a : Word) (g : Reg), (writeOracleAnswer s a q ans).getReg g = s.getReg g := by
      intro a g; rcases q with x | (y | z) <;> exact writeBits_register ..
    exact ⟨(keep _ _).trans hs.2.1,(keep _ _).trans hs.2.2⟩

def price19 (w : BitVec 32) : Summary :=
  match decodeInstruction w with
  | some (.base .ECALL) => ⟨true,8,1⟩
  | some (.base op) => ⟨keeps19 op, instructionCycles (.base op),0⟩
  | _ => ⟨false,0,0⟩

theorem word19 {im : Image} (pc c p : Word) (w : BitVec 32)
    (read : ∀ s : MachineState, s.pc = pc → fetch im s = decodeInstruction w)
    (good : (price19 w).good = true) :
    Fragment im 1 (price19 w).cycles (price19 w).queries (At19 pc c p) (At19 (pc+4) c p) := by
  cases dec : decodeInstruction w with
  | none => simp [price19,dec] at good
  | some op =>
    have got := fun (s : MachineState) (h : s.pc = pc) => (read s h).trans dec
    cases op with
    | word op rd rs rt => simp [price19,dec] at good
    | sraiw rd rs sh => simp [price19,dec] at good
    | base op =>
      by_cases sys : op = .ECALL
      · subst op
        simpa only [price19,dec] using public19 im pc c p got
      · have ok : keeps19 op = true := by
          cases op <;> simp_all [price19]
        have cp : (price19 w).cycles = instructionCycles (.base op) := by cases op <;> simp_all [price19]
        have cq : (price19 w).queries = 0 := by cases op <;> simp_all [price19]
        rw [cp,cq]; exact plain19 im pc c p op got ok

def leaf19 (payload start : Nat) : Nat → Summary
  | 0 => emptySummary
  | n+1 => together (leaf19 payload start n)
      (price19 (BitVec.ofNat 32 (payload >>> (32*(start+n)))))

def summarize19 {n : Nat} (packed : Packed n) (lo hi : Nat) : Summary :=
  match packed with
  | .chunk _ payload => leaf19 payload lo (hi-lo)
  | @Packed.join l _ left right =>
      if hi ≤ l then summarize19 left lo hi
      else if l ≤ lo then summarize19 right (lo-l) (hi-l)
      else together (summarize19 left lo l) (summarize19 right 0 (hi-l))

private theorem one_chunk19 (im : Image) (payload baseIdx lo len : Nat) (c p : Word)
    (read : ∀ j < len, ∀ s : MachineState, s.pc = addr (baseIdx+lo+j) →
      fetch im s = decodeInstruction (BitVec.ofNat 32 (payload >>> (32*(lo+j)))))
    (good : (leaf19 payload lo len).good = true) :
    Fragment im len (leaf19 payload lo len).cycles (leaf19 payload lo len).queries
      (At19 (addr (baseIdx+lo)) c p) (At19 (addr (baseIdx+lo+len)) c p) := by
  induction len with
  | zero => exact empty im _
  | succ n ih =>
    simp only [leaf19,together,Bool.and_eq_true] at good
    obtain ⟨h1,h2⟩ := good
    have left := ih (fun j hj => read j (by omega)) h1
    have right := word19 (addr (baseIdx+lo+n)) c p _ (read n (by omega)) h2
    simpa only [Nat.add_succ,addr_next,leaf19,together] using compose left right

theorem sound19 (im : Image) {n : Nat} (pk : Packed n) (baseIdx lo hi : Nat) (c p : Word)
    (view : View im pk baseIdx) (ordered : lo ≤ hi) (bounded : hi ≤ n)
    (good : (summarize19 pk lo hi).good = true) :
    Fragment im (hi-lo) (summarize19 pk lo hi).cycles (summarize19 pk lo hi).queries
      (At19 (addr (baseIdx+lo)) c p) (At19 (addr (baseIdx+hi)) c p) := by
  induction pk generalizing baseIdx lo hi with
  | chunk n data =>
    have h := one_chunk19 im data baseIdx lo (hi-lo) c p (by
      intro j hj s pc
      exact view ⟨lo+j,by omega⟩ s (by simpa only [Nat.add_assoc] using pc)) good
    rwa [show baseIdx+lo+(hi-lo)=baseIdx+hi by omega] at h
  | @join l r left right ihl ihr =>
    have leftView : View im left baseIdx := by
      intro i s loc
      let j : Fin (l+r) := ⟨i.val,by have := i.isLt; omega⟩
      have h := view j s loc
      rw [get_join_left 32 left right j (show j.val < l from i.isLt)] at h
      exact h
    have rightView : View im right (baseIdx+l) := by
      intro i s loc
      let j : Fin (l+r) := ⟨l+i.val,by have := i.isLt; omega⟩
      have h := view j s (by simpa [j,Nat.add_assoc] using loc)
      rw [get_join_right _ _ _ _ (show ¬j.val<l by dsimp [j]; omega)] at h
      convert h using 1
      congr 3
      apply Fin.ext
      simp [j]
    simp only [summarize19] at good ⊢
    by_cases atLeft : hi ≤ l
    · simp only [atLeft,ite_true] at good ⊢
      exact ihl _ _ _ leftView ordered (by omega) good
    · simp only [atLeft,ite_false] at good ⊢
      by_cases atRight : l ≤ lo
      · simp only [atRight,ite_true] at good ⊢
        have h := ihr (baseIdx+l) (lo-l) (hi-l) rightView (by omega) (by omega) good
        rwa [show hi-l-(lo-l)=hi-lo by omega,show baseIdx+l+(lo-l)=baseIdx+lo by omega,
             show baseIdx+l+(hi-l)=baseIdx+hi by omega] at h
      · simp only [atRight,ite_false,together,Bool.and_eq_true] at good ⊢
        obtain ⟨lg,rg⟩ := good
        have first := ihl baseIdx lo l leftView (by omega) (by omega) lg
        have last := ihr (baseIdx+l) 0 (hi-l) rightView (by omega) (by omega) rg
        simp only [Nat.sub_zero,Nat.add_zero] at last
        rw [show baseIdx+l+(hi-l)=baseIdx+hi by omega] at last
        have h := compose first last
        rwa [show l-lo+(hi-l)=hi-lo by omega] at h

/-- A straight-line chunk that never writes x19, x20 or x5. -/
theorem line19 (a b cycles queries : Nat) (c p : Word) (ord : a ≤ b) (fin : b ≤ 259650)
    (receipt : summarize19 Artifact.commitCode a b = ⟨true,cycles,queries⟩) :
    Fragment im (b-a) cycles queries (At19 (addr a) c p) (At19 (addr b) c p) := by
  have h := sound19 im Artifact.commitCode 0 a b c p commit_view ord fin
    (show (summarize19 _ a b).good = true by rw [receipt])
  rw [receipt] at h
  simpa only [Nat.zero_add] using h

/-- One instruction with a stated effect. -/
theorem pure19 (i : Nat) (op : Instr) {P Q : MachineState → Prop}
    (pcP : ∀ s, P s → s.pc = addr i) (f : reads i op)
    (effect : ∀ s, P s → ordinaryStep s (.base op) = some (execInstrBr s op) ∧ Q (execInstrBr s op))
    (fee : instructionCycles (.base op) = 1) : Fragment im 1 1 0 P Q := by
  intro s hs r hr
  obtain ⟨step,post⟩ := effect s hs
  rw [execute_ordinary_step im _ s _ 0 true (f s (pcP s hs)) step] at hr
  simp only [execute,pure_bind,support_pure,Set.mem_singleton_iff] at hr
  subst r
  exact ⟨by simp [Execution.charge,fee], by rfl, fun _ => post⟩

/-- An anchor rebase `ADD x19,x19,x14` by the 4,096-byte window stride. -/
theorem stride19 (i : Nat) (c p : Word) (r : reads i (.ADD .x19 .x19 .x14)) :
    Fragment im 1 1 0 (At19 (addr i) c p) (At19 (addr (i+1)) c (p + 4096#64)) := by
  apply pure19 i (.ADD .x19 .x19 .x14) (fun s h => h.1.1) r _ rfl
  intro s hs
  refine ⟨rfl,⟨⟨(congrArg (·+4) hs.1.1).trans (addr_next i).symm,hs.1.2.1,hs.1.2.2⟩,?_,hs.2.2⟩⟩
  change s.getReg .x19 + s.getReg .x14 = _
  rw [hs.2.1,hs.2.2]

theorem beq19 (i j : Nat) (E p : Word) (off : BitVec 13) (r : reads i (.BEQ .x19 .x20 off))
    (tgt : addr i + signExtend13 off = addr j) :
    Fragment im 1 1 0 (At19 (addr i) E p) (At19 (if p = E then addr j else addr (i+1)) E p) := by
  apply pure19 i (.BEQ .x19 .x20 off) (fun s h => h.1.1) r _ rfl
  intro s hs
  refine ⟨rfl,?_⟩
  have e : execInstrBr s (.BEQ .x19 .x20 off) =
      if s.getReg .x19 == s.getReg .x20 then s.setPC (s.pc+signExtend13 off) else s.setPC (s.pc+4) := rfl
  rw [e,hs.2.1,hs.1.2.2]
  by_cases z : p = E
  · have t : (p == E) = true := by rw [z]; exact beq_self_eq_true E
    rw [if_pos t,if_pos z,hs.1.1,tgt]
    exact ⟨⟨rfl,hs.1.2.1,hs.1.2.2⟩,hs.2⟩
  · have t : (p == E) = false := beq_eq_false_iff_ne.mpr z
    rw [if_neg (show ¬((p == E) = true) by rw [t]; decide),if_neg z,addr_next,←hs.1.1]
    exact ⟨⟨rfl,hs.1.2.1,hs.1.2.2⟩,hs.2⟩

theorem jal19 (i j : Nat) (c p : Word) (offset : BitVec 21) (r : reads i (.JAL .x0 offset))
    (target : addr i + signExtend21 offset = addr j) :
    Fragment im 1 1 0 (At19 (addr i) c p) (At19 (addr j) c p) := by
  apply pure19 i (.JAL .x0 offset) (fun s h => h.1.1) r _ rfl
  intro s hs
  refine ⟨rfl,⟨⟨?_,hs.1.2.1,hs.1.2.2⟩,hs.2⟩⟩
  exact (congrArg (· + signExtend21 offset) hs.1.1).trans target

/-- A window rebase, with the anchor written as a base plus a running offset. -/
theorem strideK (i k : Nat) (c p : Word) (r : reads i (.ADD .x19 .x19 .x14)) :
    Fragment im 1 1 0 (At19 (addr i) c (p + BitVec.ofNat 64 k)) (At19 (addr (i+1)) c (p + BitVec.ofNat 64 (k+4096))) := by
  have h := stride19 i c (p + BitVec.ofNat 64 k) r
  rwa [show (4096#64) = BitVec.ofNat 64 4096 from rfl, BitVec.add_assoc,
    ← BitVec.ofNat_add] at h

/-- Leaving the x19-tracked world: forget the anchor. -/
theorem forget19 {im : Image} (pc c p : Word) : Fragment im 0 0 0 (At19 pc c p) (At pc c) := by
  intro s hs r hr
  simp only [execute, support_pure, Set.mem_singleton_iff] at hr
  subst r; simp [hs.1]

/-- The anchor-compare latch `ADD x19,x19,x14 ; BEQ x19,x20,exit ; JAL back`. The body moves the
anchor by `D` and the latch by 4,096; the loop leaves when the anchor reaches x20. -/
theorem loop19 (a b cycles queries D exit : Nat) (offset : BitVec 21) (off : BitVec 13) (c : Word)
    (body : ∀ p : Word, Fragment im (b-a) cycles queries (At19 (addr a) c p) (At19 (addr b) c (p + BitVec.ofNat 64 D)))
    (inc : reads b (.ADD .x19 .x19 .x14)) (br : reads (b+1) (.BEQ .x19 .x20 off))
    (exitAt : addr (b+1) + signExtend13 off = addr exit)
    (back : reads (b+2) (.JAL .x0 offset))
    (target : addr (b+2) + signExtend21 offset = addr a) :
    ∀ m P : Nat, P + (m+1)*(D+4096) < 2^64 → c = BitVec.ofNat 64 (P + (m+1)*(D+4096)) →
    Fragment im ((m+1)*(b-a+3)-1) ((m+1)*(cycles+3)-1) ((m+1)*queries)
      (At19 (addr a) c (BitVec.ofNat 64 P)) (At19 (addr exit) c c) := by
  have step (P : Nat) : BitVec.ofNat 64 P + BitVec.ofNat 64 D + 4096#64 =
      BitVec.ofNat 64 (P+(D+4096)) := by
    rw [show (4096#64) = BitVec.ofNat 64 4096 from rfl,BitVec.add_assoc,
      ←BitVec.ofNat_add,←BitVec.ofNat_add]
  intro m
  induction m with
  | zero =>
    intro P bound ce
    have hb := body (BitVec.ofNat 64 P)
    have hi := stride19 (b) c (BitVec.ofNat 64 P + BitVec.ofNat 64 D) inc
    rw [step P] at hi
    have hr := beq19 (b+1) exit c (BitVec.ofNat 64 (P+(D+4096))) off br exitAt
    have eq : BitVec.ofNat 64 (P+(D+4096)) = c := by rw [ce]; congr 1; omega
    rw [if_pos eq] at hr
    rw [eq] at hi hr
    have h := compose (compose hb hi) hr
    simpa [Nat.add_assoc] using h
  | succ m ih =>
    intro P bound ce
    have hb := body (BitVec.ofNat 64 P)
    have hi := stride19 (b) c (BitVec.ofNat 64 P + BitVec.ofNat 64 D) inc
    rw [step P] at hi
    have hr := beq19 (b+1) exit c (BitVec.ofNat 64 (P+(D+4096))) off br exitAt
    have ne : BitVec.ofNat 64 (P+(D+4096)) ≠ c := by
      rw [ce]; intro h
      have t := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at t
      rw [Nat.mod_eq_of_lt (by nlinarith),Nat.mod_eq_of_lt bound] at t
      nlinarith
    rw [if_neg ne] at hr
    have hj := jal19 (b+1+1) a c (BitVec.ofNat 64 (P+(D+4096))) offset back target
    have rest := ih (P+(D+4096)) (by nlinarith) (by rw [ce]; congr 1; ring)
    have h := compose (compose (compose (compose hb hi) hr) hj) rest
    have e1 : b - a + 1 + 1 + 1 + ((m + 1) * (b - a + 3) - 1) = (m + 1 + 1) * (b - a + 3) - 1 := by
      have h1 : (m+1+1)*(b-a+3) = (m+1)*(b-a+3) + (b-a+3) := by ring
      have : 0 < (m+1)*(b-a+3) := by positivity
      omega
    have e2 : cycles + 1 + 1 + 1 + ((m + 1) * (cycles + 3) - 1) = (m + 1 + 1) * (cycles + 3) - 1 := by
      have h1 : (m+1+1)*(cycles+3) = (m+1)*(cycles+3) + (cycles+3) := by ring
      have : 0 < (m+1)*(cycles+3) := by positivity
      omega
    have e3 : queries + 0 + 0 + 0 + (m + 1) * queries = (m + 1 + 1) * queries := by ring
    rw [e1,e2,e3] at h
    exact h

end CommitGolfCandidate.Reconstruction.CommitTrack
