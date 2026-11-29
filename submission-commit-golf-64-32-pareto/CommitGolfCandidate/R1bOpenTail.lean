import CommitGolfCandidate.R1bOpenRoute
namespace CommitGolfCandidate.R1b.Opening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Machine
open R1bPC (pcAt)

set_option maxRecDepth 8192
attribute [local irreducible] MachineState.setByte

private def price (ops : List Instr) := (ops.map (fun op=>instructionCycles (.base op))).sum

private theorem seqRun (s : MachineState) (idx : Nat) (ops : List Instr) (pc : s.pc=pcAt idx)
    (room : idx+ops.length≤12697) (code : Matches .opening idx ops)
    (valid : ∀ j (hj : j<ops.length),
      let t:=(ops.take j).foldl execInstrBr s
      ordinaryStep t (.base ops[j])=some (execInstrBr t ops[j]) ∧ t.pc=pcAt (idx+j)) :
    Runs .opening s (ops.foldl execInstrBr s) ops.length (price ops) := by
  induction ops generalizing idx s with
  | nil => exact Runs.refl _ _
  | cons op ops ih =>
    let t:=execInstrBr s op
    have first:=one (by change idx<12697;simp only [List.length_cons] at room;omega) pc op code.head (valid 0 (by simp)).1
    have good (j : Nat) (hj : j<ops.length) :
        let u:=(ops.take j).foldl execInstrBr t
        ordinaryStep u (.base ops[j])=some (execInstrBr u ops[j]) ∧ u.pc=pcAt (idx+1+j) := by
      obtain ⟨st,atPC⟩:=valid (j+1) (Nat.succ_lt_succ hj)
      refine ⟨st,?_⟩
      exact atPC.trans (congrArg pcAt (show idx+(j+1)=idx+1+j by omega))
    cases ops with
    | nil => simpa [price] using first
    | cons a rest =>
      have here := (good 0 (by simp)).2
      have tail:=ih (idx:=idx+1) (s:=t) here (by simp only [List.length_cons] at room ⊢;omega) code.tail good
      simpa [price,Nat.add_comm 1,List.foldl_cons] using first.trans tail

private def tagOps : List Instr :=
  [.SRLI .x7 .x11 5, .ADDI .x7 .x7 2104, .SB .x18 .x7 0,
   .LUI .x11 16, .ADD .x11 .x11 .x19]

/-- A long batch contains 117 to 128 frontier digests. Across this range,
shifting the byte length and subtracting 1992 recovers the digest count. -/
private theorem frontierCount (len : Nat) (hi : len ≤ 67840) (low : 67488 < len)
    (layout : ∃ count : Nat, len = 64000 + 30 * count) :
    (W len >>> 5) + signExtend12 2104 = W ((len - 64000) / 30) := by
  obtain ⟨count, length⟩ := layout
  have shifted : len / 32 = count + 1992 := by omega
  have frontier : (len - 64000) / 30 = count := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change (len % 2^64 / 32 + 18446744073709549624) % 2^64 = ((len - 64000) / 30) % 2^64
  rw [Nat.mod_eq_of_lt (by omega : len < 2^64), shifted, frontier,
    show count + 1992 + 18446744073709549624 = count + 2^64 by omega, Nat.add_mod_right]

theorem tagRun (s : MachineState) (len : Nat) (hi : len ≤ 67840) (low : 67488 < len)
    (layout : ∃ count : Nat, len = 64000 + 30 * count)
    (pc : s.pc = pcAt 12616) (l : s.getReg .x11 = W len) (ptr : s.getReg .x18 = W (proofBase+tagOffset len))
    (lowWord : s.getReg .x19=W (lowLength len)) :
    ∃ t, Runs .opening s t 5 5 ∧ t.pc = pcAt 12621 ∧ t.getReg .x11 = W (if len=67840 then 67488 else 67487) ∧
      Wrote s t (proofBase+tagOffset len) 1 (fun _ => BitVec.ofNat 8 ((len-64000)/30)) := by
  let t := tagOps.foldl execInstrBr s
  have tag : (s.getReg .x11 >>> 5) + signExtend12 2104 = W ((len-64000)/30) := by
    rw [l]; exact frontierCount len hi low layout
  have addr : s.getReg .x18+0=W (proofBase+tagOffset len) := (BitVec.add_zero _).trans ptr
  have safe : accessValid (s.getReg .x18+0) 1=true := by rw [addr];exact Safe.valid ⟨by unfold tagOffset;split <;> decide,Nat.mod_one _⟩
  have words : listed .opening 12616 tagOps := by decide
  have run:=seqRun s 12616 tagOps pc (by decide) (matchesListed words) (by
    intro j hj
    have b : j<5:=hj
    interval_cases j
    all_goals constructor
    all_goals first | rfl | (change (if accessValid (s.getReg .x18+0) 1 then some _ else none)=_;rw [safe]; rfl) |
      (simp [tagOps,List.foldl,execInstrBr,MachineState.setPC,pc,pcAt]))
  refine ⟨t,run,?_,?_,?_⟩
  · simp [t,tagOps,List.foldl,execInstrBr,MachineState.setPC,pc,pcAt]
  · have out : t.getReg .x11=65536#64+s.getReg .x19 := by
      simp (config:={decide:=true}) [t,tagOps,List.foldl,execInstrBr,MachineState.getReg,MachineState.setReg,
        MachineState.setPC,MachineState.setByte,MachineState.setMem]
    rw [out,lowWord];unfold lowLength;split <;> rfl
  · have effect:=storedFlag s (proofBase+tagOffset len) (BitVec.ofNat 8 ((len-64000)/30)) (by unfold tagOffset;split <;> decide)
    let u:=(tagOps.take 2).foldl execInstrBr s
    have loc : u.getReg .x18+signExtend12 0=W (proofBase+tagOffset len) := addr
    have lastValue : u.getReg .x7 = (s.getReg .x11 >>> 5) + signExtend12 2104 := by
      simp (config:={decide:=true}) [u,tagOps,List.foldl,execInstrBr,MachineState.getReg,
        MachineState.setReg,MachineState.setPC,signExtend12]
    have val : (u.getReg .x7).truncate 8=BitVec.ofNat 8 ((len-64000)/30) := by
      have number : u.getReg .x7=W ((len-64000)/30) := lastValue.trans tag
      exact (congrArg (BitVec.truncate 8) number).trans (BitVec.setWidth_ofNat_of_le (by decide : 8≤64) _)
    have actual : t.mem=(u.setByte (u.getReg .x18+signExtend12 0) ((u.getReg .x7).truncate 8)).mem := rfl
    rw [loc,val] at actual
    apply effect.mem
    exact actual.trans (by unfold MachineState.setByte MachineState.setMem MachineState.getMem;rfl)

def packedHaltState (s : MachineState) :=
  execInstrBr (execInstrBr s (.ADDI .x5 .x0 1)) (.ADDI .x10 .x0 0)

/-- The packed path returns directly after writing its tag and output length. -/
theorem packedHalt (s : MachineState) (pc : s.pc = pcAt 12621) (fuel : Nat) (coins : Bool) :
    execute (Code.image .opening) (3 + fuel) s coins =
      pure ⟨.success, packedHaltState s, 3, 0⟩ := by
  let armed := execInstrBr s (.ADDI .x5 .x0 1)
  have first := one (c := .opening) (n := 12621) (by decide) pc (.ADDI .x5 .x0 1)
    (by apply stood; decide) (show ordinaryStep s _ = some armed from rfl)
  have next : armed.pc = pcAt 12622 := by change s.pc + 4 = _; rw [pc]; rfl
  have second := one (c := .opening) (n := 12622) (by decide) next (.ADDI .x10 .x0 0)
    (by apply stood; decide) (show ordinaryStep armed _ = some (packedHaltState s) from rfl)
  have syscallPC : (packedHaltState s).pc = pcAt 12623 := by
    change (s.pc + 4) + 4 = _; rw [pc]; rfl
  have syscall : fetch (Code.image .opening) (packedHaltState s) = some (.base .ECALL) :=
    (fetched .opening 12623 (by decide) _ syscallPC).trans (by apply stood; decide)
  have prefixRun := (first.trans second) (fuel + 1) coins
  rw [show 3 + fuel = fuel + 1 + (1 + 1) by omega, prefixRun, show fuel + 1 = Nat.succ fuel by rfl,
    execute, syscall]
  simp [show (packedHaltState s).getReg .x5 = 1 by rfl,
    show (packedHaltState s).getReg .x10 = 0 by rfl, Execution.charge, instructionCycles]

def haltState (s : MachineState) :=
  execInstrBr (((execInstrBr s (.ADDI .x5 .x0 1)).setPC (pcAt 665))) (.ADDI .x10 .x0 0)

theorem halt (s : MachineState) (pc : s.pc=returnPC) (fuel : Nat) (coins : Bool) :
    execute (Code.image .opening) (4+fuel) s coins =
      pure ⟨.success,haltState s,4,0⟩ := by
  let t:=execInstrBr s (.ADDI .x5 .x0 1)
  let u:=t.setPC (pcAt 665)
  have oneA:=one (c:=.opening) (n:=12624) (by decide) pc (.ADDI .x5 .x0 1) (by apply stood; decide) (show ordinaryStep s _=some t from rfl)
  have pcT : t.pc=pcAt 12625 := by change s.pc+4=_;rw [pc] <;> rfl
  have oneB:=Codec.returnOpen t pcT
  have oneC:=one (c:=.opening) (n:=665) (by decide) (show u.pc=pcAt 665 from rfl) (.ADDI .x10 .x0 0)
    (by apply stood; decide) (show ordinaryStep u _=some (haltState s) from rfl)
  have run:=((oneA.trans oneB).trans oneC) (fuel+1) coins
  have pcH : (haltState s).pc=pcAt 666 := rfl
  have sys : fetch (Code.image .opening) (haltState s)=some (.base .ECALL) :=
    (fetched .opening 666 (by decide) _ pcH).trans (by apply stood; decide)
  rw [show 4+fuel=fuel+1+(1+1+1) by omega,run,show fuel+1=Nat.succ fuel by rfl,execute,sys]
  simp [show (haltState s).getReg .x5=1 by rfl,show (haltState s).getReg .x10=0 by rfl,Execution.charge,instructionCycles]
end CommitGolfCandidate.R1b.Opening
