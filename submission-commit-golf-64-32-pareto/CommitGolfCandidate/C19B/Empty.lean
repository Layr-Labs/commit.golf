import CommitGolfCandidate.C19B.Checker

/-! Exact ABI empty-batch paths for opening and checking. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000


open GradedParent GradedParent.C18Machine GradedTwoPermutation.Checker
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18 GradedParent.C8

abbrev oi := Artifact.submission.image .opening
def openWord (p : Nat) : Option Instruction :=
  if h : p < 10819 then decodeInstruction (Artifact.openingCode.get 32 ⟨p,h⟩) else none

theorem open_fetch {s : MachineState} {i : Instr} {p : Nat} (hp : At p s)
    (lt : p < 10819) (h : openWord p = some (.base i)) : fetch oi s = some (.base i) := by
  have g : (ArtifactEncoding.decode 32 Artifact.openingCode)[p]? = some
      (Artifact.openingCode.get 32 ⟨p,lt⟩) := by
    simp only [ArtifactEncoding.decode,List.getElem?_ofFn,lt,↓reduceDIte]
  unfold At at hp
  simp only [fetch,oi,Artifact.submission,hp,show 4096 ≤ 4096+4*p ∧ (4096+4*p)%4=0 by omega,
    show (4096+4*p-4096)/4=p by omega,g,and_self,↓reduceIte]
  simpa only [openWord,lt,↓reduceDIte] using h

def Ends (im : Image) (s : MachineState) (fuel k : Nat) (b : Bool) : Prop :=
  ∃ n : MachineState, regs n .x11 = 0 ∧
    execute im fuel s b = pure ⟨.success,n,k,0⟩

theorem push {s n : MachineState} {im : Image} {fuel k : Nat} {b : Bool} {i : Instr}
    (hi : fetch im s = some (.base i)) (ne : i ≠ .ECALL)
    (hc : instructionCycles (.base i) = 1)
    (hs : ordinaryStep s (.base i) = some n)
    (tail : Ends im n fuel k b) : Ends im s (fuel+1) (k+1) b := by
  obtain ⟨v,hv,h⟩ := tail
  refine ⟨v,hv,?_⟩
  rw [execute]
  split
  · rename_i e; rw [hi] at e; contradiction
  · rename_i e; rw [hi] at e; cases e; contradiction
  · rename_i j _ e
    rw [hi] at e; cases e
    simp only [hs,h,bind_pure_comp,map_pure,Execution.charge,hc,Nat.add_comm 1]

theorem empty_suffix {s : MachineState} {p : Nat} {im : Image} {b : Bool}
    (hp : At p s) (small : p < 6)
    (i₀ : ∀ v, At p v → fetch im v = some (.base (.ADDI .x11 .x0 0)))
    (i₁ : ∀ v, At (p+1) v → fetch im v = some (.base (.ADDI .x5 .x0 1)))
    (i₂ : ∀ v, At (p+2) v → fetch im v = some (.base (.ADDI .x10 .x0 0)))
    (i₃ : ∀ v, At (p+3) v → fetch im v = some (.base .ECALL))
    (fuel : Nat) : Ends im s (fuel+4) 4 b := by
  let u := execInstrBr s (.ADDI .x11 .x0 0)
  have hu : At (p+1) u := pc_next hp (by omega)
  let v := execInstrBr u (.ADDI .x5 .x0 1)
  have hv : At (p+2) v := pc_next hu (by omega)
  let w := execInstrBr v (.ADDI .x10 .x0 0)
  have hw : At (p+3) w := pc_next hv (by omega)
  apply push (n := u) (i₀ s hp) (by simp) rfl rfl
  apply push (n := v) (i₁ u hu) (by simp) rfl rfl
  apply push (n := w) (i₂ v hv) (by simp) rfl rfl
  refine ⟨w,rfl,?_⟩
  rw [execute,i₃ w hw]
  have tag : w.getReg .x5 = 1 := rfl
  have status : w.getReg .x10 = 0 := rfl
  simp [tag,status]

theorem zero_start {s : MachineState} {im : Image} {b : Bool} {f k : Nat} {u : BitVec 13}
    (pc : At 0 s) (hi : fetch im s = some (.base (.BNE .x16 .x0 u)))
    (x : s.getReg .x16 = 0)
    (tail : ∀ n, At 1 n → n.getReg .x17 = s.getReg .x17 → Ends im n f k b) :
    Ends im s (f+1) (k+1) b := by
  apply push (n := s.setPC (s.pc+4)) hi (by simp) rfl
    (by have x0 : s.getReg .x0 = 0 := rfl
        simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,x,x0])
  exact tail _ (pc_next pc (by decide)) rfl

theorem as_open (su : Submission) (d : su.scheme.Trapdoor) (p : Positions) :
    su.run .opening (d,p) =
      execute (su.image .opening) (su.steps .opening) (su.initialState .opening (d,p)) true := rfl

theorem open_empty_core (s : MachineState) (pc : At 0 s) (c : s.getReg .x16 = 0) (fuel : Nat) :
    Ends oi s (fuel+5) 5 true := by
  apply zero_start (u := 20) pc (open_fetch pc (by decide) rfl) c
  intro n hn _
  exact empty_suffix hn (by decide)
    (fun _ h => open_fetch h (by decide) rfl) (fun _ h => open_fetch h (by decide) rfl)
    (fun _ h => open_fetch h (by decide) rfl) (fun _ h => open_fetch h (by decide) rfl) _

theorem open_empty_run (d : Artifact.submission.scheme.Trapdoor) (p : Positions) (z : p.card = 0) :
    ∃ n : MachineState, regs n .x11 = 0 ∧ Artifact.submission.run .opening (d,p) =
      pure ⟨.success,n,5,0⟩ := by
  let s := Artifact.submission.initialState .opening (d,p)
  have pc : At 0 s := rfl
  have c : s.getReg .x16 = 0 := by change BitVec.ofNat 64 p.card = 0; rw [z]; rfl
  rw [as_open]
  exact open_empty_core s pc c 1099511627771

theorem open_empty (d : Artifact.submission.scheme.Trapdoor) (p : Positions) (z : p.card = 0)
    (e : Execution) (he : e ∈ support (Artifact.submission.run .opening (d,p))) :
    e.exit = .success ∧ Artifact.submission.openingSucceeded e = true ∧
    e.oracleCalls = 0 ∧ e.cycles = 5 ∧ Artifact.submission.readProof e = [] := by
  obtain ⟨n,a,h⟩ := open_empty_run d p z
  rw [h,support_pure,Set.mem_singleton_iff] at he; subst e
  have ok : Artifact.submission.openingSucceeded ⟨.success,n,5,0⟩ = true := by
    unfold regs at a
    simp [Submission.openingSucceeded,a]
  refine ⟨rfl,ok,rfl,rfl,?_⟩
  unfold regs at a
  simp [Submission.readProof,ok,a]

theorem check_empty_run (x : CheckInput) (z : x.positions.card = 0) (h : x.proof = []) :
    ∃ n : MachineState, Artifact.submission.run .check x = pure ⟨.success,n,6,0⟩ := by
  let s := Artifact.submission.initialState .check x
  have pc : At 0 s := rfl
  have c : s.getReg .x16 = 0 := by change BitVec.ofNat 64 x.positions.card = 0; rw [z]; rfl
  have l : s.getReg .x17 = 0 := by change BitVec.ofNat 64 x.proof.length = 0; rw [h]; rfl
  have valid : x.proof.length ≤ Artifact.submission.sizes.proof := by simp [h]
  have run : Artifact.submission.run .check x = execute image (1099511627770+6) s false := by
    simp only [Submission.run,valid,decide_true,ite_true]; rfl
  have g : Ends image s (1099511627770+6) 6 false := by
    apply zero_start (u := 28) pc (fetched pc rfl) c
    intro n hn e
    have a : n.getReg .x17 = 0 := e.trans l
    apply push (n := n.setPC (n.pc + signExtend13 8))
      (fetched hn (i := .BEQ .x17 .x0 8) rfl) (by simp) rfl
      (by have zero' : n.getReg .x0 = 0 := rfl
          simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,a,zero'])
    exact empty_suffix (p := 3) (s := n.setPC (n.pc + signExtend13 8))
      (pc_branch hn (signExtend13 8) rfl rfl) (by decide)
      (fun _ h => fetched h rfl) (fun _ h => fetched h rfl)
      (fun _ h => fetched h rfl) (fun _ h => fetched h rfl) _
  obtain ⟨n,_,eq⟩ := g
  exact ⟨n,run.trans eq⟩

theorem empty_accepts (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120)
    (z : p.card = 0) :
    (checkObservation Artifact.submission o (honestCheckInput o m p salts)).1.1.exit = .success := by
  have h : (honestCheckInput o m p salts).proof = [] := by
    simp only [honestCheckInput,view_eq,c4Builder120,c4Proof120,z,↓reduceIte]
  obtain ⟨n,eq⟩ := check_empty_run (honestCheckInput o m p salts) z h
  have erase := congrArg Prod.fst (check_record_erase o
    (Artifact.submission.run .check (honestCheckInput o m p salts)))
  dsimp only at erase
  unfold checkObservation
  rw [erase,eq,check_evaluation_pure]

end C19B
