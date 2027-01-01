import CommitGolfCandidate.C19B.OpenStep
import CommitGolfCandidate.C18.Machines

/-! The empty-batch opening path (copy of the opener half of `C19B/Empty.lean`, which also holds the
checker's empty path and imports the checker modules). Names carry a `g` prefix to stay apart from
`C19B/Empty.lean` in a common environment. -/
namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open GradedParent GradedParent.C18Machine

abbrev gOi := Artifact.submission.image .opening
def gOpenWord (p : Nat) : Option Instruction :=
  if h : p < 10819 then decodeInstruction (Artifact.openingCode.get 32 ⟨p,h⟩) else none

theorem gopen_fetch {s : MachineState} {i : Instr} {p : Nat} (hp : At p s)
    (lt : p < 10819) (h : gOpenWord p = some (.base i)) : fetch gOi s = some (.base i) := by
  have g : (ArtifactEncoding.decode 32 Artifact.openingCode)[p]? = some
      (Artifact.openingCode.get 32 ⟨p,lt⟩) := by
    simp only [ArtifactEncoding.decode,List.getElem?_ofFn,lt,↓reduceDIte]
  unfold At at hp
  simp only [fetch,gOi,Artifact.submission,hp,show 4096 ≤ 4096+4*p ∧ (4096+4*p)%4=0 by omega,
    show (4096+4*p-4096)/4=p by omega,g,and_self,↓reduceIte]
  simpa only [gOpenWord,lt,↓reduceDIte] using h

def GEnds (im : Image) (s : MachineState) (fuel k : Nat) (b : Bool) : Prop :=
  ∃ n : MachineState, regs n .x11 = 0 ∧
    execute im fuel s b = pure ⟨.success,n,k,0⟩

theorem gpush {s n : MachineState} {im : Image} {fuel k : Nat} {b : Bool} {i : Instr}
    (hi : fetch im s = some (.base i)) (ne : i ≠ .ECALL)
    (hc : instructionCycles (.base i) = 1)
    (hs : ordinaryStep s (.base i) = some n)
    (tail : GEnds im n fuel k b) : GEnds im s (fuel+1) (k+1) b := by
  obtain ⟨v,hv,h⟩ := tail
  refine ⟨v,hv,?_⟩
  rw [execute]
  split
  · rename_i e; rw [hi] at e; contradiction
  · rename_i e; rw [hi] at e; cases e; contradiction
  · rename_i j _ e
    rw [hi] at e; cases e
    simp only [hs,h,bind_pure_comp,map_pure,Execution.charge,hc,Nat.add_comm 1]

theorem gempty_suffix {s : MachineState} {p : Nat} {im : Image} {b : Bool}
    (hp : At p s) (small : p < 6)
    (i₀ : ∀ v, At p v → fetch im v = some (.base (.ADDI .x11 .x0 0)))
    (i₁ : ∀ v, At (p+1) v → fetch im v = some (.base (.ADDI .x5 .x0 1)))
    (i₂ : ∀ v, At (p+2) v → fetch im v = some (.base (.ADDI .x10 .x0 0)))
    (i₃ : ∀ v, At (p+3) v → fetch im v = some (.base .ECALL))
    (fuel : Nat) : GEnds im s (fuel+4) 4 b := by
  let u := execInstrBr s (.ADDI .x11 .x0 0)
  have hu : At (p+1) u := pc_next hp (by omega)
  let v := execInstrBr u (.ADDI .x5 .x0 1)
  have hv : At (p+2) v := pc_next hu (by omega)
  let w := execInstrBr v (.ADDI .x10 .x0 0)
  have hw : At (p+3) w := pc_next hv (by omega)
  apply gpush (n := u) (i₀ s hp) (by simp) rfl rfl
  apply gpush (n := v) (i₁ u hu) (by simp) rfl rfl
  apply gpush (n := w) (i₂ v hv) (by simp) rfl rfl
  refine ⟨w,rfl,?_⟩
  rw [execute,i₃ w hw]
  have tag : w.getReg .x5 = 1 := rfl
  have status : w.getReg .x10 = 0 := rfl
  simp [tag,status]

theorem gzero_start {s : MachineState} {im : Image} {b : Bool} {f k : Nat} {u : BitVec 13}
    (pc : At 0 s) (hi : fetch im s = some (.base (.BNE .x16 .x0 u)))
    (x : s.getReg .x16 = 0)
    (tail : ∀ n, At 1 n → n.getReg .x17 = s.getReg .x17 → GEnds im n f k b) :
    GEnds im s (f+1) (k+1) b := by
  apply gpush (n := s.setPC (s.pc+4)) hi (by simp) rfl
    (by have x0 : s.getReg .x0 = 0 := rfl
        simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,x,x0])
  exact tail _ (pc_next pc (by decide)) rfl

theorem gas_open (su : Submission) (d : su.scheme.Trapdoor) (p : Positions) :
    su.run .opening (d,p) =
      execute (su.image .opening) (su.steps .opening) (su.initialState .opening (d,p)) true := rfl

theorem gopen_empty_core (s : MachineState) (pc : At 0 s) (c : s.getReg .x16 = 0) (fuel : Nat) :
    GEnds gOi s (fuel+5) 5 true := by
  apply gzero_start (u := 32) pc (gopen_fetch pc (by decide) rfl) c
  intro n hn _
  exact gempty_suffix hn (by decide)
    (fun _ h => gopen_fetch h (by decide) rfl) (fun _ h => gopen_fetch h (by decide) rfl)
    (fun _ h => gopen_fetch h (by decide) rfl) (fun _ h => gopen_fetch h (by decide) rfl) _

theorem gopen_empty_run (d : Artifact.submission.scheme.Trapdoor) (p : Positions) (z : p.card = 0) :
    ∃ n : MachineState, regs n .x11 = 0 ∧ Artifact.submission.run .opening (d,p) =
      pure ⟨.success,n,5,0⟩ := by
  let s := Artifact.submission.initialState .opening (d,p)
  have pc : At 0 s := rfl
  have c : s.getReg .x16 = 0 := by change BitVec.ofNat 64 p.card = 0; rw [z]; rfl
  rw [gas_open]
  exact gopen_empty_core s pc c 1099511627771

theorem gopen_empty (d : Artifact.submission.scheme.Trapdoor) (p : Positions) (z : p.card = 0)
    (e : Execution) (he : e ∈ support (Artifact.submission.run .opening (d,p))) :
    e.exit = .success ∧ Artifact.submission.openingSucceeded e = true ∧
    e.oracleCalls = 0 ∧ e.cycles = 5 ∧ Artifact.submission.readProof e = [] := by
  obtain ⟨n,a,h⟩ := gopen_empty_run d p z
  rw [h,support_pure,Set.mem_singleton_iff] at he; subst e
  have ok : Artifact.submission.openingSucceeded ⟨.success,n,5,0⟩ = true := by
    unfold regs at a
    simp [Submission.openingSucceeded,a]
  refine ⟨rfl,ok,rfl,rfl,?_⟩
  unfold regs at a
  simp [Submission.readProof,ok,a]

end C19B.Op
