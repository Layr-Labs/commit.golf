import CommitGolfCandidate.C19B.Safe

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Segments of the opening image. The accounting is exact. Fuel is decremented
by steps, with cycles as a safe upper bound on the number of steps. -/

abbrev im := Artifact.submission.image .opening
def atWord (j : Nat) : Option Instr :=
  if h : j < 10819 then
    match decodeInstruction (Artifact.openingCode.get 32 ⟨j,h⟩) with
    | some (.base i) => some i
    | _ => none
  else none

theorem fetchO {s : MachineState} {p : Nat} {i : Instr}
    (pc : At p s) (op : atWord p = some i) : fetch im s = some (.base i) := by
  unfold atWord at op
  split at op
  · rename_i lt
    have g : (ArtifactEncoding.decode 32 Artifact.openingCode)[p]? = some
        (Artifact.openingCode.get 32 ⟨p,lt⟩) := by
      simp only [ArtifactEncoding.decode,List.getElem?_ofFn,lt,↓reduceDIte]
    unfold At at pc
    simp only [fetch,im,Artifact.submission,pc,
      show 4096 ≤ 4096+4*p ∧ (4096+4*p)%4=0 by omega,
      show (4096+4*p-4096)/4=p by omega,g,and_self,↓reduceIte]
    split at op
    · rename_i j e; cases op; exact e
    contradiction
  contradiction

def covers : Nat → List Instr → Bool
  | _, [] => true
  | p, i::is => decide (atWord p = some i) && covers (p+1) is

theorem covers_append (p : Nat) (l r : List Instr) :
    covers p (l++r) = true ↔ covers p l = true ∧ covers (p+l.length) r = true := by
  induction l generalizing p with
  | nil => simp [covers]
  | cons i l ih =>
    simp only [List.cons_append,covers,Bool.and_eq_true,ih,List.length_cons,and_assoc]
    rw [show p+1+l.length=p+(l.length+1) by omega]

theorem covers_at {p : Nat} {i : Instr} {l : List Instr} (h : covers p (i::l) = true) :
    atWord p = some i ∧ covers (p+1) l = true := by simpa only [covers,Bool.and_eq_true,decide_eq_true_eq] using h

def Seg (s : MachineState) (c q : Nat) (post : MachineState → Prop) : Prop :=
  ∀ enable f, c ≤ f → ∀ e ∈ support (execute im f s enable),
    ∃ n g z, post n ∧ f ≤ g+c ∧ z ∈ support (execute im g n enable) ∧ e = z.charge c q

variable {s t : MachineState} {c q a b : Nat} {P Q : MachineState → Prop}

theorem Seg.refl (h : P s) : Seg s 0 0 P := by
  intro enable f _ e he
  exact ⟨s,f,e,h,le_rfl,he,by simp [Execution.charge]⟩

theorem Seg.bind (h : Seg s c q P) (k : ∀ n, P n → Seg n a b Q) :
    Seg s (c+a) (q+b) Q := by
  intro enable f hf e he
  obtain ⟨n,g,z,hn,hg,hz,rfl⟩ := h enable f (by omega) e he
  obtain ⟨v,d,r,hv,hd,hr,rfl⟩ := k n hn enable g (by omega) z hz
  exact ⟨v,d,r,hv,by omega,hr,by simp [Execution.charge,Nat.add_assoc]⟩

theorem Seg.imp (h : Seg s c q P) (k : ∀ n, P n → Q n) : Seg s c q Q := by
  intro enable f hf e he
  obtain ⟨n,g,z,hn,hg,hz,rfl⟩ := h enable f hf e he
  exact ⟨n,g,z,k n hn,hg,hz,rfl⟩

theorem ord {p : Nat} {i : Instr} (pc : At p s) (op : atWord p = some i)
    (ne : i ≠ .ECALL) (st : ordinaryStep s (.base i) = some t)
    (cost : instructionCycles (.base i) = c) (pos : 1 ≤ c) (h : P t) :
    Seg s c 0 P := by
  intro enable f hf e he
  cases f with
  | zero => omega
  | succ f =>
    have act := fetchO pc op
    simp only [execute] at he
    split at he
    · rename_i eq; rw [act] at eq; contradiction
    · rename_i eq; rw [act] at eq; cases eq; contradiction
    · rename_i j _ eq
      rw [act] at eq; cases eq
      simp only [st,mem_support_bind_iff,support_pure,Set.mem_singleton_iff,cost] at he
      obtain ⟨z,hz,rfl⟩ := he
      exact ⟨t,f,z,h,by omega,hz,rfl⟩

def seq (s : MachineState) (l : List Instr) := l.foldl execInstrBr s

def linearOK : MachineState → List Instr → Prop
  | _, [] => True
  | s, i :: is => i ≠ .ECALL ∧ ordinaryStep s (.base i) = some (execInstrBr s i) ∧
       (execInstrBr s i).pc = s.pc + 4 ∧ 1 ≤ instructionCycles (.base i) ∧
       linearOK (execInstrBr s i) is

def price : List Instr → Nat
  | [] => 0
  | i :: is => instructionCycles (.base i) + price is

theorem straight {p : Nat} {l : List Instr} (pc : At p s) (code : covers p l = true)
    (ok : linearOK s l) : Seg s (price l) 0 (fun n => At (p+l.length) n ∧ n = seq s l) := by
  induction l generalizing p s with
  | nil => exact .refl ⟨pc,rfl⟩
  | cons i l ih =>
    obtain ⟨op,cov⟩ := covers_at code
    have bound : p < 10819 := by
      by_contra h
      simp [atWord,h] at op
    rw [linearOK] at ok
    obtain ⟨ne,step,ap,lt,rest⟩ := ok
    have pc' : At (p+1) (execInstrBr s i) := by unfold At; rw [ap]; exact pc_next pc (by omega)
    have g := ord (P := fun n => n = execInstrBr s i) pc op ne step rfl lt rfl
    refine g.bind (a := price l) (b := 0) ?_
    intro n eq; subst n
    rw [List.length_cons,show p+(l.length+1)=p+1+l.length by omega]
    exact ih pc' cov rest

end C19B.Op
