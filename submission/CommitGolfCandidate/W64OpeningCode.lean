import CommitGolfCandidate.W64CommonCode

namespace CommitGolfCandidate.W64.OpeningCode
open CommitGolf RiscvZkvm.Rv64 CommitGolf.Riscv TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
attribute [local irreducible] ArtifactEncoding.decode
set_option maxHeartbeats 600000

inductive ShiftOp | slli (k : Nat) | srli (k : Nat) | none

def stage (n : Nat) (base : Reg) (sh : ShiftOp) (back : Nat) (last : Bool := false) : List Instr :=
  let shiftOps : List Instr := match sh with
    | .slli k => [.SLLI .x29 .x7 (BitVec.ofNat 6 k), .ADD .x12 base .x29]
    | .srli k => [.SRLI .x29 .x7 (BitVec.ofNat 6 k), .ADD .x12 base .x29]
    | .none => [.ADD .x12 base .x7]
  let setup : List Instr := (if back=0 then [] else [.ADDI .x10 .x12 (BitVec.ofNat 12 (4096-back))]) ++
    shiftOps ++ (if last then [.ADDI .x21 .x21 8] else [])
  let mask : List Instr := if back=0 then [] else [.SH .x12 .x0 30]
  let move : Instr := if back=0 then .ADD .x10 .x10 .x30 else .ADDI .x10 .x10 64
  setup ++ (List.range n).flatMap fun j =>
    [.ECALL] ++ mask ++ (if j+1<n then [move,.ADDI .x12 .x12 32] else [])

/-- The loop body after its index load; identical in every copy. -/
def bodyRest : List Instr :=
  [.ANDI .x7 .x7 3840,.SLLI .x10 .x7 8,.ADD .x10 .x10 .x28] ++
  stage 32 .x26 (.slli 2) 0 ++ stage 16 .x27 (.slli 1) 992 ++ stage 8 .x14 .none 480 ++
  stage 4 .x21 (.srli 1) 224 ++ stage 2 .x18 (.srli 2) 96

def body (c : Nat) : List Instr := .LD .x7 .x17 (BitVec.ofNat 12 (8*c)) :: bodyRest

/-- Unroll factor of the rebuild loop. -/
abbrev K : Nat := 128
/-- Word index of copy 0 of the loop body; copy `c` starts `223*c` words later. -/
abbrev A0 : Nat := 12493
/-- Words of the latch (`ADDI x17`, `BEQ` exit, `JAL` back) and of the epilogue. -/
abbrev L : Nat := A0+223*K
abbrev E : Nat := L+3
/-- One past the last code word. -/
abbrev N : Nat := E+11

theorem N_eq : N=41051 := rfl
theorem A0_eq : A0=12493 := rfl

def copies : List Instr := (List.range K).flatMap body

def latch : List Instr := [.ADDI .x17 .x17 1024,.BEQ .x17 .x31 8,.JAL .x0 1982968]

def deadHead : List Instr := [.BEQ .x16 .x0 1116]

def prologue : List Instr :=
  [.BEQ .x16 .x0 644,.ADDI .x9 .x12 0,.ADDI .x8 .x13 0,
   .ADDI .x17 .x13 0,.SLLI .x25 .x16 3,.ADD .x31 .x25 .x17,
   .SRLI .x30 .x10 1,
   .ADDI .x11 .x0 64,.ADDI .x13 .x0 0,
   .LUI .x6 131072,.ADD .x24 .x12 .x6,.ADDI .x28 .x24 136,
   .SLLI .x6 .x6 3,.ADD .x22 .x24 .x6,.ADDI .x23 .x0 1,
   .LUI .x19 1024,.ADD .x18 .x12 .x19,.ADD .x21 .x18 .x19,
   .LUI .x26 15360,.ADD .x26 .x26 .x18,.LUI .x27 7168,.ADD .x27 .x27 .x18,
   .LUI .x14 3072,.ADD .x14 .x14 .x18]

/-- Batch-size dispatch: a multiple of `K` jumps to copy 0; otherwise `oddOps` moves the index cursor
back by 8 bytes per skipped copy and jumps through `jumpTable` into copy `(K - card%K) % K`. -/
def dispatch : List Instr := [.ANDI .x29 .x16 127,.BEQ .x29 .x0 552]

def oddOps : List Instr :=
  [.SLLI .x7 .x29 3,.ADD .x17 .x17 .x7,.ADDI .x17 .x17 3072,
   .SLLI .x29 .x29 2,.LUI .x7 13,.ADD .x7 .x7 .x29,.JALR .x0 .x7 300]

/-- Word index of the jump table; entry `m` jumps to copy `(K-m)%K`. -/
abbrev T : Nat := 12363
def jumpOff (m : Nat) : BitVec 21 := BitVec.ofNat 21 (4*(A0+223*((K-m)%K))+2^21-4*(T+m))
def jumpTable : List Instr := (List.range K).map fun m => .JAL .x0 (jumpOff m)

def emptyTail : List Instr := [.ADDI .x20 .x15 0,.JAL .x0 2047188]

def epilogue : List Instr := [.ADDI .x20 .x15 0,.ADDI .x21 .x15 0,.LUI .x26 1,.ADDI .x27 .x0 256,.ADDI .x10 .x0 1024,
  .ADDI .x12 .x0 1536,.ADDI .x11 .x0 200,.ADDI .x13 .x0 1,.ADDI .x4 .x0 4095,.ADDI .x14 .x8 0,.JAL .x0 1935880]

abbrev appended := deadHead ++ prologue ++ dispatch ++ oddOps ++ jumpTable ++ emptyTail ++ copies ++ latch ++ epilogue

theorem shape : deadHead.length=1 ∧ prologue.length=24 ∧ dispatch.length=2 ∧ oddOps.length=7 ∧
    jumpTable.length=K ∧ emptyTail.length=2 ∧ (body 0).count .ECALL=62 ∧
    latch.length=3 ∧ epilogue.length=11 ∧ appended.length=N-12329 := by
  decide +kernel

theorem rest_length : bodyRest.length=222 := by decide +kernel
theorem body_length (c : Nat) : (body c).length=223 := by
  simp only [body,List.length_cons,rest_length]

/-- Code word `w`, or zero past the end. -/
def word (w : Nat) : BitVec 32 := if h : w<N then Artifact.openingCode.get 32 ⟨w,h⟩ else 0

/-- Linear check that the code words from `w` on decode to `ops`. -/
def checkFrom : Nat → List Instr → Bool
  | _, [] => true
  | w, op :: rest => Manifest.decodeBase (word w) == some op && checkFrom (w+1) rest

theorem checkFrom_get : ∀ (ops : List Instr) (w : Nat), checkFrom w ops=true →
    ∀ i (h : i<ops.length), Manifest.decodeBase (word (w+i))=some ops[i]
  | [], _, _, i, h => absurd h (by simp)
  | op :: rest, w, ok, i, h => by
    simp only [checkFrom,Bool.and_eq_true,beq_iff_eq] at ok
    cases i with
    | zero => simpa using ok.1
    | succ i =>
      have := checkFrom_get rest (w+1) ok.2 i (by simpa using h)
      simpa [show w+(i+1)=w+1+i by omega] using this

private theorem table : checkFrom 12329 appended=true := by decide +kernel

theorem fetchWord (w : Nat) (op : Instr) (lo : 12329≤w) (code : Manifest.decodeBase (word w)=some op)
    (s : MachineState) (pc : s.pc=wordPC w) : fetch (Artifact.submission.image .opening) s = some (.base op) := by
  have hw : w<N := by
    by_contra h
    have z : Manifest.decodeBase (0 : BitVec 32)=none := by decide
    unfold word at code;rw [dif_neg h,z] at code;cases code
  rw [fetched (Artifact.submission.image .opening) Artifact.openingCode rfl s _ hw (by simp only [N,E,L,A0,K] at hw;omega) pc]
  simp only [word,dite_eq_left hw] at code
  unfold Manifest.decodeBase at code
  cases eq : decodeInstruction (Artifact.openingCode.get 32 ⟨w,hw⟩) with
  | none => simp [eq] at code
  | some instr => cases instr <;> simp_all

theorem fetchAt (j : Nat) (op : Instr) (h : appended[j]?=some op) (s : MachineState)
    (pc : s.pc=wordPC (12329+j)) : fetch (Artifact.submission.image .opening) s = some (.base op) := by
  have hj : j<appended.length := by
    by_contra c;rw [List.getElem?_eq_none (by omega)] at h;cases h
  have e := checkFrom_get appended 12329 table j hj
  rw [List.getElem?_eq_getElem hj] at h;cases h
  exact fetchWord _ _ (by omega) e s pc

theorem fetchAppended (j : Nat) (hj : j<N-12329) (s : MachineState) (pc : s.pc=wordPC (12329+j)) :
    fetch (Artifact.submission.image .opening) s = some (.base (appended[j]?.getD .EBREAK)) := by
  have l : appended.length=N-12329 := shape.2.2.2.2.2.2.2.2.2
  have hl : j<appended.length := by omega
  exact fetchAt j _ (by rw [List.getElem?_eq_getElem hl];rfl) s pc

private theorem flat_get (f : Nat → List Instr) (len : ∀ c, (f c).length=223) :
    ∀ (n c k : Nat), c<n → k<223 → ((List.range n).flatMap f)[223*c+k]?=(f c)[k]?
  | 0, _, _, h, _ => absurd h (by omega)
  | n+1, c, k, h, hk => by
    rw [List.range_succ,List.flatMap_append]
    have lenp : ((List.range n).flatMap f).length=223*n := by
      clear h hk;induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ,List.flatMap_append,List.length_append,ih];simp [len];ring
    by_cases hc : c<n
    · rw [List.getElem?_append_left (by rw [lenp];nlinarith)];exact flat_get f len n c k hc hk
    · have : c=n := by omega
      subst this
      rw [List.getElem?_append_right (by rw [lenp];omega),lenp,show 223*c+k-223*c=k by omega]
      simp

/-- Word `A0+223*c+k` holds instruction `k` of copy `c`. -/
theorem appended_body (c k : Nat) (hc : c<K) (hk : k<223) :
    appended[A0+223*c+k-12329]?=(body c)[k]? := by
  have pre : (deadHead ++ prologue ++ dispatch ++ oddOps ++ jumpTable ++ emptyTail).length=A0-12329 := by decide +kernel
  have e : appended=(deadHead ++ prologue ++ dispatch ++ oddOps ++ jumpTable ++ emptyTail) ++ (copies ++ (latch ++ epilogue)) := by
    simp only [List.append_assoc]
  simp only [A0,K] at hc pre ⊢
  rw [e,List.getElem?_append_right (by omega),pre,show 12493+223*c+k-12329-(12493-12329)=223*c+k by omega,
    List.getElem?_append_left (by
      have : copies.length=223*128 := by decide +kernel
      rw [this];nlinarith)]
  exact flat_get body body_length K c k hc hk

theorem fetchBody (c k : Nat) (hc : c<K) (hk : k<223) (s : MachineState) (pc : s.pc=wordPC (A0+223*c+k)) :
    fetch (Artifact.submission.image .opening) s = some (.base ((body c)[k]?.getD .EBREAK)) := by
  apply fetchAt (A0+223*c+k-12329)
  · rw [appended_body c k hc hk,List.getElem?_eq_getElem (by rw [body_length];exact hk)];rfl
  · rw [pc];apply congrArg wordPC;simp only [A0];omega

/-- Word `A0+223*c+1+k` holds instruction `k` of the copy-independent body. -/
theorem fetchRest (c k : Nat) (hc : c<K) (hk : k<222) (s : MachineState) (pc : s.pc=wordPC (A0+223*c+1+k)) :
    fetch (Artifact.submission.image .opening) s = some (.base (bodyRest[k]?.getD .EBREAK)) :=
  fetchBody c (k+1) hc (by omega) s (by rw [pc,show A0+223*c+1+k=A0+223*c+(k+1) by omega])

theorem wpc_succ (a k : Nat) : wordPC a+BitVec.ofNat 64 (4*k)=wordPC (a+k) := by
  simp only [wordPC,Nat.mul_add,←Nat.add_assoc,BitVec.ofNat_add]

end CommitGolfCandidate.W64.OpeningCode
