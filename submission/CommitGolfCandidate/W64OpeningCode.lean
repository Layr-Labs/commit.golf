import CommitGolfCandidate.W64ReplayRow
import CommitGolfCandidate.W64CommonCode

namespace CommitGolfCandidate.W64.OpeningCode
open CommitGolf RiscvZkvm.Rv64 CommitGolf.Riscv TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
attribute [local irreducible] ArtifactEncoding.decode
set_option maxHeartbeats 4500000

/-- The prologue folds the 32 KiB pivot offset into x28. Each variant needs only
    one addition after scaling the position to point at pair 15. -/
def variantRest (v : Nat) : List Instr :=
  [.ANDI .x7 .x7 3840,.SLLI .x29 .x7 8,.ADD .x29 .x29 .x28,.SRLI .x2 .x7 3,.ADD .x2 (ReplayRow.centerReg (v/32)) .x2] ++
  ReplayRow.code (v/32) ReplayRow.init (ReplayRow.plan (v%32)) ++ [.JALR .x0 .x1 0]

def nop : Instr := .ADDI .x0 .x0 0
/-- Variants are 256 words apart. -/
def variant (v : Nat) : List Instr := variantRest v ++ List.replicate 137 nop

/-- Copy `c` of the unrolled loop: load the index and call the variant for its path bits. -/
def body (c : Nat) : List Instr :=
  [.LD .x7 .x17 (BitVec.ofNat 12 (8*c)),.ANDI .x29 .x7 504,.SLLI .x29 .x29 7,.ADD .x29 .x29 .x3,.JALR .x1 .x29 0]

/-- Unroll factor of the rebuild loop. -/
abbrev K : Nat := 128
/-- Word index of copy 0 of the loop body; copy `c` starts `5*c` words later. -/
abbrev A0 : Nat := 12501
/-- Words of the latch (`ADDI x17`, `BEQ` exit, `JAL` back) and of the epilogue. -/
abbrev L : Nat := A0+5*K
abbrev E : Nat := L+3
/-- Word index of variant 0 (4 KiB aligned, so one `LUI` makes its address). -/
abbrev V : Nat := 13312
/-- One past the last code word. -/
abbrev N : Nat := V+256*64

theorem N_eq : N=29696 := rfl
theorem A0_eq : A0=12501 := rfl

def copies : List Instr := (List.range K).flatMap body
def variants : List Instr := (List.range 64).flatMap variant

def latch : List Instr := [.ADDI .x17 .x17 1024,.BEQ .x17 .x31 8,.JAL .x0 2094584]

def prologue : List Instr :=
  [.BEQ .x16 .x0 680,.LUI .x9 34688,.ADD .x9 .x9 .x12,
   .ADDI .x17 .x13 0,.SLLI .x25 .x16 3,.ADD .x31 .x25 .x17,
   .LUI .x30 8,.ADDI .x4 .x10 0,
   .ADDI .x11 .x0 64,.ADDI .x13 .x0 0,
   .LUI .x6 131080,.ADD .x28 .x12 .x6,.ADDI .x28 .x28 2184,.LUI .x20 7,
   .LUI .x24 640,.LUI .x22 35456,.ADD .x8 .x9 .x24,.ADD .x24 .x24 .x24,
   .LUI .x19 1024,.ADD .x18 .x12 .x19,.ADD .x21 .x18 .x19,
   .LUI .x26 15360,.ADD .x26 .x26 .x18,.LUI .x27 7168,.ADD .x27 .x27 .x18,
   .LUI .x14 3072,.ADD .x14 .x14 .x18,.ANDI .x29 .x16 127,
   .LUI .x6 2,.LUI .x25 3,.LUI .x23 4,.LUI .x16 5,.LUI .x19 6,
   .LUI .x3 14]

/-- Batch-size dispatch: `x29 = card % 128` was masked in `prologue`; a multiple of `K` jumps to copy 0. -/
def dispatch : List Instr := [.BEQ .x29 .x0 552]

def oddOps : List Instr :=
  [.SLLI .x7 .x29 3,.ADD .x17 .x17 .x7,.ADDI .x17 .x17 3072,
   .SLLI .x29 .x29 2,.LUI .x7 13,.ADD .x7 .x7 .x29,.JALR .x0 .x7 332]

/-- Word index of the jump table; entry `m` jumps to copy `(K-m)%K`. -/
abbrev T : Nat := 12371
def jumpOff (m : Nat) : BitVec 21 := BitVec.ofNat 21 (4*(A0+5*((K-m)%K))+2^21-4*(T+m))
def jumpTable : List Instr := (List.range K).map fun m => .JAL .x0 (jumpOff m)

def emptyTail : List Instr := [.ADDI .x20 .x15 0,.JAL .x0 2047156]

/-- Rebuild the table pointer as (2^21 − 2) × 2^15. The first writer head
    supplies x12 and x13, and phase zero starts without a carry in x4. -/
def epilogue : List Instr := [.ADDI .x20 .x15 0,.ADDI .x21 .x15 0,.LUI .x26 1,.ADDI .x27 .x0 256,.ADDI .x10 .x0 1024,
  .ADDI .x11 .x0 200,.ADDI .x23 .x0 1,.LUI .x19 512,
  .ADDI .x2 .x19 4094,.SLLI .x2 .x2 15,
  .SLLI .x22 .x19 11,.ADDI .x19 .x19 132,.ADDI .x9 .x22 32,.ADD .x25 .x9 .x26,.LUI .x24 131072,.ADD .x24 .x25 .x24,
  .ADD .x22 .x22 .x24,.LUI .x8 65536,.ADD .x8 .x22 .x8,
  .LD .x31 .x22 8,.SD .x10 .x31 8,.LD .x31 .x22 16,.SD .x10 .x31 16,.LD .x31 .x22 24,.SD .x10 .x31 24,
  .JAL .x0 2060876]

def pad : List Instr := List.replicate (V-(E+26)) nop

abbrev appended := prologue ++ dispatch ++ oddOps ++ jumpTable ++ emptyTail ++ copies ++ latch ++ epilogue ++
  pad ++ variants

theorem shape : prologue.length=34 ∧ dispatch.length=1 ∧ oddOps.length=7 ∧
    jumpTable.length=K ∧ emptyTail.length=2 ∧ (variantRest 0).count .ECALL=30 ∧
    latch.length=3 ∧ epilogue.length=26 ∧ appended.length=N-12329 := by
  decide +kernel

theorem rest_length : ∀ v : Fin 64, (variantRest v.val).length=119 := by decide +kernel
theorem variant_length (v : Nat) (h : v<64) : (variant v).length=256 := by
  simp only [variant,List.length_append,List.length_replicate,rest_length ⟨v,h⟩]
theorem body_length (c : Nat) : (body c).length=5 := rfl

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

/-- Concatenating checked slices preserves every decoded instruction. -/
private theorem joinCheck {w : Nat} {xs ys : List Instr}
    (left : checkFrom w xs = true) (right : checkFrom (w+xs.length) ys = true) :
    checkFrom w (xs ++ ys) = true := by
  induction xs generalizing w with
  | nil => simpa using right
  | cons x xs ih =>
    simp only [checkFrom,Bool.and_eq_true] at left
    rw [List.cons_append,checkFrom,Bool.and_eq_true]
    refine ⟨left.1, ih left.2 ?_⟩
    rw [List.length_cons,show w+(xs.length+1)=w+1+xs.length by omega] at right
    exact right

private theorem splice {w n : Nat} {xs ys : List Instr}
    (left : checkFrom w xs = true) (next : w+xs.length=n) (right : checkFrom n ys = true) :
    checkFrom w (xs ++ ys) = true :=
  joinCheck left (by rw [next];exact right)

private def initSlice := prologue ++ dispatch ++ oddOps ++ jumpTable ++ emptyTail ++
    copies ++ latch ++ epilogue ++ pad
private theorem initOK : checkFrom 12329 initSlice=true := by decide +kernel
private theorem initNext : 12329+initSlice.length=13312 := by decide +kernel

private theorem ok0 : checkFrom 13312 ([0,1,2,3].flatMap variant)=true := by decide +kernel
private theorem to4 : 13312+([0,1,2,3].flatMap variant).length=14336 := by decide +kernel
private theorem ok4 : checkFrom 14336 ([4,5,6,7].flatMap variant)=true := by decide +kernel
private theorem to8 : 14336+([4,5,6,7].flatMap variant).length=15360 := by decide +kernel
private theorem ok8 : checkFrom 15360 ([8,9,10,11].flatMap variant)=true := by decide +kernel
private theorem to12 : 15360+([8,9,10,11].flatMap variant).length=16384 := by decide +kernel
private theorem ok12 : checkFrom 16384 ([12,13,14,15].flatMap variant)=true := by decide +kernel
private theorem to16 : 16384+([12,13,14,15].flatMap variant).length=17408 := by decide +kernel
private theorem ok16 : checkFrom 17408 ([16,17,18,19].flatMap variant)=true := by decide +kernel
private theorem to20 : 17408+([16,17,18,19].flatMap variant).length=18432 := by decide +kernel
private theorem ok20 : checkFrom 18432 ([20,21,22,23].flatMap variant)=true := by decide +kernel
private theorem to24 : 18432+([20,21,22,23].flatMap variant).length=19456 := by decide +kernel
private theorem ok24 : checkFrom 19456 ([24,25,26,27].flatMap variant)=true := by decide +kernel
private theorem to28 : 19456+([24,25,26,27].flatMap variant).length=20480 := by decide +kernel
private theorem ok28 : checkFrom 20480 ([28,29,30,31].flatMap variant)=true := by decide +kernel
private theorem to32 : 20480+([28,29,30,31].flatMap variant).length=21504 := by decide +kernel
private theorem ok32 : checkFrom 21504 ([32,33,34,35].flatMap variant)=true := by decide +kernel
private theorem to36 : 21504+([32,33,34,35].flatMap variant).length=22528 := by decide +kernel
private theorem ok36 : checkFrom 22528 ([36,37,38,39].flatMap variant)=true := by decide +kernel
private theorem to40 : 22528+([36,37,38,39].flatMap variant).length=23552 := by decide +kernel
private theorem ok40 : checkFrom 23552 ([40,41,42,43].flatMap variant)=true := by decide +kernel
private theorem to44 : 23552+([40,41,42,43].flatMap variant).length=24576 := by decide +kernel
private theorem ok44 : checkFrom 24576 ([44,45,46,47].flatMap variant)=true := by decide +kernel
private theorem to48 : 24576+([44,45,46,47].flatMap variant).length=25600 := by decide +kernel
private theorem ok48 : checkFrom 25600 ([48,49,50,51].flatMap variant)=true := by decide +kernel
private theorem to52 : 25600+([48,49,50,51].flatMap variant).length=26624 := by decide +kernel
private theorem ok52 : checkFrom 26624 ([52,53,54,55].flatMap variant)=true := by decide +kernel
private theorem to56 : 26624+([52,53,54,55].flatMap variant).length=27648 := by decide +kernel
private theorem ok56 : checkFrom 27648 ([56,57,58,59].flatMap variant)=true := by decide +kernel
private theorem to60 : 27648+([56,57,58,59].flatMap variant).length=28672 := by decide +kernel
private theorem ok60 : checkFrom 28672 ([60,61,62,63].flatMap variant)=true := by decide +kernel

/-- The full opening table, checked in fixed slices so that the kernel
does not have to retain the reductions for every instruction at once. -/
private theorem table : checkFrom 12329 appended=true := by
  change checkFrom 12329 (initSlice ++ variants)=true
  rw [variants,show List.range 64 =
    [0,1,2,3] ++ (
    [4,5,6,7] ++ (
    [8,9,10,11] ++ (
    [12,13,14,15] ++ (
    [16,17,18,19] ++ (
    [20,21,22,23] ++ (
    [24,25,26,27] ++ (
    [28,29,30,31] ++ (
    [32,33,34,35] ++ (
    [36,37,38,39] ++ (
    [40,41,42,43] ++ (
    [44,45,46,47] ++ (
    [48,49,50,51] ++ (
    [52,53,54,55] ++ (
    [56,57,58,59] ++ (
    [60,61,62,63]))))))))))))))) by decide +kernel]
  simp only [List.flatMap_append]
  exact splice initOK initNext
    (splice ok0 to4
    (splice ok4 to8
    (splice ok8 to12
    (splice ok12 to16
    (splice ok16 to20
    (splice ok20 to24
    (splice ok24 to28
    (splice ok28 to32
    (splice ok32 to36
    (splice ok36 to40
    (splice ok40 to44
    (splice ok44 to48
    (splice ok48 to52
    (splice ok52 to56
    (splice ok56 to60
    ok60)))))))))))))))

theorem fetchWord (w : Nat) (op : Instr) (lo : 12329≤w) (code : Manifest.decodeBase (word w)=some op)
    (s : MachineState) (pc : s.pc=wordPC w) : fetch (Artifact.submission.image .opening) s = some (.base op) := by
  have hw : w<N := by
    by_contra h
    have z : Manifest.decodeBase (0 : BitVec 32)=none := by decide
    unfold word at code;rw [dif_neg h,z] at code;cases code
  rw [fetched (Artifact.submission.image .opening) Artifact.openingCode rfl s _ hw (by simp only [N,V] at hw;omega) pc]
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
  have l : appended.length=N-12329 := shape.2.2.2.2.2.2.2.2
  have hl : j<appended.length := by omega
  exact fetchAt j _ (by rw [List.getElem?_eq_getElem hl];rfl) s pc

private theorem flat_get (f : Nat → List Instr) (m : Nat) (n : Nat) (len : ∀ c, c<n → (f c).length=m) :
    ∀ (c k : Nat), c<n → k<m → ((List.range n).flatMap f)[m*c+k]?=(f c)[k]? := by
  induction n with
  | zero => intro c k h;omega
  | succ n ih =>
    intro c k h hk
    rw [List.range_succ,List.flatMap_append]
    have lenp : ((List.range n).flatMap f).length=m*n := by
      clear ih h hk;induction n with
      | zero => simp
      | succ n ih2 =>
        rw [List.range_succ,List.flatMap_append,List.length_append,ih2 (fun c hc => len c (by omega))]
        simp [len n (by omega)];ring
    by_cases hc : c<n
    · rw [List.getElem?_append_left (by rw [lenp];nlinarith)];exact ih (fun c hc => len c (by omega)) c k hc hk
    · have : c=n := by omega
      subst this
      rw [List.getElem?_append_right (by rw [lenp];omega),lenp,show m*c+k-m*c=k by omega]
      simp

private theorem prefix_length : (prologue ++ dispatch ++ oddOps ++ jumpTable ++ emptyTail).length=A0-12329 := by
  decide +kernel
private theorem copies_length : copies.length=5*K := by decide +kernel
private theorem before_variants :
    (prologue ++ dispatch ++ oddOps ++ jumpTable ++ emptyTail ++ copies ++ latch ++ epilogue ++ pad).length=V-12329 := by
  decide +kernel

/-- Word `A0+5*c+k` holds instruction `k` of copy `c`. -/
theorem appended_body (c k : Nat) (hc : c<K) (hk : k<5) :
    appended[A0+5*c+k-12329]?=(body c)[k]? := by
  have e : appended=(prologue ++ dispatch ++ oddOps ++ jumpTable ++ emptyTail) ++ (copies ++ (latch ++ epilogue ++ pad ++ variants)) := by
    simp only [List.append_assoc]
  have pl := prefix_length
  have cl := copies_length
  simp only [A0,K] at hc pl cl ⊢
  rw [e,List.getElem?_append_right (by rw [pl];omega),pl,
    show 12501+5*c+k-12329-(12501-12329)=5*c+k by omega,List.getElem?_append_left (by rw [cl];omega)]
  exact flat_get body 5 K (fun c _ => body_length c) c k hc hk

/-- Word `V+256*v+k` holds instruction `k` of variant `v`. -/
theorem appended_variant (v k : Nat) (hv : v<64) (hk : k<119) :
    appended[V+256*v+k-12329]?=(variantRest v)[k]? := by
  have e : appended=(prologue ++ dispatch ++ oddOps ++ jumpTable ++ emptyTail ++ copies ++ latch ++ epilogue ++ pad) ++ variants := rfl
  have bv := before_variants
  simp only [V] at bv ⊢
  rw [e,List.getElem?_append_right (by rw [bv];omega),bv,
    show 13312+256*v+k-12329-(13312-12329)=256*v+k by omega]
  rw [variants,flat_get variant 256 64 variant_length v k hv (by omega),variant,
    List.getElem?_append_left (by rw [rest_length ⟨v,hv⟩];exact hk)]

theorem fetchBody (c k : Nat) (hc : c<K) (hk : k<5) (s : MachineState) (pc : s.pc=wordPC (A0+5*c+k)) :
    fetch (Artifact.submission.image .opening) s = some (.base ((body c)[k]?.getD .EBREAK)) := by
  apply fetchAt (A0+5*c+k-12329)
  · rw [appended_body c k hc hk,List.getElem?_eq_getElem (by rw [body_length];exact hk)];rfl
  · rw [pc];apply congrArg wordPC;simp only [A0];omega

theorem fetchVariant (v k : Nat) (hv : v<64) (hk : k<119) (s : MachineState) (pc : s.pc=wordPC (V+256*v+k)) :
    fetch (Artifact.submission.image .opening) s = some (.base ((variantRest v)[k]?.getD .EBREAK)) := by
  apply fetchAt (V+256*v+k-12329)
  · rw [appended_variant v k hv hk,List.getElem?_eq_getElem (by rw [rest_length ⟨v,hv⟩];exact hk)];rfl
  · rw [pc];apply congrArg wordPC;simp only [V];omega

theorem wpc_succ (a k : Nat) : wordPC a+BitVec.ofNat 64 (4*k)=wordPC (a+k) := by
  simp only [wordPC,Nat.mul_add,←Nat.add_assoc,BitVec.ofNat_add]

end CommitGolfCandidate.W64.OpeningCode
