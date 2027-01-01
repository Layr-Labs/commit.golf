import CommitGolfCandidate.W64CommonCode
import CommitGolfCandidate.W64UpperMask
import CommitGolfCandidate.GradedReference.C7Tag.GPaths

/-! # W64-C7+d14+d8 hardened upper commit loop (`[218238..222215) → 259722`)

Replaces `W64`'s `d=14..8` unrolled levels (`41,484` words `[218238..259722)`) with
`5,143` words (`d=14..9` `unroll=64/32` + `d=8` `unroll=16` signed-offset folded loops implementing `C7Tag` `H := Fin 7`):
- `d=14`: `16384` nodes (`unroll=64`, `256` groups), `k=3`,  `b=235`, `firstTag=16`, `contTag=272`, `mask=0x07ff`
- `d=13`: `8192`  nodes (`unroll=64`, `128` groups), `k=3`,  `b=235`, `firstTag=15`, `contTag=271`, `mask=0x07ff`
- `d=12`: `4096`  nodes (`unroll=64`, `64` groups), `k=6`,  `b=233`, `firstTag=14`, `contTag=270`, `mask=0x01ff`
- `d=11`: `2048`  nodes (`unroll=32`, `64`  groups), `k=12`, `b=231`, `firstTag=13`, `contTag=269`, `mask=0x007f`
- `d=10`: `1024`  nodes (`unroll=32`, `32`  groups), `k=17`, `b=230`, `firstTag=12`, `contTag=268`, `mask=0x003f`
- `d=9`:  `512`   nodes (`unroll=32`, `16`  groups), `k=17`, `b=230`, `firstTag=11`, `contTag=267`, `mask=0x003f`
- `d=8`:  `256`   nodes (`unroll=16`, `16`  groups), `k=24`, `b=229`, `firstTag=10`, `contTag=266`, `mask=0x001f`

Total patch cost: `1,503,547` cycles, `155,136` oracle calls (`-64,992` cycles vs `1,569,556`).
Scratch buffer is `[0..64)` (disjoint from message `[4096..]`, root, trapdoor, indices, values, proof).
-/
namespace CommitGolfCandidate.W64C7.UpperHard
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open GradedParent.C2.T

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits

/-- Level specification in commit execution order (`d = 14, 13, 12, 11, 10, 9, 8`). -/
structure Spec where
  d : Nat
  cnt : Nat
  k : Nat
  b : Nat
  h : H
  unroll : Nat
  startPC : Nat
  mask : Nat
  deriving DecidableEq

def specs : List Spec := [
  ⟨14, 16384,  3, 235, ⟨6, by decide⟩, 64, 218245, 0x07ff⟩,
  ⟨13,  8192,  3, 235, ⟨5, by decide⟩, 64, 218960, 0x07ff⟩,
  ⟨12,  4096,  6, 233, ⟨4, by decide⟩, 64, 219675, 0x01ff⟩,
  ⟨11,  2048, 12, 231, ⟨3, by decide⟩, 32, 220582, 0x007f⟩,
  ⟨10,  1024, 17, 230, ⟨2, by decide⟩, 32, 221233, 0x003f⟩,
  ⟨ 9,   512, 17, 230, ⟨1, by decide⟩, 32, 222044, 0x003f⟩,
  ⟨ 8,   256, 24, 229, ⟨0, by decide⟩, 16, 222855, 0x001f⟩
]

theorem specs_match_c7 : ∀ s ∈ specs, k s.h = s.k ∧ b s.h = s.b ∧ s.mask = 2^(s.b - 224) - 1 ∧
    s.cnt = 2^s.d ∧ s.cnt % s.unroll = 0 ∧ (s.unroll = 64 ∨ s.unroll = 32 ∨ s.unroll = 16) := by
  intro s hs
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def iterLen (s : Spec) : Nat := 8 + s.k
def iterCycles (s : Spec) : Nat := 8 + 8 * s.k
def levelCycles (s : Spec) : Nat := 7 + (s.cnt / s.unroll) * (s.unroll * iterCycles s + 4)
def levelCalls (s : Spec) : Nat := s.cnt * s.k
def totalCycles : Nat := 7 + (specs.map levelCycles).sum + 3
def totalCalls : Nat := (specs.map levelCalls).sum

theorem exact_totals : totalCycles = 1503547 ∧ totalCalls = 155136 := by decide
theorem exact_delta :
    totalCycles - 422700 = 1080847 ∧ totalCalls - 32512 = 122624 := by decide

/-- RV64IM instruction encoders (matching `build_w64_c7_offset_folded_commit_words` verbatim). -/
def encR (f7 rs2 rs1 f3 rd : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (((f7 &&& 0x7f) <<< 25) ||| ((rs2 &&& 31) <<< 20) ||| ((rs1 &&& 31) <<< 15) |||
    ((f3 &&& 7) <<< 12) ||| ((rd &&& 31) <<< 7) ||| 0x33)
def encI (imm rs1 f3 rd op : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (((imm &&& 0xfff) <<< 20) ||| ((rs1 &&& 31) <<< 15) ||| ((f3 &&& 7) <<< 12) |||
    ((rd &&& 31) <<< 7) ||| op)
def encS (imm rs2 rs1 f3 : Nat) : BitVec 32 :=
  let u := imm &&& 0xfff
  BitVec.ofNat 32 ((((u >>> 5) &&& 0x7f) <<< 25) ||| ((rs2 &&& 31) <<< 20) ||| ((rs1 &&& 31) <<< 15) |||
    ((f3 &&& 7) <<< 12) ||| ((u &&& 31) <<< 7) ||| 0x23)
def encB (off : Int) (rs2 rs1 f3 : Nat) : BitVec 32 :=
  let u := (off % 8192).toNat
  BitVec.ofNat 32 ((((u >>> 12) &&& 1) <<< 31) ||| (((u >>> 5) &&& 0x3f) <<< 25) |||
    ((rs2 &&& 31) <<< 20) ||| ((rs1 &&& 31) <<< 15) ||| ((f3 &&& 7) <<< 12) |||
    (((u >>> 1) &&& 0xf) <<< 8) ||| (((u >>> 11) &&& 1) <<< 7) ||| 0x63)
def encJ (off : Int) (rd : Nat) : BitVec 32 :=
  let u := (off % 2097152).toNat
  BitVec.ofNat 32 ((((u >>> 20) &&& 1) <<< 31) ||| (((u >>> 1) &&& 0x3ff) <<< 21) |||
    (((u >>> 11) &&& 1) <<< 20) ||| (((u >>> 12) &&& 0xff) <<< 12) ||| ((rd &&& 31) <<< 7) ||| 0x6f)

def hardInitWords : List (BitVec 32) := [
  encI 0 0 0 14 0x13,
  encS 32 0 14 3, encS 40 0 14 3, encS 48 0 14 3, encS 56 0 14 3,
  encI 0 10 0 24 0x13, encI 0 12 0 25 0x13
]

def encU (imm rd : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (((imm &&& 0xfffff) <<< 12) ||| ((rd &&& 31) <<< 7) ||| 0x37)

/-- `LUI` contributes `-32 * cnt`, so `x26 = x25 - 32 * cnt` is the final destination sentinel. -/
def sentinelImm (s : Spec) : Nat := 2^20 - s.cnt / 128

def hardSetupWords (s : Spec) : List (BitVec 32) := [
  encI (s.h.val + 10) 0 0 16 0x13,
  encI (s.h.val + 266) 0 0 17 0x13,
  encI s.mask 0 0 27 0x13,
  encS 62 17 14 1,
  encU (sentinelImm s) 26,
  encR 0 26 25 0 26, encI 2048 24 0 28 0x13
]

def immShTag (u : Nat) : Nat := (4096 + 62 - 64 * u) % 4096
def immSrc (u : Nat) : Nat := (4096 - 64 * u) % 4096
def immDst (u : Nat) : Nat := (4096 - 32 * u) % 4096
def immMask (u : Nat) : Nat := (4096 + 28 - 32 * u) % 4096

def srcReg (u : Nat) : Nat := if u < 32 then 24 else 28
def srcShTagImm (u : Nat) : Nat := immShTag (if u < 32 then u else u - 32)
def srcSrcImm (u : Nat) : Nat := immSrc (if u < 32 then u else u - 32)

def hardIterWords (s : Spec) (u : Nat) : List (BitVec 32) :=
  [encS (srcShTagImm u) 16 (srcReg u) 1, encI (srcSrcImm u) (srcReg u) 0 10 0x13, encI 0 14 0 12 0x13, 0x73, encI 0 14 0 10 0x13] ++
  List.replicate (s.k - 2) (0x73 : BitVec 32) ++
  [encI (immDst u) 25 0 12 0x13, 0x73, encI (immMask u) 25 5 31 0x03, encR 0 27 31 7 31, encS (immMask u) 31 25 2]

def hardEdgeWords (s : Spec) : List (BitVec 32) :=
  (if s.unroll = 64 then [encI 2048 28 0 24 0x13, encI 2048 24 0 28 0x13]
   else [encI (4096 - 64 * s.unroll) 24 0 24 0x13, encI (4096 - 64 * s.unroll) 28 0 28 0x13]) ++
  [encI (4096 - 32 * s.unroll) 25 0 25 0x13,
   encB (-4 * ((s.unroll * iterLen s + 3) : Int)) 26 25 1]

def hardEpiWords : List (BitVec 32) :=
  [encI 0 24 0 10 0x13, encI 0 25 0 12 0x13, encJ (4 * ((259722 - 223380) : Int)) 0]

def rawCommit (i : Nat) : BitVec 32 :=
  if h : i < 261375 then Artifact.commitCode.get 32 ⟨i, h⟩ else 0

def sliceEq (base : Nat) (ws : List (BitVec 32)) : Bool :=
  (List.range ws.length).all fun j => rawCommit (base + j) == ws.getD j 0

theorem init_code_eq : sliceEq 218238 hardInitWords = true := by decide +kernel
theorem epi_code_eq  : sliceEq 223378 hardEpiWords  = true := by decide +kernel

def checkSetup (s : Spec) : Bool := sliceEq s.startPC (hardSetupWords s)
def checkEdge  (s : Spec) : Bool := sliceEq (s.startPC + 7 + s.unroll * iterLen s) (hardEdgeWords s)
def checkIter  (s : Spec) (u : Nat) : Bool :=
  if u < s.unroll then sliceEq (s.startPC + 7 + u * iterLen s) (hardIterWords s u) else true

theorem setup_code_eq : specs.all checkSetup = true := by decide +kernel
theorem edge_code_eq  : specs.all checkEdge  = true := by decide +kernel
theorem iter_code_eq_0_7 : specs.all (fun s => (List.range 8).all (checkIter s)) = true := by decide +kernel
theorem iter_code_eq_8_15 : specs.all (fun s => (List.range 8).all (fun i => checkIter s (i+8))) = true := by decide +kernel
theorem iter_code_eq_16_23 : specs.all (fun s => (List.range 8).all (fun i => checkIter s (i+16))) = true := by decide +kernel
theorem iter_code_eq_24_31 : specs.all (fun s => (List.range 8).all (fun i => checkIter s (i+24))) = true := by decide +kernel

theorem iter_code_eq_32_39 : specs.all (fun s => (List.range 8).all (fun i => checkIter s (i+32))) = true := by decide +kernel
theorem iter_code_eq_40_47 : specs.all (fun s => (List.range 8).all (fun i => checkIter s (i+40))) = true := by decide +kernel
theorem iter_code_eq_48_55 : specs.all (fun s => (List.range 8).all (fun i => checkIter s (i+48))) = true := by decide +kernel
theorem iter_code_eq_56_63 : specs.all (fun s => (List.range 8).all (fun i => checkIter s (i+56))) = true := by decide +kernel

theorem total_patch_words :
    hardInitWords.length + (specs.map (fun s => 7 + s.unroll * iterLen s + 4)).sum + hardEpiWords.length = 5143 := by
  decide

/-- The `C7Tag` physical heap value: `hardStore h` of the `k h`-step tagged compression chain. -/
def hardChain (compress : Compression) (h : H) (r : Key) : Nat → State
  | 0 => compress r
  | i + 1 => compress (cont h (hardChain compress h r i))

theorem hardChain_eq_keyAt (compress : Compression) (h : H) (r : Key) (i : Nat) :
    hardChain compress h r i = compress (GradedParent.C2.T.keyAt compress h r i) := by
  induction i with
  | zero => rfl
  | succ i ih => simp [hardChain, GradedParent.C2.T.keyAt, ih]; rfl

def hardParent (compress : Compression) (h : H) (node : Nat) (l r : State) : State :=
  Rows.hardStore h (hardChain compress h (Rows.hardKey h 0 (Rows.c238 l) (Rows.c238 r)) (k h - 1))

theorem hardParent_canonical (compress : Compression) (h : H) (node : Nat) (l r : State) :
    Rows.Canonical (hardParent compress h node l r) :=
  Rows.hardStore_canonical h _

#print axioms exact_totals
#print axioms init_code_eq
#print axioms epi_code_eq
#print axioms setup_code_eq
#print axioms edge_code_eq
#print axioms iter_code_eq_56_63
#print axioms hardParent_canonical

end CommitGolfCandidate.W64C7.UpperHard
