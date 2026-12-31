import CommitGolfCandidate.W64CommonCode
import CommitGolfCandidate.W64UpperMask
import CommitGolfCandidate.GradedReference.C7Tag.GPaths

/-! # W64-C7+d14+d8 hardened upper commit loop (`[218238..220729) → 259722`)

Replaces `W64`'s `d=14..8` unrolled levels (`41,484` words `[218238..259722)`) with
`2,491` words (`7` `unroll=16` loops implementing `C7Tag` `H := Fin 7`):
- `d=14`: `16384` nodes, `k=3`,  `b=235`, `firstTag=16`, `contTag=272`, `mask=0x07ff`
- `d=13`: `8192`  nodes, `k=3`,  `b=235`, `firstTag=15`, `contTag=271`, `mask=0x07ff`
- `d=12`: `4096`  nodes, `k=6`,  `b=233`, `firstTag=14`, `contTag=270`, `mask=0x01ff`
- `d=11`: `2048`  nodes, `k=12`, `b=231`, `firstTag=13`, `contTag=269`, `mask=0x007f`
- `d=10`: `1024`  nodes, `k=17`, `b=230`, `firstTag=12`, `contTag=268`, `mask=0x003f`
- `d=9`:  `512`   nodes, `k=17`, `b=230`, `firstTag=11`, `contTag=267`, `mask=0x003f`
- `d=8`:  `256`   nodes, `k=24`, `b=229`, `firstTag=10`, `contTag=266`, `mask=0x001f`

Total patch cost: `1,570,317` cycles, `155,136` oracle calls (`+1,147,617` cycles, `+122,624` calls vs `W64`).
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
  startPC : Nat
  mask : Nat
  deriving DecidableEq

def specs : List Spec := [
  ⟨14, 16384,  3, 235, ⟨6, by decide⟩, 218245, 0x07ff⟩,
  ⟨13,  8192,  3, 235, ⟨5, by decide⟩, 218460, 0x07ff⟩,
  ⟨12,  4096,  6, 233, ⟨4, by decide⟩, 218675, 0x01ff⟩,
  ⟨11,  2048, 12, 231, ⟨3, by decide⟩, 218938, 0x007f⟩,
  ⟨10,  1024, 17, 230, ⟨2, by decide⟩, 219297, 0x003f⟩,
  ⟨ 9,   512, 17, 230, ⟨1, by decide⟩, 219736, 0x003f⟩,
  ⟨ 8,   256, 24, 229, ⟨0, by decide⟩, 220175, 0x001f⟩
]

theorem specs_match_c7 : ∀ s ∈ specs, k s.h = s.k ∧ b s.h = s.b ∧ s.mask = 2^(s.b - 224) - 1 ∧
    s.cnt = 2^s.d ∧ s.cnt % 16 = 0 := by
  intro s hs
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def iterLen (s : Spec) : Nat := 10 + s.k
def iterCycles (s : Spec) : Nat := 10 + 8 * s.k
def levelCycles (s : Spec) : Nat := 5 + (s.cnt / 16) * (16 * iterCycles s + 2)
def levelCalls (s : Spec) : Nat := s.cnt * s.k
def totalCycles : Nat := 7 + (specs.map levelCycles).sum + 3
def totalCalls : Nat := (specs.map levelCalls).sum

theorem exact_totals : totalCycles = 1570317 ∧ totalCalls = 155136 := by decide
theorem exact_delta :
    totalCycles - 422700 = 1147617 ∧ totalCalls - 32512 = 122624 := by decide

/-- RV64IM instruction encoders (matching `gen_programs_v3.py` verbatim). -/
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

def hardSetupWords (s : Spec) : List (BitVec 32) := [
  encI (s.h.val + 10) 0 0 16 0x13,
  encI (s.h.val + 266) 0 0 17 0x13,
  encI s.mask 0 0 27 0x13,
  encS 62 17 14 1,
  encI (s.cnt / 16) 0 0 26 0x13
]

def hardIterWords (s : Spec) : List (BitVec 32) :=
  [encS 62 16 24 1, encI 0 24 0 10 0x13, encI 0 14 0 12 0x13, 0x73, encI 0 14 0 10 0x13] ++
  List.replicate (s.k - 2) (0x73 : BitVec 32) ++
  [encI 0 25 0 12 0x13, 0x73, encI 28 25 5 31 0x03, encR 0 27 31 7 31, encS 28 31 25 2,
   encI 0xfc0 24 0 24 0x13, encI 0xfe0 25 0 25 0x13]

def hardEdgeWords (s : Spec) : List (BitVec 32) :=
  [encI 0xfff 26 0 26 0x13, encB (-4 * ((16 * iterLen s + 1) : Int)) 0 26 1]

def hardEpiWords : List (BitVec 32) :=
  [encI 0 24 0 10 0x13, encI 0 25 0 12 0x13, encJ (4 * ((259722 - 220728) : Int)) 0]

def rawCommit (i : Nat) : BitVec 32 :=
  if h : i < 261375 then Artifact.commitCode.get 32 ⟨i, h⟩ else 0

def sliceEq (base : Nat) (ws : List (BitVec 32)) : Bool :=
  (List.range ws.length).all fun j => rawCommit (base + j) == ws.getD j 0

theorem init_code_eq : sliceEq 218238 hardInitWords = true := by decide +kernel
theorem epi_code_eq  : sliceEq 220726 hardEpiWords  = true := by decide +kernel

private def checkSetup (s : Spec) : Bool := sliceEq s.startPC (hardSetupWords s)
private def checkEdge  (s : Spec) : Bool := sliceEq (s.startPC + 5 + 16 * iterLen s) (hardEdgeWords s)
private def checkIter  (s : Spec) (u : Nat) : Bool := sliceEq (s.startPC + 5 + u * iterLen s) (hardIterWords s)

theorem setup_code_eq : specs.all checkSetup = true := by decide +kernel
theorem edge_code_eq  : specs.all checkEdge  = true := by decide +kernel
theorem iter_code_eq_0_3 : specs.all (fun s => (List.range 4).all (checkIter s)) = true := by decide +kernel
theorem iter_code_eq_4_7 : specs.all (fun s => (List.range 4).all (fun i => checkIter s (i+4))) = true := by decide +kernel
theorem iter_code_eq_8_11 : specs.all (fun s => (List.range 4).all (fun i => checkIter s (i+8))) = true := by decide +kernel
theorem iter_code_eq_12_15 : specs.all (fun s => (List.range 4).all (fun i => checkIter s (i+12))) = true := by decide +kernel

theorem total_patch_words :
    hardInitWords.length + (specs.map (fun s => 5 + 16 * iterLen s + 2)).sum + hardEpiWords.length = 2491 := by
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
#print axioms iter_code_eq_12_15
#print axioms hardParent_canonical

end CommitGolfCandidate.W64C7.UpperHard
