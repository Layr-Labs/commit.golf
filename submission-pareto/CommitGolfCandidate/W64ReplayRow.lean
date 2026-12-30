import CommitGolfCandidate.W64Straight
import CommitGolfCandidate.W64Hash

/-! A postorder forest for the five siblings. A positive destination denotes a
32-byte scratch cell, zero denotes a permanent sibling in the writer's heap.
`valid` checks the live tags before each compression (including in-place ones). -/
namespace CommitGolfCandidate.W64.ReplayRow
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Straight
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

structure Job where
  h : Nat
  j : Nat
  src : Nat
  dst : Nat
  fast : Bool
  large : Bool
  deriving DecidableEq

def init : Job := ⟨5,0,0,0,false,false⟩
def width (h : Nat) := 32 / 2^h
def node (g h j : Nat) := width h*(65536+g)+j
def sibling (v h : Nat) := v/2^h ^^^ 1

/-- Local schedules use a right-first reduction at the bottom to take
advantage of the signed negative 2048-byte immediate. -/
def template (h : Nat) : List (Nat × Nat × Nat × Nat) := match h with
  | 0 => [(0,0,0,0)]
  | 1 => [(0,1,0,2), (0,0,0,1), (1,0,1,0)]
  | 2 => [(0,1,0,2), (0,0,0,1), (1,0,1,1), (0,3,0,3), (0,2,0,2),
      (1,1,2,2), (2,0,1,0)]
  | 3 => [(0,5,0,2), (0,4,0,1), (1,2,1,1), (0,7,0,3), (0,6,0,2),
      (1,3,2,2), (2,1,1,2), (2,0,0,1), (3,0,1,0)]
  | 4 => [(0,5,0,2), (0,4,0,1), (1,2,1,1), (0,7,0,3), (0,6,0,2),
      (1,3,2,2), (2,1,1,2), (2,0,0,1), (3,0,1,1), (0,13,0,3),
      (0,12,0,2), (1,6,2,2), (0,15,0,4), (0,14,0,3), (1,7,3,3),
      (2,3,2,3), (2,2,0,2), (3,1,2,2), (4,0,1,0)]
  | _ => []

/-- Exactly one of the two large reductions visits the resident half:
either a direct sibling at height three or the left input of the last call. -/
def jobs (v r : Nat) :=
  if r=3 ∧ v<16 then [(3,0,0,0)]
  else if r=4 ∧ 16≤v then (3,0,0,1)::(template 4).drop 9
  else template r

def plan (v : Nat) : List Job := (List.range 5).flatMap fun r =>
  (jobs v r).map fun (h,j,s,d) => ⟨h,j+sibling v r*2^(r-h),s,d,decide (v%2=1),
    decide (3≤r ∧ ¬(r=3 ∧ v<16))⟩

/-- The last reduction uses node 0 from the bridge and computes node 1.
A height-three sibling in the left half is copied directly to the writer. -/
def Stored (large : Bool) (h j : Nat) := h=3 ∧ (j=0 ∨ (j=1 ∧ large=false))
instance (l h j) : Decidable (Stored l h j) := by unfold Stored;infer_instance

def takeBank (a : Job) := Stored a.large a.h a.j
instance (a : Job) : Decidable (takeBank a) := by unfold takeBank;infer_instance

def charge (a : Job) := if takeBank a then 0 else 1
def queries (xs : List Job) := (xs.map charge).sum

/-- A hit is internal to one of the two largest reductions. Other subtrees with the
    same local number still use their own scratch pairs on arbitrary TDs. -/
def Cached (large : Bool) (h j : Nat) := large=true ∧ h=2 ∧ (j=2 ∨ j=4 ∨ j=6)
instance (l h j) : Decidable (Cached l h j) := by unfold Cached;infer_instance

abbrev Tags := Nat → Option (Nat × Nat × Bool)
def blank : Tags := fun _ => none
def put (m : Tags) (a : Job) : Tags := fun k =>
  if k=a.dst then some (a.h,a.j,a.large) else m k

def Good (m : Tags) (p a : Job) : Prop :=
  a.h<5 ∧ a.j<width a.h ∧ a.dst≤6 ∧
  (a.h=0 → a.j%2=0 → a.dst≠0 → p.h=0 ∧ p.j=a.j+1) ∧
  (Cached a.large a.h a.j → a.dst≠0 ∧ a.dst≠p.dst) ∧
  (a.h≠0 → ¬takeBank a → ¬Cached a.large a.h a.j → 1≤a.src ∧ a.src<6 ∧
    m a.src=some (a.h-1,2*a.j,a.large) ∧ m (a.src+1)=some (a.h-1,2*a.j+1,a.large))
set_option synthInstance.maxSize 512 in
instance (m p a) : Decidable (Good m p a) := by unfold Good;infer_instance

def valid (m : Tags) (p : Job) : List Job → Bool
  | [] => true
  | a::xs => decide (Good m p a) && valid (put m a) a xs

def strideReg (n : Nat) : Reg := match n with
  | 0 => .x0 | 1 => .x4 | 2 => .x6 | 3 => .x25 | 4 => .x23
  | 5 => .x16 | 6 => .x19 | 7 => .x20 | _ => .x30
def baseReg (h : Nat) : Reg := match h with
  | 0 => .x26 | 1 => .x27 | 2 => .x14 | 3 => .x21 | _ => .x18

def selectPair (k : Nat) : Cmd := if k<7 then .sub .x10 .x29 (strideReg (7-k))
  else .add .x10 .x29 (strideReg (k-7))
/-- x2 points to the adjacent bridge digests; x24 is one parity step,
x22 reaches the remaining stripe in the remote bank. -/
def centerReg (par : Nat) : Reg := if par=0 then .x9 else .x8
def center (par : Nat) := 4294971424+4096*(34688+640*par)
def cacheOps (_par j : Nat) : List Cmd := match j with
  | 2 => [.add .x10 .x2 .x22]
  | 4 => [.sub .x10 .x2 .x24]
  | _ => [.add .x10 .x2 .x24]

def srcOps (par : Nat) (a : Job) : List Cmd :=
  if a.h=0 then
    (if a.j%2=1 ∨ a.dst=0 then [selectPair (a.j/2)] else []) ++
    (if a.j%2=0 then [.addi .x10 .x10 2048] else [])
  else if takeBank a then []
  else if Cached a.large a.h a.j then cacheOps par a.j
  else [.addi .x10 .x0 (BitVec.ofNat 12 (128+32*a.src))]

def rootOps (h : Nat) : List Cmd := match h with
  | 0 => [.slli .x12 .x7 2,.add .x12 .x26 .x12]
  | 1 => [.slli .x12 .x7 1,.add .x12 .x27 .x12]
  | 2 => [.add .x12 .x14 .x7]
  | 3 => [.srli .x12 .x7 1,.add .x12 .x21 .x12]
  | _ => [.srli .x12 .x7 2,.add .x12 .x18 .x12]

def dstOps (p a : Job) : List Cmd :=
  if a.dst=0 then rootOps a.h ++
    (if a.fast ∧ a.j=0 then [] else [.addi .x12 .x12 (BitVec.ofNat 12 (32*a.j))])
  else if takeBank a then []
  else if ¬takeBank p ∧ a.dst=p.dst then []
  else [.addi .x12 .x0 (BitVec.ofNat 12 (128+32*a.dst))]

def setup (par : Nat) (p a : Job) := srcOps par a ++ dstOps p a
def hashOps (h : Nat) : List Instr := if h=0 then [.ECALL] else [.ECALL,.SH .x12 .x0 30]
/-- All four doublewords are copied verbatim, even on arbitrary trapdoors. -/
def transfer (j dst : Nat) : List Instr :=
  let base : Reg := if dst=0 then .x12 else .x0
  let off : Nat := if dst=0 then 0 else 128+32*dst
  [.LD .x10 .x2 (BitVec.ofNat 12 (32*j)), .SD base .x10 (BitVec.ofNat 12 off),
   .LD .x10 .x2 (BitVec.ofNat 12 (32*j+8)), .SD base .x10 (BitVec.ofNat 12 (off+8)),
   .LD .x10 .x2 (BitVec.ofNat 12 (32*j+16)), .SD base .x10 (BitVec.ofNat 12 (off+16)),
   .LD .x10 .x2 (BitVec.ofNat 12 (32*j+24)), .SD base .x10 (BitVec.ofNat 12 (off+24))]

def work (a : Job) := if takeBank a then transfer a.j a.dst else hashOps a.h

def code (par : Nat) (p : Job) : List Job → List Instr
  | [] => []
  | a::xs => ops (setup par p a) ++ work a ++ code par a xs

theorem plan_ok : ∀ v : Fin 32, valid blank init (plan v)=true := by decide +kernel
theorem plan_size : ∀ v : Fin 32, ∀ p : Fin 2, queries (plan v)=30 ∧ (code p init (plan v)).length=113 := by decide +kernel
theorem covers : ∀ v : Fin 32, ∀ l : Fin 5,
    (plan v).any (fun a => decide (a.dst=0 ∧ a.h=l.val ∧ a.j=sibling v l.val))=true := by decide +kernel

end CommitGolfCandidate.W64.ReplayRow
