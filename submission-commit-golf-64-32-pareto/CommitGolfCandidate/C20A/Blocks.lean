import CommitGolfCandidate.C20A.Paths

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! Memory traces for a single instance of each basic block. Each one
is checked against the frozen image in the following modules. -/
def inputF (d : Nat) : F := ⟨4096+d,1048576,256⟩
def pairF (d : Nat) : F := ⟨4096+d,1048576,512⟩
def outF (d : Nat) : F := ⟨9126805504+d,851968,416⟩

/-- One leaf pair: the even leaf compresses [0,64)->32 and [192,256)->192, the odd leaf
[384,448)->384 and [448,512)->416 (pair-relative bytes). -/
def pairFirstOps : List Act := [
  .hash (pairF 0) (pairF 32), .hash (pairF 192) (pairF 192),
  .hash (pairF 384) (pairF 384), .hash (pairF 448) (pairF 416)]
/-- One 32-byte draw per pair fills salt_even [224,240) and salt_odd [240,256). -/
def coinOps : List Act := [.coin (pairF 224)]
def lastOps (u v z f : Nat) : List Act := [
  .sh (pairF (u+62)) ⟨4294967296,1,0⟩,.sh (pairF (u+222)) (outF v),
  .ld29 (pairF (u+32)),.perm (pairF (u+40)) (outF v),
  .ld30 (outF z),.xor,.sd30 (outF f)]
/-- The odd leaf permutes the window [240,440) and folds the word at 440. -/
def lastOpsOdd : List Act := [
  .sh (pairF 414) ⟨4294967296,1,0⟩,.sh (pairF 422) (outF 216),
  .ld29 (pairF 440),.perm (pairF 240) (outF 216),
  .ld30 (outF 240),.xor,.sd30 (outF 208)]
def pairOps := lastOps 0 0 168 200 ++ lastOpsOdd

structure Row where
  h : Nat
  j : Nat
  k : Nat
  d : Nat
  deriving DecidableEq

/-- The order permits the two adjacent groups to share a base register.
The kernel checks every scratch alias in verifiedSchedule. -/
def rows : List Row := [
  ⟨1,23,0,3⟩, ⟨1,22,0,2⟩, ⟨2,11,2,2⟩, ⟨1,20,0,0⟩,
  ⟨1,21,0,1⟩, ⟨2,10,0,1⟩, ⟨3,5,1,1⟩, ⟨1,17,0,10⟩,
  ⟨1,16,0,9⟩, ⟨2,8,9,9⟩, ⟨1,19,0,11⟩, ⟨1,18,0,10⟩,
  ⟨2,9,10,10⟩, ⟨3,4,9,0⟩, ⟨4,2,0,0⟩, ⟨1,29,0,2⟩,
  ⟨1,28,0,1⟩, ⟨2,14,1,1⟩, ⟨1,31,0,3⟩, ⟨1,30,0,2⟩,
  ⟨2,15,2,2⟩, ⟨3,7,1,2⟩, ⟨1,25,0,14⟩, ⟨1,24,0,13⟩,
  ⟨2,12,13,13⟩, ⟨1,27,0,15⟩, ⟨1,26,0,14⟩, ⟨2,13,14,14⟩,
  ⟨3,6,13,1⟩, ⟨4,3,1,1⟩, ⟨5,1,0,1⟩, ⟨1,11,0,11⟩,
  ⟨1,10,0,10⟩, ⟨2,5,10,10⟩, ⟨1,8,0,8⟩, ⟨1,9,0,9⟩,
  ⟨2,4,8,9⟩, ⟨3,2,9,9⟩, ⟨1,14,0,3⟩, ⟨1,15,0,4⟩,
  ⟨2,7,3,4⟩, ⟨1,12,0,2⟩, ⟨1,13,0,3⟩, ⟨2,6,2,3⟩,
  ⟨3,3,3,10⟩, ⟨4,1,9,10⟩, ⟨1,2,0,8⟩, ⟨1,3,0,9⟩,
  ⟨2,1,8,9⟩, ⟨1,0,0,7⟩, ⟨1,1,0,8⟩, ⟨2,0,7,8⟩,
  ⟨3,0,8,8⟩, ⟨1,6,0,15⟩, ⟨1,7,0,16⟩, ⟨2,3,15,16⟩,
  ⟨1,4,0,14⟩, ⟨1,5,0,15⟩, ⟨2,2,14,15⟩, ⟨3,1,15,9⟩,
  ⟨4,0,8,9⟩, ⟨5,0,9,0⟩, ⟨6,0,0,0⟩]

def cellF (d : Nat) : F := ⟨8598323200+d,2048,32⟩
def evenF (j : Nat) : F := ⟨9126805680+416*j,851968,13312⟩
def rowOps (r : Row) : List Act :=
  let src := if r.h = 1 then evenF r.j else cellF (32*r.k)
  [.hash src (cellF (32*r.d))]
def bottomOps := rows.flatMap rowOps

attribute [local irreducible] rd put

def subF (u r : Nat) (f : F) : F := ⟨(f.b + f.y * r) % modulus, f.x, f.y * u⟩

theorem subF_val (u r t i : Nat) (f : F) : (subF u r f).val t i = f.val t (u * i + r) := by
  simp only [subF, F.val, F.raw, Nat.mul_add]
  rw [Nat.add_assoc ((f.b + f.y * r) % modulus), Nat.mod_add_mod]
  ac_rfl

def subAct (u r : Nat) : Act → Act
  | .hash a d => .hash (subF u r a) (subF u r d)
  | .perm a d => .perm (subF u r a) (subF u r d)
  | .coin a => .coin (subF u r a)
  | .sh a d => .sh (subF u r a) (subF u r d)
  | .ld29 a => .ld29 (subF u r a)
  | .ld30 a => .ld30 (subF u r a)
  | .ld7 a => .ld7 (subF u r a)
  | .lh7 a => .lh7 (subF u r a)
  | .sd29 a => .sd29 (subF u r a)
  | .sd30 a => .sd30 (subF u r a)
  | .sd7 a => .sd7 (subF u r a)
  | .sw7 a => .sw7 (subF u r a)
  | .xor => .xor
  | .mask f => .mask (subF u r f)
  | .set29 f => .set29 (subF u r f)
  | .set30 f => .set30 (subF u r f)
  | .set7 f => .set7 (subF u r f)

theorem tick_subAct (b : Ctx) (u r t i : Nat) (d : Data) (a : Act) :
    tick b t i d (subAct u r a) = tick b t (u * i + r) d a := by
  cases a <;> dsimp only [subAct, tick] <;> repeat rw [subF_val]

theorem play_subAct (b : Ctx) (u r t i : Nat) (d : Data) (ops : List Act) :
    play b t i d (ops.map (subAct u r)) = play b t (u * i + r) d ops := by
  unfold play
  rw [List.foldl_map, show (fun acc x => tick b t i acc (subAct u r x)) = tick b t (u * i + r) from
    funext fun acc => funext fun x => tick_subAct b u r t i acc x]

def batchOps (u : Nat) (ops : List Act) : Nat → List Act
  | 0 => []
  | r + 1 => batchOps u ops r ++ ops.map (subAct u r)

theorem batchMap {b : Ctx} {t i u : Nat} {ops : List Act} {P : Nat → Inv}
    (r : Nat) (step : ∀ k, k < r → Maps b t (u * i + k) ops (P (u * i + k)) (P (u * i + k + 1))) :
    Maps b t i (batchOps u ops r) (P (u * i)) (P (u * i + r)) := by
  induction r with
  | zero =>
    intro d h
    rw [Nat.add_zero]
    exact h
  | succ r ih =>
    intro d h
    rw [batchOps, play_add, play_subAct]
    exact step r (Nat.lt_succ_self r) _ (ih (fun k hk => step k (Nat.lt_succ_of_lt hk)) d h)

def highF (n d : Nat) : F := ⟨8589934592+32*n+d,0,32⟩
def childF (n d : Nat) : F := ⟨8589934592+64*n+d,0,64⟩
def cutOps (n width : Nat) : List Act :=
  [.ld7 (highF n 24),.mask (con (2^(width-192)-1)),.sd7 (highF n 24)]
def softOps (n : Nat) : List Act := [.hash (childF n 0) (highF n 0)]
def flatOps (n : Nat) : Nat → List Act
  | 0 => []
  | r + 1 => flatOps n r ++ [.hash (con (8589934592 + 64 * (n + r))) (con (8589934592 + 32 * (n + r)))]
def hardOps (n h k width : Nat) : List Act :=
  [.sh (childF n 62) (con (h+1)), .hash (childF n 0) (con 0),.sh (childF n 62) (con 0)] ++
  List.replicate (k-2) (.hash (con 0) (con 0)) ++
  [.hash (con 0) (highF n 0)] ++ cutOps n width
def headerOps (h : Nat) : List Act := [.sh (con 62) (con (h+257))]
def copyOps (j : Nat) : List Act := [.ld7 (con (8589934624+j)),.sd7 (con (4294971392+j))]
def rootOps := copyOps 0 ++ copyOps 8 ++ copyOps 16 ++ copyOps 24

end C20A
