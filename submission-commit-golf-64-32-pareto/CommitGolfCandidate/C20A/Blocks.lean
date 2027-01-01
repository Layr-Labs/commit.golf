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
def pairFB (r d : Nat) : F := ⟨4096+512*r+d,1048576,32768⟩
def outFB (r d : Nat) : F := ⟨4848615424+416*r+65536*(r/32)+d,2949120,92160⟩

def pairFirstOps : List Act := [
  .hash (pairF 0) (pairF 32), .hash (pairF 192) (pairF 192),
  .hash (pairF 384) (pairF 384), .hash (pairF 448) (pairF 416)]
def coinOps : List Act := [.coin (pairF 224)]
def lastOps (r u v w z : Nat) : List Act := [
  .sh (pairFB r (u+54)) ⟨0,1,0⟩,.sh (pairFB r (u+214)) (outFB r v),
  .ld29 (pairFB r (u+32)),.perm (pairFB r (u+40)) (outFB r v),
  .ld30 (outFB r z),.xor,.sd30 (outFB r w)]
def lastOpsOdd (r : Nat) : List Act := [
  .sh (pairFB r 406) ⟨0,1,0⟩,.sh (pairFB r 438) (outFB r 216),
  .ld29 (pairFB r 440),.perm (pairFB r 240) (outFB r 216),
  .ld30 (outFB r 240),.xor,.sd30 (outFB r 208)]
def pairOps (r : Nat) : List Act := lastOps r 0 0 200 168 ++ lastOpsOdd r
/-- One 64-pair block (two groups); the 64 KiB hole sits between pairs 31 and 32. -/
def blockOps : List Act := (List.range 64).flatMap pairOps

structure Row where
  h : Nat
  j : Nat
  k : Nat
  d : Nat
  deriving DecidableEq

def rows : List Row := [
  ⟨1,23,0,3⟩, ⟨1,22,0,2⟩, ⟨2,11,2,2⟩, ⟨1,20,0,0⟩,
  ⟨1,21,0,1⟩, ⟨2,10,0,1⟩, ⟨3,5,1,1⟩, ⟨1,17,0,7⟩,
  ⟨1,16,0,6⟩, ⟨2,8,6,6⟩, ⟨1,19,0,8⟩, ⟨1,18,0,7⟩,
  ⟨2,9,7,7⟩, ⟨3,4,6,0⟩, ⟨4,2,0,0⟩, ⟨1,31,0,4⟩,
  ⟨1,30,0,3⟩, ⟨2,15,3,3⟩, ⟨1,28,0,1⟩, ⟨1,29,0,2⟩,
  ⟨2,14,1,2⟩, ⟨3,7,2,2⟩, ⟨1,25,0,8⟩, ⟨1,24,0,7⟩,
  ⟨2,12,7,7⟩, ⟨1,27,0,9⟩, ⟨1,26,0,8⟩, ⟨2,13,8,8⟩,
  ⟨3,6,7,1⟩, ⟨4,3,1,1⟩, ⟨5,1,0,1⟩, ⟨1,7,0,11⟩,
  ⟨1,6,0,10⟩, ⟨2,3,10,10⟩, ⟨1,4,0,8⟩, ⟨1,5,0,9⟩,
  ⟨2,2,8,9⟩, ⟨3,1,9,9⟩, ⟨1,1,0,8⟩, ⟨1,0,0,7⟩,
  ⟨2,0,7,7⟩, ⟨1,2,0,13⟩, ⟨1,3,0,14⟩, ⟨2,1,13,8⟩,
  ⟨3,0,7,8⟩, ⟨4,0,8,8⟩, ⟨1,15,0,12⟩, ⟨1,14,0,11⟩,
  ⟨2,7,11,11⟩, ⟨1,12,0,9⟩, ⟨1,13,0,10⟩, ⟨2,6,9,10⟩,
  ⟨3,3,10,10⟩, ⟨1,9,0,16⟩, ⟨1,8,0,15⟩, ⟨2,4,15,15⟩,
  ⟨1,11,0,17⟩, ⟨1,10,0,16⟩, ⟨2,5,16,16⟩, ⟨3,2,15,9⟩,
  ⟨4,1,9,9⟩, ⟨5,0,8,0⟩, ⟨6,0,0,0⟩]

/-- The mirrored schedule used by even groups: cell `17-d`, node `2^(6-h)-1-j`. -/
def rowsE : List Row := [
  ⟨1,8,0,14⟩, ⟨1,9,0,15⟩, ⟨2,4,14,15⟩, ⟨1,11,0,17⟩,
  ⟨1,10,0,16⟩, ⟨2,5,16,16⟩, ⟨3,2,15,16⟩, ⟨1,14,0,10⟩,
  ⟨1,15,0,11⟩, ⟨2,7,10,11⟩, ⟨1,12,0,9⟩, ⟨1,13,0,10⟩,
  ⟨2,6,9,10⟩, ⟨3,3,10,17⟩, ⟨4,1,16,17⟩, ⟨1,0,0,13⟩,
  ⟨1,1,0,14⟩, ⟨2,0,13,14⟩, ⟨1,3,0,16⟩, ⟨1,2,0,15⟩,
  ⟨2,1,15,15⟩, ⟨3,0,14,15⟩, ⟨1,6,0,9⟩, ⟨1,7,0,10⟩,
  ⟨2,3,9,10⟩, ⟨1,4,0,8⟩, ⟨1,5,0,9⟩, ⟨2,2,8,9⟩,
  ⟨3,1,9,16⟩, ⟨4,0,15,16⟩, ⟨5,0,16,16⟩, ⟨1,24,0,6⟩,
  ⟨1,25,0,7⟩, ⟨2,12,6,7⟩, ⟨1,27,0,9⟩, ⟨1,26,0,8⟩,
  ⟨2,13,8,8⟩, ⟨3,6,7,8⟩, ⟨1,30,0,9⟩, ⟨1,31,0,10⟩,
  ⟨2,15,9,10⟩, ⟨1,29,0,4⟩, ⟨1,28,0,3⟩, ⟨2,14,3,9⟩,
  ⟨3,7,9,9⟩, ⟨4,3,8,9⟩, ⟨1,16,0,5⟩, ⟨1,17,0,6⟩,
  ⟨2,8,5,6⟩, ⟨1,19,0,8⟩, ⟨1,18,0,7⟩, ⟨2,9,7,7⟩,
  ⟨3,4,6,7⟩, ⟨1,22,0,1⟩, ⟨1,23,0,2⟩, ⟨2,11,1,2⟩,
  ⟨1,20,0,0⟩, ⟨1,21,0,1⟩, ⟨2,10,0,1⟩, ⟨3,5,1,8⟩,
  ⟨4,2,7,8⟩, ⟨5,1,8,17⟩, ⟨6,0,16,17⟩]

def cellFO (d : Nat) : F := ⟨4848661488+d,2949120,92160⟩
def cellFE (d : Nat) : F := ⟨4848660912+d,2949120,92160⟩
def evenFO (j : Nat) : F := ⟨4848694448+416*j,2949120,92160⟩
def evenFE (j : Nat) : F := ⟨4848615600+416*j,2949120,92160⟩
def rowOps (cf ef : Nat → F) (r : Row) : List Act :=
  let src := if r.h = 1 then ef r.j else cf (32*r.k)
  .hash src (cf (32*r.d)) ::
   if r.h = 1 then [] else if r.h = 6 then
     [.lh7 (cf (32*r.d+20)),.mask (con 16383),.sw7 (cf (32*r.d+20))]
   else [.sh (cf (32*r.d+22)) (con 0)]
def bottomOpsO := rows.flatMap (rowOps cellFO evenFO)
def bottomOpsE := rowsE.flatMap (rowOps cellFE evenFE)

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

def groupBatch : Nat → List Act
  | 0 => []
  | r + 1 => (groupBatch r ++ bottomOpsE.map (subAct 32 r)) ++ bottomOpsO.map (subAct 32 r)

theorem groupBatchMap {b : Ctx} {t : Nat} {P : Nat → Inv}
    (r : Nat) (even : ∀ k, k < r → Maps b t k bottomOpsE (P (2*k)) (P (2*k+1)))
    (odd : ∀ k, k < r → Maps b t k bottomOpsO (P (2*k+1)) (P (2*k+2))) :
    Maps b t 0 (groupBatch r) (P 0) (P (2*r)) := by
  induction r with
  | zero => intro d h; exact h
  | succ r ih =>
    intro d h
    rw [groupBatch, play_add, play_add, play_subAct, play_subAct, show 32*0+r = r by omega]
    exact odd r (Nat.lt_succ_self r) _ (even r (Nat.lt_succ_self r) _
      (ih (fun k hk => even k (Nat.lt_succ_of_lt hk)) (fun k hk => odd k (Nat.lt_succ_of_lt hk)) d h))

theorem rangeMap {b : Ctx} {t i : Nat} {f : Nat → List Act} {P : Nat → Inv}
    (n : Nat) (step : ∀ k, k < n → Maps b t i (f k) (P k) (P (k+1))) :
    Maps b t i ((List.range n).flatMap f) (P 0) (P n) := by
  induction n with
  | zero => intro d h; exact h
  | succ n ih =>
    intro d h
    rw [List.range_succ, List.flatMap_append, play_add, List.flatMap_singleton]
    exact step n (Nat.lt_succ_self n) _ (ih (fun k hk => step k (Nat.lt_succ_of_lt hk)) d h)

def highF (n d : Nat) : F := ⟨4311744512+32*n+d,0,32⟩
def childF (n d : Nat) : F := ⟨4311744512+64*n+d,0,64⟩
def child7F (d : Nat) : F := ⟨4848661456+d,0,92160⟩
def cutOps (n width : Nat) : List Act :=
  [.ld7 (highF n 16),.mask (con (2^(width-192)-1)),.sd7 (highF n 16)]
def softOps (n : Nat) : List Act := .hash (childF n 0) (highF n 0) :: cutOps n 238
def soft7Ops : List Act := .hash (child7F 0) (highF 131072 0) :: cutOps 131072 238
def hardOps (n h k width : Nat) : List Act :=
  [.sh (childF n 54) (con (h+1)), .hash (childF n 0) (con 0)] ++
  List.replicate (k-2) (.hash (con 0) (con 0)) ++
  [.hash (con 0) (highF n 0)] ++ cutOps n width
def headerOps (h : Nat) : List Act := [.sh (con 54) (con (h+257))]
def copyOps (j : Nat) : List Act := [.ld7 (con (4311744544+j)),.sd7 (con (4294971392+j))]
def rootOps := copyOps 0 ++ copyOps 8 ++ copyOps 16 ++ copyOps 24


def subFT (u : Nat) (f : F) : F := ⟨f.b, f.x + f.y * u, f.y⟩

theorem subFT_val (u t i : Nat) (f : F) : (subFT u f).val t i = f.val t (u * t + i) := by
  simp only [subFT, F.val, F.raw, Nat.add_mul, Nat.mul_add]
  ac_rfl

def subActT (u : Nat) : Act → Act
  | .hash a d => .hash (subFT u a) (subFT u d)
  | .perm a d => .perm (subFT u a) (subFT u d)
  | .coin a => .coin (subFT u a)
  | .sh a d => .sh (subFT u a) (subFT u d)
  | .ld29 a => .ld29 (subFT u a)
  | .ld30 a => .ld30 (subFT u a)
  | .ld7 a => .ld7 (subFT u a)
  | .lh7 a => .lh7 (subFT u a)
  | .sd29 a => .sd29 (subFT u a)
  | .sd30 a => .sd30 (subFT u a)
  | .sd7 a => .sd7 (subFT u a)
  | .sw7 a => .sw7 (subFT u a)
  | .xor => .xor
  | .mask f => .mask (subFT u f)
  | .set29 f => .set29 (subFT u f)

theorem tick_subActT (b : Ctx) (u t i : Nat) (d : Data) (a : Act) :
    tick b t i d (subActT u a) = tick b t (u * t + i) d a := by
  cases a <;> dsimp only [subActT, tick] <;> repeat rw [subFT_val]

theorem play_subActT (b : Ctx) (u t i : Nat) (d : Data) (ops : List Act) :
    play b t i d (ops.map (subActT u)) = play b t (u * t + i) d ops := by
  unfold play
  rw [List.foldl_map, show (fun acc x => tick b t i acc (subActT u x)) = tick b t (u * t + i) from
    funext fun acc => funext fun x => tick_subActT b u t i acc x]

theorem map_subActT {b : Ctx} {u t i : Nat} {ops : List Act} {P Q : Inv}
    (h : Maps b t (u * t + i) ops P Q) : Maps b t i (ops.map (subActT u)) P Q := by
  intro d hd
  rw [play_subActT]
  exact h d hd

/-! P93 permutation cap (heights above 17): 22 + 5 + 1 windows of 200 bytes at address 0.
Window words: c0..c4 (0..159) | c5.w0 (160) | level constant (168) | c5.w1 (176) | c5.w3 (184) | c5.w2 (192);
missing children are zero (stored from x29 = 0). -/
def capDst (w : Nat) : Nat := if w ≤ 20 then 8*w else if w = 21 then 176 else if w = 22 then 192 else 184
def capWord (src n w : Nat) : List Act :=
  if w < 4*n then [.ld7 (con (src+8*w)), .sd7 (con (capDst w))] else [.sd29 (con (capDst w))]
def capWin (src n : Nat) : List Act := (List.range 24).flatMap (capWord src n)
def capWinOps (src n dst : Nat) : List Act := capWin src n ++ [.perm (con 0) (con dst)]
def capHead (c : Nat) : List Act := [.set29 (con c), .sd29 (con 168), .set29 (con 0)]
def capW1 (j : Nat) : List Act := capWinOps (4311748608+192*j) (if j < 21 then 6 else 2) (4311745536+32*j)
def capW2 (k : Nat) : List Act := capWinOps (4311745536+160*k) (if k < 4 then 5 else 2) (4311745024+32*k)
def capL1 : List Act := (List.range 22).flatMap capW1
def capL2 : List Act := (List.range 5).flatMap capW2
def capL3 : List Act := capWinOps 4311745024 5 4311744544
def capOps : List Act :=
  capHead 281474976710656 ++ capL1 ++ capHead 562949953421312 ++ capL2 ++ capHead 1125899906842624 ++ capL3

end C20A
