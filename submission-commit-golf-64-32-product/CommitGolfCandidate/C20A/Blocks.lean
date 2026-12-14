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

def firstOps : List Act := [.hash (inputF 0) (inputF 32),.hash (inputF 192) (inputF 192)]
def coinOps : List Act := [.coin (inputF 224)]
def lastOps (u v w z : Nat) : List Act := [
  .sh (pairF (u+62)) ⟨0,1,0⟩,.sh (pairF (u+222)) (outF v),
  .ld29 (pairF (u+32)),.perm (pairF (u+40)) (outF v),.sd29 (outF w),
  .ld30 (outF z),.xor,.sd30 (outF z)]
def pairOps := lastOps 0 0 400 168 ++ lastOps 256 200 408 200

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

def cellF (d : Nat) : F := ⟨8598323200+d,2048,32⟩
def evenF (j : Nat) : F := ⟨9126805672+416*j,851968,13312⟩
def rowOps (r : Row) : List Act :=
  let src := if r.h = 1 then evenF r.j else cellF (32*r.k)
  .hash src (cellF (32*r.d)) ::
   if r.h = 1 then [] else if r.h = 6 then
     [.lh7 (cellF (32*r.d+28)),.mask (con 16383),.sw7 (cellF (32*r.d+28))]
   else [.sh (cellF (32*r.d+30)) (con 0)]
def bottomOps := rows.flatMap rowOps ++ [.set29 ⟨63,0,18446744073709551615⟩]

def highF (n d : Nat) : F := ⟨8589934592+32*n+d,0,32⟩
def childF (n d : Nat) : F := ⟨8589934592+64*n+d,0,64⟩
def cutOps (n width : Nat) : List Act :=
  [.ld7 (highF n 24),.mask (con (2^(width-192)-1)),.sd7 (highF n 24)]
def softOps (n : Nat) : List Act := .hash (childF n 0) (highF n 0) :: cutOps n 238
def hardOps (n h k width : Nat) : List Act :=
  [.sh (childF n 62) (con (h+1)), .hash (childF n 0) (con 0),.sh (childF n 62) (con 0)] ++
  List.replicate (k-2) (.hash (con 0) (con 0)) ++
  [.hash (con 0) (highF n 0)] ++ cutOps n width
def headerOps (h : Nat) : List Act := [.sh (con 62) (con (h+257))]
def copyOps (j : Nat) : List Act := [.ld7 (con (8589934624+j)),.sd7 (con (4294971392+j))]
def rootOps := copyOps 0 ++ copyOps 8 ++ copyOps 16 ++ copyOps 24

end C20A
