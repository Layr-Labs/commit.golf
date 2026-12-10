import CommitGolfCandidate.F64Boundary
import CommitGolfCandidate.F64Cells
import CommitGolfCandidate.InputMemory

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
set_option maxHeartbeats 600000
attribute [local irreducible] readBuffer writeBits

def levelBytes (g h : Nat) := 32*((LENGTH+64*g)/2^h)
def nodeTarget (g h j : Nat) := tdBase+levelBytes g h +32*j
def pairSource (p : Nat) := tdBase+replyOffset+168+400*p
def nodeSource (g h j : Nat) :=
  if h=1 then pairSource (32*g+j) else nodeTarget g (h-1) (2*j)

theorem levelIndex (g h : Nat) (hh : h≤6) :
    (LENGTH+64*g)/2^h = LENGTH/2^h + g*2^(6-h) := by
  interval_cases h <;> norm_num [LENGTH,LOG_LENGTH] <;> omega

theorem targetIndex (g h j : Nat) (hh : h≤6) :
    nodeTarget g h j=tdBase+32*(LENGTH/2^h+(g*2^(6-h)+j)) := by
  unfold nodeTarget levelBytes
  rw [levelIndex g h hh]
  omega

theorem lowerOrdinal (g h j : Nat) (jg : j<2^(6-h)) :
    (g*2^(6-h)+j)/2^(6-h)=g := by
  rw [Nat.mul_comm g,Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt jg,Nat.add_zero]

theorem openerRowBounds (g h j : Nat) (hg : g<2^18) (lo : 1≤h) (hi : h≤5) (inside : j<2^(6-h)) :
    nodeSource g h j%8=0 ∧ nodeTarget g h j%8=0 ∧
    nodeSource g h j+64≤MEMORY_BYTES ∧ nodeTarget g h j+32≤tdBase+32*LENGTH ∧
    tdBase≤nodeTarget g h j := by
  interval_cases h <;>
    norm_num [nodeSource,nodeTarget,levelBytes,pairSource,tdBase,replyOffset,LENGTH,LOG_LENGTH,MEMORY_BYTES] at * <;>
    omega

theorem readPair (s : MachineState) (p : Nat) (bound : p<2^23) :
    let td:=readBuffer s tdBase tdBytes
    readBuffer s (pairSource p) 64 = rawLeaf td (2*p+1) ++ rawLeaf td (2*p) := by
  intro td
  have get (j : Nat) (dj : j<2^24) :
      slice td (replyOffset+200*j) 200=readBuffer s (tdBase+(replyOffset+200*j)) 200 :=
    read_buffer_slice _ _ _ _ _ (by unfold tdBytes replyOffset;omega)
  have odd := read_buffer_slice s (tdBase+(replyOffset+200*(2*p+1))) 200 0 32 (by decide)
  have even := read_buffer_slice s (tdBase+(replyOffset+200*(2*p))) 200 168 32 (by decide)
  have o : rawLeaf td (2*p+1)=readBuffer s (pairSource p+32) 32 := by
    unfold rawLeaf
    rw [if_neg (by omega : ¬(2*p+1)%2=0),get (2*p+1) (by omega)]
    exact odd.trans (congrArg (fun a=>readBuffer s a 32) (by unfold pairSource;omega))
  have e : rawLeaf td (2*p)=readBuffer s (pairSource p) 32 := by
    unfold rawLeaf
    rw [if_pos (by omega : (2*p)%2=0),get (2*p) (by omega)]
    exact even.trans (congrArg (fun a=>readBuffer s a 32) (by unfold pairSource;omega))
  rw [o,e,pairRead]

end CommitGolfCandidate.F64
