import CommitGolfCandidate.C20A.Prefix

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! Initial register readiness is inherited. These are the byte facts
for this artifact, including the 30 zero bytes used in hard rows. -/
open GradedParent
attribute [local irreducible] rd put
abbrev bootMem (m : Message) := view (Artifact.submission.initialState .commit m)

theorem literalByte (m : Message) (i : Index) (j : Nat) (h : j < 256) :
    (Artifact.submission.initialState .commit m).getByte (BitVec.ofNat 64 (msgAt i.val+j)) =
      (m i).extractLsb' (8*j) 8 := by
  have bound : i.val < 16777216 := i.isLt
  rw [initial_input_byte Artifact.submission .commit m _ (by unfold msgAt;omega)]
  have sel : Artifact.submission.layout.message ≤ msgAt i.val+j ∧
      msgAt i.val+j < Artifact.submission.layout.message + LENGTH*(LEAF_SIZE/8) := by
    change 4096 ≤ 4096+256*i.val+j ∧ 4096+256*i.val+j < 4096+16777216*256
    omega
  simp only [inputByte,Submission.inputBuffers,List.find?_cons,messageBuffer,sel,and_self,decide_true]
  have div : (msgAt i.val+j-Artifact.submission.layout.message)/(LEAF_SIZE/8) = i.val := by
    change (4096+256*i.val+j-4096)/256=i.val;omega
  have mod : (msgAt i.val+j-Artifact.submission.layout.message)%(LEAF_SIZE/8) = j := by
    change (4096+256*i.val+j-4096)%256=j;omega
  simp only [div,mod,i.isLt,dite_true]

theorem literalLoad (m : Message) (i : Index) : rd (bootMem m) (msgAt i.val) 2048 = m i := by
  have bound : i.val < 16777216 := i.isLt
  have r := read_serialized_slice (Artifact.submission.initialState .commit m) (m i) (msgAt i.val) 0 256
    (fun j hj => by rw [zero_add];exact literalByte m i j hj)

  rw [read_view _ _ _ (by unfold msgAt;omega)] at r
  change rd (bootMem m) (msgAt i.val) 2048 = (m i).extractLsb' 0 2048 at r
  exact r.trans (BitVec.extractLsb'_eq_self (w:=2048) (x:=m i))

theorem zeroPad (m : Message) : rd (bootMem m) 32 256 = 0 := by
  have z : ∀ j < 32, (Artifact.submission.initialState .commit m).getByte
      (BitVec.ofNat 64 (32+j)) = (0 : BitVec 256).extractLsb' (8*(0+j)) 8 := by
    intro j hj
    rw [initial_input_byte Artifact.submission .commit m _ (by omega)]
    have no : ¬ Artifact.submission.layout.message ≤ 32+j := by change ¬4096 ≤ _;omega
    have nd : ¬ dataBase (Artifact.submission.image .commit) ≤ 32+j := by
      change ¬68719476736 ≤ _;omega
    simp [inputByte,Submission.inputBuffers,messageBuffer,no,nd]
  have r := read_serialized_slice _ (0 : BitVec 256) 32 0 32 z
  rw [read_view _ _ _ (by decide)] at r
  simpa using r

end C20A
