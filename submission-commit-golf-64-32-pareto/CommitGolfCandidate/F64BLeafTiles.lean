import CommitGolfCandidate.F64Unroll
import CommitGolfCandidate.F64BLeafHead

namespace CommitGolfCandidate.F64.BFirstPairs
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.RV64.C3Leaves (address_up address_down addi_mem addi_pc word_access memoryView_congr)
open Relocate (Plain Listed move)
open PairedLeaf
open BLeaf (pat1 stream1 listedOld1 pass1 pat2 stream2 listedOld2 pass2 pat3 stream3 listedOld3 pass3)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode List.range List.mapM
set_option maxHeartbeats 160000

theorem range_mapM_add {α : Type} (f : ProbComp α) (a b : Nat) :
    (List.range (a + b)).mapM (fun _ => f) =
      (do let x ← (List.range a).mapM (fun _ => f)
          let y ← (List.range b).mapM (fun _ => f)
          pure (x ++ y)) := by
  rw [List.range_add, List.mapM_append, List.mapM_map] <;> rfl

theorem range_mapM_4096 (f : ProbComp PairWord) :
    (List.range 4096).mapM (fun _ => f) =
      (do let w0 ← (List.range 1024).mapM (fun _ => f)
          let w1 ← (List.range 1024).mapM (fun _ => f)
          let w2 ← (List.range 1024).mapM (fun _ => f)
          let w3 ← (List.range 1024).mapM (fun _ => f)
          pure (w0 ++ w1 ++ w2 ++ w3)) := by
  have four (n : Nat) :
      (List.range (((n+n)+n)+n)).mapM (fun _ => f) = (do
        let w0 ← (List.range n).mapM (fun _ => f)
        let w1 ← (List.range n).mapM (fun _ => f)
        let w2 ← (List.range n).mapM (fun _ => f)
        let w3 ← (List.range n).mapM (fun _ => f)
        pure (w0 ++ w1 ++ w2 ++ w3)) := by
    rw [range_mapM_add f ((n+n)+n) n, range_mapM_add f (n+n) n, range_mapM_add f n n]
    simp only [bind_assoc, pure_bind, List.append_assoc]
  exact four 1024

def pass1Det4 (C : Compression) (m : Nat) (s : MachineState) : MachineState :=
  let s0 := (s.setReg .x10 (wordAddress (E0 (4 * m) - 32))).setPC (cpc (p1Index 0))
  endTiles (fun k st => pass1Det C (E0 k) 1024 0 st) (4*m) (cpc (p1Index 0)) (cpc 75831) s0

def pass2Det4 (m : Nat) (ws : List PairWord) (s : MachineState) : MachineState :=
  let s0 := (s.setReg .x10 (wordAddress (E0 (4 * m) - 34))).setPC (cpc (p2Index 0))
  let t0 := pass2Det (E0 (4 * m)) (ws.take 1024) 0 s0
  let t1 := pass2Det (E0 (4 * m + 1)) ((ws.drop 1024).take 1024) 0 (t0.setPC (cpc (p2Index 0)))
  let t2 := pass2Det (E0 (4 * m + 2)) ((ws.drop 2048).take 1024) 0 (t1.setPC (cpc (p2Index 0)))
  let t3 := pass2Det (E0 (4 * m + 3)) (ws.drop 3072) 0 (t2.setPC (cpc (p2Index 0)))
  t3.setPC (cpc 84025)

def pass3Det4 (P : Block → Block) (m : Nat) (s : MachineState) : MachineState :=
  let s0 := ((s.setReg .x10 (wordAddress (E0 (4 * m) - 32))).setReg .x12 (wordAddress (D0 (4 * m) - 25))).setPC (cpc (p3Index 0))
  endTiles (fun k st => pass3Det P (E0 k) (D0 k) 1024 0 st) (4*m) (cpc (p3Index 0)) (cpc 116796) s0

def leafBlockDet (o : Oracle) (m : Nat) (s : MachineState) (ws : List PairWord) : MachineState :=
  let s1 := Entry.runOpsC s prologueOpsB
  let t1 := pass1Det4 o.compression m s1
  let s2 := Entry.runOpsC t1 p12OpsB
  let t2 := pass2Det4 m ws s2
  let s3 := Entry.runOpsC t2 p23OpsB
  pass3Det4 (fun x => o.permutation x) m s3

theorem pass1Det_split (C : Compression) (E : Nat) (s : MachineState) :
    pass1Det C E 1023 1 (pass1Det C E 1 0 s) = pass1Det C E 1024 0 s := by
  have splitN (n : Nat) : pass1Det C E n 1 (pass1Det C E 1 0 s) = pass1Det C E (n+1) 0 s := rfl
  exact splitN 1023

theorem pass3Det_split (P : Block → Block) (E D : Nat) (s : MachineState) :
    pass3Det P E D 1023 1 (pass3Det P E D 1 0 s) = pass3Det P E D 1024 0 s := by
  have splitN (n : Nat) : pass3Det P E D n 1 (pass3Det P E D 1 0 s) = pass3Det P E D (n+1) 0 s := rfl
  exact splitN 1023

theorem pass2Det_split (E : Nat) (w : PairWord) (ws : List PairWord) (s : MachineState) :
    pass2Det E ws 1 (pass2Det E [w] 0 s) = pass2Det E (w :: ws) 0 s := rfl

theorem e0_4m (m k : Nat) (hm : m < 2048) (hk : k < 4) :
    34 ≤ E0 (4 * m + k) ∧ E0 (4 * m + k) + 65536 ≤ 2 ^ 33 ∧ E0 (4 * m + k) + 65536 = E0 (4 * m + k + 1) := by
  unfold E0; omega

theorem d0_4m (m k : Nat) (hm : m < 2048) (hk : k < 4) :
    25 ≤ D0 (4 * m + k) ∧ D0 (4 * m + k) + 51200 ≤ 2 ^ 33 ∧ D0 (4 * m + k) + 51200 = D0 (4 * m + k + 1) := by
  unfold D0 replyW; omega

end CommitGolfCandidate.F64.BFirstPairs
