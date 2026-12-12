import CommitGolfCandidate.F64PassTransfer
import CommitGolfCandidate.F64BLeafSites

namespace CommitGolfCandidate.F64.BLeaf
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open Relocate (Plain Listed)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

private theorem decoded (w : BitVec 32) (op : Instr) (h : Manifest.decodeBase w = some op) :
    decodeInstruction w = some (.base op) := by
  unfold Manifest.decodeBase at h
  cases e : decodeInstruction w with
  | none => simp [e] at h
  | some v => cases v <;> simp_all

private theorem addr (a b : Nat) : cpc a + BitVec.ofNat 64 (4*b)=cpc (a+b) := by
  unfold cpc;rw [←BitVec.ofNat_add];congr 1;omega

def pat1 (j : Nat) : Plain := (#[.addi .x10 .x10 448,.addi .x12 .x10 32,.call,.addi .x10 .x10 3904,.addi .x12 .x10 192,.call,.addi .x10 .x10 192,.call,.addi .x10 .x10 64,.addi .x12 .x10 0,.call,.addi .x10 .x10 192,.addi .x12 .x10 3936,.call,.addi .x10 .x10 3904,.call] : Array Plain)[j]?.getD .call
def stream1 (n : Nat) : List Plain := List.ofFn fun j : Fin (16*n) => pat1 (j.val%16)

private theorem donor1 : ∀ i : Fin 16, (pat1 i.val).instr=opAt p1Ops i.val := by decide
private theorem code1 : ∀ i : Fin 16,Manifest.decodeBase (BLeafSites.p1 i.val)=some (pat1 i.val).instr := by decide

theorem listedOld1 (p n : Nat) (small : p+n≤1024) :
    Listed packedWideCommitImage (cpc (p1Index p)) (stream1 n) := by
  intro j hj t ip
  have fit : j<16*n := by simpa [stream1] using hj
  have h:=fetch_p1 (p+j/16) (by omega) (j%16) (by omega) t (by
    rw [ip,addr];apply congrArg cpc;unfold p1Index;omega)
  simpa only [stream1,List.getElem_ofFn,←donor1 ⟨j%16,by omega⟩] using h

theorem listedNew1 (g n : Nat) (pos : 1≤g) (small : g+n≤4096) :
    Listed (F64BImage.submission.image .commit) (cpc (10295+16*g)) (stream1 n) := by
  intro j hj t ip
  have fit : j<16*n := by simpa [stream1] using hj
  let i:=10295+16*g+j
  have ref:=BLeafSites.word1 i (by dsimp [i];omega) (by dsimp [i];omega)
  have mod_ : (i-10295)%16=j%16 := by dsimp [i];omega
  rw [BSites.fetched (n:=i) (by dsimp [i];omega) (ip.trans (addr ..)),ref,mod_]
  have h:=code1 ⟨j%16,by omega⟩
  simpa only [stream1,List.getElem_ofFn] using decoded _ _ h

/-- A full or partial donor tile executing at any noninitial pair in the fused macroblock. -/
theorem pass1 (E n p g fuel : Nat) (s : MachineState) (fit : p+n≤1024) (lo : 1≤g) (hi : g+n≤4096)
    (ready : Loop1 s E p) :
    let d := cpc (10295+16*g) - s.pc
    execute (F64BImage.submission.image .commit) (16*n+fuel) (Relocate.shift d s) true =
      (do let u ← pass1Loop E n p s
          let e ← execute (F64BImage.submission.image .commit) fuel (Relocate.shift d u) true
          pure (e.charge (58*n) (6*n))) := by
  intro d
  have len : (stream1 n).length=16*n := List.length_ofFn
  have start : s.pc+d=cpc (10295+16*g) := by dsimp [d]; rw [BitVec.add_comm s.pc, BitVec.sub_add_cancel]
  rw [←len]
  apply Relocate.transferPass packedWideCommitImage
  · rw [ready.pc];exact listedOld1 _ _ fit
  · rw [start];exact listedNew1 _ _ lo hi
  · rw [len,←Nat.add_zero (16*n),pass1_run E n p s fit ready 0,map_eq_bind_pure_comp]
    apply bind_congr;intro u
    simp only [execute,pure_bind,Function.comp_apply,Relocate.cutoff,Execution.charge,Nat.add_zero]

def pat2 (j : Nat) : Plain := (#[.addi .x10 .x10 512,.call] : Array Plain)[j]?.getD .call
def stream2 (n : Nat) : List Plain := List.ofFn fun j : Fin (2*n) => pat2 (j.val%2)

private theorem donor2 : ∀ i : Fin 2, (pat2 i.val).instr=opAt p2Ops i.val := by decide
private theorem code2 : ∀ i : Fin 2,Manifest.decodeBase (BLeafSites.p2 i.val)=some (pat2 i.val).instr := by decide

theorem listedOld2 (p n : Nat) (small : p+n≤1024) :
    Listed packedWideCommitImage (cpc (p2Index p)) (stream2 n) := by
  intro j hj t ip
  have fit : j<2*n := by simpa [stream2] using hj
  have h:=fetch_p2 (p+j/2) (by omega) (j%2) (by omega) t (by
    rw [ip,addr];apply congrArg cpc;unfold p2Index;omega)
  simpa only [stream2,List.getElem_ofFn,←donor2 ⟨j%2,by omega⟩] using h

theorem listedNew2 (g n : Nat) (pos : 1≤g) (small : g+n≤4096) :
    Listed (F64BImage.submission.image .commit) (cpc (75833+2*g)) (stream2 n) := by
  intro j hj t ip
  have fit : j<2*n := by simpa [stream2] using hj
  let i:=75833+2*g+j
  have ref:=BLeafSites.word2 i (by dsimp [i];omega) (by dsimp [i];omega)
  have mod_ : (i-75833)%2=j%2 := by dsimp [i];omega
  rw [BSites.fetched (n:=i) (by dsimp [i];omega) (ip.trans (addr ..)),ref,mod_]
  have h:=code2 ⟨j%2,by omega⟩
  simpa only [stream2,List.getElem_ofFn] using decoded _ _ h

/-- A full or partial donor tile executing at any noninitial pair in the fused macroblock. -/
theorem pass2 (E n p g fuel : Nat) (s : MachineState) (fit : p+n≤1024) (lo : 1≤g) (hi : g+n≤4096)
    (ready : Loop2 s E p) :
    let d := cpc (75833+2*g) - s.pc
    execute (F64BImage.submission.image .commit) (2*n+fuel) (Relocate.shift d s) true =
      (do let u ← pass2Loop E n p s
          let e ← execute (F64BImage.submission.image .commit) fuel (Relocate.shift d u) true
          pure (e.charge (6*n) 0)) := by
  intro d
  have len : (stream2 n).length=2*n := List.length_ofFn
  have start : s.pc+d=cpc (75833+2*g) := by dsimp [d]; rw [BitVec.add_comm s.pc, BitVec.sub_add_cancel]
  rw [←len]
  apply Relocate.transferPass packedWideCommitImage
  · rw [ready.pc];exact listedOld2 _ _ fit
  · rw [start];exact listedNew2 _ _ lo hi
  · rw [len,←Nat.add_zero (2*n),pass2_run E n p s fit ready 0,map_eq_bind_pure_comp]
    apply bind_congr;intro u
    simp only [execute,pure_bind,Function.comp_apply,Relocate.cutoff,Execution.charge,Nat.add_zero]

def pat3 (j : Nat) : Plain := (#[.addi .x10 .x10 312,.sd .x10 .x10 168,.addi .x12 .x12 200,.call,.addi .x10 .x10 200,.sd .x10 .x10 16,.addi .x12 .x12 200,.call] : Array Plain)[j]?.getD .call
def stream3 (n : Nat) : List Plain := List.ofFn fun j : Fin (8*n) => pat3 (j.val%8)

private theorem donor3 : ∀ i : Fin 8, (pat3 i.val).instr=opAt p3Ops i.val := by decide
private theorem code3 : ∀ i : Fin 8,Manifest.decodeBase (BLeafSites.p3 i.val)=some (pat3 i.val).instr := by decide

theorem listedOld3 (p n : Nat) (small : p+n≤1024) :
    Listed packedWideCommitImage (cpc (p3Index p)) (stream3 n) := by
  intro j hj t ip
  have fit : j<8*n := by simpa [stream3] using hj
  have h:=fetch_p3 (p+j/8) (by omega) (j%8) (by omega) t (by
    rw [ip,addr];apply congrArg cpc;unfold p3Index;omega)
  simpa only [stream3,List.getElem_ofFn,←donor3 ⟨j%8,by omega⟩] using h

theorem listedNew3 (g n : Nat) (pos : 1≤g) (small : g+n≤4096) :
    Listed (F64BImage.submission.image .commit) (cpc (84028+8*g)) (stream3 n) := by
  intro j hj t ip
  have fit : j<8*n := by simpa [stream3] using hj
  let i:=84028+8*g+j
  have ref:=BLeafSites.word3 i (by dsimp [i];omega) (by dsimp [i];omega)
  have mod_ : (i-84028)%8=j%8 := by dsimp [i];omega
  rw [BSites.fetched (n:=i) (by dsimp [i];omega) (ip.trans (addr ..)),ref,mod_]
  have h:=code3 ⟨j%8,by omega⟩
  simpa only [stream3,List.getElem_ofFn] using decoded _ _ h

/-- A full or partial donor tile executing at any noninitial pair in the fused macroblock. -/
theorem pass3 (E D n p g fuel : Nat) (s : MachineState) (fit : p+n≤1024) (lo : 1≤g) (hi : g+n≤4096)
    (ready : Loop3 s E D p) :
    let d := cpc (84028+8*g) - s.pc
    execute (F64BImage.submission.image .commit) (8*n+fuel) (Relocate.shift d s) true =
      (do let u ← pass3Loop E D n p s
          let e ← execute (F64BImage.submission.image .commit) fuel (Relocate.shift d u) true
          pure (e.charge (66*n) (2*n))) := by
  intro d
  have len : (stream3 n).length=8*n := List.length_ofFn
  have start : s.pc+d=cpc (84028+8*g) := by dsimp [d]; rw [BitVec.add_comm s.pc, BitVec.sub_add_cancel]
  rw [←len]
  apply Relocate.transferPass packedWideCommitImage
  · rw [ready.pc];exact listedOld3 _ _ fit
  · rw [start];exact listedNew3 _ _ lo hi
  · rw [len,←Nat.add_zero (8*n),pass3_run E D n p s fit ready 0,map_eq_bind_pure_comp]
    apply bind_congr;intro u
    simp only [execute,pure_bind,Function.comp_apply,Relocate.cutoff,Execution.charge,Nat.add_zero]
end CommitGolfCandidate.F64.BLeaf
