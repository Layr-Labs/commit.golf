import CommitGolfCandidate.C3PTranscript
import CommitGolfCandidate.F64LeafCursors
import CommitGolfCandidate.F64BLeafTiles
import CommitGolfCandidate.F64Charges
import CommitGolfCandidate.F64LeafSegments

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
set_option pp.maxSteps 900

private theorem resetPC (s : MachineState) (old target : Word) :
    Relocate.shift (target - (s.setPC old).pc) (s.setPC old) = s.setPC target :=
  shiftedStart (s.setPC old) target

private theorem drawFive (f : ProbComp PairWord) :
    (List.range 4096).mapM (fun _ => f) = (do
      let a ← (List.range 1).mapM (fun _ => f)
      let b ← (List.range 1023).mapM (fun _ => f)
      let c ← (List.range 1024).mapM (fun _ => f)
      let d ← (List.range 1024).mapM (fun _ => f)
      let e ← (List.range 1024).mapM (fun _ => f)
      pure ((a ++ b) ++ c ++ d ++ e)) := by
  rw [range_mapM_4096]
  let tile := (List.range 1024).mapM (fun _ => f)
  have splice := congrArg (fun first : ProbComp (List PairWord) => do
      let a ← first; let c ← tile; let d ← tile; let e ← tile; pure (a ++ c ++ d ++ e))
    (range_mapM_add f 1 1023)
  simpa only [bind_assoc, pure_bind, tile] using splice

theorem runPass2Full (o : Oracle) (m : Nat) (hm : m < 2048) (s : MachineState) (fuel : Nat)
    (hpc : s.pc = cpc 75833) (hx18 : s.getReg .x18 = wordAddress (E0 (4 * m)))
    (hx5 : s.getReg .x5 = 2) (hx11 : s.getReg .x11 = 32) :
    o.run (execute commitImg (8192 + fuel) s true) =
      ((List.range 4096).mapM (fun _ => ($ᵗ PairWord : ProbComp PairWord)) >>= fun ws =>
        (fun p : Execution × Nat => (p.1.charge 24576 0, p.2)) <$>
          o.run (execute commitImg fuel (pass2Det4 m ws s) true)) := by
  have eb0 := e0_4m m 0 hm (by decide)
  have eb1 := e0_4m m 1 hm (by decide)
  have eb2 := e0_4m m 2 hm (by decide)
  have eb3 := e0_4m m 3 hm (by decide)
  let s0 := (s.setReg .x10 (wordAddress (E0 (4 * m) - 34))).setPC (cpc (p2Index 0))
  have inv0 : Loop2 s0 (E0 (4 * m)) 0 := ⟨rfl, rfl, eb0.1, eb0.2.1, hx5, hx11⟩
  rw [show 8192 + fuel = 2 + (2 * 1023 + (2 * 1024 + (2 * 1024 + (2 * 1024 + fuel)))) by omega,
      pass2First (E0 (4 * m)) _ s hpc hx18 eb0.1 eb0.2.1 hx5 hx11, pass2_run_o]
  rw [drawFive]
  simp only [bind_assoc, pure_bind]
  apply bind_congr_of_forall_mem_support; intro w0a hw0a
  have hlen0a : w0a.length = 1 := by
    have := TwoPermutationPrototype.PackedOpening.mapM_support _ _ w0a hw0a; simpa using this.1
  rcases List.length_eq_one_iff.mp hlen0a with ⟨a0, rfl⟩
  let u0 := pass2Det (E0 (4 * m)) [a0] 0 s0
  have invU0 : Loop2 u0 (E0 (4 * m)) 1 := (loop2_next s0 (E0 (4 * m)) 0 inv0 (by decide) a0).1
  have hshift0 : Relocate.shift (cpc 75833 - cpc (p2Index 0)) u0 = Relocate.shift (cpc (75833 + 2 * 1) - u0.pc) u0 := by
    rw [invU0.pc]; unfold Relocate.shift; congr 1 <;> decide
  have h1 := pass2 (E0 (4 * m)) 1023 1 1 (2 * 1024 + (2 * 1024 + (2 * 1024 + fuel))) u0 (by decide) (by decide) (by decide) invU0
  simp only [runCharge, map_bind]
  rw [hshift0, h1, pass2_run_o, map_bind]
  simp only [runCharge, Functor.map_map]
  apply bind_congr_of_forall_mem_support; intro w0b hw0b
  have hlen0b : w0b.length = 1023 := by
    have := TwoPermutationPrototype.PackedOpening.mapM_support _ _ w0b hw0b; simpa using this.1
  let w0 := [a0] ++ w0b
  have hlen0 : w0.length = 1024 := by simp [w0, hlen0b]
  have ht0eq : pass2Det (E0 (4 * m)) w0b 1 u0 = pass2Det (E0 (4 * m)) w0 0 s0 := rfl
  rw [ht0eq]
  let t0 := pass2Det (E0 (4 * m)) w0 0 s0
  have m0 := pass2_memory (E0 (4 * m)) w0 hlen0 s0 inv0
  let s1 := t0.setPC (cpc (p2Index 0))
  have inv1 : Loop2 s1 (E0 (4 * m + 1)) 0 :=
      resetLoop2 (n := 4*m) m0.1 eb1.2.1
  have hshift1 : Relocate.shift (cpc (75833 + 2 * 1) - u0.pc) t0 = Relocate.shift (cpc (75833 + 2 * 1024) - s1.pc) s1 := by
    have move := shiftedEnd u0 t0 invU0.pc m0.1.pc (target := cpc 75835) (next := cpc 77881) (by decide)
    exact move.trans (resetPC t0 (cpc (p2Index 0)) (cpc 77881)).symm
  have h2 := pass2 (E0 (4 * m + 1)) 1024 0 1024 (2 * 1024 + (2 * 1024 + fuel)) s1 (by decide) (by decide) (by decide) inv1
  try simp only [Functor.map_map]
  rw [hshift1, h2, pass2_run_o, map_bind]
  simp only [runCharge, Functor.map_map]
  apply bind_congr_of_forall_mem_support; intro w1 hw1
  have hlen1 : w1.length = 1024 := by
    have := TwoPermutationPrototype.PackedOpening.mapM_support _ _ w1 hw1; simpa using this.1
  let t1 := pass2Det (E0 (4 * m + 1)) w1 0 s1
  have m1 := pass2_memory (E0 (4 * m + 1)) w1 hlen1 s1 inv1
  let s2 := t1.setPC (cpc (p2Index 0))
  have inv2 : Loop2 s2 (E0 (4 * m + 2)) 0 :=
      resetLoop2 (n := 4*m+1) m1.1 eb2.2.1
  have hshift2 : Relocate.shift (cpc (75833 + 2 * 1024) - s1.pc) t1 = Relocate.shift (cpc (75833 + 2 * 2048) - s2.pc) s2 := by
    have move := shiftedEnd s1 t1 inv1.pc m1.1.pc (target := cpc 77881) (next := cpc 79929) (by decide)
    exact move.trans (resetPC t1 (cpc (p2Index 0)) (cpc 79929)).symm
  have h3 := pass2 (E0 (4 * m + 2)) 1024 0 2048 (2 * 1024 + fuel) s2 (by decide) (by decide) (by decide) inv2
  try simp only [Functor.map_map]
  rw [hshift2, h3, pass2_run_o, map_bind]
  simp only [runCharge, Functor.map_map]
  apply bind_congr_of_forall_mem_support; intro w2 hw2
  have hlen2 : w2.length = 1024 := by
    have := TwoPermutationPrototype.PackedOpening.mapM_support _ _ w2 hw2; simpa using this.1
  let t2 := pass2Det (E0 (4 * m + 2)) w2 0 s2
  have m2 := pass2_memory (E0 (4 * m + 2)) w2 hlen2 s2 inv2
  let s3 := t2.setPC (cpc (p2Index 0))
  have inv3 : Loop2 s3 (E0 (4 * m + 3)) 0 :=
      resetLoop2 (n := 4*m+2) m2.1 eb3.2.1
  have hshift3 : Relocate.shift (cpc (75833 + 2 * 2048) - s2.pc) t2 = Relocate.shift (cpc (75833 + 2 * 3072) - s3.pc) s3 := by
    have move := shiftedEnd s2 t2 inv2.pc m2.1.pc (target := cpc 79929) (next := cpc 81977) (by decide)
    exact move.trans (resetPC t2 (cpc (p2Index 0)) (cpc 81977)).symm
  have h4 := pass2 (E0 (4 * m + 3)) 1024 0 3072 fuel s3 (by decide) (by decide) (by decide) inv3
  try simp only [Functor.map_map]
  rw [hshift3, h4, pass2_run_o, map_bind]
  simp only [runCharge, Functor.map_map]
  apply bind_congr_of_forall_mem_support; intro w3 hw3
  have hlen3 : w3.length = 1024 := by
    have := TwoPermutationPrototype.PackedOpening.mapM_support _ _ w3 hw3; simpa using this.1
  let t3 := pass2Det (E0 (4 * m + 3)) w3 0 s3
  have m3 := pass2_memory (E0 (4 * m + 3)) w3 hlen3 s3 inv3
  have hws0 : (w0 ++ w1 ++ w2 ++ w3).take 1024 = w0 := by
    rw [List.append_assoc, List.append_assoc, List.take_left' hlen0]
  have hws1 : ((w0 ++ w1 ++ w2 ++ w3).drop 1024).take 1024 = w1 := by
    rw [List.append_assoc, List.append_assoc, List.drop_left' hlen0, List.take_left' hlen1]
  have hws2 : ((w0 ++ w1 ++ w2 ++ w3).drop 2048).take 1024 = w2 := by
    rw [show (2048 : Nat) = 1024 + 1024 by rfl, ← List.drop_drop,
        List.append_assoc, List.append_assoc, List.drop_left' hlen0, List.drop_left' hlen1, List.take_left' hlen2]
  have hws3 : (w0 ++ w1 ++ w2 ++ w3).drop 3072 = w3 := by
    rw [show (3072 : Nat) = 1024 + (1024 + 1024) by rfl, ← List.drop_drop, ← List.drop_drop,
        List.append_assoc, List.append_assoc, List.drop_left' hlen0, List.drop_left' hlen1, List.drop_left' hlen2]
  have hEnd : Relocate.shift (cpc (75833 + 2 * 3072) - s3.pc) t3 = pass2Det4 m (w0 ++ w1 ++ w2 ++ w3) s := by
    unfold pass2Det4 Relocate.shift
    rw [hws0, hws1, hws2, hws3, inv3.pc, m3.1.pc]; congr 1 <;> decide
  rw [hEnd]
  try simp only [Functor.map_map]
  congr 1
  funext ⟨⟨ex, st, cycles, calls⟩, n⟩
  simp only [Function.comp_def, Execution.charge, Nat.zero_add, ← Nat.add_assoc] <;> rfl

end CommitGolfCandidate.F64.BFirstPairs
