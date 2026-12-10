import CommitGolfCandidate.F64BLeafHead
import CommitGolfCandidate.F64DetSegment

namespace CommitGolfCandidate.F64.BFirstPairs
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P

set_option Elab.async false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode pass1Loop pass3Loop pass1Det pass3Det
set_option maxHeartbeats 120000
set_option pp.maxSteps 500

private theorem fromTrace (o : Oracle) {α : Type} (trace : OracleComp World α) (out : α)
    (resume : α → MachineState) (im : Image) (s : MachineState) (steps cycles calls : Nat)
    (raw : ∀ fuel, execute im (steps + fuel) s true = (do
        let x ← trace; let e ← execute im fuel (resume x) true; pure (e.charge cycles calls)))
    (fixed : ∀ k : α → OracleComp World Execution, o.run (trace >>= k) =
        (fun p : Execution × Nat => (p.1, calls + p.2)) <$> o.run (k out)) :
    DetRun o im s steps (resume out) cycles calls := by
  intro fuel
  rw [raw, fixed]
  have mapped : (do let e ← execute im fuel (resume out) true; pure (e.charge cycles calls)) =
      (fun e : Execution => e.charge cycles calls) <$> execute im fuel (resume out) true := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [mapped, oracle_run_map, Functor.map_map] <;> rfl

theorem shiftedStart (t : MachineState) (target : Word) :
    Relocate.shift (target - t.pc) t = t.setPC target := by
  unfold Relocate.shift; rw [BitVec.add_comm t.pc, BitVec.sub_add_cancel]

theorem shiftedEnd (base t : MachineState) {start finish target next : Word}
    (hbase : base.pc = start) (ht : t.pc = finish) (delta : finish + (target - start) = next) :
    Relocate.shift (target - base.pc) t = t.setPC next := by
  unfold Relocate.shift; rw [ht, hbase, delta]

theorem pass1FirstCounted (o : Oracle) (E : Nat) (s : MachineState)
    (hpc : s.pc = cpc 10295) (hx10 : s.getReg .x10 = wordAddress E)
    (hlo : 32 ≤ E) (hhi : E + 65536 ≤ 2^33)
    (hx5 : s.getReg .x5 = 0) (hx11 : s.getReg .x11 = 64) (hx13 : s.getReg .x13 = 0) :
    let old := (s.setReg .x10 (wordAddress (E-32))).setPC (cpc (p1Index 0))
    DetRun o commitImg s 16 (Relocate.shift (cpc 10295 - cpc (p1Index 0))
      (pass1Det o.compression E 1 0 old)) 58 6 := by
  intro old
  exact fromTrace o (pass1Loop E 1 0 old) (pass1Det o.compression E 1 0 old)
    (Relocate.shift (cpc 10295 - cpc (p1Index 0))) commitImg s 16 58 6
    (fun fuel => pass1First E fuel s hpc hx10 hlo hhi hx5 hx11 hx13)
    (PairedLeaf.pass1_run_o o E 1 0 old)

theorem pass3FirstCounted (o : Oracle) (E D : Nat) (s : MachineState)
    (hpc : s.pc = cpc 84028) (hx18 : s.getReg .x18 = wordAddress E)
    (hx20 : s.getReg .x20 = wordAddress (D-25))
    (hlo : 32 ≤ E) (hd : 25 ≤ D) (hhi : E + 65536 ≤ 2^33) (hhiD : D+51200 ≤ 2^33)
    (hx5 : s.getReg .x5 = 0) (hx11 : s.getReg .x11 = 200) (hx13 : s.getReg .x13 = 1) :
    let old := ((s.setReg .x10 (wordAddress (E-32))).setReg .x12 (wordAddress (D-25))).setPC (cpc (p3Index 0))
    DetRun o commitImg s 8 (Relocate.shift (cpc 84028 - cpc (p3Index 0))
      (pass3Det (fun x => o.permutation x) E D 1 0 old)) 66 2 := by
  intro old
  exact fromTrace o (pass3Loop E D 1 0 old) (pass3Det (fun x => o.permutation x) E D 1 0 old)
    (Relocate.shift (cpc 84028 - cpc (p3Index 0))) commitImg s 8 66 2
    (fun fuel => pass3First E D fuel s hpc hx18 hx20 hlo hd hhi hhiD hx5 hx11 hx13)
    (PairedLeaf.pass3_run_o o E D 1 0 old)

theorem pass1Counted (o : Oracle) (E n p g : Nat) (s : MachineState)
    (fit : p+n≤1024) (lo : 1≤g) (hi : g+n≤4096) (ready : Loop1 s E p) :
    let back := Relocate.shift (cpc (10295+16*g) - s.pc)
    DetRun o commitImg (back s) (16*n) (back (pass1Det o.compression E n p s)) (58*n) (6*n) := by
  intro back
  exact fromTrace o (pass1Loop E n p s) (pass1Det o.compression E n p s) back commitImg (back s) (16*n) (58*n) (6*n)
    (fun fuel => BLeaf.pass1 E n p g fuel s fit lo hi ready)
    (PairedLeaf.pass1_run_o o E n p s)

theorem pass3Counted (o : Oracle) (E D n p g : Nat) (s : MachineState)
    (fit : p+n≤1024) (lo : 1≤g) (hi : g+n≤4096) (ready : Loop3 s E D p) :
    let back := Relocate.shift (cpc (84028+8*g) - s.pc)
    DetRun o commitImg (back s) (8*n)
      (back (pass3Det (fun x => o.permutation x) E D n p s)) (66*n) (2*n) := by
  intro back
  exact fromTrace o (pass3Loop E D n p s) (pass3Det (fun x => o.permutation x) E D n p s) back commitImg (back s) (8*n) (66*n) (2*n)
    (fun fuel => BLeaf.pass3 E D n p g fuel s fit lo hi ready)
    (PairedLeaf.pass3_run_o o E D n p s)

end CommitGolfCandidate.F64.BFirstPairs
