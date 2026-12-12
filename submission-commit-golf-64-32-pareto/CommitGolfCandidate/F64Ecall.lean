import CommitGolfCandidate.F64Exec

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] execute writeBits readBuffer

/-- Keep the query abstract while checking the interpreter equation. -/
theorem compressionQuery (o : Oracle) (im : Image) (s : MachineState) (q : BitVec COMPRESSION_INPUT_LENGTH)
    (dest : Word) (site : fetch im s=some (.base .ECALL)) (mode : s.getReg .x5=0)
    (input : oracleInput s=some (.inl q)) (out : s.getReg .x12=dest) :
    DetRun o im s 1 (writeBits s dest (o.compression q)) 8 1 := by
  intro fuel
  rw [Nat.add_comm 1 fuel]
  simp only [execute,site,mode,ite_true,input]
  change o.run ((liftM (World.query (.inr (.inl q))) : OracleComp World _) >>=
    fun answer => execute im fuel (writeBits s (s.getReg .x12) answer) true >>= fun e =>
      pure (e.charge 8 1))=_
  rw [oracle_run_public_bind,out]
  change (o.run (execute im fuel (writeBits s dest (o.compression q)) true >>=
     fun e => pure (e.charge 8 1)) >>= fun p => pure (p.1,1+p.2))=_
  have mapped : (execute im fuel (writeBits s dest (o.compression q)) true >>= fun e=>pure (e.charge 8 1))=
     (fun e : Execution=>e.charge 8 1) <$> execute im fuel (writeBits s dest (o.compression q)) true := by
    rw [map_eq_bind_pure_comp];rfl
  rw [mapped,oracle_run_map,bind_map_left,map_eq_bind_pure_comp]
  apply bind_congr;intro ⟨e,k⟩;rfl

theorem compressionInput (s : MachineState) (src dst : Nat)
    (xi : s.getReg .x10 = BitVec.ofNat 64 src) (xo : s.getReg .x12=BitVec.ofNat 64 dst)
    (len : s.getReg .x11=64) (kind : s.getReg .x13=0)
    (sa : src%8=0) (da : dst%8=0) (sb : src+64≤MEMORY_BYTES) (db : dst+32≤MEMORY_BYTES) :
    oracleInput s = some (.inl (readBuffer s src 64)) := by
  have equal := TwoPermutationPrototype.RV64.C3Leaves.oracle_input_compression_on s (src/8) (dst/8)
    (by unfold MEMORY_BYTES at sb;omega) (by unfold MEMORY_BYTES at db;omega)
    (by rw [xi];unfold TwoPermutationPrototype.RV64.wordAddress;congr 1;omega)
    (by rw [xo];unfold TwoPermutationPrototype.RV64.wordAddress;congr 1;omega)
    len kind
  rwa [show 8*(src/8)=src by omega] at equal

end CommitGolfCandidate.F64
