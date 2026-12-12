import CommitGolfCandidate.S10Content
set_option Elab.async false
set_option maxRecDepth 12000
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Machine (W Runs proofBase)
open Late (Levels SaltTape)

/-- The raw view also witnesses successful termination and the cycle count for arbitrary trapdoors. -/
def rawTree (td : Trapdoor) : Levels :=
  (List.range 17).map fun h=>(List.range (S4.radix h*S4.rowCount h)).map fun j=>slice td (S4.nodeAddr h j) 32
def rawSalts (td : Trapdoor) : SaltTape := fun i=>slice td (sharedSaltAddr i.val) 24

theorem rawStorage (td : Trapdoor) : Storage td (rawTree td) (rawSalts td) := by
  refine ⟨?_,fun _=>rfl⟩
  intro h hi j hj
  simp only [Late.node,rawTree,List.getElem?_map,List.getElem?_range (show h<17 by omega),
    Option.map_some,Option.getD_some,List.getElem?_range hj]

end CommitGolfCandidate.S10
