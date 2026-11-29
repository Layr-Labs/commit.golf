import CommitGolfCandidate.RungARotation
import CommitGolfCandidate.RungAWrite
namespace CommitGolfCandidate.RungA.Rot
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 Late Kernel
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
attribute [local irreducible] execute readBuffer DetRun
structure Obs (o : Oracle) (d : Data o) (c : Kernel.Layout) (b : Bank) (s : MachineState) : Prop where
  env : Env s
  rows : ∀ j,j<c.limit → readBuffer s (address c (.leaf j)) 96=d.row j
  scratch : ∀ n,n<32 → readBuffer s (32*n) 32=d.eval (b.cells n)
  out : ∀ v,b.out=some v → readBuffer s (location c .output) 32=d.eval v
  ptr : ∀ dst,b.ptr=some dst → s.getReg .x12=Z (location c dst)

theorem actualWord {o d c b s} (live : Obs o d c b s) (src : Source) (sh : Bool)
    (ok : ReadOK c sh src) :
    mask sh (o.compression (readBuffer s (address c src) 96))=d.eval (b.word src sh) := by
  cases src with
  | leaf j=>change j<c.limit ∧ sh=false at ok;rw [ok.2,live.rows j ok.1];rfl
  | scratch n=>
    change n+2<32 at ok
    rw [readTriple]
    change mask sh (o.compression (readBuffer s (32*n+64) 32 ++ readBuffer s (32*n+32) 32 ++ readBuffer s (32*n) 32))=_
    rw [show 32*n+64=32*(n+2) by omega,show 32*n+32=32*(n+1) by omega,live.scratch _ (by omega),live.scratch _ (by omega),live.scratch _ (by omega)]
    rfl
theorem storedFacts {o d c b s t} (live : Obs o d c b s) (dst : Dest)
    (small : DestOK dst)
    (v : Term) (stored : readBuffer t (location c dst) 32=d.eval v)
    (away : MemPreservedOutside s t (location c dst) (location c dst+32))
    (st : Stable s t) :
    Kernel.Frame c s t ∧ R4.Env t ∧
      (∀ j,j<c.limit → readBuffer t (address c (.leaf j)) 96=d.row j) ∧
      (∀ n,n<32 → readBuffer t (32*n) 32=d.eval ((b.put dst v).cells n)) ∧
      (∀ z,(b.put dst v).out=some z → readBuffer t (location c .output) 32=d.eval z) := by
  have db:=destBounds c
  have size:=(show c.limit≤24 from c.small)
  have group:=c.gfit
  refine ⟨?_,Env.stable live.env st,?_,?_,?_⟩
  · intro a n lo hi range
    apply away.readBuffer_eq hi
    cases dst with
    | scratch j=>change j<32 at small;exact Or.inr (by change 32*j+32≤a;omega)
    | output=>exact range
  · intro j valid
    apply (away.readBuffer_eq ?_ (Or.inr ?_)).trans (live.rows j valid)
    · dsimp [address,rowPtr,rowBase,displacement];omega
    · cases dst with
      | scratch i=>change i<32 at small;dsimp [location,address,rowPtr,rowBase,displacement];omega
      | output=>change location c .output+32≤rowPtr c+displacement j;dsimp [rowPtr,rowBase,displacement];omega
  · intro n fit
    cases dst with
    | scratch j=>
      change readBuffer t (32*n) 32=d.eval (if n=j then v else b.cells n)
      by_cases eq : n=j
      · subst j;rw [if_pos rfl];exact stored
      · rw [if_neg eq];exact (away.readBuffer_eq (by omega) (scratchApart n j eq)).trans (live.scratch _ fit)
    | output=>exact (away.readBuffer_eq (by omega) (Or.inl (by omega))).trans (live.scratch _ fit)
  · intro z mem
    cases dst with
    | output=>change some v=some z at mem;cases mem;exact stored
    | scratch j=>
      change j<32 at small
      exact (away.readBuffer_eq (by omega) (Or.inr (by change 32*j+32≤location c .output;omega))).trans (live.out z mem)

end CommitGolfCandidate.RungA.Rot
