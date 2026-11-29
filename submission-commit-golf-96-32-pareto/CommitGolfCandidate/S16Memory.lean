import CommitGolfCandidate.S16Fusion
import CommitGolfCandidate.RungAClear
set_option Elab.async false
namespace CommitGolfCandidate.S16.Fusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 Late RungA.Kernel
set_option maxHeartbeats 1500000
attribute [local irreducible] execute readBuffer DetRun
structure Group where
  index : Nat
  limit : Nat
  range : index<621379
  small : limit≤27

def location (g : Group) : Dest → Nat
  | .scratch j => 32*j
  | .output => 5070451840+32*g.index
def address (g : Group) : Source → Nat
  | .scratch j => 32*j
  | .leaf j => rowBase+slotDelta (27*g.index+j)
def Apart (a n b : Nat) := a+n≤b ∨ b+32≤a
def Frame (g : Group) (s t : MachineState) := ∀ a n,1024≤a → a+n≤2^64 → Apart a n (location g .output) →
    readBuffer t a n=readBuffer s a n
theorem destBounds (g : Group) : 5070451840≤location g .output ∧ location g .output+32≤5090336032 ∧ location g .output%8=0 := by
  have:=g.range;dsimp [location];omega
def SourceOK (g : Group) : Source → Prop | .leaf j=>j<g.limit | .scratch n=>n+2<32
def DestOK : Dest → Prop | .output=>True | .scratch j=>j<32
def ReadOK (g : Group) (sh : Bool) : Source → Prop | .leaf j=>j<g.limit ∧ sh=false | .scratch n=>n+2<32
theorem sourceBounds (g : Group) (src : Source) (ok : SourceOK g src) :
    address g src%8=0 ∧ address g src+96≤MEMORY_BYTES := by
  cases src with
  | scratch n=>change n+2<32 at ok;dsimp [address,MEMORY_BYTES];omega
  | leaf j=>change j<g.limit at ok;have:=g.range;have:=g.small;dsimp [address,slotDelta,rowBase,MEMORY_BYTES];omega
structure Data (o : Oracle) where
  row : Nat→Late.Block
  saved : Nat→Late.Digest
def Data.eval {o} (d : Data o) := value o.compression (fun j=>o.compression (d.row j)) d.saved

theorem env_stable {s t} (e : Env s) (st : Stable s t) : Env t :=
  ⟨(st _ (by unfold stableReg;decide)).trans e.mode,(st _ (by unfold stableReg;decide)).trans e.kind,
   (st _ (by unfold stableReg;decide)).trans e.width,(st _ (by unfold stableReg;decide)).trans e.root⟩

theorem scratchApart (i j : Nat) (ne : i≠j) : Apart (32*i) 32 (32*j) := by unfold Apart;omega
structure Obs (o : Oracle) (d : Data o) (c : Group) (b : Bank) (s : MachineState) : Prop where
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
    Frame c s t ∧ R4.Env t ∧
      (∀ j,j<c.limit → readBuffer t (address c (.leaf j)) 96=d.row j) ∧
      (∀ n,n<32 → readBuffer t (32*n) 32=d.eval ((b.put dst v).cells n)) ∧
      (∀ z,(b.put dst v).out=some z → readBuffer t (location c .output) 32=d.eval z) := by
  have db:=destBounds c
  have size:=(show c.limit≤27 from c.small)
  have group:=c.range
  refine ⟨?_,env_stable live.env st,?_,?_,?_⟩
  · intro a n lo hi range
    apply away.readBuffer_eq hi
    cases dst with
    | scratch j=>change j<32 at small;exact Or.inr (by change 32*j+32≤a;omega)
    | output=>exact range
  · intro j valid
    apply (away.readBuffer_eq ?_ (Or.inr ?_)).trans (live.rows j valid)
    · dsimp [address,rowBase,slotDelta];omega
    · cases dst with
      | scratch i=>change i<32 at small;dsimp [location,address,rowBase,slotDelta];omega
      | output=>change location c .output+32≤rowBase+slotDelta (27*c.index+j);dsimp [rowBase,slotDelta];omega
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

end CommitGolfCandidate.S16.Fusion
