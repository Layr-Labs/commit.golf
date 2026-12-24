import CommitGolfCandidate.R4Memory
import CommitGolfCandidate.S5LeafWrites
import CommitGolfCandidate.S5TaggedMemory
import CommitGolfCandidate.S5MaskCore
import CommitGolfCandidate.S10Inputs
import CommitGolfCandidate.RungAMemory
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 750000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Chained (Output)
open S5Machine (tagStore store read_after_store_outside store_away)
open S4.Machine (W byte)
abbrev Words := Nat→Word
def words (s : MachineState) : Words := fun i=>s.getMem (W (8*i))
def Models (s : MachineState) (f : Words) := ∀ i,i<2^33 → words s i=f i
def put (f : Words) (a : Nat) (v : Word) : Words := fun i=>if 8*i=a then v else f i
def digest (f : Words) (a : Nat) (v : Output) : Words := fun i=>
  if a≤8*i ∧ 8*i<a+32 then v.extractLsb' (64*(i-a/8)) 64 else f i
theorem Models.start (s : MachineState) : Models s (words s) := fun _ _=>rfl
theorem Models.mem {s u : MachineState} {f : Words} (old:Models s f) (eqm:u.mem=s.mem) : Models u f := by
  intro i hi;change u.mem _=_;rw [eqm];exact old i hi
theorem Models.word {s f} (old:Models s f) (a : Nat) (v : Word) (fit:a<2^36) :
    Models (s.setMem (W a) v) (put f a v) := by
  intro i hi;unfold words put
  by_cases eq:8*i=a
  · rw [if_pos eq,eq];exact MachineState.getMem_setMem_eq
  · have diff:W (8*i)≠W a:=by intro e;have z:=congrArg BitVec.toNat e;change (8*i)%2^64=a%2^64 at z;omega
    rw [if_neg eq,MachineState.getMem_setMem_ne diff];exact old i hi
theorem Models.reply {s f} (old:Models s f) (a : Nat) (v : Output) (al:a%8=0) (fit:a+32≤2^36) :
    Models (store s a v) (digest f a v) := by
  intro i hi;unfold digest
  by_cases inside:a≤8*i ∧ 8*i<a+32
  · rw [if_pos inside];obtain ⟨lo,more⟩:=inside
    have addr:a+8*(i-a/8)=8*i:=by omega
    have e:=S5Machine.output_word s a (i-a/8) v al (by omega)
    rw [addr] at e;exact e
  · rw [if_neg inside]
    have eq:=store_away s a v (8*i) 8 (by omega) (by omega) (by omega)
    have ref (u : MachineState):words u i=readBuffer u (8*i) 8:=S10.wordExact u _ (by omega)
    exact (ref _).trans (eq.trans ((ref _).symm.trans (old i hi)))
theorem Models.read {s u f g} (a n : Nat) (fit:a+n≤2^36) (sm:Models s f) (um:Models u g)
    (same:∀ i,a/8 ≤ i → 8*i<a+n → f i=g i) : readBuffer s a n=readBuffer u a n := by
  apply RungA.readEqual;intro k bk
  rw [S4.Machine.byteWord,S4.Machine.byteWord]
  apply congrArg (fun w=>extractByte w ((a+k)%8))
  have b:(a+k)/8<2^33:=by omega
  exact (sm _ b).trans ((same _ (by omega) (by omega)).trans (um _ b).symm)
theorem Models.all {s u f} (sm:Models s f) (um:Models u f) (a n : Nat) (fit:a+n≤2^36) :
    readBuffer s a n=readBuffer u a n := sm.read a n fit um (fun _ _ _=>rfl)
theorem Models.zero {s f} (sm:Models s f) (a n : Nat) (fit:a+n≤2^36)
    (empty:∀ i,a/8 ≤ i → 8*i<a+n → f i=0) : readBuffer s a n=0 := by
  apply R4.readBuffer_zero_of_bytes;intro k bk
  change byte s (a+k)=0
  rw [S4.Machine.byteWord,show s.getMem (W (8*((a+k)/8)))=0 from (sm _ (by omega)).trans (empty _ (by omega) (by omega))]
  exact (show ∀ z : Fin 8,extractByte 0 z.val=0 by decide) ⟨(a+k)%8,by omega⟩
theorem Models.digestRead {s f a v} (sm:Models s (digest f a v)) (al:a%8=0) (fit:a+32≤2^36) :
    readBuffer s a 32=v := by
  let u:=store s a v
  have eq:readBuffer s a 32=readBuffer u a 32:=by
    refine Models.read a 32 fit sm ((Models.start s).reply a v al fit) ?_
    intro i lo hi;unfold digest;rw [if_pos (by omega),if_pos (by omega)]
  exact eq.trans (S5Machine.store_read ..)
end CommitGolfCandidate.RungD.Stream
