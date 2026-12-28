import CommitGolfCandidate.S16WriterInput
import CommitGolfCandidate.S4OutputFrame
import CommitGolfCandidate.S16Iter
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (W byte wordAt Moved Wrote indexBase valueBase proofBase)
open S4.Open (Contains)
set_option Elab.async false
set_option maxHeartbeats 350000
attribute [local irreducible] readBuffer
def Reads (start s : MachineState) := ∀ q,4294971424≤q → q<valueBase → byte s q=byte start q
def Capacity (s : MachineState) (n : Nat) := ∀ h,h<n → wordAt s (2048+8*h)=W (base h)
def marked (xs : List Index) (j : Nat) := xs.any (fun i=>atLevel i.val cap==j)
def Marks (s : MachineState) (xs : List Index) := ∀ j,j<360 → byte s (1024+j)=if marked xs j then 1 else 0
structure Output (start s : MachineState) (p : Proof) (xs : List Index) (tableCount : Nat) : Prop where
  reads : Reads start s
  table : Capacity s tableCount
  flags : Marks s xs
  bytes : Contains s proofBase p
theorem Output.mem {start s p xs z t} (a : Output start s p xs z) (eq:t.mem=s.mem) : Output start t p xs z :=
  ⟨fun q lo hi=>by simpa only [byte,MachineState.getByte,MachineState.getMem,eq] using a.reads q lo hi,
   fun h b=>by simpa only [wordAt,MachineState.getMem,eq] using a.table h b,
   fun j b=>by simpa only [byte,MachineState.getByte,MachineState.getMem,eq] using a.flags j b,a.bytes.mem eq⟩

theorem Reads.read {start s} (v : Reads start s) (a n : Nat) (lo : 4294971424≤a) (hi : a+n≤valueBase) :
    readBuffer s a n=readBuffer start a n :=
  R4.readBuffer_congr s start a n (fun j hj=>v _ (by omega) (by omega))
theorem bytes_here {start s} (v : Reads start s) (a n : Nat) (lo : 4294971424≤a) (hi : a+n≤valueBase) :
    Contains s a (Late.bytes (n:=n) (readBuffer start a n)) := by
  intro j bound
  have good : j<n := by simpa only [Late.bytes,List.length_ofFn] using bound
  have b:=read_buffer_byte start a n j good
  exact (v _ (by omega) (by omega)).trans (by simpa only [Late.bytes,List.getElem_ofFn,byte,W] using b.symm)

theorem Output.copy {start s p xs z t} (state : Output start s p xs z) (size : z≤22) (a n : Nat) (lo : 4294971424≤a)
    (hi : a+n≤valueBase) (room : proofBase+p.length+n≤2^64) (move : Moved s t a (proofBase+p.length) n) :
    Output start t (p++Late.bytes (n:=n) (readBuffer start a n)) xs z := by
  have order : valueBase≤proofBase:=by decide
  have lowByte (q : Nat) (bq : q<proofBase) : byte t q=byte s q := by
    rw [move q (bq.trans (by decide : proofBase<2^64)),if_neg (by omega)]
  refine ⟨fun q low high=>(lowByte _ (by omega)).trans (state.reads q low high),?_,
    fun j hj=>(lowByte _ (by dsimp [proofBase];omega)).trans (state.flags j hj),
    state.bytes.copy (bytes_here state.reads a n lo hi) List.length_ofFn move room⟩
  intro h bh
  let addr:=2048+8*h
  have read:=R4.readBuffer_congr t s addr 8 (fun j hj=>lowByte _ (by dsimp [addr,proofBase];omega))
  have al:addr%8=0:=by dsimp [addr];omega
  exact (wordExact t addr al).trans (read.trans ((wordExact s addr al).symm.trans (state.table h bh)))

theorem Output.mark {start s p xs z t} (state : Output start s p xs z) (size : z≤22) (outBound : proofBase+p.length≤2^64) (i : Index)
    (w : Wrote s t (1024+atLevel i.val cap) 1 (fun _=>1)) :
    Output start t p (xs++[i]) z := by
  let j:=atLevel i.val cap
  have bound : j<360:=atBound i (12 : Fin 22)
  have keep (a : Nat) (lo : 1384≤a) (hi : a<2^64) : byte t a=byte s a:=by
    rw [w a hi,if_neg (by dsimp [j] at bound;omega)]
  refine ⟨fun q lo hi=>(keep _ (by omega) (by unfold valueBase at hi;omega)).trans (state.reads q lo hi),?_,?_,
    state.bytes.scratch w (by unfold proofBase;dsimp [j] at bound;omega) outBound⟩
  · intro h fit
    let a:=2048+8*h
    have read:=R4.readBuffer_congr t s a 8 (fun n bn=>keep _ (by dsimp [a];omega) (by dsimp [a];omega))
    have al : a%8=0:=by dsimp [a];omega
    exact (wordExact t a al).trans (read.trans ((wordExact s a al).symm.trans (state.table h fit)))
  · intro k hk
    rw [w _ (by omega)]
    by_cases same:k=j
    · subst k;simp [marked,List.any_append,j]
    · rw [if_neg (by change ¬(1024+j≤1024+k ∧ 1024+k<1024+j+1);omega)]
      have ne:atLevel i.val cap≠k:=Ne.symm same
      simpa [marked,List.any_append,ne] using state.flags k hk

end CommitGolfCandidate.S16.Open
