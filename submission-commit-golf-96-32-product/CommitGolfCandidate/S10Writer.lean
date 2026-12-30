import CommitGolfCandidate.S10Chunk
import CommitGolfCandidate.S10Table
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Machine (W Safe Wrote byte proofBase)
def completed (n : Nat) := n-n%64
def outBit (s : MachineState) (j : Nat) := (byte s (proofBase+j/8)).getLsbD (j%8)
structure Cursor (tape : Nat→Bool) (n : Nat) (s : MachineState) : Prop where
  filled : ∀ j,j<completed n → outBit s j=tape j
  pending : n%64≠0 → ∀ j,j<64 → (s.getReg .x20).getLsbD j=if j<n%64 then tape (completed n+j) else false
theorem Cursor.mem {tape : Nat→Bool} {n : Nat} {s t : MachineState} (h : Cursor tape n s)
    (same : t.mem=s.mem) (carry : t.getReg .x20=s.getReg .x20) : Cursor tape n t := by
  refine ⟨fun j hj=>?_,fun nz j hj=>by rw [carry];exact h.pending nz j hj⟩
  simpa only [outBit,byte,MachineState.getByte,MachineState.getMem,same] using h.filled j hj

def Protect (s t : MachineState) := ∀ a,a<2^64 → (a<proofBase ∨ proofBase+69400≤a) → byte t a=byte s a
theorem Protect.trans {s t u : MachineState} (h : Protect s t) (k : Protect t u) : Protect s u :=
  fun _ a b=>(k _ a b).trans (h _ a b)
theorem Protect.ofMem {s t : MachineState} (h : t.mem=s.mem) : Protect s t := by
  intro a _ _;simp only [byte,MachineState.getByte,MachineState.getMem,h]
theorem Protect.sources {td : Trapdoor} {ps : Positions} {s t : MachineState} (h : Protect s t)
    (known : Sources td ps s) : Sources td ps t := by
  intro q lo hi;rw [h q (by unfold Machine.valueBase at hi;omega) (Or.inl (by unfold Machine.valueBase proofBase at *;omega))]
  exact known q lo hi
theorem Protect.table {s t : MachineState} (h : Protect s t) (known : TableMem s) : TableMem t :=
  tableOfBytes known (fun a lo hi=>h a (by unfold capBase tableBase at hi;omega) (Or.inr (by unfold proofBase topBase capBase tableBase at *;omega)))

theorem advanceProtect {s t : MachineState} (k n : Nat) (v p : Word) (fit : k+n≤554829)
    (stored : if 64≤k%64+n then Wrote s t (proofBase+8*(k/64)) 8 (extractByte (mergeWord (k%64) v p)) else t.mem=s.mem) :
    Protect s t := by
  by_cases flush:64≤k%64+n
  · rw [if_pos flush] at stored;intro a ha away;rw [stored a ha,if_neg (by omega)]
  · rw [if_neg flush] at stored;exact Protect.ofMem stored
theorem advanceWord {s t : MachineState} (tape : Nat→Bool) (k n : Nat) (v : Word)
    (fit : k+n≤554829) (nlen : 0<n ∧ n≤64)
    (prior : Cursor tape k s) (input : ∀ j,j<n → v.getLsbD j=tape (k+j))
    (tail : (k%64+n)%64≠0 → t.getReg .x20=restWord (k%64) n v (mergeWord (k%64) v (s.getReg .x20)))
    (stored : if 64≤k%64+n then Wrote s t (proofBase+8*(k/64)) 8 (extractByte (mergeWord (k%64) v (s.getReg .x20))) else t.mem=s.mem) :
    Cursor tape (k+n) t ∧ Protect s t := by
  have r64:=Nat.mod_lt k (by decide : 0<64)
  have eqmod : (k+n)%64=(k%64+n)%64:=by omega
  have dest : proofBase+69400<2^64:=by decide
  have merge (j : Nat) (hj : j<64) (active : j<k%64+n) :
      (mergeWord (k%64) v (s.getReg .x20)).getLsbD j=tape (completed k+j) := by
    have zero (h : k%64≤j) (nz : k%64≠0) : (s.getReg .x20).getLsbD j=false:=by rw [prior.pending nz _ hj,if_neg (by omega)]
    rw [bitMerge _ _ hj zero]
    split
    next h=>rw [prior.pending (by omega) _ hj,if_pos h]
    next h=>rw [input _ (by omega)];congr 1;unfold completed;omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj
    by_cases flush:64≤k%64+n
    · rw [if_pos flush] at stored
      unfold outBit
      rw [stored (proofBase+j/8) (by unfold completed at hj;omega)]
      by_cases before:j<completed k
      · rw [if_neg (by unfold completed at before;omega)];exact prior.filled j before
      · rw [if_pos (by unfold completed at *;omega),bitOfByte _ _ _ (Nat.mod_lt _ (by decide))]
        rw [show 8*(proofBase+j/8-(proofBase+8*(k/64)))+j%8=j-completed k by unfold completed at *;omega]
        rw [merge _ (by unfold completed at *;omega) (by unfold completed at *;omega)]
        congr 1;omega
    · rw [if_neg flush] at stored
      exact (show outBit t j=outBit s j by simp only [outBit,byte,MachineState.getByte,MachineState.getMem,stored]).trans
        (prior.filled j (by unfold completed at *;omega))
  · intro nz j j64;rw [eqmod] at nz
    rw [eqmod,tail nz,bitRest _ _ _ _ _ r64 nlen j64 nz]
    split
    next yes=>
      split
      next low=>rw [merge j j64 (by omega)];congr 1;unfold completed;omega
      next hi=>rw [input _ (by omega)];congr 1;unfold completed;omega
    next=>rfl
  · by_cases flush:64≤k%64+n
    · rw [if_pos flush] at stored;intro a ha away;rw [stored a ha,if_neg (by omega)]
    · rw [if_neg flush] at stored;exact Protect.ofMem stored
end CommitGolfCandidate.S10
