import CommitGolfCandidate.C19B.OpenBody
import CommitGolfCandidate.C19B.Execution

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! One public call in the opening VM. Its reply is arbitrary. The proof
of index separation works for both reply widths and for every byte. -/
theorem write_protect {n : Nat} (s : MachineState) (a : Word) (v : BitVec n)
    (lo : a.toNat + (n+7)/8 ≤ 8192) : Protect s (writeBits s a v) := by
  have aux (l : List Nat) (t : MachineState) (lim : ∀ i ∈ l, i < (n+7)/8) :
      Protect t (l.foldl (fun state i => state.setByte (a + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (v.toNat / 2 ^ (8*i)))) t) := by
    induction l generalizing t with
    | nil => exact Protect.refl _
    | cons i l ih =>
      rw [List.foldl_cons]
      refine Protect.trans ?_ (ih _ (fun j h => lim j (by simp [h])))
      intro x hx _
      have b := lim i (by simp)
      have ne : x ≠ alignToDword (a + BitVec.ofNat 64 i) := by
        intro eq; rw [eq,align_toNat,BitVec.toNat_add,BitVec.toNat_ofNat,two_pow_64] at hx; omega
      simp [MachineState.setByte,MachineState.setMem,ne]
  exact aux _ s (fun i hi => List.mem_range.mp hi)

structure SameRegs (s t : MachineState) : Prop where
  frame : Protect s t
  reg : ∀ r, t.getReg r = s.getReg r

theorem SameRegs.stable {s t : MachineState} (h : SameRegs s t) : Stable s t :=
  ⟨h.frame,h.reg _,h.reg _,h.reg _,h.reg _,h.reg _,h.reg _,h.reg _,h.reg _,
    h.reg _,h.reg _,h.reg _,h.reg _,h.reg _,h.reg _,h.reg _,by simp only [Hi,h.reg]⟩
theorem SameRegs.cursor {s t : MachineState} (h : SameRegs s t) {a b u : Nat}
    (c : Cursor a b u s) : Cursor a b u t :=
  ⟨(h.reg _).trans c.fast,(h.reg _).trans c.slow,(h.reg _).trans c.used⟩

theorem ask {s : MachineState} {p cost : Nat} (pc : At p s) (op : atWord p = some .ECALL)
    (tag : s.getReg .x5 = 0) (dest : (s.getReg .x12).toNat + (if cost = 8 then 32 else 200) ≤ 8192)
    (arg : ∃ q, oracleInput s = some q ∧ oracleCycles q = cost) :
    Seg s cost 1 (fun v => At (p+1) v ∧ SameRegs s v) := by
  obtain ⟨q,hq,rfl⟩ := arg
  have pos : 0 < oracleCycles q := by cases q <;> simp [oracleCycles,COMPRESSION_CYCLES,PERMUTATION_CYCLES]
  have bound : p < 10819 := by by_contra h; simp [atWord,h] at op
  have fetch := fetchO pc op
  intro enable f hf e he
  cases f with
  | zero => omega
  | succ f =>
    simp only [execute,fetch,tag,↓reduceIte,hq,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at he
    obtain ⟨v,_,z,hz,rfl⟩ := he
    obtain ⟨pp,rg⟩ := Prover.after_reply s (s.getReg .x12) q v
    refine ⟨_,f,z,⟨?_,?_,rg⟩,by omega,hz,rfl⟩
    · unfold At; rw [pp]; exact pc_next pc (by omega)
    · rcases q with _|_|_ <;>
        exact write_protect _ _ _ (by simp [oracleCycles,COMPRESSION_CYCLES,PERMUTATION_CYCLES] at dest
                                      simp only [COMPRESSION_OUTPUT_LENGTH,PERMUTATION_WIDTH]; omega)

end C19B.Op
