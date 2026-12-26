import CommitGolfCandidate.WireIn
import CommitGolfCandidate.InputMemory
import CommitGolfCandidate.K1Manifest

namespace CommitGolfCandidate.Wire
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CapB
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
attribute [local irreducible] execute ArtifactEncoding.decode

abbrev initialCheck (i : CheckInput) := K1Artifact.submission.initialState .check i
private theorem getReg (c : Submission) (i : CheckInput) (r : Reg) (h : r≠.x17) :
    (c.initialState .check (expand i)).getReg r=(c.initialState .check i).getReg r := by
  unfold Submission.initialState
  simp only [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h), TwoPermutationPrototype.Opening.getReg_setReg]
  simp only [MachineState.getReg,inputCount,expand]

private theorem original (i : CheckInput) (j : Nat) (hj : j < i.proof.length) (small : j<72160)
    (k : i.positions.card=128) : atP (initialCheck i) j=view i.proof j := by
  let c:=K1Artifact.submission
  have root : ¬(c.layout.commitment≤base+j ∧ base+j<c.layout.commitment+(DIGEST_BITS+7)/8) := by
    change ¬(4294971392≤13824430176+j ∧ 13824430176+j<4294971424);omega
  have ix : ¬(c.layout.indices≤base+j ∧ base+j<c.layout.indices+8*i.positions.card) := by
    change ¬(9395245088≤13824430176+j ∧ 13824430176+j<9395245088+8*i.positions.card);omega
  have vs : ¬(c.layout.values≤base+j ∧ base+j<c.layout.values+(LEAF_SIZE/8)*i.positions.card) := by
    change ¬(9529462880≤13824430176+j ∧ 13824430176+j<9529462880+256*i.positions.card);omega
  refine (initial_input_byte c .check i (base+j) (by unfold base;omega)).trans ?_
  have b : c.layout.proof=base := rfl
  simp only [inputByte,Submission.inputBuffers,List.find?_cons,fixedBuffer,positionsBuffer,valuesBuffer,
    Finset.length_sort,Finset.card_attach,root,ix,vs,decide_false,b,Nat.le_add_right,Nat.add_lt_add_iff_left,hj,
    true_and,and_self,decide_true,Nat.add_sub_cancel_left,view]

private theorem outside (i : CheckInput) (P : Proof) (q : Nat) (fit : q<2^64)
    (sep : q<base ∨ base+P.length≤q ∧ base+i.proof.length≤q) :
    gbyte (initialCheck {i with proof:=P}) q=gbyte (initialCheck i) q := by
  let c:=K1Artifact.submission
  refine (initial_input_byte c .check _ _ fit).trans (Eq.trans ?_ (initial_input_byte c .check _ _ fit).symm)
  have b : c.layout.proof=base := rfl
  have x : ¬(base≤q ∧ q<base+P.length) := by omega
  have y : ¬(base≤q ∧ q<base+i.proof.length) := by omega
  simp only [inputByte,Submission.inputBuffers,List.find?_cons,b,x,y,decide_false,List.find?_nil]

private theorem frame_congr (n : Nat) (v w : Bytes) (eq : ∀ q, q<n → v q=w q)
    (lo : 68352≤n) (j : Nat) (hj : j<n+256) : frame true n 256 v j=frame true n 256 w j := by
  unfold frame
  by_cases h : n≤j
  · rw [ite_eq_left ⟨rfl,h,hj⟩,ite_eq_left ⟨rfl,h,hj⟩]
    exact eq _ ((hole_bound (by omega)).trans_le lo)
  · simp only [h, false_and, and_false, ite_false, prefixByte, ite_true, eq j (by omega)]

private theorem memory (i : CheckInput) {t} (inc : Incoming i.positions.card i.proof.length (initialCheck i) t)
    (q : Nat) (fit : q<2^64) : gbyte t q=gbyte (initialCheck (expand i)) q := by
  have hm := inc.mem
  unfold expand
  by_cases h : cut i.positions.card (i.proof.length+256)
  · rw [ite_eq_left h] at hm ⊢
    have lim:=range_long h.2
    by_cases hit : base≤q ∧ q<base+(i.proof.length+256)
    · let j:=q-base
      have hj : j < i.proof.length+256 := by unfold j;omega
      rw [show q=base+j by unfold j;omega]
      refine (hm.byte j hj).trans ?_
      have replace := frame_congr i.proof.length (atP (initialCheck i)) (view i.proof)
        (fun k hk=>original i k hk (by omega) h.1) (by omega) j hj
      rw [replace,←emit_read true _ _ _ hj]
      exact (original {i with proof:=emit true i.proof.length i.proof} j (by simp;omega) (by omega) h.1).symm
    · rw [hm.outer q fit (by omega)];symm;apply outside i _ _ fit;simp;omega
  · rw [ite_eq_right h] at hm ⊢;exact memByte hm _

theorem loaded (i : CheckInput) (card : i.positions.card≤16777216) (fit : i.proof.length≤8959041024) :
    ∃ u j,j≤1000 ∧ Run C (initialCheck i) u j j ∧ u.pc=pc 1156 ∧
      (∀ q,gbyte u q=gbyte (initialCheck (expand i)) q) ∧
      ∀ r,r≠.x6 → r≠.x7 → u.getReg r=(initialCheck (expand i)).getReg r := by
  obtain ⟨u,j,h,r,p,inc⟩:=receive (initialCheck i) i.positions.card i.proof.length (by omega) (by omega) rfl rfl rfl rfl rfl rfl
  refine ⟨u,j,h,r,p,?_,?_⟩
  · intro q;have reduced : addr q=addr (q%2^64) := by apply BitVec.eq_of_toNat_eq;simp [addr]
    unfold gbyte;rw [reduced];exact memory i inc _ (by omega)
  · intro a h6 h7
    by_cases z : a=.x17
    · subst a
      change _=addr (expand i).proof.length
      rw [inc.length];unfold expand;dsimp;split <;> simp
    · exact (inc.reg a h6 h7 z).trans (getReg _ _ _ z).symm
end CommitGolfCandidate.Wire
