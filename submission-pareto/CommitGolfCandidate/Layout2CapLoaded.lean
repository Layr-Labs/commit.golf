import CommitGolfCandidate.Layout2CapInput
import CommitGolfCandidate.Layout2QuartetLoaded
import CommitGolfCandidate.TwoPermutationPackedHonestInput
import CommitGolfCandidate.Layout2OneByteGuard
import CommitGolfCandidate.H21CheckEntry
namespace CommitGolfCandidate.Layout2.Cap
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype
open CommitGolfCandidate.Layout2.Quartet (checkImage)
set_option maxHeartbeats 1400000

theorem honest_good (o : Oracle) (msg : Message) (p : Positions) (salts : Index → BitVec 128) :
    Good p.card (QuartetCertificate.honestCheckInput o msg p salts).proof.length := by
  rw [PackedHonest.honest_proof_length,←size_eq]
  apply good_shape
  intro empty;simp [Opening.openingNodes,empty]

private theorem addr_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

theorem reserve (k len hc hr : Nat) (card : k≤16777216) (fits : len≤8959041024)
    (cap : hc≤200+108*(len-534*k)) (recs : hr≤9+65*k+prologueSteps k) :
    hc+hr+34359803904≤2^41 := by
  unfold prologueSteps tailSteps Layout2.dispatchCost at recs
  split_ifs at recs <;> omega

/-- `reserve` with the entry guard's 8 extra steps. -/
theorem reserve8 (k len hc hr : Nat) (card : k≤16777216) (fits : len≤8959041024)
    (cap : hc≤208+108*(len-534*k)) (recs : hr≤9+65*k+prologueSteps k) :
    hc+hr+34359900000≤2^41 := by
  unfold prologueSteps tailSteps Layout2.dispatchCost at recs
  split_ifs at recs <;> omega

theorem reserve9 (k len hc hr : Nat) (card : k≤16777216) (fits : len≤8959041024)
    (cap : hc≤1508+108*(len-534*k)) (recs : hr≤9+65*k+prologueSteps k) :
    hc+hr+34359900000≤2^41 := by
  unfold prologueSteps tailSteps Layout2.dispatchCost at recs
  split_ifs at recs <;> omega

theorem byte_wrap (s : MachineState) (q : Nat) : byte s q=byte s (q%2^64) := by
  unfold byte; congr 1; apply BitVec.eq_of_toNat_eq; simp [addr]

theorem byte_all {a b : MachineState} (h : ∀ q,q<2^64 → byte a q=byte b q) (q : Nat) : byte a q=byte b q := by
  rw [byte_wrap a, byte_wrap b]; exact h _ (Nat.mod_lt _ (by decide))

/-- The checker's view of the input: the H21 prepass restores the squeezed proof (`H21.unsq`), then the one-byte
guard extends a k = 128 proof of 72,159 bytes by a final 0 (`effective`). -/
def seen (i : CheckInput) : CheckInput := effective (H21.unsq i)

theorem unsq_positions (i : CheckInput) : (H21.unsq i).positions=i.positions := by
  unfold H21.unsq; split; rfl; split <;> rfl

theorem seen_eq (i : CheckInput) : seen i={ i with proof := (seen i).proof } := by
  unfold seen H21.unsq
  split
  · rfl
  · split <;> rfl

theorem seen_positions (i : CheckInput) : (seen i).positions=i.positions := unsq_positions i

theorem unsq_fits (i : CheckInput) (fits : i.proof.length≤8959041024) : (H21.unsq i).proof.length≤8959041024 := by
  unfold H21.unsq
  split
  · exact fits
  · split
    · rename_i _ acc
      have := acc.2.2.2.2
      simp only [H21.restore, List.length_ofFn]
      exact this
    · simp

theorem seen_fits (i : CheckInput) (fits : i.proof.length≤8959041024) : (seen i).proof.length≤8959041024 := by
  unfold seen; rw [effective_length]; have := unsq_fits i fits; split <;> omega

theorem seen_oversized (i : CheckInput) (large : 8959041024 < i.proof.length) : seen i=i := by
  unfold seen
  have u : H21.unsq i=i := by unfold H21.unsq; rw [if_pos (Or.inr (show H21.CAP < i.proof.length from large))]
  rw [u, effective_not]
  intro f; have := f.2; omega

/-- From the one-byte guard at 1156, in a state with the registers and bytes of `i`'s initial state, through V2b's
cap pass, quartet preparation and V1 prologue, for `effective i`. -/
theorem prepare_guard (τ : Tables) (wf : WellFormed τ)
    (physical : ∀ j,j<85440 → Layout2Helpers.pget K1Artifact.checkData j=tableByte τ j)
    (i : CheckInput) (fits : i.proof.length≤8959041024) (g0 : MachineState) (p0 : g0.pc=pc 1156)
    (r0 : ∀ r,g0.getReg r=(candidate.initialState .check i).getReg r)
    (b0 : ∀ q,q<2^64 → byte g0 q=byte (candidate.initialState .check i) q) :
    let e:=effective i
    let k:=i.positions.card
    ∃ t h c, h≤208+108*(e.proof.length-534*k)+9+65*k+prologueSteps k ∧ Runs checkImage g0 t h c ∧
      (if Good k e.proof.length then Normalized τ (candidate.initialState .check (Quartet.prepared (prepared e))) t k
       else t.pc=pc 364) := by
  dsimp only
  let s:=candidate.initialState .check i
  let e:=effective i
  let s':=candidate.initialState .check e
  let k:=i.positions.card
  have card:=Checker.checker_positions_bound i
  have eLen:=effective_length i
  have eFits : e.proof.length≤8959041024 := by rw [eLen];split <;> omega
  have ePos : e.positions=i.positions := effective_positions i
  obtain ⟨g,hg,cg,rg,hgle,cgle,pg,mg,regG,x17G⟩:=entry_guard g0 p0
  have fireIff : guardFires g0 ↔ fires i := by
    unfold guardFires fires;rw [r0,r0,initial_x16,initial_x17]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨(addr_inj (by omega) (by decide)).mp a,(addr_inj (by omega) (by decide)).mp b⟩
    · rintro ⟨a,b⟩;rw [a,b];exact ⟨rfl,rfl⟩
  have memE : s'.mem=s.mem := by
    by_cases f : fires i
    · have eq : e=pad i := effective_fires i f
      change (candidate.initialState .check e).mem=_;rw [eq]
      apply initial_mem_pad candidate i
      · rw [data_base,f.2];decide
      · rw [f.1];decide
    · have eq : e=i := effective_not i f
      change (candidate.initialState .check e).mem=_;rw [eq]
  have gReg (r : Reg) (a6 : r≠.x6) (a7 : r≠.x7) : g.getReg r=s'.getReg r := by
    by_cases f : fires i
    · have eq : e=pad i := effective_fires i f
      change _=(candidate.initialState .check e).getReg r;rw [eq]
      by_cases r17 : r=.x17
      · subst r17;rw [x17G,if_pos (fireIff.mpr f),pad_x17,f.2]
      · rw [regG r a6 a7 r17,r0,pad_reg candidate i r r17]
    · have eq : e=i := effective_not i f
      change _=(candidate.initialState .check e).getReg r;rw [eq]
      by_cases r17 : r=.x17
      · subst r17;rw [x17G,if_neg (fun h=>f (fireIff.mp h)),r0]
      · rw [regG r a6 a7 r17,r0]
  have byteG (q : Nat) : byte g q=byte s' q := by
    apply byte_all; intro q hq
    have m1 : byte g q=byte g0 q := by simp only [byte,MachineState.getByte,MachineState.getMem,mg]
    have m2 : byte s q=byte s' q := by simp only [byte,MachineState.getByte,MachineState.getMem,memE]
    rw [m1,b0 q hq,m2]
  have args0:=initial_args e eFits
  have args : Input g k e.proof.length := by
    refine ⟨(gReg _ (by decide) (by decide)).trans args0.scratch,(gReg _ (by decide) (by decide)).trans args0.output,
      (gReg _ (by decide) (by decide)).trans args0.stack,(gReg _ (by decide) (by decide)).trans (by rw [args0.card,ePos]),
      (gReg _ (by decide) (by decide)).trans args0.length,card,eFits⟩
  have data : AtData g := fun j hj=>(byteG _).trans (initial_data e eFits j hj)
  have clean : ∀ j,j<952 → byte g (scratchBase+j)=0 := fun j hj=>(byteG _).trans (scratch_clean e j (by omega))
  obtain ⟨m,a,ca,limit,ra,done⟩:=pass g k _ args pg data clean
  have resEq (base n : Nat) : result g base n=result s' base n := by
    unfold result;congr 1;funext j;exact byteG _
  by_cases legal : Good k e.proof.length
  · rw [if_pos legal] at done
    obtain ⟨pcM,wrote,kept⟩:=done
    have prev : Kept temps (candidate.initialState .check (prepared e)) m := by
      intro r free
      have a6 : r≠.x6 := fun h=>free (by subst h;decide)
      have a7 : r≠.x7 := fun h=>free (by subst h;decide)
      exact (kept r free).trans ((gReg r a6 a7).trans (same_args candidate e r))
    have legalE : Good e.positions.card e.proof.length := by rwa [ePos]
    have wroteE : Writes s' m (proofBase+534*e.positions.card) (e.proof.length-534*e.positions.card)
        (result s' (proofBase+534*e.positions.card) (e.proof.length-534*e.positions.card)) := by
      rw [ePos,←resEq]
      intro q fit
      rw [wrote q fit]
      split
      · rfl
      · exact byteG q
    obtain ⟨t,b,cb,le,rb,norm⟩:=Quartet.prepare_from τ wf physical (prepared e) (by simpa using eFits)
      (by simpa only [prepared_len,show (prepared e).positions=e.positions from rfl,ePos] using legal.1)
      m pcM prev (prepared_mem e eFits legalE wroteE)
    refine ⟨t,hg+(a+b),_,?_,rg.thenDo (ra.thenDo rb),?_⟩
    · have le' : b≤9+65*k+prologueSteps k := by
        simpa [show (prepared e).positions=e.positions from rfl,ePos] using le
      have same : (effective i).proof.length-534*i.positions.card=e.proof.length-534*k := rfl
      have kk : k=i.positions.card := rfl
      rw [same]; rw [← kk]
      omega
    · rw [if_pos legal];simpa [show (prepared e).positions=e.positions from rfl,ePos] using norm
  · refine ⟨m,hg+a,_,?_,rg.thenDo ra,?_⟩
    · have same : (effective i).proof.length-534*i.positions.card=e.proof.length-534*k := rfl
      rw [same]
      omega
    · rw [if_neg legal];rwa [if_neg legal] at done

/-- H21 + one-byte search: from word 0 through the H21 prepass and the entry guard to V2b's cap pass, quartet
preparation and V1 prologue, for the checker's view `seen i`. -/
theorem prepare_run (τ : Tables) (wf : WellFormed τ)
    (physical : ∀ j,j<85440 → Layout2Helpers.pget K1Artifact.checkData j=tableByte τ j)
    (i : CheckInput) (fits : i.proof.length≤8959041024) :
    let e:=seen i
    let k:=i.positions.card
    let s:=candidate.initialState .check i
    ∃ t h c, h+34359900000≤2^41 ∧ Runs checkImage s t h c ∧
      (if Good k e.proof.length then Normalized τ (candidate.initialState .check (Quartet.prepared (prepared e))) t k
       else t.pc=pc 364) := by
  dsimp only
  have card:=Checker.checker_positions_bound i
  obtain ⟨g0,n0,c0,run0,n0le,out⟩:=H21.prepass i fits
  have run0' : Runs checkImage (candidate.initialState .check i) g0 n0 c0 := run0 false
  unfold H21.Outcome at out
  have capV : H21.CAP=8959041024 := rfl
  by_cases rej : i.positions.card≠0 ∧ ¬ H21.accepts i.positions.card i.proof
  · rw [if_pos rej] at out
    have u : H21.unsq i={ i with proof := [] } := by
      unfold H21.unsq; rw [if_neg (by omega), if_neg rej.2]
    have bad : ¬ Good i.positions.card (seen i).proof.length := by
      unfold seen; rw [u, effective_not _ (by intro f; have := f.2; simp at this)]
      intro g; have h : 534*i.positions.card ≤ 0 := g.1; exact rej.1 (by omega)
    refine ⟨g0,n0,c0,by omega,run0',?_⟩
    rw [if_neg bad]; exact out
  · rw [if_neg rej] at out
    obtain ⟨p0,r0,b0⟩:=out
    have uFits:=unsq_fits i fits
    obtain ⟨t,h,c,hle,run,res⟩:=prepare_guard τ wf physical (H21.unsq i) uFits g0 p0 r0 b0
    have ePos : (effective (H21.unsq i)).positions=i.positions := unsq_positions i
    have eFits : (effective (H21.unsq i)).proof.length≤8959041024 := seen_fits i fits
    rw [unsq_positions] at hle res
    refine ⟨t,n0+h,c0+c,?_,run0'.thenDo run,?_⟩
    · have:=reserve9 i.positions.card (effective (H21.unsq i)).proof.length (n0+208+108*((effective (H21.unsq i)).proof.length-534*i.positions.card)) (h-(208+108*((effective (H21.unsq i)).proof.length-534*i.positions.card)))
        card eFits (by omega) (by omega)
      omega
    · exact res
end CommitGolfCandidate.Layout2.Cap
