import CommitGolfCandidate.WireDispatch
import CommitGolf.Artifact
import CommitGolfCandidate.TwoPermutationManifest
namespace CommitGolfCandidate.Wire
open TwoPermutationPrototype.RV64 CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CapB ArtifactEncoding
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
attribute [local irreducible] execute ArtifactEncoding.decode

abbrev O := Artifact.submission.image .opening
abbrev C := Artifact.submission.image .check
private theorem packedAt {n i : Nat} {image : Image} (a : Packed n) (eq : image.code=decode 32 a)
    {op : Instr} (hi : i<n) (ok : decodeInstruction (a.get 32 ⟨i,hi⟩)=some (.base op)) : At image i op := by
  unfold At;rw [eq]
  have h : i<(decode 32 a).length := by rw [length_decode];exact hi
  rw [List.getElem?_eq_getElem h,←List.getD_eq_getElem _ 0 h,getD_decode _ _ _ hi];exact ok

private theorem decodeBaseOf (w : BitVec 32) (op : Instr) (h : Manifest.decodeBase w=some op) :
    decodeInstruction w=some (.base op) := by
  unfold Manifest.decodeBase at h
  cases e : decodeInstruction w with
  | none => simp [e] at h
  | some v => cases v <;> simp_all

theorem outAt {i : Nat} {op : Instr} (hi : i<21504)
    (ok : Manifest.decodeBase (Artifact.openingCode.get 32 ⟨i,hi⟩)=some op) : At O i op :=
  packedAt Artifact.openingCode rfl hi (decodeBaseOf _ _ ok)

theorem inAt {i : Nat} {op : Instr} (hi : i<1281)
    (ok : Manifest.decodeBase (Artifact.checkCode.get 32 ⟨i,hi⟩)=some op) : At C i op :=
  packedAt Artifact.checkCode rfl hi (decodeBaseOf _ _ ok)

theorem outGuard : Guard O false := by
  constructor
  · intro i;fin_cases i <;> exact outAt (by decide) (by decide +kernel)
  · intro i;fin_cases i <;> exact outAt (by decide) (by decide +kernel)
  · exact outAt (by decide) (by decide +kernel)
theorem inGuard : Guard C true := by
  constructor
  · intro i;fin_cases i <;> exact inAt (by decide) (by decide +kernel)
  · intro i;fin_cases i <;> exact inAt (by decide) (by decide +kernel)
  · exact inAt (by decide) (by decide +kernel)

theorem outLoop : LoopCode O false := by
  constructor
  · intro i;fin_cases i <;> simp only [chunk,Bool.false_eq_true,ite_false] <;> constructor <;>
      exact outAt (by decide) (by decide +kernel)
  all_goals exact outAt (by decide) (by decide +kernel)
theorem inLoop : LoopCode C true := by
  constructor
  · intro i;fin_cases i <;> simp only [chunk,ite_true] <;> refine ⟨?_,?_,?_⟩ <;>
      exact inAt (by decide) (by decide +kernel)
  all_goals exact inAt (by decide) (by decide +kernel)

def src (b : Bool) : Reg := if b then .x15 else .x20
def beginAt (b : Bool) := if b then 1244 else 13184
def img (b : Bool) := if b then C else O

theorem exchange {back : Bool} {s : MachineState} {l : Nat}
    (here : s.pc=pc (beginAt back)) (ptr : s.getReg (src back)=addr base) (len : s.getReg (lenReg back)=addr l)
    (lo : 68352≤l) (hi : l+256≤72160) :
    ∃ u,Run (img back) s u (3+32*price back) (3+32*price back) ∧ u.pc=pc (past back+5) ∧
      Cells back l 256 s u ∧ (∀ a,Scratch a → u.getReg a=s.getReg a) ∧ u.getReg .x29=0 := by
  have one : At (img back) (beginAt back) (.ADD .x7 (src back) (lenReg back)) := by
    cases back
    · exact outAt (by decide) (by decide +kernel)
    · exact inAt (by decide) (by decide +kernel)
  have two : At (img back) (beginAt back+1) (.ADDI .x6 (src back) 0) := by
    cases back
    · exact outAt (by decide) (by decide +kernel)
    · exact inAt (by decide) (by decide +kernel)
  have three : At (img back) (beginAt back+2) (.ADDI .x29 .x0 32) := by
    cases back
    · exact outAt (by decide) (by decide +kernel)
    · exact inAt (by decide) (by decide +kernel)
  obtain ⟨a,ra,pa,ma,ha⟩:=assign .x7 (addr (base+l)) here (by cases back <;> decide) one rfl rfl
    (by simp only [execInstrBr,ptr,len,BitVec.ofNat_add]) (by decide)
  have ap : a.getReg (src back)=addr base := by rw [ha,ite_eq_right (by cases back <;> decide),ptr]
  obtain ⟨b,rb,pb,mb,hb⟩:=assign .x6 (addr base) pa (by cases back <;> decide) two rfl rfl
    (by simp only [execInstrBr,ap];rfl) (by decide)
  obtain ⟨c,rc,pc_,mc,hc⟩:=assign .x29 32 pb (by cases back <;> decide) three rfl rfl rfl (by decide)
  have cur : Cursor back l 0 s c := by
    refine ⟨(cells0 back l s).move (mc.trans (mb.trans ma)),?_,?_,?_,?_,?_⟩
    · rw [pc_];cases back <;> rfl
    · simp [hc,hb]
    · simp [hc,hb,ha]
    · rw [hc,ite_eq_left rfl];rfl
    · rintro r ⟨x,y,_,z⟩;simp [hc,hb,ha,Ne.symm x,Ne.symm y,Ne.symm z]
  have code : LoopCode (img back) back := by cases back; exact outLoop;exact inLoop
  obtain ⟨u,r,h⟩:=trips code lo hi cur 32 (by decide)
  exact ⟨u,((ra.thenDo rb).thenDo rc).thenDo r,h.position.trans (ite_eq_right (by decide)),h.toCells,h.save,h.counter⟩
end CommitGolfCandidate.Wire
