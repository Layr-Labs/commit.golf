import CommitGolfCandidate.S10Trace
import CommitGolfCandidate.S10ALU
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Machine (W byte Safe)
inductive HOp where
  | addi (d a : Reg) (v : BitVec 12) | xori (d a : Reg) (v : BitVec 12)
  | slli (d a : Reg) (v : BitVec 6)
  | lui (d : Reg) (v : BitVec 20) | add (d a b : Reg)
  | sd (r : Reg) (k : Nat)
deriving DecidableEq
def HOp.code : HOp→Instr
  | .addi d a v=>.ADDI d a v | .xori d a v=>.XORI d a v
  | .slli d a v=>.SLLI d a v | .lui d v=>.LUI d v | .add d a b=>.ADD d a b
  | .sd r k=>.SD .x3 r (imm12 k)
abbrev HMap := Reg→Option Word
def HAgree (v : HMap) (s : MachineState) := ∀ r w,v r=some w → s.getReg r=w
def HOp.val (op : HOp) (v : HMap) : Word := match op with
  | .addi _ a x=>(v a).getD 0+signExtend12 x
  | .xori _ a x=>(v a).getD 0 ^^^ signExtend12 x
  | .slli _ a k=>(v a).getD 0 <<< k.toNat
  | .lui _ x=>(x.zeroExtend 32 <<< 12).signExtend 64 | .add _ a b=>(v a).getD 0+(v b).getD 0
  | .sd ..=>0
def HOp.dst : HOp→Option Reg
  | .addi d .. | .xori d .. | .slli d .. | .lui d .. | .add d ..=>some d | .sd ..=>none
def HOp.ok (op : HOp) (v : HMap) : Bool := match op with
  | .addi d a _ | .xori d a _ | .slli d a _=>d != .x0 && (v a).isSome
  | .lui d _=>d != .x0 | .add d a b=>d != .x0 && (v a).isSome && (v b).isSome
  | .sd _ k=>decide (v .x3=some (W 2048) ∧ k%8=0 ∧ k≤192)
def HOp.next (op : HOp) (v : HMap) : HMap :=
  fun r=>if op.dst=some r then some (op.val v) else v r
def hFinal (v : HMap) : List HOp→HMap
  | []=>v | h::t=>hFinal (h.next v) t
def hValid (v : HMap) : List HOp→Bool
  | []=>true | h::t=>h.ok v && hValid (h.next v) t
def ScratchOnly (s t : MachineState) := ∀ a,a<2^64 → (a<2048 ∨ 2248≤a) → byte t a=byte s a
theorem ScratchOnly.trans {s t u} (h : ScratchOnly s t) (k : ScratchOnly t u) : ScratchOnly s u :=
  fun a hi out=>(k a hi out).trans (h a hi out)
private theorem hRead {v : HMap} {s : MachineState} (h : HAgree v s) (r : Reg) (ok : (v r).isSome=true) :
    s.getReg r=(v r).getD 0:=by cases e:v r with | none=>simp [e] at ok | some n=>simpa [e] using h r n e

private theorem headerOne (s : MachineState) (op : HOp) (v : HMap) (ag : HAgree v s) (ok : op.ok v) :
    ∃ t,Straight s [op.code] t ∧ HAgree (op.next v) t ∧ ScratchOnly s t ∧ ∀ k,op.dst≠some k → t.getReg k=s.getReg k := by
  by_cases written : op.dst.isSome=true
  · let d:=op.dst.getD .x0
    have g : op.dst=some d:=by cases e:op.dst with | none=>simp [e] at written | some r=>simp [d,e]
    have nz : d≠.x0:=by
      cases op <;> simp only [HOp.ok,HOp.dst,Bool.and_eq_true_iff,bne_iff_ne] at ok g
      all_goals first | cases g;tauto | contradiction
    let t:=alu s d (op.val v)
    refine ⟨t,?_,?_,?_,fun k ne=>aluKeep _ _ _ _ (by rintro rfl;exact ne g)⟩
    · apply Straight.one _ rfl
      cases op with
      | addi rd a x=>
        have known:=hRead ag a (Bool.and_eq_true_iff.mp ok).2
        change some (alu s rd (s.getReg a+signExtend12 x))=_
        rw [known];rfl
      | xori rd a x=>
        have known:=hRead ag a (Bool.and_eq_true_iff.mp ok).2
        change some (alu s rd (s.getReg a ^^^ signExtend12 x))=_
        rw [known];rfl
      | slli rd a x=>
        have known:=hRead ag a (Bool.and_eq_true_iff.mp ok).2
        change some (alu s rd (s.getReg a <<< x.toNat))=_;rw [known];rfl
      | lui=>rfl
      | add rd a b=>
        have ab:=Bool.and_eq_true_iff.mp ok
        change some (alu s rd (s.getReg a+s.getReg b))=_
        rw [hRead ag a (Bool.and_eq_true_iff.mp ab.1).2,hRead ag b ab.2];rfl
      | sd=>contradiction
    · intro k w eq;unfold HOp.next at eq;split at eq
      next hit=>have j : d=k:=Option.some.inj (g.symm.trans hit);subst k;cases eq;exact aluGet _ _ _ nz
      next no=>exact (aluKeep _ _ _ _ (by rintro rfl;exact no g)).trans (ag _ _ eq)
    · have mem : t.mem=s.mem:=by dsimp [t,alu];cases d <;> rfl
      intro a _ _;simp only [byte,MachineState.getByte,MachineState.getMem,mem]
  · cases op with
    | sd r k=>
      have e : v .x3=some (W 2048) ∧ k%8=0 ∧ k≤192:=of_decide_eq_true ok
      have addr:=smallAddr s .x3 2048 k (ag _ _ e.1) (by omega)
      obtain ⟨st,wr⟩:=writeWord s .x3 r k (2048+k) addr ⟨by change 2048+k+8≤68719476736;omega,by omega⟩
      refine ⟨_,st,?_,?_,fun reg _=>by cases reg <;> rfl⟩
      · intro reg w h;have same : (s.setMem (W (2048+k)) (s.getReg r) |>.setPC (s.pc+4)).getReg reg=s.getReg reg:=by cases reg <;> rfl
        exact same.trans (ag _ _ h)
      · intro a hi away;rw [wr a hi,if_neg (by omega)]
    | _=>contradiction

theorem headerRun (s : MachineState) (ops : List HOp) (v : HMap) (ag : HAgree v s) (ok : hValid v ops) :
    ∃ t,Straight s (ops.map HOp.code) t ∧ HAgree (hFinal v ops) t ∧ ScratchOnly s t ∧
      ∀ k,some k∉ops.map HOp.dst → t.getReg k=s.getReg k := by
  induction ops generalizing s v with
  | nil=>exact ⟨s,.nil _,ag,fun _ _ _=>rfl,fun _ _=>rfl⟩
  | cons head tail ih=>
    obtain ⟨ok1,ok2⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨u,first,after,frame,stable⟩:=headerOne s head v ag ok1
    obtain ⟨t,suffix,last,rest,keep⟩:=ih u (head.next v) after ok2
    refine ⟨t,first.append suffix,last,frame.trans rest,?_⟩
    intro k outside
    have pair : some k≠head.dst ∧ some k∉tail.map HOp.dst:=by simpa using outside
    exact (keep _ pair.2).trans (stable _ pair.1.symm)
end CommitGolfCandidate.S10
