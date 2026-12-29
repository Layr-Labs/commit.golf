import CommitGolfCandidate.RDFacts
set_option Elab.async false
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open RungA.Kernel (Stable stableReg)
local instance (r : Reg) : Decidable (stableReg r) := inferInstanceAs (Decidable (_ ∧ _))
instance (f : Fact) : Decidable f.fit := inferInstanceAs (Decidable (Fits _ _))
/-- One message origin; seventeen distances serve starts, hops, and row entries. -/
def origin : Reg→Option Addr
 | .x0=>some ⟨.mem,0⟩ | .x22=>some ⟨.roots,1968⟩ | .x23=>some ⟨.msg,12352⟩
 | .x1=>some ⟨.mem,4608⟩ | .x2=>some ⟨.mem,6144⟩
 | .x3=>some ⟨.mem,6400⟩ | .x4=>some ⟨.mem,6912⟩
 | .x6=>some ⟨.mem,7424⟩ | .x7=>some ⟨.mem,7680⟩
 | .x8=>some ⟨.mem,7936⟩ | .x9=>some ⟨.mem,8448⟩
 | .x14=>some ⟨.mem,8960⟩ | .x17=>some ⟨.mem,9216⟩
 | .x18=>some ⟨.mem,9472⟩ | .x19=>some ⟨.mem,9984⟩
 | .x20=>some ⟨.mem,10496⟩ | .x21=>some ⟨.mem,10752⟩
 | .x25=>some ⟨.mem,11008⟩ | .x27=>some ⟨.mem,11520⟩
 | .x30=>some ⟨.mem,12032⟩
 | .x15=>some ⟨.mem,26880⟩ | .x16=>some ⟨.mem,18048⟩ | .x26=>some ⟨.mem,17280⟩ | .x31=>some ⟨.mem,18816⟩
 | _=>none
structure Port where
  reg : Reg
  imm : BitVec 12
  dest : Addr
  deriving DecidableEq,Repr
def Port.ok (p : Port) : Bool := match origin p.reg with
  | some q=>decide (q.space=p.dest.space) && decide (Z q.off+signExtend12 p.imm=Z p.dest.off)
  | none=>false
/-- The first and final three tiles flank twenty-four groups of five.
    The partial block after the loop therefore uses the immediate phase. -/
def rowPhase (j : Nat) := (j+2)%5
def farSide (j : Nat) := decide (rowPhase j=4)
def rowOrigin (t : Nat) := 5905584160+8832*t-8832*rowPhase (t%126)
def rowStart (t : Nat) := rowOrigin t+22032
def rowCursor (t k : Nat) := if k<2 then rowStart t else rowStart (t+1)
/-- After turn 0 the last message chain only uses x10-relative hops. -/
def staged (t k : Nat) (a : Addr) :=
  if k=0 ∨ a.space≠.msg then a.atTile t else a.atTile (t+1)
def fiveStart (t : Nat) := 5335159072+4032*(t/42)+1936
def fiveCursor (t k : Nat) := if k=3 then fiveStart (t+1) else fiveStart t

structure Fixed (g : Nat) (s : MachineState) (stage : Nat) : Prop where
  env : RungA.Kernel.Mode s
  origin : ∀ r a,Tile.origin r=some a → s.getReg r=Z (staged g stage a)
  mask : s.getReg .x28=4294918143
  five : s.getReg .x29=Z (fiveCursor g stage)
  cursor : s.getReg .x24=Z (rowCursor g stage)
theorem Fixed.recenter {t s u i j} (f:Fixed t s i)
    (h:∀ r : Reg,stableReg r → r≠.x24 → r≠.x29 → u.getReg r=s.getReg r)
    (eq : i=0 ↔ j=0) (five:u.getReg .x29=Z (fiveCursor t j)) (row:u.getReg .x24=Z (rowCursor t j)) : Fixed t u j := by
  refine ⟨⟨(h _ (by decide) (by decide) (by decide)).trans f.env.mode,
    (h _ (by decide) (by decide) (by decide)).trans f.env.kind,
    (h _ (by decide) (by decide) (by decide)).trans f.env.width⟩,?_,
    (h _ (by decide) (by decide) (by decide)).trans f.mask,five,row⟩
  intro r a v
  have ok : stableReg r ∧ r≠.x24 ∧ r≠.x29 := by cases r <;> first | decide | simp [Tile.origin] at v
  simpa only [staged,eq] using (h _ ok.1 ok.2.1 ok.2.2).trans (f.origin _ _ v)
theorem Fixed.stable {t s u k} (f:Fixed t s k) (h:Stable s u) : Fixed t u k :=
  f.recenter (fun r ok _ _ => h r ok) Iff.rfl ((h _ (by decide)).trans f.five) ((h _ (by decide)).trans f.cursor)
theorem Fixed.resolve {t s k} (f : Fixed t s k) (p : Port) (ok : p.ok=true) (early : k=0 ∨ p.dest.space≠.msg) :
    s.getReg p.reg+signExtend12 p.imm=Z (p.dest.atTile t) := by
  unfold Port.ok at ok
  split at ok
  next a tag=>
    obtain ⟨space,offset⟩:=Bool.and_eq_true_iff.mp ok
    have e:=of_decide_eq_true space
    have v:=of_decide_eq_true offset
    rw [f.origin _ _ tag,staged,if_pos (by rw [e]; exact early)]
    unfold Addr.atTile;rw [e]
    simp only [Z,BitVec.ofNat_add,BitVec.add_assoc] at *
    rw [v]
  next=>contradiction
def snapshot : Value → Bool | .salt _ => true | _ => false
def tracks : List Fact→Fact→Bool
  | [],_=>false
  | w::ws,f=>if Disjoint f.addr f.value.width w.addr w.value.width ∨ (snapshot w.value=true ∧ w≠f) then tracks ws f else decide (w=f)
def Live (H : Compression) (d : Inputs) (t : Nat) (s : MachineState) (fs : List Fact) :=
  ∀ f,f.fit → tracks fs f=true → f.trueAt H d t s
theorem Live.mem {H d t s u fs} (orig:Live H d t s fs) (mem:u.mem=s.mem) : Live H d t u fs := by
  intro f fit has
  exact (readBuffer_of_mem_eq mem _ _).trans (orig f fit has)
theorem Live.store {H d t s u fs} (tile:t≤174762) (orig:Live H d t s fs) (w : Fact) (wf:w.fit) (write:snapshot w.value=false)
    (data:w.trueAt H d t u) (frame:MemPreservedOutside s u (w.addr.atTile t) (w.addr.atTile t+w.value.width)) :
    Live H d t u (w::fs) := by
  intro f ff ok
  unfold tracks at ok
  split at ok
  next dis=>
    have a:=disjoint_actual _ _ _ _ _ tile ff wf (dis.resolve_right (by simp [write]))
    exact (frame.readBuffer_eq ((inMemory _ _ _ tile ff).1.trans (by decide)) a).trans (orig f ff ok)
  next=> exact of_decide_eq_true ok ▸ data

def Good (fs wants : List Fact) := wants.all fun f=>decide f.fit && tracks fs f
theorem Live.needs {H d t s fs} (live:Live H d t s fs) (w : List Fact) (ok:Good fs w=true):
    Known H d t s w := by
  intro f mem
  obtain ⟨fit,has⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok f mem)
  exact live f (of_decide_eq_true fit) has
end CommitGolfCandidate.RungD.Tile
