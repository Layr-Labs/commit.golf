import CommitGolfCandidate.RDFacts
set_option Elab.async false
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open RungA.Kernel (Stable stableReg)
local instance (r : Reg) : Decidable (stableReg r) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (f : Fact) : Decidable f.fit := inferInstanceAs (Decidable (Fits _ _))
def rowWin (j : Nat) : Nat := min ((8832 * j) / 4096) 268
def rowRegOf (r : Nat) : Reg :=
  match r % 4 with
  | 0 => .x24
  | 1 => .x25
  | 2 => .x27
  | _ => .x2
def rowSlotIdx (j r : Nat) : Nat := 4 * ((rowWin j + 3 - r) / 4) + r
def rowRegAddr (t r : Nat) : Nat :=
  5905584160 + 1112832 * (t / 126) + 4096 * rowSlotIdx (t % 126) r + 2048
def rowPtrReg (j off : Nat) : Reg := rowRegOf (((8832 * (j % 126) + off) / 4096) % 4)
def rowPtrImm (j off : Nat) : BitVec 12 := BitVec.ofNat 12 (((8832 * (j % 126) + off) % 4096) + 2048)
/-- Four message centers spaced 6 KiB apart. The eight constant displacements
    are represented as absolute offsets (the origin of `.mem` is zero). -/
def origin : Reg→Option Addr
 | .x0=>some ⟨.mem,0⟩ | .x22=>some ⟨.roots,0⟩
 | .x21=>some ⟨.msg,3056⟩ | .x23=>some ⟨.msg,9200⟩
 | .x1=>some ⟨.msg,15344⟩ | .x3=>some ⟨.msg,21488⟩
 | .x4=>some ⟨.mem,2128⟩ | .x14=>some ⟨.mem,2224⟩
 | .x6=>some ⟨.mem,2384⟩ | .x7=>some ⟨.mem,2480⟩
 | .x8=>some ⟨.mem,2640⟩ | .x9=>some ⟨.mem,2736⟩
 | .x17=>some ⟨.mem,2896⟩ | .x18=>some ⟨.mem,2992⟩
 | _=>none
structure Port where
  reg : Reg
  imm : BitVec 12
  dest : Addr
  deriving DecidableEq,Repr
def Port.ok (p : Port) : Bool := match origin p.reg with
  | some q=>decide (q.space=p.dest.space) && decide (Z q.off+signExtend12 p.imm=Z p.dest.off)
  | none=>false
structure Fixed (g : Nat) (s : MachineState) : Prop where
  env : Env s
  origin : ∀ r a,Tile.origin r=some a → s.getReg r=Z (a.atTile g)
  stepMsg : s.getReg .x15=24576
  stepRow : s.getReg .x16=16384
  wrapRow : s.getReg .x19=15104
  row24 : s.getReg .x24=Z (rowRegAddr g 0)
  row25 : s.getReg .x25=Z (rowRegAddr g 1)
  row27 : s.getReg .x27=Z (rowRegAddr g 2)
  row2 : s.getReg .x2=Z (rowRegAddr g 3)
  mask : s.getReg .x28=16383
  endPtr : s.getReg .x20=Z (5351936320+2016*4161)
  five : s.getReg .x29=Z (5335159072+4032*(g/42)+2016)
  fiveStep : s.getReg .x30=4032
theorem Fixed.stable {t s u} (f:Fixed t s) (h:Stable s u) : Fixed t u := by
  refine ⟨⟨(h _ (by decide)).trans f.env.mode,(h _ (by decide)).trans f.env.kind,
    (h _ (by decide)).trans f.env.width,(h _ (by decide)).trans f.env.root⟩,?_,
    (h _ (by decide)).trans f.stepMsg,(h _ (by decide)).trans f.stepRow,(h _ (by decide)).trans f.wrapRow,
    (h _ (by decide)).trans f.row24,(h _ (by decide)).trans f.row25,(h _ (by decide)).trans f.row27,
    (h _ (by decide)).trans f.row2,(h _ (by decide)).trans f.mask,
    (h _ (by decide)).trans f.endPtr,(h _ (by decide)).trans f.five,(h _ (by decide)).trans f.fiveStep⟩
  intro r a v
  have ok : stableReg r:=by cases r <;> first | decide | simp [Tile.origin] at v
  exact (h _ ok).trans (f.origin _ _ v)
theorem Fixed.masked {t s u} (f:Fixed t s) (h:∀ q : Reg,q≠.x31 → u.getReg q=s.getReg q) : Fixed t u := by
  refine ⟨⟨(h _ (by decide)).trans f.env.mode,(h _ (by decide)).trans f.env.kind,
    (h _ (by decide)).trans f.env.width,(h _ (by decide)).trans f.env.root⟩,?_,
    (h _ (by decide)).trans f.stepMsg,(h _ (by decide)).trans f.stepRow,(h _ (by decide)).trans f.wrapRow,
    (h _ (by decide)).trans f.row24,(h _ (by decide)).trans f.row25,(h _ (by decide)).trans f.row27,
    (h _ (by decide)).trans f.row2,(h _ (by decide)).trans f.mask,
    (h _ (by decide)).trans f.endPtr,(h _ (by decide)).trans f.five,(h _ (by decide)).trans f.fiveStep⟩
  intro r a e
  have ne:r≠.x31:=by rintro rfl;cases e
  exact (h _ ne).trans (f.origin _ _ e)
theorem Fixed.resolve {t s} (f : Fixed t s) (p : Port) (ok : p.ok=true) :
    s.getReg p.reg+signExtend12 p.imm=Z (p.dest.atTile t) := by
  unfold Port.ok at ok
  split at ok
  next a tag=>
    obtain ⟨space,offset⟩:=Bool.and_eq_true_iff.mp ok
    have e:=of_decide_eq_true space
    have v:=of_decide_eq_true offset
    rw [f.origin _ _ tag]
    unfold Addr.atTile;rw [e]
    simp only [Z,BitVec.ofNat_add,BitVec.add_assoc] at *
    rw [v]
  next=>contradiction
theorem Fixed.rowReg_eq {t s} (f : Fixed t s) (r : Nat) (hr : r < 4) :
    s.getReg (rowRegOf r) = Z (rowRegAddr t r) := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact f.row24
  · exact f.row25
  · exact f.row27
  · exact f.row2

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
