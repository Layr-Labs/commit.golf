import CommitGolfCandidate.S16BinaryLookup
set_option Elab.async false
namespace CommitGolfCandidate.S16.Machine.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
def bottomOps (h : Fin 6) : List Calc :=
  [.ld .x4 .x3 (BitVec.ofNat 12 (8*h.val)),.remu .x7 .x14 .x25,.divu .x14 .x14 .x25,
   .slli .x6 .x14 1,.add .x6 .x6 .x14,.slli .x6 .x6 5,.add .x4 .x4 .x6]
def bottomPC (batch : Bool) (h : Fin 6) := if batch then 710+23*h.val else 1081+33*h.val

theorem div_three (j : Nat) (small : j<2^64) :
    rv64_divu (W j) 3=W (j/3) ∧ rv64_remu (W j) 3=W (j%3) := by
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp [rv64_divu,rv64_remu,W,BitVec.toNat_udiv,BitVec.toNat_umod,Nat.mod_eq_of_lt small] <;> omega

theorem bottom_lookup (s : MachineState) (b : Bool) (h : Fin 6) (pos : Nat) (bound : pos<2^64) (pc : s.pc=pcAt (bottomPC b h))
    (tab : s.getReg .x3=W 2048) (table : wordAt s (2048+8*h.val)=W (base h)) (idx : s.getReg .x14=W pos)
    (three : s.getReg .x25=3) :
    let t:=evaluated (bottomOps h) s
    Runs s t 7 13 ∧ t.pc=pcAt (bottomPC b h+7) ∧ t.mem=s.mem ∧
    t.getReg .x4=W (base h+96*(pos/3)) ∧ t.getReg .x7=W (pos%3) ∧ t.getReg .x14=W (pos/3) ∧
    ∀ r : Reg,r≠.x4 → r≠.x6 → r≠.x7 → r≠.x14 → t.getReg r=s.getReg r := by
  have code : ∀ b : Bool,∀ h : Fin 6,∀ j : Fin 7,decodeInstruction (openWord (bottomPC b h+j.val))=
      some (.base ((bottomOps h)[j.val]?.getD (.addi .x0 .x0 0)).instr) := by decide +kernel
  have orig : live s s original := by intro r;cases r <;> rfl
  have imm : signExtend12 (BitVec.ofNat 12 (8*h.val))=W (8*h.val):=(by decide +kernel : ∀ j : Fin 6,signExtend12 (BitVec.ofNat 12 (8*j.val))=W (8*j.val)) h
  have ea : s.getReg .x3+signExtend12 (BitVec.ofNat 12 (8*h.val))=W (2048+8*h.val) := by rw [tab,imm];exact (BitVec.ofNat_add ..).symm
  have law:=evaluate_block (bottomOps h) (bottomPC b h) s s original orig rfl pc
    ((by decide +kernel : ∀ b : Bool,∀ h : Fin 6,bottomPC b h+(bottomOps h).length≤1570) b h)
    (fun c m=>bne_iff_ne.mp (List.all_eq_true.mp ((by decide +kernel : ∀ h : Fin 6,(bottomOps h).all (fun c=>c.dst != .x0)) h) c m))
    (by change ∀ q∈[Expr.op .add (.reg .x3) (.lit (signExtend12 (BitVec.ofNat 12 (8*h.val))))],_;intro q hq;rcases List.mem_singleton.mp hq with rfl
        change accessValid (s.getReg .x3+signExtend12 (BitVec.ofNat 12 (8*h.val))) 8=true;rw [ea];apply access_ok <;> have:=h.isLt <;> first | omega | (change _≤2^36;omega))
    (fun j hj=>by simpa only [List.getElem?_eq_getElem hj,Option.getD_some] using code b h ⟨j,hj⟩)
  obtain ⟨run,reg,mem,next⟩:=law
  refine ⟨run,next,mem,?_,?_,?_,?_⟩
  · apply (reg .x4).trans
    change s.getMem (s.getReg .x3+signExtend12 (BitVec.ofNat 12 (8*h.val))) + (((rv64_divu (s.getReg .x14) (s.getReg .x25) <<< 1)+rv64_divu (s.getReg .x14) (s.getReg .x25)) <<< 5)=_
    rw [ea,show s.getMem (W (2048+8*h.val))=_ from table,idx,three,(div_three pos bound).1]
    unfold W;rw [shifted,←BitVec.ofNat_add,shifted,←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);omega
  · apply (reg .x7).trans;change rv64_remu (s.getReg .x14) (s.getReg .x25)=_;rw [idx,three];exact (div_three pos bound).2
  · apply (reg .x14).trans;change rv64_divu (s.getReg .x14) (s.getReg .x25)=_;rw [idx,three];exact (div_three pos bound).1
  · intro r h4 h6 h7 h14;apply (reg r).trans;cases r <;> first | rfl | contradiction
inductive PeerSite | batchFirst | batchSecond | normalFirst | normalSecond deriving DecidableEq
instance : Fintype PeerSite := ⟨{.batchFirst,.batchSecond,.normalFirst,.normalSecond},by intro x;cases x <;> decide⟩
def PeerSite.pc (p : PeerSite) (h : Fin 6) := match p with
  | .batchFirst=>bottomPC true h+7 | .batchSecond=>bottomPC true h+15 | .normalFirst=>bottomPC false h+7 | .normalSecond=>bottomPC false h+20
def PeerSite.target : PeerSite→Reg | .batchFirst|.batchSecond=>.x10 | _=>.x6
def PeerSite.ops (p : PeerSite) : List Calc := [.addi .x7 .x7 1,.remu .x7 .x7 .x25,.slli .x6 .x7 5,.add p.target .x4 .x6]

theorem peer_lookup (s : MachineState) (p : PeerSite) (h : Fin 6) (group lane : Nat) (pc : s.pc=pcAt (p.pc h))
    (base : s.getReg .x4=W group) (digit : s.getReg .x7=W lane) (small : lane<3) (three : s.getReg .x25=3) :
    let t:=evaluated p.ops s
    Runs s t 4 7 ∧ t.pc=pcAt (p.pc h+4) ∧ t.mem=s.mem ∧ t.getReg .x7=W ((lane+1)%3) ∧
    t.getReg p.target=W (group+32*((lane+1)%3)) ∧ ∀ r : Reg,r ≠ .x7 → r ≠ .x6 → r ≠ p.target → t.getReg r=s.getReg r := by
  have code : ∀ p : PeerSite, ∀ h : Fin 6, ∀ j : Fin 4,decodeInstruction (openWord (p.pc h+j.val))=some (.base (p.ops[j.val]?.getD (.addi .x0 .x0 0)).instr) := by decide +kernel
  have init : live s s original := by intro r;cases r <;> rfl
  have law:=evaluate_block p.ops (p.pc h) s s original init rfl pc ((by decide +kernel : ∀ p : PeerSite,∀ h : Fin 6,p.pc h+p.ops.length≤1570) p h)
    (fun c m=>bne_iff_ne.mp (List.all_eq_true.mp ((by decide +kernel : ∀ p : PeerSite,p.ops.all (fun c=>c.dst != .x0)) p) c m))
    (by change ∀ a∈([] : List Expr),_;simp)
    (fun j hj=>by simpa only [List.getElem?_eq_getElem hj,Option.getD_some] using code p h ⟨j,hj⟩)
  obtain ⟨run,reg,mem,next⟩:=law
  have w : rv64_remu (s.getReg .x7+signExtend12 1) (s.getReg .x25)=W ((lane+1)%3) := by
    rw [digit,three];change rv64_remu (BitVec.ofNat 64 lane+BitVec.ofNat 64 1) _=_;rw [←BitVec.ofNat_add];exact (div_three (lane+1) (by omega)).2
  refine ⟨?_,next,mem,?_,?_,?_⟩
  · have priceEq : price p.ops=7 := by cases p <;> rfl
    rw [priceEq] at run;exact run
  · apply (reg .x7).trans;cases p <;> exact w
  · apply (reg p.target).trans
    have expression : ((p.ops.foldl bump original) p.target).eval s=s.getReg .x4+(rv64_remu (s.getReg .x7+signExtend12 1) (s.getReg .x25) <<< 5) := by cases p <;> rfl
    rw [expression,w,base];unfold W;rw [shifted,←BitVec.ofNat_add];congr 1 <;> omega
  · intro r h7 h6 hd;apply (reg r).trans;cases p <;> cases r <;> first | contradiction | exact False.elim (hd rfl) | rfl
end CommitGolfCandidate.S16.Machine.Open
