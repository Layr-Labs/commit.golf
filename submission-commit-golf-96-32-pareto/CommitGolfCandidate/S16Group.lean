import CommitGolfCandidate.S16Tree
import CommitGolfCandidate.S16Body
import CommitGolfCandidate.RungAPrefix
namespace CommitGolfCandidate.S16.Fusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 RungA.Kernel
open Late (Digest pcAt readTriple)
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 5000

def reference (o : Oracle) (m : Message) (r : RungA.Tape) :=
  S16.tree o.compression m (R4.pairSalts r)
def rowsAt (o : Oracle) (m : Message) (r : RungA.Tape) (g j : Nat) : Late.Block :=
  if fit : 27*g+j<LENGTH then RungA.finalRow o m r ⟨27*g+j,fit⟩ else 0

def scale (h : Nat) := 3^(3-h)
def size (g : Nat) := min 27 (16777216-27*g)
private theorem validAt (g h j : Nat) (low : h≤3) (bound : j<scale h) :
    (3^h*j<size g ↔ scale h*g+j<width h) := by
  interval_cases h <;> norm_num [scale,size,width,radix,LENGTH,LOG_LENGTH] at bound ⊢ <;> omega

attribute [local irreducible] S16.tree Late.node List.finRange DetRun readBuffer
theorem evalRoot (o : Oracle) (m : Message) (r : RungA.Tape) (g : Nat) (saved : Nat→Digest)
    (h j : Nat) (low : h≤3) (bound : j<scale h) :
    value o.compression (fun k=>o.compression (rowsAt o m r g k)) saved (ternary (size g) h j)=
      Late.node (reference o m r) h (scale h*g+j) := by
  let ev:=value o.compression (fun k=>o.compression (rowsAt o m r g k)) saved
  let t:=reference o m r
  have honest : HonestTree o.compression m (R4.pairSalts r) t:=honestTree .. 
  change ev _=Late.node t _ _
  induction h generalizing j with
  | zero=>
    have fit:=validAt g 0 j (by decide) bound
    change 1*j<size g ↔ 27*g+j<LENGTH at fit
    by_cases ok : j<size g
    · have real:=fit.mp (by omega)
      rw [ternary,if_pos ok]
      change o.compression (rowsAt o m r g j)=Late.node t 0 (27*g+j)
      rw [rowsAt,dif_pos real,honest.leaf ⟨27*g+j,real⟩]
      rfl
    · rw [ternary,if_neg ok]
      exact (honest.missing 0 (by decide) _ (by change LENGTH≤27*g+j;omega)).symm
  | succ h ih=>
    let idx:=scale (h+1)*g+j
    have fit:=validAt g (h+1) j low bound
    by_cases ok : 3^(h+1)*j<size g
    · have parent:=honest.parent h (by unfold top;omega) idx (fit.mp ok)
      have ar : radix h=3:=if_pos (by omega)
      have order : scale h=3*scale (h+1) := by
        have limit : h≤2:=by omega
        interval_cases h <;> rfl
      have child (k : Nat) (hk : k<3) : ev (ternary (size g) h (3*j+k))=Late.node t h (3*idx+k) := by
        have room : 3*j+k<scale h := by rw [order];omega
        have q:=ih (3*j+k) (by omega) room
        have eq : scale h*g+(3*j+k)=3*idx+k := by rw [order];dsimp [idx];ring
        exact q.trans (congrArg (Late.node t h) eq)
      rw [ternary,if_pos ok,parent]
      simp only [rowOf,ar,ite_eq_left (show h<6 by omega)]
      change o.compression (ev (ternary _ _ (3*j+2)) ++ ev (ternary _ _ (3*j+1)) ++ ev (ternary _ _ (3*j)))=_
      rw [child 2 (by decide),child 1 (by decide),show ev (ternary (size g) h (3*j))=Late.node t h (3*idx) from child 0 (by decide)]
    · rw [ternary,if_neg ok];exact (honest.missing _ (by unfold top;omega) _ (by omega)).symm

def unknown : Bank := ⟨Term.old,none,none⟩
theorem fullFromAny : legal 27 written unknown full=true ∧
    (full.foldl update unknown).out=some (ternary 27 3 0) := by constructor <;> decide +kernel
theorem tailFromAny : legal 10 written unknown tail=true ∧
    (tail.foldl update unknown).out=some (ternary 10 3 0) := by constructor <;> decide +kernel

structure GroupState (o : Oracle) (m : Message) (r : RungA.Tape) (startMem : MachineState) (g : Nat) (s : MachineState) : Prop where
  env : Env s
  roots : ∀ i,i<g → readBuffer s (5070451840+32*i) 32=Late.node (reference o m r) 3 i
  frame : ∀ a n,1024≤a → a+n≤2^64 → (a+n≤5070451840 ∨ 5070451840+32*g≤a) →
    readBuffer s a n=readBuffer startMem a n

theorem groupBody (o : Oracle) (m : Message) (r : RungA.Tape) (startMem : MachineState) (inputs : RungA.Inputs o m r startMem)
    (tile lane g : Nat) (fits : g<621379) (grp : g=132*tile+lane) (s : MachineState) (n : Nat)
    (start : GroupState o m r startMem g s) (regs : Prepared tile lane (size g) s) (pc : s.pc=pcAt n)
    (many : Bool) (form : size g=if many then 27 else 10)
    (sites : listed n ((if many then full else tail).flatMap (body lane))) :
    let plan:=if many then full else tail
    let steps:=(plan.flatMap (body lane)).length
    let q:=if many then 40 else 17
    ∃ t,MRun o s steps t (steps+7*q) q ∧ t.pc=pcAt (n+steps) ∧ GroupState o m r startMem (g+1) t ∧ Stable s t := by
  let c : Group:=⟨g,size g,fits,Nat.min_le_left ..⟩
  let d : Data o:=⟨rowsAt o m r g,fun j=>readBuffer s (32*j) 32⟩
  have obs : Obs o d c unknown s := by
    refine ⟨start.env,?_,fun _ _=>rfl,by simp [unknown],by simp [unknown]⟩
    intro j hj
    change j<size g at hj
    have fit : 27*g+j<LENGTH:=by unfold size at hj;change 27*g+j<16777216;omega
    let i : Index:=⟨27*g+j,fit⟩
    have addr : address c (.leaf j)=RungA.finalRowAddress i.val:=by
      dsimp [address,slotDelta,c,i,RungA.finalRowAddress];omega
    rw [addr];change readBuffer s _ 96=rowsAt o m r g j
    rw [rowsAt,dif_pos fit]
    apply Eq.trans _ (inputs.rows i)
    have addrLo : 5905584160≤RungA.finalRowAddress i.val := by unfold RungA.finalRowAddress Late.rowBase;omega
    have addrHi : RungA.finalRowAddress i.val+96≤2^64 := by
      have bound : i.val<16777216:=i.isLt
      unfold RungA.finalRowAddress Late.rowBase;omega
    exact start.frame _ _ (by omega) addrHi (Or.inr (by omega))
  let plan:=if many then full else tail
  have legalPlan : legal c.limit written unknown plan=true := by
    change legal (size g) written unknown plan=true;rw [form];cases many <;> first | exact fullFromAny.1 | exact tailFromAny.1
  have out : (plan.foldl update unknown).out=some (ternary (size g) 3 0) := by
    rw [form];cases many <;> first | exact fullFromAny.2 | exact tailFromAny.2
  obtain ⟨t,run,ip,frame,after,keep⟩:=executeBody tile lane (c:=c) grp plan unknown s n obs regs pc legalPlan sites
  have price : queries plan=if many then 40 else 17:=by cases many <;> first | exact fullPlan.2.2 | exact tailPlan.2.2
  rw [price] at run
  refine ⟨t,run,ip,⟨after.env,?_,?_⟩,keep⟩
  · intro i hi
    by_cases eq : i=g
    · subst i;apply (after.out _ out).trans
      change value o.compression (fun k=>o.compression (rowsAt o m r g k)) d.saved (ternary (size g) 3 0)=Late.node (reference o m r) 3 g
      simpa only [show scale 3=1 by decide,Nat.one_mul,Nat.add_zero] using evalRoot o m r g d.saved 3 0 (by decide) (by decide)
    · have small : i<g:=by omega
      apply Eq.trans _ (start.roots i small)
      apply frame <;> (try dsimp [Apart,location,c]) <;> omega
  · intro a k lo hi apart
    have saved:=start.frame a k lo hi (by omega)
    exact (frame a k lo hi (by dsimp [Apart,location,c];omega)).trans saved
end CommitGolfCandidate.S16.Fusion
