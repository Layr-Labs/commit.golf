import CommitGolfCandidate.RDStep
set_option Elab.async false
set_option maxRecDepth 4000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
def instructions (g : Nat) (xs : List Action) := xs.flatMap (Action.ops g)
def turns (xs : List Action) := xs.flatMap (fun a=>a.turnIndex.toList)
def turnBill (j : Nat) (ns : List Nat) := (ns.map (fun k=>if k=0 then 0 else (turnOps j k).length)).sum
private theorem oneCharge (j : Nat) (a : Action) :
    (a.ops j).length=(a.ops 0).length+turnBill j a.turnIndex.toList := by
  cases a
  case turn k =>
    by_cases h:k=0
    · subst k; rfl
    have zero : turnOps 0 k=[] := by
      unfold turnOps
      by_cases h1:k=1
      · rw [if_neg h,if_pos h1] <;> rfl
      · rw [if_neg h,if_neg h1] <;> rfl
    simp [Action.ops,Action.turnIndex,turnBill,zero,h]
  all_goals rfl

theorem instructions_length (j : Nat) (xs : List Action) :
    (instructions j xs).length=(instructions 0 xs).length+turnBill j (turns xs) := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    have h:=oneCharge j a
    simp only [instructions,turns,turnBill,List.flatMap_cons,List.length_append,List.map_append,List.sum_append] at ih h ⊢
    omega
def outputs (xs : List Action) := xs.filterMap Action.out
def queries (xs : List Action) := (xs.map Action.costQ).sum
def finalState (f : Frame) (xs : List Action) := xs.foldl (fun f a=>a.next f) f
def verify (n : Nat) (far : Bool) (f : Frame) : List Action→Bool
 | []=>true | a::xs=>a.ok n far f && verify n far (a.next f) xs

theorem run (o : Oracle) (d : Inputs) (t : Nat) (bt:t≤174762) (rag:d.count=64 → t=174762) (f : Frame) (s : MachineState)
    (state:Sound o d t f s) (xs : List Action) (ok:verify d.count (farSide (t%126)) f xs=true) (p : Nat)
    (pc:s.pc=pcAt p) (listedAll:listed p (instructions (t%126) xs)) :
    ∃ u,MRun o s (instructions (t%126) xs).length u ((instructions (t%126) xs).length+7*queries xs) (queries xs) ∧
      u.pc=pcAt (p+(instructions (t%126) xs).length) ∧ Sound o d t (finalState f xs) u ∧ Protect t (outputs xs) s u := by
  induction xs generalizing f s p with
  | nil=>exact ⟨s,DetRun.refl o _ s,pc,state,fun _ _ _ _=>rfl⟩
  | cons a xs ih=>
    obtain ⟨h,r⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨i,is⟩:=RungA.Kernel.listed_take (a:=a.ops (t%126)) (b:=instructions (t%126) xs) listedAll
    obtain ⟨y,go,ip,mid,pr⟩:=applyOne o d t bt rag f s state a h p i pc
    obtain ⟨u,tail,tip,fin,pr'⟩:=ih _ _ mid r _ ip is
    have tot:=go.trans tail
    have len:(instructions (t%126) (a::xs)).length=(a.ops (t%126)).length+(instructions (t%126) xs).length:=by simp [instructions]
    have bill:queries (a::xs)=a.costQ+queries xs:=by simp [queries]
    rw [len,bill]
    refine ⟨u,?_,by simpa only [Nat.add_assoc] using tip,fin,?_⟩
    · convert tot using 1 <;> omega
    · intro b k limit sep
      have xs_mem (v) (e:v∈outputs xs) : v∈outputs (a::xs):=by
        unfold outputs at *;rw [List.filterMap_cons];split <;> simp [e]
      have a_mem (v) (e:v∈a.out.toList) : v∈outputs (a::xs):=by
        unfold outputs;rw [List.filterMap_cons];split <;> rename_i eq <;> simp [eq] at e ⊢ <;> tauto
      exact (pr' b k limit (fun v e=>sep v (xs_mem v e))).trans (pr b k limit (fun v e=>sep v (a_mem v e)))
end CommitGolfCandidate.RungD.Tile
