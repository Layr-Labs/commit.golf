import CommitGolfCandidate.RDStep
set_option Elab.async false
set_option maxRecDepth 4000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
def instructions (g : Nat) (xs : List Action) := xs.flatMap (Action.ops g)
theorem instructions_length (g g' : Nat) (xs : List Action) : (instructions g xs).length=(instructions g' xs).length := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp only [instructions,List.flatMap_cons,List.length_append] at *;rw [ih,Action.ops_length a g g']
def outputs (xs : List Action) := xs.filterMap Action.out
def queries (xs : List Action) := (xs.map Action.costQ).sum
def finalState (f : Frame) (xs : List Action) := xs.foldl (fun f a=>a.next f) f
def verify (n : Nat) (f : Frame) : List Action→Bool
 | []=>true | a::xs=>a.ok n f && verify n (a.next f) xs

theorem run (o : Oracle) (d : Inputs) (t : Nat) (bt:t≤174762) (f : Frame) (s : MachineState)
    (state:Sound o d t f s) (xs : List Action) (ok:verify d.count f xs=true) (p : Nat)
    (pc:s.pc=pcAt p) (listedAll:listed p (instructions (t%126) xs)) :
    ∃ u,MRun o s (instructions (t%126) xs).length u ((instructions (t%126) xs).length+7*queries xs) (queries xs) ∧
      u.pc=pcAt (p+(instructions (t%126) xs).length) ∧ Sound o d t (finalState f xs) u ∧ Protect t (outputs xs) s u := by
  induction xs generalizing f s p with
  | nil=>exact ⟨s,DetRun.refl o _ s,pc,state,fun _ _ _ _=>rfl⟩
  | cons a xs ih=>
    obtain ⟨h,r⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨i,is⟩:=RungA.Kernel.listed_take (a:=a.ops (t%126)) (b:=instructions (t%126) xs) listedAll
    obtain ⟨y,go,ip,mid,pr⟩:=applyOne o d t bt f s state a h p i pc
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
