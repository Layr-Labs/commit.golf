import CommitGolfCandidate.W64Bridge

namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open ReplayRow Straight Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 750000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

def raw (s : MachineState) (dst h : Nat) (y : BitVec 256) :=
  if h=0 then writeBits s (wordAddress dst) y else Hash.maskedState s dst y

def saved (h : Nat) (y : BitVec 256) := if h=0 then y else projectReply y

def after (g : Nat) (p a : Job) (s : MachineState) (y : BitVec 256) :=
  let t := seq s (setup (g%2) p a)
  if takeBank a then moving t a.j a.dst 8 else raw t (target g a) a.h y

def ask (g : Nat) (a : Job) (s : MachineState) := readBuffer s (8*source g a) 64

def cell (g : Nat) (p a : Job) (s : MachineState) : Trace :=
  if takeBank a then pure (moving (seq s (setup (g%2) p a)) a.j a.dst 8)
  else do
    let y ← World.query (.inr (.inl (ask g a s)))
    return after g p a s y

def roll (g : Nat) (p : Job) : List Job → MachineState → Trace
  | [],s => pure s
  | a::xs,s => cell g p a s >>= roll g a xs

noncomputable def evaluated (o : Oracle) (g : Nat) (p : Job) : List Job → MachineState → MachineState
  | [],s => s
  | a::xs,s => evaluated o g a xs (after g p a s (o.compression (ask g a s)))

theorem counted (o : Oracle) (g : Nat) (p a : Job) (s : MachineState) :
    o.run (cell g p a s)=pure (after g p a s (o.compression (ask g a s)),charge a) := by
  by_cases h : takeBank a
  · simp only [charge,cell,after,h,ite_true,oracle_run_pure]
  · simp only [charge,cell,h,ite_false,oracle_run_public_bind,oracle_run_pure,pure_bind];rfl

theorem roll_counted (o : Oracle) (g : Nat) (p : Job) (xs : List Job) (s : MachineState) :
    o.run (roll g p xs s)=pure (evaluated o g p xs s,(queries xs)) := by
  induction xs generalizing s p with
  | nil => exact oracle_run_pure ..
  | cons a xs ih =>
    rw [roll,oracle_run_bind,counted,pure_bind];dsimp only;rw [ih,pure_bind]
    simp only [evaluated,queries,List.map_cons,List.sum_cons]

theorem cell_hit {g p a s t} (hit : t∈support (cell g p a s)) : ∃ y, t=after g p a s y := by
  unfold cell at hit;split at hit
  · rename_i h;simp only [support_pure,Set.mem_singleton_iff] at hit
    exact ⟨0,by simp only [after,h,ite_true,hit]⟩
  · simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
    obtain ⟨y,_,eq⟩:=hit;exact ⟨y,eq⟩

theorem after_regs (g p a s y) (q : Reg) (ne : Reg.x10≠q) :
    (after g p a s y).getReg q=(seq s (setup (g%2) p a)).getReg q := by
  unfold after;dsimp only;split
  · exact moving_keeps _ _ _ _ ne
  · unfold raw;split <;> exact writeBits_register _ _ _ _

theorem after_ready {g p a s m} (hg : g<65536) (b : Ready g p s) (ok : Good m p a) (y : BitVec 256) :
    Ready g a (after g p a s y) := by
  refine ⟨b.toPinned.keep (fun q e f => (after_regs _ _ _ _ _ _ e).trans (setup_keeps _ _ _ _ q e f)),?_,?_⟩
  · intro h
    have miss : ¬takeBank a := by unfold takeBank Stored;omega
    have r:=inputs miss b hg ok
    simp only [after,miss,ite_false,raw,h,ite_true,writeBits_register,r.source,source]
  · intro nb h;rw [after_regs _ _ _ _ _ _ (by decide),setup_target b (Or.inl nb) hg ok,target,ite_eq_right h]

private theorem hash_run (s : MachineState) (src dst h : Nat) (r : Hash.Inputs s src dst)
    (ls : Listed image s.pc (hashOps h)) :
    Runs image s (do let y ← World.query (.inr (.inl (readBuffer s (8*src) 64)));return raw s dst h y)
      (hashOps h).length 1 := by
  intro fuel;unfold hashOps at ls ⊢;unfold raw
  by_cases z : h=0
  · simp only [if_pos z,bind_assoc,pure_bind,List.length_cons,List.length_nil,Nat.add_comm 1 fuel] at ls ⊢
    exact Hash.plain _ _ _ _ _ r ((listed_cons ls).1 s rfl)
  · simp only [if_neg z,bind_assoc,pure_bind,List.length_cons,List.length_nil,Nat.add_comm (0+1+1) fuel] at ls ⊢
    have mask:= (listed_cons (listed_cons ls).2).1
    exact Hash.short _ _ _ _ _ r ((listed_cons ls).1 s rfl) (fun y => mask _ (written_pc ..))

theorem cell_run {g p a s m} (hg : g<65536) (b : Ready g p s) (ok : Good m p a)
    (ls : Listed image s.pc (ops (setup (g%2) p a) ++ work a)) :
    Runs image s (cell g p a s) (ops (setup (g%2) p a) ++ work a).length (charge a) := by
  let t:=seq s (setup (g%2) p a)
  obtain ⟨fst,snd⟩:=listed_append ls
  have pc : t.pc=s.pc+BitVec.ofNat 64 (4*(ops (setup (g%2) p a)).length) := by simp [t,seq_pc,ops]
  have run : Runs image t (cell g p a s) (work a).length (charge a) := by
    have listed : Listed image t.pc (work a) := pc ▸ snd
    by_cases hit : takeBank a
    · simp only [cell,work,charge,hit,ite_true] at listed ⊢
      have dst:=target_below hg ok
      have src:=bridge_range hg (bank_limit hit)
      have reg := b.toPinned.keep (setup_keeps (g%2) s p a)
      exact moving_run t a.j a.dst _ (target g a) (bank_limit hit) ok.2.2.1 (bridge_addr reg _)
        (fun hd => setup_target b (Or.inr hd) hg ok) (fun hd => by simp [target,hd])
        src.2 (by omega) listed
    · simp only [cell,work,charge,after,hit,ite_false] at listed ⊢
      have hr:=hash_run t _ _ a.h (inputs hit b hg ok) listed
      have eq : readBuffer t (8*source g a) 64=ask g a s := read_buffer_memory_congr _ _ (setup_mem ..) _ _
      rw [eq] at hr;exact hr
  have both:=compose (next:=fun _ => cell g p a s) (Straight.run image s (setup (g%2) p a) fst)
    (by intro u hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst u;exact run)
  simpa only [pure_bind,Nat.zero_add,List.length_append,ops,List.length_map] using both

theorem after_pc (g p a s y) : (after g p a s y).pc=s.pc+BitVec.ofNat 64 (4*(ops (setup (g%2) p a) ++ work a).length) := by
  have rawpc (t : MachineState) (h dst : Nat) : (raw t dst h y).pc=t.pc+BitVec.ofNat 64 (4*(hashOps h).length) := by
    unfold raw hashOps;split
    · exact written_pc ..
    · change (writeBits t _ y).pc+4=t.pc+8;rw [written_pc,BitVec.add_assoc];rfl
  simp only [after,work,List.length_append,ops,List.length_map,Nat.mul_add,BitVec.ofNat_add]
  split
  · rw [moving_pc,seq_pc,BitVec.add_assoc];rfl
  · rw [rawpc,seq_pc,BitVec.add_assoc]

theorem roll_run {g p s m} {xs : List Job} (hg : g<65536) (b : Ready g p s) (ok : valid m p xs=true)
    (ls : Listed image s.pc (code (g%2) p xs)) : Runs image s (roll g p xs s) (code (g%2) p xs).length (queries xs) := by
  induction xs generalizing p s m with
  | nil => simp [Runs,code,roll,Execution.charge,queries]
  | cons a xs ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [code] at ls ⊢;obtain ⟨fst,snd⟩:=listed_append ls
    rw [roll,List.length_append,show queries (a::xs)=charge a+queries xs from by simp [queries]]
    apply compose (cell_run hg b ok.1 fst)
    intro u hit;obtain ⟨y,rfl⟩:=cell_hit hit
    apply ih (after_ready hg b ok.1 y) ok.2
    rw [after_pc];exact snd

theorem roll_post {g p s m t} {xs : List Job} (hg : g<65536) (b : Ready g p s) (ok : valid m p xs=true)
    (hit : t∈support (roll g p xs s)) :
    t.pc=s.pc+BitVec.ofNat 64 (4*(code (g%2) p xs).length) ∧ ∀ q, Reg.x10≠q → Reg.x12≠q → t.getReg q=s.getReg q := by
  induction xs generalizing p s m with
  | nil => simp only [roll,support_pure,Set.mem_singleton_iff] at hit;subst t;simp [code]
  | cons a xs ih =>
    rw [roll,mem_support_bind_iff] at hit;obtain ⟨u,h,tail⟩:=hit;obtain ⟨y,rfl⟩:=cell_hit h
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨pc,regs⟩:=ih (after_ready hg b ok.1 y) ok.2 tail
    constructor
    · rw [code,List.length_append,Nat.mul_add,BitVec.ofNat_add,pc,after_pc,BitVec.add_assoc]
    · intro q e f;rw [regs q e f,after_regs _ _ _ _ _ _ e,setup_keeps _ _ _ _ q e f]

end CommitGolfCandidate.W64.ReplayStep
