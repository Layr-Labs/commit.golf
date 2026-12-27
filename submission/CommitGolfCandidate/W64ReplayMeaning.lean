import CommitGolfCandidate.W64ReplayCore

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

def after (g : Nat) (p a : Job) (s : MachineState) := raw (seq s (setup (g%2) p a)) (target g a) a.h

def ask (g : Nat) (a : Job) (s : MachineState) := readBuffer s (8*source g a) 64

def cell (g : Nat) (p a : Job) (s : MachineState) : Trace := do
  let y ← World.query (.inr (.inl (ask g a s)))
  return after g p a s y

def roll (g : Nat) (p : Job) : List Job → MachineState → Trace
  | [],s => pure s
  | a::xs,s => cell g p a s >>= roll g a xs

noncomputable def evaluated (o : Oracle) (g : Nat) (p : Job) : List Job → MachineState → MachineState
  | [],s => s
  | a::xs,s => evaluated o g a xs (after g p a s (o.compression (ask g a s)))

theorem counted (o : Oracle) (g : Nat) (p a : Job) (s : MachineState) :
    o.run (cell g p a s)=pure (after g p a s (o.compression (ask g a s)),1) := by
  simp only [cell,oracle_run_public_bind,oracle_run_pure,pure_bind];rfl

theorem roll_counted (o : Oracle) (g : Nat) (p : Job) (xs : List Job) (s : MachineState) :
    o.run (roll g p xs s)=pure (evaluated o g p xs s,xs.length) := by
  induction xs generalizing s p with
  | nil => exact oracle_run_pure ..
  | cons a xs ih =>
    rw [roll,oracle_run_bind,counted,pure_bind];dsimp only;rw [ih,pure_bind]
    simp only [evaluated,List.length_cons,Nat.add_comm 1]

theorem cell_hit {g p a s t} (hit : t∈support (cell g p a s)) : ∃ y, t=after g p a s y := by
  simp only [cell,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨y,_,eq⟩:=hit;exact ⟨y,eq⟩

theorem after_regs (g p a s y) (q : Reg) :
    (after g p a s y).getReg q=(seq s (setup (g%2) p a)).getReg q := by
  unfold after raw;split <;> exact writeBits_register _ _ _ _

theorem after_ready {g p a s m} (hg : g<65536) (b : Ready g p s) (ok : Good m p a) (y : BitVec 256) :
    Ready g a (after g p a s y) := by
  have r:=inputs b hg ok
  refine ⟨b.toPinned.keep (fun q e f => (after_regs _ _ _ _ _ _).trans (setup_keeps _ _ _ _ q e f)),?_,?_⟩
  · intro h;rw [after_regs,r.source,source,if_pos h]
  · intro h;rw [after_regs,r.target,target,if_neg h]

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
    (ls : Listed image s.pc (ops (setup (g%2) p a) ++ hashOps a.h)) :
    Runs image s (cell g p a s) (ops (setup (g%2) p a) ++ hashOps a.h).length 1 := by
  let t:=seq s (setup (g%2) p a)
  obtain ⟨fst,snd⟩:=listed_append ls
  have pc : t.pc=s.pc+BitVec.ofNat 64 (4*(ops (setup (g%2) p a)).length) := by simp [t,seq_pc,ops]
  have hr:=hash_run t _ _ a.h (inputs b hg ok) (pc ▸ snd)
  have run:=compose (next:=fun (_ : MachineState) => do
      let y ← World.query (.inr (.inl (readBuffer t (8*source g a) 64)));return raw t (target g a) a.h y)
    (Straight.run image s (setup (g%2) p a) fst) (by intro u hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst u;exact hr)
  have eq : readBuffer t (8*source g a) 64=ask g a s := read_buffer_memory_congr _ _ (setup_mem ..) _ _
  simp only [pure_bind] at run;rw [eq] at run
  rw [List.length_append,show (ops (setup (g%2) p a)).length=(setup (g%2) p a).length by simp [ops]];exact run

theorem after_pc (g p a s y) : (after g p a s y).pc=s.pc+BitVec.ofNat 64 (4*(ops (setup (g%2) p a) ++ hashOps a.h).length) := by
  have rawpc (t : MachineState) (h dst : Nat) : (raw t dst h y).pc=t.pc+BitVec.ofNat 64 (4*(hashOps h).length) := by
    unfold raw hashOps;split
    · exact written_pc ..
    · change (writeBits t _ y).pc+4=t.pc+8;rw [written_pc,BitVec.add_assoc];rfl
  rw [after,rawpc,seq_pc,BitVec.add_assoc,List.length_append,Nat.mul_add,BitVec.ofNat_add]
  simp [ops]

theorem roll_run {g p s m} {xs : List Job} (hg : g<65536) (b : Ready g p s) (ok : valid m p xs=true)
    (ls : Listed image s.pc (code (g%2) p xs)) : Runs image s (roll g p xs s) (code (g%2) p xs).length xs.length := by
  induction xs generalizing p s m with
  | nil => simp [Runs,code,roll,Execution.charge]
  | cons a xs ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [code] at ls ⊢;obtain ⟨fst,snd⟩:=listed_append ls
    rw [roll,List.length_append,List.length_cons,Nat.add_comm xs.length]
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
    · intro q e f;rw [regs q e f,after_regs,setup_keeps _ _ _ _ q e f]

end CommitGolfCandidate.W64.ReplayStep
