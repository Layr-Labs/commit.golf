import CommitGolfCandidate.C20A.Store

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! A fuelled, fixed-oracle interpreter. A successful run returns the next
unused index together with all of memory. Only successful 32-byte draws
are admitted; one draw fills two consecutive 16-byte salts. A separate distribution lemma relates this to execute. -/
abbrev Salt := BitVec 128
abbrev Salts := Nat → Salt

def answer (o : Oracle) (s : MachineState) (u : PublicSpec.Domain) :=
  writeOracleAnswer s (s.getReg .x12) u (o.answer (m := Id) u)

def follow (o : Oracle) (w : Salts) : Nat → MachineState → Nat → Option (Nat × Mem)
  | 0,_,_ => none
  | f+1,s,q =>
    match fetch img s with
    | none => none
    | some (.base .ECALL) =>
      if s.getReg .x5 = 0 then
        match oracleInput s with
        | none => none
        | some u => follow o w f (answer o s u) q
      else if s.getReg .x5 = 1 then
        if s.getReg .x10 = 0 then some (q,view s) else none
      else if (true && s.getReg .x5 = 2 && randomArgumentsValid s) then
        if (s.getReg .x11).toNat = 32 then
          follow o w f (writeBits s (s.getReg .x10) (w (q+1) ++ w q)) (q+2)
        else none
      else none
    | some instruction =>
      match ordinaryStep s instruction with
      | none => none
      | some n => follow o w f n q

structure Ctx where
  o : Oracle
  w : Salts
  post : Mem → Prop

def Runs (b : Ctx) (s : MachineState) (c q : Nat) :=
  ∀ f, c ≤ f → ∃ m, follow b.o b.w f s q = some (LENGTH,m) ∧ b.post m

theorem ordinary {s n : MachineState} {i : Instr} {c q : Nat} {b : Ctx}
    (h : fetch img s = some (.base i)) (nc : i ≠ .ECALL)
    (act : ordinaryStep s (.base i) = some n)
    (tail : Runs b n c q) : Runs b s (1+c) q := by
  intro f hf
  cases f with
  | zero => omega
  | succ f =>
    rw [follow]
    split
    · rename_i e; rw [h] at e;contradiction
    · rename_i e; rw [h] at e; cases e;contradiction
    · rename_i _ _ e;rw [h] at e;cases e
      simp only [act]
      exact tail f (by omega)

theorem publicRun {s : MachineState} {c q price : Nat} {u : PublicSpec.Domain} {b : Ctx}
    (h : fetch img s = some (.base .ECALL)) (tag : regs s .x5 = 0)
    (hu : oracleInput s = some u) (pos : 0 < price)
    (tail : Runs b (answer b.o s u) c q) : Runs b s (price+c) q := by
  have tag' : s.getReg .x5 = 0 := BitVec.eq_of_toNat_eq tag
  intro f hf
  cases f with
  | zero => omega
  | succ f =>
    simp only [follow,h,tag',↓reduceIte,hu]
    exact tail f (by omega)

theorem privateRun {s : MachineState} {c q : Nat} {b : Ctx}
    (h : fetch img s = some (.base .ECALL)) (tag : regs s .x5 = 2)
    (len : regs s .x11 = 32) (ok : randomArgumentsValid s = true)
    (tail : Runs b (writeBits s (s.getReg .x10) (b.w (q+1) ++ b.w q)) c (q+2)) :
    Runs b s (5+c) q := by
  have tag' : s.getReg .x5 = 2 := BitVec.eq_of_toNat_eq tag
  intro f hf
  cases f with
  | zero => omega
  | succ f =>
    unfold regs at len
    simp only [follow,h,tag',show (2 : Word) ≠ 0 by decide,show (2 : Word) ≠ 1 by decide,
      ok,↓reduceIte,Bool.true_and,decide_true,len]
    exact tail f (by omega)

theorem stop {s : MachineState} {b : Ctx}
    (h : fetch img s = some (.base .ECALL)) (tag : regs s .x5 = 1)
    (status : regs s .x10 = 0) (post : b.post (view s)) : Runs b s 1 LENGTH := by
  have e : s.getReg .x5 = 1 := BitVec.eq_of_toNat_eq tag
  have z : s.getReg .x10 = 0 := BitVec.eq_of_toNat_eq status
  intro f hf
  cases f with
  | zero => omega
  | succ f => exact ⟨_,by simp [follow,h,e,z],post⟩

/-! The instructions with data effects use just three payload registers.
Affine x29 assignments are also recorded when it becomes a counter. -/
structure Data where
  m : Mem
  q : Nat
  u : Word
  v : Word
  r : Word

def see (s : MachineState) (q : Nat) : Data :=
  ⟨view s,q,s.getReg .x29,s.getReg .x30,s.getReg .x7⟩

inductive Act where
  | hash (a d : F)
  | perm (a d : F)
  | coin (a : F)
  | sh (a d : F)
  | ld29 (a : F)
  | ld30 (a : F)
  | ld7 (a : F)
  | lh7 (a : F)
  | sd29 (a : F)
  | sd30 (a : F)
  | sd7 (a : F)
  | sw7 (a : F)
  | xor
  | mask (f : F)
  | set29 (f : F)
  | set30 (f : F)
  | set7 (f : F)
  deriving DecidableEq

def tick (b : Ctx) (t i : Nat) (d : Data) : Act → Data
  | .hash a y => {d with m := put d.m (y.val t i) (b.o.compression (rd d.m (a.val t i) 512))}
  | .perm a y => {d with m := put d.m (y.val t i) (b.o.permutation (rd d.m (a.val t i) 1600))}
  | .coin a => {d with m := put d.m (a.val t i) (b.w (d.q+1) ++ b.w d.q), q := d.q+2}
  | .sh a y => {d with m := put d.m (a.val t i) (BitVec.ofNat 16 (y.val t i))}
  | .ld29 a => {d with u := rd d.m (a.val t i) 64}
  | .ld30 a => {d with v := rd d.m (a.val t i) 64}
  | .ld7 a => {d with r := rd d.m (a.val t i) 64}
  | .lh7 a => {d with r := (rd d.m (a.val t i) 16).zeroExtend 64}
  | .sd29 a => {d with m := put d.m (a.val t i) d.u}
  | .sd30 a => {d with m := put d.m (a.val t i) d.v}
  | .sd7 a => {d with m := put d.m (a.val t i) d.r}
  | .sw7 a => {d with m := put d.m (a.val t i) (d.r.truncate 32)}
  | .xor => {d with v := d.v ^^^ d.u}
  | .mask f => {d with r := d.r &&& BitVec.ofNat 64 (f.val t i)}
  | .set29 f => {d with u := BitVec.ofNat 64 (f.val t i)}
  | .set30 f => {d with v := BitVec.ofNat 64 (f.val t i)}
  | .set7 f => {d with r := BitVec.ofNat 64 (f.val t i)}

def play (b : Ctx) (t i : Nat) (d : Data) (l : List Act) := l.foldl (tick b t i) d

theorem play_add (b : Ctx) (t i : Nat) (d : Data) (x y : List Act) :
    play b t i d (x++y) = play b t i (play b t i d x) y := List.foldl_append

end C20A
