import CommitGolfCandidate.C19B.OpenSlot

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The two loaded flag bytes select a frontier entry exactly when the parent
is occupied and the child is not. -/
open GradedTwoPermutation.Sampling
def extra (n x : Nat) := if 256 ≤ n then x else 0

theorem slot_effect {k f l n x : Nat} {gs : List Nat} {s : MachineState}
    (b : Scan k gs f l s) (lim : k ≤ 16777216) (size : f ≤ 1000)
    (eq : pulse s n = w x) (hx : x ≤ 1) :
    Scan k gs (f+x) (l+extra n x) (seq s (scanStep n)) := by
  let a := s.getReg .x21 + signExtend12 0
  have ha : a = w (8192+2*f) := by
    unfold a; rw [b.endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
  let v := (s.getReg .x0 + signExtend12 (BitVec.ofNat 12 n)).truncate 16
  have ld := low_store b.loaded lim size _ ha v
  have marks := store_flags b.flags size _ ha v
  have count : s.getReg .x26 + pulse s n = w (f+x) := by
    rw [b.count,eq]; exact BitVec.ofNat_add_ofNat _ _
  have lower : s.getReg .x27 + pulse s n = w (l+x) := by
    rw [b.lower,eq]; exact BitVec.ofNat_add_ofNat _ _
  have endp : s.getReg .x21 + (pulse s n <<< (1 : BitVec 6).toNat) = w (8192+2*(f+x)) := by
    rw [b.endPtr,eq]
    have g : (w x <<< (1 : BitVec 6).toNat) = w (2*x) := by interval_cases x <;> rfl
    rw [g]; unfold w; rw [BitVec.ofNat_add_ofNat,show 8192+2*f+2*x=8192+2*(f+x) by omega]
  unfold scanStep extra
  split
  · exact ⟨⟨b.trap,b.out,b.size,b.start,ld⟩,marks,b.begin,endp,count,lower⟩
  · exact ⟨⟨b.trap,b.out,b.size,b.start,ld⟩,marks,b.begin,endp,count,b.lower⟩

theorem parent_lvl {d n : Nat} (hd : d < 9) (b : lvl d n) : lvl (d+1) (n/2) := by
  have e : 2^(9-d) = 2*2^(9-(d+1)) := by
    rw [show 9-d=9-(d+1)+1 by omega,pow_succ,Nat.mul_comm]
  unfold lvl at *; omega

def addSlot (gs : List Nat) (n d : Nat) :=
  if capIsMarked gs (n/2) (d+1) && !capIsMarked gs n d then 1 else 0

theorem pulse_eq {s : MachineState} {gs : List Nat} {n d : Nat}
    (flags : Marks s gs) (hd : d < 9) (b : lvl d n) :
    pulse s n = w (addSlot gs n d) := by
  have hl := lvl_lt b
  have cl : capIsMarked gs n d = true → capIsMarked gs (n/2) (d+1) = true := by
    rw [cap_marked_children,Bool.or_eq_true]
    intro hm
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with h|h
    · left; rwa [← h]
    · right; rwa [← h]
  have r (i : Nat) (lt : i < 1024) : byteR s i = (flag s i).zeroExtend 64 := by
    unfold byteR; rw [byte_addr s i lt]; rfl
  unfold pulse addSlot
  rw [r _ (by omega),r n hl,flags _ _ hd (parent_lvl hd b),flags _ _ hd.le b]
  cases h : capIsMarked gs n d
  · cases capIsMarked gs (n/2) (d+1) <;> rfl
  · rw [cl h]; rfl

theorem slot {s : MachineState} {gs : List Nat} {p k f l n d : Nat}
    (pc : At p s) (cov : covers p (scanStep n) = true)
    (state : Scan k gs f l s) (lim : k ≤ 16777216) (size : f ≤ 1000)
    (hd : d < 9) (b : lvl d n) :
    Seg s (scanStep n).length 0 (fun v => At (p+(scanStep n).length) v ∧
      Scan k gs (f+addSlot gs n d) (l+extra n (addSlot gs n d)) v) := by
  have run := straight pc cov (slot_ok (lvl_lt b) size state.endPtr)
  rw [slot_price] at run
  apply run.imp
  rintro _ ⟨a,rfl⟩
  exact ⟨a,slot_effect state lim size (pulse_eq state.flags hd b) (by unfold addSlot; split <;> decide)⟩

end C19B.Op
