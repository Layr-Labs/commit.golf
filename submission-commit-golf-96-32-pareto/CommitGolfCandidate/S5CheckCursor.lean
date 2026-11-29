import CommitGolfCandidate.S5CursorFrame
namespace CommitGolfCandidate.S5Machine.Check
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
abbrev peerBit:=S16.VerifyAuth.bit
abbrev peerOffset:=S16.VerifyAuth.offset
abbrev view:=S16.VerifyAuth.modeView
theorem view_indices (x : CheckInput) (b : Bool) : (view b x).idx=S4.recordIndex x.positions ∧ (view b x).entry=S4.recordValue x:=⟨rfl,rfl⟩
theorem wire_peer (x : CheckInput) (b : Bool) (r h : Nat) :
    wireValue b x (peerBit r h) (peerOffset r h) 256=((view b x).peers r h).1 := by cases b <;> rfl
theorem wire_bottom_peer (x : CheckInput) (b : Bool) (r h : Nat) (ternary : h<6) :
    wireValue b x (peerBit r h+256) (peerOffset r h+32) 256=((view b x).peers r h).2 := by
  change _=(if h<6 then S16.VerifyAuth.digit x b r h 1 else 0)
  rw [if_pos ternary];cases b <;> rfl
end CommitGolfCandidate.S5Machine.Check
