import CommitGolfCandidate.S16Parsed
namespace CommitGolfCandidate.S16.VerifyAuth
open CommitGolf
open Late (Digest SaltTape Levels)
set_option Elab.async false
set_option maxHeartbeats 450000
theorem canonicalSalt (m : Message) (ps : Positions) (tr : Levels) (s : SaltTape) (r : Nat) (hr : r<ps.card) :
    (modeView (decide (ps.card=BATCH)) (canonical m ps tr s)).salt r=s (S4.recordIndex ps r) := by
  let x:=canonical m ps tr s
  have E:=parseSalt m ps tr s r hr
  by_cases b:ps.card=BATCH
  · change ps.card=128 at b
    simp only [show ps.card=BATCH from b, decide_true,recBytes,ite_true] at E ⊢
    change BitVec.ofNat 192 (S5Machine.Reader.window (packed x) (4800*r) 192)=_
    rw [show 4800*r=8*(r*600) by omega,alignedWindow x (r*600) 24 (by omega),show S4.proofAt x (r*600) 24=_ from E]
    simp
  · simpa [b,recBytes,modeView,Nat.mul_comm] using E

theorem canonicalDigit (m : Message) (ps : Positions) (tr : Levels) (s : SaltTape) (r h n : Nat) (hr : r<ps.card)
    (height:h<(if ps.card=BATCH then cap else top)) (sib:n<radix h-1) :
    digit (canonical m ps tr s) (decide (ps.card=BATCH)) r h n=peer tr (S4.recordIndex ps r) h n := by
  let x:=canonical m ps tr s
  have E:=parsePeer m ps tr s r h n hr height sib
  by_cases b:ps.card=BATCH
  · have bh:h<12:=by simpa only [b,ite_true] using height
    have bn:n<2:=by unfold radix at sib;split at sib <;> omega
    have rlim:r<128:=hr.trans_le b.le
    let a:=r*600+24+32*(h+min h 6+n)
    have fit:a+32≤82560:=by dsimp [a];omega
    have index:bit r h+256*n=8*a:=by dsimp [bit,layerBits,a];omega
    simp only [b,decide_true,recBytes,ite_true] at E ⊢
    change BitVec.ofNat 256 (S5Machine.Reader.window (packed x) (bit r h+256*n) 256)=_
    rw [index,alignedWindow x a 32 fit,show S4.proofAt x a 32=_ from E];simp
  · simp only [b,decide_false,recBytes,ite_false] at E ⊢
    change S4.proofAt x (offset r h+32*n) 32=_
    rw [show offset r h+32*n=r*888+24+32*(h+min h 6+n) by dsimp [offset];omega];exact E

theorem canonicalSlot (m : Message) (ps : Positions) (tr : Levels) (s : SaltTape) (b:ps.card=BATCH) (j : Nat) (hj:j<180) :
    (modeView true (canonical m ps tr s)).slot j=slot tr (ps.sort (·≤·)) j := by
  let x:=canonical m ps tr s
  change BitVec.ofNat 256 (S5Machine.Reader.window (packed x) (614400+256*j) 256)=_
  rw [show 614400+256*j=8*(76800+32*j) by omega,alignedWindow x (76800+32*j) 32 (by omega),
    show S4.proofAt x (76800+32*j) 32=_ from parseSlot m ps tr s b j hj];simp

theorem canonicalEntry (m : Message) (ps : Positions) (tr : Levels) (s : SaltTape) (r : Nat) (hr : r<ps.card) :
    S4.recordValue (canonical m ps tr s) r=m (S4.recordIndex ps r) := S4.honestValue m ps tr s r hr

end CommitGolfCandidate.S16.VerifyAuth
