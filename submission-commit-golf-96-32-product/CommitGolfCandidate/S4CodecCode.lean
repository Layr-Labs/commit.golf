import CommitGolfCandidate.S4CarryState
import CommitGolfCandidate.S4Catalog
import CommitGolfCandidate.S4Kernel

set_option Elab.async false
namespace CommitGolfCandidate.S4.Codec
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Machine
open Carry (group carrier pieces prev delta)
def program (d : Bool) : Code := if d then .check else .opening
def entry (d : Bool) := if d then 12988 else 5876
def firstOps (d : Bool) : List Sym.Calc := [if d then .addi .x21 .x18 0 else .sub .x21 .x19 .x11,
  .addi .x22 .x0 34,.slli .x22 .x22 11,.addi .x22 .x22 448,.add .x22 .x21 .x22]
/-- a2c5: the encoder addresses carrier `c` as `offsetOf c` bytes after an anchor `anchor c = 2040 anchorBlock c`
bytes into the proof (kept in `x21`); the anchor moves by 2040 (`addi x21,x21,2040`) at the first carrier of each
block (every 36 carriers, every 68 in the 30-byte-stride tail from carrier 1152): 34 moves. -/
def anchorBlock (c : Nat) := if c<1152 then c/36 else 32+(c-1152)/68
def anchor (c : Nat) := 2040*anchorBlock c
def offsetOf (c : Nat) := carrier c-anchor c
def moves (c : Nat) : Bool := decide (0<c ∧ anchorBlock c≠anchorBlock (c-1))
/-- Anchor moves before carrier `c`. -/
def movesBefore (c : Nat) := if c=0 then 0 else anchorBlock (c-1)
/-- `x21` before carrier `c`'s piece: the decoder's previous carrier, the encoder's anchor in effect. -/
def ptrBefore (d : Bool) (c : Nat) := if d then prev c else 2040*movesBefore c
/-- `x21` after carrier `c`'s piece. -/
def ptrAfter (d : Bool) (c : Nat) := if d then carrier c else anchor c
/-- The piece's first instruction(s): the decoder's step to the carrier; the encoder's anchor move, if any. -/
def lead (d : Bool) (c : Nat) : List Sym.Calc :=
  if d then [.addi .x21 .x21 (BitVec.ofNat 12 (delta c))] else if moves c then [.addi .x21 .x21 2040] else []
/-- The carrier's offset from `x21` in the piece's `lbu`/`sb`. -/
def offImm (d : Bool) (c : Nat) : BitVec 12 := if d then 0 else BitVec.ofNat 12 (offsetOf c)
/-- a2c6: an encoder byte is its `lbu` and its pieces (4, 5, 5, 4 words), plus the anchor moves: 19 words for a
4-piece byte, 15 for a 3-piece byte (`k % 30 = 29`), so byte `k` of the opening's encoder starts
`566 (k/30) + 19 (k%30) + movesBefore (group k 0)` words after the first byte. -/
def bytePC (d : Bool) (k : Nat) := entry d+5+(if d then 7*group k 0+k else 566*(k/30)+19*(k%30)+movesBefore (group k 0))
def beginByte (d : Bool) (k : Nat) : Sym.Calc := if d then .addi .x8 .x0 0 else .lbu .x7 .x22 (BitVec.ofNat 12 k)
def piecePC (d : Bool) (k p : Nat) :=
  bytePC d k+1+(if d then 7*p-(if p=0 then 0 else 1) else 5*p-(if p=0 then 0 else 1)+(movesBefore (group k p)-movesBefore (group k 0)))
/-- The piece's work after its lead and carrier `lbu`. Decoder: `srli x7,x6,6; andi x6,x6,63`. Encoder (a2c4): the omitted
byte stays whole in `x7`; piece `p` moves its bits `2p, 2p+1` to bits 6, 7 (`slli x8,x7,6-2p; andi x8,x8,192`, for
`p = 3` only the `andi`; a2c6: for `p = 0` only the `slli`), then (a2c6) `or x6,x6,x8` without clearing the carrier's
top bits (they are clear in an honest wide proof). -/
def compute (d : Bool) (p : Nat) : List Sym.Calc :=
  if d then [.srli .x7 .x6 6,.andi .x6 .x6 63] else
    (if p=3 then [.andi .x8 .x7 192] else if p=0 then [.slli .x8 .x7 (BitVec.ofNat 6 (6-2*p))]
      else [.slli .x8 .x7 (BitVec.ofNat 6 (6-2*p)),.andi .x8 .x8 192])++[.bor .x6 .x6 .x8]
def before (d : Bool) (c p : Nat) : List Sym.Calc :=
  lead d c++[.lbu .x6 .x21 (offImm d c)]++compute d p
/-- After the store: the decoder's accumulation; the encoder has nothing left to do (a2c4: no `srli x7,x7,2`). -/
def after (d _more : Bool) (p : Nat) : List Sym.Calc :=
  if d then (if p=0 then [] else [.slli .x7 .x7 (BitVec.ofNat 6 (2*p))])++[.bor .x8 .x8 .x7]
  else []
def prefixOps (d : Bool) (k p : Nat) := before d (group k p) p
def suffixOps (d : Bool) (k p : Nat) := after d (decide (p+1<pieces k)) p
def sequence (d : Bool) (k p : Nat) := (prefixOps d k p).map Sym.Calc.instr++
    [.SB .x21 .x6 (offImm d (group k p))]++(suffixOps d k p).map Sym.Calc.instr
def endByte (k : Nat) : Instr := .SB .x22 .x8 (BitVec.ofNat 12 k)
def donePC (d : Bool) := bytePC d 330
def nextPiece (d : Bool) (k p : Nat) :=
  if p+1<pieces k then piecePC d k (p+1) else bytePC d (k+1)-(if d then 1 else 0)
set_option maxRecDepth 12000
private theorem prices : ∀ d : Bool,∀ k : Fin 330,∀ p : Fin 4,p.val<pieces k →
    piecePC d k p+(sequence d k p).length=nextPiece d k p ∧
    piecePC d k p+(sequence d k p).length≤(program d).count := by decide
theorem price (d : Bool) (k p : Nat) (hk : k<330) (hp : p<pieces k) :
    piecePC d k p+(sequence d k p).length=nextPiece d k p ∧
    piecePC d k p+(sequence d k p).length≤(program d).count := by
  have four : p<4:=by unfold pieces at hp;split at hp <;> omega
  exact prices d ⟨k,hk⟩ ⟨p,four⟩ hp

set_option maxRecDepth 12000 in
private theorem anchorFacts : ∀ c : Fin 1309,
    anchor c+offsetOf c=carrier c ∧ offsetOf c<2048 ∧
    signExtend12 (BitVec.ofNat 12 (offsetOf c))=BitVec.ofNat 64 (offsetOf c) ∧
    2040*movesBefore c+(if moves c then 2040 else 0)=anchor c := by decide +kernel
theorem anchorSpec (c : Nat) (hc : c<1309) :
    anchor c+offsetOf c=carrier c ∧ signExtend12 (BitVec.ofNat 12 (offsetOf c))=BitVec.ofNat 64 (offsetOf c) ∧
    2040*movesBefore c+(if moves c then 2040 else 0)=anchor c :=
  let h:=anchorFacts ⟨c,hc⟩;⟨h.1,h.2.2.1,h.2.2.2⟩
theorem ptrNext (d : Bool) (c : Nat) : ptrBefore d (c+1)=ptrAfter d c := by
  cases d
  · simp [ptrBefore,ptrAfter,movesBefore,anchor]
  · simp [ptrBefore,ptrAfter,Carry.prev]
theorem ptrZero (d : Bool) : ptrBefore d 0=0 := by cases d <;> rfl
end CommitGolfCandidate.S4.Codec
