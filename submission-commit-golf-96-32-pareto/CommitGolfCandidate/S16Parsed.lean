import CommitGolfCandidate.S16VerifyModel
import CommitGolfCandidate.S4HonestFields
import CommitGolfCandidate.S16Wire
namespace CommitGolfCandidate.S16.VerifyAuth
open CommitGolf
open Late (Digest Levels SaltTape)
open S4 (ContainsAt)
set_option Elab.async false
set_option maxHeartbeats 450000
def canonical (m : Message) (ps : Positions) (tr : Levels) (s : SaltTape) : CheckInput :=
  ⟨Late.node tr top 0,ps,m.restrict ps,opening tr s ps⟩
theorem capBound (tr : Levels) (s : SaltTape) (ps : Positions) : (opening tr s ps).length≤17179869184 := by
  rw [opening_size];have n:ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  split <;> omega
def recBytes (b : Bool) := if b then 600 else 888
theorem recordAtField (tr : Levels) (s : SaltTape) (ps : Positions) (r : Nat) (inside:r<ps.card) :
    let b:=decide (ps.card=BATCH);let i:=S4.recordIndex ps r
    ContainsAt (opening tr s ps) (r*recBytes b) (record tr s i b) := by
  let xs:=ps.sort (·≤·);let b:=decide (ps.card=BATCH)
  have len:xs.length=ps.card:=Finset.length_sort ..
  have fit:r<xs.length:=len.symm ▸ inside
  have ix:S4.recordIndex ps r=xs[r]:=by change (xs[r]?).getD _=_;rw [List.getElem?_eq_getElem fit];rfl
  have picked:=S4.flat_field xs (fun i=>record tr s i b) (recBytes b) (fun i=>record_size tr s i b) r fit
  rw [←ix,Nat.mul_comm] at picked
  have all : ContainsAt (opening tr s ps) 0 (xs.flatMap fun i=>record tr s i b) := by
    unfold opening;by_cases batch:ps.card=BATCH
    · rw [if_pos batch];refine ⟨[],(List.range 180).flatMap (fun p=>Late.bytes (n:=32) (slot tr xs p)),rfl,?_⟩;simp only [List.nil_append];rw [show b=true from decide_eq_true batch]
    · rw [if_neg batch];refine ⟨[],[],rfl,?_⟩;simp only [List.nil_append,List.append_nil];rw [show b=false from decide_eq_false batch]
  simpa only [Nat.zero_add] using all.trans picked

theorem parseSalt (m : Message) (ps : Positions) (tr : Levels) (s : SaltTape) (r : Nat) (inside:r<ps.card) :
    let b:=decide (ps.card=BATCH)
    S4.proofAt (canonical m ps tr s) (r*recBytes b) 24=s (S4.recordIndex ps r) := by
  let b:=decide (ps.card=BATCH);let i:=S4.recordIndex ps r
  have rec_:=recordAtField tr s ps r inside
  have field : ContainsAt (record tr s i b) 0 (Late.bytes (n:=24) (s i)):=⟨[],_,rfl,rfl⟩
  exact S4.parsed (by simpa only [canonical,i,Nat.add_zero] using rec_.trans field) (capBound ..)

theorem descIndex (b : Bool) (h n : Nat) (height:h<(if b then cap else top)) (sib:n<radix h-1) :
    (descriptors b)[h+min h 6+n]?=some (h,n) := by
  have bh:h<21:=by cases b <;> simp [cap,top] at height <;> omega
  have bn:n<2:=by unfold radix at sib;split at sib <;> omega
  exact (by decide +kernel : ∀ b : Bool,∀ h : Fin 21,∀ n : Fin 2,h.val<(if b then cap else top) → n.val<radix h-1 →
    (descriptors b)[h.val+min h.val 6+n.val]?=some (h.val,n.val)) b ⟨h,bh⟩ ⟨n,bn⟩ height sib

theorem parsePeer (m : Message) (ps : Positions) (tr : Levels) (s : SaltTape) (r h n : Nat) (inside:r<ps.card)
    (height:h<(if ps.card=BATCH then cap else top)) (sib:n<radix h-1) :
    let b:=decide (ps.card=BATCH)
    S4.proofAt (canonical m ps tr s) (r*recBytes b+24+32*(h+min h 6+n)) 32=peer tr (S4.recordIndex ps r) h n := by
  let b:=decide (ps.card=BATCH);let i:=S4.recordIndex ps r;let j:=h+min h 6+n
  let f:=fun d : Nat×Nat=>Late.bytes (n:=32) (peer tr i d.1 d.2)
  have index:=descIndex b h n (by simpa only [b,decide_eq_true_eq] using height) sib
  have bound:j<(descriptors b).length:=(List.getElem?_eq_some_iff.mp index).choose
  have block:=S4.flat_field (descriptors b) f 32 (fun d=>List.length_ofFn) j bound
  have elem:(descriptors b)[j]=(h,n):=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans index)
  rw [elem] at block
  have below : ContainsAt (record tr s i b) 24 ((descriptors b).flatMap f) :=
    ⟨Late.bytes (n:=24) (s i),[],List.length_ofFn,by rw [record_form,List.append_nil]⟩
  have record_:=recordAtField tr s ps r inside
  apply S4.parsed _ (capBound ..)
  simpa only [canonical,j,f,i,b,Nat.add_assoc] using record_.trans (below.trans block)

theorem parseSlot (m : Message) (ps : Positions) (tr : Levels) (s : SaltTape) (batch:ps.card=BATCH) (j : Nat) (low:j<180) :
    S4.proofAt (canonical m ps tr s) (76800+32*j) 32=slot tr (ps.sort (·≤·)) j := by
  let xs:=ps.sort (·≤·)
  let recs:=xs.flatMap (fun i=>record tr s i true)
  have frec (ys : List Index) : (ys.flatMap fun i=>record tr s i true).length=600*ys.length := by
    induction ys with
    | nil=>rfl
    | cons i ys ih=>simp only [List.flatMap_cons,List.length_append,record_size,ite_true,ih,List.length_cons,Nat.mul_succ];omega
  have presize:recs.length=76800:=by rw [frec,show xs.length=128 from (Finset.length_sort ..).trans batch]
  let f:=fun p=>Late.bytes (n:=32) (slot tr xs p)
  have tail : ContainsAt (opening tr s ps) 76800 ((List.range 180).flatMap f):=
    ⟨recs,[],presize,by rw [opening,if_pos batch,List.append_nil]⟩
  have inside:j<(List.range 180).length:=by rwa [List.length_range]
  have read:=S4.flat_field (List.range 180) f 32 (fun _=>List.length_ofFn) j inside
  exact S4.parsed (tail.trans (by simpa only [List.getElem_range] using read)) (capBound ..)

theorem alignedWindow (x : CheckInput) (a n : Nat) (fit:a+n≤82560) :
    S5Machine.Reader.window (packed x) (8*a) (8*n)=(S4.proofAt x a n).toNat := by
  have take:=read_buffer_slice (S5Machine.Check.initial x) S5Machine.Check.proofBase 82560 a n fit
  have eq : ((S4.proofAt x 0 82560).extractLsb' (8*a) (8*n)).toNat=(S4.proofAt x a n).toNat:=congrArg BitVec.toNat take
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] at eq
  exact eq

end CommitGolfCandidate.S16.VerifyAuth
