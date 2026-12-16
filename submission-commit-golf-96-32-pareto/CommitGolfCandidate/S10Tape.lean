import CommitGolfCandidate.S10Schedule
import CommitGolfCandidate.S5PackedWords
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Machine (W Safe proofBase indexBase)
open Late (Levels SaltTape)
open S5Machine.Writer (widths encode_bound encode_append)
def bitValue (t : Levels) (salt : SaltTape) (i : Index) (q : Nat) :=
  if q=0 then (salt i).toNat else (Late.node t (q-2) (peerIndex i q)).toNat
def partField (t : Levels) (salt : SaltTape) (i : Index) (q : Nat) : S5.Field := (widthAt q,bitValue t salt i q)
def recordPrefix (t : Levels) (salt : SaltTape) (i : Index) (q : Nat) := (List.range q).map (partField t salt i)
def records (t : Levels) (salt : SaltTape) (ps : Positions) (r : Nat) := ((indices ps).take r).flatMap (fun i=>S5.record t salt i true)
def caps (t : Levels) (ps : Positions) (n : Nat) := (List.range n).map (S5.slot t (indices ps))
def wire (t : Levels) (salt : SaltTape) (ps : Positions) := S5.encode (records t salt ps 128++caps t ps 171)
def tape (t : Levels) (salt : SaltTape) (ps : Positions) (j : Nat) := (wire t salt ps).testBit j

set_option maxRecDepth 6000 in
theorem fullRecord (t : Levels) (s : SaltTape) (i : Index) : recordPrefix t s i 17=S5.record t s i true := by rfl
theorem nextField (t : Levels) (s : SaltTape) (i : Index) (q : Nat) :
    recordPrefix t s i (q+1)=recordPrefix t s i q++[partField t s i q] := by simp [recordPrefix,List.range_succ]
theorem prefixWidth (t : Levels) (s : SaltTape) (i : Index) (q : Nat) :
    widths (recordPrefix t s i q)=offsetAt q := by
  induction q with
  | zero=>rfl
  | succ q ih=>rw [nextField];simp only [widths,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at ih ⊢;exact congrArg (·+widthAt q) ih
theorem nextRecord (t : Levels) (s : SaltTape) (ps : Positions) (r : Nat) (br : r<ps.card) :
    records t s ps (r+1)=records t s ps r++S5.record t s (recordIndex ps r) true := by
  have h : r<(indices ps).length:=by simpa [indices] using br
  simp only [records,List.take_succ_eq_append_getElem h,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [show recordIndex ps r=(indices ps)[r] from by change (indices ps)[r]?.getD _=_;rw [List.getElem?_eq_getElem h];rfl]
theorem widthAppend (a b : List S5.Field) : widths (a++b)=widths a+widths b:=by simp [widths]
theorem recordWidth (t : Levels) (s : SaltTape) (ps : Positions) (r : Nat) (hr : r≤ps.card) : widths (records t s ps r)=4030*r := by
  induction r with
  | zero=>rfl
  | succ r ih=>rw [nextRecord _ _ _ _ (by omega),widthAppend,←fullRecord,prefixWidth,ih (by omega)];change _+4030=_;omega
theorem nextCap (t : Levels) (ps : Positions) (p : Nat) : caps t ps (p+1)=caps t ps p++[S5.slot t (indices ps) p] := by simp [caps,List.range_succ]
theorem capWidth (t : Levels) (ps : Positions) (p : Nat) : widths (caps t ps p)=230*p := by
  induction p with
  | zero=>rfl
  | succ p ih=>rw [nextCap,widthAppend,ih];change _+230=_;omega

private theorem extend {α : Type} (xs : Nat→List α) (bound : Nat)
    (more : ∀ k,k<bound → ∃ e,xs (k+1)=xs k++e) (a b : Nat) (le : a≤b) (hi : b≤bound) :
    ∃ tail,xs b=xs a++tail := by
  induction b with
  | zero=>
    have z:a=0:=by omega
    subst a;exact ⟨[],by simp⟩
  | succ b ih=>
    by_cases e:a=b+1
    · subst a;exact ⟨[],by simp⟩
    · obtain ⟨t,eqv⟩:=ih (by omega) (by omega)
      obtain ⟨k,h⟩:=more b (by omega)
      exact ⟨t++k,by rw [h,eqv,List.append_assoc]⟩

private theorem fieldBit (pre rest : List S5.Field) (w v b : Nat) (h : b<w) :
    (S5.encode (pre++(w,v)::rest)).testBit (widths pre+b)=v.testBit b := by
  have sliced : (S5.encode (pre++(w,v)::rest)/2^widths pre)%2^w=v%2^w := by
    rw [encode_append,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt (encode_bound pre),Nat.zero_add,S5.encode,
      Nat.add_mul_mod_self_left,Nat.mod_mod]
  have e:=congrArg (fun k : Nat=>k.testBit b) sliced
  simpa only [Nat.testBit_mod_two_pow,h,decide_true,Bool.true_and,Nat.testBit_div_two_pow,Nat.add_comm b] using e

theorem tapeRecord (t : Levels) (s : SaltTape) (ps : Positions) (batch : ps.card=128) (r q b : Nat)
    (br : r<128) (bq : q<17) (bh : b<widthAt q) :
    tape t s ps (4030*r+offsetAt q+b)=(bitValue t s (recordIndex ps r) q).testBit b := by
  let i:=recordIndex ps r
  obtain ⟨tail,whole⟩:=extend (records t s ps) 128 (fun a ha=>⟨_,nextRecord t s ps a (by omega)⟩) (r+1) 128 (by omega) le_rfl
  rw [nextRecord t s ps r (by omega)] at whole
  obtain ⟨more,rec⟩:=extend (recordPrefix t s i) 17 (fun a _=>⟨_,nextField t s i a⟩) (q+1) 17 (by omega) le_rfl
  rw [fullRecord,nextField] at rec
  change records t s ps 128=(records t s ps r++S5.record t s i true)++tail at whole
  rw [rec] at whole
  let pre:=records t s ps r++recordPrefix t s i q
  have form : records t s ps 128++caps t ps 171=pre++partField t s i q::(more++tail++caps t ps 171):=by
    rw [whole];simp only [pre,List.append_assoc,List.cons_append,List.nil_append]
  have size : widths pre=4030*r+offsetAt q:=by rw [widthAppend,recordWidth _ _ _ _ (by omega),prefixWidth]
  unfold tape wire;rw [form,←size]
  exact fieldBit _ _ _ _ _ bh

theorem tapeCap (t : Levels) (s : SaltTape) (ps : Positions) (batch : ps.card=128) (p b : Nat)
    (bp : p<171) (bh : b<230) :
    tape t s ps (515840+230*p+b)=(S5.slot t (indices ps) p).2.testBit b := by
  obtain ⟨tail,whole⟩:=extend (caps t ps) 171 (fun a _=>⟨_,nextCap t ps a⟩) (p+1) 171 (by omega) le_rfl
  rw [nextCap t ps p] at whole
  let pre:=records t s ps 128++caps t ps p
  have form : records t s ps 128++caps t ps 171=pre++S5.slot t (indices ps) p::tail:=by
    rw [whole];simp only [pre,List.append_assoc,List.cons_append,List.nil_append]
  have size : widths pre=515840+230*p:=by rw [widthAppend,recordWidth _ _ _ _ batch.symm.le,capWidth]
  unfold tape wire;rw [form,←size];exact fieldBit _ _ _ _ _ bh
end CommitGolfCandidate.S10
