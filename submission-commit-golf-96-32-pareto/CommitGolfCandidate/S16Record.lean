import CommitGolfCandidate.S16BinaryLayer
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (W proofBase)
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] readBuffer RungA.DetRun
def stop (b : Bool) := if b then cap else top
def siblingPrefix (start : MachineState) (i : Index) : Nat→Proof
  | 0=>[]
  | h+1=>siblingPrefix start i h++phaseBytes start i h
def stepsThrough (b : Bool) : Nat→Nat | 0=>0 | h+1=>stepsThrough b h+phaseSteps b h
def cyclesThrough (b : Bool) : Nat→Nat | 0=>0 | h+1=>cyclesThrough b h+phaseCycles b h
def bytesThrough : Nat→Nat | 0=>0 | h+1=>bytesThrough h+32*(radix h-1)
theorem prefixLen (s i h) : (siblingPrefix s i h).length=bytesThrough h := by
  induction h with
  | zero=>rfl
  | succ h ih=>rw [siblingPrefix,List.length_append,ih,phaseSize,bytesThrough]
theorem prefixList (s i h) : siblingPrefix s i h=(List.range h).flatMap (phaseBytes s i) := by
  induction h with
  | zero=>rfl
  | succ h ih=>rw [siblingPrefix,List.range_succ,List.flatMap_append,ih];simp
theorem allFields (s i b) : recordFrom s i b=Late.bytes (n:=24) (readBuffer s (Late.sharedSaltAddr i.val) 24)++siblingPrefix s i (stop b) := by
  rw [prefixList];simp only [recordFrom,descriptors,List.flatMap_assoc,List.flatMap_map,phaseBytes,stop,Function.comp_def] <;> rfl
theorem byteFacts (b : Bool) (h : Nat) (fit : h≤stop b) :
    bytesThrough h≤bytesThrough (stop b) ∧ bytesThrough h%8=0 := by
  have bound : h<22:=by cases b <;> simp [stop,cap,top] at fit <;> omega
  exact (by decide +kernel : ∀ b : Bool,∀ h : Fin 22,h.val≤stop b → bytesThrough h≤bytesThrough (stop b) ∧ bytesThrough h%8=0) b ⟨h,bound⟩ fit

theorem layer (o : Oracle) (b : Bool) (start s : MachineState) (i : Index) (h : Nat) (p : Proof) (xs : List Index)
    (valid:h<stop b) (state : LayerState b start s i h p xs) (al : p.length%8=0) (room : proofBase+p.length+32*(radix h-1)≤MEMORY_BYTES) :
    ∃ t,RungA.DetRun o RungA.image s (phaseSteps b h) t (phaseCycles b h) 0 ∧ LayerState b start t i (h+1) (p++phaseBytes start i h) xs ∧ Persist s t := by
  by_cases low:h<6
  · rw [show radix h=3 from if_pos low] at room
    exact ternary o b start s i ⟨h,low⟩ p xs state al room
  · rw [show radix h=2 from if_neg low] at room
    cases b with
    | false=>
      let k : Machine.Open.Lookup:=.ordinary ⟨h-6,by change h<21 at valid;omega⟩
      have same:k.level=h:=by change h-6+6=h;omega
      exact (same ▸ binary o k start s i p xs (same.symm ▸ state) al room)
    | true=>
      let k : Machine.Open.Lookup:=.batch ⟨h-6,by change h<12 at valid;omega⟩
      have same:k.level=h:=by change h-6+6=h;omega
      exact (same ▸ binary o k start s i p xs (same.symm ▸ state) al room)

theorem recordLayers (o : Oracle) (b : Bool) (start s : MachineState) (i : Index) (p : Proof) (xs : List Index)
    (state : LayerState b start s i 0 p xs) (al : p.length%8=0) (room : proofBase+p.length+bytesThrough (stop b)≤MEMORY_BYTES)
    (h : Nat) (fit : h≤stop b) :
    ∃ t,RungA.DetRun o RungA.image s (stepsThrough b h) t (cyclesThrough b h) 0 ∧
      LayerState b start t i h (p++siblingPrefix start i h) xs ∧ Persist s t := by
  induction h with
  | zero=>exact ⟨s,RungA.DetRun.refl o RungA.image s,by simpa [siblingPrefix] using state,fun _ _=>rfl⟩
  | succ h ih=>
    obtain ⟨u,pre,us,kept⟩:=ih (by omega)
    have align : (p++siblingPrefix start i h).length%8=0 := by rw [List.length_append,prefixLen];have:=(byteFacts b h (by omega)).2;omega
    have bound : proofBase+(p++siblingPrefix start i h).length+32*(radix h-1)≤MEMORY_BYTES := by
      have cap_ :=(byteFacts b (h+1) fit).1
      rw [bytesThrough] at cap_;rw [List.length_append,prefixLen];omega
    obtain ⟨t,last,done_,rs⟩:=layer o b start u i h _ xs (by omega) us align bound
    exact ⟨t,pre.trans last,by simpa only [siblingPrefix,List.append_assoc] using done_,kept.trans rs⟩

theorem recordBills : stepsThrough true cap=1398 ∧ cyclesThrough true cap=1470 ∧
    stepsThrough false top=483 ∧ cyclesThrough false top=555 ∧ bytesThrough cap=576 ∧ bytesThrough top=864 := by decide +kernel
end CommitGolfCandidate.S16.Open
