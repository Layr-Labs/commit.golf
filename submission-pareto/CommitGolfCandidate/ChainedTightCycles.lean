import CommitGolfCandidate.ChainedRecordLoop

/-! Exact cycle counts of the native tail traversal and of the honest record loop.

A tail row costs 9 cycles, plus 4 when it flushes a byte, so a traversal of rows that start
from an empty bit buffer costs `1 + 9 n + 4 (bits / 8)` plus 1 or 3 for the final partial byte.
A record has 17 rows and 24 high bits, so packing it costs exactly 2,208 cycles and a loop
iteration 2,215 (2,214 for the last record). -/
namespace CommitGolfCandidate.Chained.Native
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp SplitCodec
set_option maxRecDepth 8192
attribute [local irreducible] execute
attribute [local irreducible] tailStepState

theorem tail_step_cycles_exact (s : MachineState) (front back : List Bool) (buffer : TailBuffer s front)
    (value : s.getByte (s.getReg .x21)=tailBitsWord 8 back)
    (width : s.getByte (s.getReg .x21+1)=BitVec.ofNat 8 back.length)
    (small : back.length≤6) :
    tailStepCycles s=if (front++back).length<8 then 9 else 13 := by
  have loaded := tail_load_field_bits s back small value width
  have state := tail_load_buffer s front buffer
  have guard := tail_emit_bits_guard (tailLoadPrefix s 3) front back state.count loaded.2 state.eight
    (by simp only [List.length_append]; have := buffer.pending; omega)
  unfold tailStepCycles tailEmitCycles
  rw [guard]
  by_cases fits : (front++back).length<8 <;> simp only [fits,decide_true,decide_false,Bool.false_eq_true,↓reduceIte]

theorem native_tail_cycles (rows : List (List Bool)) (front : List Bool) (s : MachineState)
    (buffer : TailBuffer s front) (small : ∀ row ∈ rows, row.length≤6)
    (memory : BytesAt s (s.getReg .x21) (descriptorBytes rows))
    (apart : TailApart (s.getReg .x21) (s.getReg .x20) rows) :
    tailFieldsCycles rows.length s=9*rows.length+4*(tailPlanBytes front rows).length := by
  induction rows generalizing front s with
  | nil => simp [tailFieldsCycles,tailPlanBytes]
  | cons back rows ih =>
    have bound := small back (by simp)
    have data := descriptor_memory_slot s (s.getReg .x21) (back::rows) memory 0 (by simp) (by simp)
    have nextBuffer := tail_step_buffer s front back buffer data.1 data.2 bound
    have nextMemory := tail_step_source_memory s front back rows buffer bound memory apart
    have nextApart := tail_step_apart s front back rows buffer bound memory apart
    have nextSmall : ∀ row ∈ rows, row.length≤6 := fun row member => small row (by simp [member])
    have rest := ih (nextTailBits front back) (tailStepState s) nextBuffer nextSmall nextMemory nextApart
    have step := tail_step_cycles_exact s front back buffer data.1 data.2 bound
    rw [List.length_cons,tailFieldsCycles,rest,step]
    by_cases fits : (front++back).length<8
    · simp only [tailPlanBytes,fits,↓reduceIte]
      omega
    · simp only [tailPlanBytes,fits,↓reduceIte,List.length_cons]
      omega

theorem tail_plan_lengths (rows : List (List Bool)) (front : List Bool) (pending : front.length<8)
    (small : ∀ row ∈ rows, row.length≤6) :
    (tailPlanBytes front rows).length=(front.length+(rows.map List.length).sum)/8 ∧
    (tailPlanCarry front rows).length=(front.length+(rows.map List.length).sum)%8 := by
  induction rows generalizing front with
  | nil =>
    simp only [tailPlanBytes,tailPlanCarry,List.map_nil,List.sum_nil,List.length_nil,Nat.add_zero]
    omega
  | cons back rows ih =>
    have bound := small back (by simp)
    have nextSmall : ∀ row ∈ rows, row.length≤6 := fun row member => small row (by simp [member])
    obtain ⟨bytes,carry⟩ := ih (nextTailBits front back) (next_tail_pending front back pending bound) nextSmall
    simp only [List.map_cons,List.sum_cons]
    by_cases fits : (front++back).length<8
    · have next : (nextTailBits front back).length=front.length+back.length := by
        rw [nextTailBits,if_pos fits,List.length_append]
      have total : front.length+back.length<8 := by simpa only [List.length_append] using fits
      simp only [tailPlanBytes,tailPlanCarry,fits,↓reduceIte]
      rw [next] at bytes carry
      constructor <;> omega
    · have next : (nextTailBits front back).length=front.length+back.length-8 := by
        rw [nextTailBits,if_neg fits,List.length_drop,List.length_append]
      have total : ¬front.length+back.length<8 := by simpa only [List.length_append] using fits
      simp only [tailPlanBytes,tailPlanCarry,fits,↓reduceIte,List.length_cons]
      rw [next] at bytes carry
      constructor <;> omega

private theorem small_count_empty (count : Nat) (small : count<8) :
    (BitVec.ofNat 64 count==0)=decide (count=0) := by
  interval_cases count <;> decide

/-- Exact cost of one native tail traversal over a payload's high rows, from an empty buffer. -/
theorem native_traverse_cycles {spec : Spec} (payload : Payload spec) (s : MachineState)
    (small : ∀ field ∈ spec, field.2≤6) (buffer : TailBuffer s [])
    (memory : BytesAt s (s.getReg .x21) (descriptorBytes (highRows payload)))
    (apart : TailApart (s.getReg .x21) (s.getReg .x20) (highRows payload)) :
    tailTraverseCycles spec.length s=
      1+9*spec.length+4*(highCount spec/8)+(if highCount spec%8=0 then 1 else 3) := by
  have entryByte (query : Word) : (tailEntryState s).getByte query=s.getByte query := by
    simp only [MachineState.getByte,tail_entry_memory]
  have entryBuffer : TailBuffer (tailEntryState s) [] := by
    constructor
    · simpa only [tail_entry_register] using buffer.value
    · simpa only [tail_entry_register] using buffer.count
    · simpa only [tail_entry_register] using buffer.eight
    · exact buffer.pending
  have entryMemory : BytesAt (tailEntryState s) ((tailEntryState s).getReg .x21)
      (descriptorBytes (highRows payload)) := by
    intro index inside
    rw [tail_entry_register,entryByte]
    exact memory index inside
  have entryApart : TailApart ((tailEntryState s).getReg .x21) ((tailEntryState s).getReg .x20)
      (highRows payload) := by
    simpa only [tail_entry_register] using apart
  have rowsSmall := high_rows_small payload small
  have cycles := native_tail_cycles (highRows payload) [] (tailEntryState s) entryBuffer rowsSmall
    entryMemory entryApart
  have final := (native_tail_plan (highRows payload) [] (tailEntryState s) entryBuffer rowsSmall
    entryMemory entryApart).1
  have lengths := tail_plan_lengths (highRows payload) [] (by simp) rowsSmall
  have widths : ((highRows payload).map List.length).sum=highCount spec := by
    rw [high_rows_widths]
    rfl
  rw [widths,List.length_nil,Nat.zero_add] at lengths
  rw [high_rows_length] at cycles final
  have empty : tailEmpty (tailFieldsState spec.length (tailEntryState s))=decide (highCount spec%8=0) := by
    rw [tailEmpty,final.count,small_count_empty _ final.pending,lengths.2]
  unfold tailTraverseCycles tailFinishCycles
  rw [cycles,lengths.1,empty]
  by_cases aligned : highCount spec%8=0 <;> simp only [aligned,decide_true,decide_false,Bool.false_eq_true,↓reduceIte] <;> omega

theorem record_spec_shape : InteriorCodec.recordSpec.length=17 ∧ highCount InteriorCodec.recordSpec=24 :=
  ⟨by simp only [InteriorCodec.recordSpec,List.length_cons,List.length_ofFn],InteriorCodec.record_counts.2⟩

theorem record_pack_cycles_exact (record : InteriorCodec.Record) (suffix : Proof) (s : MachineState)
    (source output metadata : Nat)
    (input : RawFieldsReady (recordRawFields record) suffix [] [] s source output metadata)
    (capacity : metadata+34≤MEMORY_BYTES) : recordPackCycles record s=2208 := by
  have ready := record_tail_ready record suffix s source output metadata input capacity
  have exact := native_traverse_cycles record (recordTailState record s) record_fields_small ready.buffer
    (by rw [ready.source]; exact ready.rows) ready.apart
  rw [record_spec_shape.1,record_spec_shape.2] at exact
  unfold recordPackCycles
  rw [exact]
  decide

theorem record_iteration_cycles_exact (record : InteriorCodec.Record) (records : List InteriorCodec.Record)
    (footer : Proof) (s : MachineState) (source output metadata : Nat)
    (ready : RecordStreamReady (record::records) footer s source output metadata) :
    recordIterationCycles record s=if records=[] then 2214 else 2215 := by
  have head := record_stream_head record records footer s source output metadata ready
  have pack := record_pack_cycles_exact record _ (recordResetPrefix s 3) source output metadata head ready.capacity
  have fit : records.length<2^64 := by
    have separate := ready.separate
    have capacity := ready.capacity
    simp only [List.length_cons] at separate
    unfold MEMORY_BYTES at capacity
    omega
  have packedCount : (recordPackedState record (recordResetPrefix s 3)).getReg .x29=
      BitVec.ofNat 64 (records.length+1) := by
    rw [record_pack_control _ _ .x29 (by simp),record_reset_register _ .x29 (by decide),ready.counter,
      List.length_cons]
  have done := record_post_done _ records.length fit packedCount
  unfold recordIterationCycles recordPostCycles
  rw [pack,done]
  by_cases empty : records=[]
  · subst empty
    simp
  · have positive : records.length≠0 := fun zero => empty (List.length_eq_zero_iff.mp zero)
    simp [empty,positive]

/-- The honest record loop costs exactly `2215 n - 1` cycles. -/
theorem record_loop_cycles_exact (records : List InteriorCodec.Record) (footer : Proof) (s : MachineState)
    (source output metadata : Nat) (ready : RecordStreamReady records footer s source output metadata) :
    recordLoopCycles records s=2215*records.length-1 := by
  induction records generalizing s source output with
  | nil => simp [recordLoopCycles]
  | cons record records ih =>
    have next := record_stream_step record records footer s source output metadata ready
    have rest := ih _ _ _ next
    have head := record_iteration_cycles_exact record records footer s source output metadata ready
    rw [recordLoopCycles,head,rest,List.length_cons]
    by_cases empty : records=[]
    · subst empty
      simp
    · have positive : records.length≠0 := fun zero => empty (List.length_eq_zero_iff.mp zero)
      simp only [empty,↓reduceIte]
      omega

end CommitGolfCandidate.Chained.Native
