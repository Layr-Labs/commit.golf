import CommitGolfCandidate.TwoPermutationPackedFetchBase

/-! Exact 530-word checker from the 4096-leaf, position-tagged second window, 238-bit-parent manifest. -/
namespace TwoPermutationPrototype.Packed.Checker
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
set_option maxRecDepth 8192

def packedImage : Image := ⟨[
  0x1f200313, 0x5e00006f, 0x5a68e463, 0x58080a63, 0x00068413, 0x00058493, 0x00080913, 0xfd870993,
  0x01000a37, 0x00078a93, 0x01178b33, 0x00003bb7, 0x00003c37, 0x100c0c13, 0x00004cb7, 0x00001d37,
  0x10000d93, 0x00003237, 0xff020213, 0x000011b7, 0xfd818193, 0x00000293, 0x00043303, 0x00831e13,
  0x01c18e33, 0x00098513, 0x0c800593, 0x00100693, 0x000adf83, 0x01f21023, 0x002adf83, 0x01f21123,
  0x004adf83, 0x01f21223, 0x006adf83, 0x01f21323, 0x008adf83, 0x01f21423, 0x00aadf83, 0x01f21523,
  0x00cadf83, 0x01f21623, 0x00eadf83, 0x01f21723, 0x00850613, 0x02850513, 0x00000073, 0x03850513,
  0x060e0f93, 0x00000013, 0x00000013, 0x01f53023, 0x00023f83, 0x01f53423, 0x00823f83, 0x01f53823,
  0x000b8613, 0x00000073, 0x7200006f, 0x01430333, 0x04000593, 0x00000693, 0x01000e93, 0x01000f13,
  0x15ee8863, 0x01e00f13, 0x00137393, 0x0a038263, 0x000adf83, 0x01fc1023, 0x002adf83, 0x01fc1123,
  0x004adf83, 0x01fc1223, 0x006adf83, 0x01fc1323, 0x008adf83, 0x01fc1423, 0x00aadf83, 0x01fc1523,
  0x00cadf83, 0x01fc1623, 0x00eadf83, 0x01fc1723, 0x010adf83, 0x01fc1823, 0x012adf83, 0x01fc1923,
  0x014adf83, 0x01fc1a23, 0x016adf83, 0x01fc1b23, 0x018adf83, 0x01fc1c23, 0x01aadf83, 0x01fc1d23,
  0x01cadf83, 0x01fc1e23, 0x000c1f23, 0x000bbf83, 0x03fc3023, 0x008bbf83, 0x03fc3423, 0x010bbf83,
  0x03fc3823, 0x018bbf83, 0x03fc3c23, 0x1f40006f, 0x000bbf83, 0x01fc3023, 0x008bbf83, 0x01fc3423,
  0x010bbf83, 0x01fc3823, 0x018bbf83, 0x01fc3c23, 0x000adf83, 0x03fc1023, 0x002adf83, 0x03fc1123,
  0x004adf83, 0x03fc1223, 0x006adf83, 0x03fc1323, 0x008adf83, 0x03fc1423, 0x00aadf83, 0x03fc1523,
  0x00cadf83, 0x03fc1623, 0x00eadf83, 0x03fc1723, 0x010adf83, 0x03fc1823, 0x012adf83, 0x03fc1923,
  0x014adf83, 0x03fc1a23, 0x016adf83, 0x03fc1b23, 0x018adf83, 0x03fc1c23, 0x01aadf83, 0x03fc1d23,
  0x01cadf83, 0x03fc1e23, 0x020c1f23, 0x1540006f, 0x02000f13, 0x00137393, 0x0a038463, 0x000adf83,
  0x01fc1023, 0x002adf83, 0x01fc1123, 0x004adf83, 0x01fc1223, 0x006adf83, 0x01fc1323, 0x008adf83,
  0x01fc1423, 0x00aadf83, 0x01fc1523, 0x00cadf83, 0x01fc1623, 0x00eadf83, 0x01fc1723, 0x010adf83,
  0x01fc1823, 0x012adf83, 0x01fc1923, 0x014adf83, 0x01fc1a23, 0x016adf83, 0x01fc1b23, 0x018adf83,
  0x01fc1c23, 0x01aadf83, 0x01fc1d23, 0x01cadf83, 0x01fc1e23, 0x01eadf83, 0x01fc1f23, 0x000bbf83,
  0x03fc3023, 0x008bbf83, 0x03fc3423, 0x010bbf83, 0x03fc3823, 0x018bbf83, 0x03fc3c23, 0x0a40006f,
  0x000bbf83, 0x01fc3023, 0x008bbf83, 0x01fc3423, 0x010bbf83, 0x01fc3823, 0x018bbf83, 0x01fc3c23,
  0x000adf83, 0x03fc1023, 0x002adf83, 0x03fc1123, 0x004adf83, 0x03fc1223, 0x006adf83, 0x03fc1323,
  0x008adf83, 0x03fc1423, 0x00aadf83, 0x03fc1523, 0x00cadf83, 0x03fc1623, 0x00eadf83, 0x03fc1723,
  0x010adf83, 0x03fc1823, 0x012adf83, 0x03fc1923, 0x014adf83, 0x03fc1a23, 0x016adf83, 0x03fc1b23,
  0x018adf83, 0x03fc1c23, 0x01aadf83, 0x03fc1d23, 0x01cadf83, 0x03fc1e23, 0x01eadf83, 0x03fc1f23,
  0x000c0513, 0x000b8613, 0x00000073, 0x43c0006f, 0x01ea8ab3, 0x00135313, 0xfffe8e93, 0xd40e90e3,
  0x00331393, 0x007d03b3, 0x00531e13, 0x01cc8e33, 0x0003be83, 0x020e8c63, 0x000e3e83, 0x000bbf03,
  0x1dee9863, 0x008e3e83, 0x008bbf03, 0x1dee9263, 0x010e3e83, 0x010bbf03, 0x1bee9c63, 0x018e3e83,
  0x018bbf03, 0x1bee9663, 0x02c0006f, 0x000bbf83, 0x01fe3023, 0x008bbf83, 0x01fe3423, 0x010bbf83,
  0x01fe3823, 0x018bbf83, 0x01fe3c23, 0x00100e93, 0x01d3b023, 0x00840413, 0x10098993, 0xfff90913,
  0xc0091ce3, 0x0ff00313, 0x00431393, 0x007d03b3, 0x0003be03, 0x0083be83, 0x01de6e33, 0x00331393,
  0x007d03b3, 0x01c3b023, 0xfff30313, 0xfc031ee3, 0x04000593, 0x00000693, 0x00100313, 0x00331393,
  0x007d03b3, 0x0003be03, 0x000e0863, 0x09b37e63, 0x00131313, 0xfe9ff06f, 0x00531393, 0x007c83b3,
  0x01ea8e13, 0x11cb6663, 0x000adf83, 0x01f39023, 0x002adf83, 0x01f39123, 0x004adf83, 0x01f39223,
  0x006adf83, 0x01f39323, 0x008adf83, 0x01f39423, 0x00aadf83, 0x01f39523, 0x00cadf83, 0x01f39623,
  0x00eadf83, 0x01f39723, 0x010adf83, 0x01f39823, 0x012adf83, 0x01f39923, 0x014adf83, 0x01f39a23,
  0x016adf83, 0x01f39b23, 0x018adf83, 0x01f39c23, 0x01aadf83, 0x01f39d23, 0x01cadf83, 0x01f39e23,
  0x00039f23, 0x01ea8a93, 0x00100393, 0x02730a63, 0x00137393, 0x02038263, 0x00135313, 0x00631513,
  0x00ac8533, 0x00531613, 0x00cc8633, 0x00000073, 0x0800006f, 0xfd5ff06f, 0x00130313, 0xf21ff06f,
  0x056a9863, 0x020cbe83, 0x0004bf03, 0x05ee9263, 0x028cbe83, 0x0084bf03, 0x03ee9c63, 0x030cbe83,
  0x0104bf03, 0x03ee9663, 0x038cbe83, 0x0184bf03, 0x03ee9063, 0x00100293, 0x00000513, 0x00000073,
  0x00089863, 0x00100293, 0x00000513, 0x00000073, 0x00100293, 0x00100513, 0x00000073, 0x018bbf83,
  0x012f9f93, 0x012fdf93, 0x01fbbc23, 0xde5ff06f, 0x01863f83, 0x012f9f93, 0x012fdf93, 0x01f63c23,
  0xf75ff06f, 0x00100293, 0x02129293, 0xfd12e2e3, 0x08900393, 0x027803b3, 0xfa78ece3, 0x40788433,
  0x00241413, 0x07700493, 0x02945433, 0x00c00493, 0x029804b3, 0xf8946ee3, 0x01d00913, 0x03240933,
  0x00790933, 0x00340993, 0x0029d993, 0x00300a13, 0x034989b3, 0x012989b3, 0xf7199ce3, 0x00100a93,
  0x021a9a93, 0x00fa8ab3, 0x00000b13, 0x048b0e63, 0x002b5b93, 0x017b8c33, 0x017c0c33, 0x012c0c33,
  0x00fc0c33, 0x000c4c83, 0x001c4d03, 0x008d1d13, 0x01acecb3, 0x002c4d03, 0x010d1d13, 0x01acecb3,
  0x003b7d13, 0x01ad0db3, 0x01ad8d33, 0x01ad0d33, 0x01acdcb3, 0x03fcfc93, 0x016a8db3, 0x019d8023,
  0x001b0b13, 0xfa9ff06f, 0x01e00e13, 0x03c40e33, 0x18c0006f, 0x1f200e93, 0x03d80eb3, 0x000e0b13,
  0x0a0b0e63, 0xfffb0b13, 0x05db7863, 0x1f200b93, 0x037b5c33, 0x037c0cb3, 0x419b0cb3, 0x1e500b93,
  0x037c0d33, 0x02f00b93, 0x137cfc63, 0x019d0d33, 0x06c0006f, 0x417c8cb3, 0x01e00b93, 0x037cddb3,
  0x037d8f33, 0x41ec8cb3, 0x00c00b93, 0x037c0f33, 0x01bf0f33, 0x0300006f, 0x41db0cb3, 0x01e00b93,
  0x037cddb3, 0x037d8f33, 0x41ec8cb3, 0x00c00b93, 0x03780f33, 0x01bf0f33, 0x1e500b93, 0x03780d33,
  0xf77d0d13, 0x01d00b93, 0x037c8063, 0x089d0d13, 0x037d8fb3, 0x01fd0d33, 0x019d0d33, 0x00fd0d33,
  0x000d4f83, 0x00c0006f, 0x01ea8fb3, 0x000fcf83, 0x00fb0bb3, 0x01fb8023, 0xf49ff06f, 0x00000b13,
  0x008b0a63, 0x016a8bb3, 0x000b8023, 0x001b0b13, 0xff1ff06f, 0x000e0893, 0x00000293, 0x00000393,
  0x00000413, 0x00000493, 0x00000913, 0x00000993, 0x00000a13, 0x00000a93, 0x00000b13, 0x00000b93,
  0x00000c13, 0x00000c93, 0x00000d13, 0x00000d93, 0x00000e13, 0x00000e93, 0x00000f13, 0x00000f93,
  0x02680333, 0x825ff06f, 0x00eeb393, 0x007383b3, 0x01038393, 0x018bbf83, 0x007f9fb3, 0x007fdfb3,
  0x01fbbc23, 0xbadff06f, 0x010a8a93, 0x018bbf83, 0x008f9f93, 0x008fdf93, 0x01fbbc23, 0x8d1ff06f,
  0x017c8a63, 0x08a00b93, 0xed7cf6e3, 0xfffd0d13, 0xebdff06f, 0x00000f93, 0xf39ff06f, 0x007e0e33,
  0x010e0e33, 0xe71ff06f
], []⟩

inductive FieldSite where
  | nonce | rightInternal | leftInternal | rightLeaf | leftLeaf | boundary

def FieldSite.start : FieldSite → Nat
  | .nonce => 28 | .rightInternal => 68 | .leftInternal => 116
  | .rightLeaf => 151 | .leftLeaf => 200 | .boundary => 298

def FieldSite.count : FieldSite → Nat
  | .nonce => 8 | .rightLeaf | .leftLeaf => 16 | _ => 15

def FieldSite.dest : FieldSite → Reg
  | .nonce => .x4 | .boundary => .x7 | _ => .x24

def FieldSite.offset : FieldSite → Nat
  | .leftInternal | .leftLeaf => 32 | _ => 0

def FieldSite.load (j : Nat) : Instr := .LHU .x31 .x21 (BitVec.ofNat 12 (2*j))
def FieldSite.store (site : FieldSite) (j : Nat) : Instr :=
  .SH site.dest .x31 (BitVec.ofNat 12 (site.offset+2*j))

theorem field_fetch_load (site : FieldSite) (j : Nat) (bounded : j<site.count) (state : MachineState)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(site.start+2*j))) :
    fetch packedImage state=some (.base (FieldSite.load j)) := by
  refine cap_image_fetch packedImage state _ _ (by cases site <;> simp [FieldSite.start,FieldSite.count] at bounded ⊢ <;> omega) pc ?_
  cases site <;> simp only [FieldSite.count] at bounded <;> interval_cases j <;> rfl

theorem field_fetch_store (site : FieldSite) (j : Nat) (bounded : j<site.count) (state : MachineState)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(site.start+2*j+1))) :
    fetch packedImage state=some (.base (site.store j)) := by
  refine cap_image_fetch packedImage state _ _ (by cases site <;> simp [FieldSite.start,FieldSite.count] at bounded ⊢ <;> omega) pc ?_
  cases site <;> simp only [FieldSite.count] at bounded <;> interval_cases j <;> rfl

inductive ProjectSite where | lower | cap
def ProjectSite.start : ProjectSite → Nat | .lower => 234 | .cap => 339
def ProjectSite.dest : ProjectSite → Reg | .lower => .x23 | .cap => .x12

theorem project_fetch (site : ProjectSite) (s : MachineState)
    (here : s.pc=BitVec.ofNat 64 (4096+4*site.start)) :
    fetch packedImage s=some (.base .ECALL) := by
  refine cap_image_fetch _ _ _ _ (by cases site <;> decide) here ?_
  cases site <;> rfl

/-- Out-of-line stub that clears the top 18 reply bits, leaving the stored
238-bit digest. The site's second word jumps to it; it jumps back after the store. -/
def ProjectSite.stub : ProjectSite → Nat | .lower => 367 | .cap => 372
def ProjectSite.enter : ProjectSite → BitVec 21 | .lower => 1084 | .cap => 128
def ProjectSite.leave : ProjectSite → BitVec 21 | .lower => 2096612 | .cap => 2097012

def ProjectSite.op (site : ProjectSite) : Nat → Instr
  | 0 => .LD .x31 site.dest 24
  | 1 => .SLLI .x31 .x31 18
  | 2 => .SRLI .x31 .x31 18
  | 3 => .SD site.dest .x31 24
  | _ => .JAL .x0 site.leave

theorem project_fetch_jump (site : ProjectSite) (s : MachineState)
    (here : s.pc=BitVec.ofNat 64 (4096+4*(site.start+1))) :
    fetch packedImage s=some (.base (.JAL .x0 site.enter)) := by
  refine cap_image_fetch _ _ _ _ (by cases site <;> decide) here ?_
  cases site <;> rfl

theorem project_fetch_stub (site : ProjectSite) (cap : site = .cap) (k : Nat) (hk : k < 5) (s : MachineState)
    (here : s.pc=BitVec.ofNat 64 (4096+4*(site.stub+k))) :
    fetch packedImage s=some (.base (site.op k)) := by
  refine cap_image_fetch _ _ _ _ (by cases site <;> simp only [ProjectSite.stub] <;> omega) here ?_
  cases site
  · cases cap
  · interval_cases k <;> rfl

/-- The level-dependent stub for lower-path parents at words 506..513: the shift
`16 + 2*[x29 < 16]` keeps 240 bits for the level-one parents (`x29 = 16`) and 238 above. -/
def lowerOp : Nat → Instr
  | 0 => .SLTIU .x7 .x29 14
  | 1 => .ADD .x7 .x7 .x7
  | 2 => .ADDI .x7 .x7 16
  | 3 => .LD .x31 .x23 24
  | 4 => .SLL .x31 .x31 .x7
  | 5 => .SRL .x31 .x31 .x7
  | 6 => .SD .x23 .x31 24
  | _ => .JAL .x0 2096044

theorem lower_fetch_stub (k : Nat) (hk : k < 8) (s : MachineState)
    (here : s.pc=BitVec.ofNat 64 (4096+4*(506+k))) :
    fetch packedImage s=some (.base (lowerOp k)) := by
  refine cap_image_fetch _ _ _ _ (by omega) here ?_
  interval_cases k <;> rfl

end TwoPermutationPrototype.Packed.Checker
