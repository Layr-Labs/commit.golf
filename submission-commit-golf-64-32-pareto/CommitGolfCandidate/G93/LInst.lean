import CommitGolfCandidate.G93.LBody

namespace G93
open C20C

theorem t21_code : covers 6683 (lBody .x14 0 2 1 53) = true := by decide +kernel
theorem u_code (k : Nat) (hk : k < 4) : covers (6732 + 60 * k) (lBody .x9 (32 * (32 + 5 * k)) 5 2 (16 + k)) = true := by
  interval_cases k <;> decide +kernel
theorem u4_code : covers 6972 (lBody .x9 1664 2 2 20) = true := by decide +kernel
theorem root_code : covers 7018 (lBody .x9 512 5 4 1) = true := by decide +kernel

end G93
