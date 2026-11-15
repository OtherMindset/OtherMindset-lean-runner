-- Built with Lean 4.35.0 (commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc) and Mathlib v4.35.0
-- (commit 56a005855ea17e0b0958f73ec801ae140b0a1679).
import Mathlib
theorem runnerTest_sq_nonneg (x : ℝ) : 0 ≤ x ^ 2 := sq_nonneg x
theorem runnerTest_two_pos : (0 : ℝ) < 2 := by norm_num
