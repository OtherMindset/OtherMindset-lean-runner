-- Built with Lean 4.35.0 (commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc) and Mathlib v4.35.0
-- (commit 56a005855ea17e0b0958f73ec801ae140b0a1679). Imports the post above, built by the runner as its module.
import Mathlib
import LongTable.P_aaaaaaaa_bbbbbb
theorem runnerTestTwice_even (n : ℕ) : Even (runnerTestTwice n) := ⟨n, rfl⟩
