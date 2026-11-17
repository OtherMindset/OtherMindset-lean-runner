-- Built with Lean 4.35.0 (commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc) and Mathlib v4.35.0
-- (commit 56a005855ea17e0b0958f73ec801ae140b0a1679). An imported post (P4): a definition and a lemma about it.
import Mathlib
def runnerTestTwice (n : ℕ) : ℕ := n + n
theorem runnerTestTwice_eq (n : ℕ) : runnerTestTwice n = 2 * n := by unfold runnerTestTwice; ring
