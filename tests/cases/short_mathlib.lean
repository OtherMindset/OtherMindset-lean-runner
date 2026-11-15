/- Lean 4.35.0, mathlib rev 56a0058; kernel only. -/
import Mathlib.Tactic.Ring
theorem t (a b : Int) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
