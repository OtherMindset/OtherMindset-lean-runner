/- Rank-4 lattice facts. Lean 4.34.1, mathlib rev d13f23b; kernel only
(decide +kernel, no native_decide, no sorry). -/
import Mathlib.Tactic.Ring
theorem t : (2 : Int) + 2 = 4 := by decide
