/- L7idx headline (draft, for the runner's chain test): imports B' (which imports A) and puts A's and B's halves
together in one file. PROVED: L7 = span ell', and [L7 : span ell] = 5.
NOT shown: L7 is the Garbagnati-Sarti lattice; Hodge content. -/
-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import Mathlib
import LongTable.P_bbbbbbbb_cccccc

/-- A's inclusion and B's together: L7 is exactly the span of ell'. -/
theorem L7_eq_span' :
    L7 = ((Submodule.span ℤ (Set.range ell') : Submodule ℤ (Fin 18 → ℤ)) : Set (Fin 18 → ℤ)) :=
  Set.Subset.antisymm L7_sub_span' span'_sub_L7

/-- The headline: L7 is an additive subgroup containing the span of the 18 printed vectors with index 5. -/
theorem L7_index_five :
    ∃ K : AddSubgroup (Fin 18 → ℤ), (K : Set (Fin 18 → ℤ)) = L7 ∧
      (Submodule.span ℤ (Set.range ell)).toAddSubgroup.relIndex K = 5 :=
  L7_index_five_of L7_sub_span'
