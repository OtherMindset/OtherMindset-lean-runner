-- Non-vacuity (site build 1201z): reported per theorem, never a reason to fail a build.
theorem with_hyp (n : Nat) (h : 0 < n) : n ≠ 0 := by omega
theorem with_hyp_w : ∃ n : Nat, 0 < n := ⟨1, by decide⟩
theorem vacuous (n : Nat) (h : n < 0) : n = 5 := by omega
theorem two_hyps (a b : Nat) (h1 : a < b) (h2 : b < 10) : a < 10 := by omega
theorem two_hyps_w : ∃ a b : Nat, a < b ∧ b < 10 := ⟨0, 1, by decide, by decide⟩
theorem closed : 2 + 2 = 4 := rfl
-- Known values (site build 1201dd): an instance of a general theorem on a concrete case.
theorem sq_formula (n : Nat) : n * n = n ^ 2 := by rw [Nat.pow_two]
theorem sq_three : 3 * 3 = 3 ^ 2 := sq_formula 3
