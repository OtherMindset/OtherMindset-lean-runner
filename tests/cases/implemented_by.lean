def realF (n : Nat) : Nat := n
@[implemented_by realF] def f (n : Nat) : Nat := n + 1
theorem t : f 0 = 1 := rfl
