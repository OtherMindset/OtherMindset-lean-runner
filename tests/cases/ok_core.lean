theorem and_swap' (p q : Prop) : p ∧ q → q ∧ p := fun ⟨a, b⟩ => ⟨b, a⟩
theorem em' (p : Prop) : p ∨ ¬p := Classical.em p
private theorem helper : 2 + 2 = 4 := rfl
theorem four : 2 + 2 = 4 := helper
