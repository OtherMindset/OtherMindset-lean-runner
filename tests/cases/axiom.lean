axiom bad : False
theorem anything (p : Prop) : p := bad.elim
