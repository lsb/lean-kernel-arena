/-- An ordinary structure: its first parameter occurs negatively in its field,
the second one positively. -/
structure Fn (α β : Type) : Type where
  f : α → β

/-- Nested through the positive parameter of `Fn`: a valid nested inductive. -/
inductive Good : Type where
  | leaf : Good
  | mk : Fn Bool Good → Good

/-- The child of a node at `true`, computed with the recursor. -/
noncomputable def child (g : Good) : Good :=
  Good.rec (motive_1 := fun _ => Good) (motive_2 := fun _ => Bool → Good)
    Good.leaf (fun _ ih => ih true) (fun f _ => f) g

theorem child_mk (g : Good) : child (Good.mk ⟨fun _ => g⟩) = g := rfl
