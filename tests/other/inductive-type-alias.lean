def Predicate (α : Type) : Type := α → Prop

/-- the type ends in a sort, after its index, only after unfolding `Predicate` -/
inductive IsTrue : Predicate Bool
  | intro : IsTrue true

theorem isTrue_imp (b : Bool) (h : IsTrue b) : b = true :=
  IsTrue.rec (motive := fun b _ => b = true) rfl h
