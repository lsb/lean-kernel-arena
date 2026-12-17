def Family (α : Type) : Type := Bool → α

/-- the field's type is a function type only after unfolding `Family` -/
inductive BinTree : Type
  | leaf : BinTree
  | node (children : Family BinTree) : BinTree

noncomputable def BinTree.left (t : BinTree) : Bool :=
  BinTree.rec (motive := fun _ => Bool) true (fun _ ih => ih false) t

theorem BinTree.left_node : (BinTree.node fun _ => .leaf).left = true := rfl
