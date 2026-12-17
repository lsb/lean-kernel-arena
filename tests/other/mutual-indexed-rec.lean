-- A mutual, universe-polymorphic, indexed pair of inductive families, and
-- reductions of both of the block's recursors on concrete data.
-- Indices are written with `Nat.succ`/`Nat.add` (not `+`) to keep the export
-- small.

universe u

mutual
/-- A tree of `α`s, indexed by its number of leaves. -/
inductive Tree (α : Type u) : Nat → Type u
  | leaf : α → Tree α (Nat.succ Nat.zero)
  | node : {n : Nat} → Forest α n → Tree α n
/-- A list of trees, indexed by its total number of leaves. -/
inductive Forest (α : Type u) : Nat → Type u
  | nil : Forest α Nat.zero
  | cons : {m n : Nat} → Tree α m → Forest α n → Forest α (Nat.add m n)
end

/-- Sum of the leaves of a tree, via `Tree.rec` (two motives, both indexed). -/
noncomputable def Tree.sum {n : Nat} (t : Tree Nat n) : Nat :=
  @Tree.rec Nat (fun _ _ => Nat) (fun _ _ => Nat)
    (fun a => a) (fun _ ih => ih) Nat.zero (fun _ _ ihT ihF => Nat.add ihT ihF) n t

/-- Number of trees directly in a forest, via `Forest.rec`. -/
noncomputable def Forest.width {n : Nat} (f : Forest Nat n) : Nat :=
  @Forest.rec Nat (fun _ _ => Nat) (fun _ _ => Nat)
    (fun _ => Nat.zero) (fun _ _ => Nat.zero) Nat.zero
    (fun _ _ _ ihF => Nat.succ ihF) n f

/-- Recursor into a type family that depends on the index. -/
noncomputable def Tree.leaves {n : Nat} (t : Tree Nat n) : Fin (Nat.succ n) :=
  @Tree.rec Nat (fun n _ => Fin (Nat.succ n)) (fun n _ => Fin (Nat.succ n))
    (fun _ => Fin.last 1) (fun _ ih => ih) (Fin.last 0)
    (fun {m n} _ _ _ _ => Fin.last (Nat.add m n)) n t

def example1 : Tree Nat 3 :=
  .node (.cons (.leaf 3) (.cons (.node (.cons (.leaf 4) (.cons (.leaf 5) .nil))) .nil))

theorem mutualTreeRec : example1.sum = 12 := rfl

theorem mutualForestRec :
    (Forest.cons (.leaf 1) (.cons (.leaf 2) (.cons (.leaf 3) .nil))).width = 3 := rfl

theorem mutualDepMotive : example1.leaves = Fin.last 3 := rfl
