-- A nested inductive whose recursive occurrences go through two different
-- containers, one of them itself nested (`List (Prod Nat (T α))`), and
-- reductions of its recursor on concrete data.

universe u

inductive T (α : Type u) : Type u
  | node : α → List (Prod Nat (T α)) → Option (T α) → T α

/--
Weighted sum: each child in the list is weighted by its `Nat` label; the
optional child counts once. `T.rec` has four motives: for `T α`,
`List (Prod Nat (T α))`, `Option (T α)` and `Prod Nat (T α)`.
-/
noncomputable def T.wsum (t : T Nat) : Nat :=
  @T.rec Nat (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) (fun _ => Nat)
    (fun a _ _ ihL ihO => Nat.add a (Nat.add ihL ihO))
    Nat.zero
    (fun _ _ ihH ihT => Nat.add ihH ihT)
    Nat.zero
    (fun _ ih => ih)
    (fun w _ ih => Nat.mul w ih)
    t

/-- An auxiliary recursor, `T.rec_1`, on the `List (Prod Nat (T α))` occurrence. -/
noncomputable def T.listCount (l : List (Prod Nat (T Nat))) : Nat :=
  @T.rec_1 Nat (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) (fun _ => Nat)
    (fun _ _ _ ihL ihO => Nat.succ (Nat.add ihL ihO))
    Nat.zero
    (fun _ _ ihH ihT => Nat.add ihH ihT)
    Nat.zero
    (fun _ ih => ih)
    (fun _ _ ih => ih)
    l

def leaf (n : Nat) : T Nat := .node n [] none

def example1 : T Nat :=
  .node 1 [(2, leaf 10), (3, .node 4 [(5, leaf 6)] (some (leaf 7)))] (some (leaf 100))

-- 1 + (2*10 + 3*(4 + 5*6 + 7)) + 100 = 244
theorem nestedRec : example1.wsum = 244 := rfl

-- counts every node reachable from the list: `leaf 10`, then `node 4 …` with
-- `leaf 6` (in its list) and `leaf 7` (in its option)
theorem nestedAuxRec : T.listCount [(2, leaf 10), (3, .node 4 [(5, leaf 6)] (some (leaf 7)))] = 4 := rfl
