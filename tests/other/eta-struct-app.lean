-- Structure eta on a neutral term that is an application (`f n`) rather than a
-- variable: both sides of the comparison are then applications.

inductive Q | a | b
structure Pair where
  fst : Q
  snd : Q

theorem eta_app (f : Q → Pair) (n : Q) : Pair.mk (f n).fst (f n).snd = f n := rfl
