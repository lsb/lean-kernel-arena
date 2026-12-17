/-
Two definitions `fun X => X : Sort l → Sort r` with 2n universe parameters
`u0 … u{n-1}, v0 … v{n-1}` (n = 1000), where `l` and `r` are equivalent level
expressions written differently:

    lvl_imax : l = max over i of  imax (max uᵢ uᵢ₊₁) (max vᵢ vᵢ₊₁)
               r = the same with each inner `max` flipped and the outer list reversed
    lvl_succ : l = max over i of  imax uᵢ (vᵢ+1), uᵢ, (max uᵢ vᵢ)+1
               r = max over i (reversed) of  max (vᵢ+1) (uᵢ+1)

Built with `addDecl` so that the elaborator does not touch the levels.
-/
import Lean
open Lean Meta

def maxN : List Level → Level
  | [] => .zero
  | [l] => l
  | l :: ls => mkLevelMax l (maxN ls)

def n : Nat := 1000
def us : List Level := (List.range n).map fun i => .param (.mkSimple s!"u{i}")
def vs : List Level := (List.range n).map fun i => .param (.mkSimple s!"v{i}")
def params : List Name := (List.range n).map (fun i => Name.mkSimple s!"u{i}") ++ (List.range n).map (fun i => Name.mkSimple s!"v{i}")

/-- `fun X : Sort l => X : Sort l → Sort r` -/
def addLvl (name : Name) (l r : Level) : MetaM Unit := do
  let ty := Expr.forallE `X (.sort l) (.sort r) .default
  let val := Expr.lam `X (.sort l) (.bvar 0) .default
  addDecl (.defnDecl { name := name, levelParams := params, type := ty, value := val, hints := .abbrev, safety := .safe })

-- imax (max uᵢ uᵢ₊₁) (max vᵢ vᵢ₊₁), maxed over i, against the same with every `max` flipped and the outer list reversed
run_meta do
  let idx := List.range n
  let term (flip : Bool) (i : Nat) : Level :=
    let j := (i + 1) % n
    let a := if flip then mkLevelMax (us[j]!) (us[i]!) else mkLevelMax (us[i]!) (us[j]!)
    let b := if flip then mkLevelMax (vs[j]!) (vs[i]!) else mkLevelMax (vs[i]!) (vs[j]!)
    mkLevelIMax a b
  addLvl `lvl_imax (maxN (idx.map (term false))) (maxN (idx.reverse.map (term true)))

-- per i: imax uᵢ (vᵢ+1), uᵢ and (max uᵢ vᵢ)+1, against max (vᵢ+1) (uᵢ+1), outer list reversed
run_meta do
  let idx := List.range n
  let lhs := maxN (idx.flatMap fun i =>
    [mkLevelIMax (us[i]!) (mkLevelSucc (vs[i]!)), us[i]!, mkLevelSucc (mkLevelMax (us[i]!) (vs[i]!))])
  let rhs := maxN (idx.reverse.map fun i => mkLevelMax (mkLevelSucc (vs[i]!)) (mkLevelSucc (us[i]!)))
  addLvl `lvl_succ lhs rhs
