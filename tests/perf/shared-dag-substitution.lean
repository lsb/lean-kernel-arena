/-
Three theorems over a term `T[x]` that is a perfect binary tree of `f`
applications of depth 40 (2^40 leaves `x`), represented as a DAG of 41 shared
nodes:

    shared_beta : ∀ α f a, (fun x => T[x]) a = T[a]
    shared_zeta : ∀ α f a, (let x := a; T[x]) = T[a]
    shared_lift : ∀ α f a, (fun x => fun y => f y x) T[a] = fun y => f y T[a]

each proved by `Eq.refl` of the right side. Built with `MetaM`, whose
`instantiate`/`abstract` preserve the sharing, and added with `addDecl`.
-/
import Lean
open Lean Meta

set_option maxHeartbeats 0

/-- `f t t` where `t` is the tree of depth `d - 1`: a tree with `2^d` leaves,
but only `d + 1` distinct subterms, each built once and shared. -/
def mkTree (f leaf : Expr) : Nat → Expr
  | 0 => leaf
  | d + 1 => let t := mkTree f leaf d; mkApp2 f t t

def depth : Nat := 40

/-- Adds `∀ (α : Type) (f : α → α → α) (a : α), lhs = rhs := fun α f a => Eq.refl rhs`. -/
def addSharedThm (name : Name) (mk : Expr → Expr → Expr → MetaM (Expr × Expr)) : MetaM Unit := do
  let (ty, val) ← withLocalDeclD `α (mkSort 1) fun α => do
    withLocalDeclD `f (← mkArrow α (← mkArrow α α)) fun f => do
    withLocalDeclD `a α fun a => do
      let (lhs, rhs) ← mk α f a
      let β ← inferType rhs
      let ty ← mkForallFVars #[α, f, a] (mkApp3 (mkConst ``Eq [1]) β lhs rhs)
      let val ← mkLambdaFVars #[α, f, a] (mkApp2 (mkConst ``Eq.refl [1]) β rhs)
      return (ty, val)
  addDecl (.thmDecl { name, levelParams := [], type := ty, value := val })

-- (fun x => T[x]) a = T[a]
run_meta addSharedThm `shared_beta fun α f a => do
  let lam ← withLocalDeclD `x α fun x => mkLambdaFVars #[x] (mkTree f x depth)
  return (mkApp lam a, mkTree f a depth)

-- (let x := a; T[x]) = T[a]
run_meta addSharedThm `shared_zeta fun α f a => do
  let e ← withLetDecl `x α a fun x => mkLetFVars #[x] (mkTree f x depth)
  return (e, mkTree f a depth)

-- (fun x => fun y => f y x) T[a] = fun y => f y T[a]
run_meta addSharedThm `shared_lift fun α f a => do
  let t := mkTree f a depth
  let lam ← withLocalDeclD `x α fun x => do
    let inner ← withLocalDeclD `y α fun y => mkLambdaFVars #[y] (mkApp2 f y x)
    mkLambdaFVars #[x] inner
  let rhs ← withLocalDeclD `y α fun y => mkLambdaFVars #[y] (mkApp2 f y t)
  return (mkApp lam t, rhs)
