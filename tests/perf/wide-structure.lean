/-
A structure with `width` fields, and one iota reduction of its recursor:

    structure W : Type where
      mk :: (x0 x1 … x3999 : Nat)

    theorem wide_last :
        W.rec (motive := fun _ => Nat) (fun x0 … x3999 => x3999) (W.mk 0 1 … 3999) = 3999 :=
      Eq.refl 3999

Both are added with `addDecl` directly, so the export contains only `W`, its
constructor and recursor, and the theorem, and none of the auxiliary
definitions the `structure` command would generate.
-/
import Lean
open Lean Meta

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def width : Nat := 4000

def fieldName (i : Nat) : Name := .mkSimple s!"x{i}"

run_meta do
  let nat := mkConst ``Nat
  let w := mkConst `W
  let ctorTy := (List.range width).foldr (fun i b => .forallE (fieldName i) nat b .default) w
  addDecl (.inductDecl [] 0
    [{ name := `W, type := mkSort 1, ctors := [{ name := `W.mk, type := ctorTy }] }] false)

run_meta do
  let nat := mkConst ``Nat
  let w := mkConst `W
  let k := width - 1
  let minor := (List.range width).foldr (fun i b => .lam (fieldName i) nat b .default)
    (.bvar (width - 1 - k))
  let mk := mkAppN (mkConst `W.mk) ((List.range width).toArray.map mkNatLit)
  let motive := Expr.lam `w w nat .default
  let lhs := mkApp3 (mkConst `W.rec [1]) motive minor mk
  let ty := mkApp3 (mkConst ``Eq [1]) nat lhs (mkNatLit k)
  let val := mkApp2 (mkConst ``Eq.refl [1]) nat (mkNatLit k)
  addDecl (.thmDecl { name := `wide_last, levelParams := [], type := ty, value := val })
