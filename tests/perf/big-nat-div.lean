/-
`(3^4000000 / 2^3000000) % 1000000007 = 772141441`, by `Eq.refl`.

The dividend has 6.3 million bits and the divisor 3 million bits, so the
quotient has 3.3 million bits. Built with `addDecl` from explicit `Nat.pow`,
`Nat.div` and `Nat.mod` applications so that the elaborator does not get in
the way.
-/
import Lean
open Lean Meta

def lit (n : Nat) : Expr := mkNatLit n
def pow (b e : Expr) : Expr := mkApp2 (mkConst ``Nat.pow) b e
def bin (f : Name) (a b : Expr) : Expr := mkApp2 (mkConst f) a b

run_meta do
  let nat := mkConst ``Nat
  let lhs := bin ``Nat.mod (bin ``Nat.div (pow (lit 3) (lit 4000000)) (pow (lit 2) (lit 3000000))) (lit 1000000007)
  let rhs := lit 772141441
  let ty := mkApp3 (mkConst ``Eq [1]) nat lhs rhs
  let value := mkApp2 (mkConst ``Eq.refl [1]) nat rhs
  addDecl (.thmDecl { name := `big_nat_div, levelParams := [], type := ty, value := value })
