/-
`Nat.gcd (3^4000000 - 1) (3^3000000 - 1) = 3^1000000 - 1`, by `Eq.refl`.

The arguments have 6.3 and 4.8 million bits. The equation is an instance of
`gcd (b^m - 1) (b^n - 1) = b^(gcd m n) - 1`. Built with `addDecl` from explicit
`Nat.pow`, `Nat.sub` and `Nat.gcd` applications so that the elaborator does
not get in the way.
-/
import Lean
open Lean Meta

def lit (n : Nat) : Expr := mkNatLit n
def pow (b e : Expr) : Expr := mkApp2 (mkConst ``Nat.pow) b e
def bin (f : Name) (a b : Expr) : Expr := mkApp2 (mkConst f) a b
def mersenne3 (e : Nat) : Expr := bin ``Nat.sub (pow (lit 3) (lit e)) (lit 1)

run_meta do
  let nat := mkConst ``Nat
  let lhs := bin ``Nat.gcd (mersenne3 4000000) (mersenne3 3000000)
  let rhs := mersenne3 1000000
  let ty := mkApp3 (mkConst ``Eq [1]) nat lhs rhs
  let value := mkApp2 (mkConst ``Eq.refl [1]) nat rhs
  addDecl (.thmDecl { name := `big_nat_gcd, levelParams := [], type := ty, value := value })
