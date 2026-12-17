module
import all Lean.Environment
public import Lean

public section
open Lean Elab Command
set_option Elab.async false

-- A valid mutual block, in which `A : Type`.
namespace Ok
mutual
inductive B : Type where
  | b1 : B
  | b2 : B
inductive A : Type where
  | mk : B → A
end
end Ok

-- Copy the block without the `Ok` prefix, bypassing the kernel, and with `A : Prop`.
run_cmd do
  let strip : Name → Name := fun n => n.replacePrefix `Ok .anonymous
  let stripE : Expr → Expr := fun e => e.replace fun
    | .const n us => some (.const (strip n) us)
    | _ => none
  let env ← getEnv
  for n in [``Ok.B, ``Ok.A, ``Ok.B.b1, ``Ok.B.b2, ``Ok.A.mk, ``Ok.B.rec, ``Ok.A.rec] do
    let some ci := env.find? n | throwError "missing {n}"
    let ci' : ConstantInfo := match ci with
      | .inductInfo v => .inductInfo { v with
          name := strip v.name, all := v.all.map strip, ctors := v.ctors.map strip,
          type := if v.name == ``Ok.A then .sort 0 else stripE v.type }
      | .ctorInfo v => .ctorInfo { v with name := strip v.name, induct := strip v.induct, type := stripE v.type }
      | .recInfo v =>
        let rules := v.rules.map fun r => RecursorRule.mk (strip r.ctor) r.nfields (stripE r.rhs)
        .recInfo { v with name := strip v.name, all := v.all.map strip, type := stripE v.type, rules := rules }
      | ci => ci
    modifyEnv fun env => env.lakeAdd ci'

#check @A.rec
#print A

/-- Recover the `B` stored in a proof of `A`: this needs large elimination. -/
noncomputable def get (a : A) : B :=
  A.rec (motive_1 := fun _ => B) (motive_2 := fun _ => B) B.b1 B.b2 (fun b _ => b) a

def IsB1 (b : B) : Prop :=
  B.rec (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop) True False (fun _ _ => True) b

theorem isB1 : IsB1 (get (A.mk B.b1)) := True.intro

/-- `A.mk B.b1` and `A.mk B.b2` are proofs of the proposition `A`, hence equal. -/
theorem isB1' : IsB1 (get (A.mk B.b2)) := isB1

theorem boom : False := isB1'
