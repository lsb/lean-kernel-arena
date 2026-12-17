-- The type of the field `α` reduces to a sort but is not one syntactically, and
-- the next field uses `α` as a type.

set_option genSizeOf false

def Id1 (α : Type 1) : Type 1 := α

inductive Dyn : Type 1
  | mk (α : Id1 Type) (a : α) : Dyn
