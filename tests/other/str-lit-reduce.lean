-- Computing with string literals in the kernel.  A string literal is
-- atomic, so to reduce a function applied to one, a checker must expand it
-- to `String.ofList [Char.ofNat …, …]` and then evaluate the UTF-8
-- encoding in `String.ofList` by ordinary reduction, through the
-- proof-carrying `String.ofByteArray` structure and its projections.
--
-- Every statement mentions `String.ofList`: the official `leanchecker`
-- replays a declaration after the constants it references, and the
-- expansion of a literal is not a reference.

/--
A primitive projection out of a literal (2- and 3-byte characters), against
a different six-byte string: no syntactic shortcut applies.
-/
theorem strLitBytes :
    "aé€".toByteArray.size = (String.ofList ['a', 'b', 'c', 'd', 'e', 'f']).toByteArray.size :=
  rfl

/-- Appending two literals, compared with a string built from characters. -/
theorem strLitAppend : "ab" ++ "é" = String.ofList ['a', 'b', 'é'] := rfl

/-- Pushing a character onto a literal. -/
theorem strLitPush : "ab".push '€' = String.ofList ['a', 'b', '€'] := rfl
