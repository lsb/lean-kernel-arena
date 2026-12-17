inductive N where
  | zero : N
  | succ : N → N

mutual
def isEven : N → Bool
  | .zero => true
  | .succ n => isOdd n
def isOdd : N → Bool
  | .zero => false
  | .succ n => isEven n
end

theorem isEven_two : isEven (.succ (.succ .zero)) = true := rfl
