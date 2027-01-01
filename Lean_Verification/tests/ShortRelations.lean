import BourbakiBoxSums.ShortRelations

open BourbakiBoxSums

/-- The second coordinate is deliberately nonlinear; projection uses only the first. -/
def testCoordinates : PointCoordinates ℤ Bool where
  iota n b := if b then n * n else n
  proj :=
    { toFun := fun v => v false
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  proj_iota _ := rfl

def testDigits : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | _ => 0

#eval testCoordinates.shortRelation 3 2 false
#eval testCoordinates.shortRelation 3 2 true
#eval testCoordinates.proj (testCoordinates.shortRelation 3 2)
#eval testCoordinates.inputDirection 3 2 1 2 0 testDigits false
#eval testCoordinates.inputDirection 3 2 1 2 0 testDigits true

#guard testCoordinates.shortRelation 3 2 false = 0
#guard testCoordinates.shortRelation 3 2 true = 24
#guard testCoordinates.proj (testCoordinates.shortRelation 3 2) = 0
#guard testCoordinates.inputDirection 3 2 1 2 0 testDigits false = 3
#guard testCoordinates.inputDirection 3 2 1 2 0 testDigits true = 7
#guard PointCoordinates.translatedPoint 3 (1 : ℤ) (2 : ℤ) 0
  (DigitBox.value (j := 2) 3 testDigits) = 3
