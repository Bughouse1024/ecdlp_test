import BourbakiBoxSums.PrefixAlgorithm

/-!
# Executable smoke test for the prefix-doubling program

The test kernel is nonzero exactly at `5`.  The exact finite moment procedure is
intentionally direct: this test checks execution of the prefix algorithm, not
the accelerated moment evaluator or its complexity.
-/

namespace BourbakiBoxSums.PrefixAlgorithmTest

open BourbakiBoxSums

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def testKernel : ℕ → ZMod 7 := fun n => if n = 5 then 1 else 0

def testMoments : ℕ → ZMod 7 × ZMod 7 :=
  fun u => (zerothMoment testKernel u, firstMoment testKernel u)

def testRun : PrefixRun :=
  recoverFromMoments testMoments (fun n => n = 5) 11

#eval testRun

#guard testRun.answer == some 5

#guard testRun.queries == 3

end BourbakiBoxSums.PrefixAlgorithmTest
