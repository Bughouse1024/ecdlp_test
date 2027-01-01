import BourbakiBoxSums.MultiplicationQuotient

open BourbakiBoxSums
open BourbakiBoxSums.QuotientNetData

#eval netX (fun n : ℤ => n) 1 2 3
#eval standardDirection (0 : Fin 2) 0
#eval standardDirection (0 : Fin 2) 1

#guard netX (fun n : ℤ => n) 1 2 3 = 10
#guard standardDirection (0 : Fin 2) 0 = 1
#guard standardDirection (0 : Fin 2) 1 = 0
