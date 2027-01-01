import BourbakiBoxSums.SignedExpansion

open BourbakiBoxSums

#eval signedExpansion 3 23
#eval signedValue 3 (signedExpansion 3 23)
#eval signedExpansion 3 8

#guard signedExpansion 3 23 = [-1, -1, 0, 1]
#guard signedValue 3 (signedExpansion 3 23) = 23
#guard (signedExpansion 3 23).length = 4
#guard signedExpansion 3 8 = [-1, 0, 1]
#guard signedExpansion 3 0 = []
#guard signedExpansion 3 1 = [1]
#guard ordinaryDigits 3 23 0 = 2
#guard ordinaryDigits 3 23 1 = 1
#guard ordinaryDigits 3 23 2 = 2
#guard DigitBox.value (j := 3) 3 (ordinaryDigits 3 23) = 23
