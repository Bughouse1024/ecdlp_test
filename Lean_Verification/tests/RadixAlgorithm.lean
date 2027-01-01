import BourbakiBoxSums.RadixAlgorithm

open BourbakiBoxSums

#eval executableRadix 23 2
#eval oddRadixTests 23 2
#eval executableRadix 25 2
#eval oddRadixTests 25 2

#guard executableRadix 23 2 = 5
#guard oddRadixTests 23 2 = 3
#guard executableRadix 25 2 = 7
#guard oddRadixTests 25 2 = 4
#guard executableRadix 0 2 = 1
#guard oddRadixTests 0 2 = 1
#guard executableRadix 23 0 = 1
#guard oddRadixTests 23 0 = 0
