import Feijoa.Cost.FailedTerms
open Feijoa.Syntax Feijoa.Extract
def dbl : Nat → Tm 0 0 → Tm 0 0 | 0, t => t | k + 1, t => dbl k (.pair t t)
#eval [4, 8, 12, 16].map fun k => (k, Tm.fold.steps freeVars 0 (dbl k .zero))
