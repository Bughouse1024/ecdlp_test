import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# Existing Mathlib interface for Poisson summation

Theorem C needs substantially more than this one-dimensional theorem, but the
following checked declaration is the intended library entry point rather than
a new unproved Poisson axiom.
-/

#check SchwartzMap.tsum_eq_tsum_fourier
#check Real.tsum_eq_tsum_fourier
#check Real.tsum_eq_tsum_fourier_of_rpow_decay
