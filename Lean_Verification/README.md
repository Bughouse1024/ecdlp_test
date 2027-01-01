# Formal Verification of Quotient Nets and Quadratic Box Sums

This repository contains Lean 4 components for the manuscript *Elliptic Curve
Discrete Logarithms over Prime Fields via Prefix Moments and Quadratic Box Sums*.
The source manuscript is `main01_v2.tex` and is not modified by this project.

## Status

**The complete algorithm and its complexity claims are not yet proved.** The
repository verifies substantial algebraic components and keeps unfinished work
visible. There are no source proof holes. Compilation alone is not a proof of
the manuscript's main theorem.

The theorem currently named `theorem_C` proves only the weak existence statement
in `TheoremCStatement`. Its witness uses noncomputable scaled-floor
approximations and a zero `bitCost` function. Since `BoxSumAlgorithm` has no
computability or operation-count semantics, this proof does **not** verify the
manuscript's concrete algorithm or its bit complexity. A substantive algorithmic
Theorem C requires strengthening that interface first.

The current Tate development proves the formal path equations and their inverse
branches. It does not yet prove the sigma-quotient/Jacobi-triple-product
comparison or the object-level identities (9), (9a), (10), and (10a).

## End-to-end formalization map

The table separates proved components from the interfaces and cost steps still
required by the manuscript's complete algorithm.

| Stage | Closed in Lean | Still open or explicitly conditional |
|---|---|---|
| Prefix recovery | `PrefixRecovery.lean` and `PrefixAlgorithm.lean`: moment collapse, candidate recovery, executable soundness and completeness, and the exact query bound. | The moment procedure is an input. The accelerated evaluator and its bit-cost semantics are not constructed. |
| Radix and expansions | `Radix.lean`, `RadixAlgorithm.lean`, and `SignedExpansion.lean`: radix bounds, an executable linear reference search, signed and ordinary reconstruction, and expansion-length bounds. | A polynomial-time binary radix search and verified power-test and digit-extraction costs are missing. |
| Input directions and short relations | `ShortRelations.lean`: projections, expansion into short relations, the signed kernel recurrence, its terminal point identity, and coordinate bounds. | No operation-cost model is supplied. The terminal result is a point equality, not coordinate-vector equality. |
| Quotient nets | `NetQuotient.lean`: the denominator quadratic law, cross-multiplied kernel identity, EDS and division-polynomial instances, and specialization along ring homomorphisms. | Remaining geometric inputs are hypotheses, not consequences of the net relation. |
| Concrete kernels | `KernelTelescoping.lean` and `MultiplicationQuotient.lean`: signed telescoping, concrete equation (6) objects, zero-digit vanishing, and signed equation (5) assembly. | `F_vD_a(v)=F_av`, the remaining (6b) comparisons, and the concrete evaluator and its costs remain open. |
| Tate formal path | `TateSeries.lean`, `TateFormalPath.lean`, `TateCoordinates.lean`, and `TateCoordinatePath.lean`: formal solutions, coordinate paths, scaling equations, and inverse branches. | The sigma-quotient/Jacobi-triple-product comparison and complete object-level equations (9), (9a), (10), and (10a) are not proved. |
| Sign and harmonic algebra | `TateHarmonicSeries.lean`, `HarmonicAlgebra.lean`, `SignInversion.lean`, and `TateSignRecovery.lean`: stable finite cutoffs, formal inversion, sign orthogonality, and recovery for the signed truncated series. | These results do not close the sigma comparison or implement a fast moment evaluator. |
| Truncation and interpolation | `ProductTruncation.lean`, `ScalarMomentRecovery.lean`, and `BoxInterpolation.lean`: rectangle decomposition, canonical polynomial recovery, and Lagrange interpolation. | Their composition with the concrete accelerated moment computation and its primitive costs is missing. |
| Fourier, CRT, and scalar recovery | `MomentPacking.lean`, `FourierInversion.lean`, and `ExactRecovery.lean`: coefficient extraction, finite Fourier inversion, CRT uniqueness, and exact nearest-integer recovery. | The end-to-end connection to the accelerated evaluator and the required bit-operation bounds are not proved. |
| Equation (17) and asymptotics | `Equation17.lean` and `SubexponentialCost.lean`: the raw-bound-to-logarithm bridge, parameter substitution, and the eventual exponential bound. | The raw bound remains a hypothesis. LLL/HKZ/FFT costs and the actual program cost are not formalized, so unconditional `L[2/3]` remains open. |

## Verified components

### Quotient elliptic nets

`BourbakiBoxSums/NetQuotient.lean` defines
`F v = W(directionValue u v) /ₚ denominatorUnit v` in an arbitrary commutative
ring. Division is multiplication by a supplied unit inverse. The net hypothesis
is Mathlib's full four-parameter `IsEllipticNet` relator.

The module proves the denominator quadratic law and the cross-multiplied kernel
identity. It also provides normalized EDS and Weierstrass division-polynomial
instances and specializes the construction along ring homomorphisms. Remaining
geometric inputs to other modules are hypotheses, not proved consequences of
the net relation.

### Formal implicit solutions

`FormalImplicit.lean` proves existence and uniqueness of a nilpotent formal root
when the constant coefficient is nilpotent and the linear coefficient is a unit.
The proof uses compositional inverses of power series over a discrete
commutative ring.

`FormalImplicitTruncated.lean` specializes this result to the honest quotient
`F[t]/(t^(N+1))`. The constant coefficient is defined by quotient lifting. Over
a field, nilpotence is equivalent to vanishing of that coefficient, and a
nonzero constant coefficient implies unitness. Discrete evaluation and
coefficient-map evaluation are ring homomorphisms at nilpotent points.

### The Tate formal path

`TateSeries.lean`, `TateFormalPath.lean`, `TateCoordinates.lean`, and
`TateCoordinatePath.lean` contain the following proved results.

- The Tate coefficient series have the stated divisor-sum coefficients and
  initial values.
- Elimination gives a scalar equation for `q` with linear coefficient
  `1/(16*12^6)`. Under `12 ≠ 0`, the zero-constant-term components `q` and
  `l = lambda - 1` exist uniquely and satisfy both scaling equations for `A`
  and `B`. The sign ambiguity from elimination is eliminated algebraically.
- The local Tate coordinates are nested formal series: the outer variable is
  `q`, and the inner variable is `w = z - z₀`. Positive and negative indices
  share a finite divisor parametrization. No analytic convergence or global
  Laurent localization is assumed.
- Outer substitution at `C(q)` preserves the descended constant term of every
  inner coefficient. This is a theorem for every coefficient degree, not only
  an initial-value computation.
- For `xline = (1+l)^2 x_T(z₀+w,q)`, the offset `w` exists uniquely at each
  fixed precision when the nodal initial value matches and the nodal derivative
  is nonzero. `existsUnique_tatePointPath` combines this with both leading
  scaling equations.
- The scaled ordinate `(1+l)^3 y_T(z₀+w,q)` has nonzero constant term under
  `12 ≠ 0` and `z₀ ≠ 0, 1, -1`.
- The inverse-coordinate objects satisfy `x_T(z⁻¹,q) = x_T(z,q)` and
  `y_T(z⁻¹,q) = -y_T(z,q)`. These identities are proved for the full local
  formal series and remain valid after both outer and inner substitution.

### Theta and harmonic algebra

`TateHarmonicSeries.lean` defines the bilateral theta sum with Laurent
polynomial coefficients and stable finite cutoffs. It defines `J₀` by stable
finite-product coefficients, constructs its formal inverse, and proves
`T = (1-z)V` for the scaled objects. `HarmonicAlgebra.lean` proves the Laurent
pairing and quadratic exponent separation used by the later rearrangement.

These results are not a formalization of the Jacobi triple product or the sigma
quotient comparison.

### Sign inversion and scalar recovery

`SignInversion.lean` proves Boolean sign-character orthogonality.
`TateSignRecovery.lean` applies it to the actual signed truncated series in
equation (8), using explicit inverse elements.

`ScalarMomentRecovery.lean` recovers the canonical polynomial representative
from a truncated class and separates its low and high degree ranges.
`BoxInterpolation.lean` proves Lagrange recovery at sufficiently many good
points. `ProductTruncation.lean` verifies the disjoint rectangle decomposition
in (10b) and its rearrangement in the truncated power-series ring.

### Prefix recovery and exact finite arithmetic

`PrefixRecovery.lean` proves the arithmetic content of Lemma 1: moment collapse
on a unique-solution prefix, the order-gap argument, candidate recovery, and the
logarithmic prefix bound.

`PrefixAlgorithm.lean` turns that argument into the executable programs
`prefixDoublingLoop`, `recoverFromMoments`, and `recoverDiscreteLog`. Each run
records its exact number of moment queries. Theorems prove that every returned
integer passes the independent group-equation check, that the least nonnegative
logarithm is returned on solvable inputs (including the zero case), and that at
most `Nat.clog 2 r` moment queries are used. The exact moment procedure is an
explicit input; this module does not claim to implement the manuscript's
accelerated moment procedure or its bit-cost bound.

### Signed expansion and ordinary prefix boxes

`SignedExpansion.lean` implements the two digit expansions in Section 5. For a
state `x`, the signed recurrence uses `c = x mod L`; a positive even `c` gives
digit `c-L` and next state `x/L+1`, while every other remainder gives digit `c`
and next state `x/L`. The fuel-bounded executable program returns integer digits
least significant first.

The module proves the one-step identity, strict decrease at every positive state,
reconstruction by `signedValue`, oddness of every nonzero digit when `L` is odd,
and `|a| < L` for every returned digit. It also proves that `r < L^m` implies an
expansion length of at most `m+1`, including the possible extra carry digit.
The executable test checks the manuscript example `signedExpansion 3 23 =
[-1,-1,0,1]` and its reconstruction.

For ordinary prefixes, `ordinaryDigits L n i = n/L^i mod L`. The first `m`
digits reconstruct `n` modulo `L^m`, and hence reconstruct `n` exactly when
`n < L^m`. `exists_mem_initialBoxes_ordinaryDigits` directly instantiates the
existing box-cover theorem for every `n < u ≤ L^m`. Together with
`initialBoxes_pairwise`, `sum_boxIndicators`, and `sum_initialBoxes`, this gives
the exact partition and sum-splitting interface used by the prefix computation.
These theorems do not assign bit costs to digit extraction or implement the
later accelerated moment evaluator.

### Input directions and short relations

`ShortRelations.lean` defines signed coordinate representatives by the sole
requirement `proj (iota R) = R`; it does not assume that `iota` preserves
addition or negation. The executable short relation is
`iota (L • R) - L • iota R`, and its projection is proved to be zero.

The explicit input direction `v_j` projects to `[L^j]([n]P-Q)`, with `n` given by
`DigitBox.value`. `directionDelta_eq_shortRelations` proves the entrywise
expansion of `v_(j+1)-Lv_j` into adjacent-pair short relations. The signed
recurrence `w_0=e`, `w_(j+1)=w_j+a_jv_j` is also executable. Its finite-sum
formula and the signed expansion prove `W_d=P` from `[r]T₀=0`; this is only a
point equality, not an assertion that the coordinate vectors agree.

For representatives with coordinates in `{-1,0,1}`, the module proves the
coordinatewise bounds `|λ|≤L+1`, `|v_j|≤mL+1`, and `|w_j|≤1+dLV`. The last bound
uses the sharper induction estimate `1+jLV`. Concrete tests use a deliberately
nonlinear representative map to check that these identities do not depend on
representative linearity. No group-operation or coordinate-table bit-cost model
is asserted here.

### Concrete multiplication quotients and signed kernels

`MultiplicationQuotient.lean` defines the actual ring objects
`\mathcal X_v=x₁F_v²-F_{v+e}F_{v-e}` and
`\mathcal D_a(v)=∑ℓ ([x^ℓ]preΨ_a) \mathcal X_v^ℓ F_v^(a²-1-2ℓ)` from equation
(6). It uses Mathlib's signed univariate division polynomials `E.preΨ a`, with
natural exponents computed from `a.natAbs`. Theorems prove `D₀=0`, `D₁=1`, and
`D₋ₐ=-Dₐ`.

For a standard basis direction with the explicit normalization `u_i=1`, the
module proves `\mathcal X_v=X_v` and the first cross-multiplied identity in
(6a). It does not yet prove the universal-ring identity `F_vD_a(v)=F_av` or the
remaining comparisons in (6b).

`KernelData.a` and its `D` index are now signed integers, so the telescope
interface accepts the manuscript's negative digits. `ManuscriptKernelInput`
assembles equation (5) with concrete `\mathcal X`, `\mathcal D`, and translation
factors `γ_jD_L(v_j)`. Zero-digit summands are proved to vanish. The constructor
`withSignedExpansion` takes both `d` and `a_j` from `signedExpansion`; its length
bound is inherited from Section 5, and `withSignedExpansion_digitIndex` proves
that the digit sum equals `r` in every commutative ring. These constructions do
not themselves supply the remaining universal-ring identities or a bit-cost
bound.

### Subexponential parameter calculation

`SubexponentialCost.lean` formalizes the final asymptotic step of the pure-LLL
route. For `m = max 30 ⌈b^(1/3)⌉` and `B_* = b + m + 2`, it proves
`m² = O(b^(2/3))`, `b/m = O(b^(2/3))`, and
`m log₂(B_*) = o(b^(2/3))`. Their combination in `lllLogCost_isBigO` is the
parameter substitution following equation (17).

For a natural-valued cost function whose logarithm is eventually dominated by
that model, `exists_exp_twoThirds_bound` proves an eventual bound
`T b ≤ 2^(C b^(2/3))`. This is a genuine asymptotic theorem about an arbitrary
actual cost function. `Equation17LogBound` states the logarithmic form of
equation (17), and `exists_exp_twoThirds_of_equation17LogBound` derives the
exponential conclusion directly from it. The module does not prove equation
(17), supply the LLL/FFT or box-sum implementations, or establish the required
bound for the manuscript's concrete cost function.

`Equation17.lean` strengthens the input side of that calculation.
`RawEquation17Bound` is the natural-number power-product bound
`T ≤ 2^(K m²) L^12 (b+m+2)^(K m)`. The theorem
`equation17LogBound_of_raw` takes logarithms without discarding positivity
conditions, and `exists_exp_twoThirds_of_rawEquation17Bound` derives the final
exponential bound. The raw bound remains an explicit hypothesis; this module
does not derive it from an implementation.

`Radix.lean` defines the least odd `L` with `r < L^m` and proves
`L ≤ 2⌈r^(1/m)⌉+3`. If `log₂ r ≤ b+c`, it proves
`log₂ L ≤ (3+c)(1+b/m)`. Under `r < 2p` and `b = ⌈log₂ p⌉`, the constant is
`4`. `RadixAlgorithm.lean` also gives an executable first-hit search on
`L = 2k+1`, proves its soundness, minimality, and equality with the `Nat.find`
definition, and bounds its tests by `r+1`. This linear search is a correctness
reference, not the polynomial-time binary search required by the final cost
proof. The bit cost of each power test is not asserted.

The repository also retains verified modules for:

- zeroth and first moments, candidate checking, and group offset recovery
  (`PrefixRecovery.lean`);
- abstract kernel telescoping with explicit geometric hypotheses
  (`KernelTelescoping.lean`);
- moment packing and unique coefficient extraction (`MomentPacking.lean`);
- exact finite Fourier inversion (`FourierInversion.lean`);
- CRT uniqueness and exact nearest-integer recovery (`ExactRecovery.lean`);
- digit boxes, disjoint coverage, and lifted degree bounds (`DigitBoxes.lean`).

## Explicit remaining gaps

The present source does not yet prove:

1. the sigma-quotient/Jacobi-triple-product equivalence needed by equation (9);
2. the complete object-level equations (9), (9a), (10), and (10a);
3. the universal-ring identity `F_vD_a(v)=F_av` and the remaining comparisons
   in (6b);
4. the concrete accelerated moment procedure and the final connection from
   those identities through moment packing and Fourier/CRT to the verified
   prefix algorithm;
5. a comprehensive bit-operation model, the manuscript's actual algorithmic
   Theorem C, the Appendix B estimates, the LLL/HKZ/FFT costs, and equation (17)
   for the concrete algorithm;
6. a polynomial-time binary search for the radix and verified bit costs for its
   power tests (the executable linear reference search is not sufficient).

The subsequent cube-root parameter calculation is proved, but its prerequisite
cost bound is not. Consequently the manuscript's unconditional `L[2/3]`
proposition remains open in this repository. Conditional interfaces and finite
algebraic identities are not presented as proofs of these missing steps.

## Reproducibility

The directory containing `lakefile.toml` is the repository root. Its contents,
including `.github/workflows/lean.yml`, can be uploaded directly to GitHub. No
`.lake` directory or other generated build artifacts are required.

The fixed environment is:

- Lean `v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`;
- Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`;
- all transitive dependencies pinned by `lake-manifest.json`.

Do not run `lake update`. With the matching toolchain installed, run:

```bash
lake exe cache get
bash scripts/verify.sh
```

For a build without the audit, run `lake build`. To inspect axiom dependencies
alone, run:

```bash
lake env lean BourbakiBoxSums/Audit.lean
```

`scripts/verify.sh` first deletes all eight generated logs so that a failed run
cannot leave a previous successful audit in their place. It then performs a full
build, executes the concrete algorithm smoke tests in
`tests/PrefixAlgorithm.lean`, `tests/RadixAlgorithm.lean`,
`tests/SignedExpansion.lean`, `tests/ShortRelations.lean`, and
`tests/MultiplicationQuotient.lean`, prints axiom dependencies, and scans
Lean code after removing comments and strings. It rejects every `sorry`, `admit`,
`native_decide`, and custom `axiom` declaration. No audited theorem, including
`theorem_C` and the executable discrete-logarithm correctness theorems, may report
`sorryAx`. This audit checks proof integrity only; it does not repair the weak
algorithmic interface documented above.

Logs are written to:

- `verification/build.log`;
- `verification/prefix-algorithm-test.log`;
- `verification/radix-algorithm-test.log`;
- `verification/signed-expansion-test.log`;
- `verification/short-relations-test.log`;
- `verification/multiplication-quotient-test.log`;
- `verification/axioms.log`;
- `verification/source-audit.log`.

## GitHub CI

`.github/workflows/lean.yml` runs on pushes, pull requests, and manual dispatch.
It installs the pinned toolchain, fetches the Mathlib cache, and executes the
same `scripts/verify.sh` command.
