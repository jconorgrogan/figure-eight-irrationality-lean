# Lean 4.37.1 Formalization · Core Proof Pillars for $\mu(L(2, \chi_{-3})) < 10.19997$

This Lean 4.37.1 project proves a **conditional** irrationality-measure bound for the conductor-three Dirichlet $L$-value $L(2, \chi_{-3})$. No theorem here asserts the existence of the analytic matrix-pencil construction. The main results are `L3.exact_ratio` and `L3.conditional_record` in [L2Chi3.lean](L2Chi3.lean).

The project uses Lean 4.37.1 and `Std` only (no Mathlib dependency, no network access, and no external solver).

## Reproduce offline

With Lean `v4.37.1` installed (pinned in [lean-toolchain](lean-toolchain)), run these commands from this directory:

```sh
lean --version
lake build
lake env lean AxiomAudit.lean
```

The default build includes the theorem audit. The exhaustive 65,537-entry log-table module (`LogTable.lean`) takes ~2–3 minutes on a clean build. Python is unnecessary for building; after adding a named theorem, `python3 audit.py` regenerates [AxiomAudit.lean](AxiomAudit.lean) and [THEOREMS.md](THEOREMS.md).

[Theorem names and line counts](THEOREMS.md) · [Recorded axiom output](axioms.txt)

The nine Lean files total 2,170 lines. All 108 named theorems pass kernel checking: 46 depend on no axioms, 1 (`L3.chart_infinity`) uses only `propext`, and 61 use only `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, custom axioms, or `native_decide` occur anywhere in the Lean sources.

## Checked results

* **ArithmeticBound (`ArithmeticBound.lean`).** The exact homogeneous shear formulas in the companion paper ([`../paper/PAPER_L2CHI3_RECORD.md`](../paper/PAPER_L2CHI3_RECORD.md)) agree with all seven affine pieces for the 28-row design at every rational point represented by an integer numerator and positive denominator. The rational trapezoid sum is `5953/4`. The integer budget retaining `H+1` differs by between zero and two. There are index, digit, extraction, pairing, omission, partition, and pole-count lemmas. The distinct-index loss is proved given the ordered rank bounds. The function `m(34N−m)` has maximum `289N²` at `17N`. The rational upper approximant for `2 atanh(1/2)` at 13 terms dominates every partial sum and is strictly below `1.098613`. The final rational inequality (`< 10.19997`) is exact.
* **Coefficients and ChebotarevWitness83 (`Coefficients.lean`, `ChebotarevWitness83.lean`).** The input lists match the three degree-26 mod-83 witness polynomials in [`../verify/witness.expected`](../verify/witness.expected) in ascending order (constant terms `4, 38, 20`; leading residues `79, 77, 80`). Arithmetic uses explicit coefficient convolution, differentiation, padding, and Horner evaluation modulo 83. The product `G` has degree 78 (leading residue 11). Lean checks both supplied Bézout combinations (`A*G + B*G' = 1` and `C*G + D*(Y^83 - Y) = 1`) coefficient by coefficient against the constant polynomial 1 and tests every residue in `Fin 83` for each factor and their product. These are direct unit-ideal certificates for the two gcd claims. Lean also proves the residue-field laws used here for 83 (`PrimeLaws 83`). For general primes, the two-chart proof uses divisibility and homogenization of an integer pencil, with residue-field laws as hypotheses, excluding every rational root including denominators divisible by `p`.
* **LogTable and EnergyCertificate (`LogTable.lean`, `EnergyCertificate.lean`).** All 65,537 entries (`0 ≤ i ≤ 65536`) of the exact integer `init()` loop from [`../verify/energy.hpp`](../verify/energy.hpp) are checked in the kernel. With `y = 2T+i`, `z = i/y`, and `M` the product of the odd integers through 39, the common denominator is `M y^41`. Each check brackets the scaled 20-term series and its upper enclosure with extra tail `3z^41` between `tb[i]` and `tb[i]+14`. The proof derives the enclosure for every partial sum by monotonicity and a decreasing upper bound. The ordered-field statement uses a least-upper-bound hypothesis (`SupCut`) for the series. `EnergyCertificate.lean` also proves outer-sheet cancellation, the equal-mass and three-measure inequalities from polarization and conditional negativity, the coefficient exponent identity, and the exact conversion of the stated energy thresholds to `2198.87046848` and `154.224`.
* **Trial28 (`Trial28.lean`).** All 2,037 triples from [`../verify/trial28.txt`](../verify/trial28.txt) are included verbatim. The three sizes (`729, 729, 579`), positivity and bounds on weights and radii, unit total masses (`10^8`), and a `V`–`S` circle gap of at least `8076` in units of `10⁻⁸` are kernel-verified. The octagon theorem checks the half-plane tests for strict convexity/orientation, `Im z ≥ 0.4`, and the endpoints of the segment containing `z_* = (1 + i√3)/2`, together with the bounding squares `866^2 < 750000 < 867^2`.
* **MeasureTheorem (`MeasureTheorem.lean`).** The argument is generic over a linearly ordered field with explicit elementary exponential and logarithm laws (`Analysis`). The scale condition (`Scales`) is unboundedness on every tail and eventual `p(k+1)/p(k) ≤ v/u` for every `0 < u < v`. The proof supplies the relative window, slack, geometric Taylor bound, integer denominator clearing, factor of two at `2X`, and strict contradiction for any exponent above `dρ/η`. `MeasureLE` states that for every larger exponent, all sufficiently large positive denominators and all integer numerators violate the approximation inequality.
* **L2Chi3 (`L2Chi3.lean`).** Given `Bridges`, the theorem applies the residue charts, combines the denominator and raw Taylor estimates, and invokes the measure criterion. It proves that `26·154.224 / (2198.87046848 − 5953/4 − 289·logThree)` is strictly below `10.19997` and is an upper bound in the `MeasureLE` sense. `IsL3` states convergence of the paired Dirichlet series for $L(2, \chi_{-3})$.

## Why the joint Taylor hypothesis matters

Separate bounds on the determinant and its derivatives would allow a linear Taylor term as large as $\exp(\rho N^2 + o(N^2))$, which at distance $\exp(-\rho N)$ would still be $\exp(\rho N^2 - \rho N + o(N^2))$ and would not yield uniform decay. The proved criterion uses the paper's joint Taylor bound, which after clearing gives coefficient bounds $\exp((\delta - \eta)N^2 + m\rho N)$ eventually for every $\delta > 0$, uniformly in $m$. A factor $1/2$ in the radius pays for the geometric sum, and both this factor and the factor of two from $2X$ are absorbed in fixed slack, leaving no additive $+1$ in the exponent.

## Remaining obligations for an unconditional real theorem

1. Instantiate the ordered-field interface and `Analysis` with $\mathbb{R}$, prove the rational embedding and `SupCut` supremum identities for actual logarithms, and identify the convergent series with $L(2, \chi_{-3})$. The rational cut bounds themselves are kernel-checked.
2. Construct the matrix pencil and clearing multiplier, and prove the moment, Fourier, and contact identities, $\zeta(2)$ cancellation, degree bound, and Taylor expansion (`Bridges.degree`, `Bridges.identity`).
3. Derive the local $p$-adic valuation estimates (ramified $p=3$ moment estimate, digit congruences, rank and unimodular column reductions) and sum them via the prime number theorem to construct `Bridges.denominator`.
4. Identify `F0, F1, Fm` with the shifted base determinants, prove the Frobenius block factorization and reduction transfer, and derive good Chebotarev scales and their ratio property to construct `Bridges.good` and `Bridges.scales`.
5. Prove the mixed determinant identity, contour transformations, circle-energy negativity, smearing, and endpoint estimates, and replay the full 116,649-node interval subdivision (`../verify/cert28_portable.cpp`) inside Lean to construct `Bridges.energy`.

All bridge structures in the source are explicit theorem inputs; neither a real instance nor the determinant construction is postulated as a global axiom.
