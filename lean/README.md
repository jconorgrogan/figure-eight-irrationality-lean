# A conditional irrationality measure for L(2, χ₋₃)

Lean 4.37.1 and Std. The design is (72, 13, 1, 5, 8), with degree parameter 67 and witness prime 257.

[The main theorem](L2Chi3.lean) proves the following **conditional** statement. Given the ordered-field analysis and the construction in `Bridges`, the paired Dirichlet series has an irrationality measure at most

```text
67 · 345.89160 / (14164.90763328 − 9635.719281 − 1849 · log 3) < 9.277859.
```

`L3.exact_ratio` proves both the strict comparison and the measure bound at that ratio. `L3.conditional_strict` supplies an exponent strictly below the target for a limit satisfying `IsL3`. `L3.conditional_single_digit_record` gives `MeasureLE A X (9277859/1000000)`. This means that for each larger exponent, all sufficiently large positive denominators and all integer numerators fail the corresponding approximation inequality. The project makes no claim about priority.

## Reproduce offline

With the pinned toolchain installed, run these commands in this directory.

```sh
lake build
lake env lean AxiomAudit.lean > axioms.txt
```

The default target includes every theorem audit. [The inventory](THEOREMS.md) covers 241 named theorems across 4,958 Lean lines. [The recorded audit](axioms.txt) has 146 results with no axioms, one using only `propext` and 94 using `propext`, `Classical.choice` and `Quot.sound`. See the [build transcript](build.log). Optional maintenance commands are `python3 audit.py` to regenerate the inventory and audit source, and `python3 audit.py --check` to validate the saved output. The build requires neither Python nor PARI/GP.

## What the kernel checks

**Arithmetic.** [ArithmeticBound](ArithmeticBound.lean) proves the design identities, the homogeneous shear formula, discrete rounding lemmas and the sharp maximum of m(86N−m) at m = 43N. [Corank](Corank.lean) computes the finite integral using a common coordinate denominator W and area units 1/(2W²). Each trisection evaluates all four local/global corank alternatives, zero and the old gain. The checker tests the endpoint winners against every line at their intersection and checks exact divisibility of the triangle correction. It uses the negated lower envelope for the high interval.

The full cut generator from `pole.py` gives 883 distinct endpoints. Using only the integer cut needed for q gives 854 endpoints (853 intervals). Omitting the redundant subdivision at 35 gives 853 endpoints. All three produce the same exact fraction in `Pole.saving`. The old gain is 90 and the joint gain is 127.5307190664… . The high loss is 10541/4. The computed finite loss 7128 + 10541/4 − saving is strictly below 9635.719281. The 18-term rational bound for 2 atanh(1/2) gives log 3 < 1.098612289. Rounding to 1.098613 would lose the strict final comparison.

**Witness.** [Coefficients257](Coefficients257.lean) stores the three reductions in ascending powers, followed by their product G, derivative and explicit multipliers. [ChebotarevWitness257](ChebotarevWitness257.lean) checks degrees 67, leading residues (58,195,126), constants (181,174,81), degree 201 for G, the prime laws, and all 257 evaluations of every factor and the product. The kernel verifies each coefficient in these identities modulo 257.

```text
A G + B G′ = 1
C G + D (Y²⁵⁷ − Y) = 1
Y²⁵⁷ − Y = Q G + R,    deg R < 201
E G + D R = 1
```

[WitnessTransfer](WitnessTransfer.lean) proves rational nonvanishing for integral lifts with these reductions. The general two-chart argument includes the case where the prime divides the denominator. Independent local determinant interpolation reproduced all 204 input coefficients as a separate check.

**Trial and energy.** [Trial72](Trial72.lean) contains 4,568 circles and 16 vertices. It verifies the real masses 89,940,000, paired masses 10,060,000, unit totals, conjugation symmetry, and all V₀–S₀ separations with a gap of at least 7,457 units of 10⁻⁸. Every edge passes the strict half-plane tests for the other vertices and the upper root. [EnergyCertificate](EnergyCertificate.lean) proves both sheet identities, the mixed signed-energy inequality under polarization and conditional negativity, and the rate conversion from the four supplied thresholds.

**Logarithms.** [TableCore](TableCore.lean) implements the integer loop. Eight independent modules check 128 batches of 2,048 entries using kernel reduction. [LogTable](LogTable.lean) includes the last endpoint. For all 262,145 indices the scaled series lies between the table value and that value plus 16 in units of 10⁻¹⁵. The analytic interpretation uses a supremum of rational partial sums. With a one-cell log increment bound, normalization and truncation give the 400-unit margin for a log difference in units of 10⁻⁸.

**Measure.** [MeasureTheorem](MeasureTheorem.lean) proves the relative-window argument, geometric Taylor bound, integer clearing and strict contradiction. The uniform coefficient estimate after clearing has exponent (δ−η)N² + mρN. This gives dρ/η without an additive one. The assembly uses the computed finite loss, the energy thresholds and a scaled polynomial identity for each good reduction.

## Remaining mathematical inputs

* Instantiate `Analysis` and the rational embedding over the reals, identify the logarithm cuts, and identify the series limit with the L-value.
* Construct the determinant, prove its degree and Taylor identity, and derive the clearing asymptotic from the local valuation and corank estimates and prime distribution. The finite integral checks the piecewise-affine computation. Its application to the limiting prime sum remains a bridge.
* Identify the reductions with the base determinants, prove the Frobenius factorization and obtain scales with the required relative spacing via Chebotarev.
* Derive the uniform raw Taylor estimate from the mixed determinant and analytic energy argument. The full pairwise energy sum and adaptive interval subdivisions of the potential checker have not been replayed in Lean.

These obligations are explicit inputs to the conditional argument. The finite checks alone do not establish an unconditional bound for the real L-value.
