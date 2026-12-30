# Figure-Eight Knot Volume Irrationality Measure: $\mu(L(2, \chi_{-3})) < 10.19997$

Lean 4.37.1 formalization of core proof pillars and self-contained offline verification bundle for the irrationality measure bound

$$\mu\big(L(2, \chi_{-3})\big) \le \frac{26 \cdot 154.224}{2198.87046848 - 5953/4 - 289 \log 3} = 10.1999606382\ldots < 10.19997,$$

where $L(2, \chi_{-3}) = \sum_{j \ge 0} \bigl((3j+1)^{-2} - (3j+2)^{-2}\bigr)$ is the conductor-$3$ Dirichlet $L$-value governing the hyperbolic volume of the figure-eight knot complement, $\mathrm{Vol}(4_1) = \frac{3\sqrt{3}}{2}\,L(2, \chi_{-3})$.

This improves upon Sean Litsey's record $\mu(L(2, \chi_{-3})) \le 12.839$ (`hexagon:2612.00901v1`, December 9, 2026, Theorem 1.2(i)) by more than $2.639$. The verification suite also certifies a smaller companion $20$-row design yielding $\mu(L(2, \chi_{-3})) < 10.2232$.

---

## Gate-2 Verification Scope (Lean Kernel vs. Analytic & Computational Bridges)

The Lean 4.37.1 project (`lean/`) uses **Std only** (no Mathlib download, no external solver, `0 sorry`, `0` custom axioms, `0 native_decide`). Every theorem in the project is checked by `AxiomAudit.lean`: **108 named theorems** across 2,170 lines, of which 46 depend on no axioms, 1 depends only on `propext`, and 61 depend only on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.

The main Lean theorems (`L3.exact_ratio` and `L3.conditional_record` in [`lean/L2Chi3.lean`](lean/L2Chi3.lean)) are **explicitly conditional** on structured bridge hypotheses (`Bridges`, `GoodReduction`, `Analysis`, `Scales`, `Embedding`, `SupCut`) rather than global axioms. The table below states the exact boundary between what the Lean 4 kernel verifies directly and what is proved in the manuscript and verified by the portable C++17 / PARI/GP replay suite and cold adversarial audit.

| 100% Lean 4.37.1 Kernel-Verified (`lean/`) | Explicit Hypotheses in Lean — Proved in `paper/`, Replayed in `verify/`, Audited in `audit/` |
|---|---|
| **Irrationality-measure criterion (`MeasureTheorem.lean`, `L2Chi3.lean`):** Generic proof over an ordered field with elementary `exp`/`log` laws (`Analysis`) and positive-density scale ratios (`Scales`) that uniform Taylor bounds (`Taylor`), degree $\le dN$, denominator growth $\le e^{(\Lambda+o(1))N^2}$, and rational nonvanishing imply `MeasureLE A X (d*ρ/(D-Λ))` (with exact handling of $2X$, $1/2$ geometric slack, and no additive $+1$). | **Real analysis instantiation (`Analysis`, `Embedding`, `SupCut`, `IsL3`):** Instantiating the ordered-field interface with $\mathbb{R}$, identifying `log3Sum` and `series` suprema with $\log 3$ and $\log(1+i/T)$, and identifying the Dirichlet series limit with $L(2, \chi_{-3})$ (checked numerically to $10^{-209}$ in `verify/period.gp`). |
| **Exact denominator shear & $\log 3$ bound (`ArithmeticBound.lean`):** Exact equivalence of the 28-row homogeneous shear formula with all 7 affine segments; exact rational integral $\Lambda_{\text{odd}} = 5953/4$; discrete $H+1$ rounding error $\in [0, 2]$; ramified $p=3$ maximum $m(34N-m) \le 289N^2$; digit/central/partition lemmas; $\log 3 = 2\operatorname{atanh}(1/2) < 1.098613$; exact rational target inequality $< 10.19997$. | **Local $p$-adic valuations & PNT asymptotic (`Bridges.denominator`):** Constructing the 28-row matrix pencil $\Delta_N$, proving the moment/Fourier/contact identities, $3$-adic ramified integral bound, local digit congruences, unimodular column reductions, and prime-number-theorem summation (proved in `paper/` §§2–3; tested across 44 finite designs $\times$ 95 primes = 4,180 valuations with 0 violations in `verify/finite.gp` and `verify/digits.gp`). |
| **Chebotarev witness at $p = 83$ & two-chart nonvanishing (`Coefficients.lean`, `ChebotarevWitness83.lean`):** Kernel-verified degree-26 polynomials $F_0, F_1, F_{-1} \bmod 83$ (constants $[4, 38, 20]$, leading residues $[79, 77, 80]$), degree-78 product $G$, explicit Bézout identities $AG + BG' \equiv 1$ and $CG + D(Y^{83}-Y) \equiv 1 \pmod{83}$, zero roots in $\mathbb{F}_{83}$, `PrimeLaws 83`, and the general two-chart rational nonvanishing theorem (`two_chart`, `product_chart`, `reduction_nonzero`). | **Frobenius block factorization & Chebotarev prime density (`Bridges.good`, `Bridges.scales`):** Identifying $F_0, F_1, F_{-1}$ with the base shifted determinants, proving the Frobenius Kronecker-pencil factorization mod $p$ for both split and inert primes, and deducing positive density of good primes with $p_{k+1}/p_k \to 1$ via Chebotarev (proved in `paper/` §4; exact rational determinant identities replayed in `verify/witness.gp` and `verify/modular.gp`). |
| **Exhaustive 65,537-entry log table, trial-measure & octagon geometry, dual energy algebra (`LogTable.lean`, `Trial28.lean`, `EnergyCertificate.lean`):** Exhaustive kernel verification of all 65,537 entries ($0 \le i \le 65536$) of `energy.hpp`'s integer `init()` loop proving $0 \le U\log(1+i/T) - \mathrm{tb}[i] \le 14$; all 2,037 triples of `trial28.txt` (unit masses, bounds, $V$–$S$ separation $\ge 8076 \times 10^{-8}$); octagon convexity/orientation enclosing $z_* = (1+i\sqrt{3})/2$ in $\operatorname{Im} z \ge 0.4$; outer-sheet cancellation, three-measure dual inequality, and exact conversion of energy thresholds to $D = 2198.87046848$ and $\rho = 154.224$. | **Paired-contour integral identity & interval-recursion replay (`Bridges.energy`):** Proving the mixed Andréief/Cauchy determinant identity, contour deformation, circle-smearing energy negativity, endpoint convergence, and replaying the full 116,649-node interval subdivision on `trial28.txt` (proved in `paper/` §5; replayed with checked 128-bit integer arithmetic, 0 overflows, peak 121/127 bits in `verify/cert28_portable.cpp`). |

---

## Repository Structure

```text
.
├── lean/    Lean 4.37.1 formalization (Std only, 9 files, 2,170 lines, 108 audited theorems)
├── paper/   Manuscript in Markdown, LaTeX, and compiled PDF (PAPER_L2CHI3_RECORD.{md,tex,pdf})
├── verify/  Portable zero-overflow C++17 interval verifiers, PARI/GP scripts, Python checks, and reproduce_all.sh
└── audit/   Independent cold adversarial referee report (W3_AUDIT_L3_report.md)
```

---

## Offline Reproduction

### 1. Build and Axiom-Audit the Lean 4.37.1 Formalization

Requires Lean `v4.37.1` (pinned in [`lean/lean-toolchain`](lean/lean-toolchain); no network access or Mathlib required).

```sh
cd lean
lake build
lake env lean AxiomAudit.lean
```

Note: Building `LogTable.lean` checks all 65,537 log-table entries directly in the Lean kernel and takes ~2–3 minutes on a single core. All 108 `#print axioms` checks in `AxiomAudit.lean` must report only standard axioms (`none`, `[propext]`, or `[propext, Classical.choice, Quot.sound]`).

### 2. Replay the Complete C++17, PARI/GP, and Manuscript Verification Suite

Requires a C++17 compiler with signed `__int128` and overflow builtins (`clang++` or `g++`), PARI/GP (`gp`), and Python 3.9+ (standard library only).

```sh
cd verify
bash reproduce_all.sh
```

A clean run compiles `cert28_portable.cpp` and `cert20_portable.cpp` with `-std=c++17 -O2 -Wall -Wextra -Werror`, certifies zero `__int128` overflows (peak `121/127` bits) across all `19393 + 86357 + 10357 + 542` interval nodes for the 28-row design (`D = 2198.87046848`, `rho = 154.224`), replays the mod-83 and mod-53 witnesses, checks all 4,180 finite prime valuations (`0` violations), cross-checks the manuscripts against computed outputs, and finishes with `100% PASS`.
