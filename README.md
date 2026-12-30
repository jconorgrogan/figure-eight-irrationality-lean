# Single-Digit Irrationality Exponent for $L(2, \chi_{-3})$: $\mu(L(2, \chi_{-3})) < 9.277859$

Lean 4.37.1 formalization of core proof pillars and self-contained offline verification bundle for the single-digit irrationality measure bound

$$\mu\big(L(2, \chi_{-3})\big) \le \frac{67 \cdot 345.89160}{14164.90763328 - 9635.719281 - 1849 \log 3} = 9.2778581378858\ldots < 9.277859,$$

where $L(2, \chi_{-3}) = \sum_{j \ge 0} \bigl((3j+1)^{-2} - (3j+2)^{-2}\bigr)$ is the conductor-$3$ Dirichlet $L$-value governing the hyperbolic volume of the figure-eight knot complement, $\mathrm{Vol}(4_1) = 2\,\mathrm{Cl}_2(\pi/3) = \frac{3\sqrt{3}}{2}\,L(2, \chi_{-3})$. (The algebraic factor $\frac{3\sqrt{3}}{2}$ prevents an immediate transfer of the bound to $\mathrm{Vol}(4_1)$ itself.)

- **Author:** Conor Grogan (ORCID `0009-0000-9262-2437`)
- **Progression of proved bounds:** $12.839$ (Litsey, Dec 2026) $\longrightarrow$ $10.19997$ (v1 real-trial release, preserved in git history at commit `a9489a9`) $\longrightarrow$ **$9.277859$** (this release, design $(n_0, b_0, q_0, g_0, h_0) = (72, 13, 1, 5, 8)$, degree $d = 67$, Chebotarev witness $p = 257$, mixed paired-contour energy with $10.06\%$ paired mass and 16-gon contour).
- The companion real-trial designs $(28, 5, 1, 2, 3)$ ($\mu < 10.19997$) and $(20, 4, 1, 1, 2)$ ($\mu < 10.2232$) remain replayed under [`verify/baseline/`](verify/baseline/).

---

## Gate-2 Verification Scope (Lean Kernel vs. Analytic & Computational Bridges)

The Lean 4.37.1 project (`lean/`) uses **Std only** (no Mathlib download, no external solver, `0 sorry`, `0` custom axioms, `0 native_decide`). Every theorem in the project is checked by `AxiomAudit.lean`: **241 named theorems** across **20 `.lean` files (4,958 lines)**, of which **146** depend on no axioms, **1** depends only on `propext`, and **94** depend only on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.

The main Lean theorems (`L3.exact_ratio`, `L3.conditional_strict`, and `L3.conditional_single_digit_record` in [`lean/L2Chi3.lean`](lean/L2Chi3.lean)) are **explicitly conditional** on structured bridge hypotheses (`Bridges`, `GoodReduction`, `Analysis`, `Scales`, `Embedding`, `SupCut`) rather than global axioms. The table below states the exact boundary between what the Lean 4 kernel verifies directly and what is proved in the manuscript (`paper/`), replayed by the portable C++17 / PARI/GP / Python suite (`verify/`), and independently audited (`audit/`).

| 100% Lean 4.37.1 Kernel-Verified (`lean/`) | Explicit Hypotheses in Lean — Proved in `paper/`, Replayed in `verify/`, Audited in `audit/` |
|---|---|
| **Irrationality-measure criterion (`MeasureTheorem.lean`, `L2Chi3.lean`):** Generic proof over an ordered field with elementary `exp`/`log` laws (`Analysis`) and positive-density scale ratios (`Scales`) that uniform Taylor bounds (`Taylor`), degree $\le 67N$, denominator growth $\le e^{(\Lambda+o(1))N^2}$, and rational nonvanishing imply `MeasureLE A X (67*ρ/(D-Λ))` and `< 9.277859` (with exact handling of $2X$, $1/2$ geometric slack, and no additive $+1$). | **Real analysis instantiation (`Analysis`, `Embedding`, `SupCut`, `IsL3`):** Instantiating the ordered-field interface with $\mathbb{R}$, identifying `log3Sum` and `series` suprema with $\log 3$ and $\log(1+i/T)$, and identifying the Dirichlet series limit with $L(2, \chi_{-3})$ (independently checked in `verify/checks/audit_pole_and_arith.py`). |
| **Exact denominator shear, piecewise-affine corank integral & $\log 3$ bound (`ArithmeticBound.lean`, `Corank.lean`):** Design identities for $(72,13,1,5,8)$, homogeneous shear formula, discrete rounding, ramified $p=3$ sharp maximum $m(86N-m) \le 1849N^2$, exact rational piecewise-affine corank saving (`Pole.saving` $= 127.5307190664\ldots$, checked over 883, 854, and 853 endpoints; high loss $10541/4$; finite loss $< 9635.719281$), 18-term rational bound $\log 3 = 2\operatorname{atanh}(1/2) < 1.098612289$, and strict final ratio inequality $< 9.277859$. | **Local $p$-adic valuations, corank bounds & PNT asymptotic (`Bridges.denominator`):** Constructing the 72-row matrix pencil $\Delta_N$, proving the moment/Fourier/contact identities, local digit/corank bounds by residue class, $3$-adic ramified bound, unimodular column reductions, and prime-number-theorem summation (proved in `paper/` §§2–3; replayed across 95 primes $p \le 500$ in `verify/proof.gp` and stress-tested at higher scales $N=2,3$ in `verify/checks/audit_primes_and_257.gp` and `verify/checks/audit_corank_adversarial.gp`). |
| **Chebotarev witness at $p = 257$ & two-chart nonvanishing (`Coefficients257.lean`, `ChebotarevWitness257.lean`, `WitnessTransfer.lean`):** Kernel-verified degree-67 polynomials $F_0, F_1, F_{-1} \bmod 257$ (leading residues $[58, 195, 126]$, constants $[181, 174, 81]$), degree-201 product $G$, explicit Bézout identities $AG + BG' \equiv 1$, $CG + D(Y^{257}-Y) \equiv 1$, $Y^{257}-Y = QG + R$, $EG + DR \equiv 1 \pmod{257}$, zero roots across all 257 points of $\mathbb{F}_{257}$, `PrimeLaws 257`, and general two-chart rational nonvanishing for integral lifts (`two_chart`, `product_chart`, `lift_nonzero`, `reduction_nonzero`). | **Frobenius block factorization & Chebotarev prime density (`Bridges.good`, `Bridges.scales`):** Identifying $F_0, F_1, F_{-1}$ with the base shifted determinants, proving the Frobenius Kronecker-pencil factorization mod $p$ for both split and inert primes, and deducing positive density of good primes with $p_{k+1}/p_k \to 1$ via Chebotarev (proved in `paper/` §4; 771 direct finite-field determinant evaluations replayed in `verify/independent.gp` and split/inert prime-scale checks at $p=11, 13$ in `verify/checks/audit_primes_and_257.gp`). |
| **Exhaustive 262,145-entry log table, mixed trial-measure & 16-gon geometry, dual energy algebra (`TableCore.lean`, `TablePart0.lean`–`TablePart7.lean`, `LogTable.lean`, `Trial72.lean`, `EnergyCertificate.lean`):** Exhaustive kernel verification of all 262,145 entries ($0 \le i \le 262144$) of `tight.cpp`'s integer log-table loop proving $0 \le U\log(1+i/T) - \mathrm{tb}[i] \le 16$ (and 400-unit log-difference margin); all 4,568 circles of `trial.txt` (real mass $89{,}940{,}000$, paired mass $10{,}060{,}000$, unit totals, conjugation symmetry, $V_0$–$S_0$ gap $\ge 7{,}457 \times 10^{-8}$); 16-gon strict convexity enclosing $z_* = (1+i\sqrt{3})/2$; outer-sheet cancellation, mixed three-measure dual inequality, and exact conversion of thresholds to $D_3 = 14164.90763328$ and $\rho_3 = 345.89160$. | **Mixed paired-contour integral identity & interval-recursion replay (`Bridges.energy`):** Proving the mixed Andréief/Cauchy determinant identity, conjugate-contour deformation, circle-smearing energy negativity, endpoint convergence, and replaying the full 514,007-node adaptive interval subdivision (`14470 + 98691 + 184417 + 216429` nodes) on `trial.txt` (proved in `paper/` §5; replayed with checked 128-bit integer arithmetic, `0` overflows, peak `124/127` bits in `verify/tight.cpp`, and independently cross-checked in `verify/checks/audit_analytic.py`). |

---

## Repository Structure

```text
.
├── lean/    Lean 4.37.1 formalization (Std only, 29 files incl. 20 .lean files, 4,958 lines, 241 audited theorems)
├── paper/   Manuscript in PDF, LaTeX, and Markdown (L2CHI3_SINGLE_DIGIT_RECORD.{pdf,tex,md})
├── verify/  Portable zero-overflow C++17 interval verifiers, PARI/GP scripts, Python checks, baseline replays, and verify.sh
└── audit/   Independent cold adversarial referee reports (W4_AUDIT_SINGLE_DIGIT_report.md, W3_AUDIT_L3_report.md)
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

Building `TablePart0`–`TablePart7` and `Corank` checks all 262,145 log-table entries and the exact rational corank envelope directly in the Lean kernel (~2–3 minutes across parallel cores). All 241 `#print axioms` checks in `AxiomAudit.lean` must report only standard axioms (`146` none, `1` `[propext]`, `94` `[propext, Classical.choice, Quot.sound]`).

### 2. Replay the Complete C++17, PARI/GP, and Python Certificate Suite

Requires a POSIX shell, a C++17 compiler with signed `__int128` and overflow builtins (`clang++` or `g++`), PARI/GP (`gp`), and Python 3.9+ (standard library only).

```sh
cd verify
sh verify.sh
```

A clean run compiles `tight.cpp` with `-O3 -std=c++17 -Wall -Wextra -Werror` (and `baseline/cert28_portable.cpp`, `baseline/cert20_portable.cpp` with `-O2`), certifies `ZERO overflows` (peak `124/127` bits) across all `14470 + 98691 + 184417 + 216429` interval nodes (`D = 14164.90763328`, `rho = 345.89160`), integrates the exact rational corank envelope in `pole.py` / `close.py` (`PASS mu < 9.277859`), replays the 771 direct finite-field determinant evaluations at $p = 257$ in `independent.gp`, verifies all 95 primes $p \le 500$ in `proof.gp`, replays both real-trial baselines (`< 10.19997` and `< 10.2232`), and ends with `Verification passed`.

To run the additional independent checks in `verify/checks/`:

```sh
cd verify/checks
python3 -B audit_analytic.py
python3 -B audit_pole_and_arith.py
gp -fq -s 1G audit_primes_and_257.gp < /dev/null
gp -fq -s 1G audit_corank_adversarial.gp < /dev/null
```
