# A Single-Digit Irrationality Exponent for L(2, χ₋₃) via Mixed Paired-Contour Energy

Conor Grogan · 0009-0000-9262-2437 · December 29, 2026

## Reproducing the numerical certificates

Use a writable copy of this directory with Python 3, PARI/GP and a C++17 compiler supporting signed 128-bit integers and the three checked arithmetic builtins. The verification is local. No optimization packages are required.

```sh
sh verify.sh
```

A successful run ends with `Verification passed`. The shell script writes executables and intermediate output to `replay/` and two short results to `baseline/`. Keep C++ and Python assertions enabled. The reference output is in `results/`. The exact arithmetic in `close.py` establishes the strict comparison before formatting any decimals. Decimal approximations in the logs may use floating point or a one-sided rational bound.

| Paper | Inputs and checks |
| --- | --- |
| §§2–4 | `core.gp`, `auditlib.gp`, `proof.gp` construct the rational pencils and check prime losses, witness and factor degrees. |
| §3.7 | `pole.py` integrates the upper and lower envelopes over rational subdivisions. |
| §4.2 | `independent.gp` constructs the matrices directly over the field and verifies 771 determinant evaluations. |
| §5 | `tight.cpp` reads `trial.txt`. Five lists of circles use units of 10⁻⁸. The last sixteen vertex pairs use units of 10⁻⁵. |
| §§5–6 | `close.py` combines the certified bounds. The two real-trial calculations are in `baseline/`. |
| §6.4 | The conditional Lean proof, its hypotheses and the axiom inventory are in `../lean/`. |

## Additional checks

Run these separately from the certificate directory. The Python programs can use mpmath for extra precision when installed. Check the GP transcripts for errors as well as their closing success messages.

```sh
cd checks
python3 -B audit_analytic.py
python3 -B audit_pole_and_arith.py
gp -fq -s 1G audit_primes_and_257.gp < /dev/null
gp -fq -s 1G audit_corank_adversarial.gp < /dev/null
```

The independent estimates of potentials and numerical quadrature are diagnostic. The proof uses the integer enclosures and rational integration. The independent field tests at prime scales 11 and 13 compare values on the two finite fields. Section 4 proves the polynomial factorization.

## Lean

With Lean 4.37.1 installed, run `lake build` in `../lean/`. The project uses Std. See `../lean/README.md` for the scope of the conditional theorem. The formal argument assumes the analytic and arithmetic inputs collected in `Bridges`. It does not construct the determinant family or check the full C++ subdivision tree.
