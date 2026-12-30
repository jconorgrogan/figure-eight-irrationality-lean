# An irrationality measure for L(2, χ₋₃)

## Offline replay

Run `sh reproduce_all.sh` in the directory containing this file. The two manuscripts must be here, in `../paper/`, or directly above. A fresh subdirectory holds the copied inputs, binaries and temporary output and is removed on exit. The last line of a successful run is `100% PASS`.

Use a POSIX shell, standard utilities, Python 3.9 or newer (standard library), PARI/GP with a 1 GiB stack allocation, and a C++17 compiler supporting signed 128-bit integers, the GCC/Clang checked arithmetic builtins and a 64-bit unsigned long long. Select a compiler with `CXX=clang++ sh reproduce_all.sh` or `CXX=g++ sh reproduce_all.sh`. Assertions must be enabled. The checks have been run with Apple Clang 16, PARI/GP 2.17.4 and Python 3.15 on arm64. No network access or optimizer is required.

The paper uses amsart, amssymb and geometry. The script checks the structure, common displayed mathematics and printed data in both sources. It also runs pdfLaTeX twice when available. Without pdfLaTeX, set `TECTONIC_LOCAL_BUNDLE` to the absolute path of a local Tectonic bundle directory with SHA256SUM to enable a cached-only build. An independent manual build consists of two runs of `pdflatex -halt-on-error PAPER_L2CHI3_RECORD.tex`. No bibliography program is required.

## Proof computations

- `cert28_portable.cpp` and `cert20_portable.cpp` fix the parameters, bounds and regression targets. The common `energy.hpp` implements all interval and energy calculations. The signed wide type checks addition, subtraction, multiplication and negation. Division requires a positive divisor. A zero lower bound inside a reciprocal logarithm forces subdivision. A failed inequality at the grid limit stops the run.
- `trial28.txt` and `trial20.txt` are exact data. The X, V and S blocks each start with their length and have one line per circle giving center, radius and mass in units of 10⁻⁸. To check a single file, run `c++ -std=c++17 -O2 -Wall -Wextra -Werror cert28_portable.cpp -o cert28` and `./cert28 < trial28.txt`. Substitute 20 for 28 for the other certificate.
- `arithmetic.py` checks octagon orientation and containment, logarithm errors, exact affine integration and the final rational inequalities using the computed rates. Bounds for log(3) come from a positive series with a geometric remainder.
- `core.gp` and `witness.gp` construct the rational matrices, check contact, compute the three determinants over the rationals and verify both finite-field witnesses. Coefficients in `witness.expected` ascend from the constant term. Each sign indexes the shift of the base pencil.

## Supplemental tests

- `digits.gp`, `modular.gp` and `digits.expected` cover digit congruences, central shears and split and inert Frobenius examples. The dimension-580 test builds the scaled matrices modulo 29.
- `period.gp` is a floating-point diagnostic of the moment identities. Its error threshold is 10⁻¹⁶⁰. All proof decisions use integer or rational arithmetic.
- `finite.gp` reconstructs all 44 finite determinants. `finite.csv` records n, b, q, g, h, degree, the valuations at 2 and 3, rigorous target sign and prime count. The first 37 rows sweep matrix sizes 12 to 48. The other seven give the primary design and additional checks. `primes.csv` lists every tested prime, the signed Gauss valuation, the nonnegative allowed loss and the rank of the double-pole residue matrix (−1 when inapplicable). A violation occurs if valuation plus budget is negative. Both files must match byte for byte.
- `check_paper.py` checks the manuscript displays, witness table, finite results and required source identifiers against the replay. No proof-assistant verification is claimed.

## Provenance

The trial measures and original GP routines come from W3_A04. The moment and row constructors build on W2_N04. The checked arithmetic adapts the independent W3_AUDIT_L3 implementation. The paper cites the analytic and arithmetic precedents. This distribution contains the verification inputs and requires no earlier workspace.
