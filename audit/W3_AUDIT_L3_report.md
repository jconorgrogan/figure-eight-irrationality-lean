# Hostile Cold Adversarial Referee Report: W3_A04 Claimed World Record $\mu(L(2, \chi_{-3})) < 10.19997$

**Audit Target:** `/Users/computer/l2chi7_moonshot/wave3/W3_A04/W3_A04_report.md` and companion certificates/scripts  
**Independent Audit Code:** `/Users/computer/l2chi7_moonshot/wave3/W3_AUDIT_L3/` (zero shared code with `W3_A04`)  
**Audit Date:** December 29, 2026  

---

## Executive Verdict: `CERTIFIED_WORLD_RECORD`

Every mathematical step, algebraic identity, asymptotic estimate, prime-valuation bound, Frobenius Chebotarev witness, and integer interval-arithmetic certificate in `W3_A04`'s proof of
$$\mu\big(L(2, \chi_{-3})\big) \le \frac{26 \cdot 154.224}{2198.87046848 - 1488.25 - 289 \log 3} = 10.1999606382\ldots < 10.19997$$
(and its companion 20-row proof $\mu(L(2, \chi_{-3})) < 10.2232$) **survived full cold adversarial break-testing with zero mathematical flaws and zero code discrepancies**.

No preprint published between December 8 and December 29, 2026 improves upon Sean Litsey's `12.839` record (`hexagon:2612.00901v1`). Four minor editorial/hardening notes are logged in Section 6 (including a citation typo in `W3_A04_report.md` citing Theorem 1.1(i) instead of Theorem 1.2(i) of `2612.00901v1`); none affect correctness or shift $\mu$.

---

## Check 1: Freshness & Prior-Art Audit (as of Dec 29, 2026)

Web searches across `hexagonmath.org`, `arxiv.org`, `alphaxiv.org`, `zenodo.org`, and `github.com` establish the following timeline for $\mu(L(2, \chi_{-3}))$:

| Date | Reference | Best Bound for $\mu(L(2, \chi_{-3}))$ |
|---|---|---:|
| Aug 2024 / Oct 2025 | Calegari–Dimitrov–Tang (`arXiv:2408.15403`, `2510.04156`) | irrational, then $\le 24{,}781$ |
| Oct 2026 | Sean Litsey (`hexagon:2610.00401`, Löwner determinants) | $\le 13.7046$ (variant $13.6839$) |
| Early Dec 2026 | Robert Kadlec (`hexagon:2612.00151v1`, effectivized Löwner) | $\mu_{\text{eff}} \le 13.70$ |
| Dec 8–9, 2026 | Sean Litsey (`hexagon:2612.00901v1`, moving-pole Löwner, **Theorem 1.2(i)**) | **$\le 12.839$** |
| Dec 10–29, 2026 | Subsequent Dec 2026 preprints (`2612.01200` Catalan $< 239$, `2612.01831` Gamma, `2612.04480` quadratic orbits, `2612.05575` Padé, etc.) | **No improvement below $12.839$ found** |

**Result:** **PASS (Fresh World Record).** `W3_A04`'s `< 10.19997` beats the current best known published/preprint bound (`12.839`) by `2.639+`.  
*(Minor editorial catch: `W3_A04_report.md` lines 23 and 421 cite `2612.00901v1` **Theorem 1.1(i)**, which is actually $\mu(\psi'(a/5)-\pi^2/6) \le 15.607$; the $12.839$ bound is **Theorem 1.2(i)**.)*

---

## Check 2: Exact Irrationality-Measure Deduction Formula Audit (`+1`, Scaling, $\rho_3$)

Audited from scratch and cross-checked against Litsey's Lean-formalized Proposition 2.1 (`beta_design_measure` in `hexagon:2612.01200v1`):

1. **Why there is NO missing `+1` and NO missing $\Lambda_3$ in $\rho_3$:**
   - `W3_A04` does **not** use a Cauchy derivative bound on the cleared polynomial $Q_N \Delta_N$. Instead, Eq. (9) bounds every Taylor coefficient $[\omega^m] \Delta_N(2\xi + \omega)$ directly (before multiplying by $Q_N$):
     $$\log \big|[\omega^m] \Delta_N(2\xi + \omega)\big| \le -n^2(E_* - a_* - b_*) + m \cdot n(c_* - a_* - b_*) + O(n\log n),$$
     with $n = n_0 N = 28N$, $D_{\text{row}} = E_* - a_* - b_* = 2.80468172$ ($D = 28^2 D_{\text{row}} = 2198.87046848$), and $\rho_{\text{row}} = c_* - a_* - b_* = 5.508$ ($\rho = 28 \rho_{\text{row}} = 154.224$).
   - Notice $\rho_{\text{row}} = D_{\text{row}} + (c_* - E_*) = 2.80468172 + 2.70331828$ **already includes the decay rate $D_{\text{row}}$** (analogous to $\rho_{\text{classical}} + \eta$ in classical degree-1 linear forms, where $d=1$ gives $\frac{1 \cdot (\rho_{\text{classical}} + \eta)}{\eta} = 1 + \frac{\rho_{\text{classical}}}{\eta}$).
   - Summing over $0 \le m \le n$ for $|\omega| \le e^{-\rho N}$ cancels $+m \rho N$ termwise and yields $|\Delta_N(2\xi + \omega)| \le \exp(-D N^2 + O(N\log N))$ uniformly on $|\omega| \le e^{-\rho N}$.
   - Multiplying by the integer denominator $Q_N \le e^{(\Lambda + o(1))N^2}$ then yields $|Q_N \Delta_N(2a/b)| \le e^{-(D - \Lambda + o(1))N^2}$ with $\eta = D - \Lambda$.
2. **Factor-of-2 check ($2\xi$ vs $\xi$) & denominator clearing:**
   - $\Delta_N(X)$ evaluates at $X = 2a/b$. The denominator of $2a/b$ divides $b$, so $b^{dN} Q_N \Delta_N(2a/b) \in \mathbb{Z}$ with no extra $2^{dN}$ factor.
   - Given $|\xi - a/b| \le b^{-\mu}$ and $u_1 < u_2 < \mu/\rho$, we have $|2a/b - 2\xi| \le 2 e^{-\mu \log b} \le e^{-\rho u_2 \log b} \le e^{-\rho N}$ for all sufficiently large $b$ and $N \le u_2 \log b$.
   - Since $N > u_1 \log b$ with $u_1 > d/(D-\Lambda)$ and $\Delta_N(2a/b) \ne 0$ for good Chebotarev primes $N = p$,
     $$0 \le \log |b^{dN} Q_N \Delta_N(2a/b)| \le \big(d/u_1 + \Lambda - D + o(1)\big)N^2 < 0,$$
     a contradiction. Thus $\mu(\xi) \le d\rho / (D - \Lambda)$ is exact with **no additive $+1$**.
3. **50-digit `mpmath` arithmetic verification (`audit_pillar4.py`):**
   - Exact $\log 3$: $\Lambda_3 = 1488.25 + 289\log 3 = 1805.748951425084\ldots$, $\eta = 393.121517054916\ldots$, $\mu = 26 \times 154.224 / \eta = 10.1999606382264\ldots < 10.19997$.
   - Elementary upper bound $\log 3 < 1.098613$: $\eta > 393.12131148$, $\mu < 10.19996597 < 10.19997$.
   - 20-row design: $\Lambda = 771.25 + 144\log 3 = 929.450169568208\ldots$, $\eta = 206.946686431792\ldots$, $\mu = 19 \times 111.35 / \eta = 10.2231644124309\ldots < 10.2232$.

**Result:** **PASS (100% Exact).**

---

## Check 3: Hostile Audit of the Paired-Contour Logarithmic-Energy Proof (Pillar 4)

1. **Outer positive sheet cancellation at $c = -1$:**
   - Re-derived symbolically from scratch: at $c = -1$, $\alpha = 2\pi/3$, $v(\theta) = +1/3$ on $(0, 2\pi/3)$ and $-2/3$ on $(2\pi/3, \pi)$, $d\theta/\sin\alpha = -2\,dt/f$, $\kappa = 2/3$.
   - On $0 < t < 1$: $\frac{2}{3} P_r - \frac{2}{3} f D_r = \frac{2}{3}\left(\frac{R_r+R_r^*}{2} - \frac{R_r^*-R_r}{2}\right) = +\frac{2}{3} R_r$ identically. The outer positive sheet $R_r^*$ cancels **identically** (unlike Catalan $c=0$, where $\frac{1}{2}P_r - \frac{3}{4}fD_r = \frac{5}{8}R_r - \frac{1}{8}R_r^*$).
   - On $-1/3 < t < 0$: both inverse branches $w \in (-1, 0)$ and $w^{-1} \in (-\infty, -1)$ combine via $|dt|/f = |dx|/(1-x+x^2)$ into $(-\infty, 0)$, with base measure density $\frac{2}{3}|u|/(1-x+x^2) = \frac{2}{3|x|}$.
   - Independently confirmed by direct numerical quadrature in PARI/GP (`audit_pari_from_scratch.gp`): $|I_{\text{real}} - (\mathcal{A}_{rj} + 2L(2,\chi_{-3})\mathcal{B}_{rj})| < 9.9 \times 10^{-54}$ across tested entries (limited only by nested double-exponential `intnum` at $u=1$).
2. **Paired contour $\Gamma$ for $\mathcal{B}_{rj}$ (no poles or branch cuts crossed):**
   - Verified generating function $\sum \beta_m s^m = ((1-s)(1+s/3))^{-1/2}$, so $\mathcal{B}_{rj} = \operatorname{Res}_{s=0} P_r(1/s)\psi_j(s)((1-s)(1+s/3))^{-1/2}ds$.
   - Verified analytically and numerically (`audit_pillar4.py`): the octagon $\Gamma$ is strictly convex, counterclockwise, lies in $\operatorname{Im}(z) \ge 0.400 > 0$, and strictly encloses $z_* = (1+i\sqrt{3})/2$ (minimum cross-product margin $> 0.1$).
   - Since $u(z) = z + z^{-1} - 1$ maps $\mathbb{H} = \{\operatorname{Im} z > 0\}$ conformally and bijectively onto $\mathbb{C} \setminus ((-\infty, -3] \cup [1, +\infty))$, $u(\Gamma)$ is a simple CCW loop around $s = 0$ completely avoiding the branch cuts of $\sqrt{(1-s)(1+s/3)}$.
   - Independently confirmed by direct 8-edge numerical contour quadrature in PARI/GP (`audit_pari_from_scratch.gp`): $|I_\Gamma - \mathcal{B}_{rj}| \le 1.93 \times 10^{-133}$ across all tested entries.
3. **Mixed determinant identity (8) & three-measure dual inequality (9):**
   - Re-derived (8) via Andréief's identity, $\binom{n}{m}$ choice of paired variables, invariance of real base product $g_1(x_i)g_2(s_i)$ under permuting $(s_1, \dots, s_l)$ only, and Cauchy's double alternant. Absolute integrability holds at all singular endpoints.
   - Re-derived (9): for smeared zero-mass measure $A_d = \frac{1}{n}\sum_{i=1}^l (\delta_{u_i, r(u_i)} - \delta_{s_i, r(s_i)})$ with $r(z) = \min(1,|z-1|)/(4n)$, opposite-sign circles are strictly disjoint ($|u_i - s_j| \ge |u_i - 1| + |s_j - 1| \ge 4n(r(u_i)+r(s_j))$ for $u_i > 1$, and $|u_i - s_j| \ge 3$ for $u_i \le -3$), giving exact equality for the subtracted cross-terms and $\ge$ for same-sign pairs.
   - Verified $I(A_d - (V - S)) \le 0$ holds for **all** $0 \le l \le n$ because $\int dA_d = \int d(V-S) = 0$ (even when $l < n$).
   - Verified all 5 endpoint integrals converge with $K_0 = 100$ units retained ($|x|^{120.4}$ at $0$, $|x|^{-36.7}$ at $-\infty$, $|x-1|^{20.4}$ at $1$, $s^{17.8}$ at $0$, $(1-s)^{3.07}$ at $1$), making the $O(n\log n)$ error completely uniform in $m$.
4. **Independent certificate audit (`audit_pillar4.py` + `audit_cert_overflow.cpp` + clean recompile):**
   - **Exhaustive log-table check** across all $T + 1 = 65{,}537$ entries: $0 \le U\log(1+i/T) - \text{tb}[i] \le 13.8419$, giving provable worst-case shortfall $F\log(v) - \text{lg}(v) \le 1526.87 < 1600$ for all $1 \le v < 2^{127}$. Hence `lower(v,d) <= F*log(v/d) <= upper(v,d)` is 100% sound.
   - **Signed truncation check** in `cert28.cpp` lines 78, 83, 113, 114: verified `trunc(X/28) - 1 <= X/28 <= trunc(X/28) + 1` holds for all $X \in \mathbb{Z}$ (positive or negative), and `E_trunc - 1 <= E/(2Q^2)` for negative `E`.
   - **Explicit `__int128` overflow check (`audit_cert_overflow.cpp`):** Re-implemented using `__builtin_{add,sub,mul}_overflow` on every 128-bit op (not relying on Clang's `-ftrapv`). Both designs passed with **ZERO overflows** and peak intermediate magnitude **121 / 127 bits** (6 bits of safety margin), reproducing exact recursion counts (`19393, 86357, 10357, 542` for 28-row; `16671, 81665, 10333, 600` for 20-row) and exact outputs (`E_trunc = -157331827`, `D = 280468172`, `rho = 550800000`).
   - **Independent dense float64 + algebraic cross-check (`audit_pillar4.py`):** Algebraic formulas for $\mathcal{X}, \mathcal{Y}, \mathcal{Z}$ match `cert28.cpp` to $4.4 \times 10^{-16}$. For `trial28.txt`: $V$–$S$ circle gap $\ge 8076 \times 10^{-8} > 0$, independent $E_* = -1.57326746 > -1.57331828$ (margin $5.08 \times 10^{-5}$), $\max \mathcal{X} = -1.29863 < -1.297$, $\max \mathcal{Y} = -3.08364 < -3.081$, $\max \mathcal{Z} = 1.11706 < 1.130$.

**Result:** **PASS (Airtight).**

---

## Check 4: Hostile Audit of Arithmetic Denominator $\Lambda_3 = 1805.74895143$ (Pillar 2)

1. **Parameter-order verification:** Confirmed **zero parameter-swap bug**. `W3_A04` consistently uses $(n_0, b_0, q_0, g_0, h_0) = (28, 5, 1, 2, 3)$ across all formulas, tables, `cert28.cpp`, `explore28.gp`, and `finite.csv` ($L_0 = 34, C_0 = 36, H_0 = 39, A_0 = 10, d = n_0 - g_0 = 26$), merely noting the equivalent $(n_0, b_0, q_0, h_0, g_0) = (28, 5, 1, 3, 2)$ notation for cross-paper comparison.
2. **Prime-by-prime proof audit:**
   - **$p = 2$ and $p \ge 5, p^2 \le H$:** Verified $1/f(t) = \sum \binom{2m}{m} t^{2m}/(1+t)^{2m+1} \in \mathbb{Z}[[t]]$ (so $\gamma_j \in \mathbb{Z}$ for ALL primes including $2, 3$), $2P_r, 2D_r \in \mathbb{Z}[t]$, giving Gauss-valuation bounds $n(2e_2+1)$ at $p=2$ and $2n e_p$ at $p \ge 5$.
   - **Ramified prime $p = 3$ (§2.1):** Audited the $\mathbb{Q}_3(\zeta)$ integral proof of $v_3(\mu_i) \ge -e$ ($e = \lfloor \log_3(2H+1) \rfloor$). Verified $T(1 + \pi_0 z) = 1 + (\pi_0^2/3) z^2/(1+\pi_0 z)$ with $\pi_0^2/3 = -(1+\pi_0) \in \mathbb{Z}_3[\zeta]^\times$, convergence on $|u|_3 = 3^{-1/2} < 1$, $\log_3(\zeta) = 0$, parity exclusion at $l = 1$, and Cauchy–Binet maximization $\sum (i_r - j_r - 1) \le m(H-b-m) \le \lfloor (H-b)^2/4 \rfloor$, giving $289 \log 3$ for the 28-row design ($H_0 - b_0 = 34$, $34^2/4 = 289$).
   - **Digit Lemma (§2.2) & Two-Layer + Central-Layer Shear (§2.3):** Independently re-derived all congruences in (3), small-index tables of $M^0, Z^0$, unimodular column-operation transfer across the integral filter $F$ in (4), central-column single-pole residue formula (5), and the three-way disjoint column partition (low $[b, J)$, central $[\max(b,J), \min(p,L))$, high $[p, L)$) in (6). Confirmed $b < p$ holds throughout $2p > H + 1$ ($b_0 = 5 < 19.5 = H_0/2$), $b < A_0$ ensures $X_{p+\ell} = -V_\ell$ on $0 \le \ell < \min(b, K_+)$, and split/inert bounds coincide so ordinary PNT applies directly.
3. **Exact symbolic piecewise integration (`audit_pillar2.py`):**
   - Independently integrated $f_0(x)$ in exact `Fraction` arithmetic:
     - 28-row `(28,5,1,2,3)`: exact rational integral $= 5953/4 = 1488.25$, exact $\log 3$ coeff $= 289$, $\Lambda_3 = 1805.748951425084\ldots$ — every single subinterval and area matches §6 verbatim.
     - 20-row `(20,4,1,1,2)`: exact rational integral $= 3085/4 = 771.25$, exact $\log 3$ coeff $= 144$, $\Lambda = 929.450169568208\ldots$ — matches §2.3 verbatim.
4. **Independent finite-$N$ exact prime check for ALL $p \le 500$ (`audit_pari_from_scratch.gp`):**
   - Computed exact rational polynomials $\Delta_1(X)$ from scratch for both `[28,5,1,2,3]` and `[20,4,1,1,2]` and checked all **95 primes $p \le 500$** (plus factored the complete denominator content):
     - `[28,5,1,2,3]`: $\deg = 26$, $v_2 = -189$ (budget 308), $v_3 = -380$ (budget 513), $v_5 = -87$ (budget 112), $v_7 = -56$ (budget 56, tight!), $v_{11} = -54$ (budget 56), $v_{13} = -56$ (budget 56, tight!), $v_{17} = -51$ (53), $v_{19} = -51$ (52), $v_{23} = -38$ (41), $v_{29} = -20$ (22), $v_{31} = -14$ (16), $v_{37} = -2$ (3), $v_p = 0$ for all $p \ge 41$. **0/95 violations.** Largest prime dividing denom is $37 \le H = 39$.
     - `[20,4,1,1,2]`: $\deg = 19$, $v_2 = -126$ (budget 180), $v_3 = -200$ (budget 304), **0/95 violations.** Largest prime dividing denom is $23 \le H = 28$.

**Result:** **PASS (Airtight).**

---

## Check 5: Hostile Audit of Whole-Pencil Chebotarev Nonvanishing (Pillar 3, Witness $p = 83$)

1. **Frobenius Kronecker-pencil factorization proof:**
   - Re-derived palindromic basis relation $Q_i + w^p Q'_i = w^i(1-w^2)^{p-1} \pmod p$, division by $(1+cw+w^2)^{p-1}$, invariant/anti-invariant extraction using $f^p \equiv f(t^p) \pmod p$ and evenness of $p-1$, column-filter compatibility $(1-s)^p \equiv 1-s^p \pmod p$, and diagonalization of $\Pi$ (eigenvalues $0$ once, $\pm 1$ each $(p-1)/2$ times).
   - Verified the role of $\epsilon = \chi_{-3}(p) \in \{\pm 1\}$: it enters ONLY via $Y \mapsto \epsilon Y$ in $F_0(\epsilon Y) F_1(\epsilon Y)^{(p-1)/2} F_{-1}(\epsilon Y)^{(p-1)/2}$. Since $\epsilon \in \mathbb{F}_p^\times$, root-freeness on $\mathbb{F}_p$ and unit leading coefficients are preserved for **both** split ($\epsilon = +1$) and inert ($\epsilon = -1$) primes.
   - **Independent exact rational polynomial identity check (`audit_pari_from_scratch.gp`):** Directly built exact rational scale-$p$ matrices (no modular shortcuts) and verified $\det(p^2 \mathcal{A}_p + Y \mathcal{B}_p) \equiv c_p F_0(\epsilon Y) F_1(\epsilon Y)^{(p-1)/2} F_{-1}(\epsilon Y)^{(p-1)/2} \pmod p$ as exact polynomials in $\mathbb{F}_p[Y]$ for `[4,1,1,1,1]` and `[6,1,1,1,1]` at both inert $p = 11$ ($\epsilon = -1$, dims $44, 66$) and split $p = 13$ ($\epsilon = +1$, dims $52, 78$): exact match with $c_p = 1$ in all four cases.
2. **Independent recomputation of witness $p = 83$ (and $p = 53$):**
   - From-scratch PARI/GP computation (`audit_pari_from_scratch.gp`) reproduced all three degree-26 polynomials mod 83 for `[28,5,1,2,3]` coefficient-for-coefficient against `explore28.log`:
     - Exact degrees over $\mathbb{Q}$ and $\mathbb{F}_{83}$: `(26, 26, 26)`.
     - Leading residues mod 83: `[79, 77, 80]` (all units).
     - Constant terms mod 83: `[4, 38, 20]` (all nonzero).
     - Product $G = F_0 F_1 F_{-1} \bmod 83$ of degree 78: $\gcd(G, G') = 1$, $\gcd(G, Y^{83} - Y) = 1$, brute-force check confirmed 0 roots in $\mathbb{F}_{83}$.
     - Irreducible factor degree partition (cycle type of $\operatorname{Frob}_{83}$): `(2, 2, 2, 4, 5, 7, 10, 22, 24)` — squarefree, zero 1-cycles.
   - Same exact verification passed for `[20,4,1,1,2]` at witness $p = 53$: degrees `(19, 19, 19)`, leading `[37, 42, 12]`, constants `[17, 22, 42]`, squarefree degree-57 product, cycle type `(2, 2, 3, 3, 4, 5, 6, 6, 9, 17)`.
3. **Two-chart valuation argument:**
   - For any good Chebotarev prime $p$ (avoiding the finite bad set) and any $x \in \mathbb{Q}$, let $Y = p^2 x$ and $R_p(Y) = \det(p^2 \mathcal{A}_p + Y \mathcal{B}_p) = p^{2n} \Delta_p(Y/p^2) \in \mathbb{Z}_{(p)}[Y]$ of exact degree $\le dp = 26p$.
   - Chart 1 ($v_p(Y) \ge 0$): $R_p(Y) \bmod p \ne 0$ because $F_\sigma(\epsilon Y) \bmod p$ has no root in $\mathbb{F}_p$.
   - Chart 2 ($v_p(Y) \le -1$): because $\deg R_p \le dp$ over $\mathbb{Q}$ and $r_{dp} \not\equiv 0 \pmod p$ (unit leading term from the product), $v_p(r_{dp} Y^{dp}) = dp \cdot v_p(Y) < k \cdot v_p(Y) \le v_p(r_k Y^k)$ for every $k < dp$, so $R_p(Y) \ne 0$ strictly by the ultrametric inequality. No condition on the denominator of $x$ is required.

**Result:** **PASS (Airtight).**

---

## Check 6: Gap & Formalization Verdict

- **Verdict:** **`CERTIFIED_WORLD_RECORD`**
- **Certified Bounds:**
  - Primary design `(28, 5, 1, 2, 3)`: $\mu(L(2, \chi_{-3})) < 10.19997$ (exact ratio $10.199960638\ldots$, vs prior record $12.839$).
  - Secondary design `(20, 4, 1, 1, 2)`: $\mu(L(2, \chi_{-3})) < 10.2232$ (exact ratio $10.223164412\ldots$).
- **Non-Fatal Editorial / Hardening Notes (Zero impact on validity or $\mu$):**
  1. **Citation fix:** Change "Theorem 1.1(i)" to "Theorem 1.2(i)" on lines 23 and 421 of `W3_A04_report.md` when citing Litsey `2612.00901v1` for `12.839`.
  2. **Explicit overflow checks:** In `cert.cpp`/`cert28.cpp`, `-ftrapv` does not reliably trap `__int128` overflow on Clang/Apple Silicon; replacing raw ops with `__builtin_{add,sub,mul}_overflow` (as in `audit_cert_overflow.cpp`) explicitly certifies 0 overflows (peak 121/127 bits).
  3. **Exposition note in §3:** Add one sentence noting $\deg F_{\pm 1} \le n_0 - g_0$ follows from $B_{2g-1-r} + \sigma B_{2g-r} = \sigma(B_r + \sigma B_{r+1})$ for $0 \le r < g$ (already verified computationally over $\mathbb{Q}$ for the witnesses).
  4. **Lean 4 formalization status:** As transparently disclosed by `W3_A04`, this is a computer-assisted mathematical proof, not yet Lean 4 kernel-checked. Notably, because Pillar 4 replaces a 4-sheeted Riemann–Hilbert curve with an elementary integer-arithmetic logarithmic-energy certificate (`cert28.cpp`, ~130 lines), Lean 4 formalization is structurally far simpler than Litsey's Catalan formalization.

---

## Independent Audit Artifacts Created (`/Users/computer/l2chi7_moonshot/wave3/W3_AUDIT_L3/`)

- [`audit_pillar4.py`](file:///Users/computer/l2chi7_moonshot/wave3/W3_AUDIT_L3/audit_pillar4.py): Exhaustive 65,537-entry log-table proof, octagon geometry check, independent `mpmath`/float64 energy & potential verification, and 50-digit final $\mu$ calculation.
- [`audit_cert_overflow.cpp`](file:///Users/computer/l2chi7_moonshot/wave3/W3_AUDIT_L3/audit_cert_overflow.cpp): Overflow-instrumented `__int128` certificate checker verifying both 20-row and 28-row trial files (0 overflows, peak 121/127 bits).
- [`audit_pillar2.py`](file:///Users/computer/l2chi7_moonshot/wave3/W3_AUDIT_L3/audit_pillar2.py): Exact `Fraction` piecewise-linear integrator verifying $\Lambda_3 = 1488.25 + 289\log 3$ and $\Lambda = 771.25 + 144\log 3$.
- [`audit_pari_from_scratch.gp`](file:///Users/computer/l2chi7_moonshot/wave3/W3_AUDIT_L3/audit_pari_from_scratch.gp): Zero-shared-code PARI/GP audit checking real-sheet cancellation quadrature, octagon contour quadrature, all 95 primes $p \le 500$ for both designs, exact mod-83 & mod-53 witnesses, and exact rational Frobenius polynomial determinant factorizations at split & inert primes.
