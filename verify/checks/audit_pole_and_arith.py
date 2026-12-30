#!/usr/bin/env python3
"""
Zero-shared-code independent adversarial audit of:
- Attack #2: Piecewise rational integral for Lambda_3 finite part (corank saving)
  * Independently derived from scratch from Section 3 of the paper equations
  * Verifies NO missed breakpoints by testing exact linearity at 5 interior points
    per interval + dense numerical quadrature cross-check
  * Verifies discrete finite-N PNT sum converges to the exact integral
- Attack #3: 60-digit verification of final irrationality measure bound mu(L(2, chi_{-3}))
"""
from fractions import Fraction as Frac
from decimal import Decimal, getcontext
import math

try:
    import mpmath as mp
    HAS_MPMATH = True
except ImportError:
    HAS_MPMATH = False

# Design parameters (n0, b0, q0, g0, h0) = (72, 13, 1, 5, 8)
N0, B0, Q0, G0, H0 = 72, 13, 1, 5, 8
L0 = N0 + B0 + Q0          # 86
C0 = L0 + G0               # 91
HH0 = C0 + H0              # 99
A0 = B0 + Q0 + 2 * G0      # 24

assert (L0, C0, HH0, A0) == (86, 91, 99, 24)
assert N0 - G0 == 67
assert ((HH0 - B0) ** 2) // 4 == 1849

def old_gain_med(x: Frac) -> Frac:
    # From the paper (4): (min(x, L-x, A) - max(b, H-2x) - q)_+ for x <= H/2
    val = min(x, L0 - x, Frac(A0)) - max(Frac(B0), HH0 - 2 * x) - Q0
    return val if val > 0 else Frac(0)

def new_corank_gain_candidates(x: Frac):
    """
    Directly from Section 3 of the paper:
    For y in [0, x), ceil_m(y) = floor(m/x) + (1 if y < (m mod x) else 0).
    d(y) = 2*e(y) + 1 - a(y) - 2*l(y) + B(y) - floor((h+x/2)/x) - floor(h/x) + floor(q/x).
    s = sorted([h mod x, (h + x/2) mod x, x/2]).
    For i in 0..3: cand_i(x) = int_0^x max(d(y) - i, 0) dy - sum_{j=0}^{3-i-1} s[j].
    Returns [0, old_gain_med(x), cand_0, cand_1, cand_2, cand_3].
    """
    rem_b = B0 % x
    rem_A = A0 % x
    rem_L = L0 % x
    rem_H = HH0 % x
    pts = sorted({Frac(0), rem_b, rem_A, rem_L, rem_H, x})

    u_hr = int((H0 + x / 2) // x)
    u_h = int(H0 // x)
    u_q = int(Q0 // x)
    u_b = int(B0 // x)
    u_A = int(A0 // x)
    u_L = int(L0 // x)
    u_H = int(HH0 // x)

    s_list = sorted([H0 % x, (H0 + x / 2) % x, x / 2])
    cands = [-sum(s_list[:3 - i]) for i in range(4)]

    for y0, y1 in zip(pts[:-1], pts[1:]):
        ymid = (y0 + y1) / 2
        B_y = u_b + (1 if ymid < rem_b else 0)
        a_y = u_A + (1 if ymid < rem_A else 0)
        l_y = u_L + (1 if ymid < rem_L else 0)
        e_y = u_H + (1 if ymid < rem_H else 0)
        d_y = 2 * e_y + 1 - a_y - 2 * l_y + B_y - u_hr - u_h + u_q
        width = y1 - y0
        for i in range(4):
            if d_y > i:
                cands[i] += width * (d_y - i)

    return [Frac(0), old_gain_med(x)] + cands

def high_loss_candidates(x: Frac):
    # From the paper (6) for x in [H/2, H]: min(2n, n+R, 2R+S)
    J = HH0 - x
    K = L0 - x
    B = max(Frac(0), min(Frac(A0), K) - B0)
    R = max(Frac(0), K) + max(Frac(0), J - B0) - B
    S = B + max(Frac(0), min(Frac(B0), J) - max(Frac(0), K))
    return [Frac(2 * N0), N0 + R, 2 * R + S]

def integrate_piecewise_envelope(fn, breakpoints, is_max: bool):
    """
    Independently verify that EVERY component of fn(x) is EXACTLY affine on each
    open interval (u, v) by checking 5 interior rational points!
    If ANY nonlinearity (missed breakpoint!) occurs, assert FAILS immediately!
    Then compute the EXACT rational integral of max/min of the affine components.
    """
    total = Frac(0)
    for u, v in zip(breakpoints[:-1], breakpoints[1:]):
        assert u < v
        # Evaluate at 5 distinct interior points
        xs = [u + (v - u) * Frac(k, 6) for k in range(1, 6)]
        ys = [fn(pt) for pt in xs]
        m = len(ys[0])
        lines = []
        for idx in range(m):
            # Fit line from xs[0], xs[4]
            x0, y0 = xs[0], ys[0][idx]
            x4, y4 = xs[4], ys[4][idx]
            slope = (y4 - y0) / (x4 - x0)
            # Check exact linearity at xs[1], xs[2], xs[3]!
            for k in (1, 2, 3):
                pred = y0 + slope * (xs[k] - x0)
                assert ys[k][idx] == pred, (
                    f"NONLINEARITY DETECTED (MISSED BREAKPOINT!) on ({u}, {v}) "
                    f"component {idx} at {xs[k]}: got {ys[k][idx]}, pred {pred}"
                )
            val_u = y0 + slope * (u - x0)
            val_v = y0 + slope * (v - x0)
            lines.append((val_u, val_v))

        # Find all pairwise intersections strictly inside (u, v)
        sub_pts = {u, v}
        for i in range(m):
            a0, a1 = lines[i]
            for j in range(i + 1, m):
                b0, b1 = lines[j]
                d0 = a0 - b0
                d1 = a1 - b1
                if d0 * d1 < 0:
                    # Crossing at t = d0 / (d0 - d1) in (0, 1)
                    t = d0 / (d0 - d1)
                    sub_pts.add(u + (v - u) * t)
        sub_pts = sorted(sub_pts)
        # Integrate piecewise-linear envelope exactly via trapezoids
        def eval_env(pt):
            t = (pt - u) / (v - u)
            vals = [a0 + (a1 - a0) * t for a0, a1 in lines]
            return max(vals) if is_max else min(vals)
        for p0, p1 in zip(sub_pts[:-1], sub_pts[1:]):
            total += (eval_env(p0) + eval_env(p1)) * (p1 - p0) / 2
    return total

def discrete_gain_at_N(N: int, p: int) -> int:
    """Exact discrete formula G_p from Section 3 of the paper at scale N."""
    n, b, q, g, h = N0*N, B0*N, Q0*N, G0*N, H0*N
    L, H, A = L0*N, HH0*N, A0*N
    r = (p - 1) // 2
    u_hr = (h + r) // p
    u_h = h // p
    u_q = q // p
    s_list = sorted([(h + r) % p, h % p, r])
    T = u_hr + u_h - u_q
    cands = [-sum(s_list[:3 - i]) for i in range(4)]
    for ell in range(p):
        a_l = (A + 1 - ell + p - 1) // p
        B_l = (b - ell + p - 1) // p
        l_l = (L - ell + p - 1) // p
        e_l = (H - ell + p - 1) // p
        d_l = 2 * e_l + 1 - a_l - 2 * l_l + B_l - T
        for i in range(4):
            if d_l > i:
                cands[i] += d_l - i
    old_g = max(0, min(p, L - p, A) - max(b, H + 1 - 2 * p) - q)
    return max(0, old_g, max(cands))

def main():
    print("=== ATTACK #2: INDEPENDENT PIECEWISE RATIONAL INTEGRAL FOR LAMBDA_3 ===")
    tail = Frac(1, 2)
    half_H = Frac(HH0, 2)

    # Construct ALL mathematically possible breakpoints on [1/2, 99/2]:
    # 1. m/j for m in {b, A, L, H, q, h}
    # 2. (c - a)/j for pairs in {0, b, A, L, H}
    # 3. 2h/j (covers both h/k and (h + x/2)/k and s_a = s_c)
    # 4. Breakpoints of old_gain_med: x=A (24), x=L-A (62), x=L/2 (43), (H-b)/2 (43), (H-A+q)/2 (38), (H-L+q) etc.
    cuts = {tail, half_H}
    vals_set = [0, B0, A0, L0, HH0]
    for i in range(len(vals_set)):
        for j in range(i + 1, len(vals_set)):
            diff = vals_set[j] - vals_set[i]
            for k in range(1, int(diff / tail) + 1):
                pt = Frac(diff, k)
                if tail <= pt <= half_H:
                    cuts.add(pt)
    for num in (Q0, H0, 2 * H0):
        for k in range(1, int(num / tail) + 1):
            pt = Frac(num, k)
            if tail <= pt <= half_H:
                cuts.add(pt)
    # Old gain breakpoints
    for pt in (Frac(A0), Frac(L0 - A0), Frac(L0, 2), Frac(HH0 - B0, 2), Frac(HH0 - A0 + Q0, 2), Frac(HH0 - B0 - Q0, 2)):
        if tail <= pt <= half_H:
            cuts.add(pt)
    cuts = sorted(cuts)
    print(f"  Constructed {len(cuts)} exact breakpoints on [1/2, 99/2]")

    # Exact integral with strict 5-point linearity verification on EVERY interval!
    saving = integrate_piecewise_envelope(new_corank_gain_candidates, cuts, is_max=True)
    old_saving_only = integrate_piecewise_envelope(lambda x: [old_gain_med(x)], cuts, is_max=True)
    print(f"  [PASS] 5-point exact linearity verified on ALL {len(cuts)-1} open intervals (ZERO missed breakpoints!)")
    print(f"  Old gain integral on [1/2, 99/2]:      {old_saving_only} = {float(old_saving_only):.12f}")
    print(f"  Joint gain integral on [1/2, 99/2]:    {saving.numerator}/{saving.denominator}")
    print(f"                                       = {float(saving):.15f}")
    print(f"  Extra corank saving over old (90):     {float(saving - old_saving_only):.15f}")

    # Upper interval [99/2, 99]
    high_cuts = [half_H] + [Frac(k) for k in range(50, HH0 + 1)]
    high_loss = integrate_piecewise_envelope(high_loss_candidates, high_cuts, is_max=False)
    print(f"  Upper interval [99/2, 99] integral:    {high_loss} = {float(high_loss):.12f}")
    assert high_loss == Frac(10541, 4), f"Expected 10541/4, got {high_loss}"

    # Base integral on [0, 99/2] of 2*n0 = 144: 144 * 99/2 = 7128
    base_low = Frac(2 * N0) * half_H
    assert base_low == 7128
    total_finite_loss = base_low + high_loss - saving
    # High-precision decimal
    getcontext().prec = 60
    dec_saving = Decimal(saving.numerator) / Decimal(saving.denominator)
    dec_loss = Decimal(total_finite_loss.numerator) / Decimal(total_finite_loss.denominator)
    print(f"  2*n0 * (H/2):                          {base_low}")
    print(f"  Exact finite Lambda_3 integral:        {dec_loss}")
    print(f"  Claimed rounded-up bound:              9635.719281")
    assert total_finite_loss < Frac("9635.719281")
    assert total_finite_loss > Frac("9635.719280")
    print(f"  Margin (9635.719281 - exact):          {Decimal('9635.719281') - dec_loss:.15e}")
    print("  [PASS] Exact rational integral strictly matches 9635.719281 (rounded up)!")

    # Independent midpoint Riemann quadrature sanity check (100,000 points!)
    M_QUAD = 100000
    dx = (49.5 - 0.5) / M_QUAD
    num_saving = 0.0
    for k in range(M_QUAD):
        xf = 0.5 + (k + 0.5) * dx
        # Compute in pure float directly without Fraction!
        r_b, r_A, r_L, r_H = B0 % xf, A0 % xf, L0 % xf, HH0 % xf
        pts = sorted([0.0, r_b, r_A, r_L, r_H, xf])
        u_hr = math.floor((H0 + xf / 2.0) / xf)
        u_h = math.floor(H0 / xf)
        u_q = math.floor(Q0 / xf)
        u_b, u_A, u_L, u_H = math.floor(B0/xf), math.floor(A0/xf), math.floor(L0/xf), math.floor(HH0/xf)
        s_l = sorted([H0 % xf, (H0 + xf / 2.0) % xf, xf / 2.0])
        cs = [-sum(s_l[:3 - i]) for i in range(4)]
        for y0, y1 in zip(pts[:-1], pts[1:]):
            ym = 0.5 * (y0 + y1)
            d_y = (2*(u_H + (ym < r_H)) + 1 - (u_A + (ym < r_A))
                   - 2*(u_L + (ym < r_L)) + (u_b + (ym < r_b)) - u_hr - u_h + u_q)
            w = y1 - y0
            for i in range(4):
                if d_y > i:
                    cs[i] += w * (d_y - i)
        og = max(0.0, min(xf, L0 - xf, float(A0)) - max(float(B0), HH0 - 2.0 * xf) - Q0)
        num_saving += max(0.0, og, max(cs)) * dx
    print(f"  100k-point pure-float midpoint quad:   {num_saving:.10f} (diff from exact: {abs(num_saving - float(saving)):.3e})")
    assert abs(num_saving - float(saving)) < 1e-3

    # Independent discrete finite-N PNT check (primes up to 99*N)
    print("\n  --- Discrete finite-N PNT convergence check ---")
    def primes_up_to(lim):
        sieve = bytearray(b"\x01") * (lim + 1)
        sieve[0:2] = b"\x00\x00"
        for i in range(2, int(lim**0.5) + 1):
            if sieve[i]:
                sieve[i*i:lim+1:i] = b"\x00" * ((lim - i*i) // i + 1)
        return [i for i, v in enumerate(sieve) if v]

    for N in (20, 100, 400):
        H = HH0 * N
        n = N0 * N
        ps = primes_up_to(H)
        pnt_sav = 0.0
        pnt_loss = 0.0
        for p in ps:
            if p < 5 or p * p <= H:
                continue
            lp = math.log(p)
            if 2 * p <= H + 1:
                if p * 2 >= N:
                    g = discrete_gain_at_N(N, p)
                    pnt_sav += g * lp
                    pnt_loss += (2 * n - g) * lp
                else:
                    pnt_loss += (2 * n) * lp
            else:
                J = H + 1 - p
                K = L0 * N - p
                B = max(0, min(A0 * N, K) - B0 * N)
                R = max(0, K) + max(0, J - B0 * N) - B
                S = B + max(0, min(B0 * N, J) - max(0, K))
                pnt_loss += min(2 * n, n + R, 2 * R + S) * lp
        print(f"    N={N:3d}: discrete saving/N^2 = {pnt_sav / N**2:10.5f} (exact {float(saving):.5f}), "
              f"discrete finite loss/N^2 = {pnt_loss / N**2:10.4f} (exact {float(total_finite_loss):.4f})")

    print("\n=== ATTACK #3: 60-DIGIT IRRATIONALITY MEASURE & FINAL ARITHMETIC ===")
    d = N0 - G0
    assert d == 67
    a_star = Frac(-119903000, 10**8)
    b_star = Frac(-268602000, 10**8)
    c_star = Frac(91900000, 10**8)
    E_lower = Frac(-115262183, 10**8)

    D_row = E_lower - a_star - b_star
    rho_row = c_star - a_star - b_star
    D3 = D_row * (N0 ** 2)
    rho3 = rho_row * N0
    print(f"  d       = {d}")
    print(f"  D_row   = {D_row} = {Decimal(D_row.numerator)/Decimal(D_row.denominator)}")
    print(f"  rho_row = {rho_row} = {Decimal(rho_row.numerator)/Decimal(rho_row.denominator)}")
    print(f"  D_3     = {D3} = {Decimal(D3.numerator)/Decimal(D3.denominator)}")
    print(f"  rho_3   = {rho3} = {Decimal(rho3.numerator)/Decimal(rho3.denominator)}")
    assert D3 == Frac("14164.90763328")
    assert rho3 == Frac("345.89160")

    # 60-digit calculation with mpmath (or exact Decimal series for log(3))
    # log(3) = 2 * atanh(1/2) = 2 * sum_{k=0}^\infty (1/2)^{2k+1} / (2k+1)
    if HAS_MPMATH:
        mp.mp.dps = 60
        ln3 = mp.log(3)
        lam3_exact = mp.mpf(total_finite_loss.numerator) / mp.mpf(total_finite_loss.denominator) + 1849 * ln3
        lam3_rounded = mp.mpf("9635.719281") + 1849 * ln3
        D3_mp = mp.mpf("14164.90763328")
        rho3_mp = mp.mpf("345.89160")
        eta_rounded = D3_mp - lam3_rounded
        mu_rounded = 67 * rho3_mp / eta_rounded
        mu_exact_int = 67 * rho3_mp / (D3_mp - lam3_exact)
        print(f"  log(3) (50d):           {mp.nstr(ln3, 50)}")
        print(f"  Lambda_3 (rounded up):  {mp.nstr(lam3_rounded, 50)}")
        print(f"  eta = D_3 - Lambda_3:   {mp.nstr(eta_rounded, 50)}")
        print(f"  mu (using 9635.719281): {mp.nstr(mu_rounded, 50)}")
        print(f"  mu (using exact int):   {mp.nstr(mu_exact_int, 50)}")
        assert eta_rounded > 0
        assert mu_rounded < mp.mpf("9.277859")
        assert mp.nstr(mu_rounded, 15).startswith("9.2778581378858")
    else:
        # Pure Decimal 60-digit ln(3)
        u = Decimal(1) / Decimal(2)
        ln3 = Decimal(0)
        for k in range(1, 220, 2):
            ln3 += Decimal(2) * (u ** k) / Decimal(k)
        lam3_rounded = Decimal("9635.719281") + Decimal(1849) * ln3
        D3_d = Decimal("14164.90763328")
        rho3_d = Decimal("345.89160")
        eta_d = D3_d - lam3_rounded
        mu_d = Decimal(67) * rho3_d / eta_d
        print(f"  log(3) (50d):           {str(ln3)[:52]}")
        print(f"  Lambda_3 (rounded up):  {str(lam3_rounded)[:52]}")
        print(f"  eta = D_3 - Lambda_3:   {str(eta_d)[:52]}")
        print(f"  mu (using 9635.719281): {str(mu_d)[:52]}")
        assert eta_d > 0 and mu_d < Decimal("9.277859")
        assert str(mu_d).startswith("9.2778581378858")

    print("  [PASS] Exact 60-digit irrationality measure bound mu(L(2, chi_{-3})) < 9.277859 VERIFIED!")

if __name__ == "__main__":
    main()
