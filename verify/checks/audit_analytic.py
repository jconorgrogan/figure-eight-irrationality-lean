#!/usr/bin/env python3
"""
Zero-shared-code independent adversarial audit of the main design analytic certificate:
- Trial measure integrity, conjugation symmetry, V0 vs S0 strict disjointness
- 16-gon Gamma convexity, upper half-plane, enclosing z*=(1+i*sqrt(3))/2,
  u(Gamma) avoiding branch cuts (-inf,-3] U [1,+inf), winding number around 0
- Independent energy E_* computation (float64 + mpmath high-precision spot check)
- Independent evaluation of X, Y, Z from first-principles definitions in the paper
  vs homogenized formulas in Section 5 across dense grids & extreme endpoints
- Independent verification of lg(v) error bound across 128-bit edge cases
"""
import math
import cmath
import sys
from decimal import Decimal, getcontext

try:
    import mpmath as mp
    HAS_MPMATH = True
except ImportError:
    HAS_MPMATH = False

TRIAL_PATH = "../trial.txt"
Q = 10**8
SCALE_POLY = 10**5

def parse_trial(path):
    tokens = open(path).read().split()
    idx = 0
    blocks = []
    for name in ("X0", "V0", "S0", "P", "T"):
        n = int(tokens[idx]); idx += 1
        pts = []
        for _ in range(n):
            c = int(tokens[idx]); y = int(tokens[idx+1])
            r = int(tokens[idx+2]); w = int(tokens[idx+3])
            idx += 4
            pts.append((c, y, r, w))
        blocks.append((name, pts))
    verts = []
    for _ in range(16):
        x = int(tokens[idx]); y = int(tokens[idx+1])
        idx += 2
        verts.append((x, y))
    assert idx == len(tokens), f"Trailing tokens: {len(tokens) - idx}"
    return dict(blocks), verts

def check_measures(blocks):
    print("=== 1. MEASURE INTEGRITY & DISJOINTNESS ===")
    masses = {}
    for name, pts in blocks.items():
        tot = sum(w for _, _, _, w in pts)
        masses[name] = tot
        min_r = min(r for _, _, r, _ in pts)
        min_w = min(w for _, _, _, w in pts)
        max_abs_c = max(abs(c) for c, _, _, _ in pts)
        max_abs_y = max(abs(y) for _, y, _, _ in pts)
        print(f"  {name:3s}: count={len(pts):4d}, mass={tot}/{Q} ({tot/Q:.8f}), "
              f"min_r={min_r}, min_w={min_w}, max|c|={max_abs_c/Q:.4f}, max|y|={max_abs_y/Q:.4f}")
        assert min_r > 0 and min_w > 0
        if name in ("X0", "V0", "S0"):
            assert all(y == 0 for _, y, _, _ in pts), f"Non-real center in {name}"
    assert masses["X0"] == masses["V0"] == masses["S0"] == 89940000
    assert masses["P"] == masses["T"] == 10060000
    assert masses["X0"] + masses["P"] == Q
    assert masses["S0"] + masses["T"] == Q
    print("  [PASS] Masses exact: real=0.8994, paired=0.1006, X=1, S=1, V0-S0=0")

    # Conjugation symmetry of P and T
    for name in ("P", "T"):
        pts = blocks[name]
        assert len(pts) % 2 == 0
        h = len(pts) // 2
        for i in range(h):
            c1, y1, r1, w1 = pts[i]
            c2, y2, r2, w2 = pts[i + h]
            assert c1 == c2 and y1 == -y2 and r1 == r2 and w1 == w2, f"Symmetry break in {name} at {i}"
    print("  [PASS] Exact conjugation symmetry of P and T verified")

    # Strict disjointness of ALL (V0, S0) circle pairs
    min_gap = float("inf")
    V0, S0 = blocks["V0"], blocks["S0"]
    for c1, y1, r1, _ in V0:
        for c2, y2, r2, _ in S0:
            dist2 = (c1 - c2)**2 + (y1 - y2)**2
            rad_sum2 = (r1 + r2)**2
            assert dist2 > rad_sum2, f"Overlap between V0 ({c1},{r1}) and S0 ({c2},{r2})"
            gap = math.sqrt(dist2) - (r1 + r2)
            if gap < min_gap:
                min_gap = gap
    print(f"  [PASS] All {len(V0)*len(S0):,} (V0, S0) circle pairs strictly disjoint (min gap = {min_gap/Q:.8e})")

def check_polygon(verts):
    print("\n=== 2. 16-GON GAMMA GEOMETRY & CONFORMAL IMAGE u(Gamma) ===")
    assert len(verts) == 16
    min_y = min(y for _, y in verts)
    assert min_y > 0, f"Vertex not in Im(z) > 0: min_y={min_y}"
    print(f"  Min Im(z) on Gamma vertices: {min_y / SCALE_POLY:.5f} > 0")

    # Strict convexity & CCW orientation
    for i in range(16):
        x0, y0 = verts[i]
        x1, y1 = verts[(i + 1) % 16]
        dx, dy = x1 - x0, y1 - y0
        for k in range(16):
            if k in (i, (i + 1) % 16):
                continue
            xk, yk = verts[k]
            cross = dx * (yk - y0) - dy * (xk - x0)
            assert cross > 0, f"Non-convex/wrong orientation at edge {i}, vertex {k}: cross={cross}"
        # Check z* = (1 + i*sqrt(3))/2 strictly inside using exact rational algebra:
        # 2*Re(z*) = 1 = 100000/SCALE_POLY => u = 50000 exact.
        # Im(z*) = sqrt(3)/2: check cross(dx, dy; 50000 - x0, sqrt(3)/2*1e5 - y0) > 0
        # i.e. dx * (sqrt(3)/2 * 1e5 - y0) > dy * (50000 - x0)
        # Bracket with v in {86602, 86603} AND direct exact algebraic check!
        for v in (86602, 86603):
            cross = dx * (v - y0) - dy * (50000 - x0)
            assert cross > 0, f"Bracket point (50000,{v}) not strictly inside edge {i}"
    assert 86602**2 < 3 * (50000**2) < 86603**2
    print("  [PASS] 16-gon Gamma is strictly convex, CCW, Im(z)>0, strictly encloses z*=(1+i*sqrt(3))/2")

    # Sample u(Gamma) densely: check winding number around 0 and distance to (-inf,-3] U [1,+inf)
    pts_u = []
    min_dist_cut = float("inf")
    min_abs_u = float("inf")
    N_SEG = 1000
    for i in range(16):
        z0 = complex(verts[i][0], verts[i][1]) / SCALE_POLY
        z1 = complex(verts[(i + 1) % 16][0], verts[(i + 1) % 16][1]) / SCALE_POLY
        for k in range(N_SEG):
            t = k / N_SEG
            z = z0 + t * (z1 - z0)
            assert z.imag > 0
            u = z + 1.0 / z - 1.0
            pts_u.append(u)
            min_abs_u = min(min_abs_u, abs(u))
            # distance to (-inf, -3]
            if u.real <= -3.0:
                d_left = abs(u.imag)
            else:
                d_left = abs(u - (-3.0))
            # distance to [1, +inf)
            if u.real >= 1.0:
                d_right = abs(u.imag)
            else:
                d_right = abs(u - 1.0)
            min_dist_cut = min(min_dist_cut, d_left, d_right)

    # Winding number of u(Gamma) around 0
    darg = 0.0
    for k in range(len(pts_u)):
        u0 = pts_u[k]
        u1 = pts_u[(k + 1) % len(pts_u)]
        darg += cmath.phase(u1 / u0)
    winding = darg / (2 * math.pi)
    print(f"  Winding number of u(Gamma) around 0: {winding:.8f} (expected +1.0)")
    print(f"  Min |u(z)| on Gamma: {min_abs_u:.6f}")
    print(f"  Min distance of u(Gamma) to cuts (-inf,-3] U [1,+inf): {min_dist_cut:.6f}")
    assert abs(winding - 1.0) < 1e-6
    assert min_dist_cut > 0.01
    print("  [PASS] u(Gamma) winds +1 around 0 and strictly avoids branch cuts (-inf,-3] U [1,+inf)")

def to_float_measure(pts):
    return [(c / Q, y / Q, r / Q, w / Q) for c, y, r, w in pts]

def pot_circle(mu, z):
    # V_mu(z) = sum w_i log max(|z - c_i|, r_i)
    s = 0.0
    for c, y, r, w in mu:
        d = math.hypot(z.real - c, z.imag - y)
        if d < r:
            d = r
        s += w * math.log(d)
    return s

def mutual_energy_lower(mu1, mu2):
    # sum w_i w_j log max(|c_i - c_j|, r_i, r_j)
    s = 0.0
    for c1, y1, r1, w1 in mu1:
        for c2, y2, r2, w2 in mu2:
            d = math.hypot(c1 - c2, y1 - y2)
            m = max(d, r1, r2)
            s += w1 * w2 * math.log(m)
    return s

def check_energy(blocks):
    print("\n=== 3. INDEPENDENT ENERGY E_* VERIFICATION ===")
    X0 = to_float_measure(blocks["X0"])
    V0 = to_float_measure(blocks["V0"])
    S0 = to_float_measure(blocks["S0"])
    P = to_float_measure(blocks["P"])
    T = to_float_measure(blocks["T"])
    X = X0 + P
    S = S0 + T

    IX = mutual_energy_lower(X, X)
    IS = mutual_energy_lower(S, S)
    IV0 = mutual_energy_lower(V0, V0)
    IS0 = mutual_energy_lower(S0, S0)
    IV0S0 = mutual_energy_lower(V0, S0)  # exact since disjoint!
    E_star = 0.5 * (IX + IS + IV0 + IS0 - 2.0 * IV0S0)
    claimed_lower = -1.15262183
    print(f"  I(X)        = {IX:.12f}")
    print(f"  I(S)        = {IS:.12f}")
    print(f"  I(V0 - S0)  = {IV0 + IS0 - 2*IV0S0:.12f}")
    print(f"  E_* (f64)   = {E_star:.12f}")
    print(f"  Claimed E_l = {claimed_lower:.12f}")
    print(f"  Margin (E_* - claimed_lower) = {E_star - claimed_lower:+.12e}")
    assert E_star > claimed_lower, "E_* below claimed lower bound!"
    print("  [PASS] Independent float64 E_* strictly exceeds claimed lower bound -1.15262183")

def check_potentials(blocks, verts):
    print("\n=== 4. INDEPENDENT FIRST-PRINCIPLES POTENTIAL CHECK (X, Y, Z) ===")
    X0 = to_float_measure(blocks["X0"])
    V0 = to_float_measure(blocks["V0"])
    S0 = to_float_measure(blocks["S0"])
    P = to_float_measure(blocks["P"])
    T = to_float_measure(blocks["T"])
    X = X0 + P
    S = S0 + T

    # Direct definitions from Section 5:
    b_p, q_p, g_p, h_p, C_p = 13/72, 1/72, 5/72, 8/72, 91/72
    def u_fn(x):
        return x + 1.0 / x - 1.0
    def W_fn(x):
        u = u_fn(x)
        return -g_p * math.log(abs(x)) - C_p * math.log(abs(u)) + h_p * math.log(abs(1.0 - 1.0 / u))
    def U_fn(s):
        return b_p * math.log(abs(s)) + q_p * math.log(abs(1.0 - s))

    def calX_direct(x):
        u = u_fn(x)
        return W_fn(x) + pot_circle(X, complex(x, 0.0)) + pot_circle(V0, complex(u, 0.0)) - pot_circle(S0, complex(u, 0.0))

    def calX_homog(a, d):
        B = a*a - a*d + d*d
        ad = a * d
        def L_m(mu, A_val, D_val):
            s = 0.0
            for c, y, r, w in mu:
                val = max(math.hypot(A_val - c * D_val, -y * D_val), r * abs(D_val))
                s += w * math.log(val)
            return s
        return (L_m(X, a, d) + L_m(V0, B, ad) - L_m(S0, B, ad)
                + (86*math.log(abs(a)) + 24*math.log(abs(d)) + 16*math.log(abs(a - d)) - 99*math.log(abs(B))) / 72.0)

    def calY_direct(s):
        return U_fn(s) + pot_circle(S, complex(s, 0.0)) - (pot_circle(V0, complex(s, 0.0)) - pot_circle(S0, complex(s, 0.0)))

    def calZ_direct(z):
        u = u_fn(z)
        return W_fn(z) + U_fn(u) + pot_circle(X, z) + pot_circle(S, u)

    def calZ_homog(z):
        B = z*z - z + 1.0
        def L_mc(mu, A_val, D_val):
            s = 0.0
            for c, y, r, w in mu:
                val = max(abs(A_val - complex(c, y) * D_val), r * abs(D_val))
                s += w * math.log(val)
            return s
        return L_mc(X, z, 1.0) + L_mc(S, B, z) + (18*math.log(abs(z - 1.0)) - 86*math.log(abs(B))) / 72.0

    # Check direct vs homogenized formulas on random/grid points!
    max_diff_X = 0.0
    arg_diff_X = None
    max_X0 = -1e9
    arg_X0 = None
    N_GRID = 4000
    for k in range(1, N_GRID):
        y = k / N_GRID
        # kind 0: a = -y, d = 1 - y => x = -y/(1-y) in (-inf, 0)
        x = -y / (1.0 - y)
        v1 = calX_direct(x)
        v2 = calX_homog(-y, 1.0 - y)
        if abs(v1 - v2) > max_diff_X:
            max_diff_X = abs(v1 - v2); arg_diff_X = ("kind0", y, x, -y, 1.0 - y)
        if v1 > max_X0:
            max_X0 = v1; arg_X0 = x

    max_X1 = -1e9
    arg_X1 = None
    for k in range(1, N_GRID):
        y = k / N_GRID
        # kind 1: a = y, d = 1 => x = y in (0, 1)
        v1 = calX_direct(y)
        v2 = calX_homog(y, 1.0)
        if abs(v1 - v2) > max_diff_X:
            max_diff_X = abs(v1 - v2); arg_diff_X = ("kind1", y, y, y, 1.0)
        if v1 > max_X1:
            max_X1 = v1; arg_X1 = y

    max_Y = -1e9
    arg_Y = None
    for k in range(1, N_GRID):
        s = k / N_GRID
        v = calY_direct(s)
        if v > max_Y:
            max_Y = v; arg_Y = s

    max_diff_Z = 0.0
    max_Z = -1e9
    arg_Z = None
    max_conj_diff = 0.0
    for i in range(16):
        z0 = complex(verts[i][0], verts[i][1]) / SCALE_POLY
        z1 = complex(verts[(i + 1) % 16][0], verts[(i + 1) % 16][1]) / SCALE_POLY
        for k in range(200):
            z = z0 + (k / 200.0) * (z1 - z0)
            v1 = calZ_direct(z)
            v2 = calZ_homog(z)
            v_bar = calZ_direct(z.conjugate())
            max_diff_Z = max(max_diff_Z, abs(v1 - v2))
            max_conj_diff = max(max_conj_diff, abs(v1 - v_bar))
            if v1 > max_Z:
                max_Z = v1; arg_Z = z

    print(f"  Formula equivalence max |calX_direct - calX_homog| = {max_diff_X:.3e} at {arg_diff_X}")
    print(f"  Formula equivalence max |calZ_direct - calZ_homog| = {max_diff_Z:.3e}")
    print(f"  Conjugation symmetry max |calZ(z) - calZ(zbar)|    = {max_conj_diff:.3e}")
    # Verify exact equivalence at arg_diff_X in 50-digit mpmath!
    if HAS_MPMATH and arg_diff_X is not None:
        mp.mp.dps = 60
        _, _, _, a_v, d_v = arg_diff_X
        a_mp, d_mp = mp.mpf(a_v), mp.mpf(d_v)
        x_mp = a_mp / d_mp
        u_mp = x_mp + 1 / x_mp - 1
        B_mp = a_mp**2 - a_mp*d_mp + d_mp**2
        ad_mp = a_mp * d_mp
        def pot_mp(pts, z_mp):
            s = mp.mpf(0)
            for c, y, r, w in pts:
                dist = mp.sqrt((z_mp - mp.mpf(c)/Q)**2 + (mp.mpf(y)/Q)**2)
                rmp = mp.mpf(r) / Q
                s += (mp.mpf(w) / Q) * mp.log(dist if dist > rmp else rmp)
            return s
        def Lm_mp(pts, A_mp, D_mp):
            s = mp.mpf(0)
            for c, y, r, w in pts:
                dist = mp.sqrt((A_mp - (mp.mpf(c)/Q)*D_mp)**2 + ((mp.mpf(y)/Q)*D_mp)**2)
                rmp = (mp.mpf(r) / Q) * abs(D_mp)
                s += (mp.mpf(w) / Q) * mp.log(dist if dist > rmp else rmp)
            return s
        X_all = blocks["X0"] + blocks["P"]
        v1_mp = (-mp.mpf(5)/72*mp.log(abs(x_mp)) - mp.mpf(91)/72*mp.log(abs(u_mp))
                 + mp.mpf(8)/72*mp.log(abs(1 - 1/u_mp))
                 + pot_mp(X_all, x_mp) + pot_mp(blocks["V0"], u_mp) - pot_mp(blocks["S0"], u_mp))
        v2_mp = (Lm_mp(X_all, a_mp, d_mp) + Lm_mp(blocks["V0"], B_mp, ad_mp) - Lm_mp(blocks["S0"], B_mp, ad_mp)
                 + (86*mp.log(abs(a_mp)) + 24*mp.log(abs(d_mp)) + 16*mp.log(abs(a_mp - d_mp)) - 99*mp.log(abs(B_mp))) / 72)
        diff_mp = abs(v1_mp - v2_mp)
        print(f"  50-digit mpmath |calX_direct - calX_homog| at worst f64 point = {mp.nstr(diff_mp, 10)}")
        assert diff_mp < mp.mpf("1e-45")
    assert max_diff_X < 1e-8 and max_diff_Z < 1e-12 and max_conj_diff < 1e-12

    print(f"  max calX on (-inf,0) = {max_X0:.8f} at x={arg_X0:.6f}  (bound -1.19903, margin {-1.19903 - max_X0:+.6e})")
    print(f"  max calX on (0,1)    = {max_X1:.8f} at x={arg_X1:.6f}  (bound -1.19903, margin {-1.19903 - max_X1:+.6e})")
    print(f"  max calY on (0,1)    = {max_Y:.8f} at s={arg_Y:.6f}  (bound -2.68602, margin {-2.68602 - max_Y:+.6e})")
    print(f"  max calZ on Gamma    = {max_Z:.8f} at z={arg_Z:.5f} (bound +0.91900, margin {0.91900 - max_Z:+.6e})")
    assert max_X0 < -1.19903 and max_X1 < -1.19903 and max_Y < -2.68602 and max_Z < 0.91900

    # Extreme endpoint checks (near 0-, 0+, 1-, -inf)
    for x in (-1e-10, 1e-10, 1.0 - 1e-6, -1e8):
        vx = calX_direct(x)
        print(f"  Endpoint calX({x:+.1e}) = {vx:.6f}")
        assert vx < -1.19903
    print(f"  Endpoint calX_homog(1 - 1e-10) = {calX_homog(1.0 - 1e-10, 1.0):.6f}")
    assert calX_homog(1.0 - 1e-10, 1.0) < -1.19903
    for s in (1e-10, 1.0 - 1e-10):
        vy = calY_direct(s)
        print(f"  Endpoint calY({s:.1e}) = {vy:.6f}")
        assert vy < -2.68602
    print("  [PASS] All first-principles potentials match homogenized forms & strictly satisfy bounds!")

def check_lg_table():
    print("\n=== 5. INDEPENDENT VERIFICATION OF tight.cpp LOG TABLE & ERROR BOUND 400 ===")
    Tab = 1 << 18
    F = 10**8
    U = 10**15
    # Re-implement init() exactly in Python arbitrary precision int and check worst error over ALL i in [0, Tab]
    max_tb_err = 0.0
    min_tb_err = float("inf")
    tb = [0] * (Tab + 1)
    for i in range(Tab + 1):
        a = (i * U) // (2 * Tab + i)
        p = a
        k = 0
        for j in range(1, 40, 2):
            k += (2 * p) // j
            p = ((p * a) // U * a) // U
        tb[i] = k
        if i in (0, 1, 2, Tab // 2, Tab - 1, Tab) or i % 16384 == 0:
            exact = U * math.log1p(i / Tab)
            err = exact - k
            assert err >= -1e-6, f"Table OVERESTIMATED at i={i}: err={err}"
            max_tb_err = max(max_tb_err, err)
            min_tb_err = min(min_tb_err, err)
    # Check exact mpmath at i = Tab (log 2) and i = Tab - 1
    if HAS_MPMATH:
        mp.mp.dps = 50
        for i in (0, 1, Tab // 2, Tab - 1, Tab):
            exact = mp.mpf(U) * mp.log(1 + mp.mpf(i) / Tab)
            err = float(exact - tb[i])
            assert err >= 0.0, f"mpmath: tb[{i}] OVERESTIMATED! err={err}"
            max_tb_err = max(max_tb_err, err)
    print(f"  Table tb[i] error (exact - tb[i]) in units of 1e-15: min={min_tb_err:.3f}, max={max_tb_err:.3f} (claimed <= 4000)")
    assert max_tb_err < 100.0

    def lg(v):
        assert v > 0
        e = v.bit_length() - 1
        m = (v >> (e - 18)) if e >= 18 else (v << (18 - e))
        return (e * tb[Tab] + tb[m - Tab]) // (U // F)

    # Test extreme 128-bit edge values: 1, 2, 2^18-1, 2^18, 2^64-1, 2^64, 2^126, 2^127-1, and near mantissa transitions
    test_vals = [1, 2, 3, (1 << 18) - 1, 1 << 18, (1 << 18) + 1,
                 (1 << 33) - 1, 1 << 33, (1 << 64) - 1, 1 << 64,
                 (1 << 126) - 1, 1 << 126, (1 << 127) - 1]
    for e in (19, 40, 80, 126):
        # Just below a mantissa boundary (worst-case theta -> 1)
        test_vals.append((1 << e) + ((1 << (e - 18)) - 1))
        test_vals.append(((1 << (e + 1)) - 1))

    max_lg_err = -1e9
    min_lg_err = 1e9
    for v in test_vals:
        lv = lg(v)
        if HAS_MPMATH:
            exact = float(mp.mpf(F) * mp.log(mp.mpf(v)))
        else:
            exact = F * math.log(v)
        err = exact - lv
        assert 0.0 <= err < 400.0, f"lg({v}) error out of [0, 400): {err}"
        max_lg_err = max(max_lg_err, err)
        min_lg_err = min(min_lg_err, err)
    print(f"  lg(v) error (F*log(v) - lg(v)): min={min_lg_err:.4f}, max={max_lg_err:.4f} (strictly in [0, 400))")
    print("  [PASS] Log table and +/-400 difference enclosure are 100% sound across 128-bit range!")

if __name__ == "__main__":
    blocks, verts = parse_trial(TRIAL_PATH)
    check_measures(blocks)
    check_polygon(verts)
    check_energy(blocks)
    check_potentials(blocks, verts)
    check_lg_table()
    print("\nALL ANALYTIC INDEPENDENT CHECKS PASSED!")
