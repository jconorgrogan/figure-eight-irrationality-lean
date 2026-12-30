// Integer interval verifier, adapted from the independent W3_AUDIT_L3 checker.
// Requires the fixed design constants in the corresponding translation unit.
// Scalar input and subdivision coordinates fit in 64 bits by construction.
// All unbounded products and sums below use checked signed 128-bit operations.
#ifdef NDEBUG
#error "The verifier requires active assertions"
#endif
#include <algorithm>
#include <cassert>
#include <climits>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
#include <cstdlib>
using namespace std;

using I128 = __int128;
using U128 = unsigned __int128;
static_assert(sizeof(unsigned long long)*CHAR_BIT==64);
using L = long long;


static int max_bits_seen = 0;

inline void track_val(I128 x) {
    U128 ax = x < 0 ? U128(0) - U128(x) : U128(x);
    if (ax == 0) return;
    unsigned long long hi = (unsigned long long)(ax >> 64);
    int b = hi ? (128 - __builtin_clzll(hi)) : (64 - __builtin_clzll((unsigned long long)ax));
    if (b > max_bits_seen) max_bits_seen = b;
}

struct CI {
    I128 v;
    CI(I128 x = 0) : v(x) { track_val(x); }
};

inline CI operator+(CI a, CI b) {
    I128 r;
    if (__builtin_add_overflow(a.v, b.v, &r)) {
        cerr << "OVERFLOW in __int128 ADD!\n"; abort();
    }
    return CI(r);
}
inline CI operator-(CI a, CI b) {
    I128 r;
    if (__builtin_sub_overflow(a.v, b.v, &r)) {
        cerr << "OVERFLOW in __int128 SUB!\n"; abort();
    }
    return CI(r);
}
inline CI operator-(CI a) { return CI(0) - a; }
inline CI operator*(CI a, CI b) {
    I128 r;
    if (__builtin_mul_overflow(a.v, b.v, &r)) {
        cerr << "OVERFLOW in __int128 MUL!\n"; abort();
    }
    return CI(r);
}
inline CI operator/(CI a, CI b) {
    assert(b.v > 0); // every divisor is positive
    return CI(a.v / b.v);
}
inline bool operator<(CI a, CI b) { return a.v < b.v; }
inline bool operator<=(CI a, CI b) { return a.v <= b.v; }
inline bool operator>(CI a, CI b) { return a.v > b.v; }
inline bool operator>=(CI a, CI b) { return a.v >= b.v; }
inline bool operator==(CI a, CI b) { return a.v == b.v; }
inline bool operator!=(CI a, CI b) { return a.v != b.v; }

inline CI ab(CI a) { return a.v < 0 ? -a : a; }
inline CI sq(CI a) { return a * a; }
inline CI cmin(CI a, CI b) { return a.v < b.v ? a : b; }
inline CI cmax(CI a, CI b) { return a.v > b.v ? a : b; }

constexpr L Q = 100000000, G = 1 << 26, T = 1 << 16, F = 100000000, U = 1000000000000000LL;
CI tb[T + 1];

void init() {
    for (L i = 0; i <= T; i++) {
        CI a = CI(i) * CI(U) / CI(2 * T + i);
        CI p = a, k = 0;
        for (int j = 1; j <= 39; j += 2) {
            k = k + (CI(2) * p) / CI(j);
            p = ((p * a) / CI(U) * a) / CI(U);
        }
        tb[i] = k;
    }
}

CI lg(CI v) {
    assert(v.v > 0);
    auto hi = (unsigned long long)(U128(v.v) >> 64);
    int e = hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll((unsigned long long)v.v);
    int m = int(e >= 16 ? (v.v >> (e - 16)) : (v.v << (16 - e)));
    CI res = (CI(e) * CI(tb[T]) + CI(tb[m - T])) / CI(U / F);
    return res;
}
CI upper(CI v, CI d) { return lg(v) - lg(d) + 1600; }
CI lower(CI v, CI d) { return lg(v) - lg(d) - 1600; }

struct A { L c, r, w; };
using M = vector<A>;
M X, S, V;

void read_m(M& x) {
    int n; cin >> n; assert(cin && 0 < n && n < 5000); CI total = 0;
    while (n--) {
        A a; cin >> a.c >> a.r >> a.w;
        assert(cin && -40 * Q < a.c && a.c < 40 * Q && a.r > 0 && a.r < Q && a.w > 0 && a.w <= Q);
        total = total + a.w; x.push_back(a);
    }
    assert(total == Q);
}

CI self_e(const M& x) {
    CI a = 0;
    for (auto i : x) for (auto j : x)
        a = a + CI(i.w) * CI(j.w) * CI(lower(cmax(ab(CI(i.c) - CI(j.c)), CI(max(i.r, j.r))), CI(Q)));
    return a;
}
CI cross_e() {
    CI a = 0;
    for (auto i : V) for (auto j : S) {
        assert(ab(CI(i.c) - j.c) > CI(i.r) + j.r);
        a = a + CI(i.w) * CI(j.w) * CI(upper(ab(CI(i.c) - CI(j.c)), CI(Q)));
    }
    return a;
}

struct R {
    CI a, b;
    R(CI x = 0) : a(x), b(x) {}
    R(CI x, CI y) : a(x), b(y) { assert(x <= y); }
    CI hi() const { return cmax(ab(a), ab(b)); }
    CI lo() const { return (a <= CI(0) && b >= CI(0)) ? CI(0) : cmin(ab(a), ab(b)); }
};
R operator+(R x, R y) { return {x.a + y.a, x.b + y.b}; }
R operator-(R x, R y) { return {x.a - y.b, x.b - y.a}; }
R operator*(R x, R y) {
    CI a = x.a * y.a, b = x.a * y.b, c = x.b * y.a, d = x.b * y.b;
    return {cmin(cmin(a, b), cmin(c, d)), cmax(cmax(a, b), cmax(c, d))};
}

struct Split {};
CI potential(const M& mu, R a, R d, CI den, bool neg = false) {
    CI sum = 0;
    for (auto i : mu) {
        R z = a * CI(Q) - d * CI(i.c);
        CI r = neg ? cmax(z.lo(), d.lo() * CI(i.r)) : cmax(z.hi(), d.hi() * CI(i.r));
        if (r == CI(0)) throw Split{};
        sum = sum + CI(i.w) * CI(neg ? -lower(r, den * CI(Q)) : upper(r, den * CI(Q)));
    }
    return sum;
}

constexpr int C0=N0+B0+Q0+G0, Htot=C0+H0_p;

CI bound(int kind, L left, L right) {
    R y(left, right);
    if (kind == 2) {
        CI ext = (CI(Q) * (CI(B0) * CI(upper(y.hi(), G)) + CI(Q0) * CI(upper((R(G) - y).hi(), G)))) / CI(N0) + CI(1);
        return CI(2) * potential(S, y, R(G), G) + potential(V, y, R(G), G, true) + ext;
    }
    R a = kind == 0 ? R(0) - y : y;
    R d = kind == 0 ? R(G) - y : R(G);
    R e = a * d;
    R B = a * a - e + d * d;
    if (B.lo() == CI(0)) throw Split{};
    CI g2 = CI(G) * CI(G);
    CI num = CI(C0 - G0) * CI(upper(a.hi(), G))
           + CI(C0 + G0 - N0) * CI(upper(d.hi(), G))
           + CI(2 * H0_p) * CI(upper((a - d).hi(), G))
           - CI(Htot) * CI(lower(B.lo(), g2));
    CI ext = (CI(Q) * num) / CI(N0) + CI(1);
    return potential(X, a, d, G) + potential(V, B, e, g2) + potential(S, B, e, g2, true) + ext;
}

int counts[4] = {};
void verify(int k, L l, L r, L limit) {
    ++counts[k];
    try {
        if (bound(k,l,r) <= CI(Q)*limit) return;
    } catch (const Split&) {} // an interval contains a possible logarithmic pole
    if (r-l <= 1) { cerr << "real grid exhausted\n"; exit(1); }
    verify(k, l, (l + r) / 2, limit);
    verify(k, (l + r) / 2, r, limit);
}

struct Z { R a, b; };
Z operator-(Z x, Z y) { return {x.a - y.a, x.b - y.b}; }
Z operator*(Z x, CI k) { return {x.a * k, x.b * k}; }
Z operator*(Z x, Z y) { return {x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a}; }

CI norm_z(Z x, bool up, CI div = 1) {
    auto r = [&](R z) { return up ? (z.hi() + div - CI(1)) / div : z.lo() / div; };
    return sq(r(x.a)) + sq(r(x.b));
}

CI cp(const M& mu, Z a, Z d, CI den) {
    CI sum = 0;
    for (auto i : mu) {
        CI m = cmax(norm_z(a * CI(Q) - d * CI(i.c), true, Q), norm_z(d * CI(i.r), true, Q));
        sum = sum + CI(i.w) * CI(upper(m, sq(den)));
    }
    return sum;
}

constexpr L J = 1 << 19, H = 1000 * J;
void paired(L a, L b, L c, L d, L limit) {
    ++counts[3];
    Z z{{min(a, c), max(a, c)}, {min(b, d), max(b, d)}}, one{R(H), R(0)};
    CI h2 = CI(H) * CI(H);
    Z B = z * z - z * CI(H) - Z{R(-h2), R(0)};
    if (norm_z(B, false) > CI(0)) {
        CI c1 = 2 * (H0_p + Q0);
        CI c2 = Htot - B0;
        CI c3 = N0 - 2 * G0;
        CI W = cp(S, B, z * CI(H), h2)
             + ((CI(Q) * (c1 * CI(upper(norm_z(z - one, true), h2))
                        - c2 * CI(lower(norm_z(B, false), sq(h2))))) / CI(N0) + CI(1));
        CI br1 = cp(X, z, one, H);
        CI br2 = cp(X, one, z, H) - ((CI(Q) * c3 * CI(lower(norm_z(z, false), h2))) / CI(N0) - CI(1));
        CI v = W + cmax(br1, br2);
        if (v <= CI(2) * CI(Q) * CI(limit)) return;
    }
    if (max(llabs(a-c),llabs(b-d)) <= 750) {
        cerr << "contour grid exhausted\n"; exit(1);
    }
    assert((a + c) % 2 == 0 && (b + d) % 2 == 0);
    paired(a, b, (a + c) / 2, (b + d) / 2, limit);
    paired((a + c) / 2, (b + d) / 2, c, d, limit);
}

int main() {
    init(); read_m(X); read_m(V); read_m(S);
    cin >> ws;
    assert(cin.eof());
    CI E = self_e(X) + self_e(V) + CI(2)*self_e(S) - CI(2)*cross_e();
    CI truncE = E / (CI(2)*Q*Q);
    assert(truncE == expectedE);
    for (int k=0;k<3;++k) verify(k,0,G,k==2 ? limitY : limitX);
    L x[] = {1240, 1023, 500, -23, -240, -23, 500, 1023, 1240};
    L y[] = {1140, 1663, 1880, 1663, 1140, 617, 400, 617, 1140};
    for (int k = 0; k < 8; k++) paired(J * x[k], J * y[k], J * x[k + 1], J * y[k + 1], limitZ);
    const CI decay=(truncE-1-limitX-limitY)*N0*N0;
    const CI radius=(CI(limitZ)-limitX-limitY)*N0;
    assert(decay==expectedD && radius==expectedR);
    cout << "n0=" << N0 << " E_trunc=" << expectedE << " nodes";
    for (int i=0;i<4;++i) {
        assert(counts[i]==expectedCounts[i]);
        cout << " " << counts[i];
    }
    cout << "\nD*1e8=" << expectedD << " rho*1e8=" << expectedR
         << " overflows=0 peak_bits=" << max_bits_seen << "/127\n";
}
