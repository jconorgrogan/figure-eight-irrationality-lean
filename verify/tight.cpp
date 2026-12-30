// Explicitly checks EVERY __int128 add/sub/mul against overflow (does NOT rely on -ftrapv for __int128)
// and records peak bit width of all intermediate values.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
#include <cstdlib>
using namespace std;

using I128 = __int128_t;
using U128 = __uint128_t;
using L = long long;

static const U128 I128_MAX_U = (U128(1) << 127) - 1;
static U128 peak=0;
inline void track_val(I128 x) {
    U128 ax = x<0 ? U128(0)-U128(x) : U128(x);
    peak=max(peak,ax);
}

struct CI {
    I128 v;
    CI(I128 x = 0) : v(x) {}
};

inline CI operator+(CI a, CI b) {
    I128 r;
    if (__builtin_add_overflow(a.v, b.v, &r)) {
        cerr << "OVERFLOW in __int128 ADD!\n"; abort();
    }
    track_val(r);return CI(r);
}
inline CI operator-(CI a, CI b) {
    I128 r;
    if (__builtin_sub_overflow(a.v, b.v, &r)) {
        cerr << "OVERFLOW in __int128 SUB!\n"; abort();
    }
    track_val(r);return CI(r);
}
inline CI operator-(CI a) {
    if (a.v == -I128(I128_MAX_U) - 1) { cerr << "OVERFLOW in NEG!\n"; abort(); }
    return CI(-a.v);
}
inline CI operator*(CI a, CI b) {
    I128 r;
    if (__builtin_mul_overflow(a.v, b.v, &r)) {
        cerr << "OVERFLOW in __int128 MUL!\n"; abort();
    }
    track_val(r);return CI(r);
}
inline CI operator/(CI a, CI b) {
    assert(b.v != 0);
    assert(b.v>0); return CI(a.v / b.v);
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

constexpr L Q = 100000000, G = 1LL << 33, Tab = 1 << 18, F = 100000000, U = 1000000000000000LL;
L tb[Tab + 1];

void init() {
    for (L i = 0; i <= Tab; i++) {
        CI a = CI(i) * CI(U) / CI(2 * Tab + i);
        CI p = a, k = 0;
        for (int j = 1; j <= 39; j += 2) {
            k = k + (CI(2) * p) / CI(j);
            p = ((p * a) / CI(U) * a) / CI(U);
        }
        tb[i] = (L)k.v;
    }
}

L lg(CI v) {
    assert(v.v > 0);
    auto hi = (unsigned long long)(U128(v.v) >> 64);
    int e = hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll((unsigned long long)v.v);
    int m = int(e >= 18 ? (v.v >> (e - 18)) : (v.v << (18 - e)));
    CI res = (CI(e) * CI(tb[Tab]) + CI(tb[m - Tab])) / CI(U / F);
    return (L)res.v;
}
L upper(CI v, CI d) { return lg(v) - lg(d) + 400; }
L lower(CI v, CI d) { return lg(v) - lg(d) - 400; }

struct A { L c,y,r,w; };
using M = vector<A>;
M X,V,S,P,T;
L read_m(M& x,bool real) {
    int n; cin >> n; assert(cin && 0 < n && n < 5000); L total = 0;
    while (n--) {
        A a; cin >> a.c >> a.y >> a.r >> a.w;
        assert(cin && ab(a.c)<CI(40*Q) && ab(a.y)<CI(40*Q) && a.r>0 && a.r<Q && a.w>0 && a.w<=Q);
        if(real)assert(a.y==0);
        total+=a.w;x.push_back(a);
    }
    return total;
}
M cat(M a,const M& b){a.insert(a.end(),b.begin(),b.end());return a;}
// All logarithms of squared distances. E2 returns twice the mutual energy.
CI E2(const M& x,const M& y,bool cross=false){
    CI a=0;
    for(auto i:x)for(auto j:y){
        CI r=sq(CI(i.c)-j.c)+sq(CI(i.y)-j.y);
        if(cross)assert(r>sq(CI(i.r)+j.r));
        r=cmax(r,sq(max(i.r,j.r)));
        a=a+CI(i.w)*j.w*(cross ? upper(r,sq(Q)) : lower(r,sq(Q)));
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

// Real centres, homogeneous, return upper bound in units 1/(Q F).
CI pot(const M& mu, R a,R d,CI den,bool neg=false,L shift=0){
    CI sum=0;L base=lg(den*Q);
    R v=a*CI(Q);
    for(auto i:mu){
        CI k=i.c-shift;
        R z=k<CI(0)?R(v.a-d.a*k,v.b-d.b*k):R(v.a-d.b*k,v.b-d.a*k);
        CI r=neg?cmax(z.lo(),d.lo()*i.r):cmax(z.hi(),d.hi()*i.r);
        if(r==CI(0))return CI(1000)*Q*F;
        L u=lg(r)-base;
        sum=sum+CI(i.w)*((neg?-u:u)+400);
    }
    return sum;
}
// Complex centres evaluated at real argument with d=1. Return double.
CI pairReal(const M& mu,R a){
    CI sum=0;
    R v=a*CI(Q);
    for(auto i:mu){
        R z=v-R(CI(G)*i.c);
        CI r=cmax(sq(z.hi())+sq(CI(G)*i.y),sq(CI(G)*i.r));
        sum=sum+CI(i.w)*upper(r,sq(CI(G)*Q));
    }
    return sum;
}
CI bound(int kind,L l,L r){
    R y(l,r);
    if(kind==2){
        CI ext=CI(Q)*(CI(13)*upper(y.hi(),G)+upper((R(G)-y).hi(),G))/72+1;
        return CI(2)*(CI(2)*pot(S,y,R(G),G)+pot(V,y,R(G),G,true)+ext)+pairReal(T,y);
    }
    R a=kind==0?R(0)-y:y,d=kind==0?R(G)-y:R(G);
    R e=a*d,B=a*a-e+d*d;
    if(B.lo()==CI(0))return CI(1000)*F*Q;
    CI g2=sq(G);
    CI num=CI(86)*upper(a.hi(),G)+CI(24)*upper(d.hi(),G)+CI(16)*upper((a-d).hi(),G)-CI(99)*lower(B.lo(),g2);
    CI ext=CI(Q)*num/72+1;
    CI sum=0;
    R v=a*CI(Q);
    for(auto i:P){
        R z=v-d*CI(i.c);
        CI dist=cmax(sq(z.hi())+sq(d.hi()*i.y),sq(d.hi()*i.r));
        sum=sum+CI(i.w)*upper(dist,sq(CI(G)*Q));
    }
    // B - c e = (a-d)^2 - (c-1)e, or (a+d)^2 - (c+3)e
    R u=kind==0?a+d:a-d;
    R square(sq(u.lo()),sq(u.hi()));
    L shift=kind==0?-3*Q:Q;
    return CI(2)*(pot(X,a,d,G)+pot(V,square,e,g2,false,shift)+pot(S,square,e,g2,true,shift)+ext)+sum;
}
L counts[4]={};
void verify(int k,L l,L r,L limit){
    ++counts[k];
    CI v=bound(k,l,r);
    if(v<=CI(2)*Q*limit)return;
    if(r-l==1){cerr<<"fail "<<k<<" "<<l<<" "<<double(v.v)/2/Q/F<<endl;exit(1);}
    verify(k,l,(l+r)/2,limit);verify(k,(l+r)/2,r,limit);
}
struct Z { R a, b; };
Z operator-(Z x, Z y) { return {x.a - y.a, x.b - y.b}; }
Z operator*(Z x, CI k) { return {x.a * k, x.b * k}; }
Z operator*(Z x, Z y) { return {x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a}; }

CI norm_z(Z x, bool up, CI div = 1) {
    auto r = [&](R z) { return up ? (z.hi() + div - CI(1)) / div : z.lo() / div; };
    return sq(r(x.a)) + sq(r(x.b));
}

CI cp(const M& mu,Z a,Z d,CI den){
    CI sum=0;
    for(auto i:mu){
        Z v=d*Z{R(i.c),R(i.y)};
        CI m=cmax(norm_z(a*CI(Q)-v,true,Q),norm_z(d*CI(i.r),true,Q));
        sum=sum+CI(i.w)*upper(m,sq(den));
    }
    return sum;
}
constexpr L J=1<<13,H=100000*J;
void paired(L a,L b,L c,L d,L limit){
    ++counts[3];
    Z z{{min(a,c),max(a,c)},{min(b,d),max(b,d)}},one{R(H),R(0)};
    CI h2=sq(H);
    Z B=z*z-z*CI(H)-Z{R(-h2),R(0)};
    if(norm_z(B,false)>CI(0)){
        CI num=CI(18)*upper(norm_z(z-one,true),h2)-CI(86)*lower(norm_z(B,false),sq(h2));
        CI v=CI(Q)*num/72+1+cp(S,B,z*CI(H),h2)+cp(T,B,z*CI(H),h2)+cp(X,z,one,H)+cp(P,z,one,H);
        if(v<=CI(2)*Q*limit)return;
        if((a+c)%2||(b+d)%2){cerr<<"contour fail "<<double(v.v)/2/Q/F<<endl;exit(1);}
    }
    assert((a+c)%2==0&&(b+d)%2==0&&(a!=c||b!=d));
    paired(a,b,(a+c)/2,(b+d)/2,limit);paired((a+c)/2,(b+d)/2,c,d,limit);
}
int main(){
    constexpr L A=-119903000,B=-268602000,C=91900000;
    init();
    L tx=read_m(X,true),tv=read_m(V,true),ts=read_m(S,true);
    L tp=read_m(P,false),tt=read_m(T,false);
    assert(tx==tv&&tv==ts&&tx+tp==Q&&ts+tt==Q);
    // Conjugation symmetry for paired contour.
    for(auto m:{P,T}){
        assert(m.size()%2==0);
        for(size_t i=0;i<m.size()/2;i++){
            auto a=m[i],b=m[i+m.size()/2];assert(a.c==b.c&&a.y==-b.y&&a.r==b.r&&a.w==b.w);
        }
    }
    L x[16],y[16];
    for(int i=0;i<16;i++){
        cin>>x[i]>>y[i];assert(cin&&ab(x[i])<CI(200000)&&y[i]>0&&y[i]<200000);
    }
    for(int i=0;i<16;i++){
        int j=(i+1)%16;
        auto side=[&](L u,L v){return CI(x[j]-x[i])*(v-y[i])-CI(y[j]-y[i])*(u-x[i]);};
        for(int k=0;k<16;k++)if(k!=i&&k!=j)assert(side(x[k],y[k])>CI(0));
        for(L v:{86602,86603})assert(side(50000,v)>CI(0));
    }
    M Xt=cat(X,P),St=cat(S,T);
    CI E=E2(Xt,Xt)+E2(St,St)+E2(V,V)+E2(S,S)-CI(2)*E2(V,S,true);
    L Ef=L((E/(CI(4)*Q*Q)).v)-1;
    cout<<"real mass "<<tx<<" paired mass "<<tp<<" E_lower "<<Ef<<endl;
    cout<<"A "<<A<<" B "<<B<<" C "<<C<<" D "<<Ef-A-B<<" rho "<<C-A-B<<endl;
    for(int i=0;i<16;i++){int j=(i+1)%16;paired(x[i]*J,y[i]*J,x[j]*J,y[j]*J,C);}
    cout<<"passed polygon "<<counts[3]<<endl;
    for(int k:{0,1,2}){verify(k,0,G,k==2?B:A);cout<<"passed "<<k<<" "<<counts[k]<<endl;}
    int bits=0;for(;peak;peak>>=1)bits++;
    cout<<"ZERO overflows. Peak "<<bits<<" / 127 bits"<<endl;
}
