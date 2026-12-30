# A Single-Digit Irrationality Exponent for $L(2,\chi_{-3})$ via Mixed Paired-Contour Energy

**Conor Grogan** · ORCID 0009-0000-9262-2437 · December 29, 2026

**MSC 2020** 11J82 (primary), 11M06, 31A15 (secondary)

**Keywords** Irrationality exponent, Dirichlet $L$-value, logarithmic energy, Frobenius

## Abstract

We prove that the irrationality exponent of $L(2,\chi_{-3})$ is less than $9.277859$.
We represent a determinant of rational linear forms by a real integral at twice this $L$-value. One of the two positive branches cancels exactly. We integrate the two inverse branches on conjugate contours and bound all Taylor coefficients by the same three logarithmic potentials. Assigning $10.06\%$ of the trial mass to the paired variables reduces the cost of controlling the determinant on a disk. On the arithmetic side, counting contact and divisibility conditions by residue class improves the denominator estimate. A factorization modulo primes and a witness at $257$ give nonvanishing at rational arguments. The numerical inequalities in the proof have finite integer certificates.

## 1. Introduction

Let $\chi_{-3}$ be the nonprincipal character modulo $3$ and put

$$
\xi=L(2,\chi_{-3})=\sum_{j\ge0}\left(\frac1{(3j+1)^2}-\frac1{(3j+2)^2}\right).
$$

For an irrational real number $x$, let $\mu(x)$ be the supremum of exponents $\tau$ for which
$0<|x-A/B|<B^{-\tau}$ has infinitely many solutions in integers $A,B$ with $B>0$.

**Theorem 1.1.** The irrationality exponent of $\xi$ satisfies

$$
\boxed{\displaystyle\mu(\xi)\le
 \frac{67\cdot345.89160}{14164.90763328-9635.719281-1849\log 3}
 =9.2778581378858\ldots<9.277859.}
$$

In particular $|\xi-A/B|>B^{-9.277859}$ for every integer $A$ and every sufficiently large positive integer $B$. The proof gives no explicit threshold for $B$.

### 1.1. Earlier results

Calegari, Dimitrov and Tang proved the linear independence of $1,\zeta(2),\xi$ over $\mathbb Q$ in 2024 [1] and obtained the effective measure $24{,}781$ in 2025 [2, Theorem 5.1]. The first version of Litsey's paper [3] gave $23.82$. The revised estimate $13.6839$, reported in [5, § 1.2], implies the bound $13.7046$ as well. Kadlec [4] gave an effective bound of $13.70$. Moving the poles, Litsey [5, Theorem 1.2(i)] obtained $12.839$.

The value $\xi$ also occurs in the volume of the figure-eight knot complement. In the normalization $\mathrm{Cl}_2(\theta)=\sum_{j\ge1}\sin(j\theta)/j^2$, its two regular ideal tetrahedra give

$$
\mathrm{Vol}(4_1)=2\,\mathrm{Cl}_2(\pi/3)=\frac{3\sqrt3}{2}\,L(2,\chi_{-3}) .
$$

Indeed $\mathrm{Cl}_2(2\pi/3)=(\sqrt3/2)\xi$, and separating even terms gives $\mathrm{Cl}_2(\pi/3)=\tfrac32\mathrm{Cl}_2(2\pi/3)$. Theorem 1.1 concerns $\xi$ itself. The algebraic factor prevents an immediate transfer to the volume.

### 1.2. Method and parameters

OpenAI [6] proved the irrationality of Catalan's constant $G$ using a determinant with two sheets. Litsey [7, Proposition 2.1 and §§ 3–8] obtained $\mu(G)\le238.9791$ with a quantitative determinant criterion, a Chebotarev argument and a four-sheeted Riemann–Hilbert problem. We use the criterion and prime selection of [7]. Here the key estimate comes from a trial configuration for logarithmic energy. The two variables introduced by a perturbation share a single integration parameter. They enter both full Vandermonde products but contribute no Cauchy denominator. This permits a common choice of trial measures for every order of perturbation.

A design specifies the row count and four exponents. Throughout the proof we take

$$
\begin{aligned}
 (n,b,q,g,h)&=N(n_0,b_0,q_0,g_0,h_0)=N(72,13,1,5,8),\qquad d=n_0-g_0=67,\\
 (L,C,H,A_*)&=(n+b+q,L+g,C+h,b+q+2g)=N(86,91,99,24).
\end{aligned}
$$

Here $N$ is a positive integer and a subscript $0$ denotes scale one. All logarithms are natural unless a base is specified. Finite decimals used as bounds are exact rationals.

Section 2 constructs $\Delta_N\in\mathbb Q[Y]$ of degree at most $dN$. Section 3 clears its coefficient denominators at cost $\exp((\Lambda_3+o(1))N^2)$. Section 4 shows that $\Delta_p$ has no rational zero for a positive proportion of primes $p$. In § 5 we prove

$$
\sup_{|\omega|\le e^{-\rho_3 N}} |\Delta_N(2\xi+\omega)|
 \le \exp(-D_3N^2+O(N\log N)).
$$

The quotient $d\rho_3/(D_3-\Lambda_3)$ governs the result. A smaller $D_3$ can thus improve the bound if the cost $\rho_3$ falls sufficiently. Section 6 makes this deduction precise.

### 1.3. Comparison with real trials

With the trial circles centered on the real axis, the designs $(28,5,1,2,3)$ and $(20,4,1,1,2)$ give respectively $\mu(\xi)<10.19997$ and $\mu(\xi)<10.2232$ (see § 6). The progression of proved bounds is

$$
12.839\quad\longrightarrow\quad 10.19997\quad\longrightarrow\quad 9.277859 .
$$

To isolate the effects of the changes we also compared designs on a common finite grid. Each line below changes one feature of the preceding line. The last column records the change in the estimated quotient.

$$
\begin{array}{lrr}
\text{Numerical experiment}&\text{Estimate}&\text{Change}\\ \hline
\text{28 rows, real trial, octagon, two layers}&9.975010&\\
\text{Include paired mass }0.1006&9.391760&-0.583250\\
\text{Replace octagon by a 16-gon}&9.378107&-0.013653\\
\text{Use the medium-prime corank bound}&9.276131&-0.101976\\
\text{Adopt the 72-row ratios}&9.249775&-0.026356
\end{array}
$$

These estimates describe the search. Their differences cannot be applied to the proved bounds, which include interval errors and slack. No optimality is asserted.

## 2. Exact linear forms and cancellation of a sheet

### 2.1. Centered moments

For $c\in\{-1,0\}$ use $\alpha=\arccos(c/2)$, $a=2-c$, $k=2+c$, $r=\alpha/\pi$, and $v(\theta)=\mathbf{1}_{\theta<\alpha}-r$. Set

$$
t=(2\cos\theta-c)/a,\quad f(t)=\sqrt{1-2\lambda t-\nu t^2},\quad
 \lambda=c/k,\quad \nu=a/k .
$$

On the interval of integration $f=\sin\theta/\sin\alpha$ and $d\theta/\sin\alpha=-2\,dt/(kf)$. Write $T(Y)=(Y+Y^{-1}-c)/a$, $\beta_i=[Y^0]T^i$, $\gamma_j=[t^j]1/f$, with negative subscripts giving zero. Let $\xi_c=\mathrm{Cl}_2(\alpha)/\sin\alpha$, where $\mathrm{Cl}_2(\alpha)=\sum_{m\ge1}\sin(m\alpha)/m^2$. The sequence $\sin(m\alpha)/\sin\alpha$ is $\chi_{-3}(m)$ or $\chi_{-4}(m)$, respectively.

For nonnegative integers $i,j$ define

$$
M(i,j)=\int_0^\pi\frac{v(\theta)}{\sin\alpha}
 \int_0^1\frac{t^i s^j}{1-ts}\,ds\,d\theta,\qquad
 Z(i,j)=\int_0^1\int_0^1\frac{t^i s^j}{1-ts}\,ds\,dt .
$$

The logarithm at $t=1$ is integrable even against $1/f$. Extend bilinearly to polynomials.

**Proposition 2.1.** There are rational arrays $M^0,Z^0$ such that

$$
\begin{aligned}
 M(i,j)&=M^0(i,j)+2\xi_c\beta_{i-j-1}+\kappa\zeta(2)\gamma_{j-i},\\
 Z(i,j)&=Z^0(i,j)+[i=j]\zeta(2),\qquad \kappa=6(1-r)^2/k .
 \end{aligned}
$$

For $H_i^{(d)}=\sum_{m=1}^i m^{-d}$, $Z^0(i,i)=-H_i^{(2)}$ and off the diagonal $Z^0(i,j)=(H_i^{(1)}-H_j^{(1)})/(i-j)$ by partial fractions.

**Proof.** Write $t_{im}=[Y^m]T^i$ and $U_m=\sin(m\alpha)/\sin\alpha$. Set

$$
\mu_i=2\sum_{m=1}^i t_{im}U_m/m,\qquad
 B_i=2\sum_{m=1}^i \frac{t_{im}}m
 \left(2\sum_{\ell=1}^{m-1}U_\ell/\ell+U_m/m\right).
$$

The boundary $M^0(i+1,0)=B_i$ follows by integrating in $s$ and expanding $T^i$. The constant mode contributes $2\beta_i\xi_c$, since

$$
\log\frac{a}{2-2\cos\theta}=\log a+2\sum_{m\ge1}\frac{\cos(m\theta)}m
$$

in $L^1(0,\pi)$ by Abel limits, and $\int_0^\pi v(\theta)\,d\theta=0$. For $\cos(m\theta)$ integrate by parts. The jump is multiplied by $\log 1=0$, the endpoint product vanishes, and
$\sin(m\theta)\cot(\theta/2)=1+2\sum_{l=1}^{m-1}\cos(l\theta)+\cos(m\theta)$.
The constant in this identity integrates to zero against $v$. This proves the formula and excludes a free log term. Integrating $t^i$ against $v\,d\theta/\sin\alpha$ gives $\mu_i$. Hence

$$
M^0(i+1,j+1)=M^0(i,j)-\mu_i/(j+1).
$$

For the other boundary let $R_j=M(0,j)$. To compute $R_0$ put $A=\tan(\alpha/2)$ and $z=\tan(\theta/2)/A$. Integrate in $s$, invert $z$ above 1 and obtain $R_0=(4/k)F(A,r)$ with

$$
F=\int_0^1\frac{(1-r)\log\frac{1+A^2z^2}{(1+A^2)z^2}
                 +r\log\frac{z^2+A^2}{1+A^2}}{1-z^2}\,dz .
$$

Holding $r$ fixed, $F(0,r)=(1-2r)\pi^2/4$ by the odd reciprocal square sum. Differentiation for $A>0$ gives $F_A=2(r\pi/2-\arctan A)/(1+A^2)$ by elementary integration. Continuity at zero follows by logarithmic domination near zero and cancellation at 1. Thus at $A=\tan(\alpha/2)$, $F=(\pi-\alpha)^2/4$ and $R_0=\kappa\zeta(2)$.

For $J(s)=\int_0^\pi v(\theta)(1-st)^{-1}d\theta/\sin\alpha$, tangent substitution gives

$$
J(s)=\frac{2}{\sin\alpha\,\sqrt{(1-s)(1+ks/a)}}
 \left(\arctan\left(A\sqrt{\frac{1+ks/a}{1-s}}\right)-\alpha/2\right).
$$

Consequently $(s^2-2\lambda s-\nu)J'+(s-\lambda)J=-2/k$. Integrate against $s^{j-1}$ for $j\ge1$ using $J(0)=0$ and the square-root bound at 1. This gives

$$
jR_j=(2j-1)\lambda R_{j-1}+(j-1)\nu R_{j-2}+2/(kj).
$$

At $j=1$ omit the term with negative subscript. The homogeneous solution with start 1 is $\gamma_j$. Put $K_j=M^0(0,j)$, i.e. use start zero. Equivalently

$$
\sum K_j z^j=\frac{2}{k f(z)}\int_0^z\frac{-\log(1-v)}{v f(v)}\,dv . \tag{1}
$$

The generating function follows by multiplying the recurrence by $z^{j-1}$ and summing, which gives $(f\sum K_jz^j)^\prime=-2\log(1-z)/(kzf)$. This proves the proposition. $\square$

For the remainder of the proof take $c=-1$, so that $a=3$, $k=1$, $\alpha=2\pi/3$, $\kappa=2/3$, $\xi_{-1}=\xi$ and $f^2=(1-t)(1+3t)$. The case $c=0$ will serve only for comparison.

### 2.2. Polynomial contact

Let $n,b,q,h$ be positive integers and $g$ a nonnegative integer with $2g<n$. With the notation of § 1 write

$$
\begin{aligned}
 t&=\frac{kw}{1+cw+w^2},& f&=\frac{1-w^2}{1+cw+w^2},\\
 R_r&=(1-t)^ht^C w^{r-g},& P_r&=(R_r+R_r^*)/2,\qquad D_r=(R_r^*-R_r)/(2f),
 \end{aligned}
$$

where the star inverts $w$. From now on $r$ denotes a row index running from 0 to $n-1$. The polynomials $t^d(w^{-d}+w^d)$ and $t^{d-1}(w^{-d}-w^d)/(w^{-1}-w)$ in $t$ have initial pairs $(2,k-ct)$ and $(0,1)$ and recurrence $S_{d+1}=(k-ct)S_d-t^2S_{d-1}$. Also $w^{-1}-w=kf/t$. Since $C-|r-g|\ge A_*+1$, it follows that $2P_r,2D_r$ have integer coefficients supported within $[A_*+1,H]$, and the degree of $D_r$ is at most $H-1$. At $w=0$,

$$
P_r/f-D_r=R_r/f=O(t^{L+r}).
$$

With $\psi_j=s^{b+j}(1-s)^q$ for $0\le j<n$, all its exponents are below $L$. Hence the entry

$$
M(P_r,\psi_j)-\kappa Z(D_r,\psi_j)=\mathcal A_{rj}+2\xi\mathcal B_{rj}
$$

is a linear form with rational coefficients. In fact the coefficient of $\kappa\zeta(2)$ against a raw monomial $s^j$ is $[t^j](P_r/f-D_r)$, which vanishes throughout the column range. Explicitly,

$$
\begin{aligned}
 \mathcal A_{rj}&=M^0(P_r,\psi_j)-\kappa Z^0(D_r,\psi_j),\\
 \mathcal B_{rj}&=\sum_{i,k'}[t^i]P_r\,[s^{k'}]\psi_j\,\beta_{i-k'-1}.
 \end{aligned}
$$

Put $\Delta_N(Y)=\det(\mathcal A+Y\mathcal B)$. Since $P_{g-j}=P_{g+j}$ for $1\le j\le g$, subtracting the corresponding rows makes $g$ rows constant in $Y$. Thus $\deg\Delta_N\le n-g=dN$.

### 2.3. Cancellation at the Eisenstein angle

For either angle, on $0<t<1$ the factor multiplying $dt/f$ in the row integral is $2(1-\alpha/\pi)P_r/k-\kappa fD_r$. It equals $(5R_r-R_r^*)/8$ for $c=0$. For $c=-1$ it equals

$$
\tfrac23(P_r-fD_r)=\tfrac23 R_r.
$$

The outer positive sheet has disappeared. On $-1/3<t<0$ the factor is $-4P_r/3=-2(R_r+R_r^*)/3$. Hence the real row support in the $w$ coordinate consists of both negative branches and the inner positive branch. This is the geometric input to § 5.

## 3. Arithmetic denominators and the medium-prime corank

**Theorem 3.1.** There are integers $Q_N\ge1$ such that $Q_N\Delta_N\in\mathbb Z[Y]$ and

$$
\limsup_{N\to\infty}N^{-2}\log Q_N\le\Lambda_3,\qquad
 \Lambda_3=9635.719281+1849\log 3.
$$

### 3.1. Elementary local bounds

Write $v_p(F)=\min_i v_p([Y^i]F)$ for the Gauss valuation and call $\max(0,-v_p(F))$ the loss. We first work with the raw columns $b\le j<L$. These are the columns obtained by using $s^j$ in place of $\psi_j$. Multiplication by the column filter with entries $[s^i]\psi_j$ is integral. Cauchy–Binet transfers any bound on all full minors. Write $e_p=\lfloor\log_p H\rfloor$.

At every prime $\gamma_i$ is integral since $1/f=1/\sqrt{(1+t)^2-4t^2}$ has an integral binomial expansion in $t^2/(1+t)^2$. Similarly $\beta_i$ is integral away from 3. In (1) a coefficient through degree $H$ has only the two divisors from the logarithm and integration, each at most $H$. The Fourier and harmonic formulas have the same property. The factor $1/2$ in the row polynomials therefore gives a loss of at most $n(2e_2+1)$ at 2, and $2ne_p$ at $p\ge5$. The latter is zero beyond $H$. The contribution at $2$ is $O(N\log N)$.

### 3.2. The ramified prime

Put $e=\lfloor\log_3(2H+1)\rfloor$. We claim loss at 3 at most

$$
n(2e+2)+\lfloor (H-b)^2/4\rfloor . \tag{2}
$$

First $v_3(\mu_i)\ge-e$ for $0\le i\le H$. Let $\zeta$ be a primitive cube root of unity. In $\mathbb Q_3(\zeta)$ take $\pi_0=\zeta-1$, of valuation $1/2$ with $v_3(3)=1$. Integrate $T(Y)^i dY/Y$ from 1 to $\zeta$ by the convergent series in $Y-1$. Its constant Laurent mode gives $\log\zeta=0$ (by the power series logarithm and $\zeta^3=1$). Pairing opposite powers gives $(\zeta-\zeta^{-1})\mu_i/2$. With $Y=1+\pi_0 z$, $T(Y)=1+\pi_0^2z^2/(3Y)$. Since $\pi_0^2/3=-\zeta$ is a unit, the integrand divided by $\pi_0$ is

$$
\sum_{j=0}^i\binom ij(-\zeta)^j z^{2j}(1+\pi_0z)^{-j-1}\,dz.
$$

Expand the last factor at zero. The terms are integral multiples of $\pi_0^l z^{2j+l}dz$ with $l\ge0$. Their integrated valuations are at least $l/2-\lfloor\log_3(2H+l+1)\rfloor$. For $l=1$ the floor can increase by one only when $2H+2$ is a power of 3, impossible by parity. For $l\ge2$, $2H+l+1<3^{e+1+\lfloor l/2\rfloor}$ for $H\ge1$. This proves the claim, since $v_3(\zeta-\zeta^{-1})=1/2$.

The diagonal reduction now loses at most $2e$ in its sums. The $K_j$ lose at most $2e$ by (1). The $B_{i-j-1}$ and $\beta_{i-j-1}$ terms lose at most $2e+i-j-1$ when $i>j$. The subtracted $Z^0$ with multiplier $2/3$ loses at most $2e+1$. Factor the raw pencil through the concatenated coefficient matrix $[P\ D]$ and the stacked moment arrays. In each nonzero Cauchy–Binet term the exceptional $m$ entries with $i>j$ from the $P$ array have distinct $i$ and distinct $j$. Thus their extra loss is at most $m(H-b-1)-m(m-1)=m(H-b-m)$, proving (2). Here $H-b=86N$, so the quadratic term in (2) is $1849N^2$.

### 3.3. Reduction of the moments

Let $p\ge5$, $H<p^2$, $\epsilon=\chi_{-3}(p)$ and $E=f^{p-1}=\sum_{r=0}^{p-1}E_r t^r$ in $\mathbb F_p[t]$. Thus $\epsilon=+1$ for split primes and $-1$ for inert primes. By reversing $E$ and using

$$
\sum_{i\ge0}\beta_i z^i=
 (1+2cz/a-kz^2/a)^{-1/2}
$$

(the constant term of the geometric series), we obtain $E_{p-1-r}=\epsilon\beta_r$ mod $p$ for $0\le r<p$. Here $(-\nu)^{(p-1)/2}=\epsilon$ by quadratic reciprocity. Indeed the reversed polynomial is $(-\nu)^{(p-1)/2}(1+2cz/a-kz^2/a)^{(p-1)/2}$, and through degree $p-1$ the latter exponent can be replaced by $-1/2$ modulo $p$. For this lemma only write $d=(j-i)\bmod p$ in $[0,p)$, $I=\lfloor(i+d)/p\rfloor,\ J=\lfloor j/p\rfloor$. The following congruences are in the residue field.

**Lemma 3.2 (digit lemma).** For $0\le i,j\le H$ we have

$$
\begin{aligned}
 p^2M^0(i,j)&\equiv E_d M^0(I,J),\\
 \beta_{i-j-1}&\equiv\epsilon E_d\beta_{I-J-1},\\
 p^2Z^0(i,j)&\equiv [d=0]Z^0(I,J).
 \end{aligned}\tag{3}
$$

**Proof.** For $m=pv+r$ with $0\le r<p$ the coefficients of $T^m$ at multiples $p\ell$ reduce to $\beta_r t_{v\ell}$ by Frobenius and the support of $T^r$. Only multiples of $p$ survive each scaled harmonic sum, and $U_{p\ell}=\epsilon U_\ell$. Thus $p\mu_m\equiv\epsilon\beta_r\mu_v$, $p^2 B_m\equiv\epsilon\beta_r B_v$ and $\beta_m\equiv\beta_r\beta_v$. In (1) use $1/f(z)\equiv E(z)/f(z^p)$. The scaled log series $-p\log(1-z)$ through degree $H$ reduces to $-\log(1-z^p)$ truncated there. In the integration against $dz/z$ with the second $p$, only positive exponents divisible by $p$ survive, so the internal $E$ contributes only its constant 1. The external factor then gives $p^2K_{pv+r}\equiv E_rK_v$. All scaled terms are integral since all indices are below $p^2$.

For $i>j$ the boundary index is $i-j-1=p(I-J-1)+(p-1-d)$, and for $j\ge i$ it is $j-i=p(J-I)+d$. The diagonal sum subtracted from the boundary is $\sum_{\ell=0}^{\min(i,j)-1}\mu_{i-1-\ell}/(j-\ell)$. Only $j-\ell=pm$ survives, with $1\le m\le J$ and $i-1-\ell=p(I-J+m-1)+(p-1-d)\ge0$. This is exactly the reduced diagonal sum including the empty case. For the last line use

$$
p^a H_i^{(a)}\equiv H_{\lfloor i/p\rfloor}^{(a)}\pmod p,\qquad a=1,2.
$$

Off the diagonal a unit $i-j$ kills the scaled difference. When $p\mid i-j$ the quotient reduces with denominator $(i-j)/p=I-J$. If $I=p$, then $d>0$ and $I>J$, so the $Z^0$ term is omitted and the $M^0$ boundary and diagonal indices involving $I$ are at most $p-1$. This also explains integrality in the carry case. $\square$

### 3.4. Two layers of columns

Let $P,D$ denote the column vectors of row polynomials. Use $F_j$ for a raw column of the pencil and set $X_j=p^2 F_j\bmod p$, independent of the variable. For residue $\ell$ extract vectors

$$
P'_v=[t^{pv+\ell}]PE,\qquad D'_v=[t^{pv+\ell}]D .
$$

Equation (3) gives $X_{kp+\ell}=\sum_v(P'_v M^0(v,k)-\tfrac23 D'_v Z^0(v,k))$. The corank $\delta_p$ of $p^2\mathcal A\bmod p$ in the filtered square matrix gives loss $\le 2n-\delta_p$ by lifting a row basis and extracting $\delta_p$ factors of $p$.

Put $J=H+1-p,\ K=L-p$. When $\ell\ge H+1-2p$ the only potentially nonzero indices are $v\le2$ for $P'$ and $v\le1$ for $D'$. In raw columns below $L$ this gives

$$
V_\ell=\tfrac23(P'_2-D'_1),\quad
 X_\ell=V_\ell,\quad X_{p+\ell}=2P'_0-\tfrac23D'_0-V_\ell .
$$

Indeed the two rational $M$ columns for $v=0,1,2$ are $(0,0,2/3)$ and $(2,0,-2/3)$, and the two $Z$ columns on $v=0,1$ are $(0,1)$ and $(1,-1)$. For $\ell\le A_*$ both index-zero vectors vanish. For $2p\le H+1$ replace each high column by the pair sum in
$\max(b,H+1-2p)\le\ell<\min(p,K,A_*)$. Indeed the new column $F_{p+\ell}+F_\ell$ has zero double-pole residue and hence loses at most one power. This gives the bound

$$
2n-(\min(p,K,A_*)-\max(b,H+1-2p)-q)_+. \tag{4}
$$

Here $x_+=\max(0,x)$. There are $L-b=n+q$ columns, so each full minor in the new basis omits at most $q$ improved columns. The pair additions are invertible over $\mathbb Z$, so the same bound holds in the original basis.

### 3.5. The central shear

Suppose $2p>H+1$ and $p\le H$. We have $b<p$ and $J<L$. For a central column $\max(b,J)\le j<\min(p,L)$,

$$
pF_j\equiv-\sum_{0\le\ell<J}V_\ell/(j-\ell)\pmod p . \tag{5}
$$

In fact $i-j-1<p$ and $j-i<p$ for all contributing degrees. Thus the boundary in the diagonal formula is integral. In the sum we need $i-1-\ell\ge p$, whence $\ell<J$ and
$p\mu_{i-1-\ell}\equiv(2/3)E_{2p+\ell-i}$.
The $Z^0$ pole has $i=p+\ell$ with $\ell<J$ and residue $1/(\ell-j)$ after multiplying by $p$. Indeed $j<p$, so $pH_i^{(1)}\equiv1$ for $p\le i\le H<2p$, and $i-j$ is then a unit because $\ell<j$. Summing over $i$ gives $-2P'_2/3$ from $\mu_1=2/3$ and $2D'_1/3$ from the subtraction of $2Z^0/3$, both divided by $j-\ell$. This proves (5).

Keep low columns $b\le\ell<J$ and high columns $0\le\ell<K$ except for replacing high columns by sums on $b\le\ell<\min(A_*,K)$. Write

$$
B=(\min(A_*,K)-b)_+,\quad R=K_++(J-b)_+-B,\quad
 S=B+(\min(b,J)-K_+)_+ .
$$

For $b\le\ell<J$ the low column represents $V_\ell$. For $0\le\ell<\min(b,K_+)$ the unchanged high column represents $-V_\ell$ since $b\le A_*$. Thus the only possibly unrepresented indices are $K_+\le\ell<\min(b,J)$. Add integral multiples of $p$ times those representatives to the central columns to cancel their contributions in (5). The remaining central single-pole residues have rank at most $S-B$. Lift a basis of their kernel and a complement to an invertible local column operation. The $B$ pair sums have at worst simple poles. There are now at most $R$ double-pole and $S$ further single-pole columns. The loss is bounded by

$$
\min(2n,n+R,2R+S). \tag{6}
$$

Indeed an $n$-column selection uses at most $n$ poles of either order, at most $R$ second powers and at most $2R+S$ powers altogether. Since every operation has an inverse over $\mathbb Z_{(p)}$, Cauchy–Binet transfers this bound to each original minor and hence to the filtered determinant. The elimination adapts [6, § 3] to the present support and residues.

### 3.6. Counting equations by residue class

We now exploit the column filter before taking a determinant. The idea is to impose some divisibility conditions separately on each residue class, even though the original conditions couple all classes. The stronger conditions can cost less in a lower bound for the dimension, since some local kernels already have dimension zero.

**Theorem 3.3 (medium-prime corank).** Suppose $p\ge5$, $p^2>H$ and $2p\le H+1$. Put $r=(p-1)/2$ and write $m=pu_m+s_m$ with $0\le s_m<p$. For $0\le\ell<p$ let

$$
(a_\ell,B_\ell,l_\ell,e_\ell)=
 \left(\left\lceil\frac{m-\ell}{p}\right\rceil\right)_{m=A_*+1,b,L,H},
 \qquad
 d_\ell=2e_\ell+1-a_\ell-2l_\ell+B_\ell-u_{h+r}-u_h+u_q .
$$

Let $s'_1\le s'_2\le s'_3$ be the sorted remainders of $h+r,h,r$. The corank of the filtered $p^2\mathcal A\bmod p$ is at least

$$
G_p=\max_{0\le i\le3}\left(\sum_{\ell=0}^{p-1}(d_\ell-i)_+
                        -\sum_{j=1}^{3-i}s'_j\right)_+ .
$$

Thus we may take the smaller of $2n-G_p$ and (4).

**Proof.** Work over $\mathbb F_p$. A linear combination of rows gives a pair $P,D$ with lower support $A_*+1$, upper degrees $H,H-1$, both divisible by $(1-t)^h$, satisfying $P/f-D\equiv0\pmod{t^L}$. These conditions describe the entire row space. Indeed, removing the common factor leaves dimensions $C-A_*$ and $C-A_*-1$. Contact prescribes the coefficients of the second polynomial from $A_*+1$ through $L-1$, leaving dimension $2C-A_*-L=n$. The $n$ given pairs are independent since $P_r-fD_r$ is a common nonzero rational function of $w$ times $w^r$.

Set $U=PE$. Equivalently the upper degrees of $U,D$ are $H+p-1,H-1$, the lower supports are unchanged, and

$$
U/f(t^p)-D\equiv0\pmod{t^L},\qquad
 (1-t)^{h+r}(1+3t)^r\mid U,\qquad (1-t)^h\mid D .
$$

Indeed $fE=f(t^p)$, and the two linear factors are coprime. Division by $E$ recovers the original conditions.

In residue class $\ell$, write $a,B,l,e$ for the four ceilings. The available indices $v$ of $t^{pv+\ell}$ run from $a$ through $e$ in $U$ and through $e-1$ in $D$. There are $2(e-a)+1$ variables. Contact costs at most $l-a$ equations in this class. By (3) the leading output for column $pk+\ell$ depends only on these variables. It suffices to kill the outputs for

$$
s^j(1-s^p)^{u_q},\qquad b\le j<L-pu_q .
$$

Indeed expanding the remaining $(1-s)^{s_q}$ uses only these columns. This costs at most $l-B-u_q$ local equations, a nonnegative count since $L-pu_q=b+n+s_q$.

For a required multiplicity $m$ at a point $\alpha\in\mathbb F_p$, the factor $(t-\alpha)^{pu_m}=(t^p-\alpha)^{u_m}$ acts separately on each subsequence polynomial in $t^p$. The three full blocks therefore cost at most $u_{h+r}+u_h$ equations per class. Subtraction of the costs so far gives $d_\ell$. After division by a full block the residual multiplicity costs at most $s_m$ global equations, by expansion at $\alpha$. Alternatively require an extra order of vanishing at $\alpha$ in each subsequence. This costs at most one more equation per class and forces multiplicity at least $p(u_m+1)$ in $t$.

Use this second option for the $i$ largest remainders. Before the global equations the local kernels form a direct sum of dimension at least $\sum_\ell(d_\ell-i)_+$. Subtract the remaining costs and maximize over $i$. The resulting pairs belong to the row space and annihilate the filtered output. Lifting a basis as in § 3.4 proves the loss bound. The two savings are compared, never added. $\square$

### 3.7. Integration of the local bounds

Take the allowed exponents as the valuations of $Q_N$, using elementary bounds away from $3$ for $p^2\le H$. For larger primes set $x=p/N$. Below $1/2$ use the loss $2n$. On $[1/2,99/2]$ the saving from (4) divided by $N$ tends to $\min(10,(2x-76)_+)$. To specify the other candidates let

$$
u(m)=\lfloor m/x\rfloor,\qquad s(m)=m-xu(m),\qquad c(m,y)=u(m)+[y<s(m)] .
$$

For $0\le y<x$ set

$$
d(x,y)=2c(99,y)+1-c(24,y)-2c(86,y)+c(13,y)-u(8+x/2)-u(8)+u(1).
$$

In particular the dimension term $+1$ survives. Sort $s(8+x/2),s(8),x/2$ as $s'_1(x)\le s'_2(x)\le s'_3(x)$. Take $g(x)$ to be the maximum of zero, the saving from (4) and the four functions

$$
\int_0^x (d(x,y)-i)_+\,dy-\sum_{j=1}^{3-i}s'_j(x),\qquad 0\le i\le3.
$$

The integral in $y$ is a sum of lengths times integers, split at the remainders of $13,24,86,99$. This is the limit of the normalized residue count. Away from the finitely many changes of floors and order, replacing $A_*+1$ by $24N$ and $r$ by $p/2$ changes block lengths or costs by $O(1)$, uniformly on closed subintervals.

For clarity, the following rational algorithm specifies the entire integration. In $[1/2,99/2]$ form the union of the endpoints, $24,43,38,85/2$, and all numbers in range of the forms

$$
(c-a)/j\quad(a<c,\ a,c\in\{0,13,24,86,99\}),\qquad
 1/j,\quad 8/j,\quad 16/j\qquad(j\ge1).
$$

There are $853$ distinct cuts. The differences capture every change of order of the four remainders and every change of their floors. The costs change order or floor only at integer or half-integer values of $8/x$, covered by $16/j$. Thus each candidate is affine on each of the $852$ open intervals. On $(u,v)$ evaluate each candidate at the two trisection points. From values $a,b$ the limiting endpoint values are $2a-b,2b-a$. Insert every interior pairwise intersection of these lines and integrate the maximum by trapezoids on the resulting pieces. For $99/2<x<99$ use the minimum of the three lines in (6) after setting $N=1$, $J=99-x$, $K=86-x$. Split first at each integer, which suffices for $B,R,S$ since $99-86=13=b_0$. Apply the same intersection rule.

Writing $\mathcal G=\int_{1/2}^{99/2}g(x)\,dx$, the exact computation gives

$$
\mathcal G=
 \frac{29219373094602455322477975028200595240708777471449172382329757}
      {229116351797473830210487224694329048942804339871127138960400}.
$$

The two-layer saving alone integrates to $90$, so the additional saving is $\mathcal G-90>37.530719$. The upper interval contributes $10541/4$. The finite part of the loss is consequently

$$
7128+10541/4-\mathcal G=9635.719280933598474\ldots<9635.719281 .
$$

Indeed the unsaved lower interval costs $144\cdot99/2=7128$. Both splitting types have the same bounds. By $\sum_{p\le z}\log p\sim z$, step approximation gives these integrals for the log-weighted sum divided by $N^2$. One may first remove arbitrarily small neighborhoods of the cuts, using the bound $2n$ there, then shrink them to zero. The other small primes away from $3$ cost $O(n\sqrt H\log H)$. Adding (2) proves Theorem 3.1. $\square$

## 4. Frobenius factorization of the whole pencil

**Theorem 4.1.** There is a set of primes of positive natural density among the primes such that $\Delta_p(x)\ne0$ for every $x\in\mathbb Q$.

### 4.1. A change of basis

At scale one add row $n_0$ by the same formulas with unchanged parameters. Write $X_i(Y)$ for the base pencil on rows $i$ through $n_0-1+i$ for $i=0,1$. Put $F_\sigma(Y)=\det(X_0+\sigma X_1)$ for $\sigma=0,\pm1$. Write $B_r$ for row $r$ of the scale-one matrix $\mathcal B$ and $g=g_0$ in the next identity. For $\sigma=\pm1$, reflection about $g$ gives

$$
B_{2g-1-r}+\sigma B_{2g-r}=\sigma(B_r+\sigma B_{r+1})\qquad(0\le r<g),
$$

so the $g$ disjoint row pairs give $g$ constant rows after elimination and hence $\deg F_{\pm1}\le n_0-g_0=d$. The bound for $F_0$ follows from § 2.

At prime scale $N=p>H_0$, (3) applies. We follow the palindromic change of basis of [6] with the parameters of § 2. In the space of palindromic polynomials of formal degree $2p-2$ define

$$
U_\ell=(kw)^\ell(1+cw+w^2)^{p-1-\ell},\qquad
 Q_i=w^i\sum_{j=0}^{p-1-i}w^{2j},\qquad 0\le i,\ell<p .
$$

Both are bases by their distinct lowest terms. Write $Q_i=\sum_\ell a_{\ell i}U_\ell$. Set $Q'_0=0,\ Q'_i=Q_{p-i}$ for $i>0$, with matrix $a\Pi$ where $\Pi e_0=0,\Pi e_i=e_{p-i}$ otherwise. The powers in the two sums concatenate to $w^i\sum_{j=0}^{p-1}w^{2j}$, hence $Q_i+w^pQ'_i=w^i(1-w^2)^{p-1}$ mod $p$. Division by $(1+cw+w^2)^{p-1}$ gives

$$
Ew^i=\sum_{\ell=0}^{p-1} t^\ell(a_{\ell i}+(a\Pi)_{\ell i}w^p).
$$

The left side after multiplication by $R_{r_0}(t^p,w^p)$ is

$$
E R_{pr_0+i}^{(p)}=E P_{pr_0+i}^{(p)}-f^p D_{pr_0+i}^{(p)},
$$

where the superscript denotes scale. On the right, multiplication by $w^p$ advances the base row by one. Since $f^p=f(t^p)$ in characteristic $p$, separating the parts fixed and negated by inversion and extracting the terms $t^{pv+\ell}$ gives

$$
\begin{pmatrix} P'_v\\ D'_v\end{pmatrix}_{pr_0+i}
 =[t^v]\left(
 a_{\ell i}\begin{pmatrix}P_{r_0}\\D_{r_0}\end{pmatrix}
 +(a\Pi)_{\ell i}\begin{pmatrix}P_{r_0+1}\\D_{r_0+1}\end{pmatrix}\right).
$$

The right side uses scale one. This includes the auxiliary last row, whose minimum allowed degree is one lower than for the ordinary rows. The column filter is compatible since

$$
s^{pb_0+pj+\ell}(1-s)^{pq_0}=s^\ell (s^p)^{b_0+j}(1-s^p)^{q_0}
 \quad\text{in }\mathbb F_p[s].
$$

The second line of (3) contributes $\epsilon$ only to the variable.

Consequently, after grouping by residues the reduction of $p^2\mathcal A+Y\mathcal B$ is

$$
a^T\otimes X_0(\epsilon Y)+(a\Pi)^T\otimes X_1(\epsilon Y).
$$

The matrix $\Pi$ has one zero block and $(p-1)/2$ transpositions. Right multiplication by $a^{-T}\otimes I$ and diagonalization of $\Pi$ yield determinant

$$
c_p F_0(\epsilon Y)\,F_1(\epsilon Y)^{(p-1)/2}F_{-1}(\epsilon Y)^{(p-1)/2},
 \quad c_p=\pm(\det a)^{n_0}\ne0 .
$$

### 4.2. The witness at 257

Put $G=F_0F_1F_{-1}$ and $p_*=257$. In the table over $\mathbb F_{257}$, column $j$ of row $(\sigma,k)$ gives $[Y^{k+j}]F_\sigma$ for $k+j\le67$.

$$
\begin{array}{rr|rrrrrrrrrrrr}
\sigma&k&0&1&2&3&4&5&6&7&8&9&10&11\\ \hline
0&0&181&81&95&54&169&94&17&218&92&57&101&203\\
&12&221&48&27&247&140&158&239&130&210&68&191&241\\
&24&114&13&166&213&52&96&143&111&141&27&252&16\\
&36&147&13&18&127&84&73&138&253&136&230&229&0\\
&48&245&29&116&31&65&232&7&238&158&2&2&38\\
&60&13&206&249&128&48&47&201&58\\\hline
1&0&174&133&245&173&216&24&124&254&78&135&137&192\\
&12&202&111&228&243&172&45&27&13&222&103&148&166\\
&24&118&8&53&60&71&174&251&146&224&222&119&67\\
&36&122&142&4&5&15&176&40&239&180&70&6&79\\
&48&31&100&195&197&237&243&242&5&82&183&41&161\\
&60&41&92&63&248&41&242&95&195\\\hline
-1&0&81&164&207&215&199&191&139&205&239&147&194&26\\
&12&156&140&113&245&128&12&124&102&202&93&73&57\\
&24&191&111&87&235&102&202&183&109&88&14&108&9\\
&36&227&26&170&96&133&32&227&94&75&16&136&208\\
&48&15&184&233&126&32&136&78&216&18&102&64&58\\
&60&148&19&59&106&72&238&61&126\\\hline
\end{array}
$$

The leading coefficients are $(58,195,126)$ and the constants $(181,174,81)$ in that order. All three degrees are $67$ both modulo $257$ and over $\mathbb Q$. The product has degree $201$ and the two monic gcds are

$$
\gcd(G,G')=1,\qquad \gcd(G,Y^{257}-Y)=1 .
$$

There are zero roots in the field. The irreducible factor degrees with multiplicities are

$$
2,4,6,7,8,8,9,9,12,13,16,17,19,29,42 .
$$

For a direct reproduction, construct the two matrices by § 2 with the extra row. All entries are integral at $257>H_0$. Evaluate each determinant at $i=0,\ldots,72$. Starting from the zero polynomial, add the residual at $i$ times $\prod_{j<i}(Y-j)/i!$ to the current interpolant. Multilinearity proves exactness. The same computation directly in the field agrees at all $771$ determinant evaluations. For squarefree $G$, the degree of $\gcd(G,Y^{257^k}-Y)$ counts the degrees of all factors whose degrees divide $k$. Successive subtraction of the proper-divisor contributions recovers the displayed partition.

### 4.3. Chebotarev and rational arguments

Make $G$ monic over $\mathbb Q$ and multiply its roots by a common denominator of its monic coefficients prime to $p_*$. This gives a monic integral polynomial with the same splitting field and separable reduction of the same factor degrees at $p_*$. By the discriminant criterion the prime is unramified there. Its Frobenius permutes the roots with the displayed cycle type and has no fixed point. The Chebotarev density theorem supplies a positive-density set of primes with this conjugacy class. Excluding the finite set dividing denominators, leading coefficients, the scaling factor or the discriminant, and primes at most $H_0$, we have three root-free reductions with unit leading coefficients. In particular every interval $(u_1 T,u_2 T]$ with fixed $0<u_1<u_2$ contains such a prime for all sufficiently large $T$, by subtracting the two prime-count asymptotics.

For each such $p$ put

$$
R_p(Y)=\det(p^2\mathcal A_p+Y\mathcal B_p)
       =p^{2n}\Delta_p(Y/p^2)\in\mathbb Z_{(p)}[Y].
$$

Here the matrices are at scale $p$ and $n=n_0p$. Its reduction has degree $dp$ by § 4.1 and is root-free since $\epsilon=\pm1$. Over $\mathbb Q$ its degree is at most $dp$ by contact and row symmetry. For $Y=p^2x$ integral at $p$, reduction therefore proves nonvanishing. If $v_p(Y)<0$, the term of degree $dp$ has valuation $dp\,v_p(Y)$, strictly less than that of any lower term. This proves Theorem 4.1 with no restriction on the denominator of $x$.

## 5. Mixed paired-contour energy

**Theorem 5.1.** For $D_3=14164.90763328$ and $\rho_3=345.89160$ we have

$$
|\Delta_N(2\xi+\omega)|\le\exp(-D_3N^2+O(N\log N))
 \qquad (|\omega|\le e^{-\rho_3N}). \tag{7}
$$

### 5.1. An integral with two types of variables

Write $u(x)=x+x^{-1}-1$ and use a prime on a design parameter to denote division by $n$, so $C'=C_0/n_0$. Set

$$
\begin{aligned}
 W(x)&=-g'\log|x|-C'\log|u(x)|+h'\log|1-1/u(x)|,\\
 U(s)&=b'\log|s|+q'\log|1-s|.
 \end{aligned}
$$

By § 2.3, use $x=w$ on the inner branch and $x=w^{-1}$ on the outer negative branch. Then $u(x)=1/t$ and $|dt|/f=|dx|/(1-x+x^2)$. Replacing $1/(1-ts)$ by $u/(u-s)$, the entry at $2\xi$ is the integral of

$$
x^r s^j\, x^{-g}u^{-C}(1-1/u)^h s^b(1-s)^q (u-s)^{-1}
$$

against the signed measure $\tfrac23\operatorname{sgn}(x)\,u\,|dx|\,ds/(1-x+x^2)$ for $x\in(-\infty,0)\cup(0,1)$ and $0<s<1$. Its absolute density is $2/(3|x|)$, and $u\le-3$ or $u\ge1$.

The coefficient entry $\mathcal B_{rj}$ is the residue at $s=0$ of

$$
P_r(1/s)\psi_j(s)\,\frac{ds}{\sqrt{(1-s)(1+s/3)}}.
$$

Indeed the Taylor coefficients of the last factor are $\beta_i$. At $s=0$ the two solutions of $u(z)=s$ are distinct analytic germs with values $(1\pm i\sqrt3)/2$. Split $P_r$ into its two Laurent terms at these germs *before* moving either contour. For the upper germ use the polygon $\Gamma$ with the following successive vertices, read across the top pair of rows and then the bottom pair, in units of $10^{-5}$.

$$
\begin{array}{r|rrrrrrrr}
\Re&127334&126679&113382&86793&50000&9691&-25651&-48301\\
\Im&86603&118364&149985&175429&188197&183917&162254&127320\\ \hline
\Re&-53601&-41312&-15503&17147&50000&78675&101505&118093\\
\Im&86603&48780&21100&7289&7035&17375&35098&58397
\end{array}
$$

For the lower germ use the reflected polygon, again oriented positively. Every directed upper edge has all other vertices and $(50000,86602),(50000,86603)$ strictly on its left, by integer cross products. As $86602^2<3\cdot50000^2<86603^2$, this proves strict convexity and containment of the upper root.

The other preimage under $u$ is the reciprocal, so $u$ is injective on each open half-plane. Its derivative never vanishes there. The polygon interior maps to a simply connected domain containing zero and omitting $1,-3$, whose preimages are real. The same holds on a slightly enlarged polygon. Hence both the inverse branch and the square root normalized to one at zero extend across the closed image. Each residue may be integrated on its own image boundary. On both branches take $(x,s)=(z,u(z))$, with integrand

$$
x^r s^j\,x^{-g}s^{-C}(1-1/s)^h s^b(1-s)^q .
$$

The base differential $ds/(4\pi i\sqrt{(1-s)(1+s/3)})$ has bounded density against arclength. Each pair carries no Cauchy denominator. The separate deformations allow the same enclosure on the two polygons by conjugation.

### 5.2. The mixed determinant identity

For $m$ paired variables and $l=n-m$ real rows and real columns, use $x_i,s_i$ for the combined lists with the real variables first. Write $\mathcal V(y_1,\ldots,y_k)=\prod_{i<j}(y_j-y_i)$, and $u_i=u(x_i)$. Use a subscript $\le l$ for the first $l$ entries of a list. In the coefficient of $\omega^m$, the absolute integrand is bounded, up to the base measures and combinatorial factors $\exp(O(n\log n))$, by

$$
|\mathcal V(x)\mathcal V(s)|
 \frac{|\mathcal V(u_{\le l})\mathcal V(s_{\le l})|}
      {\prod_{i,j\le l}|u_i-s_j|}
 \exp\left(n\sum_{i=1}^n(W(x_i)+U(s_i))\right). \tag{8}
$$

To see this, regard the entry as an integral of an outer product of monomial vectors against the sum of the real double measure with kernel and the paired measure with coefficient $\omega$. Expand the determinant by Andréief's identity (or the finite permutation expansion). Choose the $m$ pairs and symmetrize only the $l$ real $s$ variables. The determinant in the full $s$ list changes by the sign of this permutation. Thus the real kernel product is replaced by the determinant of $1/(u_i-s_j)$ divided by $l!$. Cauchy's double alternant gives (8). The original products are absolutely integrable by § 2 and compactness on the contour. This derivation also covers $l=0$. The scalar factor is $\binom{n}{m}/(n!\,l!)$ when the two branches are included in the paired measure.

### 5.3. A three-measure dual inequality

For a finite signed measure $\sigma$ write
$V_\sigma(z)=\int\log|z-a|\,d\sigma(a)$ and $I(\sigma)=\int V_\sigma\,d\sigma$. Use three fixed probability measures $X,V,S$ on the complex plane, each a finite mixture of uniform circle measures of positive radius. Specifically let

$$
X=X_0+P,\quad S=S_0+T,\quad V=V_0+T,\qquad V-S=V_0-S_0 .
$$

Here $X_0,V_0,S_0$ have real centers and mass $0.8994$ each. The conjugation-symmetric blocks $P,T$ of mass $0.1006$ each are trial circles near the paired contour and its image. In this section $P,T$ denote measures. Put

$$
E_*=\tfrac12(I(X)+I(S)+I(V-S)).
$$

Define

$$
\begin{aligned}
 \mathcal X(x)&=W(x)+V_X(x)+V_{V-S}(u(x)),\\
 \mathcal Y(s)&=U(s)+V_S(s)-V_{V-S}(s),\\
 \mathcal Z(x)&=W(x)+U(u(x))+V_X(x)+V_S(u(x)).
 \end{aligned}
$$

**Lemma 5.2.** Suppose $\mathcal X\le a_*$ for all real rows, $\mathcal Y\le b_*$ for $0<s<1$, and $\mathcal Z\le c_*$ for both paired branches. Then uniformly for $0\le m\le n$,

$$
\log |[\omega^m]\Delta_N(2\xi+\omega)|
 \le -n^2 E_*+n(n-m)(a_*+b_*)+nm c_*+O(n\log n). \tag{9}
$$

**Proof.** For any real linear combination $\sigma$ of finitely many uniform circle measures with total mass zero, $I(\sigma)\le0$. In fact the potential of a circle with center $a$ and radius $r$ is $\log\max(r,|z-a|)$ by the mean-value formula. Its distributional Laplacian is $2\pi$ times that measure by the jump of the normal derivative. Integration by parts gives $2\pi I(\sigma)=-\int|\nabla V_\sigma|^2$, since the potential and gradient at infinity are $O(|z|^{-1})$ and $O(|z|^{-2})$. This can also be obtained by smoothing first, using continuity of these locally Lipschitz potentials. Therefore for equal-mass combinations $A,B$ we have $I(A)/2\le\int V_B\,dA-I(B)/2$.

Smear the full lists of $x$ and $s$ into circles of radius $1/(4n)$ with masses $1/n$. Call the resulting probabilities $A_x,A_s$. Independently smear the real $u$ list with positive masses $1/n$ and real $s$ list with negative masses $-1/n$ into circles of radius $\min(1,|z-1|)/(4n)$ at each such center $z$. Call the resulting zero-mass measure $A_d$. For $u>1$ the separation $u-s=(u-1)+(1-s)$ exceeds the sum of the radii. For $u\le-3$ the separation exceeds $3$. Thus their mutual energy is exactly the log distance of centers. Same-sign mutual energies are at least the log distance, by the circle formula applied twice. Removing the self terms gives an upper bound for the logarithm of the product of all four Vandermondes divided by the absolute Cauchy denominator, namely

$$
\frac{n^2}{2}(I(A_x)+I(A_s)+I(A_d))+O(n\log n)
 +\frac12\sum_{i=1}^l\left(\log^+\frac1{|u_i-1|}+\log^+\frac1{1-s_i}\right).
$$

Apply the equal-mass inequality with $B=X,S,V-S$ respectively. Each trial potential is globally Lipschitz with a fixed constant by the circle formula. Replacing its smeared evaluations by values at centers therefore costs $O(n)$ after scaling. With the external terms from (8) we obtain $-n^2 E_*$ plus $n$ times the sum of the real $\mathcal X,\mathcal Y$ and paired $\mathcal Z$, and the stated errors.

In particular $A_d$ has mass zero even at $m=0$ and $m=n$. The paired variables never enter $A_d$. The $10.06\%$ trial fraction therefore places no constraint on $m/n$. The energy sign applies to the three differences of equal-mass measures.

To absorb the endpoint penalties, reserve $200$ units of each real exponent before using the suprema for the remaining $n-200$, for $n\ge200$. A unit trial mass has potential $\log|z|+O(1/|z|)$ at infinity, and the log term cancels for mass zero. Using $u-1=(x-1)^2/x$ gives the following local bounds. The last column is the exponent in an integrable majorant after including the density and penalties.

$$
\begin{array}{c|c|c|c}
\text{Limit}&t\text{ used for the power}&\mathcal X\text{ or }\mathcal Y\text{ up to }O(1)&\text{Power of }t\\ \hline
x\to0^\pm&|x|&(86/72)\log t&200(86/72)-1\\
x\to-\infty&|x|&-(24/72)\log t&-200(24/72)-1\\
x\to1^-&1-x&(16/72)\log t&200(16/72)-1\\
s\to0^+&s&(13/72)\log t&200(13/72)\\
s\to1^-&1-s&(1/72)\log t&200/72-1/2
\end{array}
$$

The exponent at infinity is below $-1$, the other four above $-1$. The reserved factors thus cost at most $\exp(O(n))$. The paired measures are finite. This proves (9). $\square$

### 5.4. Integer certificate for the three potentials

The five blocks in `trial.txt`, in order $X_0,V_0,S_0,P,T$, contain $1565,1565,1022,208,208$ circles. Each count precedes integer quadruples giving real and imaginary parts of the center $c_i$, radius $r_i$ and mass $w_i$ in units $10^{-8}$. The last sixteen lines specify $\Gamma$ as above. The verifier checks positive radii and masses, block totals and conjugation symmetry. It verifies

$$
\begin{aligned}
 E_*&\ge E_0=-1.15262183, &\mathcal X&\le a_*=-1.19903,\\
 \mathcal Y&\le b_*=-2.68602, &\mathcal Z&\le c_*=0.91900 .
 \end{aligned}\tag{10}
$$

For each positive interaction use $\log\max(|c_i-c_j|,r_i,r_j)$ as a lower bound by the circle formula and symmetry. This includes self-interactions. For the negative interaction in $I(V_0-S_0)$, check $|c_i-c_j|^2>(r_i+r_j)^2$ for all $1565\cdot1022=1{,}599{,}430$ cross pairs. Their energies are exactly the log distances of centers. These are the only trial pairs that require disjointness.

For a block $M$ define

$$
L_M(a,d)=\sum_i w_i\log\max(|a-c_i d|,r_i|d|)=V_M(a/d)+M(\mathbb C)\log|d|\quad(d\ne0).
$$

Set $B=a^2-ad+d^2$, $B_z=z^2-z+1$. Substitution of $x=a/d$ and $u(x)=B/(ad)$ gives

$$
\begin{aligned}
 \mathcal X(x)&=L_X(a,d)+L_{V_0}(B,ad)-L_{S_0}(B,ad)\\
 &\quad+\big(86\log|a|+24\log|d|+16\log|a-d|-99\log|B|\big)/72,\\
 \mathcal Y(y)&=2L_{S_0}(y,1)+L_T(y,1)-L_{V_0}(y,1)
 +(13\log y+\log(1-y))/72,\\
 \mathcal Z(z)&=L_X(z,1)+L_S(B_z,z)
 +(18\log|z-1|-86\log|B_z|)/72.
\end{aligned}
$$

In the last identity the $\log|z|$ term cancels because $S$ has mass one. Use $(a,d)=(-y,1-y)$ or $(y,1)$ for $0\le y\le1$ and take one-sided limits at singular endpoints. Near the two critical points, enclose the numerator in each real interaction after recentering,

$$
B-c\,ad=(a-d)^2-(c-1)ad=(a+d)^2-(c+3)ad .
$$

Use the first square on the positive branch and the second on the negative branch. Squaring a single interval gives the squares of its least and greatest absolute values as endpoints.

### 5.5. Logarithms, rounding and subdivision

Use integer scales $Q=F=10^8$, $U=10^{15}$ and table length parameter $T_b=2^{18}$. For $0\le i\le T_b$ put $a=\lfloor Ui/(2T_b+i)\rfloor$, $p_1=a$, and compute

$$
p_{j+2}=\left\lfloor\lfloor p_j a/U\rfloor a/U\right\rfloor,\qquad
 t_i=\sum_{j=1,3,\ldots,39}\lfloor 2p_j/j\rfloor .
$$

This is the series for twice the inverse hyperbolic tangent at $i/(2T_b+i)$. The initial error in units of $1/U$ is at most one. Each multiplication increases it by at most two since the factors are at most one. The power errors are thus below $80$ through degree $39$. Including the tail,

$$
0\le U\log(1+i/T_b)-t_i
 \le20\cdot161+\frac{2U(1/3)^{41}}{41(1-1/9)}<4000 .
$$

For a positive signed 128-bit integer $v$, let $e=\lfloor\log_2v\rfloor\le126$, $i=\lfloor T_bv/2^e\rfloor-T_b$. Shifting extracts the mantissa. The approximation $\ell(v)=\lfloor F(e t_{T_b}+t_i)/U\rfloor$ satisfies

$$
0\le F\log v-\ell(v)\le 1+F(1/T_b+127\cdot4000/U)<400 .
$$

Thus $\ell(v)-\ell(d)\pm400$ brackets $F\log(v/d)$ since both errors are one-sided.

Start each real interval on the grid $[0,2^{33}]$ in units $2^{-33}$ and each edge at its listed coordinates multiplied by $2^{13}$ in units $1/(10^5\cdot2^{13})$. Enclose a segment in its coordinate rectangle. Use all four endpoint products for interval multiplication. Bound absolute values componentwise and round components outward before squaring when dividing out the center scale. Use squared moduli for complex logarithms and double the real terms accordingly. In units $1/(QF)$ add one after signed truncation of each external numerator divided by $72$. For the energy sum of weighted log squared distances, divide by $4Q^2$ to account for the masses, the squared distances and the factor $1/2$. Subtract one after truncation to give the lower bound in units $1/F$.

Accept an interval only if its resulting upper bound passes (10). Otherwise bisect at the exact midpoint, rejecting on grid exhaustion. A zero lower distance in a negative logarithm forces subdivision. In the real code the sentinel is $1000QF$. Every nonzero ratio of positive signed 128-bit integers has absolute logarithm below $100$. In the row test a vanished lower distance in the subtracted block leaves at worst $100$ from $X_0$, $50$ from the doubled-distance convention for $P$, and $225\cdot100/72$ from the external terms in undoubled units. The column test is smaller. Thus the sentinel cannot pass.

The C++17 verifier `tight.cpp` checks large signed 128-bit operations with the compiler builtins
`__builtin_add_overflow`, `__builtin_sub_overflow` and `__builtin_mul_overflow`. It aborts on overflow, tests the minimum before negation and requires positive divisors. The grid coordinates, masses, table entries and log differences fit in signed 64 bits by the scales above and the input checks $|\Re c_i|,|\Im c_i|<40$, $0<r_i<1$. Each real recursion has at most $2^{34}-1$ calls. Each edge has a nonzero integer coordinate difference below $400000\cdot2^{13}$, so exact halving cannot reach depth $32$. The completed replay gives

$$
\begin{array}{c|rrrr|cc}
 &x<0&0<x<1&0<s<1&\Gamma&\text{Overflows}&\text{Peak bits}\\ \hline
 \text{Replay}&98691&184417&216429&14470&0&124/127
\end{array}
$$

The four domain counts include internal nodes. The peak refers to tracked arithmetic results. All acceptance decisions use integers.

### 5.6. Summation over the pairs

Equations (9) and (10) give

$$
\begin{aligned}
 D_3&=72^2(E_0-a_*-b_*)=72^2\cdot2.73242817=14164.90763328,\\
 \rho_3&=72(c_*-a_*-b_*)=72\cdot4.80405=345.89160,\\
 \log|[\omega^m]\Delta_N(2\xi+\omega)|&\le -D_3N^2+m\rho_3 N+O(N\log N).
\end{aligned}
$$

For $|\omega|\le e^{-\rho_3 N}$ the factor $|\omega|^m$ absorbs the entire cost of the $m$ pairs. Summing proves Theorem 5.1. $\square$

## 6. Deduction of the exponent and finite verification

### 6.1. Proof of Theorem 1.1

Write $D=D_3$, $\rho=\rho_3$, $\Lambda=\Lambda_3$. The gap is

$$
\eta=D-\Lambda=4529.18835228-1849\log 3=2497.85423053266\ldots .
$$

Given $\tau>d\rho/\eta$, fix

$$
d/\eta<u_1<u_2<\tau/\rho .
$$

Suppose $|\xi-A/B|\le B^{-\tau}$ with $B$ sufficiently large. By Theorem 4.1 and § 4.3 choose $N=p$ in $(u_1\log B,u_2\log B]$. Then $|2A/B-2\xi|\le2B^{-\tau}\le e^{-\rho N}$. The quantity $B^{67N}Q_N\Delta_N(2A/B)$ is a nonzero integer. Its logarithmic absolute value is at most

$$
dN\log B+(\Lambda-D+o(1))N^2
 \le(d/u_1-\eta+o(1))N^2<0.
$$

This contradiction also excludes equality $\xi=A/B$ by taking multiples of the denominator. Thus $\mu(\xi)\le d\rho/\eta$. The use of a disk before clearing denominators explains why $\Lambda$ enters only in $\eta$.

There is no additive term in the exponent. To check all digits of the quotient in Theorem 1.1, use

$$
0<\log3-2\sum_{j=0}^{25}\frac{2^{-2j-1}}{2j+1}
 <\frac{8}{3\cdot53\cdot2^{53}},
$$

by the series for $2\operatorname{arctanh}(1/2)$. Substitution of either endpoint gives the stated digits and the strict inequality. $\square$

### 6.2. The companion designs

For comparison, the following data use only (4) and (6) in the prime integral. The columns give the denominator budget, the rates in (7), the witness prime and the resulting strict upper bound.

$$
\begin{array}{c|rcrrrr}
(n_0,b_0,q_0,g_0,h_0)&d&\Lambda&D&\rho&p_*&\text{Bound}\\ \hline
(28,5,1,2,3)&26&5953/4+289\log3&2198.87046848&154.224&83&10.19997\\
(20,4,1,1,2)&19&3085/4+144\log3&1136.396856&111.35&53&10.2232
\end{array}
$$

Both use $P=T=0$ in the trial measures of § 5.3. For these two checks use a common upper octagon enclosing the upper root and evaluate both germs on its image, with $x=z$ and $x=1/z$. The second potential must then be bounded separately. The octagon, circle data, integer interval bounds and both finite witnesses are included in the companion files. The triples $(E_0,a_*,b_*)$ and the bounds $c_*$, in the same order, are

$$
(-1.57331828,-1.297,-3.081),\quad 1.130,\qquad
 (-1.57150786,-1.2875,-3.125),\quad 1.155.
$$

The endpoint coefficients $L/n,A_*/n,2h/n,b/n,q/n$ remain positive. Substitution in (9) and the preceding argument give the two bounds.

### 6.3. Finite determinants and rank checks

For $N=1$ we interpolated $\Delta_1$ over $\mathbb Q$, checked the extra point $-1$ and computed the valuation of its content. Let $a_p$ denote the actual loss and $b_p$ the allowance in § 3. The following table includes every prime through $H=99$.

$$
\begin{array}{r|rrrrrrrrrrrrr}
p&2&3&5&7&11&13&17&19&23&29&31&37&41\\ \hline
a_p&695&2108&286&277&142&144&142&144&144&139&139&144&137\\
b_p&936&2569&288&288&144&144&142&144&144&139&140&144&139\\[4pt]
p&43&47&53&59&61&67&71&73&79&83&89&97\\ \hline
a_p&133&133&120&96&88&70&58&52&34&22&10&2\\
b_p&135&134&123&99&91&72&60&54&36&24&11&3
\end{array}
$$

All $95$ primes through $500$ passed. Removing the prime powers through $99$ from the denominator left one. For the next scales a separate calculation modulo $p^3$ tested the coranks without the digit lemma. The last column lists examples of equality with $G_p>0$.

$$
\begin{array}{r|rrrrl}
N&n&H&\text{Primes tested}&\text{Violations}&\quad\text{Equality at }p\\ \hline
2&144&198&19&0&\quad31,41,59,61\\
3&216&297&12&0&\quad23,29,47,89
\end{array}
$$

The first line covers the full medium range. The second uses $19,23,29,31,47,53,67,89,101,113,139,149$. Additional tests vary the design so that $u_q$ or $u_h$ is positive or $p\mid n$. For $(4,1,1,1,1)$ at scales $11,13$, the factorization of § 4.1 agrees up to a fixed unit at every element of the respective prime field. These evaluations test the formulas. The polynomial identity itself follows from the change of basis.

### 6.4. Scope of the Lean verification

The companion development uses Lean 4.37.1. The checked modules contain no `sorry`. The audited declarations use at most propositional extensionality, classical choice and quotient soundness. The checks include the arithmetic budgets and exact rational integration, degree and Bézout certificates for the supplied lists modulo $257$, evaluation at all field elements, the logarithm table and error bounds, polygon half-plane tests, circle masses, symmetry and separation. The energy comparison is formalized under a sign hypothesis on an abstract form. The measure deduction assumes the analytic laws and a family of polynomials with the required scale, integrality, nonvanishing and Taylor bounds.

The identification of this family with the determinant for $\xi$ uses the moment identities, local reductions and rank arguments, prime asymptotics, Frobenius factorization and Chebotarev theorem proved or applied above. The contour deformation, energy sign, smearing and endpoint estimates also remain mathematical arguments in the paper. The link from the moments to the coefficient lists is checked by PARI/GP. The full interval subdivision and weighted energy sum use C++17. The conditional statement in `L2Chi3.lean` collects these inputs in `Bridges`.

## 7. Reproducibility and verification

### 7.1. Reproducibility bundle

In the accompanying certificate directory run `sh verify.sh` with a POSIX shell, Python 3, PARI/GP and a C++17 compiler with signed 128-bit integers and overflow builtins. Keep assertions enabled. The verification requires no numerical optimizer or network access.

The files `core.gp`, `auditlib.gp` and `proof.gp` construct the rational pencils, interpolate and compute the prime losses. The program `independent.gp` reconstructs the witness in the finite field using formal integration. The file `pole.py` integrates the rational envelope. The program `tight.cpp` reads `trial.txt` and checks (10), and `close.py` combines the integer output with a rational upper bound for $\log3$. The directory `baseline` contains the two real trials of § 6.2. The subdirectory `checks` contains the higher-scale rank tests and independent calculations of the integral and witness. The computational part of Theorem 1.1 uses only the fixed input data and certified inequalities.

For a separate kernel check, use `lake build` in the `lean` directory with the pinned toolchain. The file `AxiomAudit.lean` lists the declarations whose dependencies are checked. In particular `L3.exact_ratio` derives the bound of Theorem 1.1 from the stated hypotheses. The finite checks in the two languages can be compared directly using the coefficient table in § 4.2 and the circle data in § 5.4.

### 7.2. Use of artificial intelligence and independent verification

The author directed the investigation and takes responsibility for the paper. Artificial intelligence systems assisted in the design search, the derivation and checking of proofs, the implementation of the certificates, the Lean development and the preparation of the manuscript.

A separate computational audit addressed six questions concerning the mixed energy estimate, the prime savings, the exponent calculation, the integer enclosure code, the witness and the scope of the claims. Independently written programs reconstructed the moments, the modular witness and the arithmetic integral. They also checked the contour geometry and sampled the potentials. The full interval computation was reproduced by recompiling the same C++ source. Thus its replay checks reproducibility, while the independent samples provide diagnostics. Neither constitutes external peer review.

## References

[1] F. Calegari, V. Dimitrov and Y. Tang, *The linear independence of $1$, $\zeta(2)$, and $L(2,\chi_{-3})$*, arXiv:2408.15403 (August 2024).

[2] F. Calegari, V. Dimitrov and Y. Tang, *Arithmetic holonomy bounds and effective Diophantine approximation*, arXiv:2510.04156 (October 2025), Theorem 5.1.

[3] S. Litsey, *Irrationality measures for $G\pm5\pi^2/48$ and $L(2,\chi_{-3})$*, hexagon:2610.00401v1 (October 2026). Revised as *Irrationality measures from Löwner determinants*, hexagon:2610.00401v3.

[4] R. Kadlec, effective bound for the irrationality exponent of $L(2,\chi_{-3})$, hexagon:2612.00151v1 (early December 2026).

[5] S. Litsey, *Löwner determinants with moving poles and irrationality measures*, hexagon:2612.00901v1 (December 8, 2026), Theorem 1.2(i).

[6] OpenAI, *Catalan's constant is irrational*, preprint dated September 24, 2026.

[7] S. Litsey, *An irrationality measure for Catalan's constant below 239*, hexagon:2612.01200v1 (December 10, 2026).
