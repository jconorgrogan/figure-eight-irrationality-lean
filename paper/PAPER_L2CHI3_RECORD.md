# An irrationality measure for $L(2,\chi_{-3})$ by paired logarithmic energies

**Abstract.** We prove that the irrationality exponent of the Dirichlet value $L(2,\chi_{-3})$ is less than $10.19997$. A two-sheet determinant for the angles $2\pi/3$ and $\pi/2$ gives the Eisenstein value and Catalan's constant in a common normalization. At $2\pi/3$ one sheet cancels on the positive interval. We exploit this cancellation to bound the determinant throughout an exponentially small complex disk. A contour represents each perturbation by a pair of variables, so that the extra Cauchy interaction is confined to the unperturbed variables. Three trial measures then give simultaneous bounds for every Taylor coefficient. The proof combines integer interval arithmetic with a local denominator estimate and a Frobenius factorization of the entire matrix pencil.

## 1. Introduction

Let $\chi_{-3}$ be the nonprincipal character modulo $3$ and put
$$
 \xi=L(2,\chi_{-3})=\sum_{j\ge0}\left(\frac1{(3j+1)^2}-\frac1{(3j+2)^2}\right).
$$
For an irrational real number $x$, let $\mu(x)$ be the supremum of the real $\tau$ for which $0<|x-A/B|<B^{-\tau}$ has infinitely many solutions in integers $A,B$ with $B>0$.

**Theorem 1.1.** The number $\xi$ satisfies
$$
 \boxed{\displaystyle\mu(\xi)\le
 \frac{26\cdot154.224}{2198.87046848-5953/4-289\log3}<10.19997.}
$$
In particular, $|\xi-A/B|>B^{-10.19997}$ for every integer $A$ and all sufficiently large positive integers $B$.

Calegari, Dimitrov and Tang proved the linear independence of $1,\zeta(2),\xi$ over $\mathbb Q$ [1] and subsequently obtained the effective measure $24{,}781$ [2, Theorem 5.1]. Litsey's Löwner determinants [3] gave $23.82$ in the first version. The bound $13.7046$ follows from the revised estimate $13.6839$ in version 3, reported in [5, §1]. Kadlec [4] gives the effective bound $13.70$. The moving-pole result of Litsey [5, Theorem 1.2(i)] gives $12.839$. Our comparison concerns the individual value $\xi$. We give no explicit threshold for $B$.

### 1.1. The determinant method

OpenAI [6] used two sheets of a rational parametrization in a determinant proof of the irrationality of Catalan's constant. Litsey [7, Proposition 2.1 and §§3–8] developed a quantitative criterion, a Chebotarev argument for nonvanishing and a neighborhood estimate via a four-sheeted Riemann–Hilbert problem. We use Litsey's criterion and the prime selection argument of [7]. The main analytic step here is an energy estimate for a mixture of real and contour variables. It requires no solution of a stationary problem. In particular, the trial measures may be chosen solely for the inequalities they certify.

For the rest of the paper, a design is written in the order
$$
 (n,b,q,g,h)=N(n_0,b_0,q_0,g_0,h_0),\qquad d=n_0-g_0,\qquad N\ge1.
$$
Here $n$ is the matrix size and $q$ is a column exponent. We use the following two designs, with $L=n+b+q$, $C=L+g$, $H=C+h$, $A_*=b+q+2g$ and subscript $0$ denoting scale one.
$$
\begin{array}{c|rrrr|rrrr|r}
n_0& b_0&q_0&g_0&h_0&L_0&C_0&H_0&A_*/N&d\\ \hline
28&5&1&2&3&34&36&39&10&26\\
20&4&1&1&2&25&26&28&7&19
\end{array}
$$
The first design gives Theorem 1.1. The second gives $\mu(\xi)<10.2232$ with smaller matrices. All terminating decimals used as bounds are exact rationals. Logarithms are natural unless the base is specified.

### 1.2. Outline of the proof

Section 2 constructs a polynomial $\Delta_N\in\mathbb Q[X]$ of degree at most $dN$, centered analytically at $2\xi$. Section 3 produces a positive integer $Q_N$ with $Q_N\Delta_N\in\mathbb Z[X]$ and $\log Q_N\le(\Lambda+o(1))N^2$. Section 4 gives a positive-density set of primes $p$ for which $\Delta_p$ has no rational root. Section 5 proves the uniform estimate
$$
 \sup_{|\omega|\le e^{-\rho N}}|\Delta_N(2\xi+\omega)|
 \le \exp(-DN^2+O(N\log N)).
$$
The inequalities $D>\Lambda$ and $\mu(\xi)\le d\rho/(D-\Lambda)$ then yield the result in §6. The witness and energy computations are finite. Section 7 separates them from tests of the formulas on small matrices.

## 2. Exact linear forms and cancellation of a sheet

### 2.1. Centered moments

For $c\in\{-1,0\}$ use $\alpha=\arccos(c/2)$, $a=2-c$, $k=2+c$, $r=\alpha/\pi$, and $v(\theta)=\mathbf1_{\theta<\alpha}-r$. Set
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
The term with negative subscript is omitted. The homogeneous solution with start 1 is $\gamma_j$. Put $K_j=M^0(0,j)$, i.e. use start zero. Equivalently
$$
 \sum K_j z^j=\frac{2}{k f(z)}\int_0^z\frac{-\log(1-v)}{v f(v)}\,dv . \tag{1}
$$
The generating function follows by multiplying the recurrence by $z^{j-1}$ and summing, which gives $(f\sum K_jz^j)^\prime=-2\log(1-z)/(kzf)$. This proves the proposition. $\square$

### 2.2. Conductors and the subtraction coefficient

For conductor $Q=3$ we have $(c,r,\kappa)=(-1,2/3,2/3)$ and $\xi_{-1}=\xi$. For $Q=4$ these data are $(0,1/2,3/4)$ and $\xi_0$ is Catalan's constant. Both angles have rational $c$. There is a specific obstruction to using this subtraction simultaneously at all real cyclotomic embeddings for larger conductors.

Indeed, the calculation of $M(0,0)$ holds for every $0<\alpha<\pi$. Take the representatives $\alpha_j=2\pi j/Q$ with $0<j<Q/2$ and $(j,Q)=1$. The numbers $c_j=2\cos\alpha_j$ are the conjugates of $c_1$. If the $\kappa_{\alpha_j}$ were the corresponding conjugates of one element of $\mathbb Q(c_1)$, multiplication by $(2+c_j)/6$ would give conjugates equal to $(1-2j/Q)^2$. These are distinct rational numbers when $\phi(Q)\ge4$, whereas an element with one rational conjugate is rational. Thus the centered kernel cannot use a single conjugate family of subtraction coefficients in that case. This argument concerns only this choice of kernel.

### 2.3. Polynomial contact

Let $n,b,q,h$ be positive integers and $g$ a nonnegative integer with $2g<n$. With the notation of §1 write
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
 M(P_r,\psi_j)-\kappa Z(D_r,\psi_j)=\mathcal A_{rj}+2\xi_c\mathcal B_{rj}
$$
is a linear form with rational coefficients. In fact the coefficient of $\kappa\zeta(2)$ against a raw monomial $s^j$ is $[t^j](P_r/f-D_r)$, which vanishes throughout the column range. Explicitly,
$$
 \begin{aligned}
 \mathcal A_{rj}&=M^0(P_r,\psi_j)-\kappa Z^0(D_r,\psi_j),\\
 \mathcal B_{rj}&=\sum_{i,k'}[t^i]P_r\,[s^{k'}]\psi_j\,\beta_{i-k'-1}.
 \end{aligned}
$$
Put $\Delta_N(X)=\det(\mathcal A+X\mathcal B)$. Since $P_{g-j}=P_{g+j}$ for $1\le j\le g$, subtracting the corresponding rows makes $g$ rows constant in $X$. Thus $\deg\Delta_N\le n-g=dN$.

### 2.4. Cancellation at the Eisenstein angle

On $0<t<1$, the factor multiplying $dt/f$ in the row integral is $2(1-\alpha/\pi)P_r/k-\kappa fD_r$. It equals $(5R_r-R_r^*)/8$ for $c=0$. For $c=-1$ it equals
$$
 \tfrac23(P_r-fD_r)=\tfrac23 R_r.
$$
The outer positive sheet has disappeared. On $-1/3<t<0$ the factor is $-4P_r/3=-2(R_r+R_r^*)/3$. Hence the real row support in the $w$ coordinate consists of both negative branches and the inner positive branch. This is the geometric input to §5.

## 3. Arithmetic denominators

**Theorem 3.1.** For $c=-1$ the coefficient denominators admit a common multiple $Q_N$ with
$$
 \limsup_{N\to\infty} N^{-2}\log Q_N\le\Lambda,\qquad
 \Lambda=\begin{cases}
 5953/4+289\log3 & (n_0=28),\\
 3085/4+144\log3 & (n_0=20).
 \end{cases}
$$

### 3.1. Elementary local bounds

Write $v_p(F)=\min_i v_p([X^i]F)$ for the Gauss valuation and call $\max(0,-v_p(F))$ the loss. We first work with the raw columns $b\le j<L$. These are the columns obtained by using $s^j$ in place of $\psi_j$. Multiplication by the column filter with entries $[s^i]\psi_j$ is integral. Cauchy–Binet transfers any bound on all full minors. Write $e_p=\lfloor\log_p H\rfloor$.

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

The diagonal reduction now loses at most $2e$ in its sums. The $K_j$ lose at most $2e$ by (1). The $B_{i-j-1}$ and $\beta_{i-j-1}$ terms lose at most $2e+i-j-1$ when $i>j$. The subtracted $Z^0$ with multiplier $2/3$ loses at most $2e+1$. Factor the raw pencil through the concatenated coefficient matrix $[P\ D]$ and the stacked moment arrays. In each nonzero Cauchy–Binet term the exceptional $m$ entries with $i>j$ from the $P$ array have distinct $i$ and distinct $j$. Thus their extra loss is at most $m(H-b-1)-m(m-1)=m(H-b-m)$, proving (2). In particular the quadratic contribution to $\log Q_N$ at $3$ is bounded by $289N^2\log3$ in the first design and $144N^2\log3$ in the second.

### 3.3. Reduction of the moments

Let $p\ge5$, $H<p^2$, $\epsilon=\chi_{-3}(p)$ and $E=f^{p-1}=\sum_{r=0}^{p-1}E_r t^r$ in $\mathbb F_p[t]$. Thus $\epsilon=+1$ for split primes and $-1$ for inert primes. For the common formulas at $c=0$ take $\epsilon=\chi_{-4}(p)$ instead. By reversing $E$ and using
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

Return to $c=-1$. Let $P,D$ denote the column vectors of row polynomials. Use $F_j$ for a raw column of the pencil and set $X_j=p^2 F_j\bmod p$, independent of the variable. For residue $\ell$ extract vectors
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

Suppose $2p>H+1$ and $p\le H$. Both designs have $b<p$ and $J<L$. For a central column $\max(b,J)\le j<\min(p,L)$,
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
Indeed an $n$-column selection uses at most $n$ poles of either order, at most $R$ second powers and at most $2R+S$ powers altogether. Since every operation has an inverse over $\mathbb Z_{(p)}$, Cauchy–Binet transfers this bound to each original minor and hence to the filtered determinant. The elimination adapts [6, §3] to the present support and residues.

### 3.6. Summing the losses

Take $Q_N$ to be the product of the prime powers just allowed, omitting primes above $H$ and using the elementary bound for $p^2\le H$ away from $3$. Let $f_0(x)$ be (4) for $2x\le H_0$ and (6) otherwise, replacing the parameters by their scale-one values, $p$ by $x$ and $H+1$ by $H_0$. Substitution gives the following affine pieces and their integrals. Values at breakpoints do not affect the integrals.
$$
\begin{array}{ccc|ccc}
\multicolumn{3}{c|}{n_0=28}&\multicolumn{3}{c}{n_0=20}\\
\text{interval}& f_0&\text{area}&\text{interval}&f_0&\text{area}\\ \hline
(0,15)&56&840&(0,11)&40&440\\
(15,17)&86-2x&108&(11,12)&62-2x&39\\
(17,19.5)&52&130&(12,14)&38&76\\
(19.5,20)&91-2x&25.75&(14,14.5)&66-2x&18.75\\
(20,24)&131-4x&172&(14.5,18)&95-4x&105\\
(24,34)&107-3x&200&(18,24)&77-3x&84\\
(34,39)&39-x&12.5&(24,25)&53-2x&4\\
&&&(25,28)&28-x&4.5\\ \hline
\multicolumn{2}{r}{\text{total}}&5953/4&\multicolumn{2}{r}{\text{total}}&3085/4
\end{array}
$$
For $\sqrt H<p\le H$ the allowed exponent is $Nf_0(p/N)+O(1)$ except possibly within one unit of $H/2$, contributing $O(N\log N)$ there. Primes up to $\sqrt H$ other than $3$ cost $O(n\sqrt H\log H)$. The split and inert losses coincide, so the prime number theorem in the form $\sum_{p\le y}\log p\sim y$ and step approximation give
$$
 \limsup N^{-2}\log Q_N\le
 \tfrac14(H_0-b_0)^2\log 3+\int_0^{H_0} f_0(x)\,dx.
$$
This proves Theorem 3.1. We only need an upper bound on the common denominator.

## 4. Frobenius factorization of the whole pencil

**Theorem 4.1.** For either design there is a set of primes of positive natural density among the primes such that $\Delta_p(x)\ne0$ for every $x\in\mathbb Q$.

### 4.1. A change of basis

At scale one add row $n_0$ by the same formulas with unchanged parameters. Write $X_i(Y)$ for the base pencil on rows $i$ through $n_0-1+i$ for $i=0,1$. Put $F_\sigma(Y)=\det(X_0+\sigma X_1)$ for $\sigma=0,\pm1$. Write $B_r$ for row $r$ of the scale-one matrix $\mathcal B$ and $g=g_0$ in the next identity. For $\sigma=\pm1$, reflection about $g$ gives
$$
 B_{2g-1-r}+\sigma B_{2g-r}=\sigma(B_r+\sigma B_{r+1})\qquad(0\le r<g),
$$
so the $g$ disjoint row pairs give $g$ constant rows after subtraction and hence $\deg F_{\pm1}\le n_0-g_0=d$. The bound for $F_0$ follows from §2.

At prime scale $N=p>H_0$, (3) applies. We follow the palindromic change of basis of [6] with the parameters of §2. In the space of palindromic polynomials of formal degree $2p-2$ define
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

### 4.2. Two finite witnesses

Put $G=F_0F_1F_{-1}$. For the first design the following rows specify the polynomials modulo $83$. Entries in each row are in ascending powers of $Y$, split after degrees $8$ and $17$.
$$
\begin{array}{r|rrrrrrrrr}
\sigma &\multicolumn{9}{c}{\text{successive coefficients}}\\ \hline
0&4&49&30&0&48&47&64&48&72\\
&81&43&35&29&61&80&35&77&40\\
&0&42&48&0&61&40&66&48&79\\\hline
1&38&72&29&4&4&81&44&62&27\\
&20&49&19&28&12&14&61&64&78\\
&50&79&43&36&36&20&80&7&77\\\hline
-1&20&52&25&15&43&35&57&30&26\\
&21&23&21&19&9&68&60&27&50\\
&8&23&68&22&69&5&43&41&80\\\hline
\end{array}
$$

The leading residues are $(79,77,80)$ and the constants are $(4,38,20)$. For $n_0=20$ use $53$. In the order $0,1,-1$ the constant coefficients are $17,22,42$ and the leading coefficients are $37,42,12$. For each witness $p_*$, the three degrees are $d$ and
$$
 \gcd(G,G')=\gcd(G,Y^{p_*}-Y)=1 \quad\text{in }\mathbb F_{p_*}[Y].
$$
The factor degrees of the products are
$$
\begin{array}{c|l}
83 & 2,2,2,4,5,7,10,22,24\\
53 & 2,2,3,3,4,5,6,6,9,17 .
\end{array}
$$
These computations are small enough to specify independently. Construct the two rational matrices by §2, including the extra row, and evaluate each determinant at $i=0,\dots,n_0$. Starting from zero, add the residual at $i$ times $\prod_{j<i}(Y-j)/i!$ to the current polynomial. The resulting interpolant is exact by multilinearity. Reduce modulo $p_*$, which exceeds $H_0$. Apply the Euclidean algorithm for the two gcds. Alternatively, the degree of $\gcd(G,Y^{p_*^k}-Y)$ is the sum of the factor degrees dividing $k$ for squarefree $G$, so successive subtraction recovers the displayed partitions. The companion reductions are included in the witness file.

### 4.3. Chebotarev and rational arguments

Make $G$ monic over $\mathbb Q$ and multiply its roots by a common denominator of its monic coefficients prime to $p_*$. This gives a monic integral polynomial with the same splitting field and separable reduction of the same factor degrees at $p_*$. By the discriminant criterion the prime is unramified there. Its Frobenius permutes the roots with the displayed cycle type and has no fixed point. The Chebotarev density theorem supplies a positive-density set of primes with this conjugacy class. Excluding the finite set dividing denominators, leading coefficients, the scaling factor or the discriminant, and primes at most $H_0$, we have three root-free reductions with unit leading coefficients. In particular every interval $(u_1 T,u_2 T]$ with fixed $0<u_1<u_2$ contains such a prime for all sufficiently large $T$, by subtracting the two prime-count asymptotics.

For each such $p$ put
$$
 R_p(Y)=\det(p^2\mathcal A_p+Y\mathcal B_p)
       =p^{2n}\Delta_p(Y/p^2)\in\mathbb Z_{(p)}[Y].
$$
Here the matrices are at scale $p$ and $n=n_0p$. Its reduction has degree $dp$ by §4.1 and is root-free since $\epsilon=\pm1$. Over $\mathbb Q$ its degree is at most $dp$ by contact and row symmetry. For $Y=p^2x$ integral at $p$, reduction therefore proves nonvanishing. If $v_p(Y)<0$, the term of degree $dp$ has valuation $dp\,v_p(Y)$, strictly less than that of any lower term. This proves Theorem 4.1 with no restriction on the denominator of $x$.

## 5. Paired contours and logarithmic energy

**Theorem 5.1.** For either row of the following table,
$$
\begin{array}{c|rr|rr}
 n_0&D/n_0^2&\rho/n_0&D&\rho\\ \hline
 28&2.80468172&5.508&2198.87046848&154.224\\
 20&2.84099214&5.5675&1136.396856&111.35
\end{array}
$$
we have
$$
 |\Delta_N(2\xi+\omega)|\le\exp(-DN^2+O(N\log N))
 \quad (|\omega|\le e^{-\rho N}). \tag{7}
$$

### 5.1. An integral with two types of variables

Write $u(x)=x+x^{-1}-1$ and use a prime on a design parameter to denote division by $n$, so $C'=C_0/n_0$. Set
$$
 \begin{aligned}
 W(x)&=-g'\log|x|-C'\log|u(x)|+h'\log|1-1/u(x)|,\\
 U(s)&=b'\log|s|+q'\log|1-s|.
 \end{aligned}
$$
By §2.4, use $x=w$ on the inner branch and $x=w^{-1}$ on the outer negative branch. Then $u(x)=1/t$ and $|dt|/f=|dx|/(1-x+x^2)$. Replacing $1/(1-ts)$ by $u/(u-s)$, the entry at $2\xi$ is the integral of
$$
 x^r s^j\, x^{-g}u^{-C}(1-1/u)^h s^b(1-s)^q (u-s)^{-1}
$$
against the signed measure $\tfrac23\operatorname{sgn}(x)\,u\,|dx|\,ds/(1-x+x^2)$ for $x\in(-\infty,0)\cup(0,1)$ and $0<s<1$. Its absolute density is $2/(3|x|)$, and $u\le-3$ or $u\ge1$.

The coefficient entry $\mathcal B_{rj}$ is the residue at $s=0$ of
$$
 P_r(1/s)\psi_j(s)\,\frac{ds}{\sqrt{(1-s)(1+s/3)}}.
$$
Indeed the Taylor coefficients of the last factor are $\beta_i$. Use the counterclockwise polygon $\Gamma$ in the $z$-plane whose successive vertices are the columns (real part above imaginary part) of
$$
10^{-3}\begin{pmatrix}
1240&1023&500&-23&-240&-23&500&1023\\
1140&1663&1880&1663&1140&617&400&617
\end{pmatrix}.
$$
It is convex, in the upper half-plane, and surrounds $(1+i\sqrt3)/2$. To check this by integers, each oriented edge has all other vertices and both points $(500,866),(500,867)$ strictly on its left before scaling, and $866^2<750000<867^2$. The map $s=u(z)$ is injective on that half-plane since the other preimage is $1/z$. Its derivative has no zeros there. Its image of the interior contains 0 and omits $1,-3$ since their preimages are real. The square root therefore has an analytic choice on a neighborhood of the closed image with value 1 at zero. Integrate over this contour and split $P$ into two halves. The resulting single integrals use paired $(x,s)=(z,u(z))$ or $(1/z,u(z))$ with integrand
$$
 x^r s^j\,x^{-g} s^{-C}(1-1/s)^h s^b(1-s)^q .
$$
The base measures have bounded densities against arclength, incorporating $1/(4\pi i)$ and the square-root factor. In particular a paired variable carries no Cauchy denominator.

### 5.2. The mixed determinant identity

For $m$ paired variables and $l=n-m$ real rows and real columns, use $x_i,s_i$ for the combined lists with the real variables first. Write $\mathcal V(y_1,\ldots,y_k)=\prod_{i<j}(y_j-y_i)$, and $u_i=u(x_i)$. Use a subscript $\le l$ for the first $l$ entries of a list. In the coefficient of $\omega^m$, the absolute integrand is bounded, up to the base measures and combinatorial factors $\exp(O(n\log n))$, by
$$
 |\mathcal V(x)\mathcal V(s)|
 \frac{|\mathcal V(u_{\le l})\mathcal V(s_{\le l})|}
      {\prod_{i,j\le l}|u_i-s_j|}
 \exp\left(n\sum_{i=1}^n(W(x_i)+U(s_i))\right). \tag{8}
$$
To see this, regard the entry as an integral of an outer product of monomial vectors against the sum of the real double measure with kernel and the paired measure with coefficient $\omega$. Expand the determinant by Andréief's identity (or the finite permutation expansion). Choose the $m$ pairs and symmetrize only the $l$ real $s$ variables. The determinant in the full $s$ list changes by the sign of this permutation. Thus the real kernel product is replaced by the determinant of $1/(u_i-s_j)$ divided by $l!$. Cauchy's double alternant gives (8). The original products are absolutely integrable by §2 and compactness on the contour. This derivation also covers $l=0$. The scalar factor is $\binom{n}{m}/(n!\,l!)$ when the two branches are included in the paired measure.

### 5.3. A three-measure dual inequality

For a finite signed measure $\sigma$ write
$V_\sigma(z)=\int\log|z-a|\,d\sigma(a)$ and $I(\sigma)=\int V_\sigma\,d\sigma$. Use three fixed probability measures $X,V,S$ on the complex plane, each a finite mixture of uniform circle measures of positive radius. Put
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
**Lemma 5.2.** Suppose $\mathcal X\le a_*$ for all real rows, $\mathcal Y\le b_*$ for $0<s<1$, and $\mathcal Z\le c_*$ for both paired branches. Then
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

To integrate the two endpoint penalties, retain 100 units of each real exponent before applying the suprema to the rest, for $n\ge100$. Indeed $\mathcal X=(C'-g')\log|x|+O(1)$ at zero, $\mathcal X=-(C'+g'-1)\log|x|+O(1)$ at negative infinity and $\mathcal X=2h'\log|x-1|+O(1)$ at 1. These follow from the masses of the trial measures. The row base density is $O(1/|x|)$ near zero and infinity and bounded at 1. Since $u-1=(x-1)^2/x$, the extra penalty is at worst a simple pole near 1. Likewise $\mathcal Y=b'\log s+q'\log(1-s)+O(1)$. The retained integrals are finite and cost at most $\exp(O(n))$. The paired measures are finite. More explicitly the powers of the five endpoint distances (using $|x|$ at infinity) are
$$
 100(C'-g')-1,\quad -100(C'+g'-1)-1,\quad
 200h'-1,\quad 100b',\quad 100q'-\tfrac12 .
$$
The second is below $-1$ and the other four exceed $-1$ for both designs. This proves (9) uniformly in $m$. $\square$

### 5.4. An integer certificate for the three potentials

The data files `trial28.txt` and `trial20.txt` specify $X,V,S$ in that order. Each block gives the number of circles followed by integer triples $(c_i,r_i,m_i)$ in units of $10^{-8}$, denoting real center, radius and mass. The block sizes are $(729,729,579)$ and $(632,632,500)$. The verifier checks positive radii and masses, unit total mass for each measure and $|c_i-c_j|>r_i+r_j$ across $V$ and $S$. It certifies the following simultaneous bounds, where $E_0$ is a lower bound for $E_*$ and the other entries are upper bounds for the three potentials in Lemma 5.2.
$$
\begin{array}{c|rrrr}
n_0&E_0&a_*&b_*&c_*\\ \hline
28&-1.57331828&-1.297&-3.081&1.130\\
20&-1.57150786&-1.2875&-3.125&1.155
\end{array} \tag{10}
$$
For the interaction of two circles in the same measure we use the lower bound $\log\max(|c_i-c_j|,r_i,r_j)$, obtained by the circle formula and symmetry. For the subtracted interaction of $V$ with $S$, disjoint closed disks give the exact value $\log|c_i-c_j|$. Expanding $I(V-S)$ therefore gives a lower bound for $E_*$, including self-interactions.

For the pointwise bounds use the homogeneous potential
$$
 L_M(a,d)=\sum_i m_i\log\max(|a-c_i d|,r_i|d|).
$$
It equals $V_M(a/d)+\log|d|$ when $d\ne0$. For $x=a/d$ and $B=a^2-ad+d^2$, substitution of $u=B/(ad)$ gives
$$
\begin{aligned}
 \mathcal X(x)={}&L_X(a,d)+L_V(B,ad)-L_S(B,ad)\\
 &+(C'-g')\log|a|+(C'+g'-1)\log|d|\\
 &+2h'\log|a-d|-H'\log|B|.
\end{aligned}
$$
Take $(a,d)=(-y,1-y)$ or $(y,1)$ with $0\le y\le1$, interpreting singular endpoints by limits. On the column interval,
$$
 \mathcal Y(y)=2L_S(y,1)-L_V(y,1)+b'\log y+q'\log(1-y).
$$
On the octagon let $B=z^2-z+1$. Since $u(z)=u(1/z)=B/z$, the maximum of the two paired potentials equals
$$
\begin{aligned}
 &L_S(B,z)+2(h'+q')\log|z-1|-(H'-b')\log|B|\\
 &\qquad+\max\{L_X(z,1),\, L_X(1,z)-(1-2g')\log|z|\}.
\end{aligned}
$$
In particular, the real row correction for the first design has coefficients $(34,10,6,-39)/28$, and the paired correction has coefficients $(8,-34,-24)/28$, the last applying only to the reciprocal branch. The checker doubles the paired expression and uses squared moduli.

### 5.5. Rounding and subdivision

For reproducibility, all checks use integer endpoints. Real intervals start with $[0,2^{26}]$ in units $2^{-26}$. Contour edges have coordinates in units $1/(1000\cdot 2^{19})$. Enclose each segment in its coordinate rectangle. Addition, subtraction and products use interval endpoints, with all four products for multiplication. Distances use extrema of absolute value on the interval, separately per component in complex norms. When dividing components by $10^8$ before squaring, round up for upper bounds and down for lower bounds. Bisect at an exact midpoint until each upper bound passes. A zero lower bound for a required positive denominator forces subdivision. The checker rejects an exhausted grid. Every signed division for a bound is rounded outwards by allowing one unit after truncation toward zero. Products and sums involving interval bounds, logarithms and energies use signed 128-bit integers with explicit overflow checks. Subtraction from zero handles negation, and divisors must be positive. The real recursion visits at most $2^{27}-1$ nodes per range and the eight edges together at most $8(2^{20}-1)$ nodes. Grid coordinates fit in 64 bits. For example, the initial contour coordinates have magnitude at most $1880\cdot 2^{19}$, and each midpoint is exact.

The logarithm routine uses $F=10^8,T=2^{16},U=10^{15}$. For integer $v>0$ find $e=\lfloor\log_2v\rfloor$ and $i=\lfloor Tv/2^e\rfloor-T$. Tabulate $\log(1+i/T)$ from below in units $1/U$ by the first 20 odd powers of $i/(2T+i)$ in twice the $\operatorname{arctanh}$ series. Include $i=T$ for $\log2$. The initial argument is rounded down with error at most $1/U$. Each power step multiplies twice by this fixed argument with downward rounding. For powers up to 39 the absolute error in units of $1/U$ is at most 80 by induction since the factors are at most 1. Thus all table errors are below $4000/U$ including series tail ($2(1/3)^{41}/(41(1-1/9))$). The omitted mantissa changes the logarithm by at most $1/T$. After exponent scaling ($e\le126$) and truncation to units $1/F$, the total one-sided error is below $1600/F$. Therefore the difference of two approximations with $1600$ units added or subtracted encloses the log ratio. Indeed,
$$
 1+F\left(T^{-1}+127\cdot4000/U\right)<1600 .
$$
The energy sum in units of $1/F$ is divided by $2(10^8)^2$ to account for the masses and the factor $1/2$. Subtracting one unit from the truncated result yields $FE_0$. The table gives the truncated results and the numbers of nodes, including internal nodes, for the negative and positive row ranges, the column range and the polygon.
$$
\begin{array}{c|r|rrrr}
n_0&\text{truncation}&x<0&0<x<1&0<s<1&\Gamma\\ \hline
28&-157331827&19393&86357&10357&542\\
20&-157150785&16671&81665&10333&600
\end{array}
$$
The largest tracked magnitude in either run has 121 bits. Every interval passed with zero overflows.

### 5.6. Summation over paired variables

Take $D=n_0^2(E_0-a_*-b_*)$ and $\rho=n_0(c_*-a_*-b_*)$. Equations (9) and (10) give
$$
 \log|[\omega^m]\Delta_N(2\xi+\omega)|
 \le -DN^2+m\rho N+O(N\log N).
$$
If $|\omega|\le e^{-\rho N}$ then $|\omega|^m$ absorbs the entire $m$-dependent cost. Summation over $0\le m\le n$ proves Theorem 5.1.

## 6. Irrationality measures and finite checks

### 6.1. Proof of Theorem 1.1

Let $\eta=D-\Lambda>0$. Given $\tau>d\rho/\eta$, fix
$$
 d/\eta<u_1<u_2<\tau/\rho .
$$
Suppose $|\xi-A/B|\le B^{-\tau}$ with $B$ sufficiently large. By Theorem 4.1 and §4.3 choose $N=p$ in $(u_1\log B,u_2\log B]$. Then $|2A/B-2\xi|\le2B^{-\tau}\le e^{-\rho N}$. The quantity $B^{dN}Q_N\Delta_N(2A/B)$ is a nonzero integer. Its logarithmic absolute value is at most
$$
 dN\log B+(\Lambda-D+o(1))N^2
 \le(d/u_1-\eta+o(1))N^2<0.
$$
This contradiction also excludes equality $\xi=A/B$ by taking multiples of the denominator. Thus $\mu(\xi)\le d\rho/\eta$. The use of a disk before clearing denominators explains why $\Lambda$ enters only in $\eta$.

For the first design $D_3=2198.87046848$, $\rho_3=154.224$ and $\Lambda_3=5953/4+289\log3$. The two evaluations are
$$
\begin{aligned}
 \frac{26\cdot154.224}{2198.87046848-5953/4-289\log3}
 &=10.199960638226\ldots<10.19997,\\
 \frac{19\cdot111.35}{1136.396856-3085/4-144\log3}
 &=10.223164412430\ldots<10.2232.
\end{aligned}
$$
For the strict inequalities it suffices to use $\log3<1.098613$. To reproduce every displayed digit, sum $2\sum_{j=0}^{25}2^{-2j-1}/(2j+1)$ and bound the positive tail by $8/(3\cdot53\cdot2^{53})$. This proves the theorem and the companion bound. $\square$

### 6.2. Exact finite determinants

The following checks test the construction at small sizes independently of the limiting argument. Here $n=12,\ldots,48$ counts rows, whereas $N$ in the proof scales all five parameters. For the sweep take $b,q,g,h$ to be $n(4,1,1,2)/20$ rounded to nearest integers with ties upward and minimum one. Write $P$ for the resulting determinant. We computed its coefficients by exact interpolation at $0,\ldots,n$ and checked the extra point $-1$. The tables give $\deg P$, the Gauss valuations at $2,3$ and the sign of $P(2\xi)$. Every row passed all 95 primes $p\le500$, including the corank test where applicable. For the sweep this is $0$ violations in $3515$ checks.

$$
\begin{array}{r|rrrr@{\qquad}r|rrrr}
n&\deg&v_2&v_3&\text{sgn}&n&\deg&v_2&v_3&\text{sgn}\\ \hline
12&11&-55&-83&-&31&29&-233&-467&+\\
13&12&-61&-96&+&32&30&-243&-487&-\\
14&13&-69&-107&+&33&31&-252&-511&-\\
15&14&-83&-127&+&34&32&-259&-535&-\\
16&15&-90&-142&-&35&33&-273&-575&+\\
17&16&-95&-156&+&36&34&-282&-601&-\\
18&17&-108&-171&+&37&35&-291&-624&+\\
19&18&-116&-185&-&38&36&-310&-651&+\\
20&19&-126&-200&-&39&37&-322&-680&+\\
21&20&-132&-211&-&40&38&-334&-707&+\\
22&21&-145&-229&-&41&39&-343&-733&+\\
23&22&-157&-249&-&42&40&-356&-762&-\\
24&23&-163&-268&+&43&41&-371&-789&-\\
25&24&-168&-303&+&44&42&-383&-817&-\\
26&25&-172&-322&+&45&43&-395&-874&-\\
27&26&-183&-344&+&46&44&-405&-907&-\\
28&27&-192&-367&+&47&45&-414&-940&+\\
29&28&-204&-387&-&48&46&-417&-973&+\\
30&28&-223&-446&-&&&&&\\
\end{array}
$$

The first row of the next table is the primary design. The other six compare fixed $h$ with proportional $h$. The companion design occurs at $n=20$ in the sweep. There were $0$ violations in the additional $665$ checks.
$$
\begin{array}{r|rrrr|rrrr}
 n&b&q&g&h&\deg&v_2&v_3&\text{sgn}\\ \hline
28&5&1&2&3&26&-189&-380&-\\
24&4&2&2&1&22&-160&-281&+\\
24&4&2&2&2&22&-159&-296&+\\
36&6&3&3&1&33&-279&-586&-\\
36&6&3&3&3&33&-284&-619&-\\
48&8&4&4&1&44&-418&-979&-\\
48&8&4&4&4&44&-415&-1058&-\\
\end{array}
$$

At scale one the local losses for the two designs are particularly informative. The rows give the actual loss $a_p$ and the bound $e_p^{\mathrm{bd}}$ used in Theorem 3.1. The loss at $7$ and $13$ attains the bound for the first design. All primes from $41$ through $500$ have zero loss in both cases.
$$
\begin{array}{c|c|rrrrrrrrrrrr}
 n_0&p&2&3&5&7&11&13&17&19&23&29&31&37\\ \hline
 28&a_p&189&380&87&56&54&56&51&51&38&20&14&2\\
 &e_p^{\mathrm{bd}}&308&513&112&56&56&56&53&52&41&22&16&3\\ \hline
 20&a_p&126&200&43&39&38&37&26&20&8&0&0&0\\
 &e_p^{\mathrm{bd}}&180&304&80&40&40&38&29&22&10&0&0&0
\end{array}
$$

### 6.3. Sign certification

To certify the signs, take $M=12000$, $r=1,2$ and $a=3M+r$. Euler–Maclaurin gives for the tail of $\sum_{j\ge0}(3j+r)^{-2}$ starting at $j=M$
$$
 (3a)^{-1}+(2a^2)^{-1}
 +\sum_{k=1}^{1500}\frac{B_{2k}3^{2k-1}}{a^{2k+1}}+\mathcal R ,
$$
where $B_{2k}$ are Bernoulli numbers. The periodic Bernoulli remainder is bounded by the magnitude of the last term, using $|B_{2k}(\{x\})|\le|B_{2k}|$ from the Fourier series and integrating the absolute derivative. Each term is rounded down in units $10^{-3700}$. The integer part of the scaled last term has magnitude at most one for either progression. Thus $100000$ units cover both remainders and all rounding in twice the difference. After clearing a positive denominator of $P$, interval Horner evaluation with outward integer rounding excludes zero in each of the 44 cases.

## 7. Reproducibility manifest

Run `./reproduce_all.sh` from the accompanying directory using a POSIX shell, Python 3, PARI/GP and a C++17 compiler with signed 128-bit integers and the GCC or Clang overflow builtins. The script copies its inputs into an empty temporary directory and fails on compiler diagnostics, failed assertions, GP errors or mismatched reference data.

**Proof computations.** `core.gp` constructs the moments, checks contact and interpolates determinants. `witness.gp` checks degrees, row symmetry, the two gcds and factor degrees, with the coefficient lists in `witness.expected`. `cert28_portable.cpp` and `cert20_portable.cpp` give the two fixed designs for `energy.hpp`. They check the data in `trial28.txt` and `trial20.txt` by the algorithm of §5. `arithmetic.py` uses exact rational arithmetic for the polygon, the log error bound, every affine piece of §3.6 and the final ratios. Each time two affine arguments exchange order, it splits the interval at the exact intersection.

**Additional checks.** `finite.gp` reproduces `finite.csv` and `primes.csv`, including every valuation and budget. `digits.gp` and `modular.gp` test the digit, shear and matrix identities, including split and inert primes. `period.gp` compares 25 moments at each angle with numerical quadrature. The quadrature is diagnostic. No numerical optimization or floating-point evaluation is used to certify either bound. This is a computer-assisted proof without a formal proof-assistant verification.

## References

[1] F. Calegari, V. Dimitrov and Y. Tang, *The linear independence of $1$, $\zeta(2)$, and $L(2,\chi_{-3})$*, arXiv:2408.15403 (2024).

[2] F. Calegari, V. Dimitrov and Y. Tang, *Arithmetic holonomy bounds and effective Diophantine approximation*, arXiv:2510.04156 (2025), Theorem 5.1.

[3] S. Litsey, *Irrationality measures for $G\pm5\pi^2/48$ and $L(2,\chi_{-3})$*, hexagon:2610.00401v1 (2026). Revised as *Irrationality measures from Löwner determinants*, hexagon:2610.00401v3.

[4] R. Kadlec, effective bound for the irrationality exponent of $L(2,\chi_{-3})$, hexagon:2612.00151v1 (2026).

[5] S. Litsey, *Löwner determinants with moving poles and irrationality measures*, hexagon:2612.00901v1 (2026), Theorem 1.2(i).

[6] OpenAI, *Catalan's constant is irrational*, preprint dated September 24, 2026.

[7] S. Litsey, *An irrationality measure for Catalan's constant below 239*, hexagon:2612.01200v1 (2026).
